import ts from "typescript";
import createFlowSelector from "./create-flow-selector";
import type { FlowSite, Selection } from "./flow.types";
import getFlowValue from "./get-flow-value";
import type {
  Block,
  GetFlowOutcomeArguments,
  Scope,
  Step,
} from "./get-flow-outcome.types";

// Interpret return and throw across complete branches of an acyclic body,
// conditional on normal evaluation of the intermediate expressions. Unsupported
// control flow is never treated as fall-through. Keep the local obligations
// even when a combined transfer would have too many independent paths.
const getFlowOutcome = ({
  owner,
  source,
  describeNode,
}: GetFlowOutcomeArguments): FlowSite | undefined => {
  if (!ts.isBlock(owner.body) || owner.asteriskToken) {
    return undefined;
  }
  const selector = createFlowSelector({ describeNode });
  const asyncBody = ts.getModifiers(owner)?.some((modifier) => {
    return modifier.kind === ts.SyntaxKind.AsyncKeyword;
  });
  let choices = 0;
  let forwarded = false;
  let visits = 0;
  // A read retained in a local is a different observation from reading
  // the same property again at the return site after a call or mutation.
  const capture = ({
    value,
    as,
  }: {
    value: Selection;
    as: string;
  }): Selection => {
    if (typeof value === "string") {
      return "captured " + as + " from " + value;
    }
    if (typeof value === "object" && "test" in value) {
      return {
        test: value.test,
        yes: capture({ value: value.yes, as }),
        no: capture({ value: value.no, as }),
      };
    }
    return value;
  };
  const read = ({
    expression,
    scope,
    saveAs,
  }: {
    expression: ts.Expression;
    scope: Scope;
    saveAs?: string;
  }): Selection => {
    if (ts.isIdentifier(expression)) {
      const saved = scope.get(expression.text);
      if (saved !== undefined) {
        if (!saveAs) {
          forwarded = true;
        }
        return saved;
      }
    }
    const value = getFlowValue({ expression, describeNode, selector });
    return saveAs ? capture({ value, as: saveAs }) : value;
  };
  const declare = ({
    statement,
    scope,
  }: {
    statement: ts.VariableStatement;
    scope: Scope;
  }): Scope => {
    const inner = new Map(scope);
    const stable = Boolean(
      statement.declarationList.flags & ts.NodeFlags.Const,
    );
    const hide = (name: ts.BindingName): void => {
      if (ts.isIdentifier(name)) {
        inner.delete(name.text);
        return;
      }
      for (const field of name.elements) {
        if (!ts.isOmittedExpression(field)) {
          hide(field.name);
        }
      }
    };
    for (const { name, initializer } of statement.declarationList
      .declarations) {
      hide(name);
      if (stable && ts.isIdentifier(name) && initializer) {
        inner.set(
          name.text,
          read({ expression: initializer, scope: inner, saveAs: name.text }),
        );
      }
    }
    return inner;
  };
  const step = ({ statement, scope, next }: Step): Selection | undefined => {
    if (ts.isReturnStatement(statement)) {
      const { expression } = statement;
      return expression ? read({ expression, scope }) : "undefined";
    }
    if (ts.isThrowStatement(statement)) {
      const operation = asyncBody ? "reject " : "throw ";
      return operation + describeNode(statement.expression);
    }
    if (ts.isBlock(statement)) {
      return block({ statements: statement.statements, scope, next });
    }
    if (ts.isIfStatement(statement)) {
      choices++;
      const yes = step({ statement: statement.thenStatement, scope, next });
      if (yes === undefined) {
        return undefined;
      }
      const no = statement.elseStatement
        ? step({ statement: statement.elseStatement, scope, next })
        : next();
      if (no === undefined) {
        return undefined;
      }
      return selector.select({ expression: statement.expression, yes, no });
    }
    if (
      ts.isExpressionStatement(statement) ||
      ts.isEmptyStatement(statement) ||
      ts.isInterfaceDeclaration(statement) ||
      ts.isTypeAliasDeclaration(statement)
    ) {
      return next();
    }
    return undefined;
  };
  const block = ({ statements, scope, next }: Block): Selection | undefined => {
    visits++;
    if (visits > 120 || choices > 12) {
      return undefined;
    }
    const [statement, ...rest] = statements;
    if (!statement) {
      return next();
    }
    if (ts.isVariableStatement(statement)) {
      const inner = declare({ statement, scope });
      return block({ statements: rest, scope: inner, next });
    }
    const resume = () => {
      return block({ statements: rest, scope, next });
    };
    return step({ statement, scope, next: resume });
  };
  const tree = block({
    statements: owner.body.statements,
    scope: new Map(),
    next: () => {
      return "undefined";
    },
  });
  if (tree === undefined || (!choices && !forwarded)) {
    return undefined;
  }
  const outcomes = new Set<string>();
  let leaves = 0;
  const inspect = (node: Selection): boolean => {
    if (typeof node === "object" && "test" in node) {
      return inspect(node.yes) && inspect(node.no);
    }
    leaves++;
    outcomes.add(JSON.stringify(node));
    return leaves <= 16;
  };
  if (!inspect(tree) || (!forwarded && outcomes.size === 1)) {
    return undefined;
  }
  return {
    kind: asyncBody ? "completion async" : "completion sync",
    line:
      source.getLineAndCharacterOfPosition(owner.body.getStart(source)).line +
      1,
    tree,
  };
};
export default getFlowOutcome;
