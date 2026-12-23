import ts from "typescript";
import type { FlowSite, Frame } from "./flow.types";
import type {
  Binding,
  GetFlowBindingsArguments,
  Origin,
} from "./get-flow-bindings.types";

// Bindings are reached from left to right. A property read is a new
// observation, including when a getter on the same key ran earlier. Array
// patterns advance an iterator and do not imply indexed access to an array.
const getFlowBindings = ({
  owner,
  describeNode,
  source,
}: GetFlowBindingsArguments): FlowSite[] => {
  const sites: FlowSite[] = [];
  const extend = ({
    from,
    read,
  }: {
    from: Origin;
    read: (origin: string) => Origin;
  }): Origin => {
    if (typeof from === "string") {
      return read(from);
    }
    return {
      test: from.test,
      yes: extend({ from: from.yes, read }),
      no: extend({ from: from.no, read }),
    };
  };
  const position = ({
    shape,
    items,
    index,
  }: {
    shape: Frame["shape"];
    items: readonly ts.Node[];
    index: number;
  }): Frame | undefined => {
    if (items.length > 8) {
      return undefined;
    }
    return { shape, index, origins: items.map(describeNode) };
  };
  const path = ({
    element,
    index,
    pattern,
  }: {
    element: ts.BindingElement;
    index: number;
    pattern: ts.BindingPattern;
  }): string => {
    if (ts.isArrayBindingPattern(pattern)) {
      const mode = element.dotDotDotToken
        ? "iterator remainder from "
        : "iterator step ";
      return mode + index;
    }
    if (element.dotDotDotToken) {
      const excluded = pattern.elements.slice(0, index).map((prior) => {
        return describeNode(prior.propertyName ?? prior.name);
      });
      return "own enumerable rest excluding " + JSON.stringify(excluded);
    }
    const key = describeNode(element.propertyName ?? element.name);
    return "read " + key + " at " + index;
  };
  const bind = ({ node, from, frame }: Binding): void => {
    const { name, initializer } = node;
    const value = initializer
      ? extend({
          from,
          read: (origin) => {
            return {
              test: "undefined " + origin,
              yes: "default " + describeNode(initializer),
              no: origin,
            };
          },
        })
      : from;
    if (ts.isIdentifier(name)) {
      const line =
        source.getLineAndCharacterOfPosition(name.getStart(source)).line + 1;
      sites.push({ kind: "bind " + name.text, line, tree: value, frame });
      return;
    }
    const shape = ts.isObjectBindingPattern(name) ? "record" : "tuple";
    for (const [index, element] of name.elements.entries()) {
      if (ts.isOmittedExpression(element)) {
        continue;
      }
      const field = path({ element, index, pattern: name });
      const nested = extend({
        from: value,
        read: (origin) => {
          return field + " of " + origin;
        },
      });
      bind({
        node: element,
        from: nested,
        frame: position({ shape, index, items: name.elements }),
      });
    }
  };
  const parameters = owner.parameters.filter(({ name }) => {
    return !ts.isIdentifier(name) || name.text !== "this";
  });
  for (const [index, node] of parameters.entries()) {
    const origin = node.dotDotDotToken ? "rest arguments from " : "argument ";
    bind({
      node,
      from: origin + index,
      frame: position({ shape: "tuple", items: parameters, index }),
    });
  }
  return sites;
};
export default getFlowBindings;
