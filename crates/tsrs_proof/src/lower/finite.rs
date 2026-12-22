//! Exhaustive specialization of closed finite data. Only local references
//! enter the arena. Copies of references retain their allocation identity.
use super::{
    BoolExpr, Expr, Function, Kind, Node, NumExpr, P, Stmt, Type, Types, builtin,
    string_literal_value,
};
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, String>;

#[derive(Clone, Debug, PartialEq)]
enum Value {
    Bool(bool),
    Number(f64),
    Text(String),
    Null,
    Undefined,
    Ref(usize),
}

impl Value {
    fn address(&self) -> Result<usize> {
        match self {
            Self::Ref(id) => Ok(*id),
            _ => Err("expected a live object reference".to_owned()),
        }
    }

    fn number(&self) -> Result<f64> {
        match self {
            Self::Number(n) => Ok(*n),
            _ => Err("expected a number after narrowing".to_owned()),
        }
    }

    fn boolean(&self) -> Result<bool> {
        match self {
            Self::Bool(value) => Ok(*value),
            _ => Err("finite conditions must be boolean".to_owned()),
        }
    }

    fn absent(&self) -> bool {
        matches!(self, Self::Undefined | Self::Null)
    }

    fn canonical_key(&self) -> Self {
        if matches!(self, Self::Number(n) if *n==0.0) { Self::Number(0.0) } else { self.clone() }
    }

    fn same_key(&self, other: &Self) -> bool {
        self == other
            || matches!((self,other),(Self::Number(a),Self::Number(b)) if a.is_nan() && b.is_nan())
    }

    fn scalar(self, ty: Type) -> Result<Expr> {
        match (self, ty) {
            (Self::Number(n), Type::Number)
                if n.fract() == 0.0 && n.abs() <= 9_007_199_254_740_991.0 =>
            {
                let v = NumExpr::Const(n.abs() as i128);
                Ok(Expr::Num(if n.is_sign_negative() { NumExpr::neg(v) } else { v }))
            }
            (Self::Bool(b), Type::Boolean) => {
                Ok(Expr::Bool(if b { BoolExpr::True } else { BoolExpr::False }))
            }
            (Self::Text(t), Type::String) => Ok(Expr::String(t)),
            _ => Err("finite return requires a boolean, string or safe integer".to_owned()),
        }
    }
}

enum Object {
    Proxy {
        captures: BTreeMap<String, usize>,
        target: usize,
        get: Option<P<Node>>,
        set: Option<P<Node>>,
    },
    Record(BTreeMap<String, Value>),
    Sequence(Vec<Value>),
    // Deletions leave empty slots so live iterators keep their position.
    Map(Vec<Option<(Value, Value)>>),
    Set(Vec<Option<Value>>),
}

// Resolve the left-hand side once before evaluating the right-hand side.
// The place refers to the live allocation even if an alias is updated.
enum Place {
    Local(String),
    Field(usize, String),
    Index(usize, usize),
}

struct State<'a> {
    env: BTreeMap<String, usize>,
    bindings: Vec<Value>,
    heap: Vec<Object>,
    fuel: &'a mut usize,
    depth: usize,
}

fn id(n: P<Node>) -> Result<String> {
    if n.kind() != Kind::Identifier {
        return Err("expected an identifier".to_owned());
    }
    Ok(n.as_identifier().text().to_owned())
}

fn reserved(name: &str) -> bool {
    matches!(name, "undefined" | "Map" | "Set" | "Proxy" | "Reflect")
}
pub(super) fn key(n: P<Node>) -> Result<String> {
    field_key(id(n)?)
}
fn field_key(name: String) -> Result<String> {
    if matches!(
        name.as_str(),
        "constructor"
            | "prototype"
            | "__proto__"
            | "toString"
            | "valueOf"
            | "hasOwnProperty"
            | "toLocaleString"
            | "isPrototypeOf"
            | "propertyIsEnumerable"
            | "__defineGetter__"
            | "__defineSetter__"
            | "__lookupGetter__"
            | "__lookupSetter__"
    ) {
        return Err("prototype operations are outside the finite model".to_owned());
    }
    Ok(name)
}

impl State<'_> {
    fn spend(&mut self, cost: usize) -> Result<()> {
        *self.fuel = self.fuel.checked_sub(cost).ok_or("finite specialization budget exceeded")?;
        Ok(())
    }

    // Capture lexical slots, not copies of values or caller-local names.
    fn bind(&mut self, name: String, value: Value) -> Option<usize> {
        let index = self.bindings.len();
        self.bindings.push(value);
        self.env.insert(name, index)
    }
    fn allocate(&mut self, obj: Object) -> Value {
        let index = self.heap.len();
        self.heap.push(obj);
        Value::Ref(index)
    }

    fn place(&mut self, node: P<Node>) -> Result<Place> {
        match node.kind() {
            Kind::Identifier => Ok(Place::Local(id(node)?)),
            Kind::PropertyAccessExpression => {
                let p = node.as_property_access_expression();
                Ok(Place::Field(self.expr(p.expression())?.address()?, key(p.name())?))
            }
            Kind::ElementAccessExpression => {
                let p = node.as_element_access_expression();
                let addr = self.expr(p.expression())?.address()?;
                let value = self.expr(p.argument_expression())?;
                if let Value::Text(ref field) = value
                    && matches!(self.heap[addr], Object::Record(_) | Object::Proxy { .. })
                {
                    return Ok(Place::Field(addr, field_key(field.clone())?));
                }
                let index = value.number()?;
                if index.fract() != 0.0 || !(0.0..4_294_967_295.0).contains(&index) {
                    return Err("invalid finite index".to_owned());
                }
                Ok(Place::Index(addr, index as usize))
            }
            _ => Err("expected local, property or index".to_owned()),
        }
    }

    fn read(&mut self, place: &Place) -> Result<Value> {
        match place {
            Place::Local(name) => self
                .env
                .get(name)
                .map(|i| self.bindings[*i].clone())
                .ok_or_else(|| format!("unknown finite binding {name}")),
            Place::Field(addr, k) => match &self.heap[*addr] {
                Object::Proxy { target, get, .. } => {
                    let target = *target;
                    if let Some(trap) = *get {
                        self.trap(
                            *addr,
                            trap,
                            &[Value::Ref(target), Value::Text(k.clone()), Value::Ref(*addr)],
                        )
                    } else {
                        self.read(&Place::Field(target, k.clone()))
                    }
                }
                Object::Record(fields) => Ok(fields.get(k).cloned().unwrap_or(Value::Undefined)),
                Object::Sequence(items) if k == "length" => Ok(Value::Number(items.len() as f64)),
                Object::Map(items) if k == "size" => {
                    Ok(Value::Number(items.iter().flatten().count() as f64))
                }
                Object::Set(items) if k == "size" => {
                    Ok(Value::Number(items.iter().flatten().count() as f64))
                }
                _ => Err(format!("unsupported finite property {k}")),
            },
            Place::Index(addr, i) => match &self.heap[*addr] {
                Object::Sequence(items) => Ok(items.get(*i).cloned().unwrap_or(Value::Undefined)),
                _ => Err("expected sequence".to_owned()),
            },
        }
    }

    fn write(&mut self, place: Place, v: Value) -> Result<()> {
        match place {
            Place::Local(name) => {
                let i = *self.env.get(&name).ok_or("assignment to non-local binding")?;
                self.bindings[i] = v;
            }
            Place::Field(addr, k) => {
                if let Object::Proxy { target, set, .. } = self.heap[addr] {
                    if let Some(trap) = set {
                        if !self
                            .trap(
                                addr,
                                trap,
                                &[Value::Ref(target), Value::Text(k), v, Value::Ref(addr)],
                            )?
                            .boolean()?
                        {
                            return Err("proxy set returned false".into());
                        }
                        return Ok(());
                    }
                    return self.write(Place::Field(target, k), v);
                }
                let Object::Record(fields) = &mut self.heap[addr] else {
                    return Err("expected data field".to_owned());
                };
                fields.insert(k, v);
            }
            Place::Index(addr, i) => {
                let Object::Sequence(items) = &mut self.heap[addr] else {
                    return Err("expected sequence".to_owned());
                };
                if i == items.len() {
                    items.push(v);
                } else {
                    *items.get_mut(i).ok_or("sparse arrays are unsupported")? = v;
                }
            }
        }
        Ok(())
    }

    fn expr(&mut self, n: P<Node>) -> Result<Value> {
        self.spend(1)?;
        match n.kind() {
            Kind::NullKeyword => Ok(Value::Null),
            Kind::TrueKeyword | Kind::FalseKeyword => {
                Ok(Value::Bool(n.kind() == Kind::TrueKeyword))
            }
            Kind::NumericLiteral => Ok(Value::Number(
                n.as_numeric_literal().text().parse().map_err(|_| "invalid finite number")?,
            )),
            Kind::StringLiteral => Ok(Value::Text(string_literal_value(n).ok_or("invalid text")?)),
            Kind::Identifier if n.as_identifier().text() == "undefined" => Ok(Value::Undefined),
            Kind::PropertyAccessExpression
                if n.as_property_access_expression().question_dot_token().is_some() =>
            {
                let a = n.as_property_access_expression();
                let receiver = self.expr(a.expression())?;
                if receiver.absent() {
                    return Ok(Value::Undefined);
                }
                self.read(&Place::Field(receiver.address()?, key(a.name())?))
            }
            Kind::Identifier | Kind::ElementAccessExpression | Kind::PropertyAccessExpression => {
                let place = self.place(n)?;
                self.read(&place)
            }
            Kind::ParenthesizedExpression => {
                self.expr(n.as_parenthesized_expression().expression())
            }
            Kind::AsExpression => self.expr(n.as_as_expression().expression()),
            Kind::NonNullExpression => self.expr(n.as_non_null_expression().expression()),
            Kind::ConditionalExpression => {
                let test = n.as_conditional_expression();
                let yes = self.expr(test.condition())?.boolean()?;
                self.expr(if yes { test.when_true() } else { test.when_false() })
            }
            Kind::PrefixUnaryExpression => {
                let op = n.as_prefix_unary_expression();
                let v = self.expr(op.operand())?;
                match op.operator() {
                    Kind::MinusToken => Ok(Value::Number(-v.number()?)),
                    Kind::ExclamationToken => Ok(Value::Bool(!v.boolean()?)),
                    _ => Err("unsupported finite unary expression".to_owned()),
                }
            }
            Kind::BinaryExpression => {
                let b = n.as_binary_expression();
                let op = b.operator_token().kind();
                if op == Kind::EqualsToken {
                    let place = self.place(b.left())?;
                    let v = self.expr(b.right())?;
                    self.write(place, v.clone())?;
                    return Ok(v);
                }
                let a = self.expr(b.left())?;
                match op {
                    Kind::AmpersandAmpersandToken => {
                        return if a.boolean()? { self.expr(b.right()) } else { Ok(a) };
                    }
                    Kind::BarBarToken => {
                        return if a.boolean()? { Ok(a) } else { self.expr(b.right()) };
                    }
                    Kind::QuestionQuestionToken => {
                        return if a.absent() { self.expr(b.right()) } else { Ok(a) };
                    }
                    _ => {}
                }
                let b = self.expr(b.right())?;
                Ok(match op {
                    Kind::EqualsEqualsEqualsToken => Value::Bool(a == b),
                    Kind::ExclamationEqualsEqualsToken => Value::Bool(a != b),
                    Kind::EqualsEqualsToken | Kind::ExclamationEqualsToken
                        if a.absent() || b.absent() =>
                    {
                        Value::Bool((a.absent() && b.absent()) == (op == Kind::EqualsEqualsToken))
                    }
                    Kind::PlusToken => Value::Number(a.number()? + b.number()?),
                    Kind::MinusToken => Value::Number(a.number()? - b.number()?),
                    Kind::AsteriskToken => Value::Number(a.number()? * b.number()?),
                    Kind::SlashToken => Value::Number(a.number()? / b.number()?),
                    Kind::PercentToken => Value::Number(a.number()? % b.number()?),
                    Kind::LessThanToken => Value::Bool(a.number()? < b.number()?),
                    Kind::LessThanEqualsToken => Value::Bool(a.number()? <= b.number()?),
                    Kind::GreaterThanToken => Value::Bool(a.number()? > b.number()?),
                    Kind::GreaterThanEqualsToken => Value::Bool(a.number()? >= b.number()?),
                    _ => return Err(format!("unsupported finite operator {op:?}")),
                })
            }
            Kind::ObjectLiteralExpression => {
                let mut fields = BTreeMap::new();
                for &p in n.as_object_literal_expression().properties().nodes() {
                    let (name, value) = match p.kind() {
                        Kind::PropertyAssignment => {
                            let entry = p.as_property_assignment();
                            (entry.name(), entry.initializer())
                        }
                        Kind::ShorthandPropertyAssignment => {
                            let name = p.as_shorthand_property_assignment().name();
                            (name, name)
                        }
                        _ => return Err("expected plain data record".to_owned()),
                    };
                    fields.insert(key(name)?, self.expr(value)?);
                }
                Ok(self.allocate(Object::Record(fields)))
            }
            Kind::ArrayLiteralExpression => {
                let mut items = Vec::new();
                for &element in n.as_array_literal_expression().elements().nodes() {
                    if element.kind() == Kind::SpreadElement {
                        let addr =
                            self.expr(element.as_spread_element().expression())?.address()?;
                        let mut cursor = 0;
                        while let Some(item) = self.next(addr, &mut cursor)? {
                            items.push(item);
                        }
                    } else {
                        items.push(self.expr(element)?);
                    }
                }
                Ok(self.allocate(Object::Sequence(items)))
            }
            Kind::NewExpression => self.constructor(n),
            Kind::CallExpression => self.call(n),
            other => Err(format!("unsupported finite expression {other:?}")),
        }
    }

    fn proxy(&mut self, args: &[P<Node>]) -> Result<Value> {
        let [source, handler] = args else {
            return Err("expected Proxy(target, handler)".into());
        };
        let target = self.expr(*source)?.address()?;
        if !matches!(self.heap[target], Object::Record(_))
            || handler.kind() != Kind::ObjectLiteralExpression
        {
            return Err("finite Proxy requires plain record and inline handler".into());
        }
        let mut get = None;
        let mut set = None;
        for &member in handler.as_object_literal_expression().properties().nodes() {
            let trap = match member.kind() {
                Kind::MethodDeclaration
                    if member.as_method_declaration().asterisk_token().is_none() =>
                {
                    member
                }
                Kind::PropertyAssignment => member.as_property_assignment().initializer(),
                _ => return Err("expected synchronous proxy method".into()),
            };
            if !matches!(trap.kind(), Kind::ArrowFunction | Kind::MethodDeclaration)
                || trap.modifiers().is_some()
            {
                return Err("expected synchronous proxy trap".into());
            }
            match id(member.name().ok_or("missing trap name")?)?.as_str() {
                "get" if get.is_none() => get = Some(trap),
                "set" if set.is_none() => set = Some(trap),
                _ => return Err("only unique get and set traps are supported".into()),
            }
        }
        self.spend(self.env.len())?;
        Ok(self.allocate(Object::Proxy { captures: self.env.clone(), target, get, set }))
    }
    fn trap(&mut self, proxy: usize, trap: P<Node>, values: &[Value]) -> Result<Value> {
        if self.depth >= 12 {
            return Err("proxy recursion limit".into());
        }
        let Object::Proxy { captures, .. } = &self.heap[proxy] else { unreachable!() };
        let mut frame = captures.clone();
        let mut names = std::collections::BTreeSet::new();
        for (i, p) in trap.parameters().iter().enumerate() {
            let p = p.as_parameter_declaration();
            let name = id(p.name())?;
            if p.initializer().is_some()
                || p.dot_dot_dot_token().is_some()
                || reserved(&name)
                || !names.insert(name.clone())
            {
                return Err("invalid proxy parameter".into());
            }
            frame.insert(name, self.bindings.len());
            self.bindings.push(values.get(i).cloned().unwrap_or(Value::Undefined));
        }
        self.spend(frame.len())?;
        let saved = std::mem::replace(&mut self.env, frame);
        self.depth += 1;
        let result = self.callback_body(trap.body().ok_or("missing proxy trap body")?);
        self.depth -= 1;
        self.env = saved;
        result
    }
    fn reflect(&mut self, method: &str, args: &[P<Node>]) -> Result<Value> {
        let values = args.iter().map(|&a| self.expr(a)).collect::<Result<Vec<_>>>()?;
        let [Value::Ref(target), Value::Text(field), rest @ ..] = values.as_slice() else {
            return Err("expected record and string key".into());
        };
        if !matches!(self.heap[*target], Object::Record(_)) {
            return Err("Reflect requires plain data".into());
        }
        let place = Place::Field(*target, field_key(field.clone())?);
        match (method, rest) {
            ("get", [] | [_]) => self.read(&place),
            ("set", [v, Value::Ref(receiver)])
                if receiver == target
                    || matches!(self.heap[*receiver],Object::Proxy{target:t,..} if t==*target) =>
            {
                self.write(place, v.clone())?;
                Ok(Value::Bool(true))
            }
            ("set", [v]) => {
                self.write(place, v.clone())?;
                Ok(Value::Bool(true))
            }
            _ => Err("unsupported Reflect operation".into()),
        }
    }
    fn callback_body(&mut self, body: P<Node>) -> Result<Value> {
        if body.kind() == Kind::Block {
            Ok(self.statement(body)?.unwrap_or(Value::Undefined))
        } else {
            self.expr(body)
        }
    }
    fn invoke(&mut self, body: P<Node>, params: &[String], args: &[Value]) -> Result<Value> {
        let mut saved = Vec::new();
        for (name, value) in params.iter().zip(args) {
            saved.push((name.clone(), self.bind(name.clone(), value.clone())));
        }
        let result = self.callback_body(body);
        for (name, value) in saved {
            if let Some(value) = value {
                self.env.insert(name, value);
            } else {
                self.env.remove(&name);
            }
        }
        result
    }
    fn constructor(&mut self, n: P<Node>) -> Result<Value> {
        let ctor = n.as_new_expression();
        let name = id(ctor.expression())?;
        if name == "Proxy" {
            return self.proxy(ctor.arguments().map_or(&[][..], |list| list.nodes()));
        }
        let target = match name.as_str() {
            "Map" => self.allocate(Object::Map(Vec::new())),
            "Set" => self.allocate(Object::Set(Vec::new())),
            _ => return Err("only Map and Set constructors are supported".to_owned()),
        };
        let args = ctor.arguments().map_or(&[][..], |list| list.nodes());
        match args {
            [] => {}
            [arg] => {
                let source = self.expr(*arg)?;
                let Object::Sequence(entries) = &self.heap[source.address()?] else {
                    return Err("expected sequence initializer".to_owned());
                };
                for item in entries.clone() {
                    if name == "Map" {
                        let Object::Sequence(pair) = &self.heap[item.address()?] else {
                            return Err("expected map pair".to_owned());
                        };
                        if pair.len() != 2 {
                            return Err("expected key and value".to_owned());
                        }
                        self.operation(target.address()?, "set", &pair.clone())?;
                    } else {
                        self.operation(target.address()?, "add", &[item])?;
                    }
                }
            }
            _ => return Err("invalid constructor arguments".to_owned()),
        }
        Ok(target)
    }

    fn call(&mut self, n: P<Node>) -> Result<Value> {
        let call = n.as_call_expression();
        if call.expression().kind() != Kind::PropertyAccessExpression
            || call.question_dot_token().is_some()
        {
            return Err("expected a collection method".to_owned());
        }
        let p = call.expression().as_property_access_expression();
        if p.question_dot_token().is_some() {
            return Err("optional method calls are unsupported".to_owned());
        }
        if p.expression().kind() == Kind::Identifier && id(p.expression())? == "Reflect" {
            return self.reflect(&id(p.name())?, call.arguments().nodes());
        }
        let addr = self.expr(p.expression())?.address()?;
        let method = id(p.name())?;
        let args = call.arguments().nodes();
        if matches!(
            method.as_str(),
            "forEach" | "map" | "filter" | "some" | "every" | "find" | "findIndex" | "reduce"
        ) {
            return self.traverse(addr, &method, args);
        }
        let args = args.iter().map(|&a| self.expr(a)).collect::<Result<Vec<_>>>()?;
        self.operation(addr, &method, &args)
    }

    fn operation(&mut self, addr: usize, method: &str, args: &[Value]) -> Result<Value> {
        let cost = match &self.heap[addr] {
            Object::Map(v) => v.len(),
            Object::Set(v) => v.len(),
            Object::Sequence(v) if method == "includes" => v.len(),
            _ => 0,
        };
        self.spend(cost)?;
        match (&mut self.heap[addr], method, args) {
            (Object::Sequence(v), "push", [x]) => {
                v.push(x.clone());
                Ok(Value::Number(v.len() as f64))
            }
            (Object::Sequence(v), "pop", []) => Ok(v.pop().unwrap_or(Value::Undefined)),
            (Object::Sequence(v), "includes", [x]) => {
                Ok(Value::Bool(v.iter().any(|e| e.same_key(x))))
            }
            (Object::Map(v), "clear", []) => {
                v.fill(None);
                Ok(Value::Undefined)
            }
            (Object::Set(v), "clear", []) => {
                v.fill(None);
                Ok(Value::Undefined)
            }
            (Object::Map(v), "set", [k, x]) => {
                if let Some((_, value)) = v.iter_mut().flatten().find(|(e, _)| e.same_key(k)) {
                    *value = x.clone();
                } else {
                    v.push(Some((k.canonical_key(), x.clone())));
                }
                Ok(Value::Ref(addr))
            }
            (Object::Map(v), "get", [k]) => Ok(v
                .iter()
                .flatten()
                .find(|(e, _)| e.same_key(k))
                .map_or(Value::Undefined, |(_, v)| v.clone())),
            (Object::Map(v), "has", [k]) => {
                Ok(Value::Bool(v.iter().flatten().any(|(e, _)| e.same_key(k))))
            }
            (Object::Map(v), "delete", [k]) => {
                let entry =
                    v.iter_mut().find(|slot| slot.as_ref().is_some_and(|(key, _)| key.same_key(k)));
                Ok(Value::Bool(entry.and_then(Option::take).is_some()))
            }
            (Object::Set(v), "add", [k]) => {
                if !v.iter().flatten().any(|e| e.same_key(k)) {
                    v.push(Some(k.canonical_key()));
                }
                Ok(Value::Ref(addr))
            }
            (Object::Set(v), "has", [k]) => {
                Ok(Value::Bool(v.iter().flatten().any(|e| e.same_key(k))))
            }
            (Object::Set(v), "delete", [k]) => {
                let entry =
                    v.iter_mut().find(|slot| slot.as_ref().is_some_and(|key| key.same_key(k)));
                Ok(Value::Bool(entry.and_then(Option::take).is_some()))
            }
            _ => Err(format!("unsupported finite method {method}")),
        }
    }

    fn traverse(&mut self, addr: usize, method: &str, args: &[P<Node>]) -> Result<Value> {
        let reduce = method == "reduce";
        if args.len() != if reduce { 2 } else { 1 }
            || args[0].kind() != Kind::ArrowFunction
            || args[0].modifiers().is_some()
        {
            return Err("expected synchronous callback and explicit reduce seed".to_owned());
        }
        let arrow = args[0];
        let body = arrow.as_arrow_function().body().ok_or("missing arrow body")?;
        let mut params = Vec::new();
        for p in arrow.parameters() {
            let param = p.as_parameter_declaration();
            let name = id(param.name())?;
            if param.initializer().is_some()
                || param.dot_dot_dot_token().is_some()
                || reserved(&name)
                || params.contains(&name)
            {
                return Err("unsupported callback binding".to_owned());
            }
            params.push(name);
        }
        if params.len() > if reduce { 4 } else { 3 } {
            return Err("too many callback parameters".to_owned());
        }
        let mut acc = if reduce { self.expr(args[1])? } else { Value::Undefined };
        if method == "forEach" && matches!(self.heap[addr], Object::Map(_) | Object::Set(_)) {
            let mut cursor = 0;
            while let Some(item) = self.next(addr, &mut cursor)? {
                let (k, v) = if matches!(self.heap[addr], Object::Map(_)) {
                    let Object::Sequence(pair) = &self.heap[item.address()?] else {
                        unreachable!()
                    };
                    (pair[0].clone(), pair[1].clone())
                } else {
                    (item.clone(), item)
                };
                self.invoke(body, &params, &[v, k, Value::Ref(addr)])?;
            }
            return Ok(Value::Undefined);
        }
        let Object::Sequence(items) = &self.heap[addr] else {
            return Err("expected sequence".to_owned());
        };
        let length = items.len();
        let mut result = Vec::new();
        for i in 0..length {
            self.spend(1)?;
            let Object::Sequence(items) = &self.heap[addr] else {
                return Err("lost sequence".to_owned());
            };
            // Length is fixed at method entry, but later element reads see writes.
            let item = match items.get(i).cloned() {
                Some(item) => item,
                None if matches!(method, "find" | "findIndex") => Value::Undefined,
                None if method == "map" => {
                    return Err("sparse map output requires @collections".into());
                }
                None => continue,
            };
            let values = [acc.clone(), item.clone(), Value::Number(i as f64), Value::Ref(addr)];
            let mapped = self.invoke(body, &params, &values[usize::from(!reduce)..])?;
            match method {
                "reduce" => acc = mapped,
                "map" => result.push(mapped),
                "filter" => {
                    if mapped.boolean()? {
                        result.push(item);
                    }
                }
                "some" if mapped.boolean()? => return Ok(Value::Bool(true)),
                "every" if !mapped.boolean()? => return Ok(Value::Bool(false)),
                "find" if mapped.boolean()? => return Ok(item),
                "findIndex" if mapped.boolean()? => return Ok(Value::Number(i as f64)),
                _ => {}
            }
        }
        Ok(match method {
            "forEach" | "find" => Value::Undefined,
            "reduce" => acc,
            "some" => Value::Bool(false),
            "every" => Value::Bool(true),
            "findIndex" => Value::Number(-1.0),
            _ => self.allocate(Object::Sequence(result)),
        })
    }

    fn next(&mut self, addr: usize, cursor: &mut usize) -> Result<Option<Value>> {
        loop {
            self.spend(1)?;
            let index = *cursor;
            *cursor += 1;
            match &self.heap[addr] {
                Object::Sequence(items) => return Ok(items.get(index).cloned()),
                Object::Map(items) => match items.get(index) {
                    None => return Ok(None),
                    Some(None) => {}
                    Some(Some((k, v))) => {
                        return Ok(Some(
                            self.allocate(Object::Sequence(vec![k.clone(), v.clone()])),
                        ));
                    }
                },
                Object::Set(items) => match items.get(index) {
                    None => return Ok(None),
                    Some(None) => {}
                    Some(Some(value)) => return Ok(Some(value.clone())),
                },
                Object::Proxy { .. } | Object::Record(_) => {
                    return Err("plain records are not iterable".to_owned());
                }
            }
        }
    }

    fn statement(&mut self, n: P<Node>) -> Result<Option<Value>> {
        self.spend(1)?;
        match n.kind() {
            Kind::Block => {
                let names = self.env.keys().cloned().collect::<std::collections::BTreeSet<_>>();
                for &stmt in n.as_block().statements().nodes() {
                    if let Some(value) = self.statement(stmt)? {
                        self.env.retain(|name, _| names.contains(name));
                        return Ok(Some(value));
                    }
                }
                self.env.retain(|name, _| names.contains(name));
            }
            Kind::VariableStatement => {
                let decl =
                    n.as_variable_statement().declaration_list().as_variable_declaration_list();
                if !n
                    .as_variable_statement()
                    .declaration_list()
                    .flags()
                    .intersects(tsrs_ast::NodeFlags::Let | tsrs_ast::NodeFlags::Const)
                {
                    return Err("finite bindings require let or const".to_owned());
                }
                for d in decl.declarations().nodes() {
                    let d = d.as_variable_declaration();
                    let name = id(d.name())?;
                    if self.env.contains_key(&name) || reserved(&name) {
                        return Err("shadowed finite binding".to_owned());
                    }
                    let value = self.expr(d.initializer().ok_or("expected initializer")?)?;
                    self.bind(name, value);
                }
            }
            Kind::ExpressionStatement => {
                self.expr(n.as_expression_statement().expression())?;
            }
            Kind::ForOfStatement => {
                let stmt = n.as_for_in_or_of_statement();
                let init = stmt.initializer();
                if stmt.await_modifier().is_some()
                    || init.kind() != Kind::VariableDeclarationList
                    || !init
                        .flags()
                        .intersects(tsrs_ast::NodeFlags::Let | tsrs_ast::NodeFlags::Const)
                {
                    return Err("expected local for-of binding".to_owned());
                }
                let [decl] = init.as_variable_declaration_list().declarations().nodes() else {
                    return Err("expected a single for-of binding".to_owned());
                };
                let name = id(decl.as_variable_declaration().name())?;
                if self.env.contains_key(&name) || reserved(&name) {
                    return Err("invalid loop binding".to_owned());
                }
                let addr = self.expr(stmt.expression())?.address()?;
                let mut cursor = 0;
                while let Some(item) = self.next(addr, &mut cursor)? {
                    self.bind(name.clone(), item);
                    if let Some(result) = self.statement(stmt.statement())? {
                        return Ok(Some(result));
                    }
                    self.env.remove(&name);
                }
            }
            Kind::SwitchStatement => {
                let stmt = n.as_switch_statement();
                let tag = self.expr(stmt.expression())?;
                let clauses = stmt.case_block().as_case_block().clauses().nodes();
                let mut start = None;
                for (i, c) in clauses.iter().enumerate() {
                    if c.kind() == Kind::DefaultClause {
                        start = Some(i);
                    } else if self.expr(c.as_case_clause().expression())? == tag {
                        start = Some(i);
                        break;
                    }
                }
                if let Some(i) = start {
                    for c in &clauses[i..] {
                        let statements = if c.kind() == Kind::DefaultClause {
                            c.as_default_clause().statements().nodes()
                        } else {
                            c.as_case_clause().statements().nodes()
                        };
                        for &step in statements {
                            if step.kind() == Kind::BreakStatement
                                && step.as_break_statement().label().is_none()
                            {
                                return Ok(None);
                            }
                            if step.kind() == Kind::VariableStatement {
                                return Err("wrap case declarations in a block".to_owned());
                            }
                            if let Some(v) = self.statement(step)? {
                                return Ok(Some(v));
                            }
                        }
                    }
                }
            }
            Kind::IfStatement => {
                let stmt = n.as_if_statement();
                if self.expr(stmt.expression())?.boolean()? {
                    return self.statement(stmt.then_statement());
                }
                if let Some(other) = stmt.else_statement() {
                    return self.statement(other);
                }
            }
            Kind::ReturnStatement => {
                return n
                    .as_return_statement()
                    .expression()
                    .map_or(Ok(Some(Value::Undefined)), |x| self.expr(x).map(Some));
            }
            _ => return Err(format!("unsupported finite statement {:?}", n.kind())),
        }
        Ok(None)
    }
}

fn annotated(n: P<Node>, types: &Types<'_>) -> bool {
    !types.annotations(n).is_empty() || n.for_each_child(&mut |c| annotated(c, types))
}
fn specialize(
    body: P<Node>,
    f: &Function,
    i: usize,
    env: &mut BTreeMap<String, Value>,
    fuel: &mut usize,
) -> Result<Vec<Stmt>> {
    if let Some(param) = f.params.get(i) {
        env.insert(param.name.clone(), Value::Bool(true));
        let then_branch = specialize(body, f, i + 1, env, fuel)?;
        env.insert(param.name.clone(), Value::Bool(false));
        let else_branch = specialize(body, f, i + 1, env, fuel)?;
        env.remove(&param.name);
        return Ok(vec![Stmt::If {
            cond: BoolExpr::Var(param.name.clone()),
            then_branch,
            else_branch,
        }]);
    }
    let mut state =
        State { env: BTreeMap::new(), bindings: Vec::new(), heap: Vec::new(), depth: 0, fuel };
    for (name, value) in env.iter() {
        state.bind(name.clone(), value.clone());
    }
    let result =
        state.statement(body)?.ok_or("finite path falls through")?.scalar(f.return_type)?;
    Ok(vec![Stmt::Return(Some(result), f.span)])
}
pub(super) fn lower(body: P<Node>, types: &Types<'_>, f: &Function) -> Result<Vec<Stmt>> {
    if f.params.len() > 8
        || f.params.iter().any(|p| p.ty != Type::Boolean || reserved(&p.name))
        || f.is_async
        || f.heap
        || f.trusted
        || !f.signals.is_empty()
    {
        return Err(
            "@finite requires at most eight boolean inputs and local synchronous state".to_owned()
        );
    }
    if annotated(body, types) {
        return Err("finite contracts belong on the function".to_owned());
    }
    for name in ["Map", "Set", "undefined", "Proxy", "Reflect"] {
        if !builtin(name, types) {
            return Err(format!("shadowed builtin {name}"));
        }
    }
    specialize(body, f, 0, &mut BTreeMap::new(), &mut 100_000)
}
