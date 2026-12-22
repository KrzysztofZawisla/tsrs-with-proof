export { deriveModels, modelHeap } from "./proof-model.mjs";
export type { ModelOptions, ModelValue, ExecutionModel, DerivedModel } from "./proof-model.mjs";

/** Identity numbers are scoped to one heapSession. */
export interface HeapRef { readonly ref: number }
export interface HeapSymbol { readonly symbol: number; readonly description: string | undefined }
export type HeapKey = string | HeapSymbol;
export interface HeapUndefined { readonly kind: "undefined" }
export type HeapNumber = number | { readonly number: "-0" | "NaN" | "Infinity" | "-Infinity" };
export type HeapValue = HeapRef | HeapSymbol | HeapUndefined | HeapNumber | { readonly bigint: string }
    | string | boolean | null;

export type HeapField = {
    readonly key: HeapKey;
    readonly enumerable: boolean;
    readonly configurable: boolean;
} & (
    | { readonly writable: boolean; readonly value: HeapValue }
    | { readonly get: HeapRef | HeapUndefined; readonly set: HeapRef | HeapUndefined }
);

export type ProxyState =
    | { readonly revocable: boolean; readonly revoked: false; readonly target: HeapRef; readonly handler: HeapRef }
    | { readonly revocable: true; readonly revoked: true; readonly target: null; readonly handler: null };

export type HeapNode = {
    readonly id: number;
    readonly fields: readonly HeapField[];
    readonly opaque?: string;
    readonly prototype?: HeapRef | null;
    readonly extensible?: boolean;
    readonly proxy?: ProxyState;
    readonly privateFields?: readonly { readonly brand: HeapRef; readonly values: readonly HeapValue[] }[];
} & (
    | { readonly kind: "Array" }
    | { readonly kind: "Map"; readonly entries: readonly (readonly [HeapValue, HeapValue])[] }
    | { readonly kind: "Set"; readonly entries: readonly HeapValue[] }
    | { readonly kind: "function"; readonly environment?: HeapRef; readonly revoker?: HeapRef }
    | {
        readonly kind: "object";
        readonly time?: HeapNumber;
        readonly bytes?: readonly number[];
        readonly view?: { readonly type: string; readonly buffer: HeapRef; readonly offset: number; readonly length: number };
    }
);

type Encoded<T> = unknown extends T ? HeapValue :
    T extends object ? HeapRef : T extends symbol ? HeapSymbol :
    T extends number ? HeapNumber : T extends bigint ? { readonly bigint: string } :
    T extends undefined ? HeapUndefined : T extends string | boolean | null ? T : HeapValue;

declare const captured: unique symbol;
/** Only an in-memory snapshot from the same session can be restored. */
export interface HeapSnapshot<Roots extends readonly unknown[] = readonly unknown[]> {
    readonly [captured]: Roots;
    readonly roots: { readonly [I in keyof Roots]: Encoded<Roots[I]> };
    readonly nodes: readonly HeapNode[];
}

export type HeapRule = readonly [object] | readonly [object, PropertyKey];
export interface HeapPermissions {
    modifies?: readonly HeapRule[];
    preserves?: readonly HeapRule[];
}
export type HeapChange = { readonly object: number } & (
    | { readonly kind: "field"; readonly key: HeapKey }
    | { readonly kind: "private fields" | "proxy revocation" | "metadata or internal state" | "key order"; readonly key: undefined }
);
export type HeapObservation<Roots extends readonly unknown[], Value> = {
    readonly before: HeapSnapshot<Roots>;
    readonly changes: readonly HeapChange[];
    readonly violations: readonly HeapChange[];
    readonly opaque: readonly number[];
} & (
    | { readonly outcome: "fulfilled"; readonly result: Value; readonly after: HeapSnapshot<[...Roots, Value]> }
    | { readonly outcome: "rejected"; readonly result: unknown; readonly after: HeapSnapshot<[...Roots, unknown]> }
);

/** Class-local operations must allocate a fresh branded instance and access slots directly. */
export interface PrivateAdapter<T extends object, Slots extends readonly unknown[]> {
    allocate: () => T;
    has?: (value: object) => boolean;
    read: (instance: T) => readonly [...Slots];
    write: (instance: T, values: NoInfer<Slots>) => void;
}

type Callable = (...args: never[]) => unknown;
export interface HeapSession {
    snapshot<Roots extends readonly unknown[]>(roots: readonly [...Roots]): HeapSnapshot<Roots>;
    restore<Roots extends readonly unknown[]>(graph: HeapSnapshot<Roots>): [...Roots];
    observe<Roots extends readonly unknown[], R>(
        roots: readonly [...Roots],
        run: () => R,
        permissions?: HeapPermissions,
    ): Promise<HeapObservation<Roots, Awaited<R>>>;
    proxy<T extends object>(target: T, handler: ProxyHandler<T>): T;
    revocable<T extends object>(target: T, handler: ProxyHandler<T>): { proxy: T; revoke: () => void };
    registerPrivate<T extends object, Slots extends readonly unknown[]>(
        ctor: Function & { readonly prototype: T },
        adapter: PrivateAdapter<NoInfer<T>, Slots>,
    ): void;
    /** Capture the frame by reference. Read its cells only when the returned function runs. */
    closure<E extends object, F extends Callable>(environment: E, factory: (frame: E) => F): F;
    trackClosure<E extends object, F extends Callable>(fn: F, environment: E, factory: (frame: E) => NoInfer<F>): F;
}
export function heapSession(): HeapSession;

export type Post = (source: string, job: () => void) => void;
export interface ScheduleScenario<R> {
    finish: () => R;
    checkpoint?: () => unknown;
}
/** Each interleaving calls create with fresh queues. Posted jobs run synchronously. */
export function schedules<R>(create: (post: Post) => ScheduleScenario<R>):
    AsyncGenerator<{ order: string[]; result: Awaited<R> }, void, unknown>;

declare const replayBrand: unique symbol;
export interface ReplayHandle {
    readonly [replayBrand]: "handle";
    readonly index: number;
    readonly threw: boolean;
}
export interface ReplayCheckpoint { readonly [replayBrand]: "checkpoint" }
type Input = ReplayHandle | string | symbol | bigint | number | boolean | undefined | null;
export function replaySession<T extends object>(create: () => T): {
    readonly root: ReplayHandle;
    get(target: ReplayHandle, key: Input): ReplayHandle;
    set(target: ReplayHandle, key: Input, value: Input): ReplayHandle;
    call(fn: ReplayHandle, receiver: Input, ...args: Input[]): ReplayHandle;
    construct(fn: ReplayHandle, ...args: Input[]): ReplayHandle;
    snapshot(): ReplayCheckpoint;
    restore(mark: ReplayCheckpoint): [T, ...unknown[]];
};
