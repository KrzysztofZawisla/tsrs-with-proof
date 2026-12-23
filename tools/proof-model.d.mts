export interface ModelOptions {
    bin?: string;
    entry?: string;
    args?: unknown[];
    workers?: string[];
    shared?: number[];
    allBooleans?: boolean;
    limit?: number;
}
export type ModelValue = string | boolean | number | null | { ref: number } |
    { primitive: "undefined" } | { number: "-0" | "NaN" | "Infinity" | "-Infinity" };
export interface ExecutionModel {
    kind: "execution";
    entry: string;
    steps: number;
    inputs: ModelValue[];
    bindings: Record<string, ModelValue>;
    result: ModelValue;
    threw: boolean;
    nodes: Record<number, {
        kind: "builtin" | "function" | "record" | "array" | "map" | "set" | "promise";
        line?: number;
        fields: Record<string, ModelValue>;
        length?: number;
        getters?: Record<string, ModelValue>;
        entries?: ModelValue[] | [ModelValue, ModelValue][];
    }>;
    events: Array<{ kind: string; line?: number; [field: string]: unknown }>;
    promises: Array<{ id: number; state: "pending" | "fulfilled" | "rejected"; value: ModelValue }>;
}
interface QueueGrammar {
    queue: string[];
    rules: Record<string, string[]>;
    drains: boolean;
    abstractStates: number | null;
}
interface WorkerModel {
    kind: "workers";
    agents: Record<string, Array<{ op: string; view: string; index: number; args: (string | number)[]; into?: string; line: number }>>;
    shared: number[];
    graph: {
        complete: boolean;
        states: Array<{ shared: number[]; vars: Record<string, string | number>; queues: Record<string, string[]> }>;
        edges: Array<Array<{ source: string; job: string; to: number }>>;
    };
    completion: { holds: boolean | null; reason?: string; trace?: unknown[] };
}
export type DerivedModel =
    | ({ status: "modeled"; fifo?: QueueGrammar } & ExecutionModel)
    | { status: "modeled"; kind: "boolean-domain"; entry: string; cases: ExecutionModel[] }
    | { status: "modeled"; kind: "fifo"; entry: string; fifo: QueueGrammar }
    | ({ status: "modeled" | "inconclusive" } & WorkerModel)
    | { status: "inconclusive"; kind?: never; reason: string; location?: { line: number; column: number } };
export function deriveModels(file: string, options?: ModelOptions): DerivedModel;
export function modelHeap(model: ExecutionModel, roots?: ModelValue[]): unknown[];
