export interface TaskQueueOptions<Source extends string = string, Event extends string = string> {
    /** Prefix of task source choices. Remaining choices use the first ready source. */
    order?: readonly Source[];
    /** Event source names delivered in order by run(). */
    events?: readonly Event[];
}

/** Jobs run synchronously. Their return values are ignored. */
export interface TaskQueue<Source extends string = string, Event extends string = string> {
    readonly resolveWhen: (condition: boolean, value: boolean) => void;
    readonly rejectWhen: (condition: boolean) => void;
    readonly result: () => Promise<boolean>;
    readonly post: (source: Source, callback: () => void) => void;
    readonly microtask: (callback: () => void) => void;
    readonly on: (source: Event, callback: () => void) => void;
    readonly drain: () => void;
    readonly untilSettled: () => void;
    readonly run: () => void;
}

export function taskQueue<Source extends string = string, Event extends string = string>(
    options?: TaskQueueOptions<NoInfer<Source>, NoInfer<Event>>,
): TaskQueue<Source, Event>;
