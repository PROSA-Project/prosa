# RTAs for Fixed-Priority Scheduling on Ideal Uniprocessors

The following response-time analyses assume a work-conserving fixed-priority scheduler and support arbitrary arrival curves and arbitrary deadlines. In the four preemption models below, tasks are sequential. A pending job becomes ready as soon as all earlier jobs of its task have completed and stays ready until completion. This excludes release jitter and self-suspensions.

Each of the four analyses specializes the corresponding [restricted-supply FP analysis](../../rs/fp) to an ideal uniprocessor. What differs among them is when a lower-priority job can block the task under analysis and when the analyzed job can finish uninterrupted.

### FP RTA for Fully Preemptive Jobs

The RTA in [`fully_preemptive`](./fully_preemptive.v) covers the classic fully preemptive Liu & Layland model. A lower-priority job can be preempted immediately, so only work from tasks of equal or higher priority enters the response-time bound.

### FP RTA for Fully Non-Preemptive Jobs

In [`fully_nonpreemptive`](./fully_nonpreemptive.v), each job forms a single non-preemptive segment. A lower-priority job already in progress can delay the analyzed job. Once the analyzed job starts, it runs to completion.

### FP RTA for Floating Non-Preemptive Sections

The RTA in [`floating_nonpreemptive`](./floating_nonpreemptive.v) applies when non-preemptive sections can occur at unpredictable points in a job's execution. A bound on their length suffices to bound blocking by a lower-priority job.

### FP RTA for Limited-Preemptive Tasks

The RTA in [`limited_preemptive`](./limited_preemptive.v) applies when each task has a fixed sequence of non-preemptive segments separated by preemption points. Once the analyzed job starts its final segment, it runs to completion. The analysis uses the length of that segment to bound the remaining execution.

### FP RTA for Fully Preemptive Jobs with Computed Fixpoints

The fully preemptive RTA accepts a busy-window bound and a response-time bound obtained by any method that satisfies its recurrence conditions. The refinement in [`comp.fully_preemptive`](./comp/fully_preemptive.v) computes them via the fixpoint searches in [`prosa.util.fixpoint`](../../../../util/fixpoint.v). The first search finds the busy-window bound. The second takes the largest fixpoint over the relevant arrival offsets. If both searches succeed, that maximum is a response-time bound.

### FP RTA for Non-Sequential Tasks with Bounded Priority Inversions

The RTA in [`nonseq.bounded_pi`](./nonseq/bounded_pi.v) allows jobs of the same task to execute out of arrival order. A later job can therefore interfere with an earlier one, and the analysis accounts for that work explicitly. It takes a bound on the duration of priority inversion as an input, regardless of its cause.
