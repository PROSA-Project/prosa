# RTAs for EDF on Ideal Uniprocessors

The following response-time analyses assume a work-conserving earliest-deadline-first (EDF) scheduler and support arbitrary arrival curves and arbitrary deadlines. They assume the basic Liu & Layland readiness model. Each job is ready to execute from arrival until completion, which excludes release jitter and self-suspensions.

Each analysis specializes the corresponding [restricted-supply EDF analysis](../../rs/edf) to an ideal uniprocessor. Under EDF, a job with an earlier absolute deadline has higher priority. The preemption model determines when a job with a later deadline can block it.

### EDF RTA for Fully Preemptive Jobs

The RTA in [`fully_preemptive`](./fully_preemptive.v) covers the classic fully preemptive Liu & Layland model. Only jobs with absolute deadlines no later than the analyzed job's deadline can delay its completion.

### EDF RTA for Fully Non-Preemptive Jobs

In [`fully_nonpreemptive`](./fully_nonpreemptive.v), each job forms a single non-preemptive segment. A job with a later deadline that is already executing can delay the analyzed job's start. Once the analyzed job starts, it runs to completion.

### EDF RTA for Floating Non-Preemptive Sections

The RTA in [`floating_nonpreemptive`](./floating_nonpreemptive.v) covers jobs with non-preemptive segments of bounded length whose positions may vary between jobs. Each task's maximum segment length bounds how long one of its jobs can block a job with an earlier deadline.

### EDF RTA for Limited-Preemptive Tasks

The RTA in [`limited_preemptive`](./limited_preemptive.v) covers tasks whose non-preemptive segments are separated by fixed preemption points. Once the analyzed job starts its final segment, it runs to completion. The analysis uses the length of that segment to bound the remaining execution.
