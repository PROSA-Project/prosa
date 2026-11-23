Require Export prosa.behavior.all.

(** * Definition of Work Conservation *)

(** In this module, we define work conservation for any processor and job
    readiness model. Whenever a job is backlogged (i.e., ready and not
    executing), every core must execute a job. The readiness model determines
    when jobs affected by jitter or self-suspensions can be scheduled. *)

Section WorkConserving.
  (** Consider any type of jobs... *)
  Context {Job : JobType}.

  (** ... with arrival times and costs ... *)
  Context `{JobArrival Job}.
  Context `{JobCost Job}.

  (** ... and any kind of processor model. *)
  Context {PState : ProcessorState Job}.

  (** Further, allow for any notion of job readiness. *)
  Context {jr : JobReady Job PState}.

  (** Given an arrival sequence and a schedule ... *)
  Variable arr_seq : arrival_sequence Job.
  Variable sched : schedule PState.

  (** ... we say that a schedule is _work-conserving_ iff whenever a job from
      [arr_seq] is backlogged, every core executes some job. This condition
      does not prescribe which jobs are selected and is intentionally
      silent on the matter of job priority (which is covered by the
      policy-compliance and priority-inversion definitions). *)
  Definition work_conserving :=
    forall j t,
      arrives_in arr_seq j ->
      backlogged sched j t ->
      forall (c : Core),
        exists j_other,
          scheduled_on j_other (sched t) c.

  (** Related to this, we define the set of all jobs that are backlogged at a
      given time [t], i.e., the set of jobs that could be scheduled, and which
      a work-conserving scheduler must hence consider. *)
  Definition jobs_backlogged_at (t : instant) : seq Job :=
    [seq j <- arrivals_up_to arr_seq t | backlogged sched j t].

End WorkConserving.
