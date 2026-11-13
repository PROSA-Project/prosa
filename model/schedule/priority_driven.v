Require Export prosa.model.priority.classes.
Require Export prosa.model.schedule.preemption_time.

(** * Priority-Driven Schedules *)

(** In the following, we define a generic notion of priority-policy compliance
    for any generic processor model. The definition is also generic over all
    preemption models and uses the notion of non-preemptive segments and
    preemption times to express when jobs can be preempted.

    We say a priority-policy is respected if every scheduled job that is
    preemptable has priority at least as high as that of every backlogged job.

    The main definition is stated for JLDP policies. For JLFP and FP
    policies, we provide wrappers using the canonical conversions in
    [model.priority.coercion]. *)

Section Priority.

  (** Consider any type of tasks ... *)
  Context {Task : TaskType}.

  (**  ... and any type of jobs associated with these tasks. *)
  Context {Job : JobType}.
  Context `{JobTask Job Task}.

  (** Suppose jobs have an arrival time, a cost, ... *)
  Context `{JobArrival Job}.
  Context `{JobCost Job}.

  (** ... and consider any processor model, preemption model, and notion of
          readiness. *)
  Context {PState : ProcessorState Job}.
  Context `{JobPreemptable Job}.
  Context {jr : JobReady Job PState}.

  (** Given any job arrival sequence... *)
  Variable arr_seq : arrival_sequence Job.

  (** ...and any schedule of these jobs, *)
  Variable sched : schedule PState.

  (** we say that a JLDP policy is respected if every scheduled job that
      is preemptable has priority at least as high as that of every backlogged
      job from the arrival sequence. We check whether the scheduled job
      can be preempted using its service before time [t].
      We define three separate notions of priority policy compliance
      based on the three types of scheduling policies : [JLDP]... *)
  Definition respects_JLDP_policy_at_preemption_point (policy : JLDP_policy Job) :=
    forall j j_hp t,
      arrives_in arr_seq j ->
      backlogged sched j t ->
      scheduled_at sched j_hp t ->
      job_preemptable j_hp (service sched j_hp t) ->
      hep_job_at t j_hp j.

  (** ... [JLFP], and... *)
  Definition respects_JLFP_policy_at_preemption_point (policy : JLFP_policy Job) :=
    respects_JLDP_policy_at_preemption_point policy.

  (** ... [FP]. *)
  Definition respects_FP_policy_at_preemption_point (policy : FP_policy Task) :=
    respects_JLDP_policy_at_preemption_point (fp_to_jlfp policy).

End Priority.
