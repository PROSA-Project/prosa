Require Export prosa.model.schedule.work_conserving.
Require Export prosa.model.schedule.limited_preemptive.
Require Export prosa.model.schedule.priority_driven.
Require Import prosa.analysis.facts.behavior.completion.

(** * Work-Conserving Priority-Driven Schedules *)

(** A work-conserving, priority-driven scheduler chooses among ready jobs
    according to their priorities whenever the preemption model permits a choice. *)
Section WorkConservingPriorityDrivenSchedule.

  (** Consider jobs with arrival times and execution costs ... *)
  Context {Job : JobType} `{JobArrival Job} `{JobCost Job}.

  (** ... on any kind of processor, with given readiness and preemption models. *)
  Context {PState : ProcessorState Job} `{!JobReady Job PState} `{JobPreemptable Job}.

  (** Consider a job arrival sequence, a schedule, and a priority policy. *)
  Variable arr_seq : arrival_sequence Job.
  Variable sched : schedule PState.
  Variable policy : JLDP_policy Job.

  (** We say that the schedule [sched] is a _work-conserving, priority-driven schedule_
      of the given arrival sequence [arr_seq] if the schedule
      (1) contains only jobs from the given arrival sequence,
      (2) executes those jobs only when they are ready,
      (3) keeps every core occupied whenever a ready job is waiting,
      (4) lets jobs in nonpreemptive segments continue to execute, and
      (5) whenever a scheduled job is preemptable, its priority is at least as high as
          that of every ready job waiting to run. *)
  Definition work_conserving_priority_driven_schedule :=
    jobs_come_from_arrival_sequence sched arr_seq
    /\ respects_job_readiness sched
    /\ work_conserving arr_seq sched
    /\ schedule_respects_preemption_model arr_seq sched
    /\ respects_JLDP_policy arr_seq sched policy.

  (** To aid with proof automation, we note a couple of trivial facts. *)

  (** Every scheduled job belongs to the arrival sequence. *)
  Fact work_conserving_priority_driven_schedule_from_arrivals :
    work_conserving_priority_driven_schedule -> jobs_come_from_arrival_sequence sched arr_seq.
  Proof. by move=> SCHED; apply SCHED. Qed.

  (** Every scheduled job is ready to execute. *)
  Fact work_conserving_priority_driven_schedule_respects_readiness :
    work_conserving_priority_driven_schedule -> respects_job_readiness sched.
  Proof. by move=> SCHED; apply SCHED. Qed.

  (** A ready job has already arrived and still needs service. Together
      with membership in the arrival sequence, this gives schedule validity. *)
  Fact work_conserving_priority_driven_schedule_is_a_valid_schedule_of_arrivals :
    work_conserving_priority_driven_schedule -> valid_schedule_of_arrivals sched arr_seq.
  Proof.
    move=> SCHED; apply: respects_job_readiness_implies_valid_schedule_of_arrivals.
    - exact: work_conserving_priority_driven_schedule_from_arrivals.
    - exact: work_conserving_priority_driven_schedule_respects_readiness.
  Qed.

  (** Every core executes a job while a ready job is waiting. *)
  Fact work_conserving_priority_driven_schedule_work_conserving :
    work_conserving_priority_driven_schedule -> work_conserving arr_seq sched.
  Proof. by move=> SCHED; apply SCHED. Qed.

  (** Jobs can be preempted only where their preemption model permits it. *)
  Fact work_conserving_priority_driven_schedule_respects_preemption_model :
    work_conserving_priority_driven_schedule -> schedule_respects_preemption_model arr_seq sched.
  Proof. by move=> SCHED; apply SCHED. Qed.

  (** The priority policy governs the choice at preemption points. *)
  Fact work_conserving_priority_driven_schedule_respects_policy :
    work_conserving_priority_driven_schedule -> respects_JLDP_policy arr_seq sched policy.
  Proof. by move=> SCHED; apply SCHED. Qed.

End WorkConservingPriorityDrivenSchedule.

(** Make the individual schedule guarantees available to proof automation. *)
Global Hint Immediate
  work_conserving_priority_driven_schedule_from_arrivals
  work_conserving_priority_driven_schedule_respects_readiness
  work_conserving_priority_driven_schedule_is_a_valid_schedule_of_arrivals
  work_conserving_priority_driven_schedule_work_conserving
  work_conserving_priority_driven_schedule_respects_preemption_model
  work_conserving_priority_driven_schedule_respects_policy
  : basic_rt_facts.

(** FP and JLFP policy compliance both reduce to JLDP policy compliance,
    so the same fact also serves these two common cases. *)
Global Hint Unfold respects_FP_policy respects_JLFP_policy : basic_rt_facts.
