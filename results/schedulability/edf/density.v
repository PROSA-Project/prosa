Require Export prosa.analysis.facts.sporadic.density.
Require Export prosa.model.composite.sporadic_task_model.
Require Export prosa.results.schedulability.edf.pdc.

(** * The EDF Density Test for Sporadic Tasks *)

(** A sporadic task's density ([task_density]) is the share of an ideal
    uniprocessor it would need to finish each job by the earlier of its
    absolute deadline and the next possible release. It is a well-known
    fact that when these share add up to at most one, every job meets
    its deadline under fully preemptive EDF scheduling. Here, we establish
    that fact formally. *)
Section EDFDensity.

  (** ** Defining the System Model *)

  (** To state the density test, we first describe the sporadic tasks and
      their jobs, the ideal uniprocessor on which they run, and when they
      are ready to execute. We then consider a given arbitrary sequence of
      job arrivals and a work-conserving, fully preemptive EDF schedule for
      it, and prove that no deadlines are missed in the EDF schedule. *)

  (** *** Tasks and Jobs *)

  (** Consider sporadic tasks with worst-case execution costs ([task_cost]),
      relative deadlines ([task_deadline]), and minimum inter-arrival times
      ([task_min_inter_arrival_time])... *)
  Context {Task : TaskType} `{TaskCost Task} `{TaskDeadline Task} `{SporadicModel Task}.

  (** ... and the jobs they release, each described by an arrival time
      ([job_arrival]) and an execution cost ([job_cost]). *)
  Context {Job : JobType} `{JobTask Job Task} `{JobArrival Job} `{JobCost Job}.

  (** *** Processor Model *)

  (** Consider an ideal uniprocessor ... *)
  Let PState := ideal.processor_state Job.

  (** ... on which jobs can be preempted at any time. *)
  #[local] Existing Instance fully_preemptive_job_model.

  (** *** Absence of Self-Suspensions *)

  (** We assume the classic (i.e., Liu & Layland) model of readiness without
      jitter or self-suspensions, wherein pending jobs are always ready. *)
  Context {RM : JobReady Job PState}.
  Hypothesis H_basic_readiness : basic_readiness RM.

  (** *** The Workload *)

  (** Consider the task set under analysis ... *)
  Variable ts : TaskSet Task.

  (** ... and any given sequence of jobs it releases. *)
  Variable arr_seq : arrival_sequence Job.

  (** Suppose the releases follow the sporadic task model ... *)
  Hypothesis H_task_model : sporadic_task_model ts arr_seq.

  (** ... and that tasks have positive deadlines. *)
  Hypothesis H_valid_deadlines : valid_relative_deadlines ts.

  (** *** The EDF Schedule *)

  (** We consider earliest-deadline-first (EDF) policy, where a
      job with an earlier absolute deadline has higher priority.
      Ties in absolute deadline may be broken arbitrarily. *)
  Context {JLFP : JLFP_policy Job}.
  Hypothesis H_policy_is_EDF : policy_is_EDF JLFP.

  (** Consider a work-conserving EDF schedule of the given arrival sequence. *)
  Variable sched : schedule PState.
  Hypothesis H_schedule : work_conserving_priority_driven_schedule arr_seq sched JLFP.

  (** ** The Density Test *)

  (** The total density provides a sufficient schedulability test: If
      the task densities sum to at most one, then every job meets its
      deadline under work-conserving, fully preemptive EDF on an ideal
      uniprocessor. *)
  Theorem edf_taskset_schedulable_if_total_density_at_most_one :
    (total_density ts <= 1)%R ->
    taskset_schedulable arr_seq sched ts.
  Proof.
    move=> DENSITY.
    apply: edf_taskset_schedulable_if_processor_demand_bounded => //.
    exact: total_dbf_density_bound.
  Qed.

End EDFDensity.
