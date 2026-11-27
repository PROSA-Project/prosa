Require Export prosa.model.composite.generalized_sporadic.
Require Export prosa.model.composite.wcpd_schedule.
Require Export prosa.analysis.facts.readiness.sequential.
Require Export prosa.model.preemption.fully_preemptive.
Require Export prosa.analysis.abstract.restricted_supply.search_space.fp.
Require Import prosa.analysis.facts.model.sbf.ideal.
Require prosa.results.rta.rs.fp.fully_preemptive.

(** * RTA for Fully Preemptive FP Scheduling on an Ideal Uniprocessor *)

(** In the following, we derive a response-time analysis for fixed-priority
    (FP) scheduling on an ideal uniprocessor. We consider fully preemptive
    sporadic tasks characterized by arbitrary arrival curves. *)

Section RTAforFullyPreemptiveFPModelwithArrivalCurves.

  (** ** Defining the System Model *)

  (** *** Tasks and Jobs *)

  (** Consider any type of tasks, each characterized by a worst-case
      execution time [task_cost] and an arrival curve [max_arrivals], ... *)
  Context {Task : TaskType} `{TaskCost Task} `{MaxArrivals Task}.

  (** ... and the jobs they release. For each job, [job_task] identifies
      the task that released it, [job_arrival] its arrival time, and
      [job_cost] its execution cost. *)
  Context {Job : JobType} `{JobTask Job Task} `{JobArrival Job} `{JobCost Job}.

  (** *** Processor Model *)

  (** Consider an ideal uniprocessor ... *)
  #[local] Existing Instance ideal.processor_state.

  (** ... on which all jobs are fully preemptive. *)
  #[local] Existing Instance fully_preemptive_job_model.

  (** *** The Workload *)

  (** Consider the task set under analysis ... *)
  Variable ts : TaskSet Task.

  (** ... and a given job arrival sequence of these tasks, ... *)
  Variable arr_seq : arrival_sequence Job.

  (** ... which we assume to follow the generalized sporadic task model. *)
  Hypothesis H_task_model : generalized_sporadic_task_model ts arr_seq.

  (** *** Sequential Tasks Without Self-Suspensions *)

  (** We assume that tasks are sequential and their jobs never self-suspend.
      A pending job becomes ready as soon as all earlier jobs of its task
      have finished and stays ready until it finishes. *)
  Context {RM : JobReady Job (ideal.processor_state Job)}.
  Hypothesis H_basic_sequential_readiness : basic_sequential_readiness RM arr_seq.

  (** *** The Priority Policy *)

  (** This response-time analysis assumes a task-level fixed-priority policy [FP].
      Each job inherits the priority of its task. *)
  Context {FP : FP_policy Task}.

  (** We assume that the higher-or-equal priority relation on tasks is
      reflexive ... *)
  Hypothesis H_priority_is_reflexive : reflexive_task_priorities FP.

  (** ... and transitive. *)
  Hypothesis H_priority_is_transitive : transitive_task_priorities FP.

  (** *** The Schedule and Task Under Analysis *)

  (** With the priority policy in place, consider a schedule of the given
      arrival sequence [arr_seq] ... *)
  Variable sched : schedule (ideal.processor_state Job).

  (** ... that is work-conserving and respects [FP]. *)
  Hypothesis H_schedule : work_conserving_priority_driven_schedule arr_seq sched FP.

  (** Let [tsk] be the task in [ts] under analysis. *)
  Variable tsk : Task.
  Hypothesis H_tsk_in_ts : tsk \in ts.

  (** ** Maximum Length of a Busy Interval *)

  (** We first require a bound on the maximum busy-window length. To this
      end, let [L] be a positive solution of the busy-interval recurrence.
      Under fully preemptive FP scheduling, only work of equal or higher
      priority can delay a job of [tsk]. If the processor can accommodate
      all such demand within [L], then [L] bounds the busy-window length. *)
  Definition busy_window_recurrence_solution (L : duration) :=
    L > 0 /\ total_hep_request_bound_function_FP ts tsk L <= L.

  (** ** Response-Time Bound *)

  (** Given the busy-window bound [L], consider an arrival offset [A] in
      the search space. We count the workload of [tsk] released up to and
      including [A], together with the competing workload from other tasks
      of equal or higher priority up to [F]. Both offsets are measured
      from the start of the busy window.

      For [R] to bound the response time, it suffices that for each such
      [A] the recurrence has a solution [F] no later than [A + R]. *)
  Definition rta_recurrence_solution (L R : duration) :=
    forall (A : duration),
      is_in_search_space tsk L A ->
      exists (F : duration),
        F >= task_request_bound_function tsk (A + ε)
             + total_ohep_request_bound_function_FP ts tsk F
        /\ A + R >= F.

  (** Finally, we apply the FP response-time analysis for restricted-supply
      uniprocessors to establish that any such [R] is a sound response-time
      bound for [tsk] on an ideal uniprocessor. *)
  Theorem uniprocessor_response_time_bound_fully_preemptive_fp :
    forall (L : duration),
      busy_window_recurrence_solution L ->
      forall (R : duration),
        rta_recurrence_solution L R ->
        task_response_time_bound arr_seq sched tsk R.
  Proof.
    move=> L BUSY R SOL.
    have @SBF := {| supply_bound_function := id |}.
    apply: rs.fp.fully_preemptive.uniprocessor_response_time_bound_fully_preemptive_fp => //.
    exact: ideal_sbf_valid.
  Qed.

End RTAforFullyPreemptiveFPModelwithArrivalCurves.
