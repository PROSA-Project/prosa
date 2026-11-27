Require Export prosa.model.composite.generalized_sporadic.
Require Export prosa.model.composite.wcpd_schedule.
Require Export prosa.model.readiness.basic.
Require Export prosa.model.task.preemption.floating_nonpreemptive.
Require Export prosa.analysis.abstract.restricted_supply.search_space.edf.
Require Import prosa.analysis.facts.model.sbf.ideal.
Require prosa.results.rta.rs.edf.floating_nonpreemptive.

(** * RTA for EDF Scheduling with Floating Non-Preemptive Regions on an Ideal Uniprocessor *)

(** In the following, we derive a response-time analysis for
    earliest-deadline-first (EDF) scheduling on an ideal uniprocessor. We
    consider sporadic tasks with floating non-preemptive regions
    characterized by arbitrary arrival curves. *)

Section RTAforModelWithFloatingNonpreemptiveRegionsWithArrivalCurves.

  (** ** Defining the System Model *)

  (** *** Tasks and Jobs *)

  (** Consider any type of tasks, each characterized by a worst-case
      execution time [task_cost], a relative deadline [task_deadline], and an
      arrival curve [max_arrivals], ... *)
  Context {Task : TaskType} `{TaskCost Task} `{TaskDeadline Task} `{MaxArrivals Task}.

  (** ... with a bound on the length of each task's non-preemptive segments, ... *)
  Context `{TaskMaxNonpreemptiveSegment Task}.

  (** ... and the jobs they release. For each job, [job_task] identifies
      the task that released it, [job_arrival] its arrival time, and
      [job_cost] its execution cost. *)
  Context {Job : JobType} `{JobTask Job Task} `{JobArrival Job} `{JobCost Job}.

  (** Each job has preemption points that indicate where it may be interrupted. *)
  Context `{JobPreemptionPoints Job}.

  (** *** Processor Model *)

  (** Consider an ideal uniprocessor ... *)
  #[local] Existing Instance ideal.processor_state.

  (** ... on which jobs can be preempted only at their preemption points. *)
  #[local] Existing Instance limited_preemptive_job_model.

  (** *** The Workload *)

  (** Consider the task set under analysis ... *)
  Variable ts : TaskSet Task.

  (** ... and a given job arrival sequence of these tasks, ... *)
  Variable arr_seq : arrival_sequence Job.

  (** ... which we assume to follow the generalized sporadic task model. *)
  Hypothesis H_task_model : generalized_sporadic_task_model ts arr_seq.

  (** The segments of each job respect its task's bound, even when
      preemption points vary from job to job. *)
  Hypothesis H_valid_task_model_with_floating_nonpreemptive_regions :
    valid_model_with_floating_nonpreemptive_regions arr_seq ts.

  (** *** Absence of Self-Suspensions *)

  (** We assume that jobs never self-suspend. A job is ready to execute
      whenever it has arrived and still has work to do. *)
  Context {RM : JobReady Job (ideal.processor_state Job)}.
  Hypothesis H_basic_readiness : basic_readiness RM.

  (** *** The Priority Policy *)

  (** We assume a job-level EDF policy. Jobs with earlier absolute deadlines
      have higher priority. *)
  Context {JLFP : JLFP_policy Job}.
  Hypothesis H_policy_is_EDF : policy_is_EDF JLFP.

  (** *** The Schedule and Task Under Analysis *)

  (** With the priority policy in place, consider a schedule of the given
      arrival sequence [arr_seq] ... *)
  Variable sched : schedule (ideal.processor_state Job).

  (** ... that is work-conserving and respects EDF. *)
  Hypothesis H_schedule : work_conserving_priority_driven_schedule arr_seq sched JLFP.

  (** Let [tsk] be the task in [ts] under analysis. *)
  Variable tsk : Task.
  Hypothesis H_tsk_in_ts : tsk \in ts.

  (** ** Maximum Length of a Busy Interval *)

  (** We first require a bound on the maximum busy-window length. To this
      end, let [L] be a positive solution of the busy-interval recurrence.
      Under EDF, the total request bound of the task set accounts for
      all work that can keep the processor busy throughout the interval. *)
  Definition busy_window_recurrence_solution (L : duration) :=
    L > 0 /\ total_request_bound_function ts L <= L.

  (** ** Response-Time Bound *)

  (** Given the busy-window bound [L], consider an arrival offset [A] in
      the search space. The job's deadline relative to the start of the busy
      window determines which jobs can compete with it under EDF.

      We bound completion by [F], allowing for an initial non-preemptive
      segment of a lower-priority job. Both [A] and [F] are measured
      from the start of the busy window. *)
  Definition rta_recurrence_solution (L R : duration) :=
    forall (A : duration),
      is_in_search_space ts tsk L A ->
      exists (F : duration),
        F >= blocking_bound ts tsk A
             + task_request_bound_function tsk (A + ε)
             + bound_on_athep_workload ts tsk A F
        /\ A + R >= F.

  (** Finally, we apply the EDF response-time analysis for restricted-supply
      uniprocessors to establish that any such [R] is a sound response-time
      bound for [tsk] on an ideal uniprocessor. *)
  Theorem uniprocessor_response_time_bound_edf_with_floating_nonpreemptive_regions :
    forall (L : duration),
      busy_window_recurrence_solution L ->
      forall (R : duration),
        rta_recurrence_solution L R ->
        task_response_time_bound arr_seq sched tsk R.
  Proof.
    move=> L BUSY R SOL.
    have @SBF := {| supply_bound_function := id |}.
    apply: rs.edf.floating_nonpreemptive.uniprocessor_response_time_bound_floating_edf => //.
    exact: ideal_sbf_valid.
  Qed.

End RTAforModelWithFloatingNonpreemptiveRegionsWithArrivalCurves.
