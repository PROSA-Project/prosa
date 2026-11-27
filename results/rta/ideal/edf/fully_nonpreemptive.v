Require Export prosa.model.composite.generalized_sporadic.
Require Export prosa.model.composite.wcpd_schedule.
Require Export prosa.model.readiness.basic.
Require Export prosa.model.preemption.fully_nonpreemptive.
Require Export prosa.model.task.preemption.fully_nonpreemptive.
Require Export prosa.model.schedule.nonpreemptive.
Require Export prosa.analysis.abstract.restricted_supply.search_space.edf.
Require Import prosa.analysis.facts.model.sbf.ideal.
Require prosa.results.rta.rs.edf.fully_nonpreemptive.

(** * RTA for Fully Non-Preemptive EDF Scheduling on an Ideal Uniprocessor *)

(** In the following, we derive a response-time analysis for
    earliest-deadline-first (EDF) scheduling on an ideal uniprocessor. We
    consider fully non-preemptive sporadic tasks characterized by arbitrary
    arrival curves. *)

Section RTAforFullyNonPreemptiveEDFModelwithArrivalCurves.

  (** ** Defining the System Model *)

  (** *** Tasks and Jobs *)

  (** Consider any type of tasks, each characterized by a worst-case
      execution time [task_cost], a relative deadline [task_deadline], and an
      arrival curve [max_arrivals], ... *)
  Context {Task : TaskType} `{TaskCost Task} `{TaskDeadline Task} `{MaxArrivals Task}.

  (** ... and the jobs they release. For each job, [job_task] identifies
      the task that released it, [job_arrival] its arrival time, and
      [job_cost] its execution cost. *)
  Context {Job : JobType} `{JobTask Job Task} `{JobArrival Job} `{JobCost Job}.

  (** *** Processor Model *)

  (** Consider an ideal uniprocessor ... *)
  #[local] Existing Instance ideal.processor_state.

  (** ... on which each job runs to completion once it starts. *)
  #[local] Existing Instance fully_nonpreemptive_job_model.

  (** A job can block another task for at most its execution cost. *)
  #[local] Existing Instance fully_nonpreemptive_task_model.

  (** *** The Workload *)

  (** Consider the task set under analysis ... *)
  Variable ts : TaskSet Task.

  (** ... and a given job arrival sequence of these tasks, ... *)
  Variable arr_seq : arrival_sequence Job.

  (** ... which we assume to follow the generalized sporadic task model. *)
  Hypothesis H_task_model : generalized_sporadic_task_model ts arr_seq.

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

  (** Once the scheduler selects a job, it lets that job finish. *)
  Hypothesis H_nonpreemptive_sched : nonpreemptive_schedule sched.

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

      Once the job starts, it runs to completion. We use [F] to bound
      the time by which it has received its first unit of service, then
      allow for the remainder of its execution. Both [A] and [F]
      are measured from the start of the busy window. *)
  Definition rta_recurrence_solution (L R : duration) :=
    forall (A : duration),
      is_in_search_space ts tsk L A ->
      exists (F : duration),
        F >= blocking_bound ts tsk A
             + (task_request_bound_function tsk (A + ε) - (task_cost tsk - ε))
             + bound_on_athep_workload ts tsk A F
        /\ A + R >= F + (task_cost tsk - ε).

  (** Finally, we apply the EDF response-time analysis for restricted-supply
      uniprocessors to establish that any such [R] is a sound response-time
      bound for [tsk] on an ideal uniprocessor. *)
  Theorem uniprocessor_response_time_bound_fully_nonpreemptive_edf :
    forall (L : duration),
      busy_window_recurrence_solution L ->
      forall (R : duration),
        rta_recurrence_solution L R ->
        task_response_time_bound arr_seq sched tsk R.
  Proof.
    move=> L BUSY R SOL.
    have @SBF := {| supply_bound_function := id |}.
    apply: rs.edf.fully_nonpreemptive.uniprocessor_response_time_bound_fully_nonpreemptive_edf => //.
    - exact: ideal_sbf_valid.
    - move=> A /SOL [F [WORK FINISH]].
      exists F; split => //; split => //=.
      exact: leq_trans (leq_addr _ _) FINISH.
  Qed.

End RTAforFullyNonPreemptiveEDFModelwithArrivalCurves.
