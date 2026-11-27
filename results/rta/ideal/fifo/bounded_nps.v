Require Export prosa.model.composite.generalized_sporadic.
Require Export prosa.model.composite.wcpd_schedule.
Require Export prosa.model.readiness.basic.
Require Export prosa.model.priority.fifo.
Require Export prosa.model.task.preemption.parameters.
Require Export prosa.analysis.abstract.restricted_supply.search_space.fifo.
Require Import prosa.analysis.facts.model.sbf.ideal.
Require prosa.results.rta.rs.fifo.bounded_nps.

(** * Response-Time Analysis for FIFO Schedulers *)

(** In the following, we derive a response-time analysis for FIFO schedulers,
    assuming a workload of sporadic real-time tasks characterized by arbitrary
    arrival curves executing upon an ideal uniprocessor.

    An earlier version of this analysis appears in Bedarkar et al.,
    _"From Intuition to Coq: A Case Study in Verified Response-Time Analysis
    of FIFO Scheduling"_, RTSS'22. Prosa v0.6 contains a version of the
    formalization that follows the paper. The formalization here has since evolved.
    In particular, we now derive the ideal-uniprocessor bound by specializing
    the FIFO analysis for restricted-supply uniprocessors. *)

Section RTAforFIFOwithArrivalCurves.

  (** ** Defining the System Model *)

  (** Before any formal claims can be stated, an initial setup is needed to
      define the system model under consideration. To this end, we next
      introduce and define the following notions using Prosa's standard
      definitions and behavioral semantics:
      - tasks, jobs, and their parameters,
      - the sequence of job arrivals,
      - worst-case execution time (WCET) and the absence of self-suspensions,
      - the set of tasks under analysis,
      - the FIFO priority policy,
      - a schedule that follows this policy, and finally,
      - the task under analysis. *)

  (** *** Tasks and Jobs  *)

  (** Consider any type of tasks, each characterized by a WCET [task_cost], an arrival
      curve [max_arrivals], and a run-to-completion threshold [task_rtct], ... *)
  Context {Task : TaskType} `{TaskCost Task} `{MaxArrivals Task} `{TaskRunToCompletionThreshold Task}.

  (** ... and any type of jobs associated with these tasks, where each job has
      an arrival time [job_arrival], a cost [job_cost], and an arbitrary
      preemption model indicated by [job_preemptable]. *)
  Context {Job : JobType} `{JobTask Job Task} `{JobArrival Job} `{JobCost Job} `{JobPreemptable Job}.

  (** *** Processor Model *)

  (** Consider an ideal uniprocessor. *)
  #[local] Existing Instance ideal.processor_state.

  (** *** The Workload *)

  (** Consider the task set under analysis ... *)
  Variable ts : TaskSet Task.

  (** ... and a given job arrival sequence of these tasks, ... *)
  Variable arr_seq : arrival_sequence Job.

  (** ... which we assume to follow the generalized sporadic task model. *)
  Hypothesis H_task_model : generalized_sporadic_task_model ts arr_seq.

  (** *** Absence of Self-Suspensions *)

  (** We assume the classic (i.e., Liu & Layland) model of readiness without
      jitter or self-suspensions, wherein [pending] jobs are always ready. *)
  Context {RM : JobReady Job (ideal.processor_state Job)}.
  Hypothesis H_basic_readiness : basic_readiness RM.

  (** *** The Priority Policy *)

  (** This response-time analysis assumes a first-in, first-out (FIFO)
      policy. Jobs that arrive earlier have higher priority. *)
  Context {JLFP : JLFP_policy Job}.
  Hypothesis H_policy_is_FIFO : policy_is_FIFO JLFP.

  (** *** The Schedule and Task Under Analysis *)

  (** With the priority policy in place, consider a work-conserving,
      priority-driven schedule of the given arrival sequence [arr_seq]. *)
  Variable sched : schedule (ideal.processor_state Job).
  Hypothesis H_schedule : work_conserving_priority_driven_schedule arr_seq sched JLFP.

  (** We allow any valid preemption model for this schedule. *)
  Hypothesis H_valid_preemption_model : valid_preemption_model arr_seq sched.

  (** Let [tsk] be any task in [ts] that is to be analyzed. *)
  Variable tsk : Task.
  Hypothesis H_tsk_in_ts : tsk \in ts.

  (** We assume that [tsk] is described by a valid task _run-to-completion
      threshold_. That is, there exists a task parameter [task_rtct] such
      that [task_rtct tsk] is
      - (1) no larger than [tsk]'s WCET, and
      - (2) for any job of task [tsk], the job's run-to-completion threshold
            [job_rtct] is bounded by [task_rtct tsk]. *)
  Hypothesis H_valid_run_to_completion_threshold :
    valid_task_run_to_completion_threshold arr_seq tsk.

  (** ** Bounding the Maximum Busy-Window Length *)

  (** We first bound the busy-window length. A positive length [L]
      suffices if the processor can accommodate the demand from all
      tasks over that interval. *)
  Definition busy_window_recurrence_solution (L : duration) :=
    L > 0 /\ total_request_bound_function ts L <= L.

  (** ** Stating the Response-Time Bound [R] *)

  (** Consider a job arriving at offset [A] from the start of the busy
      window. Under FIFO, later arrivals cannot delay it. We count all
      work released up to and including [A], allowing jobs that arrive
      together to execute ahead of the job under analysis.

      This work must fit by [A + R]. It suffices to check offsets below
      [L] where some task's request bound increases. *)
  Definition rta_recurrence_solution (L R : duration) :=
    forall (A : duration),
      is_in_search_space ts L A ->
      total_request_bound_function ts (A + ε) <= A + R.

  (** ** Soundness of the Response-Time Bound *)

  (** Finally, we apply the FIFO response-time analysis for restricted-supply
      uniprocessors to establish that any such [R] is a sound response-time
      bound for [tsk] on an ideal uniprocessor. *)
  Theorem uniprocessor_response_time_bound_FIFO :
    forall (L : duration),
      busy_window_recurrence_solution L ->
      forall (R : duration),
        rta_recurrence_solution L R ->
        task_response_time_bound arr_seq sched tsk R.
  Proof.
    move=> L BUSY R SOL.
    have @SBF := {| supply_bound_function := id |}.
    apply: rs.fifo.bounded_nps.uniprocessor_response_time_bound_fifo => //.
    - exact: ideal_sbf_valid.
    - by move=> A IN; exists (A + R); split => //.
  Qed.

  (** The preceding theorem [uniprocessor_response_time_bound_FIFO] corresponds
      to Theorem 2 in the paper. The correspondence becomes clearer when referring
      to the definition of [task_response_time_bound], and then in turn to the
      definitions of [job_of_task] and [job_response_time_bound].  *)

End RTAforFIFOwithArrivalCurves.
