Require Export prosa.model.composite.generalized_sporadic.
Require Export prosa.model.composite.wcpd_schedule.
Require Export prosa.analysis.facts.readiness.sequential.
Require Export prosa.model.task.preemption.limited_preemptive.
Require Export prosa.analysis.abstract.restricted_supply.search_space.fp.
Require Import prosa.analysis.facts.model.sbf.ideal.
Require prosa.results.rta.rs.fp.limited_preemptive.

(** * RTA for Limited-Preemptive FP Scheduling on an Ideal Uniprocessor *)

(** In the following, we derive a response-time analysis for fixed-priority
    (FP) scheduling on an ideal uniprocessor. We consider sporadic tasks with
    fixed preemption points characterized by arbitrary arrival curves. *)

Section RTAforFixedPreemptionPointsModelwithArrivalCurves.

  (** ** Defining the System Model *)

  (** *** Tasks and Jobs *)

  (** Consider any type of tasks, each characterized by a worst-case
      execution time [task_cost] and an arrival curve [max_arrivals], ... *)
  Context {Task : TaskType} `{TaskCost Task} `{MaxArrivals Task}.

  (** ... with fixed preemption points that delimit each task's non-preemptive segments, ... *)
  Context `{TaskPreemptionPoints Task}.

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

  (** The preemption points of each job follow the segment layout of its task. *)
  Hypothesis H_valid_model_with_fixed_preemption_points :
    valid_fixed_preemption_points_model arr_seq ts.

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
      Under FP, a lower-priority job may already be executing a
      non-preemptive segment when the window begins. We allow for this
      blocking as well as the demand of tasks of equal or higher priority. *)
  Definition busy_window_recurrence_solution (L : duration) :=
    L > 0 /\ blocking_bound ts tsk + total_hep_request_bound_function_FP ts tsk L <= L.

  (** ** Response-Time Bound *)

  (** Given the busy-window bound [L], consider an arrival offset [A] in
      the search space. We count the work of [tsk] released through [A] and
      the competing work of other tasks of equal or higher priority.

      Once the job reaches its final non-preemptive segment, it can
      finish uninterrupted. We use [F] to bound the time by which it
      has received the first unit of service in that segment. Both
      [A] and [F] are measured from the start of the busy window. *)
  Definition rta_recurrence_solution (L R : duration) :=
    forall (A : duration),
      is_in_search_space tsk L A ->
      exists (F : duration),
        F >= blocking_bound ts tsk
             + (task_request_bound_function tsk (A + ε) - (task_last_nonpr_segment tsk - ε))
             + total_ohep_request_bound_function_FP ts tsk F
        /\ A + R >= F + (task_last_nonpr_segment tsk - ε).

  (** Finally, we apply the FP response-time analysis for restricted-supply
      uniprocessors to establish that any such [R] is a sound response-time
      bound for [tsk] on an ideal uniprocessor. *)
  Theorem uniprocessor_response_time_bound_fp_with_fixed_preemption_points :
    forall (L : duration),
      busy_window_recurrence_solution L ->
      forall (R : duration),
        rta_recurrence_solution L R ->
        task_response_time_bound arr_seq sched tsk R.
  Proof.
    move=> L BUSY R SOL.
    have @SBF := {| supply_bound_function := id |}.
    apply: rs.fp.limited_preemptive.uniprocessor_response_time_bound_limited_fp => //.
    - exact: ideal_sbf_valid.
    - move=> A /SOL [F [WORK FINISH]].
      exists F; split => //; split => //=.
      exact: leq_trans (leq_addr _ _) FINISH.
  Qed.

End RTAforFixedPreemptionPointsModelwithArrivalCurves.
