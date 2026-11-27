Require Export prosa.util.fixpoint.
Require Export prosa.results.rta.ideal.fp.fully_preemptive.

(** * RTA for Fully Preemptive FP Scheduling with Computed Fixpoints *)

(** This module refines the general response-time bound for fully preemptive
    fixed-priority scheduling in
    [prosa.results.rta.ideal.fp.fully_preemptive]. The general result
    accepts a busy-window bound [L] and a response-time bound [R] found
    by any method, provided they satisfy the respective recurrence conditions.
    Here we use the bounded fixpoint searches from [prosa.util.fixpoint].
    The first finds [L]. The second searches for a fixpoint at each
    relevant arrival offset and takes the largest of these as [R].
    We prove that whenever both searches succeed, [R] bounds the task's
    response time. *)

(** ** Problem Setup and Analysis Context *)

(** We use the same workload model and ideal processor assumption as the general analysis. *)
Section RTAforFullyPreemptiveFPModelwithArrivalCurves.
  (** We assume ideal uniprocessor schedules. *)
  #[local] Existing Instance ideal.processor_state.

  (** Consider any type of tasks characterized by WCETs ... *)
  Context {Task : TaskType} `{TaskCost Task}.

  (** ... and the jobs they release. For each job, [job_task] identifies
      the task that released it, [job_arrival] its arrival time, and
      [job_cost] its execution cost. *)
  Context {Job : JobType} `{JobTask Job Task} `{JobArrival Job} `{JobCost Job}.

  (** A job can be preempted at any instant. *)
  #[local] Existing Instance fully_preemptive_job_model.

  (** Consider the task set under analysis ... *)
  Variable ts : TaskSet Task.

  (** ... and the jobs it releases. *)
  Variable arr_seq : arrival_sequence Job.

  (** We assume that the tasks in [ts] follow the generalized sporadic task model. *)
  Context `{MaxArrivals Task}.
  Hypothesis H_task_model : generalized_sporadic_task_model ts arr_seq.

  (** Let [tsk] be any task in [ts] that is to be analyzed. *)
  Variable tsk : Task.
  Hypothesis H_tsk_in_ts : tsk \in ts.

  (** We assume that tasks are sequential and their jobs never self-suspend.
      A pending job becomes ready as soon as all earlier jobs of its task
      have finished and stays ready until it finishes. *)
  Context {RM : JobReady Job (ideal.processor_state Job)}.
  Hypothesis H_basic_sequential_readiness : basic_sequential_readiness RM arr_seq.

  (** Next, consider any valid ideal uniprocessor schedule of this arrival sequence ... *)
  Variable sched : schedule (ideal.processor_state Job).
  Hypothesis H_valid_schedule_of_arrivals : valid_schedule_of_arrivals sched arr_seq.

  (** ... in which jobs execute only if they are ready. *)
  Hypothesis H_respects_job_readiness : respects_job_readiness sched.

  (** Finally, we assume that the schedule is work-conserving ... *)
  Hypothesis H_work_conserving : work_conserving arr_seq sched.

  (** ... and that it respects a reflexive and transitive task-level fixed-priority
      policy [FP]. *)
  Context {FP : FP_policy Task}.
  Hypothesis H_priority_is_reflexive : reflexive_task_priorities FP.
  Hypothesis H_priority_is_transitive : transitive_task_priorities FP.
  Hypothesis H_respects_policy :
    respects_FP_policy arr_seq sched FP.

  (** ** Computation of the Fixpoints *)

  (** In the following, we introduce the bound on the maximum busy-window length
      [L] and the response-time bound [R] and assume that they have been
      calculated using the tools provided by [util.fixpoint]. *)

  (** Let [h] denote the horizon for the fixpoint search, i.e., an upper bound
      on the maximum relevant fixpoint. Practically speaking, this is the
      threshold at which the fixpoint search is aborted and ends in failure.
      Since we assume in the following that the fixpoint search terminated
      successfully, it implies that [h] was chosen to be "sufficiently large";
      it may hence be safely ignored in the following. *)
  Variable h : nat.

  (** We let [L] denote the bound on the maximum busy-window length ... *)
  Variable L : duration.

  (** ... and assume that it has been found by means of a successful fixpoint
      search. *)
  Hypothesis H_L_is_fixpoint :
    Some L = find_fixpoint (total_hep_request_bound_function_FP ts tsk) h.

  (** We let [R] denote [tsk]'s response-time bound ... *)
  Variable R : duration.

  (** ... and assume that it has been found by means of finding the maximum
          among the fixpoints for each element in the search space with regard
          to the following [recurrence] function. *)
  Let recurrence A F := task_request_bound_function tsk (A + ε)
                        + total_ohep_request_bound_function_FP ts tsk (A + F)
                        - A.
  Hypothesis H_R_is_max_fixpoint :
    Some R = find_max_fixpoint L (is_in_search_space tsk L) recurrence h.

  (** ** Correctness of the Response-Time Bound *)

  (** We first show that the two fixpoint searches yield solutions to the
      inequalities of the general analysis. The computed [L] satisfies
      the busy-window inequality, and [R] satisfies the response-time bound
      inequalities for every arrival offset in the search space. *)

  (** At the fixpoint [L], the demand from tasks of equal or higher
      priority is exactly [L], so it fits within a window of that length.
      We also know that [L] is positive because the second search found
      an arrival offset strictly below [L]. *)
  Lemma computed_busy_window_recurrence_solution :
    busy_window_recurrence_solution ts tsk L.
  Proof using Type H_L_is_fixpoint H_R_is_max_fixpoint.
    split.
    - by move: H_R_is_max_fixpoint; case: L.
    - apply: eq_leq; symmetry.
      exact: ffp_finds_fixpoint (esym H_L_is_fixpoint).
  Qed.

  (** At each arrival offset [A], the search finds a fixpoint [F] measured
      from the job's arrival. The general recurrence measures time from
      the start of the busy window, so its solution is [A + F]. Taking
      the maximum over the offsets ensures that each [F] is at most [R]. *)
  Lemma computed_rta_recurrence_solution :
    rta_recurrence_solution ts tsk L R.
  Proof using Type H_R_is_max_fixpoint.
    move=> A IN.
    move: (fmf_is_maximum _ _ (s := A) H_R_is_max_fixpoint) => [].
    { by apply/andP; split => //; move: IN => /andP []. }
    move=> F /ssrfun.esym/ffp_finds_fixpoint FIX BOUND.
    exists (A + F); split; last by rewrite leq_add2l.
    by move: FIX; rewrite /recurrence; clear; lia.
  Qed.

  (** The two computed solutions now satisfy the recurrence conditions
      of the general response-time bound. *)
  Theorem uniprocessor_response_time_bound_fully_preemptive_fp :
    task_response_time_bound arr_seq sched tsk R.
  Proof.
    apply: uniprocessor_response_time_bound_fully_preemptive_fp => //.
    - by repeat split; eauto with basic_rt_facts.
    - exact: computed_busy_window_recurrence_solution.
    - exact: computed_rta_recurrence_solution.
  Qed.

End RTAforFullyPreemptiveFPModelwithArrivalCurves.
