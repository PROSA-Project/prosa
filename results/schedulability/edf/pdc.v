Require Export prosa.analysis.facts.model.dbf.
Require Export prosa.analysis.definitions.schedulability.
Require Export prosa.model.composite.generalized_sporadic.
Require Export prosa.model.composite.wcpd_schedule.
Require Export prosa.model.preemption.fully_preemptive.
Require Export prosa.model.priority.edf.
Require Export prosa.model.readiness.basic.
Require Export prosa.model.task.absolute_deadline.
Require Import prosa.analysis.facts.busy_interval.pi.
Require Import prosa.analysis.facts.model.ideal.schedule.
Require Import prosa.analysis.facts.preemption.job.preemptive.
Require Import prosa.analysis.facts.priority.edf.
Require Import prosa.analysis.facts.readiness.basic.

(** * The EDF Processor Demand Criterion *)

(** We mechanize the sufficiency direction of Baruah, Mok, and Rosier's
    classic EDF processor demand criterion, generalized to arbitrary
    arrival curves. This direction gives a schedulability test. If the
    task set passes, every job meets its deadline under fully preemptive
    EDF scheduling. Feasibility lies outside the scope of this module.

    - S. K. Baruah, A. K. Mok, and L. E. Rosier, “Preemptively Scheduling
      Hard-Real-Time Sporadic Tasks on One Processor”, RTSS 1990, pp. 182–190.
      #<a href="https://doi.org/10.1109/REAL.1990.128746">DOI: 10.1109/REAL.1990.128746</a># *)
Section EDFProcessorDemand.

  (** ** Defining the System Model *)

  (** We assume that each job is ready from release until completion.
      Whenever work is pending, the ideal uniprocessor runs a job with
      the earliest absolute deadline, preempting the running job if needed. *)

  (** *** Tasks and Jobs *)

  (** Consider tasks with relative deadlines ... *)
  Context {Task : TaskType} `{TaskDeadline Task}.

  (** ... and the jobs they release. *)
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

  (** Consider a task set whose jobs have positive relative deadlines ... *)
  Variable ts : TaskSet Task.
  Hypothesis H_valid_deadlines : valid_relative_deadlines ts.

  (** ... and a given sequence of job arrivals. *)
  Variable arr_seq : arrival_sequence Job.

  (** *** The EDF Schedule *)

  (** Under the earliest-deadline-first (EDF) policy, a job with an earlier
      absolute deadline has higher priority. *)
  Context {JLFP : JLFP_policy Job}.
  Hypothesis H_policy_is_EDF : policy_is_EDF JLFP.

  (** Consider a work-conserving EDF schedule of the given arrival sequence. *)
  Variable sched : schedule PState.
  Hypothesis H_schedule : work_conserving_priority_driven_schedule arr_seq sched JLFP.

  (** ** From Processor Demand to Deadlines *)

  Section ProcessorDemand.

    (** Assuming the arrival sequence is well-formed, ... *)
    Hypothesis H_valid_arrivals : valid_arrival_sequence arr_seq.

    (** .... and if the task set's demand fits in every interval, then each
         job's busy interval ends by its deadline. By then the job has completed. *)
    Local Lemma edf_taskset_schedulable_if_demand_fits :
      (forall t Δ, total_demand_within arr_seq t (t + Δ) <= Δ) ->
      taskset_schedulable arr_seq sched ts.
    Proof.
      move=> DEMAND tsk IN j ARR TSK.
      case: (posnP (job_cost j)) => [ZERO|POS].
      { by rewrite /job_meets_deadline /completed_by ZERO. }
      (** Locate the start of the busy interval that contains the release
          of [j]. All earlier work with at least its priority is complete
          at this point. *)
      have PEND : pending sched j (job_arrival j) by apply: job_pending_at_arrival.
      have [t [PREFIX /andP [START _]]] :=
        exists_busy_interval_prefix _ H_valid_arrivals _ j ARR
          (EDF_policy_is_reflexive H_policy_is_EDF) _ PEND.
      have BEFORE : t < job_deadline j.
      { rewrite /job_deadline /job_deadline_from_task_deadline (eqP TSK).
        move: (H_valid_deadlines tsk IN); rewrite /valid_relative_deadline; lia. }
      (** The time from this start to the deadline covers the entire
          demand, so the busy interval must finish within that time. *)
      have [e [END BUSY]] : exists e, e <= job_deadline j /\ busy_interval arr_seq sched j t e.
      { rewrite -(subnKC (ltnW BEFORE)).
        eapply busy_interval_is_bounded with (priority_inversion_bound := fun _ => 0)
            (t_busy := job_arrival j) => //.
        - move=> t1 t2 BUSY; rewrite leqn0; apply/eqP.
          apply: no_priority_inversion_after_preemption_point' => //.
          exact: fully_preemptive_preemption_time.
        - by rewrite subn_gt0.
        - rewrite add0n (subnKC (ltnW BEFORE)).
          apply: leq_trans; last apply: (DEMAND t).
          rewrite subnKC //.
          (** Every job with priority at least that of [j] is due by [j]'s deadline. *)
          apply: workload_of_jobs_weaken => j' HEP.
          exact: EDF_policy_deadline_order. }
      apply: completion_monotonic END _.
      exact: job_completes_within_busy_interval BUSY.
    Qed.

    (** Suppose the workload is characterized by arrival curves. *)
    Context `{MaxRequestBound Task}.
    Hypothesis H_all_jobs_from_taskset : all_jobs_from_taskset arr_seq ts.
    Hypothesis H_sound_rbf : taskset_respects_max_request_bound arr_seq ts.

    (** The processor demand criterion (PDC) compares the total demand bound
        with the time available at every interval length. *)
    Definition processor_demand_criterion :=
      forall Δ,
        total_demand_bound_function ts Δ <= Δ.

    (** The sufficiency direction gives the general EDF schedulability
        condition. If the task set satisfies the criterion, every job
        meets its deadline under fully preemptive EDF scheduling. *)
    Theorem edf_taskset_schedulable_if_processor_demand_bounded :
      processor_demand_criterion ->
      taskset_schedulable arr_seq sched ts.
    Proof.
      move=> DBF; apply: edf_taskset_schedulable_if_demand_fits => t Δ.
      apply: leq_trans; last exact: DBF.
      exact: total_demand_within_le_total_dbf.
    Qed.

  End ProcessorDemand.

  (** ** A Finite Test for Arbitrary Arrival Curves *)

  (** To obtain a sparse, finite search space, we look at the steps of
      the total demand bound function. *)
  Section FiniteDemandCheck.

    (** Consider the demand bound obtained from the tasks' request bounds,
        which we'll abbreviate as [dbf]. *)
    Context `{MaxRequestBound Task}.
    Let dbf := total_demand_bound_function ts.

    (** A change point is an offset [Δ] where the demand bound differs
        between lengths [Δ] and [Δ + ε]. *)
    Definition dbf_changes_at (Δ : duration) := dbf Δ != dbf (Δ + ε).

    (** The search space consists of all offsets below [L] where the
        demand bound changes. *)
    Definition is_in_search_space (L Δ : duration) :=
      (Δ < L) && dbf_changes_at Δ.

    (** The finite processor demand criterion checks each step of
        the demand bound function, up to and including [L]. *)
    Definition finite_processor_demand_criterion (L : duration) :=
      forall Δ,
        is_in_search_space L Δ ->
        dbf (Δ + ε) <= Δ + ε.

    (** Assuming each task has a valid request bound, ... *)
    Hypothesis H_valid_rbf : valid_taskset_request_bound_function ts max_request_bound.

    (** ... if the demand inequality holds at each step of the DBF through [L],
        it holds at every interval length through [L]. *)
    Lemma total_dbf_bounded_if_finite_processor_demand_criterion :
      forall L,
        finite_processor_demand_criterion L ->
        forall Δ,
          Δ <= L ->
          dbf Δ <= Δ.
    Proof.
      move=> L SOL; elim=> [|Δ IH] LE; first by rewrite /dbf total_dbf_0_zero.
      case: (altP (dbf Δ =P dbf Δ.+1)) => [<-|CHANGE].
      - exact: leq_trans (IH (ltnW LE)) (leqnSn Δ).
      - by move: (SOL Δ); rewrite /is_in_search_space /dbf_changes_at addn1 LE CHANGE; apply.
    Qed.

  End FiniteDemandCheck.

  (** ** The PDC Schedulability Test *)

  (** We now combine the two bounds into a schedulability test for the
      generalized sporadic task model. We assume a positive horizon [L]
      is given for which the total request bound is at most [L]. If the
      demand inequality holds at each step of the total DBF through [L],
      every job meets its deadline under fully preemptive EDF. *)

  (** Consider tasks with upper arrival curves and worst-case execution
      costs. Together these bound the work each task can release. *)
  Context `{MaxArrivals Task} `{TaskCost Task}.
  Hypothesis H_task_model : generalized_sporadic_task_model ts arr_seq.

  (** The maximum length of a busy window is bounded by [L] if the
      following condition holds. *)
  Definition busy_window_recurrence_solution (L : duration) :=
    0 < L /\ total_request_bound_function ts L <= L.

  (** The finite processor demand criterion is a schedulability
      test for generalized sporadic tasks: Given a horizon [L] satisfying
      the busy-window condition above, every job meets its deadline under
      fully preemptive EDF if the task set satisfies the criterion through [L]. *)
  Theorem pdc_edf_taskset_schedulable :
    forall L,
      busy_window_recurrence_solution L ->
      finite_processor_demand_criterion L ->
      taskset_schedulable arr_seq sched ts.
  Proof.
    move=> L [POS LOAD] SOL.
    apply: edf_taskset_schedulable_if_demand_fits => //.
    apply: total_demand_bounded_by_finite_checks POS LOAD _ => //.
    exact: total_dbf_bounded_if_finite_processor_demand_criterion.
  Qed.

End EDFProcessorDemand.
