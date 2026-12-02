Require Export prosa.model.composite.generalized_sporadic.
Require Export prosa.model.schedule.priority_driven.
Require Import prosa.analysis.abstract.restricted_supply.iw_instantiation.
Require Export prosa.analysis.facts.busy_interval.existence.
Require Import prosa.analysis.abstract.restricted_supply.abstract_rta.
Require Import prosa.analysis.facts.model.ideal.schedule.
Require Import prosa.analysis.facts.model.sbf.ideal.

(** * FP Response-Time Bound for Non-Sequential Tasks with Bounded Priority Inversion *)

(** We instantiate abstract restricted-supply analysis (aRSA) for fixed-priority
    scheduling on an ideal uniprocessor. A bound on priority inversion accounts
    for time spent executing lower-priority jobs, whether due to non-preemptive
    execution or blocking on shared resources. *)

(** Jobs of the same task may execute out of arrival order. We therefore
    account explicitly for interference from other jobs of the task
    under analysis. *)

Section AbstractRTAforFPwithArrivalCurves.

  (** We consider tasks and jobs with the listed parameters. *)
  Context {Task : TaskType}
          `{TaskCost Task}
          `{TaskRunToCompletionThreshold Task}
          `{!MaxArrivals Task}.
  Context {Job : JobType}
          `{JobTask Job Task}
          `{Arrival : !JobArrival Job}
          `{Cost : !JobCost Job}
          `{!JobPreemptable Job}.

  (** We allow for any _work-bearing_ readiness model.
      (The [work_bearing_readiness] restriction is introduced further down
      because it requires a schedule to be introduced first; see [H_job_ready] below.) *)
  Context {RM : JobReady Job (ideal.processor_state Job)}.

  (** ** A. Defining the System Model *)

  (** Consider an arbitrary job arrival sequence. *)
  Variable arr_seq : arrival_sequence Job.

  (** Next, we consider any task-level fixed-priority policy that is reflexive. *)
  Context `{FP : !FP_policy Task}.
  Hypothesis H_priority_is_reflexive : reflexive_task_priorities FP.

  (** We consider a valid, ideal uniprocessor schedule that follows a
      work-bearing readiness model. *)
  Variable sched : schedule (ideal.processor_state Job).
  Hypothesis H_valid_schedule_of_arrivals : valid_schedule_of_arrivals sched arr_seq.
  Hypothesis H_job_ready : work_bearing_readiness RM arr_seq sched.

  (** Consider the task set under analysis, ... *)
  Variable ts : TaskSet Task.

  (** ... which we assume to follow the generalized sporadic task model. *)
  Hypothesis H_task_model : generalized_sporadic_task_model ts arr_seq.

  (** The task under consideration [tsk] is contained in [ts]. *)
  Variable tsk : Task.
  Hypothesis H_tsk_in_ts : tsk \in ts.

  (** While we do not assume an explicit preemption model,
      we require that any preemption model under consideration
      is valid. We also assume that the run-to-completion-threshold
      of the task [tsk] is valid. *)
  Hypothesis H_valid_preemption_model :
    valid_preemption_model arr_seq sched.
  Hypothesis H_valid_run_to_completion_threshold :
    valid_task_run_to_completion_threshold arr_seq tsk.

  (** As mentioned, we assume that the duration of priority inversion
      incurred by the task [tsk] is bounded by [priority_inversion_bound]. *)
  Variable priority_inversion_bound : duration.
  Hypothesis H_priority_inversion_is_bounded :
    priority_inversion_is_bounded_by arr_seq sched tsk (constant priority_inversion_bound).

  (** ** B. Accounting for Interference *)

  (** We use the JLFP interference model of aRSA to account for time spent
      serving other jobs, ... *)
  #[local] Instance fp_interference : Interference Job :=
    rs_jlfp_interference arr_seq sched.

  (** ... and its corresponding workload model to identify busy intervals. *)
  #[local] Instance fp_interfering_workload : InterferingWorkload Job :=
    rs_jlfp_interfering_workload arr_seq sched.

  (** ** C. Work Conservation *)

  (** We assume that the scheduler is work-conserving. This connects the
      abstract accounting above to the service received in the schedule. *)
  Hypothesis H_work_conserving : work_conserving.work_conserving arr_seq sched.

  (** ** D. Bounding the Maximum Busy-Window Length *)

  (** For convenience, we define the following acronyms. *)
  Let task_rbf := task_request_bound_function tsk.
  Let total_hep_rbf := total_hep_request_bound_function_FP ts tsk.
  Let total_ohep_rbf := total_ohep_request_bound_function_FP ts tsk.

  (** Next, we define [L] as a positive fixed point of the given equation ... *)
  Variable L : duration.
  Hypothesis H_L_positive : L > 0.
  Hypothesis H_fixed_point :
    L = priority_inversion_bound + total_hep_rbf L.

  (** ... and prove that it is a bound on the maximum length of a busy interval. *)
  Lemma instantiated_busy_intervals_are_bounded :
    busy_intervals_are_bounded_by arr_seq sched tsk L.
  Proof.
    move=> j ARR TSK POS.
    edestruct (exists_busy_interval) with
      (delta := L) (priority_inversion_bound := (fun (d : duration) => priority_inversion_bound))
      as [t1 [t2 [T1 [T2 BI]]]] => //; last first.
    { exists t1, t2; split=> [//|]; split=> [//|].
      by eapply instantiated_busy_interval_equivalent_busy_interval. }
    { intros; rewrite {2}H_fixed_point leq_add //.
      by apply: hep_workload_le_total_hep_rbf. }
  Qed.

  (** ** E. Defining the Interference Bound Function (IBF) *)
  (** To exclude the analyzed job from its own interference, we count arrivals
      over an interval long enough to include both the observed workload and
      the release of the job itself. *)
  Definition IBF (A : instant) (Δ : duration) :=
    priority_inversion_bound
    + (task_rbf (maxn (A + ε) Δ) - task_cost tsk)
    + total_ohep_rbf (Δ).

  (** First we prove bounds on self-interference, that is, interference
      incurred from other jobs of the same task. Note that since we do not
      require a sequential task model, we need to account for the case of _later_ jobs
      of the same task causing interference. *)
  Section SelfInterferenceBound.

    (** Consider any interval <<[t1, t1 + Δ)>>. *)
    Variable t1 : instant.
    Variable Δ : duration.

    (** Next, consider any job [j] of the task [tsk] that has a positive cost
        and arrives in the arrival sequence _after_ the interval under
        consideration has started. *)
    Variable j : Job.
    Hypothesis H_job_cost_positive : job_cost_positive j.
    Hypothesis H_job_of_task : job_of_task tsk j.
    Hypothesis H_j_in_arr_seq : arrives_in arr_seq j.
    Hypothesis H_t1_le_job_arrival : t1 <= job_arrival j.

    (** First, we consider the case where the job arrives _before_ the end of
        the interval under consideration. *)

    (** Under the assumption that [j] arrives before [t1 + Δ], the interference
        caused by the task under consideration itself is bounded by the cost of
        the workload released by the tasks in the interval (given by the
        RBF). However, we do not want to account for the job under consideration
        itself as interference and hence we subtract the cost of the task. *)
    Lemma self_intf_bound_case1 :
      job_arrival j < t1 + Δ ->
      workload_of_jobs
        (another_hep_job_of_same_task^~ j)
        (arrivals_between arr_seq t1 (t1 + Δ))
      <= task_rbf Δ - task_cost (tsk).
    Proof.
      move=> LT.
      eapply leq_trans; last eapply leq_trans;
        last eapply task_rbf_without_job_under_analysis => //=.
      - rewrite (workload_of_jobs_equiv_pred _  _
                   (another_hep_job_of_same_task^~ j));
          first by move => jo IN1; lia.
        set (hep_job_of_same_task := (fun x : Job => hep_job x j && (job_task x == tsk))).
        rewrite (workload_of_jobs_equiv_pred _ _ (fun x => hep_job_of_same_task x && (x != j) )).
        { move => j' _.
          rewrite /another_hep_job_of_same_task /hep_job_of_same_task /another_hep_job.
          move : H_job_of_task => /eqP ->.
          lia. }
        rewrite workload_minus_job_cost'.
        + by apply arrivals_uniq.
        + rewrite job_arrival_in_bounds //=.
          by split; [| apply /andP; split] => //=.
        + apply leqnn.
      -  rewrite /task_workload_between /task_workload.
         move : H_job_of_task => TSK.
         move : TSK => /eqP TSK.
         rewrite  /hep_job /fp_to_jlfp H_priority_is_reflexive andTb TSK eq_refl //=.
         apply leq_sub; last by done.
         apply workload_of_jobs_weaken.
         move => ? /andP[_  /eqP EQ].
         by apply /eqP.
    Qed.

    (** Next, we consider the case where the job arrives _after_ the interval
        under consideration has ended.  Here, we proceed similarly to the first
        case. However in order to safely subtract the task cost from the RBF,
        we need to consider the interval up to the arrival of the job under
        consideration. *)
    Lemma self_intf_bound_case2 :
      t1 + Δ <= job_arrival j ->
      workload_of_jobs
        (another_hep_job_of_same_task^~ j)
        (arrivals_between arr_seq t1 (t1 + Δ))
      <= task_rbf ((job_arrival j - t1) + ε) - task_cost tsk.
    Proof.
      move=> LEQ.
      eapply leq_trans with
        (workload_of_jobs (another_hep_job_of_same_task^~ j)
           (arrivals_between arr_seq t1 ( (job_arrival j) + 1)));
        first by apply workload_of_jobs_reduce_range => //=;lia.
      eapply leq_trans; last first.
      - eapply task_rbf_without_job_under_analysis with (t1 := t1) => //=.
        lia.
      - set (hep_job_of_same_task := (fun x : Job => hep_job x j && (job_task x == tsk))).
        rewrite (workload_of_jobs_equiv_pred _ _ (fun x => hep_job_of_same_task x && (x != j) )).
        { move => j' _.
          rewrite /another_hep_job_of_same_task /hep_job_of_same_task /another_hep_job.
          move : H_job_of_task => /eqP ->.
          lia. }
        rewrite workload_minus_job_cost'.
        + by apply arrivals_uniq.
        + apply arrived_between_implies_in_arrivals => //=.
          apply /andP; split; [done| lia].
        + apply leq_sub; last first.
          * rewrite /hep_job_of_same_task.
            case (hep_job j j && (job_task j == tsk)) eqn: EQ1; try done.
            contradict EQ1.
            move : H_job_of_task => /eqP TSK.
            by rewrite /hep_job /fp_to_jlfp H_priority_is_reflexive TSK eq_refl  //=.
          * rewrite /task_workload_between /task_workload addnA.
            have ->  :t1 + (job_arrival j - t1) + ε = job_arrival j + ε by lia.
            apply workload_of_jobs_weaken.
            move : H_job_of_task => /eqP TSK.
            by move => jo /andP[_ /eqP TSK']; apply /eqP; rewrite -TSK TSK'.
    Qed.

    (** Combining the above two bounds, we obtain the final bound on the
        self-interference incurred by any job [j] of task [tsk]. *)
    Lemma self_intf_bound :
      workload_of_jobs
        (another_hep_job_of_same_task^~ j)
        (arrivals_between arr_seq t1 (t1 + Δ))
      <= task_rbf (maxn ((job_arrival j - t1) + ε) Δ) - (task_cost tsk).
    Proof.
      case ((t1 + Δ) > (job_arrival j)) eqn: MAX.
      - have ->: maxn ((job_arrival j - t1) + ε) Δ = Δ by lia.
        by apply self_intf_bound_case1 => //=.
      - have ->: maxn ((job_arrival j - t1) + ε) Δ = ((job_arrival j - t1) + ε) by lia.
        apply self_intf_bound_case2 => //=.
        by lia.
    Qed.

  End SelfInterferenceBound.

  (** On an ideal processor, each scheduled job receives service. Hence the
      service inversions counted by aRSA coincide with priority inversions. *)
  Local Lemma cumulative_service_inversion_eq_priority_inversion :
    forall j t1 t2,
      cumulative_service_inversion arr_seq sched j t1 t2
      = cumulative_priority_inversion arr_seq sched j t1 t2.
  Proof.
    move=> j t1 t2; apply: eq_bigr => t _.
    rewrite /service_inversion /priority_inversion_cond.
    suff -> : served_jobs_at arr_seq sched t = scheduled_jobs_at arr_seq sched t by [].
    apply: eq_filter => jo.
    by rewrite /receives_service_at service_at_is_scheduled_at; case: (scheduled_at sched jo t).
  Qed.

  (** Combining the priority-inversion bound with the workload of the other
      jobs bounds all interference during supplied time. *)
  Lemma instantiated_task_interference_is_bounded :
    intra_interference_is_bounded_by arr_seq sched tsk IBF.
  Proof.
    move=> t1 t2 Δ j ARR TSK BUSY LT NCOMPL A OFF.
    move: (posnP (@job_cost _ Cost j)) => [ZERO|POS].
    { by rewrite /completed_by ZERO in NCOMPL. }
    apply: leq_trans; first exact: cumulative_intra_interference_split.
    rewrite /IBF -addnA; apply: leq_add.
    - apply: leq_trans; first by apply: (service_inversion_widen _ _ _ _ _ t1 t2) => //; lia.
      rewrite cumulative_service_inversion_eq_priority_inversion.
      apply: H_priority_inversion_is_bounded => //.
      exact: abstract_busy_interval_classic_busy_interval_prefix BUSY.
    - erewrite cumulative_i_ohep_eq_service_of_ohep => //;
        last by apply: abstract_busy_interval_classic_quiet_time BUSY.
      apply: leq_trans; first by apply service_of_jobs_le_workload => //=.
      rewrite workload_of_other_jobs_split.
      rewrite -[leqLHS]addnC.
      apply leq_add.
      + specialize (OFF t1 t2 BUSY).
        rewrite OFF.
        by eapply self_intf_bound => //=.
      + by apply: ohep_workload_le_rbf.
  Qed.

  (** ** F. Defining the Search Space *)

  (** In this section, we define the concrete search space for [FP] scheduling.
      Then, we prove that, if a given [A] is in the abstract search space,
      then it is also included in the concrete search space. *)
  (** First, let us recall the definition of the abstract search space as
      used by aRSA under full supply. *)
  Let is_in_abstract_search_space A := search_space.is_in_search_space L IBF A.

  Section ConcreteSearchSpace.

    (** We begin by defining the concrete search space as follows. *)
    Definition is_in_concrete_search_space A :=
      (A < L) && (task_rbf A != task_rbf (A + ε)).

    (** To rule out pathological cases with the concrete search space,
        we assume that the task cost is positive and the arrival curve
        is non-pathological. *)
    Hypothesis H_task_cost_pos : 0 < task_cost tsk.
    Hypothesis H_arrival_curve_pos : 0 < max_arrivals tsk ε.

    (** Then, for any relative arrival time [A], we prove that, ... *)
    Variable A : duration.

    (** ... if [A] is in the abstract search space, ... *)
    Hypothesis H_A_is_in_abstract_search_space :
     is_in_abstract_search_space A.

    (** ... then [A] is also in the concrete search space. *)
    Lemma A_is_in_concrete_search_space :
      is_in_concrete_search_space A.
    Proof.
      move: H_A_is_in_abstract_search_space => [INSP | [/andP [POSA LTL] [x [LTx INSP2]]]].
      - rewrite INSP.
        apply/andP; split; first by done.
        rewrite neq_ltn; apply/orP; left.
        rewrite {1}/task_rbf; erewrite task_rbf_0_zero; eauto 2; try done.
        rewrite add0n /task_rbf; apply leq_trans with (task_cost tsk); try lia.
        exact: task_rbf_1_ge_task_cost.
      - apply/andP; split; first by done.
        apply/negP; intros EQ; move: EQ => /eqP EQ.
        rewrite /IBF subn1 addn1 prednK // in INSP2.
        apply INSP2.
        case (A < x) eqn: EQ1.
        + have ->: maxn A x = x by lia.
          by have ->: maxn (A + ε) x = x by lia.
        + have ->: maxn A x = A by lia.
          by have ->: maxn (A + ε) x = (A + ε) by lia.
    Qed.

  End ConcreteSearchSpace.

  (** ** G. Stating the Response-Time Bound [R] *)

  (** Finally, we define the response-time bound [R] as follows. Note the
      condition [0 < F] in the equation below. While this condition is
      not needed in the RTAs for sequential tasks, it is required here to ensure
      that we consider the least _positive_ fix point. *)
  Variable R : duration.
  Hypothesis H_R_is_maximum :
    forall (A : duration),
      is_in_concrete_search_space A ->
      exists (F : duration),
        0 < F
        /\ A + F >= priority_inversion_bound + total_hep_rbf (A + F)
                    - (task_cost tsk - task_rtct tsk)
        /\ R >= F + (task_cost tsk - task_rtct tsk).

  (** We now use the concrete recurrence to discharge the recurrence required
      by aRSA. *)
  Section ResponseTimeRecurrence.

    (** To rule out pathological cases with the concrete search space,
        we assume that the task cost is positive and the arrival curve
        is non-pathological. *)
    Hypothesis H_task_cost_pos : 0 < task_cost tsk.
    Hypothesis H_arrival_curve_pos : 0 < max_arrivals tsk ε.

    (** The recurrence measures [F] from the arrival of the job. To apply
        aRSA, we measure the same instant from the start of the busy interval,
        at offset [A + F]. The final non-preemptive segment then fits within
        the remaining time up to [A + R]. *)
    Corollary correct_search_space :
      forall A,
        is_in_abstract_search_space A ->
        exists F : duration,
          F <= A + R
          /\ task_rtct tsk + IBF A F <= F
          /\ F + (task_cost tsk - task_rtct tsk) <= A + R.
    Proof.
      move=> A IN.
      move: (H_R_is_maximum A) => [].
      { exact: A_is_in_concrete_search_space. }
      move=> F [POS [FIX REST]].
      exists (A + F); split; first by lia.
      split; last by lia.
      rewrite /IBF.
      have -> : maxn (A + ε) (A + F) = A + F by lia.
      apply: leq_trans FIX.
      move: H_valid_run_to_completion_threshold => [/= RTC _].
      have COST : task_cost tsk <= task_rbf (A + F)
        by apply: task_rbf_ge_task_cost => //; lia.
      have WORK : total_ohep_rbf (A + F) + task_rbf (A + F) <= total_hep_rbf (A + F)
        by apply: split_hep_rbf_weaken.
      by move: RTC; rewrite /task_rtc_bounded_by_cost; lia.
    Qed.

  End ResponseTimeRecurrence.

  (** ** H. Soundness of the Response-Time Bound *)

  (** Finally, we prove that [R] is a bound on the response time of task [tsk]. *)
  Theorem uniprocessor_response_time_bound_fp :
    task_response_time_bound arr_seq sched tsk R.
  Proof.
    move=> j ARR TSK.
    move: (posnP (@job_cost _ Cost j)) => [ZERO|POS].
    { by rewrite /job_response_time_bound /completed_by ZERO. }
    have @SBF := {| supply_bound_function := id |}.
    apply: uniprocessor_response_time_bound_restricted_supply => //.
    - exact: instantiated_i_and_w_are_coherent_with_schedule.
    - exact: instantiated_busy_intervals_are_bounded.
    - exact: ideal_sbf_valid.
    - exact: instantiated_task_interference_is_bounded.
    - move=> A SPACE; apply: correct_search_space => //.
      apply: search_space_switch_IBF SPACE.
      by move=> i Δ _; rewrite /= subnn add0n.
  Qed.

End AbstractRTAforFPwithArrivalCurves.
