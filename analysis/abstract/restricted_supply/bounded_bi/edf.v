Require Export prosa.analysis.facts.priority.edf.
Require Export prosa.model.task.absolute_deadline.
Require Export prosa.model.task.preemption.parameters.
Require Export prosa.analysis.definitions.request_bound_function.
Require Export prosa.analysis.abstract.restricted_supply.abstract_rta.
Require Export prosa.analysis.abstract.restricted_supply.bounded_bi.jlfp.
Require Export prosa.analysis.definitions.sbf.busy.

(** * Sufficient Condition for Bounded Busy Intervals for RS EDF *)

(** In this section, we show that the existence of [L] such that [total_rbf L <=
    SBF L], where [SBF] is a supply-bound function, is a sufficient condition
    for the existence of bounded busy intervals under EDF scheduling with a
    restricted-supply processor model. The proof proceeds by case analysis on
    whether the busy interval of [j] starts with service inversion. *)
Section BoundedBusyIntervals.

  (** Consider any type of tasks ... *)
  Context {Task : TaskType}.
  Context `{TaskCost Task}.
  Context `{TaskDeadline Task}.

  (**  ... and any type of jobs associated with these tasks. *)
  Context {Job : JobType}.
  Context `{JobTask Job Task}.
  Context `{JobArrival Job}.
  Context `{JobCost Job}.

  (** Assume EDF scheduling. *)
  Context {JLFP : JLFP_policy Job}.
  Hypothesis H_policy_is_EDF : policy_is_EDF JLFP.

  (** For brevity, let's denote the relative deadline of a task as [D]. *)
  Let D tsk := task_deadline tsk.

  (** Consider any kind of fully supply-consuming unit-supply
      uniprocessor model. *)
  Context `{PState : ProcessorState Job}.
  Hypothesis H_uniprocessor_proc_model : uniprocessor_model PState.
  Hypothesis H_unit_supply_proc_model : unit_supply_proc_model PState.
  Hypothesis H_consumed_supply_proc_model : fully_consuming_proc_model PState.

  (** Consider any valid arrival sequence. *)
  Variable arr_seq : arrival_sequence Job.
  Hypothesis H_valid_arrival_sequence : valid_arrival_sequence arr_seq.

  (** Next, consider a valid schedule of this arrival sequence, ... *)
  Variable sched : schedule PState.
  Hypothesis H_valid_schedule_of_arrivals : valid_schedule_of_arrivals sched arr_seq.

  (** ... and allow for any work-bearing notion of job readiness. *)
  Context {RM : JobReady Job PState}.
  Hypothesis H_job_ready : work_bearing_readiness RM arr_seq sched.

  (** Assume that jobs have bounded non-preemptive segments. *)
  Context `{JobPreemptable Job}.
  Context `{TaskMaxNonpreemptiveSegment Task}.
  Hypothesis H_valid_preemption_model : valid_preemption_model arr_seq sched.
  Hypothesis H_valid_model_with_bounded_nonpreemptive_segments :
    valid_model_with_bounded_nonpreemptive_segments arr_seq sched.

  (** Furthermore, assume that the schedule respects the scheduling policy. *)
  Hypothesis H_respects_policy :
    respects_JLFP_policy arr_seq sched JLFP.

  (** Recall that [busy_intervals_are_bounded_by] is an abstract
      notion. Hence, we need to introduce interference and interfering
      workload. We will use the restricted-supply instantiations. *)

  (** We say that job [j] incurs interference at time [t] iff it
      cannot execute due to (1) the lack of supply at time [t], (2)
      service inversion (i.e., a lower-priority job receiving service
      at [t]), or a higher-or-equal-priority job receiving service. *)
  #[local] Instance rs_jlfp_interference : Interference Job :=
    rs_jlfp_interference arr_seq sched.

  (** The interfering workload, in turn, is defined as the sum of the
      blackout predicate, service inversion predicate, and the
      interfering workload of jobs with higher or equal priority. *)
  #[local] Instance rs_jlfp_interfering_workload : InterferingWorkload Job :=
    rs_jlfp_interfering_workload arr_seq sched.

  (** Assume that the schedule is work-conserving in the abstract sense. *)
  Hypothesis H_work_conserving : abstract.definitions.work_conserving arr_seq sched.

  (** Consider an arbitrary task set [ts], ... *)
  Variable ts : seq Task.

  (** ... assume that all jobs come from the task set, ... *)
  Hypothesis H_all_jobs_from_taskset : all_jobs_from_taskset arr_seq ts.

  (** ... and that the cost of a job does not exceed its task's WCET. *)
  Hypothesis H_valid_job_cost : arrivals_have_valid_job_costs arr_seq.

  (** Let [max_arrivals] be a family of valid arrival curves. *)
  Context `{MaxArrivals Task}.
  Hypothesis H_valid_arrival_curve : valid_taskset_arrival_curve ts max_arrivals.
  Hypothesis H_is_arrival_curve : taskset_respects_max_arrivals arr_seq ts.

  (** Let [tsk] be any task in [ts] that is to be analyzed. *)
  Variable tsk : Task.
  Hypothesis H_tsk_in_ts : tsk \in ts.

  (** Consider a unit SBF valid in busy intervals (w.r.t. task
      [tsk]). That is, (1) [SBF 0 = 0], (2) for any duration [Δ], the
      supply produced during a busy-interval prefix of length [Δ] is
      at least [SBF Δ], and (3) [SBF] makes steps of at most one. *)
  Context {SBF : SupplyBoundFunction}.
  Hypothesis H_valid_SBF : valid_busy_sbf arr_seq sched tsk SBF.
  Hypothesis H_unit_SBF : unit_supply_bound_function SBF.

  (** The proof of busy-interval boundedness proceeds by case analysis on
      whether the cumulative service inversion of [j] is positive or zero. The
      zero case is handled by the standard [total_rbf L] fixpoint argument. The
      positive case, however, requires a different approach: we introduce an
      auxiliary function [longest_busy_interval_with_pi δ] and establish here
      that it is a valid upper bound on the cumulative interference in any
      interval of length [δ] with positive service inversion. *)
  Section LongestBusyIntervalWithPIIsValid.

    (** Consider any job [j] of task [tsk] that has a positive job
        cost and is in the arrival sequence. *)
    Variable j : Job.
    Hypothesis H_j_arrives : arrives_in arr_seq j.
    Hypothesis H_job_of_tsk : job_of_task tsk j.
    Hypothesis H_job_cost_positive : job_cost_positive j.

    (** Let <<[t1, t2)>> be a busy-interval prefix. *)
    Variable t1 t2 : instant.
    Hypothesis H_busy_prefix : busy_interval_prefix arr_seq sched j t1 t2.

    (** Consider an interval <<[t1, t1 + Δ) ⊆ [t1, t2)>>. *)
    Variable Δ : duration.
    Hypothesis H_interval_in_busy_prefix : t1 + Δ <= t2.

    (** Assume that cumulative service inversion of job [j] in this
        interval is positive. *)
    Hypothesis H_positive_service_inversion :
      cumulative_service_inversion arr_seq sched j t1 (t1 + Δ) > 0.

    (** Under the above assumptions, we define a function [δ ↦
        longest_busy_interval_with_pi δ] as an upper bound on the cumulative
        interference incurred by [j] in an interval <<[t1, t1 + δ)>>. *)
    Definition longest_busy_interval_with_pi δ :=

      (** Let [lp_interference tsk_lp] denote the maximum service inversion
          caused by a task [tsk_lp]. *)
      let lp_interference tsk_lp :=
        task_max_nonpreemptive_segment tsk_lp - ε in

      (** Let [hp_interference tsk_lp] denote the total RBF workload of
          tasks with a strictly shorter deadline than [tsk_lp].

          The interference on [j] comes from jobs [jo] with [hep_job jo j],
          which under EDF implies [job_deadline jo <= job_deadline j]. In the
          proof below, [tsk_lp] is instantiated by the task of a lower-priority
          job [jlp] that arrived before the busy-window prefix. Since jobs
          counted in the workload arrive within the prefix, any such job with
          a deadline no later than [jlp]'s must have a strictly shorter
          relative deadline than [tsk_lp]. In particular, this recovers the
          relative-deadline separation shown below, and [D tsk_hp < D tsk_lp]
          captures the right set of tasks:
<<
                 D tsk_hp   ≤     D tsk    <    D tsk_lp
                     |              |             |
          0 ─────────●──────────────●─────────────●──────→ deadline
                     │<──── hp_interference ─────>│
                         (D tsk_hp < D tsk_lp)
>>
*)
      let hp_interference tsk_lp :=
        \sum_(tsk_hp <- ts | D tsk_hp < D tsk_lp)
          task_request_bound_function tsk_hp δ in

      (** Then, the amount of interfering workload incurred by a job of task
          [tsk] is bounded by the maximum of [lp_interference tsk_lp +
          hp_interference tsk_lp], where [tsk_lp] is such that [D tsk_lp > D
          tsk]. *)
      \max_(tsk_lp <- ts | (D tsk_lp > D tsk) && (0 < max_arrivals tsk_lp ε))
        (lp_interference tsk_lp + hp_interference tsk_lp).

    (** We next establish two stepping-stone lemmas that we will use to
        establish the validity of the bound [longest_busy_interval_with_pi].

        First, we observe that a lower-priority job that arrived before the
        busy-window prefix is captured by the filter predicate used in the EDF
        service-inversion bound. *)
    Local Lemma lower_priority_job_accounted_for :
      forall jlp,
        arrives_in arr_seq jlp ->
        job_arrival jlp < t1 ->
        ~~ hep_job jlp j ->
        (D (job_task jlp) > D (job_task j)) && (0 < max_arrivals (job_task jlp) ε).
    Proof.
      move=> jlp ARRlp ARR LP; apply/andP; split.
      { apply/negPn/negP => DL.
        move: LP => /negP; apply.
        apply: EDF_policy_earlier_task_deadline => //.
        move: DL; rewrite -leqNgt /D.
        move: (H_busy_prefix) => [_ [_ [_ /andP [ARRj _]]]].
        by lia. }
      { apply: non_pathological_max_arrivals => //.
        by rewrite /job_of_task. }
    Qed.

    (** Next, we note that the cumulative execution requirement of jobs that can
        interfere with [j] and have a deadline no later than a lower-priority
        job [jlp] are bounded by the request-bound functions of tasks with
        strictly shorter relative deadlines than [jlp]'s task. *)
    Local Lemma hep_workload_bound :
      forall jlp,
        job_arrival jlp < t1 ->
        ~~ hep_job jlp j ->
        cumulative_other_hep_jobs_interfering_workload arr_seq j t1 (t1 + Δ)
        + workload_of_job arr_seq j t1 (t1 + Δ)
        <= \sum_(tsk_hp <- ts | D tsk_hp < D (job_task jlp))
            task_request_bound_function tsk_hp Δ.
    Proof.
      move=> jlp ARR LP.
      rewrite addnC cumulative_iw_hep_eq_workload_of_ohep workload_job_and_ahep_eq_workload_hep //.
      apply leq_trans with (workload_of_jobs (fun jo => job_deadline jo <= job_deadline jlp) (arrivals_between arr_seq t1 (t1 + Δ))).
      { apply workload_of_jobs_weaken => jo HEP.
        move: (EDF_policy_deadline_order H_policy_is_EDF _ _ HEP).
        move: (EDF_policy_not_hep_deadline_order H_policy_is_EDF _ _ LP).
        by rewrite /job_deadline /job_deadline_from_task_deadline; lia. }
      erewrite workload_of_jobs_partitioned_by_tasks with (ts := undup ts).
      + eapply leq_trans; first by apply sum_le_subseq, undup_subseq.
        apply leq_sum_seq => tsk_o INo HEP.
        set P := (fun j' : Job => (job_deadline j' <= job_deadline jlp) && (job_task j' == tsk_o)).
        rewrite -(leqRW (rbf_spec' _ _ _ P _ _ _)) /P //.
        by move=> ? /andP[].
      + by move=> jo IN; rewrite mem_undup;
          apply: H_all_jobs_from_taskset; apply: in_arrivals_implies_arrived.
      + move=> jo IN.
        have ARRjo : t1 <= job_arrival jo by apply: job_arrival_between_ge.
        by rewrite /job_deadline /job_deadline_from_task_deadline /D; lia.
      + by apply undup_uniq.
    Qed.

    (** We show that the cumulative service inversion, together with the interfering
        workload and the cost of [j] itself in the interval <<[t1, t1 + δ)>>, does
        not exceed [longest_busy_interval_with_pi δ]. *)
    Lemma longest_bi_with_pi_bound_is_valid :
      cumulative_service_inversion arr_seq sched j t1 (t1 + Δ)
      + (cumulative_other_hep_jobs_interfering_workload arr_seq j t1 (t1 + Δ)
         + workload_of_job arr_seq j t1 (t1 + Δ))
      <= longest_busy_interval_with_pi Δ.
    Proof.
      move: (H_positive_service_inversion) => PP.
      have INV := H_positive_service_inversion.
      eapply cumulative_service_inversion_from_one_job in INV => //.
      move: INV => [jlp [ARR [LP EQs]]].
      move: (H_busy_prefix) => [_ [_ [_ /andP [ARRj _]]]].
      have [t_sched [_ SCHEDjlp]]: exists t, t1 <= t < t1 + Δ /\ scheduled_at sched jlp t
          by apply cumulative_service_implies_scheduled; rewrite -EQs.
      apply: (bigmaxn_sup_seq (job_task jlp)) => //; rewrite /D.
      { move: (H_job_of_tsk) => /eqP <-.
        by apply: lower_priority_job_accounted_for. }
      { apply leq_add; last by apply: hep_workload_bound.
        have BOUND: service_during sched jlp t1 (t1 + Δ)
                    <= job_max_nonpreemptive_segment jlp - ε
          by apply: lp_job_bounded_service.
        rewrite EQs (leqRW BOUND) leq_sub2r //.
        by apply H_valid_model_with_bounded_nonpreemptive_segments. }
    Qed.

  End LongestBusyIntervalWithPIIsValid.

  (** Let [L] be any positive constant satisfying the total-RBF fixpoint
      condition. When there is no service inversion at the beginning of a busy
      interval, one can show that there is no carry-in workload (including the
      lower-priority workload). This allows us to bound the interfering workload
      within a busy interval with [total_RBF L] without adding an extra [+
      blocking_bound] as in the case of the general JLFP bound. For the case
      when there is service inversion, we show that
      [longest_busy_interval_with_pi L] is bounded by [SBF L]. *)
  Variable L : duration.
  Hypothesis H_L_positive : L > 0.
  Hypothesis H_fixed_point : total_request_bound_function ts L <= SBF L.

  (** We additionally require that the maximum non-preemptive segment
      of each task in [ts] does not exceed its WCET. *)
  Hypothesis H_task_max_nps_le_task_cost :
    forall tsk, tsk \in ts -> task_max_nonpreemptive_segment tsk <= task_cost tsk.

  (** We establish that [SBF L] bounds [longest_busy_interval_with_pi L]. This
      follows from the fixpoint condition, which dominates the higher-or-equal
      priority workload component, and from [H_task_max_nps_le_task_cost], which
      bounds the service-inversion component. *)
  Lemma longest_bi_with_pi_bounded_by_sbf :
    longest_busy_interval_with_pi L <= SBF L.
  Proof.
    eapply leq_trans; last by apply H_fixed_point.
    unfold longest_busy_interval_with_pi.
    apply/bigmax_leqP_seq => tskl IN DLT.
    unfold total_request_bound_function.
    rewrite [leqRHS](bigID (fun tskh => task_deadline tskh < task_deadline tskl)) //=.
    rewrite addnC leq_add //.
    eapply leq_trans; last by apply bigmax_leq_sum.
    apply: bigmaxn_sup_seq.
    { apply IN. }
    { by rewrite -leqNgt leqnn. }
    { apply: leq_trans; last apply task_rbf_ge_task_cost => //.
      - by apply: leq_trans; [ | by apply H_task_max_nps_le_task_cost]; lia.
      - by move: DLT => /andP [_ DLT]; apply: DLT.
    }
  Qed.

  (** Consider a busy-interval prefix <<[t1, t2)>> with [t1 + L <= t2].
      We bound the sum of higher-or-equal-priority workload and service
      inversion in <<[t1, t1 + L)>> by [SBF L].

      If there is no service inversion in this interval, we bound the
      workload using the total request-bound function and apply the
      fixpoint condition. Otherwise, we bound the sum by
      [longest_busy_interval_with_pi L] and apply
      [longest_bi_with_pi_bounded_by_sbf]. *)
  Local Lemma total_workload_is_bounded :
    forall j t1 t2,
      arrives_in arr_seq j ->
      job_of_task tsk j ->
      job_cost_positive j ->
      busy_interval_prefix arr_seq sched j t1 t2 ->
      t1 + L <= t2 ->
      workload_of_hep_jobs arr_seq j t1 (t1 + L)
      + cumulative_service_inversion arr_seq sched j t1 (t1 + L)
      <= SBF L.
  Proof.
    move=> j t1 t2 ARR TSK POS PREF LE.
    case: (posnP (cumulative_service_inversion arr_seq sched j t1 (t1 + L))) => [ZERO|INV].
    - rewrite ZERO addn0.
      eapply leq_trans; last by apply H_fixed_point.
      by apply hep_workload_le_total_rbf.
    - eapply leq_trans; last by apply longest_bi_with_pi_bounded_by_sbf.
      rewrite addnC -workload_job_and_ahep_eq_workload_hep //.
      rewrite [X in _ + X <= _]addnC -cumulative_iw_hep_eq_workload_of_ohep //.
      by eapply longest_bi_with_pi_bound_is_valid; eauto 2.
  Qed.

  (** Applying [total_workload_bound_implies_bounded_busy_intervals]
      with the workload bound proved above, we conclude that busy
      intervals of jobs released by task [tsk] are bounded by [L]. *)
  Lemma busy_intervals_are_bounded_rs_edf :
    busy_intervals_are_bounded_by arr_seq sched tsk L.
  Proof.
    apply: total_workload_bound_implies_bounded_busy_intervals => //.
    exact: total_workload_is_bounded.
  Qed.

End BoundedBusyIntervals.
