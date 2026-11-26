Require Export prosa.analysis.abstract.restricted_supply.abstract_rta.
Require Export prosa.analysis.abstract.restricted_supply.iw_instantiation.
Require Export prosa.analysis.facts.busy_interval.carry_in.
Require Export prosa.analysis.definitions.sbf.busy.

(** * Sufficient Conditions for Bounded Busy Intervals for RS JLFP *)

(** We give a sufficient condition for bounding busy intervals by [L].
    Consider the first [L] time units of any busy-interval prefix
    whose length is at least [L]. The condition requires that the
    sum of higher-or-equal-priority workload and service inversion
    in this interval does not exceed [SBF L].

    We then derive this condition from the total request-bound
    function and a bound on service inversion. *)
Section BoundedBusyIntervals.

  (** Consider any type of tasks ... *)
  Context {Task : TaskType}.
  Context `{TaskCost Task}.

  (**  ... and any type of jobs associated with these tasks. *)
  Context {Job : JobType}.
  Context `{JobTask Job Task}.
  Context `{JobArrival Job}.
  Context `{JobCost Job}.

  (** Consider any kind of fully supply-consuming unit-supply
      uniprocessor model. *)
  Context `{PState : ProcessorState Job}.
  Hypothesis H_uniprocessor_proc_model : uniprocessor_model PState.
  Hypothesis H_unit_supply_proc_model : unit_supply_proc_model PState.
  Hypothesis H_consumed_supply_proc_model : fully_consuming_proc_model PState.

  (** Consider a JLFP policy that indicates a higher-or-equal priority
      relation, and assume that the relation is reflexive. *)
  Context {JLFP : JLFP_policy Job}.
  Hypothesis H_priority_is_reflexive : reflexive_job_priorities JLFP.

  (** Consider any valid arrival sequence. *)
  Variable arr_seq : arrival_sequence Job.
  Hypothesis H_valid_arrival_sequence : valid_arrival_sequence arr_seq.

  (** Next, consider a schedule of this arrival sequence. *)
  Variable sched : schedule PState.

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

  (** ** Facts About Busy-Interval Prefixes *)

  (** Before bounding busy intervals, we establish a few facts about
      their prefixes. *)
  Section BusyIntervalFacts.

    (** We state the following properties separately so that each lemma depends
        only on the properties it needs. If they are bundled in one predicate then
        the automation will drag in dependencies for lemmas that do not need it. *)
    Hypothesis H_jobs_come_from_arrival_sequence :
      jobs_come_from_arrival_sequence sched arr_seq.

    (** Assume that jobs do not execute before arrival or after completion. *)
    Hypothesis H_jobs_must_arrive_to_execute : jobs_must_arrive_to_execute sched.
    Hypothesis H_completed_jobs_dont_execute : completed_jobs_dont_execute sched.

    (** Assume that the schedule is work-conserving in the abstract sense. *)
    Hypothesis H_work_conserving : abstract.definitions.work_conserving arr_seq sched.

    (** Consider any job [j] of task [tsk] that has a positive job cost
        and is in the arrival sequence. *)
    Variable j : Job.
    Hypothesis H_j_arrives : arrives_in arr_seq j.
    Hypothesis H_job_cost_positive : job_cost_positive j.

    (** First, we note that, since job [j] is pending at time
        [job_arrival j], there is a (potentially unbounded) busy
        interval that starts no later than at the arrival of [j]. *)
    Lemma busy_interval_prefix_exists :
      exists t1,
        t1 <= job_arrival j
        /\ busy_interval_prefix arr_seq sched j t1 (job_arrival j).+1.
    Proof.
      edestruct busy_interval.exists_busy_interval_prefix
        with (j := j) (t_busy := job_arrival j) as [t1 [PREFIX START]]; eauto 2 => //.
      - by apply: job_pending_at_arrival => //.
      - move: START => /andP [START AFTER]; exists t1; split=> //.
        by apply instantiated_busy_interval_prefix_equivalent_busy_interval_prefix => //.
    Qed.

    (** Let <<[t1, t2)>> be a busy-interval prefix. *)
    Variable t1 t2 : instant.
    Hypothesis H_busy_prefix : busy_interval_prefix arr_seq sched j t1 t2.

    (** We show that the service of higher-or-equal-priority jobs is
        less than the workload of higher-or-equal-priority jobs in any
        subinterval <<[t1, t)>> of the interval <<[t1, t2)>>. *)
    Lemma service_lt_workload_in_busy :
      forall t,
        t1 < t < t2 ->
        service_of_hep_jobs arr_seq sched j t1 t
        < workload_of_hep_jobs arr_seq j t1 t.
    Proof.
      move=> t /andP [LO HI]; rewrite ltnNge; apply/negP => LE.
      move: H_busy_prefix => [_ [QT [NQT _]]].
      apply: (NQT t); first by apply/andP; split.
      move=> jo ARR HEP BEFORE.
      case: (ltnP (job_arrival jo) t1) => [EARLY|LATE].
      - eapply completion_monotonic; last by apply QT => //.
        by lia.
      - eapply workload_eq_service_impl_all_jobs_have_completed
          with (P := hep_job^~ j) (t1 := t1) (t2 := t) => //.
        + apply/eqP; rewrite eqn_leq; apply/andP; split=> //.
          by apply: service_of_jobs_le_workload => //.
    Qed.

    (** Consider a subinterval <<[t1, t1 + Δ)>> of the interval
        <<[t1, t2)>>. We show that the sum of [j]'s workload and the cumulative
        workload in <<[t1, t1 + Δ)>> is strictly larger than [Δ]. *)
    Lemma workload_exceeds_interval :
      forall Δ,
        0 < Δ ->
        t1 + Δ < t2 ->
        Δ < workload_of_job arr_seq j t1 (t1 + Δ) + cumulative_interfering_workload j t1 (t1 + Δ).
    Proof.
      move=> δ POS LE; move: (H_busy_prefix) => PREF.
      apply leq_ltn_trans with (service_during sched j t1 (t1 + δ) + cumulative_interference j t1 (t1 + δ)).
      { eapply lower_bound_on_service.interference_is_complement_to_schedule
          with (t1 := t1) (t2 := t2) => //.
        by apply instantiated_busy_interval_prefix_equivalent_busy_interval_prefix => //.
      }
      rewrite cumulative_interfering_workload_split // cumulative_interference_split //.
      rewrite cumulative_iw_hep_eq_workload_of_ohep cumulative_i_ohep_eq_service_of_ohep //; first by apply PREF.
      rewrite -[leqRHS]addnC -[leqRHS]addnA [(_ + workload_of_job _ _ _ _)]addnC.
      rewrite workload_job_and_ahep_eq_workload_hep //.
      rewrite -addnC -addnA [(_ + service_during _ _ _ _ )]addnC.
      rewrite service_plus_ahep_eq_service_hep //; first by move: PREF => [_ [_ [_ /andP [A B]]]].
      rewrite ltn_add2l.
      by apply: service_lt_workload_in_busy; eauto; lia.
    Qed.

  End BusyIntervalFacts.

  (** ** A Sufficient Condition Based on Total Workload *)

  (** For the busy-interval bounds, assume a valid schedule of
      the arrival sequence ... *)
  Hypothesis H_valid_schedule_of_arrivals : valid_schedule_of_arrivals sched arr_seq.

  (** ... that is work-conserving in the abstract sense. *)
  Hypothesis H_work_conserving : abstract.definitions.work_conserving arr_seq sched.

  Section TotalWorkloadBound.

    (** Consider a task to be analyzed and a unit SBF valid within its
        jobs' busy intervals. *)
    Variable tsk : Task.
    Context {SBF : SupplyBoundFunction}.
    Hypothesis H_valid_SBF : valid_busy_sbf arr_seq sched tsk SBF.
    Hypothesis H_unit_SBF : unit_supply_bound_function SBF.

    (** Let [L] be a positive duration. We will show that busy
        intervals have length at most [L]. *)
    Variable L : duration.
    Hypothesis H_L_positive : 0 < L.

    (** Assume that, for every busy-interval prefix <<[t1, t2)>> with
        [t1 + L <= t2], the sum of higher-or-equal-priority workload and
        service inversion in <<[t1, t1 + L)>> is at most [SBF L]. *)
    Hypothesis H_total_workload_is_bounded :
      forall j t1 t2,
        arrives_in arr_seq j ->
        job_of_task tsk j ->
        job_cost_positive j ->
        busy_interval_prefix arr_seq sched j t1 t2 ->
        t1 + L <= t2 ->
        workload_of_hep_jobs arr_seq j t1 (t1 + L)
        + cumulative_service_inversion arr_seq sched j t1 (t1 + L)
        <= SBF L.

    Section JobBound.

      (** Consider any job [j] of task [tsk] that has a positive job
          cost and is in the arrival sequence. *)
      Variable j : Job.
      Hypothesis H_j_arrives : arrives_in arr_seq j.
      Hypothesis H_job_of_tsk : job_of_task tsk j.
      Hypothesis H_job_cost_positive : job_cost_positive j.

      (** In <<[t1, t1 + L)>>, blackouts account for at most
          [L - SBF L] time units. Combining this with
          [H_total_workload_is_bounded] shows that [j]'s workload
          plus the cumulative interfering workload in this interval
          is at most [L]. *)
      Local Lemma total_workload_with_blackouts_is_bounded t1 t2 :
        busy_interval_prefix arr_seq sched j t1 t2 ->
        t1 + L <= t2 ->
        workload_of_job arr_seq j t1 (t1 + L)
        + cumulative_interfering_workload j t1 (t1 + L)
        <= L.
      Proof.
        move=> PREF LE.
        rewrite cumulative_interfering_workload_split cumulative_iw_hep_eq_workload_of_ohep //.
        rewrite addnCA -addnA [X in _ + X <= _]addnC.
        rewrite workload_job_and_ahep_eq_workload_hep //.
        apply leq_trans with (n := (L - SBF L) + SBF L).
        - apply leq_add.
          + eapply blackout_during_bound_SBF; try exact H_valid_SBF; eauto 2.
            by split.
          + by apply: H_total_workload_is_bounded.
        - rewrite subnK //.
          by apply: sbf_bounded_by_duration => //.
      Qed.

      (** The preceding workload bound implies that [j] arrives before
          [t1 + L] whenever <<[t1, job_arrival j + 1)>> is a busy-interval
          prefix. Otherwise, the workload in <<[t1, t1 + L)>> would
          exceed [L]. *)
      Local Lemma job_arrival_is_bounded t1 :
        busy_interval_prefix arr_seq sched j t1 (job_arrival j).+1 ->
        job_arrival j < t1 + L.
      Proof.
        move=> PREF; rewrite ltnNge; apply/negP => LE.
        apply/negP: (leqnn L); rewrite -ltnNge.
        eapply ltn_leq_trans; last by apply: total_workload_with_blackouts_is_bounded PREF _; lia.
        eapply workload_exceeds_interval; eauto 2 => //; lia.
      Qed.

      (** Having bounded [j]'s arrival time, we first consider the case
          where <<[t1, t1 + L)>> is also a busy-interval prefix.
          The workload bound then ensures that the busy interval ends
          no later than [t1 + L]. *)
      Local Lemma busy_prefix_is_bounded t1 :
        busy_interval_prefix arr_seq sched j t1 (job_arrival j).+1 ->
        busy_interval_prefix arr_seq sched j t1 (t1 + L) ->
        exists t2, job_arrival j < t2 /\ t2 <= t1 + L
                   /\ definitions.busy_interval sched j t1 t2.
      Proof.
        move=> PREF HORIZON.
        eapply busy_interval.busy_interval_is_bounded; eauto 2 => //.
        - by eapply instantiated_i_and_w_no_speculative_execution; eauto 2 => //.
        - by apply: job_pending_at_arrival => //.
        - by apply instantiated_busy_interval_prefix_equivalent_busy_interval_prefix => //.
        - by apply: total_workload_with_blackouts_is_bounded HORIZON _.
      Qed.

    End JobBound.

    (** In the other case, <<[t1, t1 + L)>> is not a busy-interval
        prefix. Since [j] arrives before [t1 + L], its busy interval
        must end by [t1 + L] in this case as well. Combining both
        cases yields the desired busy-interval bound for every
        positive-cost job of task [tsk] in the arrival sequence. *)
    Theorem total_workload_bound_implies_bounded_busy_intervals :
      busy_intervals_are_bounded_by arr_seq sched tsk L.
    Proof.
      move=> j ARR TSK POS.
      edestruct busy_interval_prefix_exists as [t1 [START PREF]]; eauto 2 => //.
      exists t1.
      case: (busy_interval_prefix_case sched j t1 (t1 + L)) => [HORIZON|NOHORIZON].
      - edestruct busy_prefix_is_bounded as [t2 [AFTER [BOUND BUSY]]]; eauto 2.
        + by apply instantiated_busy_interval_prefix_equivalent_busy_interval_prefix.
        + exists t2; split; last by split.
          by apply/andP; split.
      - case: (terminating_busy_prefix_is_busy_interval sched j POS
                 t1 (job_arrival j).+1 (t1 + L)) => //.
        + by rewrite -ltnS; apply: job_arrival_is_bounded.
        + by apply instantiated_busy_interval_prefix_equivalent_busy_interval_prefix.
        + move=> t2 BUSY; exists t2; split.
          * by move: BUSY => [[/andP [START' AFTER] _] _]; apply/andP; split.
          * split=> //; rewrite leqNgt; apply/negP => LONG.
            apply NOHORIZON; split.
            { apply/andP; split=> //.
              by apply: job_arrival_is_bounded. }
            split; first by apply BUSY.
            move=> t /andP [LO HI]; apply BUSY.
            by apply/andP; split=> //; lia.
    Qed.

  End TotalWorkloadBound.

  (** ** A Sufficient Condition Based on Arrival Curves *)

  (** We now bound the total workload using arrival curves and a bound on service
      inversion. *)
  Section RequestBoundFunctions.

    (** Consider an arbitrary task set [ts], ... *)
    Variable ts : list Task.

    (** ... assume that all jobs come from the task set, ... *)
    Hypothesis H_all_jobs_from_taskset : all_jobs_from_taskset arr_seq ts.

    (** ... and that the cost of a job does not exceed its task's WCET. *)
    Hypothesis H_valid_job_cost : arrivals_have_valid_job_costs arr_seq.

    (** Let [max_arrivals] be a family of valid arrival curves. *)
    Context `{MaxArrivals Task}.
    Hypothesis H_is_arrival_curve : taskset_respects_max_arrivals arr_seq ts.

    (** Let [tsk] be any task to be analyzed. *)
    Variable tsk : Task.

    (** Consider a unit SBF valid in busy intervals (w.r.t. task
        [tsk]). That is, (1) [SBF 0 = 0], (2) for any duration [Δ], the
        supply produced during a busy-interval prefix of length [Δ] is
        at least [SBF Δ], and (3) [SBF] makes steps of at most one. *)
    Context {SBF : SupplyBoundFunction}.
    Hypothesis H_valid_SBF : valid_busy_sbf arr_seq sched tsk SBF.
    Hypothesis H_unit_SBF : unit_supply_bound_function SBF.

    (** Let [blocking_bound] be a function that bounds the priority inversion
        caused by lower-priority jobs, where the argument [A] in [blocking_bound A]
        is the relative offset (w.r.t. the beginning of the corresponding busy
        interval) of a job to be analyzed. *)
    Variable blocking_bound : duration -> duration.

    (** Assume that the service inversion is bounded by the blocking
        bound, ... *)
    Hypothesis H_service_inversion_bounded :
      service_inversion_is_bounded_by arr_seq sched tsk blocking_bound.

    (** ... and that [blocking_bound] reaches its maximum at [0]. *)
    Hypothesis H_blocking_bound_max :
      forall A, blocking_bound 0 >= blocking_bound A.

    (** Let [L] be any positive fixed point of busy-interval recurrence
        [blocking_bound 0 + total_rbf ts L <= SBF L]. *)
    Variable L : duration.
    Hypothesis H_L_positive : 0 < L.
    Hypothesis H_fixed_point :
      blocking_bound 0 + total_request_bound_function ts L <= SBF L.

    (** Consider a busy-interval prefix <<[t1, t2)>> with [t1 + L <= t2].
        The fixpoint condition bounds the sum of higher-or-equal-priority
        workload and service inversion in <<[t1, t1 + L)>> by [SBF L]. *)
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
      eapply leq_trans; last by apply H_fixed_point.
      rewrite addnC; apply leq_add.
      - eapply leq_trans; last apply H_blocking_bound_max.
        eapply leq_trans; last by apply H_service_inversion_bounded.
        by apply service_inversion_widen.
      - by apply hep_workload_le_total_rbf.
    Qed.

    (** Applying [total_workload_bound_implies_bounded_busy_intervals]
        with the workload bound proved above, we conclude that busy
        intervals of jobs released by task [tsk] are bounded by [L]. *)
    Lemma busy_intervals_are_bounded_rs_jlfp :
      busy_intervals_are_bounded_by arr_seq sched tsk L.
    Proof.
      apply: total_workload_bound_implies_bounded_busy_intervals => //.
      exact: total_workload_is_bounded.
    Qed.

  End RequestBoundFunctions.

End BoundedBusyIntervals.
