Require Export prosa.model.task.preemption.parameters.
Require Export prosa.analysis.facts.model.preemption.
Require Export prosa.analysis.facts.busy_interval.hep_at_pt.

(** * Priority Inversion in a Busy Interval *)
(** In this module, we reason about priority inversion that occurs during a busy
    interval due to non-preemptive sections. *)
Section PriorityInversionIsBounded.

  (** Consider any type of tasks ... *)
  Context {Task : TaskType}.

  (**  ... and any type of jobs associated with these tasks. *)
  Context {Job : JobType}.
  Context `{JobTask Job Task}.
  Context `{JobArrival Job}.
  Context `{JobCost Job}.

  (** Consider any valid arrival sequence ... *)
  Variable arr_seq : arrival_sequence Job.
  Hypothesis H_valid_arrivals : valid_arrival_sequence arr_seq.

  (** ... and any valid uniprocessor schedule of this arrival sequence. *)
  Context {PState : ProcessorState Job}.
  Hypothesis H_uni : uniprocessor_model PState.
  Variable sched : schedule PState.
  Hypothesis H_valid_schedule_of_arrivals : valid_schedule_of_arrivals sched arr_seq.

  (** Consider a JLFP policy that indicates a higher-or-equal priority relation,
      and assume that the relation is reflexive and transitive. *)
  Context {JLFP : JLFP_policy Job}.
  Hypothesis H_priority_is_reflexive : reflexive_job_priorities JLFP.
  Hypothesis H_priority_is_transitive : transitive_job_priorities JLFP.

  (** Consider a valid preemption model with known maximum non-preemptive
      segment lengths. *)
  Context `{TaskMaxNonpreemptiveSegment Task} `{JobPreemptable Job}.
  Hypothesis H_valid_preemption_model : valid_preemption_model arr_seq sched.

  (** Further, allow for any work-bearing notion of job readiness. *)
  Context {RM : JobReady Job PState}.
  Hypothesis H_job_ready : work_bearing_readiness RM arr_seq sched.

  (** Assume that the schedule respects the scheduling policy at every
      preemption point. *)
  Hypothesis H_respects_policy :
    respects_JLFP_policy arr_seq sched JLFP.

  (** Consider any job [j] of [tsk] with positive job cost. *)
  Variable j : Job.
  Hypothesis H_j_arrives : arrives_in arr_seq j.
  Hypothesis H_job_cost_positive : job_cost_positive j.

  (** Consider any busy interval prefix <<[t1, t2)>> of job [j]. *)
  Variable t1 t2 : instant.
  Hypothesis H_busy_interval_prefix :
    busy_interval_prefix arr_seq sched j t1 t2.

  (** ** Lower Priority In Busy Intervals *)
  (** First, we state some basic properties about a lower priority job executing
      in the busy interval of the job under consideration. From the definition
      of the busy interval it follows that a lower priority job can only be
      executing inside the busy interval as a result of priority inversion. *)
  Section LowerPriorityJobScheduled.

    (** Consider a lower-priority job. *)
    Variable jlp : Job.
    Hypothesis H_jlp_lp : ~~hep_job jlp j.

    (** Consider an instant [t] within the busy window of the job such that
        [jlp] is scheduled at [t]. *)
    Variable t : instant.
    Hypothesis H_t_in_busy : t1 <= t < t2.
    Hypothesis H_jlp_scheduled_at_t : scheduled_at sched jlp t.

    (** First, we prove that no time from [t1] up to the instant [t] can
        be a preemption point. *)
    Lemma lower_priority_job_scheduled_implies_no_preemption_time :
      forall t',
        t1 <= t' <= t ->
        ~~ preemption_time arr_seq sched t'.
    Proof.
      move => t' /andP[LE1 GT1].
      apply /negP => PT.
      move: H_jlp_lp => /negP LP; apply: LP.
      have [ptst [IN1 [PTT STT]]] :
        exists ptst : nat,
          t' <= ptst <= t /\ preemption_time arr_seq sched ptst /\ scheduled_at sched jlp ptst.
      { by apply: scheduling_of_any_segment_starts_with_preemption_time_continuously_sched => //=. }
      apply: (scheduled_at_preemption_time_implies_higher_or_equal_priority arr_seq _ _ sched _ _ _ _ j _ _ t1 t2 _ ptst) => //.
      by lia.
    Qed.

    (** Then it follows that the job must have been continuously scheduled from
        [t1] up to [t]. *)
    Lemma lower_priority_job_continuously_scheduled :
      forall t',
        t1 <= t' <= t ->
        scheduled_at sched jlp t'.
    Proof.
      move => t' IN.
      move : IN => /andP [IN1' IN2'].
      apply: neg_pt_scheduled_continuously_after => //.
      move => ??.
      apply lower_priority_job_scheduled_implies_no_preemption_time.
      by lia.
    Qed.

    (** Any lower-priority jobs that are scheduled inside the
        busy-interval prefix <<[t1,t2)>> must arrive before that interval. *)
    Lemma low_priority_job_arrives_before_busy_interval_prefix :
      job_arrival jlp < t1.
    Proof.
      have SCHED1 : scheduled_at sched jlp t1.
      { apply lower_priority_job_continuously_scheduled => //. lia. }
      have ARR1: job_arrival jlp <= t1 by apply: (has_arrived_scheduled sched jlp _ t1 SCHED1).
      rewrite /has_arrived leq_eqVlt in ARR1.
      move : ARR1 => /orP[/eqP EQ| ?]; last by done.
      exfalso.
      have PP := scheduling_of_any_segment_starts_with_preemption_time _
                   arr_seq H_valid_arrivals
                   sched _ _
                   H_valid_preemption_model jlp t H_jlp_scheduled_at_t.
      feed_n 3 PP => //.
      move: PP => [pt [/andP [NEQ1 NEQ2] [PT FA]]].
      contradict PT.
      apply /negP.
      by apply (lower_priority_job_scheduled_implies_no_preemption_time ) => //=; lia.
    Qed.

    (** Finally, we show that lower-priority jobs that are scheduled
        inside the busy-interval prefix <<[t1,t2)>> must also be scheduled
        before the interval. *)
    Lemma low_priority_job_scheduled_before_busy_interval_prefix :
      exists t', t' < t1 /\ scheduled_at sched jlp t'.
    Proof.
      move: H_t_in_busy => /andP [GE LT].
      have ARR := low_priority_job_arrives_before_busy_interval_prefix .
      exists t1.-1; split.
      { by rewrite prednK; first apply leq_ltn_trans with (job_arrival jlp). }
      eapply neg_pt_scheduled_at => //.
      - rewrite prednK; first by apply leq_ltn_trans with (job_arrival jlp).
        apply lower_priority_job_continuously_scheduled => //. lia.
      - rewrite prednK; first by apply leq_ltn_trans with (job_arrival jlp).
        apply lower_priority_job_scheduled_implies_no_preemption_time.
        by lia.
    Qed.

  End LowerPriorityJobScheduled.

  (** In this section, we identify sufficient conditions under which
      lower-priority jobs are not scheduled during the busy interval
      prefix of job [j]. *)
  Section LowerPriorityJobNotScheduled.

    (** Consider a lower-priority job [jlp]. *)
    Variable jlp : Job.
    Hypothesis H_jlp_lower_priority : ~~ hep_job jlp j.

    (** If a lower-priority job [jlp] arrives during the busy interval
        prefix <<[t1, t2)>>, then it is not scheduled at any earlier
        time [t] within the prefix. *)
    Corollary lp_job_should_arrive_early_for_pi :
      forall t t_arr,
        (jlp \in arrivals_between arr_seq t1 t_arr) ->
        t_arr <= t2 ->
        t1 <= t < t_arr ->
        ~~ scheduled_at sched jlp t.
    Proof.
      move=> t t_arr IN LE NEQ.
      apply/negP => SCHED.
      eapply low_priority_job_arrives_before_busy_interval_prefix in SCHED => //; last lia.
      apply in_arrivals_implies_arrived_between in IN => //.
      move: IN => /andP [IN1 IN2].
      by lia.
    Qed.

    (** If there is no priority inversion at the beginning of the busy
        interval prefix, then no lower-priority job [jlp] is scheduled
        at any time in <<[t1, t2)>>. *)
    Corollary lower_priority_jobs_never_scheduled_if_no_inversion :
      forall t,
        t1 <= t < t2 ->
        ~~ priority_inversion arr_seq sched j t1 ->
        ~~ scheduled_at sched jlp t.
    Proof.
      move=> t NEQ NPI; apply/negP => SCHED; move: (SCHED) => SCHEDt1.
      eapply lower_priority_job_continuously_scheduled with (t' := t1) in SCHEDt1 ; eauto 1; last by lia.
      move: SCHED SCHEDt1 => _ SCHED; move: NPI => /negP NPI; apply: NPI.
      apply/andP; split.
      { rewrite mem_filter negb_and; apply/orP; left; apply/negP => SCHEDj.
        have EQ: j = jlp by apply: uniprocessor_scheduled_at_unique => //.
        by subst; move: H_jlp_lower_priority => /negP LP; apply LP, H_priority_is_reflexive.
      }
      apply/hasP; exists jlp; last by done.
      by rewrite mem_filter SCHED //=; apply: arrivals_up_to_scheduled_at.
    Qed.

  End LowerPriorityJobNotScheduled.

  (** In this section, we prove that priority inversion only
      occurs at the start of the busy window and occurs due to only
      one job. *)
  Section SingleJob.

    (** Suppose job [j] incurs priority inversion at a time [t_pi] in its busy window. *)
    Variable t_pi : instant.
    Hypothesis H_from_t1_before_t2 : t1 <= t_pi < t2.
    Hypothesis H_PI_occurs : priority_inversion arr_seq sched j t_pi.

    (** First, we show that there is no preemption time in the interval <<[t1,t_pi]>>. *)
    Lemma no_preemption_time_before_pi :
      forall t,
        t1 <= t <= t_pi ->
        ~~ preemption_time arr_seq sched t.
    Proof.
      move => ppt intl.
      move : H_PI_occurs => /uni_priority_inversion_P PI.
      feed_n 5 PI => //=.
      move : PI => [jlp SCHED NHEP].
      by apply (lower_priority_job_scheduled_implies_no_preemption_time jlp NHEP t_pi).
    Qed.

    (** Next, we show that the same job will be scheduled from the start of the
        busy interval to the priority inversion time [t_pi]. *)
    Lemma pi_job_remains_scheduled :
      forall jlp,
        scheduled_at sched jlp t_pi ->
        forall t,
          t1 <= t <= t_pi -> scheduled_at sched jlp t.
    Proof.
      move : H_PI_occurs => /uni_priority_inversion_P PI.
      feed_n 5 PI => //=.
      move : PI => [jlp SCHED NHEP].
      move => jlp1 SCHED3 t IN.
      apply: lower_priority_job_continuously_scheduled => //.
      have -> : jlp1 = jlp by apply: uniprocessor_scheduled_at_unique.
      exact: NHEP.
    Qed.

    (** Thus, priority inversion takes place from the start of the busy interval
        to the instant [t_pi], i.e., priority inversion takes place
        continuously. *)
    Lemma pi_continuous :
      forall t,
        t1 <= t <= t_pi ->
        priority_inversion arr_seq sched j t.
    Proof.
      move: (H_PI_occurs) => /andP[j_nsched_pi /hasP[jlp jlp_sched_pi nHEPj]] t INTL.
      apply /uni_priority_inversion_P => // ; exists jlp => //.
      apply: pi_job_remains_scheduled => //.
      by rewrite -(scheduled_jobs_at_iff arr_seq).
    Qed.

  End SingleJob.

  (** As a simple corollary to the lemmas proved in the previous
      section, we show that for any two jobs [j1] and [j2] that cause
      priority inversion to job [j], it is the case that [j1 = j2]. *)
  Section SingleJobEq.

    (** Consider a time instant [ts1] in <<[t1, t2)>> ... *)
    Variable ts1 : instant.
    Hypothesis H_ts1_in_busy_prefix : t1 <= ts1 < t2.

    (** ... and a lower-priority (w.r.t. job [j]) job [j1] that is
        scheduled at time [ts1]. *)
    Variable j1 : Job.
    Hypothesis H_j1_sched : scheduled_at sched j1 ts1.
    Hypothesis H_j1_lower_prio : ~~ hep_job j1 j.

    (** Similarly, consider a time instant [ts2] in <<[t1, t2)>> ... *)
    Variable ts2 : instant.
    Hypothesis H_ts2_in_busy_prefix : t1 <= ts2 < t2.

    (** ... and a lower-priority job [j2] that is scheduled at time [ts2]. *)
    Variable j2 : Job.
    Hypothesis H_j2_sched : scheduled_at sched j2 ts2.
    Hypothesis H_j2_lower_prio : ~~ hep_job j2 j.

    (** Then, [j1] is equal to [j2]. *)
    Corollary only_one_pi_job :
      j1 = j2.
    Proof.
      have [NEQ|NEQ] := leqP ts1 ts2.
      { apply: uniprocessor_scheduled_at_unique => //.
        apply: pi_job_remains_scheduled; try apply H_j2_sched; try lia.
        by erewrite priority_inversion_hep_job.
      }
      { eapply uniprocessor_scheduled_at_unique with (t := ts2) => //.
        apply: pi_job_remains_scheduled; try apply H_j1_sched; try lia.
        by erewrite priority_inversion_hep_job; try apply H_j1_sched.
      }
    Qed.

  End SingleJobEq.

  (** From the above lemmas, it follows that either job [j] incurs no priority
      inversion at all or certainly at time [t1], i.e., the beginning of its
      busy interval. *)
  Lemma busy_interval_pi_cases :
    cumulative_priority_inversion arr_seq sched j t1 t2 = 0
    \/ priority_inversion arr_seq sched j t1.
  Proof.
    case: (posnP (cumulative_priority_inversion arr_seq sched j t1 t2)); first by left.
    rewrite lt0n sum_nat_seq_neq0 /= // => /hasP[pi].
    rewrite mem_index_iota -lt0n lt0b => INTL PI_pi.
    by right; apply: pi_continuous =>//; lia.
  Qed.

  (** Next, we use the above facts to establish bounds on the maximum priority
      inversion that can be incurred in a busy interval. *)

  (** * Priority Inversion due to Non-Preemptive Sections *)

  (** First, we introduce the notion of the maximum length of a
      nonpreemptive segment among all lower priority jobs (w.r.t. a
      given job [j]) arrived so far. *)
  Definition max_lp_nonpreemptive_segment (j : Job) (t : instant) :=
    \max_(j_lp <- arrivals_before arr_seq t | (~~ hep_job j_lp j) && (job_cost j_lp > 0))
      (job_max_nonpreemptive_segment j_lp - ε).

  (** Note that any bound on the [max_lp_nonpreemptive_segment]
      function can also be a bound on the maximum priority inversion
      (assuming there are no other mechanisms that could cause
      priority inversion). This bound may be different for different
      scheduler and/or task models. Thus, we don't define such a bound
      in this module. *)

  Section TaskMaxNPS.

    (** First, assuming proper non-preemptive sections, ... *)
    Hypothesis H_valid_nps :
      valid_model_with_bounded_nonpreemptive_segments arr_seq sched.

    (** ... we observe that the maximum non-preemptive segment length
        of any task that releases a job with lower priority (w.r.t. a
        given job [j]) and non-zero execution cost upper-bounds the
        maximum possible non-preemptive segment length of any
        lower-priority job. *)
    Lemma max_np_job_segment_bounded_by_max_np_task_segment :
      max_lp_nonpreemptive_segment j t1
      <= \max_(j_lp <- arrivals_between arr_seq 0 t1 | (~~ hep_job j_lp j)
                                                     && (job_cost j_lp > 0))
          (task_max_nonpreemptive_segment (job_task j_lp) - ε).
    Proof.
      rewrite /max_lp_nonpreemptive_segment.
      apply: leq_big_max => j' JINB NOTHEP.
      rewrite leq_sub2r //.
      apply in_arrivals_implies_arrived in JINB.
      by apply H_valid_nps.
    Qed.

  End TaskMaxNPS.

  (** If a preemption point [ppt] exists in a job's busy interval,
      then the job suffers no priority inversion after [ppt]. *)
  Section NoPriorityInversionAfterPreemptionPoint.

    (** Consider the preemption point [ppt]. *)
    Variable ppt : instant.
    Hypothesis H_preemption_point : preemption_time arr_seq sched ppt.
    Hypothesis H_after_t1 : t1 <= ppt.

    (** At any time [t] between [ppt] and the end of the busy interval,
        job [j] suffers no priority inversion. *)
    Lemma no_priority_inversion_after_preemption_point :
      forall t,
        ppt <= t < t2 ->
        ~~ priority_inversion arr_seq sched j t.
    Proof.
      move=> t /andP [pptt tt2].
      apply /negP => PI.
      move: PI => /andP[j_nsched_pi /hasP[jlp jlp_sched_pi nHEPj]].
      have [/eqP SCHED1 //|[j' /eqP SCHED2 //=]] :=
        scheduled_jobs_at_uni_cases arr_seq ltac:(done) sched ltac:(done)
                                                                     ltac:(done) ltac:(done) t; first by rewrite SCHED1 in jlp_sched_pi.
      rewrite SCHED2 mem_seq1 in jlp_sched_pi.
      move : jlp_sched_pi => /eqP HJLP.
      replace j' with jlp in *; clear HJLP.
      move : SCHED2 => /eqP SCHED2.
      rewrite scheduled_jobs_at_scheduled_at in SCHED2 => //=.
      have [ptst [IN1 [PTT STT]]] :
        exists ptst : nat,
          ppt <= ptst <= t /\ preemption_time arr_seq sched ptst /\ scheduled_at sched jlp ptst.
      { by apply: scheduling_of_any_segment_starts_with_preemption_time_continuously_sched. }
       contradict nHEPj.
       apply /negP /negPn.
       apply: scheduled_at_preemption_time_implies_higher_or_equal_priority => //.
       by lia.
    Qed.

    (** The cumulative priority inversion from [ppt] to the end of the
        prefix is therefore zero. *)
    Corollary no_priority_inversion_after_preemption_point' :
      cumulative_priority_inversion arr_seq sched j ppt t2 = 0.
    Proof.
      rewrite big_nat_eq0 => t IN; apply/eqP; rewrite eqb0.
      exact: no_priority_inversion_after_preemption_point.
    Qed.

  End NoPriorityInversionAfterPreemptionPoint.

End PriorityInversionIsBounded.
