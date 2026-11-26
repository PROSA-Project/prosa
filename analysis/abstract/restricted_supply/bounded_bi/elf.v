Require Export prosa.analysis.facts.blocking_bound.elf.
Require Export prosa.analysis.abstract.restricted_supply.abstract_rta.
Require Export prosa.analysis.abstract.restricted_supply.iw_instantiation.
Require Export prosa.analysis.abstract.restricted_supply.bounded_bi.jlfp.
Require Export prosa.analysis.definitions.sbf.busy.
Require Export prosa.analysis.facts.priority.jlfp_with_fp.

(** * Sufficient Condition for Bounded Busy Intervals for RS ELF *)

(** In this section, we show that the existence of [L] such that [B +
    total_hep_rbf L <= SBF L], where [B] is the blocking bound and
    [SBF] is a supply-bound function, is a sufficient condition for
    the existence of bounded busy intervals under ELF scheduling with a
    restricted-supply processor model. *)
Section BoundedBusyIntervals.

  (** Consider any type of tasks with relative priority-points ... *)
  Context {Task : TaskType}.
  Context `{TaskCost Task}.
  Context `{PriorityPoint Task}.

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

  (** Consider an FP policy that indicates a higher-or-equal priority relation. *)
  Context (FP : FP_policy Task).

  (** Assume ELF scheduling. *)
  Context {JLFP : JLFP_policy Job}.
  Hypothesis H_policy_is_ELF : policy_is_ELF FP JLFP.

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

  (** Further assume that the schedule follows the ELF scheduling policy. *)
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
  Hypothesis H_work_conserving : definitions.work_conserving arr_seq sched.

  (** Consider an arbitrary task set [ts], ... *)
  Variable ts : list Task.

  (** ... assume that all jobs come from the task set, ... *)
  Hypothesis H_all_jobs_from_taskset : all_jobs_from_taskset arr_seq ts.

  (** ... and that the cost of a job does not exceed its task's WCET. *)
  Hypothesis H_valid_job_cost : arrivals_have_valid_job_costs arr_seq.

  (** Let [max_arrivals] bound the arrivals of each task in [ts]. *)
  Context `{MaxArrivals Task}.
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

  (** The next step is to establish a bound on the maximum busy-window length,
      which aRSA requires to be given. To this end, let [L] be any positive
      fixed point of the busy-interval recurrence. As the lemma
      [busy_intervals_are_bounded_rs_elf] shows, under ELF scheduling, this is
      sufficient to guarantee that all busy intervals are bounded by [L]. *)
  Variable L : duration.
  Hypothesis H_L_positive : 0 < L.
  Hypothesis H_fixed_point :
    forall (A : duration),
      blocking_bound ts tsk A + total_hep_request_bound_function_FP ts tsk L <= SBF L.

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
    eapply leq_trans; last by apply (H_fixed_point (job_arrival j - t1)).
    rewrite addnC; apply leq_add.
    - apply leq_trans with (n := cumulative_service_inversion arr_seq sched j t1 t2).
      + by apply: service_inversion_widen.
      + eapply service_inversion_is_bounded with (blocking_bound := blocking_bound ts tsk) => //.
        by move=> jo t t' ARRo TSKo PREFo; apply: nonpreemptive_segments_bounded_by_blocking => //.
    - apply workload_of_jobs_bounded => // j'.
      move: TSK => /eqP <-.
      by apply: FP_policy_task_priority_order.
  Qed.

  (** Applying [total_workload_bound_implies_bounded_busy_intervals]
      with the workload bound proved above, we conclude that busy
      intervals of jobs released by task [tsk] are bounded by [L]. *)
  Lemma busy_intervals_are_bounded_rs_elf :
    busy_intervals_are_bounded_by arr_seq sched tsk L.
  Proof.
    apply: total_workload_bound_implies_bounded_busy_intervals => //.
    exact: total_workload_is_bounded.
  Qed.

End BoundedBusyIntervals.
