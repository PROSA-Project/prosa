Require Export prosa.analysis.facts.model.service_of_jobs.

(** * Service and Workload in Busy Intervals *)

(** In this file, we relate the service received by higher-or-equal-priority
    jobs to their workload during a busy-interval prefix. *)
Section ServiceInBusyIntervals.

  (** Consider any type of jobs ... *)
  Context {Job : JobType} `{JobArrival Job} `{JobCost Job}.

  (** ... and a JLFP policy defined on these jobs. *)
  Context {JLFP : JLFP_policy Job}.

  (** Consider any kind of processor state model. *)
  Context {PState : ProcessorState Job}.

  (** Consider an arrival sequence with consistent arrival times ... *)
  Variable arr_seq : arrival_sequence Job.
  Hypothesis H_arrival_times_are_consistent : consistent_arrival_times arr_seq.

  (** ... and a unit-service schedule ... *)
  Variable sched : schedule PState.
  Hypothesis H_unit_service_schedule : unit_service_schedule sched.

  (** ... where jobs do not execute before arrival or after completion. *)
  Hypothesis H_jobs_must_arrive_to_execute : jobs_must_arrive_to_execute sched.
  Hypothesis H_completed_jobs_dont_execute : completed_jobs_dont_execute sched.

  (** Consider any job [j]. *)
  Variable j : Job.

  (** Let <<[t1, t2)>> be a busy-interval prefix of [j]. *)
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

End ServiceInBusyIntervals.
