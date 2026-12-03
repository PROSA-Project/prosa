Require Export prosa.model.task.preemption.parameters.
Require Export prosa.model.preemption.fully_preemptive.
Require Import prosa.model.schedule.preemption_time.

(** * Preemptions in Fully Preemptive Model *)
(** In this section, we prove that instantiation of predicate
    [job_preemptable] to the fully preemptive model indeed defines
    a valid preemption model. *)
Section FullyPreemptiveModel.

  (** We assume that jobs are fully preemptive. *)
  #[local] Existing Instance fully_preemptive_job_model.

  (**  Consider any type of jobs. *)
  Context {Job : JobType}.
  Context `{JobCost Job}.

  (** Consider any kind of processor state model, ... *)
  Context {PState : ProcessorState Job}.

  (** ... any job arrival sequence, ... *)
  Variable arr_seq : arrival_sequence Job.

  (** ... and any given schedule. *)
  Variable sched : schedule PState.

  (** Then, we prove that fully_preemptive_model is a valid preemption model. *)
  Lemma valid_fully_preemptive_model :
    valid_preemption_model arr_seq sched.
  Proof.
    by intros j ARR; repeat split; intros t CONTR.
  Qed.

  (** Trivially, every instant is a preemption time since any
      running job can yield the processor immediately. *)
  Lemma fully_preemptive_preemption_time :
    forall t, preemption_time arr_seq sched t.
  Proof. by move=> t; rewrite /preemption_time; case: scheduled_job_at. Qed.

  (** We also prove that under the fully preemptive model
      [job_max_nonpreemptive_segment j] is equal to 0, when [job_cost
      j = 0] ... *)
  Lemma job_max_nps_is_0 :
    forall j,
      job_cost j = 0 ->
      job_max_nonpreemptive_segment j = 0.
  Proof.
    move=> j H1.
    rewrite /job_max_nonpreemptive_segment /lengths_of_segments
            /job_preemption_points.
    by rewrite H1 big_nil.
  Qed.

  (** ... or ε when [job_cost j > 0]. *)
  Lemma job_max_nps_is_ε :
    forall j,
      job_cost j > 0 ->
      job_max_nonpreemptive_segment j = ε.
  Proof.
    intros ? POS.
    rewrite /job_max_nonpreemptive_segment /lengths_of_segments
            /job_preemption_points.
    rewrite /job_preemptable /fully_preemptive_job_model.
    rewrite filter_predT.
    apply bigmax_of_uniform_seq.
    - rewrite /range /index_iota subn0.
      by rewrite size_of_seq_of_distances size_iota.
    - by apply distances_of_iota_ε.
  Qed.

End FullyPreemptiveModel.
Global Hint Resolve valid_fully_preemptive_model : basic_rt_facts.
