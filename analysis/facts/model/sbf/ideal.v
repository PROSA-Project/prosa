Require Export prosa.analysis.definitions.sbf.pred.
Require Import prosa.analysis.facts.model.ideal.schedule.

(** * Supply on an Ideal Uniprocessor *)

(** On an ideal uniprocessor, there are no supply restrictions. *)
Lemma ideal_sbf_valid :
  forall {Job : JobType} (arr_seq : arrival_sequence Job)
         (sched : schedule (ideal.processor_state Job)) P,
    valid_pred_sbf arr_seq sched P id.
Proof.
  move=> Job arr_seq sched P; split => // j t1 t2 _ _ t _.
  rewrite /= -[leqLHS]muln1 -sum_nat_const_nat.
  by apply: leq_sum => i _; apply: ideal_proc_has_supply.
Qed.
