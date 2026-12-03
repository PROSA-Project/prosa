Require Export prosa.analysis.definitions.density.
Require Export prosa.analysis.definitions.demand_bound_function.
Require Export prosa.model.task.arrival.sporadic_as_curve.

(** * Bounding Processor Demand by Density *)

(** We collect facts relating the density of a sporadic task to its
    demand bound function. We use them to show that if a task set has
    total density at most one, then its total demand bound for any
    interval is at most the length of that interval. *)
Section SporadicDemandBound.

  (** Consider sporadic tasks characterized by a worst-case execution time,
      a relative deadline, and a minimum inter-arrival time. *)
  Context {Task : TaskType} `{TaskCost Task} `{TaskDeadline Task} `{SporadicModel Task}.

  (** To bound one task's demand, we first limit how many of its jobs can
      be both released and due in the same interval. Even with the closest
      possible releases, the interval must span at least [minn D T] time
      units per such job, where [D] is the relative deadline and [T] is
      the minimum inter-arrival time. *)
  Local Lemma time_per_job_in_demand_bound :
    forall D T Δ,
      0 < D ->
      0 < T ->
      div_ceil (Δ - (D - 1)) T * minn D T <= Δ.
  Proof.
    move=> [|d] T Δ // _ POS; rewrite subn1 /=.
    case E: (Δ - d) => [|n]; first by rewrite div_ceil0.
    have -> : div_ceil n.+1 T = (n %/ T).+1
      by rewrite /div_ceil divnS //; case: (T %| n.+1).
    rewrite mulSn.
    apply: (@leq_trans (d.+1 + n)); last by lia.
    apply: leq_add (geq_minl _ _) _.
    apply: (leq_trans _ (leq_divM n T)).
    exact: leq_mul (leqnn _) (geq_minr _ _).
  Qed.

  (** We can now use density to bound a given task's demand in any interval. *)
  Lemma task_dbf_le_density_times_delta :
    forall tsk Δ,
      valid_relative_deadline tsk ->
      valid_task_min_inter_arrival_time tsk ->
      ((task_demand_bound_function tsk Δ)%:R <= task_density tsk * Δ%:R)%R.
  Proof.
    move=> tsk Δ DPOS TPOS.
    rewrite /task_density mulrAC.
    rewrite ler_pdivlMr; first by rewrite ltr0n ltn_min; apply/andP.
    rewrite -!natrM ler_nat.
    rewrite /task_demand_bound_function /task_request_bound_function /=.
    rewrite /task_max_rbf /= mulnAC mulnC.
    by apply: leq_mul => //; apply: time_per_job_in_demand_bound.
  Qed.

  (** Similarly, at the level of a whole task set, the work released
      and due in any interval fits within the interval if the task
      densities sum to at most one. *)
  Lemma total_dbf_density_bound :
    forall ts,
      valid_taskset_inter_arrival_times ts ->
      valid_relative_deadlines ts ->
      (total_density ts <= 1)%R ->
      forall Δ,
        total_demand_bound_function ts Δ <= Δ.
  Proof.
    move=> ts TPOS DPOS DENS Δ.
    rewrite -(ler_nat rat).
    rewrite /total_demand_bound_function natr_sum.
    apply: (le_trans (y := (total_density ts * Δ%:R)%R)).
    - rewrite /total_density mulr_suml !big_seq.
      apply: ler_sum => tsk IN.
      by apply: task_dbf_le_density_times_delta; [apply: DPOS | apply: TPOS].
    - rewrite -[leRHS]mul1r.
      by apply: ler_wpM2r => //; apply: ler0n.
  Qed.

End SporadicDemandBound.
