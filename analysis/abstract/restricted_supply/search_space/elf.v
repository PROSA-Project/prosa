Require Export prosa.analysis.facts.model.rbf.
Require Export prosa.analysis.abstract.search_space.
Require Export prosa.analysis.definitions.blocking_bound.elf.
Require Export prosa.analysis.facts.workload.elf_athep_bound.


(** * Abstract Search Space is a Subset of Restricted Supply ELF Search Space *)
Section SearchSpaceSubset.

  (** Consider any type of tasks with relative priority points. *)
  Context {Task : TaskType}.
  Context `{TaskCost Task}.
  Context `{TaskMaxNonpreemptiveSegment Task}.
  Context `{PriorityPoint Task}.

  (** Consider an arbitrary task set [ts]. *)
  Variable ts : seq Task.

  (** Let [max_arrivals] be a family of valid arrival curves. *)
  Context `{MaxArrivals Task}.
  Hypothesis H_valid_arrival_curve :
    valid_taskset_arrival_curve ts max_arrivals.

  (** Consider any FP policy. *)
  Context {FP : FP_policy Task}.

  (** Let [tsk] be any task in [ts] that is to be analyzed. *)
  Variable tsk : Task.
  Hypothesis H_tsk_in_ts : tsk \in ts.

  (** Let [L] be an arbitrary positive constant. Normally, [L] denotes
      an upper bound on the length of a busy interval of a job of
      [tsk]. In this file, however, [L] can be any positive
      constant. *)
  Variable L : duration.
  Hypothesis H_L_positive : 0 < L.

  (** We introduce [task_rbf] as an abbreviation of the task request bound function. *)
  Let task_rbf := task_request_bound_function tsk.

  (** To reduce the time complexity of the analysis, we introduce the
      notion of a search space for ELF. Intuitively, this corresponds
      to all "interesting" arrival offsets that the job under analysis
      might have with regard to the beginning of its busy window. *)

  (** First, we check whether the workload bound for the analyzed task
      changes at offset [A]. *)
  Let task_rbf_changes_at (A : duration) :=
    task_rbf A != task_rbf (A + ε).

  (** Second, we consider the other tasks in the same fixed-priority band.
      For each such task, the analyzed job's priority point determines the
      interval in which a competing job can arrive. We check whether the
      length of that interval changes at [A]. *)
  Let ep_task_interfering_interval_changes_at (A : duration) :=
    let new_hep_job_released_by tsko :=
      (ep_task tsk tsko) && (tsko != tsk)
      && (ep_task_interfering_interval_length tsk tsko (A - ε) != ep_task_interfering_interval_length tsk tsko A)
    in has new_hep_job_released_by ts.

  (** The ELF RTAs check each offset below [L] at which either change occurs. *)
  Definition is_in_search_space (A : duration) :=
    (A < L) && (task_rbf_changes_at A || ep_task_interfering_interval_changes_at A).

  (** The abstract recurrence also accounts for changes in the blocking
      bound between consecutive arrival offsets. *)
  Let blocking_bound_changes_at (A : duration) :=
    blocking_bound ts tsk (A - ε) != blocking_bound ts tsk A.

  (** Blocking from lower-priority bands is independent of the arrival
      offset. A task in the same band drops out of the blocking bound when
      a job it releases at the start of the busy window would have the same
      absolute priority point as the analyzed job. Its interfering interval
      now includes that release, so the interval test picks up the offset. *)
  Local Lemma interfering_interval_changes_if_blocking_bound_changes :
    forall A,
      blocking_bound_changes_at A ->
      ep_task_interfering_interval_changes_at A.
  Proof using Type.
    clear H_tsk_in_ts H_L_positive.
    move=> A; apply: contraR => /hasPn SAME; apply/eqP.
    rewrite /blocking_bound big_seq_cond [RHS]big_seq_cond.
    apply: eq_bigl => tsko; case IN: (tsko \in ts) => //=.
    case EP: (ep_task tsk tsko) => //=.
    congr (_ || (_ && _)); case: (altP (tsko =P tsk)) => [-> | NEQ].
    { by apply/idP/idP; lia. }
    move: (SAME tsko IN); rewrite EP NEQ /= => /negPn/eqP.
    rewrite /ep_task_interfering_interval_length => EQ.
    by apply/idP/idP; lia.
  Qed.

  (** To rule out pathological cases with the search space, we assume
      that the task cost is positive and the arrival curve is
      non-pathological. *)
  Hypothesis H_task_cost_pos : 0 < task_cost tsk.
  Hypothesis H_arrival_curve_pos : 0 < max_arrivals tsk ε.

  (** For brevity, let us introduce a shorthand for an intra-IBF. The
      abstract search space is derived via intra-IBF. *)
  Let intra_IBF (A F : duration) :=
    task_rbf (A + ε) - task_cost tsk
    + (blocking_bound ts tsk A + bound_on_athep_workload ts tsk A F).

  (** Then, abstract RTA's standard search space is a subset of the
      computation-oriented version defined above. *)
  Lemma search_space_sub :
    forall A,
      abstract.search_space.is_in_search_space L intra_IBF A ->
      is_in_search_space A.
  Proof.
    move=> A [-> | [/andP [POS LT] [F [_ CHANGE]]]]; apply/andP; split => //.
    - apply/orP; left; rewrite /task_rbf_changes_at /task_rbf add0n task_rbf_0_zero.
      + by apply: valid_arrival_curve_to_max_rbf.
      + rewrite eq_sym -lt0n; exact: task_rbf_epsilon_gt_0.
    - (* If both tests are false, every term of the interference bound stays the same. *)
      apply: contra_notT CHANGE; rewrite negb_or => /andP [/negPn/eqP RBF SAME].
      move: (contra (interfering_interval_changes_if_blocking_bound_changes A) SAME) => /negPn/eqP BLOCK.
      rewrite /intra_IBF subnK // RBF BLOCK /bound_on_athep_workload.
      do 3 congr (_ + _).
      rewrite /bound_on_ep_task_workload big_seq_cond [RHS]big_seq_cond.
      apply: eq_bigr => tsko /andP [IN OTHER].
      move/hasPn: SAME => SAME.
      by move: (SAME tsko IN); rewrite OTHER /= => /negPn/eqP ->.
  Qed.

End SearchSpaceSubset.
