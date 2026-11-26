Require Export prosa.model.task.arrivals.
Require Export prosa.model.task.arrival.curves.

(** * The Generalized Sporadic Task Model *)

(** In the generalized sporadic task model, the cost of each job is bounded
    by its task's WCET and each task’s upper arrival curve bounds how many
    of its jobs can arrive in any interval of a given length.

    Compared to the classic sporadic task model — which is defined in terms
    of (scalar) minimum inter-arrival times — the model introduced here
    is more general as it allows for arbitrary arrival curves. *)
Section GeneralizedSporadicTaskModel.

  (** Consider any type of tasks with WCETs and arrival curves ... *)
  Context {Task : TaskType} `{TaskCost Task} `{MaxArrivals Task}.

  (**  ... and their associated jobs. *)
  Context {Job : JobType} `{JobTask Job Task} `{JobCost Job} `{JobArrival Job}.

  (** Let [ts] be an arbitrary set of such tasks... *)
  Variable ts : seq Task.

  (** ... and consider any job arrival sequence. *)
  Variable arr_seq : arrival_sequence Job.

  (** We say the workload given by [ts] and [arr_seq] follows
      the generalized sporadic task model if
      (1) the arrival sequence is valid (i.e., well-formed),
      (2) each job's execution cost is bounded by its task's WCET,
      (3) all jobs come from the given task set [ts],
      (4) each task’s upper arrival curve bounds how many of its jobs
          arrive in any interval, and
      (5) each task has a valid (i.e., well-formed) arrival curve. *)
  Definition generalized_sporadic_task_model :=
    valid_arrival_sequence arr_seq
    /\ arrivals_have_valid_job_costs arr_seq
    /\ all_jobs_from_taskset arr_seq ts
    /\ taskset_respects_max_arrivals arr_seq ts
    /\ valid_taskset_arrival_curve ts max_arrivals.

  (** To aid with proof automation, we note a couple of trivial facts. *)

  (** We can use the arrival sequence to count each job at its release. *)
  Fact generalized_sporadic_task_model_valid_arrivals :
    generalized_sporadic_task_model -> valid_arrival_sequence arr_seq.
  Proof. by move=> //= []. Qed.

  (** All arriving jobs have valid costs. *)
  Fact generalized_sporadic_task_model_valid_costs :
    generalized_sporadic_task_model -> arrivals_have_valid_job_costs arr_seq.
  Proof. by move=> [_ []]. Qed.

  (** All arriving jobs belong to tasks in the task set. *)
  Fact generalized_sporadic_task_model_from_taskset :
    generalized_sporadic_task_model -> all_jobs_from_taskset arr_seq ts.
  Proof. by move=> [_ [_ []]]. Qed.

  (** Jobs do not arrive too frequently. *)
  Fact generalized_sporadic_task_model_respects_max :
    generalized_sporadic_task_model -> taskset_respects_max_arrivals arr_seq ts.
  Proof. by move=> [_ [_ [_ []]]]. Qed.

  (** The arrival curves are well-formed. *)
  Fact generalized_sporadic_task_model_valid_curve :
    generalized_sporadic_task_model -> valid_taskset_arrival_curve ts max_arrivals.
  Proof. by move=> [_ [_ [_ []]]]. Qed.

  (** When bounding the work of one release, we can ask directly for
      that job's WCET guarantee. *)
  Fact generalized_sporadic_task_model_valid_job_cost :
    forall j, generalized_sporadic_task_model -> arrives_in arr_seq j -> valid_job_cost j.
  Proof. move=> j MODEL; exact: (generalized_sporadic_task_model_valid_costs MODEL). Qed.

  (** Similarly, an interference bound may need the arrival bound for
      just one of the contributing tasks. *)
  Fact generalized_sporadic_task_model_respects_task_curve :
    forall tsk, generalized_sporadic_task_model -> tsk \in ts ->
      respects_max_arrivals arr_seq tsk (max_arrivals tsk).
  Proof. move=> tsk MODEL; exact: (generalized_sporadic_task_model_respects_max MODEL). Qed.

  (** When analyzing a task in [ts], we can also use the validity of its
      own arrival curve. *)
  Fact generalized_sporadic_task_model_valid_task_curve :
    forall tsk, generalized_sporadic_task_model -> tsk \in ts ->
      valid_arrival_curve (max_arrivals tsk).
  Proof. move=> tsk MODEL; exact: (generalized_sporadic_task_model_valid_curve MODEL). Qed.

End GeneralizedSporadicTaskModel.

(** Ordinary resolution lets Rocq derive a premise, for example when
    a periodic task model implies the generalized sporadic task model. *)
Global Hint Resolve
     generalized_sporadic_task_model_valid_arrivals
     generalized_sporadic_task_model_valid_costs
     generalized_sporadic_task_model_from_taskset
     generalized_sporadic_task_model_respects_max
     generalized_sporadic_task_model_valid_curve
     generalized_sporadic_task_model_valid_job_cost
     generalized_sporadic_task_model_respects_task_curve
     generalized_sporadic_task_model_valid_task_curve
  : basic_rt_facts.

(** When the model and the relevant arrival or membership facts are already
    in scope, the same lemmas can discharge a goal immediately, which helps
    to limit the search depth. *)
Global Hint Immediate
     generalized_sporadic_task_model_valid_arrivals
     generalized_sporadic_task_model_valid_costs
     generalized_sporadic_task_model_from_taskset
     generalized_sporadic_task_model_respects_max
     generalized_sporadic_task_model_valid_curve
     generalized_sporadic_task_model_valid_job_cost
     generalized_sporadic_task_model_respects_task_curve
     generalized_sporadic_task_model_valid_task_curve
  : basic_rt_facts.
