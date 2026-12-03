Require Export prosa.model.task.arrival.periodic.
Require Import prosa.model.composite.sporadic_task_model.
Require Import prosa.model.task.arrival.periodic_as_sporadic.

(** * The Periodic Task Model with Offsets *)

(** We define the classic periodic task model, wherein each task
    is described by a period, a WCET bound, and an offset. *)
Section PeriodicTaskModel.

  (** Consider any type of tasks with periods, offsets, and WCETs ... *)
  Context {Task : TaskType} `{PeriodicModel Task} `{TaskOffset Task} `{TaskCost Task}.

  (** ... and their associated jobs. *)
  Context {Job : JobType} `{JobTask Job Task} `{JobArrival Job} `{JobCost Job}.

  (** Given a set of such tasks ... *)
  Variable ts : TaskSet Task.

  (** ... and an arrival sequence, ... *)
  Variable arr_seq : arrival_sequence Job.

  (** ... we say that the task set and arrival sequence follow the periodic task
      model if
      (1) the arrival sequence is valid,
      (2) each job belongs to a task in [ts] and
      (3) may require some amount of service up to its WCET,
      (4) each task's first job arrives at the task's offset, and
      (5) consecutive releases of that task are separated by its positive period. *)
  Definition periodic_task_model :=
    valid_arrival_sequence arr_seq
    /\ all_jobs_from_taskset arr_seq ts
    /\ arrivals_have_valid_job_costs arr_seq
    /\ valid_periods ts
    /\ valid_offsets arr_seq ts
    /\ taskset_respects_periodic_task_model arr_seq ts.

  (** To aid with proof automation, we note a couple of trivial facts. *)

  (** The periodic task model guarantees the arrival sequence to be valid. *)
  Fact periodic_task_model_valid_arrivals :
    periodic_task_model -> valid_arrival_sequence arr_seq.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** The task set accounts for every job in this sequence. *)
  Fact periodic_task_model_from_taskset :
    periodic_task_model -> all_jobs_from_taskset arr_seq ts.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** Each job complies with its task's WCET bound. *)
  Fact periodic_task_model_valid_costs :
    periodic_task_model -> arrivals_have_valid_job_costs arr_seq.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** All tasks in [ts] have valid periods. *)
  Fact periodic_task_model_valid_periods :
    periodic_task_model -> valid_periods ts.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** The offset anchors each task's first release. *)
  Fact periodic_task_model_valid_offsets :
    periodic_task_model -> valid_offsets arr_seq ts.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** Each subsequent release follows its predecessor by one period. *)
  Fact periodic_task_model_respects_periods :
    periodic_task_model -> taskset_respects_periodic_task_model arr_seq ts.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** We can apply sporadic-task analyses to periodic tasks by taking each
      task's period as its minimum inter-arrival time. *)
  Remark periodic_task_model_implies_sporadic_task_model :
    periodic_task_model -> sporadic_task_model ts arr_seq.
  Proof.
    move=> MODEL; rewrite /sporadic_task_model.
    repeat (split; first by apply MODEL).
    by apply: periodic_task_sets_respect_sporadic_task_model; apply MODEL.
  Qed.

  (** The corresponding sporadic arrival curves also let us apply analyses
      for the generalized sporadic task model. *)
  Remark periodic_task_model_implies_generalized_sporadic_task_model :
    periodic_task_model -> generalized_sporadic_task_model ts arr_seq.
  Proof.
    move=> MODEL; apply: sporadic_task_model_implies_generalized_sporadic_task_model.
    exact: periodic_task_model_implies_sporadic_task_model.
  Qed.

End PeriodicTaskModel.

(** Make the periodic task model and its consequences available to proof automation. *)
Global Hint Immediate
  periodic_task_model_valid_arrivals
  periodic_task_model_from_taskset
  periodic_task_model_valid_costs
  periodic_task_model_valid_periods
  periodic_task_model_valid_offsets
  periodic_task_model_respects_periods
  periodic_task_model_implies_sporadic_task_model
  periodic_task_model_implies_generalized_sporadic_task_model
  : basic_rt_facts.
