Require Export prosa.model.task.arrival.sporadic.
Require Export prosa.model.composite.generalized_sporadic.
Require Import prosa.model.task.arrival.sporadic_as_curve.

(** * The Sporadic Task Model *)

(** In the classic sporadic model, a task can release a job at
    any time once its minimum inter-arrival time has elapsed
    since its previous release. A task's first job may arrive
    at any time. *)
Section SporadicTaskModel.

  (** Consider tasks with minimum inter-arrival times and worst-case
      execution costs ... *)
  Context {Task : TaskType} `{SporadicModel Task} `{TaskCost Task}.

  (** ... and jobs released by these tasks. *)
  Context {Job : JobType} `{JobTask Job Task} `{JobArrival Job} `{JobCost Job}.

  (** Fix the task set ... *)
  Variable ts : TaskSet Task.

  (** ... and its sequence of job releases. *)
  Variable arr_seq : arrival_sequence Job.

  (** The sporadic task model describes a valid sequence of releases from
      the task set. Each job requires at most its task's WCET, and releases
      of the same task respect its positive minimum inter-arrival time. *)
  Definition sporadic_task_model :=
    valid_arrival_sequence arr_seq
    /\ all_jobs_from_taskset arr_seq ts
    /\ arrivals_have_valid_job_costs arr_seq
    /\ valid_taskset_inter_arrival_times ts
    /\ taskset_respects_sporadic_task_model ts arr_seq.

  (** To aid with proof automation, we note a couple of trivial facts. *)

  (** Each job is accounted for by the arrival sequence. *)
  Fact sporadic_task_model_valid_arrivals :
    sporadic_task_model -> valid_arrival_sequence arr_seq.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** The task set accounts for every arriving job. *)
  Fact sporadic_task_model_from_taskset :
    sporadic_task_model -> all_jobs_from_taskset arr_seq ts.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** The WCET bounds are respected. *)
  Fact sporadic_task_model_valid_costs :
    sporadic_task_model -> arrivals_have_valid_job_costs arr_seq.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** Each task specifies a positive separation between releases ... *)
  Fact sporadic_task_model_valid_separations :
    sporadic_task_model -> valid_taskset_inter_arrival_times ts.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** ... and its releases respect that separation. *)
  Fact sporadic_task_model_respects_separations :
    sporadic_task_model -> taskset_respects_sporadic_task_model ts arr_seq.
  Proof. by move=> MODEL; apply MODEL. Qed.

  (** The minimum separation bounds how many jobs can arrive in any
      interval. This implies an arrival curve that lets us
      apply analyses for the generalized sporadic task model. *)
  Corollary sporadic_task_model_implies_generalized_sporadic_task_model :
    sporadic_task_model -> generalized_sporadic_task_model ts arr_seq.
  Proof.
    move=> MODEL; rewrite /generalized_sporadic_task_model.
    repeat (split; first by apply MODEL).
    split; last exact: sporadic_task_sets_arrival_curve_valid.
    by apply: sporadic_task_sets_respects_max_arrivals; apply MODEL.
  Qed.

End SporadicTaskModel.

(** We make the model's guarantees available to proof automation. *)
Global Hint Immediate
  sporadic_task_model_valid_arrivals
  sporadic_task_model_from_taskset
  sporadic_task_model_valid_costs
  sporadic_task_model_valid_separations
  sporadic_task_model_respects_separations
  sporadic_task_model_implies_generalized_sporadic_task_model
  : basic_rt_facts.
