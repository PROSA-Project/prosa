Require Export prosa.analysis.definitions.schedulability.

(** * Tardiness *)

(** In the following section we define the notion of bounded tardiness,
    i.e., an upper-bound on the difference between the response time of
    any job of a task and its relative deadline. *)
Section Tardiness.

  (** Consider any type of tasks and its deadline, ... *)
  Context {Task : TaskType}.
  Context `{TaskDeadline Task}.

  (** ... any type of jobs associated with these tasks, ... *)
  Context {Job : JobType}.
  Context `{JobArrival Job}.
  Context `{JobCost Job}.
  Context `{JobTask Job Task}.

  (** ... and any kind of processor state. *)
  Context {PState : ProcessorState Job}.

  (** A bound [B] on the tardiness of task [tsk] requires every job of [tsk]
      in [arr_seq] to complete in [sched] within [task_deadline tsk + B] time
      units of its arrival. *)
  Definition task_tardiness_is_bounded arr_seq sched tsk B :=
    task_response_time_bound arr_seq sched tsk (task_deadline tsk + B).

End Tardiness.
