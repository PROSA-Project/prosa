From mathcomp Require Export rat.
Require Export prosa.util.int.
Require Export prosa.model.task.arrival.sporadic.

(** * Density of Sporadic Tasks *)

Section SporadicTaskDensity.

  (** Consider sporadic tasks characterized by a worst-case execution time,
      a relative deadline, and a minimum inter-arrival time. *)
  Context {Task : TaskType} `{TaskCost Task} `{TaskDeadline Task} `{SporadicModel Task}.

  (** The _density_ of a task is the processor share needed to execute one job
      within the minimum of relative deadline and period.
      We use a rational number to represent this share exactly. *)
  Definition task_density (tsk : Task) : rat :=
    ((task_cost tsk)%:R / (minn (task_deadline tsk) (task_min_inter_arrival_time tsk))%:R)%R.

  (** Adding the per-task densities yields the _total density_ of a task set. *)
  Definition total_density (ts : TaskSet Task) : rat :=
    (\sum_(tsk <- ts) task_density tsk)%R.

End SporadicTaskDensity.
