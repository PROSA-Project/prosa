Require Export prosa.behavior.all.

(** * Unit-Service Schedules *)

(** In the following, we define schedules in which each job receives at most
    one unit of service at any instant. *)
Section UnitService.

  (** Consider any job type, processor model, and schedule. *)
  Context {Job : JobType} {PState : ProcessorState Job}.

  (** A schedule provides unit service if each job receives at most one
      unit of service at each instant. *)
  Definition unit_service_schedule (sched : schedule PState) :=
    forall j t,
      service_at sched j t <= 1.

End UnitService.
