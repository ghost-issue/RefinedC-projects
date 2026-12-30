From refinedc.typing Require Import typing.
From contiki.lib.src.lib.list Require Import generated_code.
Set Default Proof Using "Type".

(** * Mathematical functions used by the specifications in list.h

A Contiki list is modelled by the [list loc] of the addresses of its nodes. *)

(** [list_rm x ps]: [ps] without [x]. *)
Definition list_rm (x : loc) (ps : list loc) : list loc := filter (λ y, y ≠ x) ps.

(** [insert_after x y ps]: [ps] with [y] inserted directly after [x]. *)
Fixpoint insert_after (x y : loc) (ps : list loc) : list loc :=
  match ps with
  | [] => []
  | z :: ps' => if decide (z = x) then z :: y :: ps' else z :: insert_after x y ps'
  end.

(** Result of [list_insert]; [prev = None] models [previtem == NULL]. *)
Definition list_insert_spec (prev : option loc) (y : loc) (ps : list loc) : list loc :=
  match prev with
  | None => y :: list_rm y ps
  | Some x => insert_after x y (list_rm y ps)
  end.

Global Typeclasses Opaque list_rm insert_after list_insert_spec.

Section types.
  Context `{!typeG Σ}.

  (** [q @ &own<node_ref>] is a pointer to a list node [q] *without* ownership
  of the node: the list keeps it. All the holder knows is that [q] is an
  in-bounds pointer, which is what C requires for comparing it with [NULL]. *)
  Program Definition node_ref : type := {|
    ty_own β l := loc_in_bounds l 0;
    ty_has_op_type _ _ := False%type;
    ty_own_val _ := True;
  |}%I.
  Solve Obligations with try done.
  Next Obligation. by iIntros (???) "$". Qed.

  (** Ownership of the [item] argument of list functions that compare [item]
  with the nodes of a list [ps]: either [item] is one of the nodes, and then its
  [next] field is already owned by the list, or the caller owns that field.
  Either way [item] is a live pointer, so that C defines the comparison. *)
  Definition node_item (ps : list loc) (item : loc) : type :=
    if decide (item ∈ ps) then node_ref else uninit struct_list.
End types.
Global Typeclasses Opaque node_ref node_item.
Global Arguments node_item : simpl never.
