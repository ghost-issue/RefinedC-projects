From refinedc.typing Require Import typing.
Set Default Proof Using "Type".

(** * Mathematical functions used by the specifications in memb.h

A pool with [n] blocks is modelled by a list [used : list bool] of length [n];
block [i] is allocated iff [used !! i = Some true]. *)

(** The block returned by [memb_alloc]: the first free one, if there is one. *)
Definition first_free (used : list bool) : option nat :=
  fst <$> list_find (λ b, b = false) used.

(** The state of the pool after [memb_alloc] returned block [o]. *)
Definition alloc_block (o : option nat) (used : list bool) : list bool :=
  match o with Some i => <[i := true]> used | None => used end.

Definition count_free (used : list bool) : nat :=
  length (filter (λ b, b = false) used).

(** What the pointer passed to [memb_free] can be. *)
Inductive free_arg : Set :=
| AllocatedBlock (i : nat) (** the start of block [i], which is allocated *)
| FreeBlock (i : nat)      (** the start of block [i], which is free: a double free *)
| NotABlock.               (** [NULL], or a live pointer that is not the start of a block *)

Definition free_arg_ok (a : free_arg) (used : list bool) : Prop :=
  match a with
  | AllocatedBlock i => used !! i = Some true
  | FreeBlock i => used !! i = Some false
  | NotABlock => True
  end.

(** The return value of [memb_free] and the state of the pool afterwards. *)
Definition free_ret (a : free_arg) : Z :=
  match a with AllocatedBlock _ => 0 | _ => -1 end.
Definition free_block (a : free_arg) (used : list bool) : list bool :=
  match a with AllocatedBlock i => <[i := false]> used | _ => used end.

Global Typeclasses Opaque first_free count_free free_arg_ok.

Section types.
  Context `{!typeG Σ}.

  (** The memory of a pool: it owns exactly the free blocks. *)
  Program Definition memb_blocks (ly : layout) (used : list bool) : type := {|
    ty_own β l :=
      match β return _ with
      | Own => [∗ list] i ↦ b ∈ used, if (b : bool) then True else (l offset{ly}ₗ i) ◁ₗ uninit ly
      | Shr => True
      end;
    ty_has_op_type _ _ := False%type;
    ty_own_val _ := True;
  |}%I.
  Solve Obligations with try done.
  Next Obligation. by iIntros (?????) "?". Qed.

  (** The pointer passed to [memb_free], for a pool of [n] blocks at [mem].
  Freeing an allocated block gives its memory back to the pool; in the other
  cases nothing is given up. A foreign pointer must be live, since comparing
  a dangling pointer is undefined behaviour in C. *)
  Program Definition memb_ptr (ly : layout) (mem : loc) (n : nat) (a : free_arg) : type := {|
    ty_own β l :=
      match β return _ with
      | Own =>
        match a with
        | AllocatedBlock i => ⌜(i < n)%nat⌝ ∗ ⌜l = mem offset{ly}ₗ i⌝ ∗ l ◁ₗ uninit ly
        | FreeBlock i => ⌜(i < n)%nat⌝ ∗ ⌜l = mem offset{ly}ₗ i⌝
        | NotABlock => ⌜l = NULL_loc⌝ ∨
            (⌜∀ i : nat, (i < n)%nat → l.2 ≠ (mem offset{ly}ₗ i).2⌝ ∗
             loc_in_bounds l 0 ∗ alloc_alive_loc l)
        end
      | Shr => True
      end;
    ty_has_op_type _ _ := False%type;
    ty_own_val _ := True;
  |}%I.
  Solve Obligations with try done.
  Next Obligation. by iIntros (???????) "?". Qed.
End types.
Global Typeclasses Opaque memb_blocks memb_ptr.
Notation "memb_blocks< ly , used >" := (memb_blocks ly used)
  (only printing, format "'memb_blocks<' ly ,  used '>'") : printing_sugar.
