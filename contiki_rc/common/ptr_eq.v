From iris.algebra Require Import auth gmap frac agree csum.
From refinedc.typing Require Import typing.
Set Default Proof Using "Type".

(** * Comparing pointers with [==]

RefinedC has no typing rule for [p == q] where both [p] and [q] point to
memory. This file proves the facts from which list_extra.v and memb_extra.v
derive such rules. In C (and in Caesium) the comparison is only defined if both
pointers are live and in bounds, and it compares addresses, not provenances. *)

Section ptr_eq.
  Context `{!typeG Σ}.

  (** Two exclusively owned, non-empty heap cells have different *addresses*,
  not just different locations: provenance does not matter. *)
  Lemma heap_mapsto_addr_ne l1 l2 v1 v2 :
    v1 ≠ [] → v2 ≠ [] → l1 ↦ v1 -∗ l2 ↦ v2 -∗ ⌜l1.2 ≠ l2.2⌝.
  Proof.
    destruct v1 as [|b1 v1], v2 as [|b2 v2] => // _ _.
    rw !heap_mapsto_cons_mbyte heap_mapsto_mbyte_eq /heap_mapsto_mbyte_def.
    iIntros "[(%id1 & _ & H1) _] [(%id2 & _ & H2) _] %Heq".
    rw /heap_mapsto_mbyte_st Heq.
    iDestruct (own_valid_2 with "H1 H2") as %Hv. iPureIntro. move: Hv.
    rw -auth_frag_op auth_frag_valid gmap.singleton_op gmap.singleton_valid.
    move => /pair_valid [/pair_valid [/= Hq _] _]. by apply (exclusive_l (A:=fracR) _ _) in Hq.
  Qed.

  (** ** Comparing two live pointers *)
  Lemma wp_ptr_eq (P : iProp Σ) (l1 l2 : loc) b (T : val → type → iProp Σ) Φ :
    (P ⊢ loc_in_bounds l1 0) → (P ⊢ loc_in_bounds l2 0) →
    (P ⊢ alloc_alive_loc l1) → (P ⊢ alloc_alive_loc l2) →
    (P ⊢ ⌜b = bool_decide (l1.2 = l2.2)⌝) →
    P -∗ (P -∗ T (i2v (bool_to_Z b) i32) (b @ boolean i32)) -∗
    (∀ v ty, v ◁ᵥ ty -∗ T v ty -∗ Φ v) -∗
    WP BinOp (EqOp i32) PtrOp PtrOp (Val l1) (Val l2) {{ Φ }}.
  Proof.
    iIntros (Hb1 Hb2 Ha1 Ha2 Hb) "HP HT HΦ".
    iDestruct (Hb1 with "HP") as "#?". iDestruct (Hb2 with "HP") as "#?".
    iDestruct (Hb with "HP") as %->.
    have [v Hv] := val_of_Z_bool_is_Some None i32 (bool_decide (l1.2 = l2.2)).
    iApply wp_ptr_relop; [by apply val_to_of_loc|by apply val_to_of_loc|exact Hv|done|done|done|].
    iSplit; [by iApply Ha1|]. iSplit; [by iApply Ha2|]. iModIntro.
    iDestruct ("HT" with "HP") as "HT". rw /i2v Hv /=.
    iApply ("HΦ" with "[] HT"). iExists _. iSplit; iPureIntro; [by apply: val_to_of_Z|done].
  Qed.
End ptr_eq.
