From refinedc.typing Require Import typing.
From contiki.lib.src.lib.memset Require Import memset_def.
Set Default Proof Using "Type".

Section memset.
  Context `{!typeG Σ}.

  Lemma has_layout_loc_u8 l : l `has_layout_loc` u8.
  Proof. rw /has_layout_loc /aligned_to. case_match => //. by exists l.2; rw Z.mul_1_r. Qed.

  Lemma layout_wf_u8 : layout_wf u8.
  Proof. by apply layout_wf_mod. Qed.

  Lemma uninit_array_u8 l ly :
    l ◁ₗ uninit ly -∗ ⌜l `has_layout_loc` ly⌝ ∗ l ◁ₗ array u8 (replicate (ly_size ly) (uninit u8)).
  Proof.
    iIntros "Hl". rw array_replicate_uninit_equiv; [|apply layout_wf_u8]. rw !uninit_own_spec.
    iDestruct "Hl" as (v Hv ?) "Hl". iSplit; [done|]. iExists v. iFrame. iPureIntro.
    split; [|apply has_layout_loc_u8].
    rw /has_layout_val Hv.
    have -> : ly_size (mk_array_layout u8 (ly_size ly)) = (1 * ly_size ly)%nat by done. lia.
  Qed.

  Lemma subsume_uninit_array_u8 A M l ly tys T :
    (⌜l `has_layout_loc` ly⌝ -∗ ‖M‖ ∃ x, ⌜tys x = replicate (ly_size ly) (uninit u8)⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ uninit ly) M (λ x : A, l ◁ₗ array u8 (tys x)) T.
  Proof.
    iIntros "HT Hl". iDestruct (uninit_array_u8 with "Hl") as (?) "Hl".
    iMod ("HT" with "[//]") as (x Hx) "?". iModIntro. iExists x. rw Hx. iFrame.
  Qed.
  Definition subsume_uninit_array_u8_inst := [instance subsume_uninit_array_u8].
  Global Existing Instance subsume_uninit_array_u8_inst | 0.

  Lemma zero_int_byte l : l ◁ₗ 0 @ int u8 -∗ ∃ b, l ↦ [b] ∗ ⌜is_zero_byte b⌝.
  Proof.
    unfold int; simpl_type. iIntros "(%v & %Hv & _ & Hl)".
    have Hlen := val_to_Z_length _ _ _ Hv.
    destruct v as [|b [|??]] => //. iExists b. iFrame. iPureIntro.
    move: Hv. rw /val_to_Z /=. destruct b as [b p| |] => //=. move => [Hb].
    exists p. f_equal. apply byte_eq => /=. lia.
  Qed.

  Lemma array_zero_bytes l n :
    l ◁ₗ array u8 (replicate n (0 @ int u8)) -∗ ∃ v, l ↦ v ∗ ⌜length v = n⌝ ∗ ⌜Forall is_zero_byte v⌝.
  Proof.
    rw {1}/ty_own/=. iIntros "(_ & #Hb & Hl)".
    iInduction n as [|n] "IH" forall (l) => /=.
    { iExists []. rw heap_mapsto_nil. iSplit; [|done]. iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iDestruct "Hl" as "[H1 Hl]". rw offset_loc_0. setoid_rewrite offset_loc_S.
    iDestruct (loc_in_bounds_split_mul_S with "Hb") as "[_ Hb2]".
    iDestruct (zero_int_byte with "H1") as (b) "[H1 %]".
    iDestruct ("IH" $! (l offset{u8}ₗ 1) with "[Hb2] Hl") as (v) "(Hl & % & %)".
    { rw offset_loc_1. iApply (loc_in_bounds_shorten with "Hb2"). rw length_replicate. lia. }
    iExists (b :: v). rw offset_loc_1. iSplit.
    - iApply heap_mapsto_cons. iFrame.
    - iPureIntro. split; [by simpl; f_equal|by constructor].
  Qed.

  Lemma subsume_array_zero_bytes A M l n m ly T :
    (∃ x, ⌜m = 0%nat⌝ ∗ ⌜ly_size (ly x) = n⌝ ∗ ⌜l `has_layout_loc` ly x⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ array u8 (replicate n (0 @ int u8) ++ replicate m (uninit u8))) M
        (λ x : A, l ◁ₗ zero_bytes (ly x)) T.
  Proof.
    iIntros "(%x & -> & % & % & ?) Hl !>". iExists x. iFrame. rw /= right_id_L.
    iDestruct (array_zero_bytes with "Hl") as (v) "(Hl & % & %)".
    iExists v. iFrame. iPureIntro. split_and! => //. rw /has_layout_val. congruence.
  Qed.
  Definition subsume_array_zero_bytes_inst := [instance subsume_array_zero_bytes].
  Global Existing Instance subsume_array_zero_bytes_inst | 0.
End memset.

Ltac solve_memset := try by apply/list_subequiv_split; solve_goal.
