From refinedc.typing Require Import typing.
From contiki.common Require Import ptr_eq.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.memb Require Import memb_def.
Set Default Proof Using "Type".

(** * Typing rules for memory pools

As for lists, everything here is proved from Caesium's semantics. *)

(** ** Pure facts *)
Lemma first_free_Some used i :
  used !! i = Some false → take i used = replicate i true → first_free used = Some i.
Proof.
  move => Hi Htake. rw /first_free. have -> : list_find (λ b, b = false) used = Some (i, false); [|done].
  apply list_find_Some. split_and! => // j b Hj Hlt.
  have : take i used !! j = Some b by rw lookup_take_lt.
  rw Htake => /lookup_replicate [? _]. by subst b.
Qed.
Lemma first_free_None used i :
  (length used ≤ i)%nat → take i used = replicate i true → first_free used = None.
Proof.
  move => Hi. rw take_ge // => ->. rw /first_free. have -> : list_find (λ b, b = false) (replicate i true) = None; [|done].
  apply list_find_None. by apply Forall_replicate.
Qed.
Lemma count_free_length used : (count_free used ≤ length used)%nat.
Proof. apply length_filter. Qed.
Lemma count_free_take_S used i (b : bool) :
  used !! i = Some b →
  count_free (take (i + 1) used) = (count_free (take i used) + (if b then 0 else 1))%nat.
Proof.
  move => Hi. rw Nat.add_1_r (take_S_r _ _ _ Hi) /count_free filter_app length_app.
  f_equal. by destruct b.
Qed.
Lemma take_S_replicate used i :
  used !! i = Some true → take i used = replicate i true →
  take (i + 1) used = replicate (i + 1) true.
Proof. move => Hi Htake. by rw Nat.add_1_r (take_S_r _ _ _ Hi) Htake replicate_S_end. Qed.
(** If no block matched, then the argument of [memb_free] is not a block. *)
Lemma free_arg_none a used (i : nat) :
  free_arg_ok a used → ¬ (i < length used) →
  (∀ j : nat, (j < i)%nat → a ≠ AllocatedBlock j ∧ a ≠ FreeBlock j) → a = NotABlock.
Proof.
  move => Hok Hi Hall. destruct a as [j|j|] => //; exfalso.
  all: have := lookup_lt_Some _ _ _ Hok => ?; destruct (Hall j); [lia|done].
Qed.

(** Recognizes [(char * )m->mem + i * m->size] as the start of block [i]. *)
Global Instance simpl_block_loc l ly (i j : nat) :
  SimplAndUnsafe (l +ₗ (i * ly_size ly) = l offset{ly}ₗ Z.of_nat j) (j = i).
Proof. constructor. move => /= ->. rw /offset_loc. f_equal. lia. Qed.

Section rules.
  Context `{!typeG Σ}.

  (** ** Initialization *)
  Lemma zero_bytes_bool_array l n :
    l ◁ₗ zero_bytes (mk_array_layout bool_layout n) -∗
    l ◁ₗ array bool_layout (replicate n (false @ builtin_boolean)).
  Proof.
    rw /ty_own/= /heap_mapsto_own_state. iIntros "(%v & %Hv & %Hl & %Hz & Hl)".
    iSplit; [done|]. rw length_replicate.
    iDestruct (heap_mapsto_loc_in_bounds with "Hl") as "#Hb".
    iSplit; [by rw Hv|].
    have {}Hv : length v = n. { rw Hv. change (1 * n = n)%nat. lia. }
    iClear "Hb". iInduction v as [|b v] "IH" forall (l n Hv Hl); destruct n => //=.
    move: Hz => /Forall_cons [[p ->] Hz].
    rw heap_mapsto_cons offset_loc_0. iDestruct "Hl" as "[Hb Hl]". iSplitL "Hb".
    - iExists _, 0. iFrame. iPureIntro. split_and! => //.
    - setoid_rewrite offset_loc_S. rw offset_loc_1.
      iApply ("IH" with "[//] [] [] Hl"); iPureIntro; [by simplify_eq/=|].
      apply (has_layout_loc_ly_mult_offset l bool_layout n); [by apply layout_wf_mod|done].
  Qed.

  Lemma subsume_zero_bytes_bools A M l n tys T :
    (∃ x, ⌜tys x = replicate n (false @ builtin_boolean)⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ zero_bytes (mk_array_layout bool_layout n)) M
        (λ x : A, l ◁ₗ array bool_layout (tys x)) T.
  Proof.
    iIntros "(%x & %Hx & ?) Hl !>". iExists x. rw Hx. iFrame. by iApply zero_bytes_bool_array.
  Qed.
  Definition subsume_zero_bytes_bools_inst := [instance subsume_zero_bytes_bools].
  Global Existing Instance subsume_zero_bytes_bools_inst | 0.

  Lemma subsume_zero_bytes_blocks A M l ly n used T :
    (loc_in_bounds l (ly_size ly * length (replicate n false)) -∗
      ‖M‖ ∃ x, ⌜layout_wf ly⌝ ∗ ⌜used x = replicate n false⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ zero_bytes (mk_array_layout ly n)) M (λ x : A, l ◁ₗ memb_blocks ly (used x)) T.
  Proof.
    iIntros "HT Hl". iDestruct (bytewise_loc_in_bounds with "Hl") as "#Hb".
    iMod ("HT" with "[Hb]") as (x ? Hx) "?"; [by rw length_replicate|].
    iModIntro. iExists x. rw Hx. iFrame.
    iDestruct (bytewise_weaken _ _ _ (λ _, True) with "Hl") as "Hl"; [done|].
    rw -array_replicate_uninit_equiv // {1}/ty_own/=. iDestruct "Hl" as "(_ & _ & Hl)".
    rw {2}/ty_own/=. have -> : replicate n (uninit ly) = (λ _, uninit ly) <$> replicate n false.
    { by rw fmap_replicate. }
    rw big_sepL_fmap. iApply (big_sepL_mono with "Hl") => i b /lookup_replicate [? _]. by subst b.
  Qed.
  Definition subsume_zero_bytes_blocks_inst := [instance subsume_zero_bytes_blocks].
  Global Existing Instance subsume_zero_bytes_blocks_inst | 0.

  (** ** Accessing blocks *)

  (** [(char * )m->mem + n] stays inside the pool or points just behind it. *)
  Lemma type_offset_blocks v n it (l : loc) ly used T :
    (loc_in_bounds l (ly_size ly * length used) ∗ ⌜0 ≤ n ≤ ly_size ly * length used⌝ ∗
      (l ◁ₗ memb_blocks ly used -∗ loc_in_bounds (l +ₗ n) 0 -∗
        T (val_of_loc (l +ₗ n)) ((l +ₗ n) @ &own (place (l +ₗ n)))))
    ⊢ typed_bin_op v (v ◁ᵥ n @ int it) l (l ◁ₗ memb_blocks ly used)
        (PtrOffsetOp u8) (IntOp it) PtrOp T.
  Proof.
    iIntros "(#Hb & %Hn & HT) Hv Hl" (Φ) "HΦ". unfold int; simpl_type. iDestruct "Hv" as %Hv.
    iAssert (loc_in_bounds (l +ₗ n) 0) as "#Hb'".
    { iApply (loc_in_bounds_offset with "Hb"); simpl; [done|unfold addr in *; lia..]. }
    have Heq : l offset{u8}ₗ n = l +ₗ n by rw (offset_loc_sz1 u8).
    iApply wp_ptr_offset; [by apply val_to_of_loc|done|by rw Heq|]. rw Heq. iModIntro.
    iApply ("HΦ" with "[] [HT Hl]"); [|by iApply ("HT" with "Hl Hb'")].
    unfold frac_ptr; simpl_type. iSplit; [done|]. unfold place; simpl_type. done.
  Qed.
  Definition type_offset_blocks_inst := [instance type_offset_blocks].
  Global Existing Instance type_offset_blocks_inst.

  (** Taking a free block out of the pool. *)
  Lemma find_free_block l ly i T :
    (∃ used, l ◁ₗ memb_blocks ly used ∗ ⌜used !! i = Some false⌝ ∗
      (l ◁ₗ memb_blocks ly (<[i := true]> used) -∗ T (Own, uninit ly)))
    ⊢ find_in_context (FindLoc (l offset{ly}ₗ Z.of_nat i)) T.
  Proof.
    iIntros "(%used & Hl & %Hi & HT)". iExists (_, _) => /=.
    rw {1}/ty_own/=. iDestruct (big_sepL_insert_acc _ _ i false with "Hl") as "[$ Hl]"; [done|].
    iApply "HT". rw {2}/ty_own/=. by iApply ("Hl" $! true).
  Qed.
  Definition find_free_block_inst := [instance find_free_block with FICSyntactic].
  Global Existing Instance find_free_block_inst | 5.

  (** Putting an allocated block back. *)
  Lemma subsume_blocks_insert A M l ly used i T :
    (⌜(i < length used)%nat⌝ ∗ (l offset{ly}ₗ Z.of_nat i) ◁ₗ uninit ly ∗ ∃ x, T x)
    ⊢ subsume (l ◁ₗ memb_blocks ly used) M (λ x : A, l ◁ₗ memb_blocks ly (<[i := false]> used)) T.
  Proof.
    iIntros "(%Hi & Hb & %x & ?) Hl !>". iExists x. iFrame.
    destruct (lookup_lt_is_Some_2 used i) as [b Hb]; [done|]. rw {2 3}/ty_own/=.
    iDestruct (big_sepL_insert_acc _ _ i b with "Hl") as "[_ Hl]"; [done|]. by iApply ("Hl" $! false).
  Qed.
  Definition subsume_blocks_insert_inst := [instance subsume_blocks_insert].
  Global Existing Instance subsume_blocks_insert_inst | 0.

  Lemma subsume_blocks_eq A M l ly used used' T :
    (∃ x, ⌜used = used' x⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ memb_blocks ly used) M (λ x : A, l ◁ₗ memb_blocks ly (used' x)) T.
  Proof. iIntros "(%x & -> & ?) Hl !>". iExists x. iFrame. Qed.
  Definition subsume_blocks_eq_inst := [instance subsume_blocks_eq].
  Global Existing Instance subsume_blocks_eq_inst | 20.

  Lemma alloc_alive_offset l n M T :
    alloc_alive_loc l ∗ T ⊢ simplify_goal M (alloc_alive_loc (l +ₗ n)) T.
  Proof. iIntros "[Hl $] !>". by iApply (alloc_alive_loc_mono with "Hl"). Qed.
  Definition alloc_alive_offset_inst := [instance alloc_alive_offset with 0%N].
  Global Existing Instance alloc_alive_offset_inst.

  (** ** Iterating over the blocks *)

  (** The loop variable [ptr2] of [memb_free] points to block [i], or just
  behind the pool if [i = n]. *)
  Program Definition memb_cursor (ly : layout) (mem : loc) (n i : nat) : type := {|
    ty_own β l := ⌜l = mem offset{ly}ₗ i⌝ ∗ ⌜(i ≤ n)%nat⌝ ∗
      loc_in_bounds mem (ly_size ly * n) ∗ alloc_global mem;
    ty_has_op_type _ _ := False%type;
    ty_own_val _ := True;
  |}%I.
  Solve Obligations with try done.
  Next Obligation. by iIntros (???????) "$". Qed.

  Lemma simplify_goal_cursor l ly mem n i M T :
    ⌜l = mem offset{ly}ₗ Z.of_nat i⌝ ∗ ⌜(i ≤ n)%nat⌝ ∗ loc_in_bounds mem (ly_size ly * n) ∗ alloc_global mem ∗ T
    ⊢ simplify_goal M (l ◁ₗ memb_cursor ly mem n i) T.
  Proof. iIntros "(-> & % & #Hb & #Ha & $) !>". rw /ty_own/=. by repeat iSplit. Qed.
  Definition simplify_goal_cursor_inst := [instance simplify_goal_cursor with 0%N].
  Global Existing Instance simplify_goal_cursor_inst.

  Lemma cursor_facts l ly mem n i :
    l ◁ₗ memb_cursor ly mem n i ⊣⊢ ⌜l = mem offset{ly}ₗ Z.of_nat i⌝ ∗ ⌜(i ≤ n)%nat⌝ ∗
      loc_in_bounds mem (ly_size ly * n) ∗ alloc_global mem.
  Proof. done. Qed.
  Global Instance cursor_persistent l ly mem n i : Persistent (l ◁ₗ memb_cursor ly mem n i).
  Proof. rw cursor_facts. apply _. Qed.
  Lemma cursor_in_bounds l ly mem n i : l ◁ₗ memb_cursor ly mem n i -∗ loc_in_bounds l 0.
  Proof.
    rw /ty_own/=. iIntros "(-> & % & Hb & _)". iApply (loc_in_bounds_offset with "Hb"); simpl; [done| |].
    all: unfold addr in *; nia.
  Qed.
  Lemma cursor_alive l ly mem n i : l ◁ₗ memb_cursor ly mem n i -∗ alloc_alive_loc l.
  Proof.
    rw /ty_own/=. iIntros "(-> & _ & _ & Ha)". iApply (alloc_alive_loc_mono mem); [done|]. by iApply alloc_global_alive.
  Qed.
  Global Instance cursor_loc_in_bounds ly mem n i : LocInBounds (memb_cursor ly mem n i) Own 0.
  Proof. constructor. iIntros (l) "Hl". by iApply cursor_in_bounds. Qed.

  (** [ptr2 += m->size] *)
  Lemma type_offset_cursor v k it (l : loc) ly mem n i T :
    (⌜k = ly_size ly⌝ ∗ ⌜(i < n)%nat⌝ ∗
      T (val_of_loc (mem offset{ly}ₗ Z.of_nat (S i)))
        ((mem offset{ly}ₗ Z.of_nat (S i)) @ &own (memb_cursor ly mem n (S i))))
    ⊢ typed_bin_op v (v ◁ᵥ k @ int it) l (l ◁ₗ memb_cursor ly mem n i)
        (PtrOffsetOp u8) (IntOp it) PtrOp T.
  Proof.
    iIntros "(-> & %Hi & HT) Hv Hl" (Φ) "HΦ". unfold int; simpl_type. iDestruct "Hv" as %Hv.
    rw {1}/ty_own/=. iDestruct "Hl" as "(-> & % & #Hb & #Ha)".
    have Heq : (mem offset{ly}ₗ i) offset{u8}ₗ ly_size ly = mem offset{ly}ₗ S i.
    { rw (offset_loc_sz1 u8) // /offset_loc shift_loc_assoc. f_equal. lia. }
    iAssert ((mem offset{ly}ₗ S i) ◁ₗ memb_cursor ly mem n (S i))%I as "#Hc".
    { rw /ty_own/=. iSplit; [done|]. iSplit; [iPureIntro; lia|]. by iSplit. }
    iApply wp_ptr_offset; [by apply val_to_of_loc|done| |]; rw Heq; [by iApply cursor_in_bounds|].
    iModIntro. iApply ("HΦ" with "[] HT"). unfold frac_ptr; simpl_type. by iSplit.
  Qed.
  Definition type_offset_cursor_inst := [instance type_offset_cursor].
  Global Existing Instance type_offset_cursor_inst.

  (** [ptr2 == (char * )ptr] *)
  Lemma block_addr_inj ly (mem : loc) (i j : nat) :
    0 < ly_size ly → (mem offset{ly}ₗ i).2 = (mem offset{ly}ₗ j).2 → i = j.
  Proof. move => ?. rw /offset_loc /shift_loc /=. unfold addr in *. nia. Qed.

  Lemma cursor_block l ly mem n i (j : nat) :
    (j ≤ n)%nat → l ◁ₗ memb_cursor ly mem n i -∗ (mem offset{ly}ₗ j) ◁ₗ memb_cursor ly mem n j.
  Proof. iIntros (?). rw !cursor_facts. iIntros "(_ & _ & $ & $)". by iSplit. Qed.

  Lemma memb_ptr_allocated l ly mem n i :
    l ◁ₗ memb_ptr ly mem n (AllocatedBlock i) ⊣⊢
      ⌜(i < n)%nat⌝ ∗ ⌜l = mem offset{ly}ₗ Z.of_nat i⌝ ∗ l ◁ₗ uninit ly.
  Proof. done. Qed.
  Lemma memb_ptr_not_a_block l ly mem n :
    l ◁ₗ memb_ptr ly mem n NotABlock ⊣⊢ ⌜l = NULL_loc⌝ ∨
      (⌜∀ i : nat, (i < n)%nat → l.2 ≠ (mem offset{ly}ₗ i).2⌝ ∗ loc_in_bounds l 0 ∗ alloc_alive_loc l).
  Proof. done. Qed.
  Lemma memb_ptr_block l ly mem n a j :
    a = AllocatedBlock j ∨ a = FreeBlock j →
    l ◁ₗ memb_ptr ly mem n a -∗ ⌜l = mem offset{ly}ₗ Z.of_nat j ∧ (j < n)%nat⌝.
  Proof.
    iIntros (Hj) "Hl". rw /ty_own/=. destruct Hj; subst a.
    - by iDestruct "Hl" as "(% & % & _)".
    - by iDestruct "Hl" as "(% & %)".
  Qed.

  Lemma type_eq_cursor (l1 l2 : loc) ly mem n i a T :
    (⌜0 < ly_size ly⌝ ∗ ⌜(i < n)%nat⌝ ∗
    ((⌜a = AllocatedBlock i⌝ -∗ l1 ◁ₗ memb_cursor ly mem n i -∗ l2 ◁ₗ uninit ly -∗
        ⌜l2 = mem offset{ly}ₗ Z.of_nat i⌝ -∗ ∀ v, T v (true @ boolean i32)) ∧
     (⌜a = FreeBlock i⌝ -∗ l1 ◁ₗ memb_cursor ly mem n i -∗
        ∀ v, T v (true @ boolean i32)) ∧
     (⌜a ≠ AllocatedBlock i ∧ a ≠ FreeBlock i⌝ -∗ l1 ◁ₗ memb_cursor ly mem n i -∗
        l2 ◁ₗ memb_ptr ly mem n a -∗ ∀ v, T v (false @ boolean i32))))%I
    ⊢ typed_bin_op l1 (l1 ◁ₗ memb_cursor ly mem n i) l2 (l2 ◁ₗ memb_ptr ly mem n a)
        (EqOp i32) PtrOp PtrOp T.
  Proof.
    iIntros "(%Hsz & %Hi & HT) #H1 H2" (Φ) "HΦ".
    iAssert ⌜l1 = mem offset{ly}ₗ i⌝%I as %Hl1. { rw cursor_facts. by iDestruct "H1" as "[$ _]". }
    have Hdec : (∃ j, a = AllocatedBlock j ∨ a = FreeBlock j) ∨ a = NotABlock by destruct a; naive_solver.
    destruct Hdec as [[j Hj] | Hj]; [|subst a].
    - (* [l2] is the start of block [j], which is live no matter who owns it. *)
      iDestruct (memb_ptr_block with "H2") as %[Hl2 Hjn]; [done|].
      iApply (wp_ptr_eq (l1 ◁ₗ memb_cursor ly mem n i ∗ l2 ◁ₗ memb_ptr ly mem n a)%I
                l1 l2 (bool_decide (i = j)) T with "[$H1 $H2] [HT] HΦ").
      + iIntros "[H _]". by iApply cursor_in_bounds.
      + iIntros "[H _]". rw Hl2. iApply cursor_in_bounds. iApply (cursor_block with "H"). lia.
      + iIntros "[H _]". by iApply cursor_alive.
      + iIntros "[H _]". rw Hl2. iApply cursor_alive. iApply (cursor_block with "H"). lia.
      + iIntros "_". iPureIntro. apply bool_decide_ext. rw Hl1 Hl2.
        split; [by move => ->|by apply block_addr_inj].
      + iIntros "[H1' H2]". case_bool_decide as Hij.
        * subst j. destruct Hj; subst a.
          -- iDestruct "HT" as "[HT _]". rw memb_ptr_allocated. iDestruct "H2" as "(_ & _ & H2)".
             iApply ("HT" with "[//] H1' H2 [//]").
          -- iDestruct "HT" as "[_ [HT _]]". iApply ("HT" with "[//] H1'").
        * iDestruct "HT" as "[_ [_ HT]]". iApply ("HT" with "[] H1' H2"). iPureIntro.
          destruct Hj; subst a; split; congruence.
    - iDestruct "HT" as "[_ [_ HT]]". iEval (rw memb_ptr_not_a_block) in "H2".
      iDestruct "H2" as "[-> | (%Hne & #Hb & Ha)]".
      + (* [l2 = NULL] *)
        iApply (type_binop_ptr_null NULL (EqOp i32) l1 (memb_cursor ly mem n i) Own 0
                  with "[HT] H1 [] HΦ"); [|by unfold null; simpl_type].
        iSplit; [done|]. iIntros (v) "H1'".
        iApply ("HT" with "[//] H1' []"). rw memb_ptr_not_a_block. by iLeft.
      + (* a foreign pointer *)
        iApply (wp_ptr_eq (l1 ◁ₗ memb_cursor ly mem n i ∗ loc_in_bounds l2 0 ∗ alloc_alive_loc l2)%I
                  l1 l2 false T with "[$H1 $Hb $Ha] [HT] HΦ").
        * iIntros "[H _]". by iApply cursor_in_bounds.
        * by iIntros "(_ & $ & _)".
        * iIntros "[H _]". by iApply cursor_alive.
        * by iIntros "(_ & _ & $)".
        * iIntros "_". iPureIntro. rw bool_decide_false //. rw Hl1 => Heq. by destruct (Hne i).
        * iIntros "(H1' & Hb' & Ha)". iApply ("HT" with "[//] H1' [Hb' Ha]"). rw memb_ptr_not_a_block.
          iRight. by iFrame.
  Qed.
  Definition type_eq_cursor_inst := [instance type_eq_cursor].
  Global Existing Instance type_eq_cursor_inst | 5.

  (** ** Calling [memb_free] *)
  Lemma subsume_uninit_memb_ptr A M l ly ly' mem n a T :
    (∃ i : nat, ∃ x, ⌜ly' x = ly⌝ ∗ ⌜l = mem x offset{ly}ₗ Z.of_nat i⌝ ∗ ⌜(i < n x)%nat⌝ ∗
      ⌜a x = AllocatedBlock i⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ uninit ly) M (λ x : A, l ◁ₗ memb_ptr (ly' x) (mem x) (n x) (a x)) T.
  Proof.
    iIntros "(%i & %x & %Hly & %Hl & % & %Ha & ?) Hl !>". iExists x. iFrame.
    rw Hly Ha memb_ptr_allocated. by iFrame.
  Qed.
  Definition subsume_uninit_memb_ptr_inst := [instance subsume_uninit_memb_ptr].
  Global Existing Instance subsume_uninit_memb_ptr_inst | 0.

  (** The caller does not own the block: a double free. *)
  Lemma simplify_goal_free_block ly mem n (i : nat) a M T :
    ⌜(i < n)%nat⌝ ∗ ⌜a = FreeBlock i⌝ ∗ T
    ⊢ simplify_goal M ((mem offset{ly}ₗ Z.of_nat i) ◁ₗ memb_ptr ly mem n a) T.
  Proof. iIntros "(% & -> & $) !>". rw /ty_own/=. by iSplit. Qed.
  Definition simplify_goal_free_block_inst := [instance simplify_goal_free_block with 50%N].
  Global Existing Instance simplify_goal_free_block_inst.
End rules.
Global Typeclasses Opaque memb_cursor.

(** * Solver for the remaining side conditions *)
Ltac solve_memb :=
  try match goal with
  (* memb_free: the loop ended without finding the block *)
  | Hok : free_arg_ok ?a ?used, Hi : ¬ (Z.of_nat ?i < _), Hall : ∀ j, _ → ?a ≠ AllocatedBlock j ∧ _ |- _ =>
      have ? := free_arg_none a used i Hok Hi Hall; subst a; simpl free_ret; simpl free_block; first [done|lia]
  | H : (?j < ?i + 1)%nat, Hall : ∀ j, _ → ?a ≠ AllocatedBlock j ∧ _ |- ?a ≠ _ =>
      destruct (decide (j = i)); [by subst j|destruct (Hall j); [lia|done]]
  (* locations of blocks *)
  | |- ?l = ?l offset{_}ₗ _ => by rw offset_loc_0
  | |- _ offset{_}ₗ _ = _ offset{_}ₗ _ => by rw Nat.add_1_r
  (* the contents of the pool *)
  | |- _ <$> replicate _ _ = _ => by rw fmap_replicate
  | |- layout_wf _ => eexists; eassumption
  | |- take _ _ = replicate _ _ => by apply take_S_replicate
  | |- Some _ = first_free _ => symmetry; by apply first_free_Some
  | Hi : ¬ (Z.of_nat ?i < _) |- None = first_free _ => symmetry; apply (first_free_None _ i); [lia|done]
  | Hi : ?used !! ?i = Some _ |- context [count_free (take (?i + 1) ?used)] =>
      rw (count_free_take_S _ _ _ Hi); lia
  | |- (Z.of_nat (count_free (take ?i ?used)) + 1 ≤ _)%Z =>
      have := count_free_length (take i used); rw length_take => ?;
      transitivity (max_int u16); [lia|by vm_compute]
  | |- _ = count_free _ => rw take_ge; [done|lia]
  | H : (?x ?= ?y)%Z = Lt |- _ => change (x < y)%Z in H; unfold addr in *; lia
  | |- (_ * _ ≤ _)%Z => nia
  | |- (0 ≤ _ * _)%Z => nia
  end.

(** ** For callers of [memb_alloc] *)
Lemma first_free_lookup used i : first_free used = Some i → used !! i = Some false.
Proof.
  rw /first_free => H. apply fmap_Some in H as ([j b] & Hf & Hi).
  apply list_find_Some in Hf as (Hj & Hb & _). by simplify_eq/=.
Qed.
Ltac solve_memb_client :=
  try match goal with
  | H : first_free ?used = None |- _ => by rw H
  | H : first_free ?used = Some ?i |- _ =>
      have Hi := first_free_lookup _ _ H; have ? := lookup_lt_Some _ _ _ Hi; rw H /alloc_block;
      first [ by rw length_insert
            | by apply list_lookup_insert_eq
            | by rw list_insert_insert_eq list_insert_id ]
  end.
