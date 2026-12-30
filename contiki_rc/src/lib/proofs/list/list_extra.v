From refinedc.typing Require Import typing.
From contiki.common Require Import ptr_eq.
From contiki.lib.src.lib.list Require Import generated_code generated_spec list_def.
Set Default Proof Using "Type".

(** * Typing rules for intrusive lists

Everything in this file is a lemma proved from Caesium's semantics; the
[Global Existing Instance] lines make the lemmas available to the automation. *)

(** The function-local struct of [list_item_next] is the struct of list.c. *)
Lemma struct_list_hdr_eq : struct_list_hdr = struct_list.
Proof. by apply struct_layout_eq. Qed.

(** ** Pure facts *)
Lemma list_rm_not_in x ps : x ∉ ps → list_rm x ps = ps.
Proof.
  rw /list_rm. induction ps as [|y ps IH] => //. rw not_elem_of_cons => -[??].
  rw filter_cons_True; [|naive_solver]. by rw IH.
Qed.
Lemma list_rm_app x ps1 ps2 : list_rm x (ps1 ++ ps2) = list_rm x ps1 ++ list_rm x ps2.
Proof. apply filter_app. Qed.
Lemma list_rm_mid x ps1 ps2 : x ∉ ps1 → x ∉ ps2 → list_rm x (ps1 ++ x :: ps2) = ps1 ++ ps2.
Proof.
  move => ??. rw list_rm_app list_rm_not_in //. f_equal.
  rw /list_rm filter_cons_False; [|naive_solver]. by apply list_rm_not_in.
Qed.
Lemma elem_of_list_rm x y ps : x ∈ list_rm y ps ↔ x ∈ ps ∧ x ≠ y.
Proof. rw /list_rm list_elem_of_filter. naive_solver. Qed.
Lemma insert_after_mid x y ps1 ps2 :
  x ∉ ps1 → insert_after x y (ps1 ++ x :: ps2) = ps1 ++ x :: y :: ps2.
Proof.
  induction ps1 as [|z ps1 IH] => /=; [by rw decide_True|].
  rw not_elem_of_cons => -[??]. rw decide_False; [|naive_solver]. by rw IH.
Qed.
Lemma last_mid_nil (x : loc) ps1 ps2 : x ∉ ps2 → last (ps1 ++ x :: ps2) = Some x → ps2 = [].
Proof.
  destruct ps2 as [|y ps2] => // Hx. rw last_app_cons last_cons_cons => Hl.
  exfalso. apply Hx. by apply last_Some_elem_of.
Qed.

Section lseg.
  Context `{!typeG Σ}.

  (** ** Unfolding [ilist] *)
  Lemma ilist_val_nil v : v ◁ᵥ ([] @ ilist) ⊣⊢ ⌜v = NULL⌝.
  Proof. rw ilist_unfold /=. unfold optionalO, null; simpl_type. done. Qed.
  Lemma ilist_val_cons v q qs :
    v ◁ᵥ ((q :: qs) @ ilist) ⊣⊢ ⌜v = val_of_loc q⌝ ∗ q ◁ₗ struct struct_list [qs @ ilist].
  Proof. rw {1}ilist_unfold /=. unfold optionalO, frac_ptr; simpl_type. done. Qed.

  Lemma value_loc l v :
    l ◁ₗ value PtrOp v ⊣⊢
      ⌜l `has_layout_loc` void*⌝ ∗ ⌜v `has_layout_val` void*⌝ ∗ ⌜mem_cast_id v PtrOp⌝ ∗ l ↦ v.
  Proof. done. Qed.

  Lemma ilist_loc l qs :
    l ◁ₗ (qs @ ilist) ⊣⊢ ∃ v, l ◁ₗ value PtrOp v ∗ v ◁ᵥ (qs @ ilist).
  Proof.
    setoid_rewrite value_loc. destruct qs as [|q qs].
    - setoid_rewrite ilist_val_nil. rw ilist_unfold /=.
      unfold optionalO; simpl_type. unfold null; simpl_type. iSplit.
      + iIntros "[% Hl]". iExists _. iFrame. iPureIntro. split_and! => //. by apply mem_cast_id_loc.
      + iIntros "(% & (% & _ & _ & Hl) & ->)". by iFrame.
    - setoid_rewrite ilist_val_cons. rw {1}ilist_unfold /=.
      unfold optionalO; simpl_type. unfold frac_ptr; simpl_type. iSplit.
      + iIntros "(% & Hl & Hq)". iExists _. iFrame. iPureIntro. split_and! => //. by apply mem_cast_id_loc.
      + iIntros "(% & (% & _ & _ & Hl) & -> & Hq)". by iFrame.
  Qed.

  (** A node is a single pointer cell at offset 0. *)
  Lemma node_cell q ty :
    q ◁ₗ struct struct_list [ty] ⊣⊢
      ⌜q `has_layout_loc` struct_list⌝ ∗ loc_in_bounds q (ly_size struct_list) ∗ q ◁ₗ ty.
  Proof.
    rw {1}/ty_own/=. rw shift_loc_0 right_id. iSplit.
    - iIntros "($ & _ & $ & $)".
    - iIntros "($ & $ & $)". done.
  Qed.

  Lemma node_ilist q qs :
    q ◁ₗ struct struct_list [qs @ ilist] ⊣⊢
      ∃ v, q ◁ₗ struct struct_list [value PtrOp v] ∗ v ◁ᵥ (qs @ ilist).
  Proof.
    setoid_rewrite node_cell. rw ilist_loc. iSplit.
    - iIntros "($ & $ & (% & ? & ?))". iExists _. iFrame.
    - iIntros "(% & ($ & $ & ?) & ?)". iExists _. iFrame.
  Qed.

  Lemma value_mapsto l v : l ◁ₗ value PtrOp v -∗ l ↦ v ∗ ⌜v ≠ []⌝.
  Proof.
    rw value_loc. iIntros "(_ & %Hv & _ & $)". iPureIntro. by destruct v.
  Qed.

  (** Every node of a list is exclusively owned by that list. *)
  Lemma ilist_elem v ps q :
    q ∈ ps → v ◁ᵥ (ps @ ilist) -∗ ∃ b, q ↦ b ∗ ⌜b ≠ []⌝.
  Proof.
    iIntros (Hq) "Hv". iInduction ps as [|p ps] "IH" forall (v Hq); [by apply elem_of_nil in Hq|].
    rw ilist_val_cons node_ilist.
    iDestruct "Hv" as "(_ & % & Hp & Hv)".
    apply elem_of_cons in Hq as [->|Hq]; [|by iApply ("IH" with "[//] Hv")].
    rw node_cell. iDestruct "Hp" as "(_ & _ & Hp)".
    iExists _. by iApply value_mapsto.
  Qed.

  Lemma node_not_in q qs :
    q ◁ₗ struct struct_list [qs @ ilist] -∗ ⌜∀ x, x ∈ qs → x.2 ≠ q.2⌝.
  Proof.
    rw node_ilist. iIntros "(% & Hq & Hv)" (x Hx).
    rw node_cell. iDestruct "Hq" as "(_ & _ & Hq)".
    iDestruct (value_mapsto with "Hq") as "[Hq %]".
    iDestruct (ilist_elem with "Hv") as (?) "[Hx %]"; [done|].
    by iApply (heap_mapsto_addr_ne with "Hx Hq").
  Qed.

  Lemma node_in_bounds q ty : q ◁ₗ struct struct_list [ty] -∗ loc_in_bounds q 0.
  Proof. rw node_cell. iIntros "(_ & Hb & _)". iApply (loc_in_bounds_shorten with "Hb"). lia. Qed.
  Lemma node_alive q qs : q ◁ₗ struct struct_list [qs @ ilist] -∗ alloc_alive_loc q.
  Proof.
    rw node_ilist. iIntros "(% & Hq & _)". rw node_cell. iDestruct "Hq" as "(_ & _ & Hq)".
    iDestruct (value_mapsto with "Hq") as "[Hq %]". iApply (heap_mapsto_alive with "Hq"). by destruct v.
  Qed.
  Lemma uninit_node_alive q : q ◁ₗ struct struct_list [uninit void*] -∗ alloc_alive_loc q.
  Proof.
    rw node_cell. iIntros "(_ & _ & Hq)". rw uninit_own_spec.
    iDestruct "Hq" as (v Hv ?) "Hq". iApply (heap_mapsto_alive with "Hq"). by rw Hv.
  Qed.

  (** ** List segments

  [l ◁ₗ lseg ps v]: starting from the cell [l], following the [next] pointers
  visits exactly the nodes [ps], and the [next] field of the last one (or [l]
  itself if [ps = []]) contains [v]. This is the loop invariant for traversing
  a list, and it allows updating the last cell. *)
  Fixpoint lseg_nodes (q : loc) (ps : list loc) (v : val) : iProp Σ :=
    match ps with
    | [] => q ◁ₗ struct struct_list [value PtrOp v]
    | q' :: ps' => q ◁ₗ struct struct_list [value PtrOp (val_of_loc q')] ∗ lseg_nodes q' ps' v
    end.
  Definition lseg_own (l : loc) (ps : list loc) (v : val) : iProp Σ :=
    match ps with
    | [] => l ◁ₗ value PtrOp v
    | q :: ps' => l ◁ₗ value PtrOp (val_of_loc q) ∗ lseg_nodes q ps' v
    end.

  Program Definition lseg (ps : list loc) (v : val) : type := {|
    ty_own β l := match β with Own => lseg_own l ps v | Shr => True end;
    ty_has_op_type _ _ := False%type;
    ty_own_val _ := True;
  |}%I.
  Solve Obligations with try done.
  Next Obligation. by iIntros (?????) "?". Qed.

  Lemma lseg_nodes_snoc q ps r v :
    lseg_nodes q (ps ++ [r]) v ⊣⊢
      lseg_nodes q ps (val_of_loc r) ∗ r ◁ₗ struct struct_list [value PtrOp v].
  Proof.
    elim: ps q => [|q' ps IH] q //=. by rw IH assoc.
  Qed.
  Lemma lseg_snoc l ps r v :
    l ◁ₗ lseg (ps ++ [r]) v ⊣⊢
      l ◁ₗ lseg ps (val_of_loc r) ∗ r ◁ₗ struct struct_list [value PtrOp v].
  Proof.
    rw /ty_own/=. destruct ps as [|q ps] => //=. by rw lseg_nodes_snoc assoc.
  Qed.

  Lemma lseg_close l ps v qs :
    l ◁ₗ lseg ps v -∗ v ◁ᵥ (qs @ ilist) -∗ l ◁ₗ ((ps ++ qs) @ ilist).
  Proof.
    iInduction ps as [|r ps] "IH" using rev_ind forall (v qs).
    - iIntros "Hl Hv". rw /= ilist_loc. iExists _. by iFrame.
    - rw lseg_snoc -app_assoc /=. iIntros "[Hl Hr] Hv".
      iApply ("IH" with "Hl"). rw ilist_val_cons. iSplit; [done|].
      rw node_ilist. iExists _. iFrame.
  Qed.

  Lemma lseg_open l ps q qs :
    l ◁ₗ ((ps ++ q :: qs) @ ilist) -∗
      l ◁ₗ lseg ps (val_of_loc q) ∗ q ◁ₗ struct struct_list [qs @ ilist].
  Proof.
    iInduction ps as [|r ps] "IH" using rev_ind forall (q qs).
    - rw /= ilist_loc. iIntros "(% & Hl & Hv)". rw ilist_val_cons.
      iDestruct "Hv" as (->) "$". done.
    - rw -app_assoc /=. iIntros "Hl". iDestruct ("IH" with "Hl") as "[Hl Hr]".
      rw node_ilist. iDestruct "Hr" as (?) "[Hr Hv]". rw ilist_val_cons.
      iDestruct "Hv" as (->) "$". rw lseg_snoc. iFrame.
  Qed.
End lseg.
Global Typeclasses Opaque lseg.
Notation "lseg< ps , v >" := (lseg ps v) (only printing, format "'lseg<' ps ,  v '>'") : printing_sugar.

Global Instance simpl_last_None A (l : list A) : SimplBoth (last l = None) (l = []).
Proof. constructor. by apply last_None. Qed.

Global Instance simpl_last_app_cons A (l1 l2 : list A) x o :
  SimplBoth (last (l1 ++ x :: l2) = o) (last (x :: l2) = o).
Proof. constructor. by rw last_app_cons. Qed.

(** Lets the automation use a hypothesis [l1 = []]. *)
Global Instance simpl_nil_app A (l1 l2 l3 : list A) `{!TCFastDone (l1 = [])} :
  SimplAnd (l1 ++ l2 = l3) (l2 = l3).
Proof. revert select (TCFastDone _) => ->. done. Qed.

Section rules.
  Context `{!typeG Σ}.

  (** [list_item_next] accesses the node through its own copy of the struct. *)
  Lemma type_place_list_hdr K l β tys T :
    typed_place (GetMemberPCtx struct_list "next" :: K) l β (struct struct_list tys) T
    ⊢ typed_place (GetMemberPCtx struct_list_hdr "next" :: K) l β (struct struct_list tys) T.
  Proof. by rw struct_list_hdr_eq. Qed.
  Definition type_place_list_hdr_inst := [instance type_place_list_hdr].
  Global Existing Instance type_place_list_hdr_inst | 5.

  (** ** Pointers to nodes without ownership *)
  Lemma simplify_hyp_node_ref l β M T :
    (loc_in_bounds l 0 -∗ ‖M‖ T) ⊢ simplify_hyp (l ◁ₗ{β} node_ref) M T.
  Proof. done. Qed.
  Definition simplify_hyp_node_ref_inst := [instance simplify_hyp_node_ref with 0%N].
  Global Existing Instance simplify_hyp_node_ref_inst.

  Lemma simplify_goal_node_ref l β M T :
    loc_in_bounds l 0 ∗ T ⊢ simplify_goal M (l ◁ₗ{β} node_ref) T.
  Proof. by iIntros "[$ $] !>". Qed.
  Definition simplify_goal_node_ref_inst := [instance simplify_goal_node_ref with 0%N].
  Global Existing Instance simplify_goal_node_ref_inst.

  Global Instance node_ref_loc_in_bounds β : LocInBounds node_ref β 0.
  Proof. constructor. by iIntros (?) "$". Qed.

  (** Copying out the head pointer of a list. *)
  Lemma subsume_ilist_node_ref B M v ps (o : B → option loc) T :
    (v ◁ᵥ (ps @ ilist) -∗ ‖M‖ ∃ y, ⌜o y = head ps⌝ ∗ T y)
    ⊢ subsume (v ◁ᵥ (maybe2 cons ps) @ optionalO (λ p,
                 p.1 @ frac_ptr Own (struct struct_list [p.2 @ ilist])) null) M
        (λ y, v ◁ᵥ (o y) @ optionalO (λ q, q @ frac_ptr Own node_ref) null) T.
  Proof.
    iIntros "HT Hv". rw -(ilist_unfold ps).
    iAssert (□ v ◁ᵥ head ps @ optionalO (λ q, q @ frac_ptr Own node_ref) null)%I as "#Hr".
    { destruct ps as [|q ps].
      - rw ilist_val_nil. iDestruct "Hv" as %->. iModIntro. unfold optionalO; simpl_type.
        unfold null; simpl_type. done.
      - rw ilist_val_cons. iDestruct "Hv" as (->) "Hq". iDestruct (node_in_bounds with "Hq") as "#Hb".
        unfold optionalO; simpl_type. unfold frac_ptr; simpl_type. iModIntro. iSplit; done. }
    iMod ("HT" with "Hv") as (y Hy) "HT". iModIntro. iExists y. rw Hy. by iFrame "∗#".
  Qed.
  Definition subsume_ilist_node_ref_inst := [instance subsume_ilist_node_ref].
  Global Existing Instance subsume_ilist_node_ref_inst | 5.

  Lemma subsume_value_node_ref B M l v (o : B → option loc) T :
    (∃ y, v ◁ᵥ (o y) @ optionalO (λ q, q @ frac_ptr Own node_ref) null ∗ T y)
    ⊢ subsume (l ◁ₗ value PtrOp v) M
        (λ y, l ◁ₗ (o y) @ optionalO (λ q, q @ frac_ptr Own node_ref) null) T.
  Proof.
    iIntros "(%y & Hv & ?) Hl !>". iExists y. iFrame. rw value_loc.
    iDestruct "Hl" as "(% & _ & _ & Hl)". unfold optionalO; simpl_type.
    destruct (o y).
    - unfold frac_ptr; simpl_type. iDestruct "Hv" as "[-> $]". by iFrame.
    - unfold null; simpl_type. iDestruct "Hv" as "->". by iFrame.
  Qed.
  Definition subsume_value_node_ref_inst := [instance subsume_value_node_ref].
  Global Existing Instance subsume_value_node_ref_inst | 5.

  (** [NULL] can be used more than once. *)
  Global Instance null_persistent v : IntroPersistent (v ◁ᵥ null) (v ◁ᵥ null).
  Proof. constructor. unfold null; simpl_type. by iIntros "#H !>". Qed.

  (** ** Comparing two live pointers *)

  (** Case 1: the caller owns [l2], so it is not the node [l1]. *)
  Lemma node_ne l1 qs l2 :
    l1 ◁ₗ struct struct_list [qs @ ilist] -∗ l2 ◁ₗ struct struct_list [uninit void*] -∗
    ⌜l1.2 ≠ l2.2⌝.
  Proof.
    rw node_ilist. iIntros "(% & H1 & _) H2". rw !node_cell uninit_own_spec.
    iDestruct "H1" as "(_ & _ & H1)". iDestruct "H2" as "(_ & _ & (%w & %Hw & _ & H2))".
    iDestruct (value_mapsto with "H1") as "[H1 %]".
    iApply (heap_mapsto_addr_ne with "H1 H2"); [done|]. by destruct w.
  Qed.

  Lemma type_eq_node_other l1 l2 qs T :
    (l1 ◁ₗ struct struct_list [qs @ ilist] -∗ l2 ◁ₗ struct struct_list [uninit void*] -∗
       T (i2v (bool_to_Z false) i32) (false @ boolean i32))
    ⊢ typed_bin_op l1 (l1 ◁ₗ struct struct_list [qs @ ilist])
        l2 (l2 ◁ₗ struct struct_list [uninit void*]) (EqOp i32) PtrOp PtrOp T.
  Proof.
    iIntros "HT H1 H2" (Φ) "HΦ".
    iApply (wp_ptr_eq (l1 ◁ₗ struct struct_list [qs @ ilist] ∗ l2 ◁ₗ struct struct_list [uninit void*])%I
              l1 l2 false T with "[$H1 $H2] [HT] HΦ").
    - iIntros "[H _]". by iApply node_in_bounds.
    - iIntros "[_ H]". by iApply node_in_bounds.
    - iIntros "[H _]". by iApply node_alive.
    - iIntros "[_ H]". by iApply uninit_node_alive.
    - iIntros "[H1 H2]". iDestruct (node_ne with "H1 H2") as %?. by rw bool_decide_false.
    - iIntros "[H1 H2]". iApply ("HT" with "H1 H2").
  Qed.
  Definition type_eq_node_other_inst := [instance type_eq_node_other].
  Global Existing Instance type_eq_node_other_inst | 5.

  (** The same with swapped operands, as in [list_contains]. *)
  Lemma type_eq_other_node l1 l2 qs T :
    (l1 ◁ₗ struct struct_list [qs @ ilist] -∗ l2 ◁ₗ struct struct_list [uninit void*] -∗
       T (i2v (bool_to_Z false) i32) (false @ boolean i32))
    ⊢ typed_bin_op l2 (l2 ◁ₗ struct struct_list [uninit void*])
        l1 (l1 ◁ₗ struct struct_list [qs @ ilist]) (EqOp i32) PtrOp PtrOp T.
  Proof.
    iIntros "HT H2 H1" (Φ) "HΦ".
    iApply (wp_ptr_eq (l1 ◁ₗ struct struct_list [qs @ ilist] ∗ l2 ◁ₗ struct struct_list [uninit void*])%I
              l2 l1 false T with "[$H1 $H2] [HT] HΦ").
    - iIntros "[_ H]". by iApply node_in_bounds.
    - iIntros "[H _]". by iApply node_in_bounds.
    - iIntros "[_ H]". by iApply uninit_node_alive.
    - iIntros "[H _]". by iApply node_alive.
    - iIntros "[H1 H2]". iDestruct (node_ne with "H1 H2") as %?. by rw bool_decide_false.
    - iIntros "[H1 H2]". iApply ("HT" with "H1 H2").
  Qed.
  Definition type_eq_other_node_inst := [instance type_eq_other_node].
  Global Existing Instance type_eq_other_node_inst | 5.

  (** Case 2: [l2] is a node of the list starting at [l1], so the comparison
  finds out whether it is the first one. *)
  Lemma node_elem_facts l1 l2 qs :
    l2 ∈ l1 :: qs →
    l1 ◁ₗ struct struct_list [qs @ ilist] -∗
      ⌜bool_decide (l1 = l2) = bool_decide (l1.2 = l2.2)⌝ ∧ ⌜l1 ∉ qs⌝ ∧
      loc_in_bounds l2 0 ∧ alloc_alive_loc l2.
  Proof.
    iIntros (Hin) "H1". iDestruct (node_not_in with "H1") as %Hne. repeat iSplit.
    - iPureIntro. apply bool_decide_ext. split; [by move => ->|].
      apply elem_of_cons in Hin as [->|Hin]; [done|]. move => Heq. by destruct (Hne _ Hin).
    - iPureIntro => Hx. by apply (Hne _ Hx).
    - apply elem_of_cons in Hin as [->|Hin]; [by iApply node_in_bounds|].
      rw node_ilist. iDestruct "H1" as (?) "[_ Hv]".
      iDestruct (ilist_elem with "Hv") as (b) "[Hx %]"; [done|].
      iDestruct (heap_mapsto_loc_in_bounds with "Hx") as "Hb".
      iApply (loc_in_bounds_shorten with "Hb"). lia.
    - apply elem_of_cons in Hin as [->|Hin]; [by iApply node_alive|].
      rw node_ilist. iDestruct "H1" as (?) "[_ Hv]".
      iDestruct (ilist_elem with "Hv") as (b) "[Hx %]"; [done|].
      iApply (heap_mapsto_alive with "Hx"). by destruct b.
  Qed.

  Lemma type_eq_node_elem l1 l2 qs T :
    ⌜l2 ∈ l1 :: qs⌝ ∗
    (l1 ◁ₗ struct struct_list [qs @ ilist] -∗ ⌜l1 ∉ qs⌝ -∗
       T (i2v (bool_to_Z (bool_decide (l1 = l2))) i32) (bool_decide (l1 = l2) @ boolean i32))
    ⊢ typed_bin_op l1 (l1 ◁ₗ struct struct_list [qs @ ilist])
        l2 (l2 ◁ₗ place' l2) (EqOp i32) PtrOp PtrOp T.
  Proof.
    iIntros "[%Hin HT] H1 _" (Φ) "HΦ".
    iAssert ⌜bool_decide (l1 = l2) = bool_decide (l1.2 = l2.2) ∧ l1 ∉ qs⌝%I as %[Hb Hne].
    { iDestruct (node_elem_facts with "H1") as "(% & % & _)"; [done|]. by iPureIntro. }
    iApply (wp_ptr_eq (l1 ◁ₗ struct struct_list [qs @ ilist])%I l1 l2 (bool_decide (l1 = l2)) T with "H1 [HT] HΦ").
    - by iApply node_in_bounds.
    - iIntros "H". by iDestruct (node_elem_facts with "H") as "(_ & _ & $ & _)".
    - by iApply node_alive.
    - iIntros "H". by iDestruct (node_elem_facts with "H") as "(_ & _ & _ & $)".
    - by iIntros "_".
    - iIntros "H1". by iApply ("HT" with "H1").
  Qed.
  Definition type_eq_node_elem_inst := [instance type_eq_node_elem].
  Global Existing Instance type_eq_node_elem_inst | 5.

  Lemma type_eq_elem_node l1 l2 qs T :
    ⌜l2 ∈ l1 :: qs⌝ ∗
    (l1 ◁ₗ struct struct_list [qs @ ilist] -∗ ⌜l1 ∉ qs⌝ -∗
       T (i2v (bool_to_Z (bool_decide (l1 = l2))) i32) (bool_decide (l1 = l2) @ boolean i32))
    ⊢ typed_bin_op l2 (l2 ◁ₗ place' l2)
        l1 (l1 ◁ₗ struct struct_list [qs @ ilist]) (EqOp i32) PtrOp PtrOp T.
  Proof.
    iIntros "[%Hin HT] _ H1" (Φ) "HΦ".
    iAssert ⌜bool_decide (l1 = l2) = bool_decide (l1.2 = l2.2) ∧ l1 ∉ qs⌝%I as %[Hb Hne].
    { iDestruct (node_elem_facts with "H1") as "(% & % & _)"; [done|]. by iPureIntro. }
    iApply (wp_ptr_eq (l1 ◁ₗ struct struct_list [qs @ ilist])%I l2 l1 (bool_decide (l1 = l2)) T with "H1 [HT] HΦ").
    - iIntros "H". by iDestruct (node_elem_facts with "H") as "(_ & _ & $ & _)".
    - by iApply node_in_bounds.
    - iIntros "H". by iDestruct (node_elem_facts with "H") as "(_ & _ & _ & $)".
    - by iApply node_alive.
    - iIntros "_". iPureIntro. rw Hb. by apply bool_decide_ext.
    - iIntros "H1". by iApply ("HT" with "H1").
  Qed.
  Definition type_eq_elem_node_inst := [instance type_eq_elem_node].
  Global Existing Instance type_eq_elem_node_inst | 5.

  (** ** The [item] argument *)
  Lemma simplify_hyp_node_item l ps M T :
    (loc_in_bounds l 0 -∗ case_if (l ∈ ps) (‖M‖ T) (l ◁ₗ uninit struct_list -∗ ‖M‖ T))
    ⊢ simplify_hyp (l ◁ₗ node_item ps l) M T.
  Proof.
    rw /case_if /node_item. iIntros "HT Hl". case_decide.
    - iDestruct ("HT" with "Hl") as "[HT _]". by iApply "HT".
    - iDestruct (loc_in_bounds_in_bounds with "Hl") as "#Hb".
      iDestruct ("HT" with "[]") as "[_ HT]"; [|by iApply "HT"].
      iApply (loc_in_bounds_shorten with "Hb"). lia.
  Qed.
  Definition simplify_hyp_node_item_inst := [instance simplify_hyp_node_item with 0%N].
  Global Existing Instance simplify_hyp_node_item_inst.

  Lemma simplify_goal_node_item l ps M T :
    case_if (l ∈ ps) (loc_in_bounds l 0 ∗ T) (l ◁ₗ uninit struct_list ∗ T)
    ⊢ simplify_goal M (l ◁ₗ node_item ps l) T.
  Proof.
    rw /case_if /node_item. iIntros "HT !>". case_decide.
    - iDestruct "HT" as "[HT _]". iDestruct ("HT" with "[//]") as "[$ $]".
    - iDestruct "HT" as "[_ HT]". iDestruct ("HT" with "[//]") as "[$ $]".
  Qed.
  Definition simplify_goal_node_item_inst := [instance simplify_goal_node_item with 0%N].
  Global Existing Instance simplify_goal_node_item_inst.

  (** ** Traversing a list *)
  Lemma subsume_lseg_init A M l v ps v' T :
    (∃ x, ⌜ps x = []⌝ ∗ ⌜v' x = v⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ value PtrOp v) M (λ x : A, l ◁ₗ lseg (ps x) (v' x)) T.
  Proof. iIntros "(%x & %Hps & %Hv & ?) Hl !>". iExists x. rw Hps Hv. by iFrame. Qed.
  Definition subsume_lseg_init_inst := [instance subsume_lseg_init].
  Global Existing Instance subsume_lseg_init_inst | 5.

  Lemma subsume_lseg_step A M l ps (q : loc) ps' v' T :
    (∃ v, q ◁ₗ struct struct_list [value PtrOp v] ∗
      (loc_in_bounds q 0 -∗ ‖M‖ ∃ x, ⌜ps' x = ps ++ [q]⌝ ∗ ⌜v' x = v⌝ ∗ T x))
    ⊢ subsume (l ◁ₗ lseg ps (val_of_loc q)) M (λ x : A, l ◁ₗ lseg (ps' x) (v' x)) T.
  Proof.
    iIntros "(%v & Hq & HT) Hl". iDestruct (node_in_bounds with "Hq") as "#Hb".
    iMod ("HT" with "Hb") as (x Hps Hv) "?". iModIntro. iExists x. rw Hps Hv lseg_snoc. iFrame.
  Qed.
  Definition subsume_lseg_step_inst := [instance subsume_lseg_step].
  Global Existing Instance subsume_lseg_step_inst | 5.

  Lemma subsume_lseg_ilist A M l ps v ps' T :
    (∃ qs, v ◁ᵥ qs @ ilist ∗ ∃ x, ⌜ps' x = ps ++ qs⌝ ∗ T x)
    ⊢ subsume (l ◁ₗ lseg ps v) M (λ x : A, l ◁ₗ (ps' x) @ ilist) T.
  Proof.
    iIntros "(%qs & Hv & %x & %Hps & ?) Hl !>". iExists x. rw Hps. iFrame.
    by iApply (lseg_close with "Hl").
  Qed.
  Definition subsume_lseg_ilist_inst := [instance subsume_lseg_ilist].
  Global Existing Instance subsume_lseg_ilist_inst | 5.

  Lemma simplify_hyp_lseg_nil l v M T :
    (l ◁ₗ value PtrOp v -∗ ‖M‖ T) ⊢ simplify_hyp (l ◁ₗ lseg [] v) M T.
  Proof. iIntros "HT Hl". by iApply "HT". Qed.
  Definition simplify_hyp_lseg_nil_inst := [instance simplify_hyp_lseg_nil with 0%N].
  Global Existing Instance simplify_hyp_lseg_nil_inst.

  (** Accessing the last node of a segment. *)
  Lemma find_lseg_last q T :
    (∃ l ps v, l ◁ₗ lseg ps v ∗ ⌜last ps = Some q⌝ ∗
      ∀ ps', ⌜ps = ps' ++ [q]⌝ -∗ l ◁ₗ lseg ps' (val_of_loc q) -∗
        T (Own, struct struct_list [value PtrOp v]))
    ⊢ find_in_context (FindLoc q) T.
  Proof.
    iIntros "(%l & %ps & %v & Hl & %Hlast & HT)". apply last_Some in Hlast as [ps' ->].
    rw lseg_snoc. iDestruct "Hl" as "[Hl Hq]". iExists (_, _) => /=. iFrame.
    by iApply ("HT" with "[//] Hl").
  Qed.
  Definition find_lseg_last_inst := [instance find_lseg_last with FICSyntactic].
  Global Existing Instance find_lseg_last_inst | 50.

  (** The same if the segment is still referenced by a local variable [a]. *)
  Lemma find_lseg_last_ptr q T :
    (∃ a l ps v, a ◁ₗ l @ &own (lseg ps v) ∗ ⌜last ps = Some q⌝ ∗
      ∀ ps', ⌜ps = ps' ++ [q]⌝ -∗ a ◁ₗ l @ &own (lseg ps' (val_of_loc q)) -∗
        T (Own, struct struct_list [value PtrOp v]))
    ⊢ find_in_context (FindLoc q) T.
  Proof.
    iIntros "(%a & %l & %ps & %v & Ha & %Hlast & HT)". apply last_Some in Hlast as [ps' ->].
    unfold frac_ptr; simpl_type. iDestruct "Ha" as "(% & Ha & Hl)".
    rw lseg_snoc. iDestruct "Hl" as "[Hl Hq]". iExists (_, _) => /=. iFrame.
    iApply ("HT" with "[//]"). rw /ty_own/=. by iFrame.
  Qed.
  Definition find_lseg_last_ptr_inst := [instance find_lseg_last_ptr with FICSyntactic].
  Global Existing Instance find_lseg_last_ptr_inst | 51.

  (** Accessing an arbitrary node of a list. *)
  Lemma find_ilist_elem q T :
    (∃ l ps, l ◁ₗ ps @ ilist ∗ ⌜q ∈ ps⌝ ∗
      ∀ ps1 ps2, ⌜ps = ps1 ++ q :: ps2⌝ -∗ ⌜q ∉ ps1⌝ -∗ ⌜q ∉ ps2⌝ -∗
        l ◁ₗ lseg ps1 (val_of_loc q) -∗ T (Own, struct struct_list [ps2 @ ilist]))
    ⊢ find_in_context (FindLoc q) T.
  Proof.
    iIntros "(%l & %ps & Hl & %Hin & HT)".
    apply list_elem_of_split_l in Hin as (ps1 & ps2 & -> & Hnin).
    iDestruct (lseg_open with "Hl") as "[Hl Hq]".
    iDestruct (node_not_in with "Hq") as %Hne. iExists (_, _) => /=. iFrame.
    iApply ("HT" with "[//] [//] [] Hl"). iPureIntro => Hx. by apply (Hne _ Hx).
  Qed.
  Definition find_ilist_elem_inst := [instance find_ilist_elem with FICSyntactic].
  Global Existing Instance find_ilist_elem_inst | 60.
End rules.

(** * Solver for the remaining side conditions about lists of locations *)
Ltac solve_list :=
  try lazymatch goal with
  | |- head ?ps = _ => by destruct ps
  | |- removelast _ = _ => by rw removelast_app
  | |- (_ ≤ _)%Z =>
      repeat match goal with
      | H : context [length (_ ++ _)] |- _ => rw length_app /= in H
      end; lia
  | H : last ?ps = Some ?q |- ?q ∈ ?ps => by apply last_Some_elem_of
  | H1 : last ?ps = Some ?q, H2 : ?ps = _ ++ ?q :: _, H3 : ?q ∉ _ |- ?ps ++ _ = _ =>
      rw H2 in H1; rw H2 (last_mid_nil _ _ _ H3 H1) -app_assoc //
  | H : list_rm ?y ?ps = _ |- insert_after _ _ (list_rm ?y ?ps) = _ => by rw H insert_after_mid
  | |- _ ∈ list_rm _ _ => apply elem_of_list_rm; naive_solver
  | |- list_rm ?x (?ps ++ ?l :: ?x :: ?qs) = _ =>
      change (list_rm x (ps ++ [l] ++ x :: qs) = ps ++ [l] ++ qs);
      rw !app_assoc; by apply list_rm_mid
  | |- list_rm _ (_ ++ _ :: _) = _ => by apply list_rm_mid
  | |- _ = list_rm ?x (?x :: ?ps) => symmetry; by apply (list_rm_mid x [] ps); [apply not_elem_of_nil|]
  | |- list_rm _ _ = _ => apply list_rm_not_in; set_solver
  | |- _ => set_solver
  end.
