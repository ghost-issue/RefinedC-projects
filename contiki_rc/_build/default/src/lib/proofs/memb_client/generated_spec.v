From refinedc.typing Require Import typing.
From contiki.lib.src.lib.memb_client Require Import generated_code.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.memb Require Import memb_def.
Set Default Proof Using "Type".

(* Generated from [src/lib/memb_client.c]. *)
Section spec.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Definition of type [memb]. *)
  Definition memb_rec : (layout * loc * (list bool) → type) → (layout * loc * (list bool) → type) := (λ self patt__,
    let ly := patt__.1.1 in
    let mem := patt__.1.2 in
    let used := patt__.2 in
    constrained (struct struct_memb [@{type}
      ((ly_size ly) @ (int (u16))) ;
      ((length used) @ (int (u16))) ;
      (&own (array (bool_layout) (used `at_type` builtin_boolean))) ;
      (mem @ (&own (memb_blocks (ly) (used))))
    ]) (
      ⌜0 < ly_size ly⌝ ∗
      ⌜ly_size ly * length used ≤ max_int i32⌝ ∗
      (loc_in_bounds mem (ly_size ly * length used)) ∗
      (alloc_global mem)
    )
  )%I.
  Global Typeclasses Opaque memb_rec.

  Global Instance memb_rec_le : TypeMono memb_rec.
  Proof. solve_type_proper. Qed.

  Definition memb : rtype (layout * loc * (list bool)) := {|
    rty r__ := memb_rec (type_fixpoint memb_rec) r__
  |}.

  Lemma memb_unfold (patt__ : layout * loc * (list bool)):
    (patt__ @ memb)%I ≡@{type} (
      let ly := patt__.1.1 in
      let mem := patt__.1.2 in
      let used := patt__.2 in
      constrained (struct struct_memb [@{type}
        ((ly_size ly) @ (int (u16))) ;
        ((length used) @ (int (u16))) ;
        (&own (array (bool_layout) (used `at_type` builtin_boolean))) ;
        (mem @ (&own (memb_blocks (ly) (used))))
      ]) (
        ⌜0 < ly_size ly⌝ ∗
        ⌜ly_size ly * length used ≤ max_int i32⌝ ∗
        (loc_in_bounds mem (ly_size ly * length used)) ∗
        (alloc_global mem)
      )
    )%I.
  Proof. apply: (type_fixpoint_unfold2 memb_rec). Qed.

  Definition memb_simplify_hyp_place_inst_generated patt__ :=
    [instance simplify_hyp_place_eq _ _ (memb_unfold patt__) with 100%N].
  Global Existing Instance memb_simplify_hyp_place_inst_generated.
  Definition memb_simplify_goal_place_inst_generated patt__ :=
    [instance simplify_goal_place_eq _ _ (memb_unfold patt__) with 100%N].
  Global Existing Instance memb_simplify_goal_place_inst_generated.

  Definition memb_simplify_hyp_val_inst_generated patt__ :=
    [instance simplify_hyp_val_eq _ _ (memb_unfold patt__) with 100%N].
  Global Existing Instance memb_simplify_hyp_val_inst_generated.
  Definition memb_simplify_goal_val_inst_generated patt__ :=
    [instance simplify_goal_val_eq _ _ (memb_unfold patt__) with 100%N].
  Global Existing Instance memb_simplify_goal_val_inst_generated.

  (* Function [memcpy] has been skipped. *)

  (* Function [memmove] has been skipped. *)

  (* Function [strcpy] has been skipped. *)

  (* Function [strncpy] has been skipped. *)

  (* Function [strcat] has been skipped. *)

  (* Function [strncat] has been skipped. *)

  (* Function [memcmp] has been skipped. *)

  (* Function [strcmp] has been skipped. *)

  (* Function [strcoll] has been skipped. *)

  (* Function [strncmp] has been skipped. *)

  (* Function [strxfrm] has been skipped. *)

  (* Function [memchr] has been skipped. *)

  (* Function [strchr] has been skipped. *)

  (* Function [strcspn] has been skipped. *)

  (* Function [strpbrk] has been skipped. *)

  (* Function [strrchr] has been skipped. *)

  (* Function [strspn] has been skipped. *)

  (* Function [strstr] has been skipped. *)

  (* Function [strtok] has been skipped. *)

  (* Specifications for function [memset]. *)
  Definition type_of_memset  :=
    fn(∀ (s, ly) : loc * layout; (s @ (&own (uninit (ly)))), ((0) @ (int (i32))), ((ly_size ly) @ (int (size_t))); True)
      → ∃ () : (), (s @ (&own (place (s)))); (s ◁ₗ (zero_bytes (ly))).

  (* Function [strerror] has been skipped. *)

  (* Function [strlen] has been skipped. *)

  (* Function [strdup] has been skipped. *)

  (* Function [strchrnul] has been skipped. *)

  (* Specifications for function [memb_init]. *)
  Definition type_of_memb_init  :=
    fn(∀ (m, ly, mem, num) : loc * layout * loc * nat; (m @ (&own (struct (struct_memb) [@{type} (ly_size ly) @ (int (u16)) ; num @ (int (u16)) ; &own (uninit (mk_array_layout bool_layout num)) ; mem @ (&own (uninit (mk_array_layout ly num))) ]))); ⌜0 < ly_size ly⌝ ∗ ⌜layout_wf ly⌝ ∗ ⌜ly_size ly * num ≤ max_int i32⌝ ∗ (alloc_global mem))
      → ∃ () : (), (void); (m ◁ₗ (((ly, mem, replicate num false)) @ (memb))).

  (* Specifications for function [memb_alloc]. *)
  Definition type_of_memb_alloc  :=
    fn(∀ (m, ly, mem, used) : loc * layout * loc * (list bool); (m @ (&own (((ly, mem, used)) @ (memb)))); True)
      → ∃ o : (option nat), (o @ (optionalO (λ i : nat,
        (mem offset{ly}ₗ i) @ (&own (uninit (ly)))
      ) null)); ⌜o = first_free used⌝ ∗ (m ◁ₗ (((ly, mem, alloc_block o used)) @ (memb))).

  (* Specifications for function [memb_free]. *)
  Definition type_of_memb_free  :=
    fn(∀ (m, ly, mem, used, p, a) : loc * layout * loc * (list bool) * loc * free_arg; (m @ (&own (((ly, mem, used)) @ (memb)))), (p @ (&own (memb_ptr ly mem (length used) a))); ⌜free_arg_ok a used⌝)
      → ∃ () : (), ((free_ret a) @ (int (i32))); (m ◁ₗ (((ly, mem, free_block a used)) @ (memb))).

  (* Specifications for function [memb_inmemb]. *)
  Definition type_of_memb_inmemb  :=
    fn(∀ (m, ly, mem, used, off) : loc * layout * loc * (list bool) * Z; (m @ (&own (((ly, mem, used)) @ (memb)))), ((mem +ₗ off) @ (&own (place (mem +ₗ off)))); (loc_in_bounds (mem +ₗ off) 0))
      → ∃ () : (), ((bool_decide (0 ≤ off < ly_size ly * length used)) @ (boolean (i32))); (m ◁ₗ (((ly, mem, used)) @ (memb))).

  (* Specifications for function [memb_numfree]. *)
  Definition type_of_memb_numfree  :=
    fn(∀ (m, ly, mem, used) : loc * layout * loc * (list bool); (m @ (&own (((ly, mem, used)) @ (memb)))); True)
      → ∃ () : (), ((count_free used) @ (int (size_t))); (m ◁ₗ (((ly, mem, used)) @ (memb))).

  (* Specifications for function [memb_client]. *)
  Definition type_of_memb_client  :=
    fn(∀ (m, ly, mem, used) : loc * layout * loc * (list bool); (m @ (&own (((ly, mem, used)) @ (memb)))); True)
      → ∃ () : (), (void); (m ◁ₗ (((ly, mem, used)) @ (memb))).
End spec.

Global Typeclasses Opaque memb_rec.
Global Typeclasses Opaque memb.
