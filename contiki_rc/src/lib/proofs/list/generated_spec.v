From refinedc.typing Require Import typing.
From contiki.lib.src.lib.list Require Import generated_code.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.list Require Import list_def.
Set Default Proof Using "Type".

(* Generated from [src/lib/list.c]. *)
Section spec.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Definition of type [ilist]. *)
  Definition ilist_rec : ((list loc) → type) → ((list loc) → type) := (λ self ps,
    ((maybe2 cons ps) @ (optionalO (λ patt__,
      let p := patt__.1 in
      let ps := patt__.2 in
      p @ (&own (
        struct struct_list [@{type}
          (self (ps))
        ]
      ))
    ) (null)))
  )%I.
  Global Typeclasses Opaque ilist_rec.

  Global Instance ilist_rec_le : TypeMono ilist_rec.
  Proof. solve_type_proper. Qed.

  Definition ilist : rtype ((list loc)) := {|
    rty r__ := ilist_rec (type_fixpoint ilist_rec) r__
  |}.

  Lemma ilist_unfold (ps : (list loc)):
    (ps @ ilist)%I ≡@{type} (
      ((maybe2 cons ps) @ (optionalO (λ patt__,
        let p := patt__.1 in
        let ps := patt__.2 in
        p @ (&own (
          struct struct_list [@{type}
            (ps @ ilist)
          ]
        ))
      ) (null)))
    )%I.
  Proof. apply: (type_fixpoint_unfold2 ilist_rec). Qed.

  Definition ilist_simplify_hyp_place_inst_generated patt__ :=
    [instance simplify_hyp_place_eq _ _ (ilist_unfold patt__) with 100%N].
  Global Existing Instance ilist_simplify_hyp_place_inst_generated.
  Definition ilist_simplify_goal_place_inst_generated patt__ :=
    [instance simplify_goal_place_eq _ _ (ilist_unfold patt__) with 100%N].
  Global Existing Instance ilist_simplify_goal_place_inst_generated.

  Definition ilist_simplify_hyp_val_inst_generated patt__ :=
    [instance simplify_hyp_val_eq _ _ (ilist_unfold patt__) with 100%N].
  Global Existing Instance ilist_simplify_hyp_val_inst_generated.
  Definition ilist_simplify_goal_val_inst_generated patt__ :=
    [instance simplify_goal_val_eq _ _ (ilist_unfold patt__) with 100%N].
  Global Existing Instance ilist_simplify_goal_val_inst_generated.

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

  (* Specifications for function [list_init]. *)
  Definition type_of_list_init  :=
    fn(∀ p : loc; (p @ (&own (uninit (void*)))); True)
      → ∃ () : (), (void); (p ◁ₗ (([]) @ (ilist))).

  (* Specifications for function [list_head]. *)
  Definition type_of_list_head  :=
    fn(∀ (p, ps) : loc * (list loc); (p @ (&own (ps @ (ilist)))); True)
      → ∃ () : (), ((head ps) @ (optionalO (λ q,   q @ (&own (node_ref))
      ) null)); (p ◁ₗ (ps @ (ilist))).

  (* Specifications for function [list_tail]. *)
  Definition type_of_list_tail  :=
    fn(∀ (p, ps) : loc * (list loc); (p @ (&own (ps @ (ilist)))); True)
      → ∃ () : (), ((last ps) @ (optionalO (λ q,   q @ (&own (node_ref))
      ) null)); (p ◁ₗ (ps @ (ilist))).

  (* Specifications for function [list_pop]. *)
  Definition type_of_list_pop  :=
    fn(∀ (p, ps) : loc * (list loc); (p @ (&own (ps @ (ilist)))); True)
      → ∃ () : (), ((head ps) @ (optionalO (λ q,
        q @ (&own (uninit (struct_list)))
      ) null)); (p ◁ₗ ((tail ps) @ (ilist))).

  (* Specifications for function [list_push]. *)
  Definition type_of_list_push  :=
    fn(∀ (p, ps, item) : loc * (list loc) * loc; (p @ (&own (ps @ (ilist)))), (item @ (&own (node_item ps item))); True)
      → ∃ () : (), (void); (p ◁ₗ ((item :: list_rm item ps) @ (ilist))).

  (* Specifications for function [list_chop]. *)
  Definition type_of_list_chop  :=
    fn(∀ (p, ps) : loc * (list loc); (p @ (&own (ps @ (ilist)))); True)
      → ∃ () : (), ((last ps) @ (optionalO (λ q,
        q @ (&own (uninit (struct_list)))
      ) null)); (p ◁ₗ ((removelast ps) @ (ilist))).

  (* Specifications for function [list_add]. *)
  Definition type_of_list_add  :=
    fn(∀ (p, ps, item) : loc * (list loc) * loc; (p @ (&own (ps @ (ilist)))), (item @ (&own (node_item ps item))); True)
      → ∃ () : (), (void); (p ◁ₗ ((list_rm item ps ++ [item]) @ (ilist))).

  (* Specifications for function [list_remove]. *)
  Definition type_of_list_remove  :=
    fn(∀ (p, ps, item) : loc * (list loc) * loc; (p @ (&own (ps @ (ilist)))), (item @ (&own (node_item ps item))); True)
      → ∃ () : (), (void); (item ◁ₗ (uninit (struct_list))) ∗ (p ◁ₗ ((list_rm item ps) @ (ilist))).

  (* Specifications for function [list_length]. *)
  Definition type_of_list_length  :=
    fn(∀ (p, ps) : loc * (list loc); (p @ (&own (ps @ (ilist)))); ⌜length ps ≤ max_int i32⌝)
      → ∃ () : (), ((length ps) @ (int (i32))); (p ◁ₗ (ps @ (ilist))).

  (* Specifications for function [list_copy]. *)
  Definition type_of_list_copy  :=
    fn(∀ (d, p, ps) : loc * loc * (list loc); (d @ (&own (uninit (void*)))), (p @ (&own (ps @ (ilist)))); True)
      → ∃ () : (), (void); (d ◁ₗ ((head ps) @ (optionalO (λ q,
        q @ (&own (node_ref)) ) null))) ∗ (p ◁ₗ (ps @ (ilist))).

  (* Specifications for function [list_insert]. *)
  Definition type_of_list_insert  :=
    fn(∀ (p, ps, prev, item) : loc * (list loc) * (option loc) * loc; (p @ (&own (ps @ (ilist)))), (prev @ (optionalO (λ q,
        q @ (&own (node_ref))
      ) null)), (item @ (&own (node_item ps item))); ⌜∀ q, prev = Some q → q ∈ ps ∧ q ≠ item⌝)
      → ∃ () : (), (void); (p ◁ₗ ((list_insert_spec prev item ps) @ (ilist))).

  (* Specifications for function [list_item_next]. *)
  Definition type_of_list_item_next  :=
    fn(∀ (v, ps) : val * (list loc); (at_value (v) (ps @ (ilist))); True)
      → ∃ () : (), ((head (tail ps)) @ (optionalO (λ q,
        q @ (&own (node_ref)) ) null)); (v ◁ᵥ (ps @ (ilist))).

  (* Specifications for function [list_contains]. *)
  Definition type_of_list_contains  :=
    fn(∀ (p, ps, item) : loc * (list loc) * loc; (p @ (&own (ps @ (ilist)))), (item @ (&own (node_item ps item))); True)
      → ∃ () : (), ((bool_decide (item ∈ ps)) @ (builtin_boolean)); (p ◁ₗ (ps @ (ilist))) ∗ (item ◁ₗ (node_item ps item)).
End spec.

Global Typeclasses Opaque ilist_rec.
Global Typeclasses Opaque ilist.
