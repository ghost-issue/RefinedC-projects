From refinedc.typing Require Import typing.
From contiki.lib.src.lib.memb Require Import generated_code.
From contiki.lib.src.lib.memb Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.memb Require Import memb_def.
From contiki.lib.src.lib.memb Require Import memb_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/memb.c]. *)
Section proof_memb_free.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [memb_free]. *)
  Lemma type_memb_free  :
    ⊢ typed_function impl_memb_free (type_of_memb_free ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "memb_free" ([[[[[m ly] mem] used] p] a]) => arg_m arg_ptr local_i local_ptr2.
    prepare_parameters (m ly mem used p a).
    split_blocks ((
      <[ "#1" :=
        ∃ i : nat,
        arg_m ◁ₗ (m @ (&own (((ly, mem, used)) @ (memb)))) ∗
        arg_ptr ◁ₗ (p @ (&own (memb_ptr ly mem (length used) a))) ∗
        local_i ◁ₗ (i @ (int (i32))) ∗
        local_ptr2 ◁ₗ ((mem offset{ly}ₗ i) @ (&own (memb_cursor ly mem (length used) i))) ∗
        ⌜i ≤ length used⌝ ∗
        ⌜∀ j, (j < i)%nat → a ≠ AllocatedBlock j ∧ a ≠ FreeBlock j⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "memb_free" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "memb_free" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_memb.
    all: print_sidecondition_goal "memb_free".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "memb_free".
  Qed.
End proof_memb_free.
