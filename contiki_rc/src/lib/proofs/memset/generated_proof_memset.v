From refinedc.typing Require Import typing.
From contiki.lib.src.lib.memset Require Import generated_code.
From contiki.lib.src.lib.memset Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.memset Require Import memset_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/memset.c]. *)
Section proof_memset.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [memset]. *)
  Lemma type_memset  :
    ⊢ typed_function impl_memset (type_of_memset ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "memset" ([s ly]) => arg_s arg_c arg_n local_i local_p.
    prepare_parameters (s ly).
    split_blocks ((
      <[ "#1" :=
        ∃ i : nat,
        arg_c ◁ₗ ((0) @ (int (i32))) ∗
        arg_n ◁ₗ ((ly_size ly) @ (int (size_t))) ∗
        local_i ◁ₗ (i @ (int (size_t))) ∗
        local_p ◁ₗ (s @ (&own (place (s)))) ∗
        arg_s ◁ₗ (s @ (&own (array (u8) (replicate i (0 @ int u8) ++ replicate (ly_size ly - i)%nat (uninit u8))))) ∗
        ⌜i ≤ ly_size ly⌝ ∗
        ⌜s `has_layout_loc` ly⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "memset" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "memset" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_memset.
    all: print_sidecondition_goal "memset".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "memset".
  Qed.
End proof_memset.
