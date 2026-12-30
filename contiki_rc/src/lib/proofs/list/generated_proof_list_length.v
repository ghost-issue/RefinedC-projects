From refinedc.typing Require Import typing.
From contiki.lib.src.lib.list Require Import generated_code.
From contiki.lib.src.lib.list Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.list Require Import list_def.
From contiki.lib.src.lib.list Require Import list_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/list.c]. *)
Section proof_list_length.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [list_length]. *)
  Lemma type_list_length  :
    ⊢ typed_function impl_list_length (type_of_list_length ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "list_length" ([p ps]) => arg_list local_l local_n.
    prepare_parameters (p ps).
    split_blocks ((
      <[ "#1" :=
        ∃ v : val,
        ∃ ps1 : list loc,
        ∃ ps2 : list loc,
        arg_list ◁ₗ (p @ (&own (lseg ps1 v))) ∗
        local_l ◁ₗ (at_value (v) (ps2 @ (ilist))) ∗
        local_n ◁ₗ ((length ps1) @ (int (i32))) ∗
        ⌜ps = ps1 ++ ps2⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_length" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_length" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_list.
    all: print_sidecondition_goal "list_length".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "list_length".
  Qed.
End proof_list_length.
