From refinedc.typing Require Import typing.
From contiki.lib.src.lib.list Require Import generated_code.
From contiki.lib.src.lib.list Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.list Require Import list_def.
From contiki.lib.src.lib.list Require Import list_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/list.c]. *)
Section proof_list_remove.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [list_remove]. *)
  Lemma type_list_remove  :
    ⊢ typed_function impl_list_remove (type_of_list_remove ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "list_remove" ([[p ps] item]) => arg_list arg_item local_r local_l.
    prepare_parameters (p ps item).
    split_blocks ((
      <[ "#2" :=
        ∃ v : val,
        ∃ ps1 : list loc,
        ∃ ps2 : list loc,
        arg_item ◁ₗ (item @ (&own (node_item ps item))) ∗
        arg_list ◁ₗ (p @ (&own (lseg ps1 v))) ∗
        local_l ◁ₗ (at_value (v) (ps2 @ (ilist))) ∗
        local_r ◁ₗ ((last ps1) @ (optionalO (λ q,
          q @ (&own (node_ref))
        ) null)) ∗
        ⌜ps = ps1 ++ ps2⌝ ∗
        ⌜item ∉ ps1⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_remove" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_remove" "#2".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_list.
    all: print_sidecondition_goal "list_remove".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "list_remove".
  Qed.
End proof_list_remove.
