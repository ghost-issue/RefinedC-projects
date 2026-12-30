From refinedc.typing Require Import typing.
From contiki.lib.src.lib.list Require Import generated_code.
From contiki.lib.src.lib.list Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.list Require Import list_def.
From contiki.lib.src.lib.list Require Import list_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/list.c]. *)
Section proof_list_item_next.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [list_item_next]. *)
  Lemma type_list_item_next  :
    ⊢ typed_function impl_list_item_next (type_of_list_item_next ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "list_item_next" ([v ps]) => arg_item.
    prepare_parameters (v ps).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_item_next" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_list.
    all: print_sidecondition_goal "list_item_next".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "list_item_next".
  Qed.
End proof_list_item_next.
