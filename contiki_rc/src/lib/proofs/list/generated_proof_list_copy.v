From refinedc.typing Require Import typing.
From contiki.lib.src.lib.list Require Import generated_code.
From contiki.lib.src.lib.list Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.list Require Import list_def.
From contiki.lib.src.lib.list Require Import list_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/list.c]. *)
Section proof_list_copy.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [list_copy]. *)
  Lemma type_list_copy  :
    ⊢ typed_function impl_list_copy (type_of_list_copy ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "list_copy" ([[d p] ps]) => arg_dest arg_src.
    prepare_parameters (d p ps).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_copy" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_list.
    all: print_sidecondition_goal "list_copy".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "list_copy".
  Qed.
End proof_list_copy.
