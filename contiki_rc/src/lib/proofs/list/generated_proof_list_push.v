From refinedc.typing Require Import typing.
From contiki.lib.src.lib.list Require Import generated_code.
From contiki.lib.src.lib.list Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.list Require Import list_def.
From contiki.lib.src.lib.list Require Import list_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/list.c]. *)
Section proof_list_push.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [list_push]. *)
  Lemma type_list_push (global_list_remove : loc)  :
    global_list_remove ◁ᵥ global_list_remove @ function_ptr type_of_list_remove -∗
    typed_function (impl_list_push global_list_remove) (type_of_list_push ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "list_push" ([[p ps] item]) => arg_list arg_item.
    prepare_parameters (p ps item).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_push" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: print_sidecondition_goal "list_push".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "list_push".
  Qed.
End proof_list_push.
