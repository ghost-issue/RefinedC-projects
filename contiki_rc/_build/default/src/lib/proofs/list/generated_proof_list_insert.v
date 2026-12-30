From refinedc.typing Require Import typing.
From contiki.lib.src.lib.list Require Import generated_code.
From contiki.lib.src.lib.list Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.list Require Import list_def.
From contiki.lib.src.lib.list Require Import list_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/list.c]. *)
Section proof_list_insert.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [list_insert]. *)
  Lemma type_list_insert (global_list_push global_list_remove : loc)  :
    global_list_push ◁ᵥ global_list_push @ function_ptr type_of_list_push -∗
    global_list_remove ◁ᵥ global_list_remove @ function_ptr type_of_list_remove -∗
    typed_function (impl_list_insert global_list_push global_list_remove) (type_of_list_insert ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "list_insert" ([[[p ps] prev] item]) => arg_list arg_previtem arg_newitem.
    prepare_parameters (p ps prev item).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_insert" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_list.
    all: print_sidecondition_goal "list_insert".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "list_insert".
  Qed.
End proof_list_insert.
