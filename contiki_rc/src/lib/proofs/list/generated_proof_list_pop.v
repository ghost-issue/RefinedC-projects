From refinedc.typing Require Import typing.
From contiki.lib.src.lib.list Require Import generated_code.
From contiki.lib.src.lib.list Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.list Require Import list_def.
From contiki.lib.src.lib.list Require Import list_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/list.c]. *)
Section proof_list_pop.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [list_pop]. *)
  Lemma type_list_pop  :
    ⊢ typed_function impl_list_pop (type_of_list_pop ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "list_pop" ([p ps]) => arg_list local_l.
    prepare_parameters (p ps).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_pop" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: print_sidecondition_goal "list_pop".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "list_pop".
  Qed.
End proof_list_pop.
