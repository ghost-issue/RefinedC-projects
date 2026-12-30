From refinedc.typing Require Import typing.
From contiki.lib.src.lib.list Require Import generated_code.
From contiki.lib.src.lib.list Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.list Require Import list_def.
From contiki.lib.src.lib.list Require Import list_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/list.c]. *)
Section proof_list_tail.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [list_tail]. *)
  Lemma type_list_tail  :
    ⊢ typed_function impl_list_tail (type_of_list_tail ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "list_tail" ([p ps]) => arg_list local_l.
    prepare_parameters (p ps).
    split_blocks ((
      <[ "#2" :=
        ∃ q : loc,
        ∃ ps1 : list loc,
        ∃ ps2 : list loc,
        arg_list ◁ₗ (p @ (&own (lseg ps1 q))) ∗
        local_l ◁ₗ (q @ (&own (struct (struct_list) [@{type} ps2 @ (ilist) ]))) ∗
        ⌜ps = ps1 ++ q :: ps2⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_tail" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "list_tail" "#2".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_list.
    all: print_sidecondition_goal "list_tail".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "list_tail".
  Qed.
End proof_list_tail.
