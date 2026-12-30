From refinedc.typing Require Import typing.
From contiki.lib.src.lib.memb Require Import generated_code.
From contiki.lib.src.lib.memb Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.memb Require Import memb_def.
From contiki.lib.src.lib.memb Require Import memb_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/memb.c]. *)
Section proof_memb_init.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [memb_init]. *)
  Lemma type_memb_init (global_memset : loc)  :
    global_memset ◁ᵥ global_memset @ function_ptr type_of_memset -∗
    typed_function (impl_memb_init global_memset) (type_of_memb_init ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "memb_init" ([[[m ly] mem] num]) => arg_m.
    prepare_parameters (m ly mem num).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "memb_init" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_memb.
    all: print_sidecondition_goal "memb_init".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "memb_init".
  Qed.
End proof_memb_init.
