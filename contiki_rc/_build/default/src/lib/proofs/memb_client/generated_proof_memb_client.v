From refinedc.typing Require Import typing.
From contiki.lib.src.lib.memb_client Require Import generated_code.
From contiki.lib.src.lib.memb_client Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.memb Require Import memb_def.
From contiki.lib.src.lib.memb Require Import memb_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/memb_client.c]. *)
Section proof_memb_client.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [memb_client]. *)
  Lemma type_memb_client (global_memb_alloc global_memb_free : loc)  :
    global_memb_alloc ◁ᵥ global_memb_alloc @ function_ptr type_of_memb_alloc -∗
    global_memb_free ◁ᵥ global_memb_free @ function_ptr type_of_memb_free -∗
    typed_function (impl_memb_client global_memb_alloc global_memb_free) (type_of_memb_client ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "memb_client" ([[[m ly] mem] used]) => arg_m local_p.
    prepare_parameters (m ly mem used).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "memb_client" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_memb_client.
    all: print_sidecondition_goal "memb_client".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "memb_client".
  Qed.
End proof_memb_client.
