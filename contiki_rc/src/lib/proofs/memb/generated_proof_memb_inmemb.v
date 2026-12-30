From refinedc.typing Require Import typing.
From contiki.lib.src.lib.memb Require Import generated_code.
From contiki.lib.src.lib.memb Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.memb Require Import memb_def.
From contiki.lib.src.lib.memb Require Import memb_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/memb.c]. *)
Section proof_memb_inmemb.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [memb_inmemb]. *)
  Lemma type_memb_inmemb  :
    ⊢ typed_function impl_memb_inmemb (type_of_memb_inmemb ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "memb_inmemb" ([[[[m ly] mem] used] off]) => arg_m arg_ptr.
    prepare_parameters (m ly mem used off).
    split_blocks ((
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "memb_inmemb" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_memb.
    all: print_sidecondition_goal "memb_inmemb".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "memb_inmemb".
  Qed.
End proof_memb_inmemb.
