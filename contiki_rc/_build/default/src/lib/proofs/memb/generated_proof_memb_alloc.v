From refinedc.typing Require Import typing.
From contiki.lib.src.lib.memb Require Import generated_code.
From contiki.lib.src.lib.memb Require Import generated_spec.
From contiki.lib.src.lib.memset Require Import memset_def.
From contiki.lib.src.lib.memb Require Import memb_def.
From contiki.lib.src.lib.memb Require Import memb_extra.
Set Default Proof Using "Type".

(* Generated from [src/lib/memb.c]. *)
Section proof_memb_alloc.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Typing proof for [memb_alloc]. *)
  Lemma type_memb_alloc  :
    ⊢ typed_function impl_memb_alloc (type_of_memb_alloc ).
  Proof.
    Local Open Scope printing_sugar.
    start_function "memb_alloc" ([[[m ly] mem] used]) => arg_m local_i.
    prepare_parameters (m ly mem used).
    split_blocks ((
      <[ "#1" :=
        ∃ i : nat,
        arg_m ◁ₗ (m @ (&own (((ly, mem, used)) @ (memb)))) ∗
        local_i ◁ₗ (i @ (int (i32))) ∗
        ⌜i ≤ length used⌝ ∗
        ⌜take i used = replicate i true⌝
    ]> $
      ∅
    )%I : gmap label (iProp Σ)) (
      @nil Prop
    ).
    - repeat liRStep; liShow.
      all: print_typesystem_goal "memb_alloc" "#0".
    - repeat liRStep; liShow.
      all: print_typesystem_goal "memb_alloc" "#1".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions; normalize_and_simpl_goal; try solve_goal; unsolved_sidecond_hook.
    all: solve_memb.
    all: print_sidecondition_goal "memb_alloc".
    Unshelve. all: try done; try apply: inhabitant; print_remaining_shelved_goal "memb_alloc".
  Qed.
End proof_memb_alloc.
