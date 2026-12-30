From refinedc.typing Require Import typing.
From contiki.lib.src.lib.memset Require Import generated_code.
From contiki.lib.src.lib.memset Require Import memset_def.
Set Default Proof Using "Type".

(* Generated from [src/lib/memset.c]. *)
Section spec.
  Context `{!typeG Σ} `{!globalG Σ}.

  (* Function [memcpy] has been skipped. *)

  (* Function [memmove] has been skipped. *)

  (* Function [strcpy] has been skipped. *)

  (* Function [strncpy] has been skipped. *)

  (* Function [strcat] has been skipped. *)

  (* Function [strncat] has been skipped. *)

  (* Function [memcmp] has been skipped. *)

  (* Function [strcmp] has been skipped. *)

  (* Function [strcoll] has been skipped. *)

  (* Function [strncmp] has been skipped. *)

  (* Function [strxfrm] has been skipped. *)

  (* Function [memchr] has been skipped. *)

  (* Function [strchr] has been skipped. *)

  (* Function [strcspn] has been skipped. *)

  (* Function [strpbrk] has been skipped. *)

  (* Function [strrchr] has been skipped. *)

  (* Function [strspn] has been skipped. *)

  (* Function [strstr] has been skipped. *)

  (* Function [strtok] has been skipped. *)

  (* Specifications for function [memset]. *)
  Definition type_of_memset  :=
    fn(∀ (s, ly) : loc * layout; (s @ (&own (uninit (ly)))), ((0) @ (int (i32))), ((ly_size ly) @ (int (size_t))); True)
      → ∃ () : (), (s @ (&own (place (s)))); (s ◁ₗ (zero_bytes (ly))).

  (* Function [strerror] has been skipped. *)

  (* Function [strlen] has been skipped. *)

  (* Function [strdup] has been skipped. *)

  (* Function [strchrnul] has been skipped. *)
End spec.
