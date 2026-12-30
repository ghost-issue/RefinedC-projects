From refinedc.typing Require Import typing.
Set Default Proof Using "Type".

(** A byte with value 0 (its provenance does not matter). *)
Definition is_zero_byte (b : mbyte) : Prop := ∃ p, b = MByte byte0 p.

(** Memory of layout [ly] that is filled with zero bytes. *)
Abbreviation zero_bytes := (bytewise is_zero_byte).
