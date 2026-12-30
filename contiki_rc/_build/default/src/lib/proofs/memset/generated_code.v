From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [src/lib/memset.c]. *)
Section code.
  Definition file_0 : string := "src/lib/memset.c".
  Definition loc_2 : location_info := LocationInfo file_0 79 2 79 23.
  Definition loc_3 : location_info := LocationInfo file_0 80 2 80 11.
  Definition loc_4 : location_info := LocationInfo file_0 86 2 88 3.
  Definition loc_5 : location_info := LocationInfo file_0 86 6 86 11.
  Definition loc_6 : location_info := LocationInfo file_0 86 2 88 3.
  Definition loc_7 : location_info := LocationInfo file_0 89 2 89 11.
  Definition loc_8 : location_info := LocationInfo file_0 89 9 89 10.
  Definition loc_9 : location_info := LocationInfo file_0 89 9 89 10.
  Definition loc_10 : location_info := LocationInfo file_0 86 25 88 3.
  Definition loc_11 : location_info := LocationInfo file_0 87 4 87 28.
  Definition loc_12 : location_info := LocationInfo file_0 86 2 88 3.
  Definition loc_13 : location_info := LocationInfo file_0 86 20 86 23.
  Definition loc_14 : location_info := LocationInfo file_0 86 22 86 23.
  Definition loc_15 : location_info := LocationInfo file_0 86 20 86 23.
  Definition loc_16 : location_info := LocationInfo file_0 86 20 86 23.
  Definition loc_17 : location_info := LocationInfo file_0 86 22 86 23.
  Definition loc_19 : location_info := LocationInfo file_0 87 4 87 8.
  Definition loc_20 : location_info := LocationInfo file_0 87 4 87 8.
  Definition loc_21 : location_info := LocationInfo file_0 87 4 87 5.
  Definition loc_22 : location_info := LocationInfo file_0 87 4 87 5.
  Definition loc_23 : location_info := LocationInfo file_0 87 6 87 7.
  Definition loc_24 : location_info := LocationInfo file_0 87 6 87 7.
  Definition loc_25 : location_info := LocationInfo file_0 87 11 87 27.
  Definition loc_26 : location_info := LocationInfo file_0 87 26 87 27.
  Definition loc_27 : location_info := LocationInfo file_0 87 26 87 27.
  Definition loc_28 : location_info := LocationInfo file_0 86 13 86 18.
  Definition loc_29 : location_info := LocationInfo file_0 86 13 86 14.
  Definition loc_30 : location_info := LocationInfo file_0 86 13 86 14.
  Definition loc_31 : location_info := LocationInfo file_0 86 17 86 18.
  Definition loc_32 : location_info := LocationInfo file_0 86 17 86 18.
  Definition loc_33 : location_info := LocationInfo file_0 86 6 86 7.
  Definition loc_34 : location_info := LocationInfo file_0 86 10 86 11.
  Definition loc_35 : location_info := LocationInfo file_0 79 21 79 22.
  Definition loc_36 : location_info := LocationInfo file_0 79 21 79 22.

  (* Definition of function [memset]. *)
  Definition impl_memset : function := {|
    f_args := [
      ("s", void*);
      ("c", it_layout i32);
      ("n", it_layout size_t)
    ];
    f_local_vars := [
      ("i", it_layout size_t);
      ("p", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "p" <-{ PtrOp }
          LocInfoE loc_35 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_35 (use{PtrOp} (LocInfoE loc_36 ("s"))))) ;
        locinfo: loc_5 ;
        LocInfoE loc_33 ("i") <-{ IntOp size_t }
          LocInfoE loc_34 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_34 (i2v 0 i32))) ;
        locinfo: loc_6 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_28 ;
        if{IntOp i32, None}: LocInfoE loc_28 ((LocInfoE loc_29 (use{IntOp size_t} (LocInfoE loc_30 ("i")))) <{IntOp size_t, IntOp size_t, i32} (LocInfoE loc_31 (use{IntOp size_t} (LocInfoE loc_32 ("n")))))
        then
        locinfo: loc_11 ;
          Goto "#2"
        else
        locinfo: loc_7 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_11 ;
        LocInfoE loc_20 ((LocInfoE loc_21 (!{PtrOp} (LocInfoE loc_22 ("p")))) at_offset{it_layout u8, PtrOp, IntOp size_t} (LocInfoE loc_23 (use{IntOp size_t} (LocInfoE loc_24 ("i"))))) <-{ IntOp u8 }
          LocInfoE loc_25 (UnOp (CastOp $ IntOp u8) (IntOp i32) (LocInfoE loc_26 (use{IntOp i32} (LocInfoE loc_27 ("c"))))) ;
        locinfo: loc_12 ;
        Goto "__cerb_continue0"
      ]> $
      <[ "#3" :=
        locinfo: loc_7 ;
        Return (LocInfoE loc_8 (use{PtrOp} (LocInfoE loc_9 ("s"))))
      ]> $
      <[ "__cerb_continue0" :=
        locinfo: loc_13 ;
        LocInfoE loc_14 ("i") <-{ IntOp size_t }
          LocInfoE loc_15 ((LocInfoE loc_16 (use{IntOp size_t} (LocInfoE loc_17 ("i")))) +{IntOp size_t, IntOp size_t} (UnOp (CastOp $ IntOp size_t) (IntOp i32) (i2v 1 i32))) ;
        locinfo: loc_6 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.
End code.
