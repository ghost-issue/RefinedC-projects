From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [src/lib/memb_client.c]. *)
Section code.
  Definition file_0 : string := "src/lib/memb_client.c".
  Definition loc_2 : location_info := LocationInfo file_0 307 2 307 26.
  Definition loc_3 : location_info := LocationInfo file_0 309 2 311 3.
  Definition loc_4 : location_info := LocationInfo file_0 312 2 312 31.
  Definition loc_5 : location_info := LocationInfo file_0 313 2 313 32.
  Definition loc_6 : location_info := LocationInfo file_0 313 9 313 30.
  Definition loc_7 : location_info := LocationInfo file_0 313 9 313 24.
  Definition loc_8 : location_info := LocationInfo file_0 313 9 313 18.
  Definition loc_9 : location_info := LocationInfo file_0 313 9 313 18.
  Definition loc_10 : location_info := LocationInfo file_0 313 19 313 20.
  Definition loc_11 : location_info := LocationInfo file_0 313 19 313 20.
  Definition loc_12 : location_info := LocationInfo file_0 313 22 313 23.
  Definition loc_13 : location_info := LocationInfo file_0 313 22 313 23.
  Definition loc_14 : location_info := LocationInfo file_0 313 28 313 30.
  Definition loc_15 : location_info := LocationInfo file_0 313 29 313 30.
  Definition loc_16 : location_info := LocationInfo file_0 312 9 312 29.
  Definition loc_17 : location_info := LocationInfo file_0 312 9 312 24.
  Definition loc_18 : location_info := LocationInfo file_0 312 9 312 18.
  Definition loc_19 : location_info := LocationInfo file_0 312 9 312 18.
  Definition loc_20 : location_info := LocationInfo file_0 312 19 312 20.
  Definition loc_21 : location_info := LocationInfo file_0 312 19 312 20.
  Definition loc_22 : location_info := LocationInfo file_0 312 22 312 23.
  Definition loc_23 : location_info := LocationInfo file_0 312 22 312 23.
  Definition loc_24 : location_info := LocationInfo file_0 312 28 312 29.
  Definition loc_25 : location_info := LocationInfo file_0 309 26 311 3.
  Definition loc_26 : location_info := LocationInfo file_0 310 4 310 11.
  Definition loc_28 : location_info := LocationInfo file_0 309 2 311 3.
  Definition loc_29 : location_info := LocationInfo file_0 309 5 309 24.
  Definition loc_30 : location_info := LocationInfo file_0 309 5 309 6.
  Definition loc_31 : location_info := LocationInfo file_0 309 5 309 6.
  Definition loc_32 : location_info := LocationInfo file_0 309 10 309 24.
  Definition loc_33 : location_info := LocationInfo file_0 307 12 307 25.
  Definition loc_34 : location_info := LocationInfo file_0 307 12 307 22.
  Definition loc_35 : location_info := LocationInfo file_0 307 12 307 22.
  Definition loc_36 : location_info := LocationInfo file_0 307 23 307 24.
  Definition loc_37 : location_info := LocationInfo file_0 307 23 307 24.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [memb]. *)
  Program Definition struct_memb := {|
    sl_members := [
      (Some "size", it_layout u16);
      (Some "num", it_layout u16);
      (None, Layout 4%nat 0%nat);
      (Some "used", void*);
      (Some "mem", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of function [memb_client]. *)
  Definition impl_memb_client (global_memb_alloc global_memb_free : loc): function := {|
    f_args := [
      ("m", void*)
    ];
    f_local_vars := [
      ("p", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "p" <-{ PtrOp }
          LocInfoE loc_33 (Call (LocInfoE loc_35 (global_memb_alloc)) [@{expr} LocInfoE loc_36 (use{PtrOp} (LocInfoE loc_37 ("m"))) ]) ;
        locinfo: loc_29 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_29 ((LocInfoE loc_30 (use{PtrOp} (LocInfoE loc_31 ("p")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_32 (NULL)))
        then
        locinfo: loc_26 ;
          Goto "#2"
        else
        locinfo: loc_4 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_4 ;
        assert{IntOp i32}: (LocInfoE loc_16 ((LocInfoE loc_17 (Call (LocInfoE loc_19 (global_memb_free)) [@{expr} LocInfoE loc_20 (use{PtrOp} (LocInfoE loc_21 ("m"))) ;
        LocInfoE loc_22 (use{PtrOp} (LocInfoE loc_23 ("p"))) ])) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_24 (i2v 0 i32)))) ;
        locinfo: loc_5 ;
        assert{IntOp i32}: (LocInfoE loc_6 ((LocInfoE loc_7 (Call (LocInfoE loc_9 (global_memb_free)) [@{expr} LocInfoE loc_10 (use{PtrOp} (LocInfoE loc_11 ("m"))) ;
        LocInfoE loc_12 (use{PtrOp} (LocInfoE loc_13 ("p"))) ])) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_14 (UnOp NegOp (IntOp i32) (LocInfoE loc_15 (i2v 1 i32)))))) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_26 ;
        Return (VOID)
      ]> $
      <[ "#3" :=
        locinfo: loc_4 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.
End code.
