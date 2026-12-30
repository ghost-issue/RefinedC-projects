From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [src/lib/memb.c]. *)
Section code.
  Definition file_0 : string := "src/lib/memb.c".
  Definition loc_2 : location_info := LocationInfo file_0 342 2 342 29.
  Definition loc_3 : location_info := LocationInfo file_0 343 2 343 38.
  Definition loc_4 : location_info := LocationInfo file_0 343 2 343 8.
  Definition loc_5 : location_info := LocationInfo file_0 343 2 343 8.
  Definition loc_6 : location_info := LocationInfo file_0 343 9 343 15.
  Definition loc_7 : location_info := LocationInfo file_0 343 9 343 15.
  Definition loc_8 : location_info := LocationInfo file_0 343 9 343 10.
  Definition loc_9 : location_info := LocationInfo file_0 343 9 343 10.
  Definition loc_10 : location_info := LocationInfo file_0 343 17 343 18.
  Definition loc_11 : location_info := LocationInfo file_0 343 20 343 36.
  Definition loc_12 : location_info := LocationInfo file_0 343 20 343 27.
  Definition loc_13 : location_info := LocationInfo file_0 343 20 343 27.
  Definition loc_14 : location_info := LocationInfo file_0 343 20 343 21.
  Definition loc_15 : location_info := LocationInfo file_0 343 20 343 21.
  Definition loc_16 : location_info := LocationInfo file_0 343 30 343 36.
  Definition loc_17 : location_info := LocationInfo file_0 343 30 343 36.
  Definition loc_18 : location_info := LocationInfo file_0 343 30 343 31.
  Definition loc_19 : location_info := LocationInfo file_0 343 30 343 31.
  Definition loc_20 : location_info := LocationInfo file_0 342 2 342 8.
  Definition loc_21 : location_info := LocationInfo file_0 342 2 342 8.
  Definition loc_22 : location_info := LocationInfo file_0 342 9 342 16.
  Definition loc_23 : location_info := LocationInfo file_0 342 9 342 16.
  Definition loc_24 : location_info := LocationInfo file_0 342 9 342 10.
  Definition loc_25 : location_info := LocationInfo file_0 342 9 342 10.
  Definition loc_26 : location_info := LocationInfo file_0 342 18 342 19.
  Definition loc_27 : location_info := LocationInfo file_0 342 21 342 27.
  Definition loc_28 : location_info := LocationInfo file_0 342 21 342 27.
  Definition loc_29 : location_info := LocationInfo file_0 342 21 342 22.
  Definition loc_30 : location_info := LocationInfo file_0 342 21 342 22.
  Definition loc_33 : location_info := LocationInfo file_0 350 2 350 8.
  Definition loc_34 : location_info := LocationInfo file_0 355 2 362 3.
  Definition loc_35 : location_info := LocationInfo file_0 355 6 355 11.
  Definition loc_36 : location_info := LocationInfo file_0 355 2 362 3.
  Definition loc_37 : location_info := LocationInfo file_0 366 2 366 24.
  Definition loc_38 : location_info := LocationInfo file_0 366 9 366 23.
  Definition loc_39 : location_info := LocationInfo file_0 355 30 362 3.
  Definition loc_40 : location_info := LocationInfo file_0 356 4 361 5.
  Definition loc_41 : location_info := LocationInfo file_0 355 2 362 3.
  Definition loc_42 : location_info := LocationInfo file_0 355 25 355 28.
  Definition loc_43 : location_info := LocationInfo file_0 355 27 355 28.
  Definition loc_44 : location_info := LocationInfo file_0 355 25 355 28.
  Definition loc_45 : location_info := LocationInfo file_0 355 25 355 28.
  Definition loc_46 : location_info := LocationInfo file_0 355 27 355 28.
  Definition loc_48 : location_info := LocationInfo file_0 356 24 361 5.
  Definition loc_49 : location_info := LocationInfo file_0 359 6 359 21.
  Definition loc_50 : location_info := LocationInfo file_0 360 6 360 54.
  Definition loc_51 : location_info := LocationInfo file_0 360 13 360 53.
  Definition loc_52 : location_info := LocationInfo file_0 360 21 360 53.
  Definition loc_53 : location_info := LocationInfo file_0 360 22 360 36.
  Definition loc_54 : location_info := LocationInfo file_0 360 30 360 36.
  Definition loc_55 : location_info := LocationInfo file_0 360 30 360 36.
  Definition loc_56 : location_info := LocationInfo file_0 360 30 360 31.
  Definition loc_57 : location_info := LocationInfo file_0 360 30 360 31.
  Definition loc_58 : location_info := LocationInfo file_0 360 39 360 52.
  Definition loc_59 : location_info := LocationInfo file_0 360 40 360 41.
  Definition loc_60 : location_info := LocationInfo file_0 360 40 360 41.
  Definition loc_61 : location_info := LocationInfo file_0 360 44 360 51.
  Definition loc_62 : location_info := LocationInfo file_0 360 44 360 51.
  Definition loc_63 : location_info := LocationInfo file_0 360 44 360 45.
  Definition loc_64 : location_info := LocationInfo file_0 360 44 360 45.
  Definition loc_65 : location_info := LocationInfo file_0 359 6 359 16.
  Definition loc_66 : location_info := LocationInfo file_0 359 6 359 16.
  Definition loc_67 : location_info := LocationInfo file_0 359 6 359 13.
  Definition loc_68 : location_info := LocationInfo file_0 359 6 359 13.
  Definition loc_69 : location_info := LocationInfo file_0 359 6 359 7.
  Definition loc_70 : location_info := LocationInfo file_0 359 6 359 7.
  Definition loc_71 : location_info := LocationInfo file_0 359 14 359 15.
  Definition loc_72 : location_info := LocationInfo file_0 359 14 359 15.
  Definition loc_73 : location_info := LocationInfo file_0 359 19 359 20.
  Definition loc_74 : location_info := LocationInfo file_0 356 4 361 5.
  Definition loc_75 : location_info := LocationInfo file_0 356 7 356 22.
  Definition loc_76 : location_info := LocationInfo file_0 356 7 356 17.
  Definition loc_77 : location_info := LocationInfo file_0 356 7 356 17.
  Definition loc_78 : location_info := LocationInfo file_0 356 7 356 17.
  Definition loc_79 : location_info := LocationInfo file_0 356 7 356 14.
  Definition loc_80 : location_info := LocationInfo file_0 356 7 356 14.
  Definition loc_81 : location_info := LocationInfo file_0 356 7 356 8.
  Definition loc_82 : location_info := LocationInfo file_0 356 7 356 8.
  Definition loc_83 : location_info := LocationInfo file_0 356 15 356 16.
  Definition loc_84 : location_info := LocationInfo file_0 356 15 356 16.
  Definition loc_85 : location_info := LocationInfo file_0 356 21 356 22.
  Definition loc_86 : location_info := LocationInfo file_0 355 13 355 23.
  Definition loc_87 : location_info := LocationInfo file_0 355 13 355 14.
  Definition loc_88 : location_info := LocationInfo file_0 355 13 355 14.
  Definition loc_89 : location_info := LocationInfo file_0 355 17 355 23.
  Definition loc_90 : location_info := LocationInfo file_0 355 17 355 23.
  Definition loc_91 : location_info := LocationInfo file_0 355 17 355 18.
  Definition loc_92 : location_info := LocationInfo file_0 355 17 355 18.
  Definition loc_93 : location_info := LocationInfo file_0 355 6 355 7.
  Definition loc_94 : location_info := LocationInfo file_0 355 10 355 11.
  Definition loc_97 : location_info := LocationInfo file_0 373 2 373 8.
  Definition loc_98 : location_info := LocationInfo file_0 374 2 374 13.
  Definition loc_99 : location_info := LocationInfo file_0 378 2 378 24.
  Definition loc_100 : location_info := LocationInfo file_0 382 2 392 3.
  Definition loc_101 : location_info := LocationInfo file_0 382 6 382 11.
  Definition loc_102 : location_info := LocationInfo file_0 382 2 392 3.
  Definition loc_103 : location_info := LocationInfo file_0 393 2 393 12.
  Definition loc_104 : location_info := LocationInfo file_0 393 9 393 11.
  Definition loc_105 : location_info := LocationInfo file_0 393 10 393 11.
  Definition loc_106 : location_info := LocationInfo file_0 382 30 392 3.
  Definition loc_107 : location_info := LocationInfo file_0 383 4 390 5.
  Definition loc_108 : location_info := LocationInfo file_0 391 4 391 20.
  Definition loc_109 : location_info := LocationInfo file_0 382 2 392 3.
  Definition loc_110 : location_info := LocationInfo file_0 382 25 382 28.
  Definition loc_111 : location_info := LocationInfo file_0 382 27 382 28.
  Definition loc_112 : location_info := LocationInfo file_0 382 25 382 28.
  Definition loc_113 : location_info := LocationInfo file_0 382 25 382 28.
  Definition loc_114 : location_info := LocationInfo file_0 382 27 382 28.
  Definition loc_116 : location_info := LocationInfo file_0 391 4 391 8.
  Definition loc_117 : location_info := LocationInfo file_0 391 4 391 20.
  Definition loc_118 : location_info := LocationInfo file_0 391 4 391 20.
  Definition loc_119 : location_info := LocationInfo file_0 391 4 391 8.
  Definition loc_120 : location_info := LocationInfo file_0 391 12 391 19.
  Definition loc_121 : location_info := LocationInfo file_0 391 12 391 19.
  Definition loc_122 : location_info := LocationInfo file_0 391 12 391 13.
  Definition loc_123 : location_info := LocationInfo file_0 391 12 391 13.
  Definition loc_124 : location_info := LocationInfo file_0 383 28 390 5.
  Definition loc_125 : location_info := LocationInfo file_0 386 6 387 18.
  Definition loc_126 : location_info := LocationInfo file_0 388 6 388 21.
  Definition loc_127 : location_info := LocationInfo file_0 389 6 389 15.
  Definition loc_128 : location_info := LocationInfo file_0 389 13 389 14.
  Definition loc_129 : location_info := LocationInfo file_0 388 6 388 16.
  Definition loc_130 : location_info := LocationInfo file_0 388 6 388 16.
  Definition loc_131 : location_info := LocationInfo file_0 388 6 388 13.
  Definition loc_132 : location_info := LocationInfo file_0 388 6 388 13.
  Definition loc_133 : location_info := LocationInfo file_0 388 6 388 7.
  Definition loc_134 : location_info := LocationInfo file_0 388 6 388 7.
  Definition loc_135 : location_info := LocationInfo file_0 388 14 388 15.
  Definition loc_136 : location_info := LocationInfo file_0 388 14 388 15.
  Definition loc_137 : location_info := LocationInfo file_0 388 19 388 20.
  Definition loc_138 : location_info := LocationInfo file_0 387 8 387 18.
  Definition loc_139 : location_info := LocationInfo file_0 387 15 387 17.
  Definition loc_140 : location_info := LocationInfo file_0 387 16 387 17.
  Definition loc_141 : location_info := LocationInfo file_0 386 6 387 18.
  Definition loc_142 : location_info := LocationInfo file_0 386 10 386 25.
  Definition loc_143 : location_info := LocationInfo file_0 386 10 386 20.
  Definition loc_144 : location_info := LocationInfo file_0 386 10 386 20.
  Definition loc_145 : location_info := LocationInfo file_0 386 10 386 20.
  Definition loc_146 : location_info := LocationInfo file_0 386 10 386 17.
  Definition loc_147 : location_info := LocationInfo file_0 386 10 386 17.
  Definition loc_148 : location_info := LocationInfo file_0 386 10 386 11.
  Definition loc_149 : location_info := LocationInfo file_0 386 10 386 11.
  Definition loc_150 : location_info := LocationInfo file_0 386 18 386 19.
  Definition loc_151 : location_info := LocationInfo file_0 386 18 386 19.
  Definition loc_152 : location_info := LocationInfo file_0 386 24 386 25.
  Definition loc_153 : location_info := LocationInfo file_0 383 4 390 5.
  Definition loc_154 : location_info := LocationInfo file_0 383 7 383 26.
  Definition loc_155 : location_info := LocationInfo file_0 383 7 383 11.
  Definition loc_156 : location_info := LocationInfo file_0 383 7 383 11.
  Definition loc_157 : location_info := LocationInfo file_0 383 15 383 26.
  Definition loc_158 : location_info := LocationInfo file_0 383 23 383 26.
  Definition loc_159 : location_info := LocationInfo file_0 383 23 383 26.
  Definition loc_160 : location_info := LocationInfo file_0 382 13 382 23.
  Definition loc_161 : location_info := LocationInfo file_0 382 13 382 14.
  Definition loc_162 : location_info := LocationInfo file_0 382 13 382 14.
  Definition loc_163 : location_info := LocationInfo file_0 382 17 382 23.
  Definition loc_164 : location_info := LocationInfo file_0 382 17 382 23.
  Definition loc_165 : location_info := LocationInfo file_0 382 17 382 18.
  Definition loc_166 : location_info := LocationInfo file_0 382 17 382 18.
  Definition loc_167 : location_info := LocationInfo file_0 382 6 382 7.
  Definition loc_168 : location_info := LocationInfo file_0 382 10 382 11.
  Definition loc_169 : location_info := LocationInfo file_0 378 2 378 6.
  Definition loc_170 : location_info := LocationInfo file_0 378 9 378 23.
  Definition loc_171 : location_info := LocationInfo file_0 378 17 378 23.
  Definition loc_172 : location_info := LocationInfo file_0 378 17 378 23.
  Definition loc_173 : location_info := LocationInfo file_0 378 17 378 18.
  Definition loc_174 : location_info := LocationInfo file_0 378 17 378 18.
  Definition loc_177 : location_info := LocationInfo file_0 400 2 401 54.
  Definition loc_178 : location_info := LocationInfo file_0 400 9 401 53.
  Definition loc_179 : location_info := LocationInfo file_0 400 9 400 38.
  Definition loc_180 : location_info := LocationInfo file_0 400 9 400 20.
  Definition loc_181 : location_info := LocationInfo file_0 400 17 400 20.
  Definition loc_182 : location_info := LocationInfo file_0 400 17 400 20.
  Definition loc_183 : location_info := LocationInfo file_0 400 24 400 38.
  Definition loc_184 : location_info := LocationInfo file_0 400 32 400 38.
  Definition loc_185 : location_info := LocationInfo file_0 400 32 400 38.
  Definition loc_186 : location_info := LocationInfo file_0 400 32 400 33.
  Definition loc_187 : location_info := LocationInfo file_0 400 32 400 33.
  Definition loc_188 : location_info := LocationInfo file_0 401 4 401 53.
  Definition loc_189 : location_info := LocationInfo file_0 401 4 401 15.
  Definition loc_190 : location_info := LocationInfo file_0 401 12 401 15.
  Definition loc_191 : location_info := LocationInfo file_0 401 12 401 15.
  Definition loc_192 : location_info := LocationInfo file_0 401 18 401 53.
  Definition loc_193 : location_info := LocationInfo file_0 401 18 401 32.
  Definition loc_194 : location_info := LocationInfo file_0 401 26 401 32.
  Definition loc_195 : location_info := LocationInfo file_0 401 26 401 32.
  Definition loc_196 : location_info := LocationInfo file_0 401 26 401 27.
  Definition loc_197 : location_info := LocationInfo file_0 401 26 401 27.
  Definition loc_198 : location_info := LocationInfo file_0 401 35 401 53.
  Definition loc_199 : location_info := LocationInfo file_0 401 36 401 42.
  Definition loc_200 : location_info := LocationInfo file_0 401 36 401 42.
  Definition loc_201 : location_info := LocationInfo file_0 401 36 401 37.
  Definition loc_202 : location_info := LocationInfo file_0 401 36 401 37.
  Definition loc_203 : location_info := LocationInfo file_0 401 45 401 52.
  Definition loc_204 : location_info := LocationInfo file_0 401 45 401 52.
  Definition loc_205 : location_info := LocationInfo file_0 401 45 401 46.
  Definition loc_206 : location_info := LocationInfo file_0 401 45 401 46.
  Definition loc_209 : location_info := LocationInfo file_0 408 2 408 8.
  Definition loc_210 : location_info := LocationInfo file_0 409 2 409 22.
  Definition loc_211 : location_info := LocationInfo file_0 414 2 418 3.
  Definition loc_212 : location_info := LocationInfo file_0 414 6 414 11.
  Definition loc_213 : location_info := LocationInfo file_0 414 2 418 3.
  Definition loc_214 : location_info := LocationInfo file_0 420 2 420 18.
  Definition loc_215 : location_info := LocationInfo file_0 420 9 420 17.
  Definition loc_216 : location_info := LocationInfo file_0 420 9 420 17.
  Definition loc_217 : location_info := LocationInfo file_0 414 30 418 3.
  Definition loc_218 : location_info := LocationInfo file_0 415 4 417 5.
  Definition loc_219 : location_info := LocationInfo file_0 414 2 418 3.
  Definition loc_220 : location_info := LocationInfo file_0 414 25 414 28.
  Definition loc_221 : location_info := LocationInfo file_0 414 27 414 28.
  Definition loc_222 : location_info := LocationInfo file_0 414 25 414 28.
  Definition loc_223 : location_info := LocationInfo file_0 414 25 414 28.
  Definition loc_224 : location_info := LocationInfo file_0 414 27 414 28.
  Definition loc_226 : location_info := LocationInfo file_0 415 24 417 5.
  Definition loc_227 : location_info := LocationInfo file_0 416 6 416 17.
  Definition loc_228 : location_info := LocationInfo file_0 416 8 416 16.
  Definition loc_229 : location_info := LocationInfo file_0 416 6 416 17.
  Definition loc_230 : location_info := LocationInfo file_0 416 6 416 17.
  Definition loc_231 : location_info := LocationInfo file_0 416 8 416 16.
  Definition loc_233 : location_info := LocationInfo file_0 415 4 417 5.
  Definition loc_234 : location_info := LocationInfo file_0 415 7 415 22.
  Definition loc_235 : location_info := LocationInfo file_0 415 7 415 17.
  Definition loc_236 : location_info := LocationInfo file_0 415 7 415 17.
  Definition loc_237 : location_info := LocationInfo file_0 415 7 415 17.
  Definition loc_238 : location_info := LocationInfo file_0 415 7 415 14.
  Definition loc_239 : location_info := LocationInfo file_0 415 7 415 14.
  Definition loc_240 : location_info := LocationInfo file_0 415 7 415 8.
  Definition loc_241 : location_info := LocationInfo file_0 415 7 415 8.
  Definition loc_242 : location_info := LocationInfo file_0 415 15 415 16.
  Definition loc_243 : location_info := LocationInfo file_0 415 15 415 16.
  Definition loc_244 : location_info := LocationInfo file_0 415 21 415 22.
  Definition loc_245 : location_info := LocationInfo file_0 414 13 414 23.
  Definition loc_246 : location_info := LocationInfo file_0 414 13 414 14.
  Definition loc_247 : location_info := LocationInfo file_0 414 13 414 14.
  Definition loc_248 : location_info := LocationInfo file_0 414 17 414 23.
  Definition loc_249 : location_info := LocationInfo file_0 414 17 414 23.
  Definition loc_250 : location_info := LocationInfo file_0 414 17 414 18.
  Definition loc_251 : location_info := LocationInfo file_0 414 17 414 18.
  Definition loc_252 : location_info := LocationInfo file_0 414 6 414 7.
  Definition loc_253 : location_info := LocationInfo file_0 414 10 414 11.
  Definition loc_254 : location_info := LocationInfo file_0 409 20 409 21.

  (* Definition of struct [__cerbty_unnamed_tag_564]. *)
  Program Definition struct___cerbty_unnamed_tag_564 := {|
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

  (* Definition of function [memb_init]. *)
  Definition impl_memb_init (global_memset : loc): function := {|
    f_args := [
      ("m", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        expr: (LocInfoE loc_2 (Call (LocInfoE loc_21 (global_memset)) [@{expr} LocInfoE loc_22 (use{PtrOp} (LocInfoE loc_23 ((LocInfoE loc_24 (!{PtrOp} (LocInfoE loc_25 ("m")))) at{struct_memb} "used"))) ;
        LocInfoE loc_26 (i2v 0 i32) ;
        LocInfoE loc_27 (UnOp (CastOp $ IntOp size_t) (IntOp u16) (LocInfoE loc_27 (use{IntOp u16} (LocInfoE loc_28 ((LocInfoE loc_29 (!{PtrOp} (LocInfoE loc_30 ("m")))) at{struct_memb} "num"))))) ])) ;
        locinfo: loc_3 ;
        expr: (LocInfoE loc_3 (Call (LocInfoE loc_5 (global_memset)) [@{expr} LocInfoE loc_6 (use{PtrOp} (LocInfoE loc_7 ((LocInfoE loc_8 (!{PtrOp} (LocInfoE loc_9 ("m")))) at{struct_memb} "mem"))) ;
        LocInfoE loc_10 (i2v 0 i32) ;
        LocInfoE loc_11 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_11 ((LocInfoE loc_12 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_12 (use{IntOp u16} (LocInfoE loc_13 ((LocInfoE loc_14 (!{PtrOp} (LocInfoE loc_15 ("m")))) at{struct_memb} "size")))))) ×{IntOp i32, IntOp i32} (LocInfoE loc_16 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_16 (use{IntOp u16} (LocInfoE loc_17 ((LocInfoE loc_18 (!{PtrOp} (LocInfoE loc_19 ("m")))) at{struct_memb} "num"))))))))) ])) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [memb_alloc]. *)
  Definition impl_memb_alloc : function := {|
    f_args := [
      ("m", void*)
    ];
    f_local_vars := [
      ("i", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_35 ;
        LocInfoE loc_93 ("i") <-{ IntOp i32 } LocInfoE loc_94 (i2v 0 i32) ;
        locinfo: loc_36 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_86 ;
        if{IntOp i32, None}: LocInfoE loc_86 ((LocInfoE loc_87 (use{IntOp i32} (LocInfoE loc_88 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_89 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_89 (use{IntOp u16} (LocInfoE loc_90 ((LocInfoE loc_91 (!{PtrOp} (LocInfoE loc_92 ("m")))) at{struct_memb} "num")))))))
        then
        locinfo: loc_75 ;
          Goto "#2"
        else
        locinfo: loc_37 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_75 ;
        if{IntOp i32, Some "#4"}: LocInfoE loc_75 ((LocInfoE loc_76 (UnOp (CastOp $ IntOp i32) (BoolOp) (LocInfoE loc_76 (use{BoolOp} (LocInfoE loc_78 ((LocInfoE loc_79 (!{PtrOp} (LocInfoE loc_80 ((LocInfoE loc_81 (!{PtrOp} (LocInfoE loc_82 ("m")))) at{struct_memb} "used")))) at_offset{bool_layout, PtrOp, IntOp i32} (LocInfoE loc_83 (use{IntOp i32} (LocInfoE loc_84 ("i")))))))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_85 (i2v 0 i32)))
        then
        locinfo: loc_49 ;
          Goto "#5"
        else
        locinfo: loc_41 ;
          Goto "#6"
      ]> $
      <[ "#3" :=
        locinfo: loc_37 ;
        Return (LocInfoE loc_38 (NULL))
      ]> $
      <[ "#4" :=
        locinfo: loc_41 ;
        Goto "__cerb_continue0"
      ]> $
      <[ "#5" :=
        locinfo: loc_49 ;
        LocInfoE loc_66 ((LocInfoE loc_67 (!{PtrOp} (LocInfoE loc_68 ((LocInfoE loc_69 (!{PtrOp} (LocInfoE loc_70 ("m")))) at{struct_memb} "used")))) at_offset{bool_layout, PtrOp, IntOp i32} (LocInfoE loc_71 (use{IntOp i32} (LocInfoE loc_72 ("i"))))) <-{ BoolOp }
          LocInfoE loc_73 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_73 (i2v 1 i32))) ;
        locinfo: loc_50 ;
        Return (LocInfoE loc_51 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_52 ((LocInfoE loc_53 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_54 (use{PtrOp} (LocInfoE loc_55 ((LocInfoE loc_56 (!{PtrOp} (LocInfoE loc_57 ("m")))) at{struct_memb} "mem")))))) at_offset{it_layout u8, PtrOp, IntOp i32} (LocInfoE loc_58 ((LocInfoE loc_59 (use{IntOp i32} (LocInfoE loc_60 ("i")))) ×{IntOp i32, IntOp i32} (LocInfoE loc_61 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_61 (use{IntOp u16} (LocInfoE loc_62 ((LocInfoE loc_63 (!{PtrOp} (LocInfoE loc_64 ("m")))) at{struct_memb} "size"))))))))))))
      ]> $
      <[ "#6" :=
        locinfo: loc_41 ;
        Goto "#4"
      ]> $
      <[ "__cerb_continue0" :=
        locinfo: loc_42 ;
        LocInfoE loc_43 ("i") <-{ IntOp i32 }
          LocInfoE loc_44 ((LocInfoE loc_45 (use{IntOp i32} (LocInfoE loc_46 ("i")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_36 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [memb_free]. *)
  Definition impl_memb_free : function := {|
    f_args := [
      ("m", void*);
      ("ptr", void*)
    ];
    f_local_vars := [
      ("i", it_layout i32);
      ("ptr2", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_99 ;
        LocInfoE loc_169 ("ptr2") <-{ PtrOp }
          LocInfoE loc_170 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_171 (use{PtrOp} (LocInfoE loc_172 ((LocInfoE loc_173 (!{PtrOp} (LocInfoE loc_174 ("m")))) at{struct_memb} "mem"))))) ;
        locinfo: loc_101 ;
        LocInfoE loc_167 ("i") <-{ IntOp i32 } LocInfoE loc_168 (i2v 0 i32) ;
        locinfo: loc_102 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_160 ;
        if{IntOp i32, None}: LocInfoE loc_160 ((LocInfoE loc_161 (use{IntOp i32} (LocInfoE loc_162 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_163 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_163 (use{IntOp u16} (LocInfoE loc_164 ((LocInfoE loc_165 (!{PtrOp} (LocInfoE loc_166 ("m")))) at{struct_memb} "num")))))))
        then
        locinfo: loc_154 ;
          Goto "#2"
        else
        locinfo: loc_103 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_154 ;
        if{IntOp i32, Some "#4"}: LocInfoE loc_154 ((LocInfoE loc_155 (use{PtrOp} (LocInfoE loc_156 ("ptr2")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_157 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_158 (use{PtrOp} (LocInfoE loc_159 ("ptr")))))))
        then
        locinfo: loc_142 ;
          Goto "#5"
        else
        locinfo: loc_108 ;
          Goto "#9"
      ]> $
      <[ "#3" :=
        locinfo: loc_103 ;
        Return (LocInfoE loc_104 (UnOp NegOp (IntOp i32) (LocInfoE loc_105 (i2v 1 i32))))
      ]> $
      <[ "#4" :=
        locinfo: loc_108 ;
        LocInfoE loc_116 ("ptr2") <-{ PtrOp }
          LocInfoE loc_117 ((LocInfoE loc_118 (use{PtrOp} (LocInfoE loc_119 ("ptr2")))) at_offset{it_layout u8, PtrOp, IntOp u16} (LocInfoE loc_120 (use{IntOp u16} (LocInfoE loc_121 ((LocInfoE loc_122 (!{PtrOp} (LocInfoE loc_123 ("m")))) at{struct_memb} "size"))))) ;
        locinfo: loc_109 ;
        Goto "__cerb_continue1"
      ]> $
      <[ "#5" :=
        locinfo: loc_142 ;
        if{IntOp i32, Some "#6"}: LocInfoE loc_142 ((LocInfoE loc_143 (UnOp (CastOp $ IntOp i32) (BoolOp) (LocInfoE loc_143 (use{BoolOp} (LocInfoE loc_145 ((LocInfoE loc_146 (!{PtrOp} (LocInfoE loc_147 ((LocInfoE loc_148 (!{PtrOp} (LocInfoE loc_149 ("m")))) at{struct_memb} "used")))) at_offset{bool_layout, PtrOp, IntOp i32} (LocInfoE loc_150 (use{IntOp i32} (LocInfoE loc_151 ("i")))))))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_152 (i2v 0 i32)))
        then
        locinfo: loc_138 ;
          Goto "#7"
        else
        locinfo: loc_126 ;
          Goto "#8"
      ]> $
      <[ "#6" :=
        locinfo: loc_126 ;
        LocInfoE loc_130 ((LocInfoE loc_131 (!{PtrOp} (LocInfoE loc_132 ((LocInfoE loc_133 (!{PtrOp} (LocInfoE loc_134 ("m")))) at{struct_memb} "used")))) at_offset{bool_layout, PtrOp, IntOp i32} (LocInfoE loc_135 (use{IntOp i32} (LocInfoE loc_136 ("i"))))) <-{ BoolOp }
          LocInfoE loc_137 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_137 (i2v 0 i32))) ;
        locinfo: loc_127 ;
        Return (LocInfoE loc_128 (i2v 0 i32))
      ]> $
      <[ "#7" :=
        locinfo: loc_138 ;
        Return (LocInfoE loc_139 (UnOp NegOp (IntOp i32) (LocInfoE loc_140 (i2v 1 i32))))
      ]> $
      <[ "#8" :=
        locinfo: loc_126 ;
        Goto "#6"
      ]> $
      <[ "#9" :=
        locinfo: loc_108 ;
        Goto "#4"
      ]> $
      <[ "__cerb_continue1" :=
        locinfo: loc_110 ;
        LocInfoE loc_111 ("i") <-{ IntOp i32 }
          LocInfoE loc_112 ((LocInfoE loc_113 (use{IntOp i32} (LocInfoE loc_114 ("i")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_102 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [memb_inmemb]. *)
  Definition impl_memb_inmemb : function := {|
    f_args := [
      ("m", void*);
      ("ptr", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_177 ;
        Return (LocInfoE loc_178 ((LocInfoE loc_179 ((LocInfoE loc_180 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_181 (use{PtrOp} (LocInfoE loc_182 ("ptr")))))) ≥{PtrOp, PtrOp, i32} (LocInfoE loc_183 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_184 (use{PtrOp} (LocInfoE loc_185 ((LocInfoE loc_186 (!{PtrOp} (LocInfoE loc_187 ("m")))) at{struct_memb} "mem")))))))) &&{IntOp i32, IntOp i32, i32} (LocInfoE loc_188 ((LocInfoE loc_189 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_190 (use{PtrOp} (LocInfoE loc_191 ("ptr")))))) <{PtrOp, PtrOp, i32} (LocInfoE loc_192 ((LocInfoE loc_193 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_194 (use{PtrOp} (LocInfoE loc_195 ((LocInfoE loc_196 (!{PtrOp} (LocInfoE loc_197 ("m")))) at{struct_memb} "mem")))))) at_offset{it_layout u8, PtrOp, IntOp i32} (LocInfoE loc_198 ((LocInfoE loc_199 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_199 (use{IntOp u16} (LocInfoE loc_200 ((LocInfoE loc_201 (!{PtrOp} (LocInfoE loc_202 ("m")))) at{struct_memb} "num")))))) ×{IntOp i32, IntOp i32} (LocInfoE loc_203 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_203 (use{IntOp u16} (LocInfoE loc_204 ((LocInfoE loc_205 (!{PtrOp} (LocInfoE loc_206 ("m")))) at{struct_memb} "size"))))))))))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [memb_numfree]. *)
  Definition impl_memb_numfree : function := {|
    f_args := [
      ("m", void*)
    ];
    f_local_vars := [
      ("i", it_layout i32);
      ("num_free", it_layout size_t)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "num_free" <-{ IntOp size_t }
          LocInfoE loc_254 (UnOp (CastOp $ IntOp size_t) (IntOp i32) (LocInfoE loc_254 (i2v 0 i32))) ;
        locinfo: loc_212 ;
        LocInfoE loc_252 ("i") <-{ IntOp i32 } LocInfoE loc_253 (i2v 0 i32) ;
        locinfo: loc_213 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_245 ;
        if{IntOp i32, None}: LocInfoE loc_245 ((LocInfoE loc_246 (use{IntOp i32} (LocInfoE loc_247 ("i")))) <{IntOp i32, IntOp i32, i32} (LocInfoE loc_248 (UnOp (CastOp $ IntOp i32) (IntOp u16) (LocInfoE loc_248 (use{IntOp u16} (LocInfoE loc_249 ((LocInfoE loc_250 (!{PtrOp} (LocInfoE loc_251 ("m")))) at{struct_memb} "num")))))))
        then
        locinfo: loc_234 ;
          Goto "#2"
        else
        locinfo: loc_214 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_234 ;
        if{IntOp i32, Some "#4"}: LocInfoE loc_234 ((LocInfoE loc_235 (UnOp (CastOp $ IntOp i32) (BoolOp) (LocInfoE loc_235 (use{BoolOp} (LocInfoE loc_237 ((LocInfoE loc_238 (!{PtrOp} (LocInfoE loc_239 ((LocInfoE loc_240 (!{PtrOp} (LocInfoE loc_241 ("m")))) at{struct_memb} "used")))) at_offset{bool_layout, PtrOp, IntOp i32} (LocInfoE loc_242 (use{IntOp i32} (LocInfoE loc_243 ("i")))))))))) ={IntOp i32, IntOp i32, i32} (LocInfoE loc_244 (i2v 0 i32)))
        then
        locinfo: loc_227 ;
          Goto "#5"
        else
        locinfo: loc_219 ;
          Goto "#6"
      ]> $
      <[ "#3" :=
        locinfo: loc_214 ;
        Return (LocInfoE loc_215 (use{IntOp size_t} (LocInfoE loc_216 ("num_free"))))
      ]> $
      <[ "#4" :=
        locinfo: loc_219 ;
        Goto "__cerb_continue2"
      ]> $
      <[ "#5" :=
        locinfo: loc_227 ;
        LocInfoE loc_228 ("num_free") <-{ IntOp size_t }
          LocInfoE loc_229 ((LocInfoE loc_230 (use{IntOp size_t} (LocInfoE loc_231 ("num_free")))) +{IntOp size_t, IntOp size_t} (UnOp (CastOp $ IntOp size_t) (IntOp i32) (i2v 1 i32))) ;
        locinfo: loc_219 ;
        Goto "#4"
      ]> $
      <[ "#6" :=
        locinfo: loc_219 ;
        Goto "#4"
      ]> $
      <[ "__cerb_continue2" :=
        locinfo: loc_220 ;
        LocInfoE loc_221 ("i") <-{ IntOp i32 }
          LocInfoE loc_222 ((LocInfoE loc_223 (use{IntOp i32} (LocInfoE loc_224 ("i")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_213 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.
End code.
