From caesium Require Export notation.
From caesium Require Import tactics.
From refinedc.typing Require Import annotations.
Set Default Proof Using "Type".

(* Generated from [src/lib/list.c]. *)
Section code.
  Definition file_0 : string := "src/lib/list.c".
  Definition file_1 : string := "src/lib/list.h".
  Definition loc_2 : location_info := LocationInfo file_1 310 2 310 29.
  Definition loc_3 : location_info := LocationInfo file_1 310 2 310 11.
  Definition loc_4 : location_info := LocationInfo file_1 310 3 310 11.
  Definition loc_5 : location_info := LocationInfo file_1 310 3 310 11.
  Definition loc_6 : location_info := LocationInfo file_1 310 14 310 28.
  Definition loc_9 : location_info := LocationInfo file_1 332 2 332 19.
  Definition loc_10 : location_info := LocationInfo file_1 332 9 332 18.
  Definition loc_11 : location_info := LocationInfo file_1 332 9 332 18.
  Definition loc_12 : location_info := LocationInfo file_1 332 10 332 18.
  Definition loc_13 : location_info := LocationInfo file_1 332 10 332 18.
  Definition loc_16 : location_info := LocationInfo file_0 544 2 544 17.
  Definition loc_17 : location_info := LocationInfo file_0 546 2 548 3.
  Definition loc_18 : location_info := LocationInfo file_0 554 2 554 57.
  Definition loc_19 : location_info := LocationInfo file_0 554 6 554 15.
  Definition loc_20 : location_info := LocationInfo file_0 554 2 554 57.
  Definition loc_21 : location_info := LocationInfo file_0 556 2 556 11.
  Definition loc_22 : location_info := LocationInfo file_0 556 9 556 10.
  Definition loc_23 : location_info := LocationInfo file_0 556 9 556 10.
  Definition loc_24 : location_info := LocationInfo file_0 554 2 554 57.
  Definition loc_25 : location_info := LocationInfo file_0 554 56 554 57.
  Definition loc_26 : location_info := LocationInfo file_0 554 2 554 57.
  Definition loc_27 : location_info := LocationInfo file_0 554 44 554 55.
  Definition loc_28 : location_info := LocationInfo file_0 554 44 554 45.
  Definition loc_29 : location_info := LocationInfo file_0 554 48 554 55.
  Definition loc_30 : location_info := LocationInfo file_0 554 48 554 55.
  Definition loc_31 : location_info := LocationInfo file_0 554 48 554 49.
  Definition loc_32 : location_info := LocationInfo file_0 554 48 554 49.
  Definition loc_33 : location_info := LocationInfo file_0 554 17 554 42.
  Definition loc_34 : location_info := LocationInfo file_0 554 17 554 24.
  Definition loc_35 : location_info := LocationInfo file_0 554 17 554 24.
  Definition loc_36 : location_info := LocationInfo file_0 554 17 554 18.
  Definition loc_37 : location_info := LocationInfo file_0 554 17 554 18.
  Definition loc_38 : location_info := LocationInfo file_0 554 28 554 42.
  Definition loc_39 : location_info := LocationInfo file_0 554 6 554 7.
  Definition loc_40 : location_info := LocationInfo file_0 554 10 554 15.
  Definition loc_41 : location_info := LocationInfo file_0 554 10 554 15.
  Definition loc_42 : location_info := LocationInfo file_0 554 11 554 15.
  Definition loc_43 : location_info := LocationInfo file_0 554 11 554 15.
  Definition loc_44 : location_info := LocationInfo file_0 546 30 548 3.
  Definition loc_45 : location_info := LocationInfo file_0 547 4 547 26.
  Definition loc_46 : location_info := LocationInfo file_0 547 11 547 25.
  Definition loc_47 : location_info := LocationInfo file_0 546 2 548 3.
  Definition loc_48 : location_info := LocationInfo file_0 546 5 546 28.
  Definition loc_49 : location_info := LocationInfo file_0 546 5 546 10.
  Definition loc_50 : location_info := LocationInfo file_0 546 5 546 10.
  Definition loc_51 : location_info := LocationInfo file_0 546 6 546 10.
  Definition loc_52 : location_info := LocationInfo file_0 546 6 546 10.
  Definition loc_53 : location_info := LocationInfo file_0 546 14 546 28.
  Definition loc_56 : location_info := LocationInfo file_0 619 2 619 17.
  Definition loc_57 : location_info := LocationInfo file_0 620 2 620 12.
  Definition loc_58 : location_info := LocationInfo file_0 621 2 623 3.
  Definition loc_59 : location_info := LocationInfo file_0 625 2 625 11.
  Definition loc_60 : location_info := LocationInfo file_0 625 9 625 10.
  Definition loc_61 : location_info := LocationInfo file_0 625 9 625 10.
  Definition loc_62 : location_info := LocationInfo file_0 621 30 623 3.
  Definition loc_63 : location_info := LocationInfo file_0 622 4 622 41.
  Definition loc_64 : location_info := LocationInfo file_0 622 4 622 9.
  Definition loc_65 : location_info := LocationInfo file_0 622 5 622 9.
  Definition loc_66 : location_info := LocationInfo file_0 622 5 622 9.
  Definition loc_67 : location_info := LocationInfo file_0 622 12 622 40.
  Definition loc_68 : location_info := LocationInfo file_0 622 12 622 40.
  Definition loc_69 : location_info := LocationInfo file_0 622 12 622 34.
  Definition loc_70 : location_info := LocationInfo file_0 622 28 622 33.
  Definition loc_71 : location_info := LocationInfo file_0 622 28 622 33.
  Definition loc_72 : location_info := LocationInfo file_0 622 29 622 33.
  Definition loc_73 : location_info := LocationInfo file_0 622 29 622 33.
  Definition loc_74 : location_info := LocationInfo file_0 621 2 623 3.
  Definition loc_75 : location_info := LocationInfo file_0 621 5 621 28.
  Definition loc_76 : location_info := LocationInfo file_0 621 5 621 10.
  Definition loc_77 : location_info := LocationInfo file_0 621 5 621 10.
  Definition loc_78 : location_info := LocationInfo file_0 621 6 621 10.
  Definition loc_79 : location_info := LocationInfo file_0 621 6 621 10.
  Definition loc_80 : location_info := LocationInfo file_0 621 14 621 28.
  Definition loc_81 : location_info := LocationInfo file_0 620 2 620 3.
  Definition loc_82 : location_info := LocationInfo file_0 620 6 620 11.
  Definition loc_83 : location_info := LocationInfo file_0 620 6 620 11.
  Definition loc_84 : location_info := LocationInfo file_0 620 7 620 11.
  Definition loc_85 : location_info := LocationInfo file_0 620 7 620 11.
  Definition loc_88 : location_info := LocationInfo file_0 583 2 583 26.
  Definition loc_89 : location_info := LocationInfo file_0 585 2 585 38.
  Definition loc_90 : location_info := LocationInfo file_0 586 2 586 15.
  Definition loc_91 : location_info := LocationInfo file_0 586 2 586 7.
  Definition loc_92 : location_info := LocationInfo file_0 586 3 586 7.
  Definition loc_93 : location_info := LocationInfo file_0 586 3 586 7.
  Definition loc_94 : location_info := LocationInfo file_0 586 10 586 14.
  Definition loc_95 : location_info := LocationInfo file_0 586 10 586 14.
  Definition loc_96 : location_info := LocationInfo file_0 585 2 585 29.
  Definition loc_97 : location_info := LocationInfo file_0 585 2 585 23.
  Definition loc_98 : location_info := LocationInfo file_0 585 18 585 22.
  Definition loc_99 : location_info := LocationInfo file_0 585 18 585 22.
  Definition loc_100 : location_info := LocationInfo file_0 585 32 585 37.
  Definition loc_101 : location_info := LocationInfo file_0 585 32 585 37.
  Definition loc_102 : location_info := LocationInfo file_0 585 33 585 37.
  Definition loc_103 : location_info := LocationInfo file_0 585 33 585 37.
  Definition loc_104 : location_info := LocationInfo file_0 583 2 583 13.
  Definition loc_105 : location_info := LocationInfo file_0 583 2 583 13.
  Definition loc_106 : location_info := LocationInfo file_0 583 14 583 18.
  Definition loc_107 : location_info := LocationInfo file_0 583 14 583 18.
  Definition loc_108 : location_info := LocationInfo file_0 583 20 583 24.
  Definition loc_109 : location_info := LocationInfo file_0 583 20 583 24.
  Definition loc_112 : location_info := LocationInfo file_0 593 2 593 21.
  Definition loc_113 : location_info := LocationInfo file_0 595 2 597 3.
  Definition loc_114 : location_info := LocationInfo file_0 598 2 602 3.
  Definition loc_115 : location_info := LocationInfo file_0 608 2 608 63.
  Definition loc_116 : location_info := LocationInfo file_0 608 6 608 15.
  Definition loc_117 : location_info := LocationInfo file_0 608 2 608 63.
  Definition loc_118 : location_info := LocationInfo file_0 610 2 610 14.
  Definition loc_119 : location_info := LocationInfo file_0 611 2 611 27.
  Definition loc_120 : location_info := LocationInfo file_0 613 2 613 11.
  Definition loc_121 : location_info := LocationInfo file_0 613 9 613 10.
  Definition loc_122 : location_info := LocationInfo file_0 613 9 613 10.
  Definition loc_123 : location_info := LocationInfo file_0 611 2 611 9.
  Definition loc_124 : location_info := LocationInfo file_0 611 2 611 3.
  Definition loc_125 : location_info := LocationInfo file_0 611 2 611 3.
  Definition loc_126 : location_info := LocationInfo file_0 611 12 611 26.
  Definition loc_127 : location_info := LocationInfo file_0 610 2 610 3.
  Definition loc_128 : location_info := LocationInfo file_0 610 6 610 13.
  Definition loc_129 : location_info := LocationInfo file_0 610 6 610 13.
  Definition loc_130 : location_info := LocationInfo file_0 610 6 610 7.
  Definition loc_131 : location_info := LocationInfo file_0 610 6 610 7.
  Definition loc_132 : location_info := LocationInfo file_0 608 2 608 63.
  Definition loc_133 : location_info := LocationInfo file_0 608 62 608 63.
  Definition loc_134 : location_info := LocationInfo file_0 608 2 608 63.
  Definition loc_135 : location_info := LocationInfo file_0 608 50 608 61.
  Definition loc_136 : location_info := LocationInfo file_0 608 50 608 51.
  Definition loc_137 : location_info := LocationInfo file_0 608 54 608 61.
  Definition loc_138 : location_info := LocationInfo file_0 608 54 608 61.
  Definition loc_139 : location_info := LocationInfo file_0 608 54 608 55.
  Definition loc_140 : location_info := LocationInfo file_0 608 54 608 55.
  Definition loc_141 : location_info := LocationInfo file_0 608 17 608 48.
  Definition loc_142 : location_info := LocationInfo file_0 608 17 608 30.
  Definition loc_143 : location_info := LocationInfo file_0 608 17 608 30.
  Definition loc_144 : location_info := LocationInfo file_0 608 17 608 24.
  Definition loc_145 : location_info := LocationInfo file_0 608 17 608 24.
  Definition loc_146 : location_info := LocationInfo file_0 608 17 608 18.
  Definition loc_147 : location_info := LocationInfo file_0 608 17 608 18.
  Definition loc_148 : location_info := LocationInfo file_0 608 34 608 48.
  Definition loc_149 : location_info := LocationInfo file_0 608 6 608 7.
  Definition loc_150 : location_info := LocationInfo file_0 608 10 608 15.
  Definition loc_151 : location_info := LocationInfo file_0 608 10 608 15.
  Definition loc_152 : location_info := LocationInfo file_0 608 11 608 15.
  Definition loc_153 : location_info := LocationInfo file_0 608 11 608 15.
  Definition loc_154 : location_info := LocationInfo file_0 598 53 602 3.
  Definition loc_155 : location_info := LocationInfo file_0 599 4 599 14.
  Definition loc_156 : location_info := LocationInfo file_0 600 4 600 27.
  Definition loc_157 : location_info := LocationInfo file_0 601 4 601 13.
  Definition loc_158 : location_info := LocationInfo file_0 601 11 601 12.
  Definition loc_159 : location_info := LocationInfo file_0 601 11 601 12.
  Definition loc_160 : location_info := LocationInfo file_0 600 4 600 9.
  Definition loc_161 : location_info := LocationInfo file_0 600 5 600 9.
  Definition loc_162 : location_info := LocationInfo file_0 600 5 600 9.
  Definition loc_163 : location_info := LocationInfo file_0 600 12 600 26.
  Definition loc_164 : location_info := LocationInfo file_0 599 4 599 5.
  Definition loc_165 : location_info := LocationInfo file_0 599 8 599 13.
  Definition loc_166 : location_info := LocationInfo file_0 599 8 599 13.
  Definition loc_167 : location_info := LocationInfo file_0 599 9 599 13.
  Definition loc_168 : location_info := LocationInfo file_0 599 9 599 13.
  Definition loc_169 : location_info := LocationInfo file_0 598 2 602 3.
  Definition loc_170 : location_info := LocationInfo file_0 598 5 598 51.
  Definition loc_171 : location_info := LocationInfo file_0 598 5 598 33.
  Definition loc_172 : location_info := LocationInfo file_0 598 5 598 33.
  Definition loc_173 : location_info := LocationInfo file_0 598 5 598 27.
  Definition loc_174 : location_info := LocationInfo file_0 598 21 598 26.
  Definition loc_175 : location_info := LocationInfo file_0 598 21 598 26.
  Definition loc_176 : location_info := LocationInfo file_0 598 22 598 26.
  Definition loc_177 : location_info := LocationInfo file_0 598 22 598 26.
  Definition loc_178 : location_info := LocationInfo file_0 598 37 598 51.
  Definition loc_179 : location_info := LocationInfo file_0 595 30 597 3.
  Definition loc_180 : location_info := LocationInfo file_0 596 4 596 26.
  Definition loc_181 : location_info := LocationInfo file_0 596 11 596 25.
  Definition loc_182 : location_info := LocationInfo file_0 595 2 597 3.
  Definition loc_183 : location_info := LocationInfo file_0 595 5 595 28.
  Definition loc_184 : location_info := LocationInfo file_0 595 5 595 10.
  Definition loc_185 : location_info := LocationInfo file_0 595 5 595 10.
  Definition loc_186 : location_info := LocationInfo file_0 595 6 595 10.
  Definition loc_187 : location_info := LocationInfo file_0 595 6 595 10.
  Definition loc_188 : location_info := LocationInfo file_0 595 14 595 28.
  Definition loc_191 : location_info := LocationInfo file_0 563 2 563 17.
  Definition loc_192 : location_info := LocationInfo file_0 566 2 566 26.
  Definition loc_193 : location_info := LocationInfo file_0 568 2 568 47.
  Definition loc_194 : location_info := LocationInfo file_0 570 2 570 22.
  Definition loc_195 : location_info := LocationInfo file_0 572 2 576 3.
  Definition loc_196 : location_info := LocationInfo file_0 572 26 574 3.
  Definition loc_197 : location_info := LocationInfo file_0 573 4 573 17.
  Definition loc_198 : location_info := LocationInfo file_0 573 4 573 9.
  Definition loc_199 : location_info := LocationInfo file_0 573 5 573 9.
  Definition loc_200 : location_info := LocationInfo file_0 573 5 573 9.
  Definition loc_201 : location_info := LocationInfo file_0 573 12 573 16.
  Definition loc_202 : location_info := LocationInfo file_0 573 12 573 16.
  Definition loc_203 : location_info := LocationInfo file_0 574 9 576 3.
  Definition loc_204 : location_info := LocationInfo file_0 575 4 575 19.
  Definition loc_205 : location_info := LocationInfo file_0 575 4 575 11.
  Definition loc_206 : location_info := LocationInfo file_0 575 4 575 5.
  Definition loc_207 : location_info := LocationInfo file_0 575 4 575 5.
  Definition loc_208 : location_info := LocationInfo file_0 575 14 575 18.
  Definition loc_209 : location_info := LocationInfo file_0 575 14 575 18.
  Definition loc_210 : location_info := LocationInfo file_0 572 5 572 24.
  Definition loc_211 : location_info := LocationInfo file_0 572 5 572 6.
  Definition loc_212 : location_info := LocationInfo file_0 572 5 572 6.
  Definition loc_213 : location_info := LocationInfo file_0 572 10 572 24.
  Definition loc_214 : location_info := LocationInfo file_0 570 2 570 3.
  Definition loc_215 : location_info := LocationInfo file_0 570 6 570 21.
  Definition loc_216 : location_info := LocationInfo file_0 570 6 570 15.
  Definition loc_217 : location_info := LocationInfo file_0 570 6 570 15.
  Definition loc_218 : location_info := LocationInfo file_0 570 16 570 20.
  Definition loc_219 : location_info := LocationInfo file_0 570 16 570 20.
  Definition loc_220 : location_info := LocationInfo file_0 568 2 568 29.
  Definition loc_221 : location_info := LocationInfo file_0 568 2 568 23.
  Definition loc_222 : location_info := LocationInfo file_0 568 18 568 22.
  Definition loc_223 : location_info := LocationInfo file_0 568 18 568 22.
  Definition loc_224 : location_info := LocationInfo file_0 568 32 568 46.
  Definition loc_225 : location_info := LocationInfo file_0 566 2 566 13.
  Definition loc_226 : location_info := LocationInfo file_0 566 2 566 13.
  Definition loc_227 : location_info := LocationInfo file_0 566 14 566 18.
  Definition loc_228 : location_info := LocationInfo file_0 566 14 566 18.
  Definition loc_229 : location_info := LocationInfo file_0 566 20 566 24.
  Definition loc_230 : location_info := LocationInfo file_0 566 20 566 24.
  Definition loc_233 : location_info := LocationInfo file_0 632 2 632 21.
  Definition loc_234 : location_info := LocationInfo file_0 634 2 636 3.
  Definition loc_235 : location_info := LocationInfo file_0 638 2 638 21.
  Definition loc_236 : location_info := LocationInfo file_0 643 2 656 3.
  Definition loc_237 : location_info := LocationInfo file_0 643 6 643 15.
  Definition loc_238 : location_info := LocationInfo file_0 643 2 656 3.
  Definition loc_239 : location_info := LocationInfo file_0 643 51 656 3.
  Definition loc_240 : location_info := LocationInfo file_0 644 4 654 5.
  Definition loc_241 : location_info := LocationInfo file_0 655 4 655 10.
  Definition loc_242 : location_info := LocationInfo file_0 643 2 656 3.
  Definition loc_243 : location_info := LocationInfo file_0 643 38 643 49.
  Definition loc_244 : location_info := LocationInfo file_0 643 38 643 39.
  Definition loc_245 : location_info := LocationInfo file_0 643 42 643 49.
  Definition loc_246 : location_info := LocationInfo file_0 643 42 643 49.
  Definition loc_247 : location_info := LocationInfo file_0 643 42 643 43.
  Definition loc_248 : location_info := LocationInfo file_0 643 42 643 43.
  Definition loc_249 : location_info := LocationInfo file_0 655 4 655 5.
  Definition loc_250 : location_info := LocationInfo file_0 655 8 655 9.
  Definition loc_251 : location_info := LocationInfo file_0 655 8 655 9.
  Definition loc_252 : location_info := LocationInfo file_0 644 18 654 5.
  Definition loc_253 : location_info := LocationInfo file_0 645 6 651 7.
  Definition loc_254 : location_info := LocationInfo file_0 652 6 652 31.
  Definition loc_255 : location_info := LocationInfo file_0 653 6 653 13.
  Definition loc_257 : location_info := LocationInfo file_0 652 6 652 13.
  Definition loc_258 : location_info := LocationInfo file_0 652 6 652 7.
  Definition loc_259 : location_info := LocationInfo file_0 652 6 652 7.
  Definition loc_260 : location_info := LocationInfo file_0 652 16 652 30.
  Definition loc_261 : location_info := LocationInfo file_0 645 30 648 7.
  Definition loc_262 : location_info := LocationInfo file_0 647 8 647 24.
  Definition loc_263 : location_info := LocationInfo file_0 647 8 647 13.
  Definition loc_264 : location_info := LocationInfo file_0 647 9 647 13.
  Definition loc_265 : location_info := LocationInfo file_0 647 9 647 13.
  Definition loc_266 : location_info := LocationInfo file_0 647 16 647 23.
  Definition loc_267 : location_info := LocationInfo file_0 647 16 647 23.
  Definition loc_268 : location_info := LocationInfo file_0 647 16 647 17.
  Definition loc_269 : location_info := LocationInfo file_0 647 16 647 17.
  Definition loc_270 : location_info := LocationInfo file_0 648 13 651 7.
  Definition loc_271 : location_info := LocationInfo file_0 650 8 650 26.
  Definition loc_272 : location_info := LocationInfo file_0 650 8 650 15.
  Definition loc_273 : location_info := LocationInfo file_0 650 8 650 9.
  Definition loc_274 : location_info := LocationInfo file_0 650 8 650 9.
  Definition loc_275 : location_info := LocationInfo file_0 650 18 650 25.
  Definition loc_276 : location_info := LocationInfo file_0 650 18 650 25.
  Definition loc_277 : location_info := LocationInfo file_0 650 18 650 19.
  Definition loc_278 : location_info := LocationInfo file_0 650 18 650 19.
  Definition loc_279 : location_info := LocationInfo file_0 645 9 645 28.
  Definition loc_280 : location_info := LocationInfo file_0 645 9 645 10.
  Definition loc_281 : location_info := LocationInfo file_0 645 9 645 10.
  Definition loc_282 : location_info := LocationInfo file_0 645 14 645 28.
  Definition loc_283 : location_info := LocationInfo file_0 644 4 654 5.
  Definition loc_284 : location_info := LocationInfo file_0 644 7 644 16.
  Definition loc_285 : location_info := LocationInfo file_0 644 7 644 8.
  Definition loc_286 : location_info := LocationInfo file_0 644 7 644 8.
  Definition loc_287 : location_info := LocationInfo file_0 644 12 644 16.
  Definition loc_288 : location_info := LocationInfo file_0 644 12 644 16.
  Definition loc_289 : location_info := LocationInfo file_0 643 17 643 36.
  Definition loc_290 : location_info := LocationInfo file_0 643 17 643 18.
  Definition loc_291 : location_info := LocationInfo file_0 643 17 643 18.
  Definition loc_292 : location_info := LocationInfo file_0 643 22 643 36.
  Definition loc_293 : location_info := LocationInfo file_0 643 6 643 7.
  Definition loc_294 : location_info := LocationInfo file_0 643 10 643 15.
  Definition loc_295 : location_info := LocationInfo file_0 643 10 643 15.
  Definition loc_296 : location_info := LocationInfo file_0 643 11 643 15.
  Definition loc_297 : location_info := LocationInfo file_0 643 11 643 15.
  Definition loc_298 : location_info := LocationInfo file_0 638 2 638 3.
  Definition loc_299 : location_info := LocationInfo file_0 638 6 638 20.
  Definition loc_300 : location_info := LocationInfo file_0 634 30 636 3.
  Definition loc_301 : location_info := LocationInfo file_0 635 4 635 11.
  Definition loc_303 : location_info := LocationInfo file_0 634 2 636 3.
  Definition loc_304 : location_info := LocationInfo file_0 634 5 634 28.
  Definition loc_305 : location_info := LocationInfo file_0 634 5 634 10.
  Definition loc_306 : location_info := LocationInfo file_0 634 5 634 10.
  Definition loc_307 : location_info := LocationInfo file_0 634 6 634 10.
  Definition loc_308 : location_info := LocationInfo file_0 634 6 634 10.
  Definition loc_309 : location_info := LocationInfo file_0 634 14 634 28.
  Definition loc_312 : location_info := LocationInfo file_0 663 2 663 17.
  Definition loc_313 : location_info := LocationInfo file_0 664 2 664 12.
  Definition loc_314 : location_info := LocationInfo file_0 670 2 672 3.
  Definition loc_315 : location_info := LocationInfo file_0 670 6 670 15.
  Definition loc_316 : location_info := LocationInfo file_0 670 2 672 3.
  Definition loc_317 : location_info := LocationInfo file_0 674 2 674 11.
  Definition loc_318 : location_info := LocationInfo file_0 674 9 674 10.
  Definition loc_319 : location_info := LocationInfo file_0 674 9 674 10.
  Definition loc_320 : location_info := LocationInfo file_0 670 51 672 3.
  Definition loc_321 : location_info := LocationInfo file_0 671 4 671 8.
  Definition loc_322 : location_info := LocationInfo file_0 670 2 672 3.
  Definition loc_323 : location_info := LocationInfo file_0 670 38 670 49.
  Definition loc_324 : location_info := LocationInfo file_0 670 38 670 39.
  Definition loc_325 : location_info := LocationInfo file_0 670 42 670 49.
  Definition loc_326 : location_info := LocationInfo file_0 670 42 670 49.
  Definition loc_327 : location_info := LocationInfo file_0 670 42 670 43.
  Definition loc_328 : location_info := LocationInfo file_0 670 42 670 43.
  Definition loc_329 : location_info := LocationInfo file_0 671 6 671 7.
  Definition loc_330 : location_info := LocationInfo file_0 671 4 671 8.
  Definition loc_331 : location_info := LocationInfo file_0 671 4 671 8.
  Definition loc_332 : location_info := LocationInfo file_0 671 6 671 7.
  Definition loc_334 : location_info := LocationInfo file_0 670 17 670 36.
  Definition loc_335 : location_info := LocationInfo file_0 670 17 670 18.
  Definition loc_336 : location_info := LocationInfo file_0 670 17 670 18.
  Definition loc_337 : location_info := LocationInfo file_0 670 22 670 36.
  Definition loc_338 : location_info := LocationInfo file_0 670 6 670 7.
  Definition loc_339 : location_info := LocationInfo file_0 670 10 670 15.
  Definition loc_340 : location_info := LocationInfo file_0 670 10 670 15.
  Definition loc_341 : location_info := LocationInfo file_0 670 11 670 15.
  Definition loc_342 : location_info := LocationInfo file_0 670 11 670 15.
  Definition loc_343 : location_info := LocationInfo file_0 664 10 664 11.
  Definition loc_348 : location_info := LocationInfo file_1 456 2 456 15.
  Definition loc_349 : location_info := LocationInfo file_1 456 2 456 7.
  Definition loc_350 : location_info := LocationInfo file_1 456 3 456 7.
  Definition loc_351 : location_info := LocationInfo file_1 456 3 456 7.
  Definition loc_352 : location_info := LocationInfo file_1 456 10 456 14.
  Definition loc_353 : location_info := LocationInfo file_1 456 10 456 14.
  Definition loc_354 : location_info := LocationInfo file_1 456 11 456 14.
  Definition loc_355 : location_info := LocationInfo file_1 456 11 456 14.
  Definition loc_358 : location_info := LocationInfo file_0 681 2 687 3.
  Definition loc_359 : location_info := LocationInfo file_0 681 33 683 3.
  Definition loc_360 : location_info := LocationInfo file_0 682 4 682 29.
  Definition loc_361 : location_info := LocationInfo file_0 682 4 682 13.
  Definition loc_362 : location_info := LocationInfo file_0 682 4 682 13.
  Definition loc_363 : location_info := LocationInfo file_0 682 14 682 18.
  Definition loc_364 : location_info := LocationInfo file_0 682 14 682 18.
  Definition loc_365 : location_info := LocationInfo file_0 682 20 682 27.
  Definition loc_366 : location_info := LocationInfo file_0 682 20 682 27.
  Definition loc_367 : location_info := LocationInfo file_0 683 9 687 3.
  Definition loc_368 : location_info := LocationInfo file_0 684 4 684 31.
  Definition loc_369 : location_info := LocationInfo file_0 685 4 685 69.
  Definition loc_370 : location_info := LocationInfo file_0 686 4 686 46.
  Definition loc_371 : location_info := LocationInfo file_0 686 4 686 35.
  Definition loc_372 : location_info := LocationInfo file_0 686 4 686 29.
  Definition loc_373 : location_info := LocationInfo file_0 686 20 686 28.
  Definition loc_374 : location_info := LocationInfo file_0 686 20 686 28.
  Definition loc_375 : location_info := LocationInfo file_0 686 38 686 45.
  Definition loc_376 : location_info := LocationInfo file_0 686 38 686 45.
  Definition loc_377 : location_info := LocationInfo file_0 685 4 685 34.
  Definition loc_378 : location_info := LocationInfo file_0 685 4 685 28.
  Definition loc_379 : location_info := LocationInfo file_0 685 20 685 27.
  Definition loc_380 : location_info := LocationInfo file_0 685 20 685 27.
  Definition loc_381 : location_info := LocationInfo file_0 685 37 685 68.
  Definition loc_382 : location_info := LocationInfo file_0 685 37 685 68.
  Definition loc_383 : location_info := LocationInfo file_0 685 37 685 62.
  Definition loc_384 : location_info := LocationInfo file_0 685 53 685 61.
  Definition loc_385 : location_info := LocationInfo file_0 685 53 685 61.
  Definition loc_386 : location_info := LocationInfo file_0 684 4 684 15.
  Definition loc_387 : location_info := LocationInfo file_0 684 4 684 15.
  Definition loc_388 : location_info := LocationInfo file_0 684 16 684 20.
  Definition loc_389 : location_info := LocationInfo file_0 684 16 684 20.
  Definition loc_390 : location_info := LocationInfo file_0 684 22 684 29.
  Definition loc_391 : location_info := LocationInfo file_0 684 22 684 29.
  Definition loc_392 : location_info := LocationInfo file_0 681 5 681 31.
  Definition loc_393 : location_info := LocationInfo file_0 681 5 681 13.
  Definition loc_394 : location_info := LocationInfo file_0 681 5 681 13.
  Definition loc_395 : location_info := LocationInfo file_0 681 17 681 31.
  Definition loc_398 : location_info := LocationInfo file_1 502 2 502 83.
  Definition loc_399 : location_info := LocationInfo file_1 502 9 502 82.
  Definition loc_400 : location_info := LocationInfo file_1 502 9 502 31.
  Definition loc_401 : location_info := LocationInfo file_1 502 9 502 13.
  Definition loc_402 : location_info := LocationInfo file_1 502 9 502 13.
  Definition loc_403 : location_info := LocationInfo file_1 502 17 502 31.
  Definition loc_404 : location_info := LocationInfo file_1 502 34 502 48.
  Definition loc_405 : location_info := LocationInfo file_1 502 51 502 82.
  Definition loc_406 : location_info := LocationInfo file_1 502 51 502 82.
  Definition loc_407 : location_info := LocationInfo file_1 502 51 502 76.
  Definition loc_408 : location_info := LocationInfo file_1 502 71 502 75.
  Definition loc_409 : location_info := LocationInfo file_1 502 71 502 75.
  Definition loc_412 : location_info := LocationInfo file_0 694 2 694 17.
  Definition loc_413 : location_info := LocationInfo file_0 698 2 702 3.
  Definition loc_414 : location_info := LocationInfo file_0 698 6 698 15.
  Definition loc_415 : location_info := LocationInfo file_0 698 2 702 3.
  Definition loc_416 : location_info := LocationInfo file_0 703 2 703 11.
  Definition loc_417 : location_info := LocationInfo file_0 703 9 703 10.
  Definition loc_418 : location_info := LocationInfo file_0 698 51 702 3.
  Definition loc_419 : location_info := LocationInfo file_0 699 4 701 5.
  Definition loc_420 : location_info := LocationInfo file_0 698 2 702 3.
  Definition loc_421 : location_info := LocationInfo file_0 698 38 698 49.
  Definition loc_422 : location_info := LocationInfo file_0 698 38 698 39.
  Definition loc_423 : location_info := LocationInfo file_0 698 42 698 49.
  Definition loc_424 : location_info := LocationInfo file_0 698 42 698 49.
  Definition loc_425 : location_info := LocationInfo file_0 698 42 698 43.
  Definition loc_426 : location_info := LocationInfo file_0 698 42 698 43.
  Definition loc_427 : location_info := LocationInfo file_0 699 18 701 5.
  Definition loc_428 : location_info := LocationInfo file_0 700 5 700 14.
  Definition loc_429 : location_info := LocationInfo file_0 700 12 700 13.
  Definition loc_430 : location_info := LocationInfo file_0 699 4 701 5.
  Definition loc_431 : location_info := LocationInfo file_0 699 7 699 16.
  Definition loc_432 : location_info := LocationInfo file_0 699 7 699 11.
  Definition loc_433 : location_info := LocationInfo file_0 699 7 699 11.
  Definition loc_434 : location_info := LocationInfo file_0 699 15 699 16.
  Definition loc_435 : location_info := LocationInfo file_0 699 15 699 16.
  Definition loc_436 : location_info := LocationInfo file_0 698 17 698 36.
  Definition loc_437 : location_info := LocationInfo file_0 698 17 698 18.
  Definition loc_438 : location_info := LocationInfo file_0 698 17 698 18.
  Definition loc_439 : location_info := LocationInfo file_0 698 22 698 36.
  Definition loc_440 : location_info := LocationInfo file_0 698 6 698 7.
  Definition loc_441 : location_info := LocationInfo file_0 698 10 698 15.
  Definition loc_442 : location_info := LocationInfo file_0 698 10 698 15.
  Definition loc_443 : location_info := LocationInfo file_0 698 11 698 15.
  Definition loc_444 : location_info := LocationInfo file_0 698 11 698 15.

  (* Definition of struct [__cerbty_unnamed_tag_486]. *)
  Program Definition struct___cerbty_unnamed_tag_486 := {|
    sl_members := [
      (Some "__dummy_max_align_t", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [list_hdr]. *)
  Program Definition struct_list_hdr := {|
    sl_members := [
      (Some "next", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of struct [list]. *)
  Program Definition struct_list := {|
    sl_members := [
      (Some "next", void*)
    ];
  |}.
  Solve Obligations with solve_struct_obligations.

  (* Definition of function [list_init]. *)
  Definition impl_list_init : function := {|
    f_args := [
      ("list_hdr", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_2 ;
        LocInfoE loc_4 (!{PtrOp} (LocInfoE loc_5 ("list_hdr"))) <-{ PtrOp }
          LocInfoE loc_6 (NULL) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_head]. *)
  Definition impl_list_head : function := {|
    f_args := [
      ("list_hdr", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_9 ;
        Return (LocInfoE loc_10 (use{PtrOp} (LocInfoE loc_12 (!{PtrOp} (LocInfoE loc_13 ("list_hdr"))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_tail]. *)
  Definition impl_list_tail : function := {|
    f_args := [
      ("list", void*)
    ];
    f_local_vars := [
      ("l", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_48 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_48 ((LocInfoE loc_49 (use{PtrOp} (LocInfoE loc_51 (!{PtrOp} (LocInfoE loc_52 ("list")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_53 (NULL)))
        then
        locinfo: loc_45 ;
          Goto "#5"
        else
        locinfo: loc_19 ;
          Goto "#6"
      ]> $
      <[ "#1" :=
        locinfo: loc_19 ;
        LocInfoE loc_39 ("l") <-{ PtrOp }
          LocInfoE loc_40 (use{PtrOp} (LocInfoE loc_42 (!{PtrOp} (LocInfoE loc_43 ("list"))))) ;
        locinfo: loc_20 ;
        Goto "#2"
      ]> $
      <[ "#2" :=
        locinfo: loc_33 ;
        if{IntOp i32, None}: LocInfoE loc_33 ((LocInfoE loc_34 (use{PtrOp} (LocInfoE loc_35 ((LocInfoE loc_36 (!{PtrOp} (LocInfoE loc_37 ("l")))) at{struct_list} "next")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_38 (NULL)))
        then
        locinfo: loc_26 ;
          Goto "#3"
        else
        locinfo: loc_21 ;
          Goto "#4"
      ]> $
      <[ "#3" :=
        locinfo: loc_26 ;
        Goto "__cerb_continue0"
      ]> $
      <[ "#4" :=
        locinfo: loc_21 ;
        Return (LocInfoE loc_22 (use{PtrOp} (LocInfoE loc_23 ("l"))))
      ]> $
      <[ "#5" :=
        locinfo: loc_45 ;
        Return (LocInfoE loc_46 (NULL))
      ]> $
      <[ "#6" :=
        locinfo: loc_19 ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue0" :=
        locinfo: loc_27 ;
        LocInfoE loc_28 ("l") <-{ PtrOp }
          LocInfoE loc_29 (use{PtrOp} (LocInfoE loc_30 ((LocInfoE loc_31 (!{PtrOp} (LocInfoE loc_32 ("l")))) at{struct_list} "next"))) ;
        locinfo: loc_20 ;
        Goto "#2"
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_pop]. *)
  Definition impl_list_pop : function := {|
    f_args := [
      ("list", void*)
    ];
    f_local_vars := [
      ("l", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_57 ;
        LocInfoE loc_81 ("l") <-{ PtrOp }
          LocInfoE loc_82 (use{PtrOp} (LocInfoE loc_84 (!{PtrOp} (LocInfoE loc_85 ("list"))))) ;
        locinfo: loc_75 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_75 ((LocInfoE loc_76 (use{PtrOp} (LocInfoE loc_78 (!{PtrOp} (LocInfoE loc_79 ("list")))))) !={PtrOp, PtrOp, i32} (LocInfoE loc_80 (NULL)))
        then
        locinfo: loc_63 ;
          Goto "#2"
        else
        locinfo: loc_59 ;
          Goto "#3"
      ]> $
      <[ "#1" :=
        locinfo: loc_59 ;
        Return (LocInfoE loc_60 (use{PtrOp} (LocInfoE loc_61 ("l"))))
      ]> $
      <[ "#2" :=
        locinfo: loc_63 ;
        LocInfoE loc_65 (!{PtrOp} (LocInfoE loc_66 ("list"))) <-{ PtrOp }
          LocInfoE loc_67 (use{PtrOp} (LocInfoE loc_68 ((LocInfoE loc_69 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_70 (!{PtrOp} (LocInfoE loc_72 (!{PtrOp} (LocInfoE loc_73 ("list")))))))) at{struct_list} "next"))) ;
        locinfo: loc_59 ;
        Goto "#1"
      ]> $
      <[ "#3" :=
        locinfo: loc_59 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_push]. *)
  Definition impl_list_push (global_list_remove : loc): function := {|
    f_args := [
      ("list", void*);
      ("item", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_88 ;
        expr: (LocInfoE loc_88 (Call (LocInfoE loc_105 (global_list_remove)) [@{expr} LocInfoE loc_106 (use{PtrOp} (LocInfoE loc_107 ("list"))) ;
        LocInfoE loc_108 (use{PtrOp} (LocInfoE loc_109 ("item"))) ])) ;
        locinfo: loc_89 ;
        LocInfoE loc_96 ((LocInfoE loc_97 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_98 (!{PtrOp} (LocInfoE loc_99 ("item")))))) at{struct_list} "next") <-{ PtrOp }
          LocInfoE loc_100 (use{PtrOp} (LocInfoE loc_102 (!{PtrOp} (LocInfoE loc_103 ("list"))))) ;
        locinfo: loc_90 ;
        LocInfoE loc_92 (!{PtrOp} (LocInfoE loc_93 ("list"))) <-{ PtrOp }
          LocInfoE loc_94 (use{PtrOp} (LocInfoE loc_95 ("item"))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_chop]. *)
  Definition impl_list_chop : function := {|
    f_args := [
      ("list", void*)
    ];
    f_local_vars := [
      ("r", void*);
      ("l", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_183 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_183 ((LocInfoE loc_184 (use{PtrOp} (LocInfoE loc_186 (!{PtrOp} (LocInfoE loc_187 ("list")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_188 (NULL)))
        then
        locinfo: loc_180 ;
          Goto "#8"
        else
        locinfo: loc_170 ;
          Goto "#9"
      ]> $
      <[ "#1" :=
        locinfo: loc_170 ;
        if{IntOp i32, Some "#2"}: LocInfoE loc_170 ((LocInfoE loc_171 (use{PtrOp} (LocInfoE loc_172 ((LocInfoE loc_173 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_174 (!{PtrOp} (LocInfoE loc_176 (!{PtrOp} (LocInfoE loc_177 ("list")))))))) at{struct_list} "next")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_178 (NULL)))
        then
        locinfo: loc_155 ;
          Goto "#6"
        else
        locinfo: loc_116 ;
          Goto "#7"
      ]> $
      <[ "#2" :=
        locinfo: loc_116 ;
        LocInfoE loc_149 ("l") <-{ PtrOp }
          LocInfoE loc_150 (use{PtrOp} (LocInfoE loc_152 (!{PtrOp} (LocInfoE loc_153 ("list"))))) ;
        locinfo: loc_117 ;
        Goto "#3"
      ]> $
      <[ "#3" :=
        locinfo: loc_141 ;
        if{IntOp i32, None}: LocInfoE loc_141 ((LocInfoE loc_142 (use{PtrOp} (LocInfoE loc_143 ((LocInfoE loc_144 (!{PtrOp} (LocInfoE loc_145 ((LocInfoE loc_146 (!{PtrOp} (LocInfoE loc_147 ("l")))) at{struct_list} "next")))) at{struct_list} "next")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_148 (NULL)))
        then
        locinfo: loc_134 ;
          Goto "#4"
        else
        locinfo: loc_118 ;
          Goto "#5"
      ]> $
      <[ "#4" :=
        locinfo: loc_134 ;
        Goto "__cerb_continue1"
      ]> $
      <[ "#5" :=
        locinfo: loc_118 ;
        LocInfoE loc_127 ("r") <-{ PtrOp }
          LocInfoE loc_128 (use{PtrOp} (LocInfoE loc_129 ((LocInfoE loc_130 (!{PtrOp} (LocInfoE loc_131 ("l")))) at{struct_list} "next"))) ;
        locinfo: loc_119 ;
        LocInfoE loc_123 ((LocInfoE loc_124 (!{PtrOp} (LocInfoE loc_125 ("l")))) at{struct_list} "next") <-{ PtrOp }
          LocInfoE loc_126 (NULL) ;
        locinfo: loc_120 ;
        Return (LocInfoE loc_121 (use{PtrOp} (LocInfoE loc_122 ("r"))))
      ]> $
      <[ "#6" :=
        locinfo: loc_155 ;
        LocInfoE loc_164 ("l") <-{ PtrOp }
          LocInfoE loc_165 (use{PtrOp} (LocInfoE loc_167 (!{PtrOp} (LocInfoE loc_168 ("list"))))) ;
        locinfo: loc_156 ;
        LocInfoE loc_161 (!{PtrOp} (LocInfoE loc_162 ("list"))) <-{ PtrOp }
          LocInfoE loc_163 (NULL) ;
        locinfo: loc_157 ;
        Return (LocInfoE loc_158 (use{PtrOp} (LocInfoE loc_159 ("l"))))
      ]> $
      <[ "#7" :=
        locinfo: loc_116 ;
        Goto "#2"
      ]> $
      <[ "#8" :=
        locinfo: loc_180 ;
        Return (LocInfoE loc_181 (NULL))
      ]> $
      <[ "#9" :=
        locinfo: loc_170 ;
        Goto "#1"
      ]> $
      <[ "__cerb_continue1" :=
        locinfo: loc_135 ;
        LocInfoE loc_136 ("l") <-{ PtrOp }
          LocInfoE loc_137 (use{PtrOp} (LocInfoE loc_138 ((LocInfoE loc_139 (!{PtrOp} (LocInfoE loc_140 ("l")))) at{struct_list} "next"))) ;
        locinfo: loc_117 ;
        Goto "#3"
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_add]. *)
  Definition impl_list_add (global_list_remove global_list_tail : loc): function := {|
    f_args := [
      ("list", void*);
      ("item", void*)
    ];
    f_local_vars := [
      ("l", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_192 ;
        expr: (LocInfoE loc_192 (Call (LocInfoE loc_226 (global_list_remove)) [@{expr} LocInfoE loc_227 (use{PtrOp} (LocInfoE loc_228 ("list"))) ;
        LocInfoE loc_229 (use{PtrOp} (LocInfoE loc_230 ("item"))) ])) ;
        locinfo: loc_193 ;
        LocInfoE loc_220 ((LocInfoE loc_221 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_222 (!{PtrOp} (LocInfoE loc_223 ("item")))))) at{struct_list} "next") <-{ PtrOp }
          LocInfoE loc_224 (NULL) ;
        locinfo: loc_194 ;
        LocInfoE loc_214 ("l") <-{ PtrOp }
          LocInfoE loc_215 (Call (LocInfoE loc_217 (global_list_tail)) [@{expr} LocInfoE loc_218 (use{PtrOp} (LocInfoE loc_219 ("list"))) ]) ;
        locinfo: loc_210 ;
        if{IntOp i32, None}: LocInfoE loc_210 ((LocInfoE loc_211 (use{PtrOp} (LocInfoE loc_212 ("l")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_213 (NULL)))
        then
        locinfo: loc_197 ;
          Goto "#1"
        else
        locinfo: loc_204 ;
          Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_197 ;
        LocInfoE loc_199 (!{PtrOp} (LocInfoE loc_200 ("list"))) <-{ PtrOp }
          LocInfoE loc_201 (use{PtrOp} (LocInfoE loc_202 ("item"))) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_204 ;
        LocInfoE loc_205 ((LocInfoE loc_206 (!{PtrOp} (LocInfoE loc_207 ("l")))) at{struct_list} "next") <-{ PtrOp }
          LocInfoE loc_208 (use{PtrOp} (LocInfoE loc_209 ("item"))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_remove]. *)
  Definition impl_list_remove : function := {|
    f_args := [
      ("list", void*);
      ("item", void*)
    ];
    f_local_vars := [
      ("r", void*);
      ("l", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_304 ;
        if{IntOp i32, Some "#1"}: LocInfoE loc_304 ((LocInfoE loc_305 (use{PtrOp} (LocInfoE loc_307 (!{PtrOp} (LocInfoE loc_308 ("list")))))) ={PtrOp, PtrOp, i32} (LocInfoE loc_309 (NULL)))
        then
        locinfo: loc_301 ;
          Goto "#11"
        else
        locinfo: loc_235 ;
          Goto "#12"
      ]> $
      <[ "#1" :=
        locinfo: loc_235 ;
        LocInfoE loc_298 ("r") <-{ PtrOp } LocInfoE loc_299 (NULL) ;
        locinfo: loc_237 ;
        LocInfoE loc_293 ("l") <-{ PtrOp }
          LocInfoE loc_294 (use{PtrOp} (LocInfoE loc_296 (!{PtrOp} (LocInfoE loc_297 ("list"))))) ;
        locinfo: loc_238 ;
        Goto "#2"
      ]> $
      <[ "#10" :=
        locinfo: loc_241 ;
        Goto "#5"
      ]> $
      <[ "#11" :=
        locinfo: loc_301 ;
        Return (VOID)
      ]> $
      <[ "#12" :=
        locinfo: loc_235 ;
        Goto "#1"
      ]> $
      <[ "#2" :=
        locinfo: loc_289 ;
        if{IntOp i32, None}: LocInfoE loc_289 ((LocInfoE loc_290 (use{PtrOp} (LocInfoE loc_291 ("l")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_292 (NULL)))
        then
        locinfo: loc_284 ;
          Goto "#3"
        else
        Goto "#4"
      ]> $
      <[ "#3" :=
        locinfo: loc_284 ;
        if{IntOp i32, Some "#5"}: LocInfoE loc_284 ((LocInfoE loc_285 (use{PtrOp} (LocInfoE loc_286 ("l")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_287 (use{PtrOp} (LocInfoE loc_288 ("item")))))
        then
        locinfo: loc_279 ;
          Goto "#6"
        else
        locinfo: loc_241 ;
          Goto "#10"
      ]> $
      <[ "#4" :=
        Return (VOID)
      ]> $
      <[ "#5" :=
        locinfo: loc_241 ;
        LocInfoE loc_249 ("r") <-{ PtrOp }
          LocInfoE loc_250 (use{PtrOp} (LocInfoE loc_251 ("l"))) ;
        locinfo: loc_242 ;
        Goto "__cerb_continue2"
      ]> $
      <[ "#6" :=
        locinfo: loc_279 ;
        if{IntOp i32, Some "#7"}: LocInfoE loc_279 ((LocInfoE loc_280 (use{PtrOp} (LocInfoE loc_281 ("r")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_282 (NULL)))
        then
        locinfo: loc_262 ;
          Goto "#8"
        else
        locinfo: loc_271 ;
          Goto "#9"
      ]> $
      <[ "#7" :=
        locinfo: loc_254 ;
        LocInfoE loc_257 ((LocInfoE loc_258 (!{PtrOp} (LocInfoE loc_259 ("l")))) at{struct_list} "next") <-{ PtrOp }
          LocInfoE loc_260 (NULL) ;
        locinfo: loc_255 ;
        Return (VOID)
      ]> $
      <[ "#8" :=
        locinfo: loc_262 ;
        LocInfoE loc_264 (!{PtrOp} (LocInfoE loc_265 ("list"))) <-{ PtrOp }
          LocInfoE loc_266 (use{PtrOp} (LocInfoE loc_267 ((LocInfoE loc_268 (!{PtrOp} (LocInfoE loc_269 ("l")))) at{struct_list} "next"))) ;
        locinfo: loc_254 ;
        Goto "#7"
      ]> $
      <[ "#9" :=
        locinfo: loc_271 ;
        LocInfoE loc_272 ((LocInfoE loc_273 (!{PtrOp} (LocInfoE loc_274 ("r")))) at{struct_list} "next") <-{ PtrOp }
          LocInfoE loc_275 (use{PtrOp} (LocInfoE loc_276 ((LocInfoE loc_277 (!{PtrOp} (LocInfoE loc_278 ("l")))) at{struct_list} "next"))) ;
        locinfo: loc_254 ;
        Goto "#7"
      ]> $
      <[ "__cerb_continue2" :=
        locinfo: loc_243 ;
        LocInfoE loc_244 ("l") <-{ PtrOp }
          LocInfoE loc_245 (use{PtrOp} (LocInfoE loc_246 ((LocInfoE loc_247 (!{PtrOp} (LocInfoE loc_248 ("l")))) at{struct_list} "next"))) ;
        locinfo: loc_238 ;
        Goto "#2"
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_length]. *)
  Definition impl_list_length : function := {|
    f_args := [
      ("list", void*)
    ];
    f_local_vars := [
      ("l", void*);
      ("n", it_layout i32)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        "n" <-{ IntOp i32 } LocInfoE loc_343 (i2v 0 i32) ;
        locinfo: loc_315 ;
        LocInfoE loc_338 ("l") <-{ PtrOp }
          LocInfoE loc_339 (use{PtrOp} (LocInfoE loc_341 (!{PtrOp} (LocInfoE loc_342 ("list"))))) ;
        locinfo: loc_316 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_334 ;
        if{IntOp i32, None}: LocInfoE loc_334 ((LocInfoE loc_335 (use{PtrOp} (LocInfoE loc_336 ("l")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_337 (NULL)))
        then
        locinfo: loc_321 ;
          Goto "#2"
        else
        locinfo: loc_317 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_321 ;
        LocInfoE loc_329 ("n") <-{ IntOp i32 }
          LocInfoE loc_330 ((LocInfoE loc_331 (use{IntOp i32} (LocInfoE loc_332 ("n")))) +{IntOp i32, IntOp i32} (i2v 1 i32)) ;
        locinfo: loc_322 ;
        Goto "__cerb_continue3"
      ]> $
      <[ "#3" :=
        locinfo: loc_317 ;
        Return (LocInfoE loc_318 (use{IntOp i32} (LocInfoE loc_319 ("n"))))
      ]> $
      <[ "__cerb_continue3" :=
        locinfo: loc_323 ;
        LocInfoE loc_324 ("l") <-{ PtrOp }
          LocInfoE loc_325 (use{PtrOp} (LocInfoE loc_326 ((LocInfoE loc_327 (!{PtrOp} (LocInfoE loc_328 ("l")))) at{struct_list} "next"))) ;
        locinfo: loc_316 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_copy]. *)
  Definition impl_list_copy : function := {|
    f_args := [
      ("dest", void*);
      ("src", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_348 ;
        LocInfoE loc_350 (!{PtrOp} (LocInfoE loc_351 ("dest"))) <-{ PtrOp }
          LocInfoE loc_352 (use{PtrOp} (LocInfoE loc_354 (!{PtrOp} (LocInfoE loc_355 ("src"))))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_insert]. *)
  Definition impl_list_insert (global_list_push global_list_remove : loc): function := {|
    f_args := [
      ("list", void*);
      ("previtem", void*);
      ("newitem", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_392 ;
        if{IntOp i32, None}: LocInfoE loc_392 ((LocInfoE loc_393 (use{PtrOp} (LocInfoE loc_394 ("previtem")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_395 (NULL)))
        then
        locinfo: loc_360 ;
          Goto "#1"
        else
        locinfo: loc_368 ;
          Goto "#2"
      ]> $
      <[ "#1" :=
        locinfo: loc_360 ;
        expr: (LocInfoE loc_360 (Call (LocInfoE loc_362 (global_list_push)) [@{expr} LocInfoE loc_363 (use{PtrOp} (LocInfoE loc_364 ("list"))) ;
        LocInfoE loc_365 (use{PtrOp} (LocInfoE loc_366 ("newitem"))) ])) ;
        Return (VOID)
      ]> $
      <[ "#2" :=
        locinfo: loc_368 ;
        expr: (LocInfoE loc_368 (Call (LocInfoE loc_387 (global_list_remove)) [@{expr} LocInfoE loc_388 (use{PtrOp} (LocInfoE loc_389 ("list"))) ;
        LocInfoE loc_390 (use{PtrOp} (LocInfoE loc_391 ("newitem"))) ])) ;
        locinfo: loc_369 ;
        LocInfoE loc_377 ((LocInfoE loc_378 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_379 (!{PtrOp} (LocInfoE loc_380 ("newitem")))))) at{struct_list} "next") <-{ PtrOp }
          LocInfoE loc_381 (use{PtrOp} (LocInfoE loc_382 ((LocInfoE loc_383 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_384 (!{PtrOp} (LocInfoE loc_385 ("previtem")))))) at{struct_list} "next"))) ;
        locinfo: loc_370 ;
        LocInfoE loc_371 ((LocInfoE loc_372 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_373 (!{PtrOp} (LocInfoE loc_374 ("previtem")))))) at{struct_list} "next") <-{ PtrOp }
          LocInfoE loc_375 (use{PtrOp} (LocInfoE loc_376 ("newitem"))) ;
        Return (VOID)
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_item_next]. *)
  Definition impl_list_item_next : function := {|
    f_args := [
      ("item", void*)
    ];
    f_local_vars := [
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_398 ;
        Return (LocInfoE loc_399 (IfE (IntOp i32)
               (LocInfoE loc_400 ((LocInfoE loc_401 (use{PtrOp} (LocInfoE loc_402 ("item")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_403 (NULL))))
               (LocInfoE loc_404 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_404 (NULL))))
               (LocInfoE loc_405 (use{PtrOp} (LocInfoE loc_406 ((LocInfoE loc_407 (UnOp (CastOp $ PtrOp) (PtrOp) (LocInfoE loc_408 (!{PtrOp} (LocInfoE loc_409 ("item")))))) at{struct_list_hdr} "next"))))))
      ]> $∅
    )%E
  |}.

  (* Definition of function [list_contains]. *)
  Definition impl_list_contains : function := {|
    f_args := [
      ("list", void*);
      ("item", void*)
    ];
    f_local_vars := [
      ("l", void*)
    ];
    f_init := "#0";
    f_code := (
      <[ "#0" :=
        locinfo: loc_414 ;
        LocInfoE loc_440 ("l") <-{ PtrOp }
          LocInfoE loc_441 (use{PtrOp} (LocInfoE loc_443 (!{PtrOp} (LocInfoE loc_444 ("list"))))) ;
        locinfo: loc_415 ;
        Goto "#1"
      ]> $
      <[ "#1" :=
        locinfo: loc_436 ;
        if{IntOp i32, None}: LocInfoE loc_436 ((LocInfoE loc_437 (use{PtrOp} (LocInfoE loc_438 ("l")))) !={PtrOp, PtrOp, i32} (LocInfoE loc_439 (NULL)))
        then
        locinfo: loc_431 ;
          Goto "#2"
        else
        locinfo: loc_416 ;
          Goto "#3"
      ]> $
      <[ "#2" :=
        locinfo: loc_431 ;
        if{IntOp i32, Some "#4"}: LocInfoE loc_431 ((LocInfoE loc_432 (use{PtrOp} (LocInfoE loc_433 ("item")))) ={PtrOp, PtrOp, i32} (LocInfoE loc_434 (use{PtrOp} (LocInfoE loc_435 ("l")))))
        then
        locinfo: loc_428 ;
          Goto "#5"
        else
        locinfo: loc_420 ;
          Goto "#6"
      ]> $
      <[ "#3" :=
        locinfo: loc_416 ;
        Return (LocInfoE loc_417 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_417 (i2v 0 i32))))
      ]> $
      <[ "#4" :=
        locinfo: loc_420 ;
        Goto "__cerb_continue4"
      ]> $
      <[ "#5" :=
        locinfo: loc_428 ;
        Return (LocInfoE loc_429 (UnOp (CastOp $ BoolOp) (IntOp i32) (LocInfoE loc_429 (i2v 1 i32))))
      ]> $
      <[ "#6" :=
        locinfo: loc_420 ;
        Goto "#4"
      ]> $
      <[ "__cerb_continue4" :=
        locinfo: loc_421 ;
        LocInfoE loc_422 ("l") <-{ PtrOp }
          LocInfoE loc_423 (use{PtrOp} (LocInfoE loc_424 ((LocInfoE loc_425 (!{PtrOp} (LocInfoE loc_426 ("l")))) at{struct_list} "next"))) ;
        locinfo: loc_415 ;
        Goto "#1"
      ]> $∅
    )%E
  |}.
End code.
