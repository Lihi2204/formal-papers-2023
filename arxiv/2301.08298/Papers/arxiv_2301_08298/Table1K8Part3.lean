module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.Table1Extended

/-!
# Table 1 ($k = 8$) Discrete Grid Certificates (Part 3 of 3)
-/

public section

namespace Papers.arxiv_2301_08298

private def checkChunks (M fuel qStar cntStar qmin qmax : ℕ) :
    List (List (ℕ × ℕ × QCert)) → Bool
  | [] => true
  | c :: cs =>
      checkGridCert M fuel qStar cntStar qmin qmax c &&
        checkChunks M fuel qStar cntStar qmin qmax cs

private lemma checkChunks_cons (M fuel qStar cntStar qmin qmax : ℕ)
    (c : List (ℕ × ℕ × QCert)) (cs : List (List (ℕ × ℕ × QCert))) :
    checkChunks M fuel qStar cntStar qmin qmax (c :: cs) =
      (checkGridCert M fuel qStar cntStar qmin qmax c &&
        checkChunks M fuel qStar cntStar qmin qmax cs) := rfl

private lemma checkChunks_mem (M fuel qStar cntStar qmin qmax : ℕ)
    {chunks : List (List (ℕ × ℕ × QCert))} {a b : ℕ} {c : QCert}
    (hmem : ∃ ch ∈ chunks, (a, b, c) ∈ ch)
    (hchk : checkChunks M fuel qStar cntStar qmin qmax chunks = true) :
    checkQCert M fuel qStar cntStar a b qmin qmax c = true := by
  induction chunks with
  | nil => rcases hmem with ⟨_, h, _⟩; cases h
  | cons ch cs ih =>
    rw [checkChunks_cons, Bool.and_eq_true] at hchk
    rcases hmem with ⟨ch0, hmem0, hc⟩
    rcases List.mem_cons.mp hmem0 with rfl | htail
    · exact checkGridCert_mem hc hchk.1
    · exact ih ⟨ch0, htail, hc⟩ hchk.2

private lemma any_gridContains_mem {a b : ℕ} {chunks : List (List (ℕ × ℕ × QCert))}
    (h : chunks.any (gridContains a b) = true) :
    ∃ ch ∈ chunks, ∃ c : QCert, (a, b, c) ∈ ch := by
  rw [List.any_eq_true] at h
  obtain ⟨ch, hch, hmem⟩ := h
  obtain ⟨c, hc⟩ := gridContains_mem hmem
  exact ⟨ch, hch, c, hc⟩

private def k8CertsP3_0 : List (ℕ × ℕ × QCert) := [
  (42, 1, .node 342 (.node 300 (.leaf 192 300 18 6) (.leaf 301 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))),
  (42, 2, .node 342 (.node 276 (.leaf 192 276 17 1) (.leaf 277 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.leaf 532 824 29 4))),
  (42, 4, .node 315 (.node 243 (.leaf 192 243 16 1) (.leaf 244 315 18 1)) (.node 342 (.leaf 316
  342 19 1) (.node 528 (.leaf 343 528 23 0) (.leaf 529 824 29 7)))),
  (42, 5, .node 342 (.node 227 (.leaf 192 227 16 1) (.node 278 (.leaf 228 278 17 1) (.leaf 279 342
  19 1))) (.node 524 (.leaf 343 524 23 0) (.node 812 (.leaf 525 812 29 7) (.leaf 813 824 29 4)))),
  (42, 6, .node 315 (.node 216 (.leaf 192 216 15 1) (.node 255 (.leaf 217 255 16 6) (.leaf 256 315
  18 1))) (.node 515 (.node 342 (.leaf 316 342 19 1) (.leaf 343 515 23 0)) (.node 768 (.leaf 516
  768 28 7) (.leaf 769 824 29 4)))),
  (42, 16, .node 342 (.node 255 (.node 216 (.leaf 192 216 15 1) (.leaf 217 255 16 6)) (.node 315
  (.leaf 256 315 18 1) (.leaf 316 342 19 1))) (.node 627 (.node 468 (.leaf 343 468 22 0) (.leaf
  469 627 26 7)) (.node 818 (.leaf 628 818 29 7) (.leaf 819 824 29 4)))),
  (42, 17, .node 342 (.node 227 (.leaf 192 227 16 1) (.node 278 (.leaf 228 278 17 1) (.leaf 279
  342 19 1))) (.node 618 (.node 462 (.leaf 343 462 22 0) (.leaf 463 618 25 7)) (.node 816 (.leaf
  619 816 29 7) (.leaf 817 824 29 4)))),
  (42, 18, .node 342 (.node 243 (.leaf 192 243 16 1) (.node 315 (.leaf 244 315 18 1) (.leaf 316
  342 19 1))) (.node 627 (.node 462 (.leaf 343 462 22 0) (.leaf 463 627 26 7)) (.node 822 (.leaf
  628 822 29 7) (.leaf 823 824 29 4)))),
  (42, 20, .node 342 (.node 276 (.leaf 192 276 17 1) (.leaf 277 342 19 1)) (.node 467 (.leaf 343
  467 22 0) (.node 627 (.leaf 468 627 26 7) (.leaf 628 824 29 7)))) ]

private lemma k8CertsP3_0_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_0 = true := rfl

private def k8CertsP3_1 : List (ℕ × ℕ × QCert) := [
  (42, 21, .node 342 (.node 300 (.leaf 192 300 18 6) (.leaf 301 342 19 1)) (.node 468 (.leaf 343
  468 22 0) (.node 627 (.leaf 469 627 26 7) (.leaf 628 824 29 7)))),
  (42, 22, .node 342 (.node 315 (.leaf 192 315 18 1) (.leaf 316 342 19 1)) (.node 470 (.leaf 343
  470 22 0) (.node 627 (.leaf 471 627 26 7) (.leaf 628 824 29 4)))),
  (43, 0, .node 342 (.node 306 (.leaf 192 306 18 6) (.leaf 307 342 19 1)) (.node 566 (.leaf 343
  566 24 0) (.leaf 567 824 29 4))),
  (43, 1, .node 342 (.node 288 (.leaf 192 288 17 1) (.leaf 289 342 19 1)) (.node 555 (.leaf 343
  555 24 0) (.leaf 556 824 29 4))),
  (43, 4, .node 306 (.node 236 (.leaf 192 236 16 1) (.leaf 237 306 18 1)) (.node 342 (.leaf 307
  342 19 1) (.node 540 (.leaf 343 540 24 0) (.leaf 541 824 29 4)))),
  (43, 5, .node 335 (.node 216 (.leaf 192 216 15 1) (.node 258 (.leaf 217 258 17 1) (.leaf 259 335
  19 1))) (.node 342 (.leaf 336 342 19 1) (.node 540 (.leaf 343 540 24 0) (.leaf 541 824 29 7)))),
  (43, 16, .node 332 (.node 216 (.leaf 192 216 15 1) (.node 258 (.leaf 217 258 17 1) (.leaf 259
  332 19 1))) (.node 456 (.node 342 (.leaf 333 342 19 1) (.leaf 343 456 22 0)) (.node 623 (.leaf
  457 623 25 7) (.leaf 624 824 29 7)))),
  (43, 17, .node 342 (.node 236 (.leaf 192 236 16 1) (.node 306 (.leaf 237 306 18 1) (.leaf 307
  342 19 1))) (.node 618 (.node 452 (.leaf 343 452 22 0) (.leaf 453 618 25 7)) (.node 822 (.leaf
  619 822 29 7) (.leaf 823 824 29 4)))),
  (43, 20, .node 342 (.node 288 (.leaf 192 288 17 1) (.leaf 289 342 19 1)) (.node 462 (.leaf 343
  462 22 0) (.node 612 (.leaf 463 612 25 7) (.leaf 613 824 29 7)))),
  (43, 21, .node 342 (.node 306 (.leaf 192 306 18 6) (.leaf 307 342 19 1)) (.node 468 (.leaf 343
  468 22 0) (.node 623 (.leaf 469 623 25 7) (.leaf 624 824 29 7)))) ]

private lemma k8CertsP3_1_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_1 = true := rfl

private def k8CertsP3_2 : List (ℕ × ℕ × QCert) := [
  (44, 0, .node 342 (.node 300 (.leaf 192 300 18 1) (.leaf 301 342 19 1)) (.node 587 (.leaf 343
  587 25 0) (.leaf 588 824 29 4))),
  (44, 1, .node 342 (.node 276 (.leaf 192 276 17 1) (.leaf 277 342 19 1)) (.node 570 (.leaf 343
  570 24 0) (.leaf 571 824 29 4))),
  (44, 2, .node 342 (.node 258 (.leaf 192 258 17 1) (.leaf 259 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.leaf 559 824 29 4))),
  (44, 3, .node 332 (.node 240 (.leaf 192 240 16 1) (.leaf 241 332 19 6)) (.node 342 (.leaf 333
  342 19 1) (.node 552 (.leaf 343 552 24 0) (.leaf 553 824 29 4)))),
  (44, 4, .node 291 (.node 227 (.leaf 192 227 16 6) (.leaf 228 291 18 1)) (.node 342 (.leaf 292
  342 19 1) (.node 552 (.leaf 343 552 24 0) (.leaf 553 824 29 4)))),
  (44, 16, .node 342 (.node 227 (.leaf 192 227 16 6) (.node 291 (.leaf 228 291 18 1) (.leaf 292
  342 19 1))) (.node 447 (.leaf 343 447 22 0) (.node 612 (.leaf 448 612 25 7) (.leaf 613 824 29
  7)))),
  (44, 17, .node 342 (.node 240 (.leaf 192 240 16 1) (.node 315 (.leaf 241 315 18 6) (.leaf 316
  342 19 1))) (.node 603 (.node 447 (.leaf 343 447 22 0) (.leaf 448 603 25 7)) (.node 818 (.leaf
  604 818 29 8) (.leaf 819 824 29 4)))),
  (44, 18, .node 447 (.node 258 (.leaf 192 258 17 1) (.node 342 (.leaf 259 342 19 1) (.leaf 343
  447 22 0))) (.node 596 (.leaf 448 596 25 7) (.node 812 (.leaf 597 812 29 7) (.leaf 813 824 29
  4)))),
  (44, 19, .node 452 (.node 276 (.leaf 192 276 17 1) (.node 342 (.leaf 277 342 19 1) (.leaf 343
  452 22 0))) (.node 596 (.leaf 453 596 25 7) (.node 816 (.leaf 597 816 29 7) (.leaf 817 824 29
  4)))),
  (44, 20, .node 462 (.node 300 (.leaf 192 300 18 1) (.node 342 (.leaf 301 342 19 1) (.leaf 343
  462 22 0))) (.node 603 (.leaf 463 603 25 7) (.node 822 (.leaf 604 822 29 8) (.leaf 823 824 29
  4)))),
  (45, 0, .node 342 (.node 288 (.leaf 192 288 17 1) (.leaf 289 342 19 1)) (.node 588 (.leaf 343
  588 25 0) (.leaf 589 824 29 4))) ]

private lemma k8CertsP3_2_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_2 = true := rfl

private def k8CertsP3_3 : List (ℕ × ℕ × QCert) := [
  (45, 1, .node 342 (.node 270 (.leaf 192 270 17 6) (.leaf 271 342 19 1)) (.node 578 (.leaf 343
  578 25 0) (.leaf 579 824 29 4))),
  (45, 2, .node 342 (.node 251 (.leaf 192 251 16 6) (.leaf 252 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.leaf 559 824 29 4))),
  (45, 3, .node 332 (.node 236 (.leaf 192 236 16 6) (.leaf 237 332 19 6)) (.node 342 (.leaf 333
  342 19 1) (.node 555 (.leaf 343 555 24 0) (.leaf 556 824 29 4)))),
  (45, 16, .node 342 (.node 236 (.leaf 192 236 16 6) (.node 300 (.leaf 237 300 18 1) (.leaf 301
  342 19 1))) (.node 602 (.node 440 (.leaf 343 440 21 0) (.leaf 441 602 25 7)) (.node 822 (.leaf
  603 822 29 7) (.leaf 823 824 29 4)))),
  (45, 17, .node 342 (.node 251 (.leaf 192 251 16 6) (.node 326 (.leaf 252 326 19 1) (.leaf 327
  342 19 1))) (.node 591 (.node 440 (.leaf 343 440 21 0) (.leaf 441 591 25 7)) (.node 812 (.leaf
  592 812 29 7) (.leaf 813 824 29 4)))),
  (45, 18, .node 440 (.node 270 (.leaf 192 270 17 6) (.node 342 (.leaf 271 342 19 1) (.leaf 343
  440 21 0))) (.node 588 (.leaf 441 588 25 7) (.node 810 (.leaf 589 810 29 7) (.leaf 811 824 29
  4)))),
  (45, 19, .node 447 (.node 282 (.leaf 192 282 17 6) (.node 342 (.leaf 283 342 19 1) (.leaf 343
  447 22 0))) (.node 588 (.leaf 448 588 25 7) (.node 810 (.leaf 589 810 29 8) (.leaf 811 824 29
  4)))),
  (46, 0, .node 342 (.node 282 (.leaf 192 282 17 6) (.leaf 283 342 19 1)) (.node 591 (.leaf 343
  591 25 0) (.leaf 592 824 29 4))),
  (46, 1, .node 342 (.node 258 (.leaf 192 258 17 1) (.leaf 259 342 19 1)) (.node 587 (.leaf 343
  587 25 0) (.leaf 588 824 29 4))),
  (46, 2, .node 342 (.node 246 (.leaf 192 246 16 6) (.leaf 247 342 19 1)) (.node 566 (.leaf 343
  566 24 0) (.leaf 567 824 29 4))) ]

private lemma k8CertsP3_3_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_3 = true := rfl

private def k8CertsP3_4 : List (ℕ × ℕ × QCert) := [
  (46, 16, .node 342 (.node 243 (.leaf 192 243 16 6) (.node 303 (.leaf 244 303 18 1) (.leaf 304
  342 19 1))) (.node 591 (.node 438 (.leaf 343 438 21 0) (.leaf 439 591 25 7)) (.node 818 (.leaf
  592 818 29 7) (.leaf 819 824 29 4)))),
  (46, 17, .node 342 (.node 255 (.leaf 192 255 16 1) (.node 324 (.leaf 256 324 18 1) (.leaf 325
  342 19 1))) (.node 588 (.node 440 (.leaf 343 440 21 0) (.leaf 441 588 25 7)) (.node 812 (.leaf
  589 812 29 7) (.leaf 813 824 29 4)))),
  (46, 18, .node 440 (.node 267 (.leaf 192 267 17 1) (.node 342 (.leaf 268 342 19 1) (.leaf 343
  440 21 0))) (.node 587 (.leaf 441 587 25 7) (.node 803 (.leaf 588 803 29 7) (.leaf 804 824 29
  4)))),
  (47, 0, .node 342 (.node 278 (.leaf 192 278 17 1) (.leaf 279 342 19 1)) (.node 596 (.leaf 343
  596 25 0) (.leaf 597 824 29 4))),
  (47, 1, .node 342 (.node 258 (.leaf 192 258 17 1) (.leaf 259 342 19 1)) (.node 588 (.leaf 343
  588 25 0) (.leaf 589 824 29 4))),
  (47, 16, .node 342 (.node 242 (.leaf 192 242 16 6) (.node 300 (.leaf 243 300 18 1) (.leaf 301
  342 19 1))) (.node 588 (.node 440 (.leaf 343 440 21 0) (.leaf 441 588 25 7)) (.node 816 (.leaf
  589 816 29 7) (.leaf 817 824 29 4)))),
  (47, 17, .node 342 (.node 255 (.leaf 192 255 16 6) (.node 324 (.leaf 256 324 18 1) (.leaf 325
  342 19 1))) (.node 588 (.node 440 (.leaf 343 440 21 0) (.leaf 441 588 25 7)) (.node 816 (.leaf
  589 816 29 7) (.leaf 817 824 29 4)))),
  (48, 0, .node 342 (.node 278 (.leaf 192 278 17 6) (.leaf 279 342 19 1)) (.node 600 (.leaf 343
  600 25 0) (.leaf 601 824 29 4))),
  (48, 1, .node 342 (.node 258 (.leaf 192 258 17 1) (.leaf 259 342 19 1)) (.node 588 (.leaf 343
  588 25 0) (.leaf 589 824 29 4))),
  (48, 2, .node 342 (.node 246 (.leaf 192 246 16 6) (.leaf 247 342 19 1)) (.node 566 (.leaf 343
  566 24 0) (.leaf 567 824 29 4))) ]

private lemma k8CertsP3_4_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_4 = true := rfl

private def k8CertsP3_5 : List (ℕ × ℕ × QCert) := [
  (48, 3, .node 332 (.node 236 (.leaf 192 236 16 6) (.leaf 237 332 19 6)) (.node 342 (.leaf 333
  342 19 1) (.node 555 (.leaf 343 555 24 0) (.leaf 556 824 29 4)))),
  (48, 4, .node 291 (.node 227 (.leaf 192 227 16 6) (.leaf 228 291 18 1)) (.node 342 (.leaf 292
  342 19 1) (.node 552 (.leaf 343 552 24 0) (.leaf 553 824 29 4)))),
  (48, 5, .node 335 (.node 216 (.leaf 192 216 15 1) (.node 258 (.leaf 217 258 17 1) (.leaf 259 335
  19 1))) (.node 342 (.leaf 336 342 19 1) (.node 540 (.leaf 343 540 24 0) (.leaf 541 824 29 4)))),
  (48, 6, .node 315 (.node 216 (.leaf 192 216 15 1) (.node 255 (.leaf 217 255 16 6) (.leaf 256 315
  18 1))) (.node 342 (.leaf 316 342 19 1) (.node 524 (.leaf 343 524 23 0) (.leaf 525 824 29 7)))),
  (48, 7, .node 291 (.node 216 (.leaf 192 216 15 1) (.node 246 (.leaf 217 246 16 1) (.leaf 247 291
  18 1))) (.node 512 (.node 342 (.leaf 292 342 19 1) (.leaf 343 512 23 0)) (.node 792 (.leaf 513
  792 29 7) (.leaf 793 824 29 4)))),
  (48, 8, .node 278 (.node 216 (.leaf 192 216 15 1) (.node 243 (.leaf 217 243 16 3) (.leaf 244 278
  17 6))) (.node 498 (.node 342 (.leaf 279 342 19 1) (.leaf 343 498 23 0)) (.node 755 (.leaf 499
  755 28 7) (.leaf 756 824 29 4)))),
  (48, 9, .node 335 (.node 242 (.node 216 (.leaf 192 216 15 6) (.leaf 217 242 16 3)) (.node 276
  (.leaf 243 276 17 2) (.leaf 277 335 19 1))) (.node 488 (.node 342 (.leaf 336 342 19 1) (.leaf
  343 488 23 0)) (.node 723 (.leaf 489 723 27 7) (.leaf 724 824 29 4)))),
  (48, 10, .node 300 (.node 228 (.node 210 (.leaf 192 210 15 1) (.leaf 211 228 16 1)) (.node 258
  (.leaf 229 258 17 6) (.leaf 259 300 18 1))) (.node 474 (.node 342 (.leaf 301 342 19 1) (.leaf
  343 474 22 0)) (.node 699 (.leaf 475 699 27 7) (.leaf 700 824 29 4)))),
  (48, 11, .node 300 (.node 228 (.node 210 (.leaf 192 210 15 1) (.leaf 211 228 16 1)) (.node 258
  (.leaf 229 258 17 6) (.leaf 259 300 18 1))) (.node 462 (.node 342 (.leaf 301 342 19 1) (.leaf
  343 462 22 0)) (.node 668 (.leaf 463 668 26 7) (.leaf 669 824 29 4)))) ]

private lemma k8CertsP3_5_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_5 = true := rfl

private def k8CertsP3_6 : List (ℕ × ℕ × QCert) := [
  (48, 12, .node 335 (.node 243 (.node 216 (.leaf 192 216 15 1) (.leaf 217 243 16 3)) (.node 278
  (.leaf 244 278 17 6) (.leaf 279 335 19 6))) (.node 447 (.node 342 (.leaf 336 342 19 1) (.leaf
  343 447 22 0)) (.node 636 (.leaf 448 636 26 7) (.leaf 637 824 29 4)))),
  (48, 13, .node 288 (.node 216 (.leaf 192 216 15 1) (.node 246 (.leaf 217 246 16 3) (.leaf 247
  288 17 6))) (.node 440 (.node 342 (.leaf 289 342 19 1) (.leaf 343 440 21 0)) (.node 606 (.leaf
  441 606 25 7) (.leaf 607 824 29 4)))),
  (48, 14, .node 308 (.node 222 (.leaf 192 222 15 1) (.node 258 (.leaf 223 258 17 6) (.leaf 259
  308 18 1))) (.node 435 (.node 342 (.leaf 309 342 19 1) (.leaf 343 435 21 0)) (.node 588 (.leaf
  436 588 25 7) (.leaf 589 824 29 7)))),
  (48, 15, .node 342 (.node 272 (.node 227 (.leaf 192 227 16 1) (.leaf 228 272 17 1)) (.node 335
  (.leaf 273 335 19 1) (.leaf 336 342 19 1))) (.node 587 (.node 435 (.leaf 343 435 21 0) (.leaf
  436 587 25 7)) (.node 818 (.leaf 588 818 29 7) (.leaf 819 824 29 4)))),
  (48, 16, .node 342 (.node 240 (.leaf 192 240 16 1) (.node 300 (.leaf 241 300 18 1) (.leaf 301
  342 19 1))) (.node 588 (.node 440 (.leaf 343 440 21 0) (.leaf 441 588 25 7)) (.node 816 (.leaf
  589 816 29 7) (.leaf 817 824 29 4)))),
  (49, 0, .node 342 (.node 278 (.leaf 192 278 17 1) (.leaf 279 342 19 1)) (.node 596 (.leaf 343
  596 25 0) (.leaf 597 824 29 4))),
  (49, 1, .node 342 (.node 258 (.leaf 192 258 17 1) (.leaf 259 342 19 1)) (.node 587 (.leaf 343
  587 25 0) (.leaf 588 824 29 4))),
  (49, 2, .node 342 (.node 251 (.leaf 192 251 16 6) (.leaf 252 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.leaf 559 824 29 4))),
  (49, 3, .node 332 (.node 240 (.leaf 192 240 16 1) (.leaf 241 332 19 6)) (.node 342 (.leaf 333
  342 19 1) (.node 552 (.leaf 343 552 24 0) (.leaf 553 824 29 4)))),
  (49, 4, .node 306 (.node 236 (.leaf 192 236 16 1) (.leaf 237 306 18 1)) (.node 342 (.leaf 307
  342 19 1) (.node 540 (.leaf 343 540 24 0) (.leaf 541 824 29 4)))) ]

private lemma k8CertsP3_6_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_6 = true := rfl

private def k8CertsP3_7 : List (ℕ × ℕ × QCert) := [
  (49, 5, .node 278 (.node 227 (.leaf 192 227 16 1) (.leaf 228 278 17 1)) (.node 342 (.leaf 279
  342 19 1) (.node 524 (.leaf 343 524 23 0) (.leaf 525 824 29 4)))),
  (49, 6, .node 342 (.node 227 (.leaf 192 227 16 6) (.node 272 (.leaf 228 272 17 1) (.leaf 273 342
  19 1))) (.node 512 (.leaf 343 512 23 0) (.node 818 (.leaf 513 818 29 7) (.leaf 819 824 29 4)))),
  (49, 7, .node 312 (.node 224 (.leaf 192 224 15 6) (.node 258 (.leaf 225 258 17 1) (.leaf 259 312
  18 6))) (.node 498 (.node 342 (.leaf 313 342 19 1) (.leaf 343 498 23 0)) (.node 774 (.leaf 499
  774 28 7) (.leaf 775 824 29 4)))),
  (49, 8, .node 300 (.node 222 (.leaf 192 222 15 1) (.node 255 (.leaf 223 255 16 1) (.leaf 256 300
  18 1))) (.node 486 (.node 342 (.leaf 301 342 19 1) (.leaf 343 486 23 0)) (.node 740 (.leaf 487
  740 28 7) (.leaf 741 824 29 4)))),
  (49, 9, .node 336 (.node 246 (.node 218 (.leaf 192 218 15 1) (.leaf 219 246 16 1)) (.node 282
  (.leaf 247 282 17 1) (.leaf 283 336 19 1))) (.node 468 (.node 342 (.leaf 337 342 19 1) (.leaf
  343 468 22 0)) (.node 702 (.leaf 469 702 27 7) (.leaf 703 824 29 4)))),
  (49, 10, .node 326 (.node 242 (.node 216 (.leaf 192 216 15 1) (.leaf 217 242 16 6)) (.node 276
  (.leaf 243 276 17 1) (.leaf 277 326 19 1))) (.node 456 (.node 342 (.leaf 327 342 19 1) (.leaf
  343 456 22 0)) (.node 668 (.leaf 457 668 26 7) (.leaf 669 824 29 4)))),
  (49, 11, .node 330 (.node 246 (.node 218 (.leaf 192 218 15 6) (.leaf 219 246 16 1)) (.node 278
  (.leaf 247 278 17 1) (.leaf 279 330 19 1))) (.node 443 (.node 342 (.leaf 331 342 19 1) (.leaf
  343 443 22 0)) (.node 636 (.leaf 444 636 26 7) (.leaf 637 824 29 4)))),
  (49, 12, .node 332 (.node 246 (.node 218 (.leaf 192 218 15 1) (.leaf 219 246 16 1)) (.node 278
  (.leaf 247 278 17 1) (.leaf 279 332 19 1))) (.node 438 (.node 342 (.leaf 333 342 19 1) (.leaf
  343 438 21 0)) (.node 606 (.leaf 439 606 25 7) (.leaf 607 824 29 4)))) ]

private lemma k8CertsP3_7_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_7 = true := rfl

private def k8CertsP3_8 : List (ℕ × ℕ × QCert) := [
  (49, 13, .node 300 (.node 224 (.leaf 192 224 15 6) (.node 258 (.leaf 225 258 17 1) (.leaf 259
  300 18 1))) (.node 432 (.node 342 (.leaf 301 342 19 1) (.leaf 343 432 21 0)) (.node 588 (.leaf
  433 588 25 7) (.leaf 589 824 29 7)))),
  (49, 14, .node 342 (.node 267 (.node 227 (.leaf 192 227 16 1) (.leaf 228 267 17 6)) (.node 315
  (.leaf 268 315 18 1) (.leaf 316 342 19 1))) (.node 578 (.node 432 (.leaf 343 432 21 0) (.leaf
  433 578 25 7)) (.node 818 (.leaf 579 818 29 7) (.leaf 819 824 29 4)))),
  (49, 15, .node 342 (.node 278 (.node 236 (.leaf 192 236 16 1) (.leaf 237 278 17 1)) (.node 336
  (.leaf 279 336 19 1) (.leaf 337 342 19 1))) (.node 578 (.node 435 (.leaf 343 435 21 0) (.leaf
  436 578 25 7)) (.node 810 (.leaf 579 810 29 7) (.leaf 811 824 29 4)))),
  (50, 0, .node 342 (.node 282 (.leaf 192 282 17 6) (.leaf 283 342 19 1)) (.node 591 (.leaf 343
  591 25 0) (.leaf 592 824 29 4))),
  (50, 1, .node 342 (.node 270 (.leaf 192 270 17 6) (.leaf 271 342 19 1)) (.node 578 (.leaf 343
  578 25 0) (.leaf 579 824 29 4))),
  (50, 2, .node 342 (.node 258 (.leaf 192 258 17 1) (.leaf 259 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.leaf 559 824 29 4))),
  (50, 4, .node 315 (.node 243 (.leaf 192 243 16 1) (.leaf 244 315 18 1)) (.node 342 (.leaf 316
  342 19 1) (.node 528 (.leaf 343 528 23 0) (.leaf 529 824 29 4)))),
  (50, 5, .node 300 (.node 240 (.leaf 192 240 16 1) (.leaf 241 300 18 1)) (.node 342 (.leaf 301
  342 19 1) (.node 510 (.leaf 343 510 23 0) (.leaf 511 824 29 7)))),
  (50, 6, .node 342 (.node 240 (.leaf 192 240 16 1) (.node 291 (.leaf 241 291 18 6) (.leaf 292 342
  19 1))) (.node 495 (.leaf 343 495 23 0) (.node 792 (.leaf 496 792 29 7) (.leaf 793 824 29 4)))),
  (50, 8, .node 323 (.node 228 (.leaf 192 228 16 1) (.node 267 (.leaf 229 267 17 1) (.leaf 268 323
  18 6))) (.node 462 (.node 342 (.leaf 324 342 19 1) (.leaf 343 462 22 0)) (.node 708 (.leaf 463
  708 27 7) (.leaf 709 824 29 4)))) ]

private lemma k8CertsP3_8_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_8 = true := rfl

private def k8CertsP3_9 : List (ℕ × ℕ × QCert) := [
  (50, 9, .node 315 (.node 228 (.leaf 192 228 16 6) (.node 267 (.leaf 229 267 17 1) (.leaf 268 315
  18 1))) (.node 447 (.node 342 (.leaf 316 342 19 1) (.leaf 343 447 22 0)) (.node 668 (.leaf 448
  668 26 7) (.leaf 669 824 29 4)))),
  (50, 10, .node 303 (.node 227 (.leaf 192 227 16 1) (.node 258 (.leaf 228 258 17 1) (.leaf 259
  303 18 1))) (.node 440 (.node 342 (.leaf 304 342 19 1) (.leaf 343 440 21 0)) (.node 650 (.leaf
  441 650 26 7) (.leaf 651 824 29 4)))),
  (50, 12, .node 300 (.node 227 (.leaf 192 227 16 1) (.node 258 (.leaf 228 258 17 1) (.leaf 259
  300 18 1))) (.node 432 (.node 342 (.leaf 301 342 19 1) (.leaf 343 432 21 0)) (.node 591 (.leaf
  433 591 25 7) (.leaf 592 824 29 4)))),
  (50, 13, .node 323 (.node 236 (.leaf 192 236 16 1) (.node 272 (.leaf 237 272 17 1) (.leaf 273
  323 18 1))) (.node 432 (.node 342 (.leaf 324 342 19 1) (.leaf 343 432 21 0)) (.node 588 (.leaf
  433 588 25 7) (.leaf 589 824 29 7)))),
  (50, 14, .node 342 (.node 282 (.node 240 (.leaf 192 240 16 1) (.leaf 241 282 17 6)) (.node 336
  (.leaf 283 336 19 1) (.leaf 337 342 19 1))) (.node 578 (.node 432 (.leaf 343 432 21 0) (.leaf
  433 578 25 7)) (.node 816 (.leaf 579 816 29 7) (.leaf 817 824 29 4)))),
  (51, 0, .node 342 (.node 288 (.leaf 192 288 17 1) (.leaf 289 342 19 1)) (.node 588 (.leaf 343
  588 25 0) (.leaf 589 824 29 4))),
  (51, 1, .node 342 (.node 276 (.leaf 192 276 17 1) (.leaf 277 342 19 1)) (.node 570 (.leaf 343
  570 24 0) (.leaf 571 824 29 4))),
  (51, 4, .node 336 (.node 255 (.leaf 192 255 16 1) (.leaf 256 336 19 1)) (.node 342 (.leaf 337
  342 19 1) (.node 510 (.leaf 343 510 23 0) (.leaf 511 824 29 4)))),
  (51, 5, .node 342 (.node 251 (.leaf 192 251 16 6) (.node 323 (.leaf 252 323 18 1) (.leaf 324 342
  19 1))) (.node 495 (.leaf 343 495 23 0) (.node 818 (.leaf 496 818 29 7) (.leaf 819 824 29 4)))) ]

private lemma k8CertsP3_9_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_9 = true := rfl

private def k8CertsP3_10 : List (ℕ × ℕ × QCert) := [
  (51, 8, .node 342 (.node 240 (.leaf 192 240 16 1) (.node 290 (.leaf 241 290 18 1) (.leaf 291 342
  19 1))) (.node 447 (.leaf 343 447 22 0) (.node 687 (.leaf 448 687 27 7) (.leaf 688 824 29 4)))),
  (51, 9, .node 342 (.node 240 (.leaf 192 240 16 6) (.node 288 (.leaf 241 288 17 1) (.leaf 289 342
  19 1))) (.node 440 (.leaf 343 440 21 0) (.node 668 (.leaf 441 668 26 7) (.leaf 669 824 29 4)))),
  (51, 12, .node 330 (.node 240 (.leaf 192 240 16 1) (.node 278 (.leaf 241 278 17 1) (.leaf 279
  330 19 1))) (.node 431 (.node 342 (.leaf 331 342 19 1) (.leaf 343 431 21 0)) (.node 591 (.leaf
  432 591 25 7) (.leaf 592 824 29 4)))),
  (51, 13, .node 336 (.node 243 (.leaf 192 243 16 6) (.node 288 (.leaf 244 288 17 1) (.leaf 289
  336 19 1))) (.node 431 (.node 342 (.leaf 337 342 19 1) (.leaf 343 431 21 0)) (.node 588 (.leaf
  432 588 25 7) (.leaf 589 824 29 7)))),
  (52, 0, .node 342 (.node 300 (.leaf 192 300 18 1) (.leaf 301 342 19 1)) (.node 587 (.leaf 343
  587 25 0) (.leaf 588 824 29 4))),
  (52, 1, .node 342 (.node 288 (.leaf 192 288 17 1) (.leaf 289 342 19 1)) (.node 555 (.leaf 343
  555 24 0) (.leaf 556 824 29 4))),
  (52, 2, .node 342 (.node 276 (.leaf 192 276 17 1) (.leaf 277 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.leaf 532 824 29 4))),
  (52, 3, .node 342 (.node 272 (.leaf 192 272 17 1) (.leaf 273 342 19 1)) (.node 512 (.leaf 343
  512 23 0) (.leaf 513 824 29 4))),
  (52, 4, .node 342 (.node 267 (.leaf 192 267 17 1) (.leaf 268 342 19 1)) (.node 495 (.leaf 343
  495 23 0) (.leaf 496 824 29 7))),
  (52, 8, .node 342 (.node 243 (.leaf 192 243 16 1) (.node 306 (.leaf 244 306 18 6) (.leaf 307 342
  19 1))) (.node 440 (.leaf 343 440 21 0) (.node 678 (.leaf 441 678 27 7) (.leaf 679 824 29 4)))),
  (52, 9, .node 342 (.node 243 (.leaf 192 243 16 1) (.node 300 (.leaf 244 300 18 1) (.leaf 301 342
  19 1))) (.node 431 (.leaf 343 431 21 0) (.node 636 (.leaf 432 636 26 7) (.leaf 637 824 29 4)))) ]

private lemma k8CertsP3_10_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_10 = true := rfl

private def k8CertsP3_11 : List (ℕ × ℕ × QCert) := [
  (52, 10, .node 342 (.node 243 (.leaf 192 243 16 1) (.node 300 (.leaf 244 300 18 6) (.leaf 301
  342 19 1))) (.node 431 (.leaf 343 431 21 0) (.node 623 (.leaf 432 623 25 7) (.leaf 624 824 29
  4)))),
  (52, 11, .node 342 (.node 243 (.leaf 192 243 16 1) (.node 300 (.leaf 244 300 18 6) (.leaf 301
  342 19 1))) (.node 432 (.leaf 343 432 21 0) (.node 603 (.leaf 433 603 25 7) (.leaf 604 824 29
  4)))),
  (52, 12, .node 342 (.node 243 (.leaf 192 243 16 1) (.node 300 (.leaf 244 300 18 1) (.leaf 301
  342 19 1))) (.node 431 (.leaf 343 431 21 0) (.node 591 (.leaf 432 591 25 7) (.leaf 592 824 29
  7)))),
  (53, 0, .node 342 (.node 306 (.leaf 192 306 18 6) (.leaf 307 342 19 1)) (.node 566 (.leaf 343
  566 24 0) (.leaf 567 824 29 4))),
  (53, 1, .node 342 (.node 300 (.leaf 192 300 18 6) (.leaf 301 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))),
  (53, 2, .node 342 (.node 288 (.leaf 192 288 17 6) (.leaf 289 342 19 1)) (.node 528 (.leaf 343
  528 23 0) (.leaf 529 824 29 4))),
  (53, 3, .node 342 (.node 278 (.leaf 192 278 17 6) (.leaf 279 342 19 1)) (.node 506 (.leaf 343
  506 23 0) (.leaf 507 824 29 4))),
  (53, 8, .node 342 (.node 255 (.leaf 192 255 16 6) (.node 324 (.leaf 256 324 18 1) (.leaf 325 342
  19 1))) (.node 432 (.leaf 343 432 21 0) (.node 650 (.leaf 433 650 26 7) (.leaf 651 824 29 4)))),
  (53, 9, .node 342 (.node 251 (.leaf 192 251 16 6) (.node 312 (.leaf 252 312 18 6) (.leaf 313 342
  19 1))) (.node 432 (.leaf 343 432 21 0) (.node 627 (.leaf 433 627 26 7) (.leaf 628 824 29 4)))),
  (53, 10, .node 342 (.node 246 (.leaf 192 246 16 1) (.node 303 (.leaf 247 303 18 1) (.leaf 304
  342 19 1))) (.node 431 (.leaf 343 431 21 0) (.node 606 (.leaf 432 606 25 7) (.leaf 607 824 29
  4)))),
  (53, 11, .node 342 (.node 246 (.leaf 192 246 16 1) (.node 303 (.leaf 247 303 18 1) (.leaf 304
  342 19 1))) (.node 426 (.leaf 343 426 21 0) (.node 588 (.leaf 427 588 25 7) (.leaf 589 824 29
  7)))) ]

private lemma k8CertsP3_11_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_11 = true := rfl

private def k8CertsP3_12 : List (ℕ × ℕ × QCert) := [
  (54, 0, .node 342 (.node 315 (.leaf 192 315 18 1) (.leaf 316 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.leaf 559 824 29 4))),
  (54, 1, .node 342 (.node 306 (.leaf 192 306 18 1) (.leaf 307 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.leaf 532 824 29 4))),
  (54, 2, .node 342 (.node 300 (.leaf 192 300 18 6) (.leaf 301 342 19 1)) (.node 507 (.leaf 343
  507 23 0) (.leaf 508 824 29 4))),
  (54, 8, .node 342 (.node 258 (.leaf 192 258 17 6) (.node 332 (.leaf 259 332 19 1) (.leaf 333 342
  19 1))) (.node 440 (.leaf 343 440 21 0) (.node 650 (.leaf 441 650 26 7) (.leaf 651 824 29 4)))),
  (54, 9, .node 342 (.node 255 (.leaf 192 255 16 1) (.node 326 (.leaf 256 326 19 1) (.leaf 327 342
  19 1))) (.node 435 (.leaf 343 435 21 0) (.node 623 (.leaf 436 623 25 7) (.leaf 624 824 29 4)))),
  (54, 10, .node 342 (.node 251 (.leaf 192 251 16 1) (.node 315 (.leaf 252 315 18 1) (.leaf 316
  342 19 1))) (.node 431 (.leaf 343 431 21 0) (.node 602 (.leaf 432 602 25 7) (.leaf 603 824 29
  7)))),
  (55, 0, .node 342 (.node 330 (.leaf 192 330 19 1) (.leaf 331 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))),
  (55, 1, .node 342 (.node 312 (.leaf 192 312 18 1) (.leaf 313 342 19 1)) (.node 528 (.leaf 343
  528 23 0) (.leaf 529 824 29 4))),
  (55, 8, .node 342 (.node 258 (.leaf 192 258 17 1) (.node 336 (.leaf 259 336 19 1) (.leaf 337 342
  19 1))) (.node 443 (.leaf 343 443 22 0) (.node 636 (.leaf 444 636 26 7) (.leaf 637 824 29 4)))),
  (55, 9, .node 342 (.node 258 (.leaf 192 258 17 6) (.node 336 (.leaf 259 336 19 1) (.leaf 337 342
  19 1))) (.node 440 (.leaf 343 440 21 0) (.node 612 (.leaf 441 612 25 7) (.leaf 613 824 29 4)))),
  (56, 0, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))),
  (56, 1, .node 342 (.node 324 (.leaf 192 324 18 6) (.leaf 325 342 19 1)) (.node 528 (.leaf 343
  528 23 0) (.leaf 529 824 29 4))) ]

private lemma k8CertsP3_12_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_12 = true := rfl

private def k8CertsP3_13 : List (ℕ × ℕ × QCert) := [
  (56, 2, .node 342 (.node 306 (.leaf 192 306 18 1) (.leaf 307 342 19 1)) (.node 507 (.leaf 343
  507 23 0) (.leaf 508 824 29 4))),
  (56, 3, .node 342 (.node 291 (.leaf 192 291 18 1) (.leaf 292 342 19 1)) (.node 495 (.leaf 343
  495 23 0) (.leaf 496 824 29 7))),
  (56, 4, .node 342 (.node 282 (.leaf 192 282 17 6) (.leaf 283 342 19 1)) (.node 486 (.leaf 343
  486 23 0) (.node 795 (.leaf 487 795 29 7) (.leaf 796 824 29 4)))),
  (56, 5, .node 342 (.node 272 (.leaf 192 272 17 1) (.leaf 273 342 19 1)) (.node 480 (.leaf 343
  480 22 0) (.node 762 (.leaf 481 762 28 7) (.leaf 763 824 29 4)))),
  (56, 6, .node 342 (.node 267 (.leaf 192 267 17 1) (.leaf 268 342 19 1)) (.node 468 (.leaf 343
  468 22 0) (.node 702 (.leaf 469 702 27 7) (.leaf 703 824 29 4)))),
  (56, 7, .node 342 (.node 258 (.leaf 192 258 17 1) (.leaf 259 342 19 1)) (.node 467 (.leaf 343
  467 22 0) (.node 678 (.leaf 468 678 27 7) (.leaf 679 824 29 4)))),
  (56, 8, .node 342 (.node 258 (.leaf 192 258 17 1) (.leaf 259 342 19 1)) (.node 452 (.leaf 343
  452 22 0) (.node 632 (.leaf 453 632 26 7) (.leaf 633 824 29 4)))),
  (57, 0, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))),
  (57, 1, .node 342 (.node 324 (.leaf 192 324 18 1) (.leaf 325 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.leaf 532 824 29 4))),
  (57, 2, .node 342 (.node 306 (.leaf 192 306 18 6) (.leaf 307 342 19 1)) (.node 524 (.leaf 343
  524 23 0) (.leaf 525 824 29 4))),
  (57, 3, .node 342 (.node 291 (.leaf 192 291 18 1) (.leaf 292 342 19 1)) (.node 510 (.leaf 343
  510 23 0) (.leaf 511 824 29 4))),
  (57, 4, .node 342 (.node 278 (.leaf 192 278 17 1) (.leaf 279 342 19 1)) (.node 498 (.leaf 343
  498 23 0) (.node 795 (.leaf 499 795 29 7) (.leaf 796 824 29 4)))),
  (57, 5, .node 342 (.node 272 (.leaf 192 272 17 1) (.leaf 273 342 19 1)) (.node 486 (.leaf 343
  486 23 0) (.node 740 (.leaf 487 740 28 7) (.leaf 741 824 29 4)))) ]

private lemma k8CertsP3_13_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_13 = true := rfl

private def k8CertsP3_14 : List (ℕ × ℕ × QCert) := [
  (57, 6, .node 342 (.node 272 (.leaf 192 272 17 1) (.leaf 273 342 19 1)) (.node 480 (.leaf 343
  480 22 0) (.node 702 (.leaf 481 702 27 7) (.leaf 703 824 29 4)))),
  (57, 7, .node 342 (.node 270 (.leaf 192 270 17 1) (.leaf 271 342 19 1)) (.node 474 (.leaf 343
  474 22 0) (.node 675 (.leaf 475 675 26 7) (.leaf 676 824 29 4)))),
  (58, 0, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.leaf 559 824 29 4))),
  (58, 1, .node 342 (.node 323 (.leaf 192 323 18 6) (.leaf 324 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))),
  (58, 2, .node 342 (.node 303 (.leaf 192 303 18 1) (.leaf 304 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.leaf 532 824 29 4))),
  (58, 4, .node 342 (.node 288 (.leaf 192 288 17 6) (.leaf 289 342 19 1)) (.node 510 (.leaf 343
  510 23 0) (.node 795 (.leaf 511 795 29 7) (.leaf 796 824 29 4)))),
  (58, 5, .node 342 (.node 276 (.leaf 192 276 17 1) (.leaf 277 342 19 1)) (.node 506 (.leaf 343
  506 23 0) (.node 756 (.leaf 507 756 28 7) (.leaf 757 824 29 4)))),
  (58, 6, .node 342 (.node 272 (.leaf 192 272 17 1) (.leaf 273 342 19 1)) (.node 495 (.leaf 343
  495 23 0) (.node 702 (.leaf 496 702 27 7) (.leaf 703 824 29 4)))),
  (59, 0, .node 342 (.node 332 (.leaf 192 332 19 1) (.leaf 333 342 19 1)) (.node 570 (.leaf 343
  570 24 0) (.leaf 571 824 29 4))),
  (59, 1, .node 342 (.node 312 (.leaf 192 312 18 1) (.leaf 313 342 19 1)) (.node 555 (.leaf 343
  555 24 0) (.leaf 556 824 29 4))),
  (59, 4, .node 342 (.node 290 (.leaf 192 290 18 1) (.leaf 291 342 19 1)) (.node 522 (.leaf 343
  522 23 0) (.node 786 (.leaf 523 786 29 7) (.leaf 787 824 29 4)))),
  (59, 5, .node 342 (.node 282 (.leaf 192 282 17 1) (.leaf 283 342 19 1)) (.node 512 (.leaf 343
  512 23 0) (.node 738 (.leaf 513 738 28 7) (.leaf 739 824 29 4)))),
  (60, 0, .node 342 (.node 326 (.leaf 192 326 19 1) (.leaf 327 342 19 1)) (.node 587 (.leaf 343
  587 25 0) (.leaf 588 824 29 4))) ]

private lemma k8CertsP3_14_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_14 = true := rfl

private def k8CertsP3_15 : List (ℕ × ℕ × QCert) := [
  (60, 1, .node 342 (.node 324 (.leaf 192 324 18 6) (.leaf 325 342 19 1)) (.node 570 (.leaf 343
  570 24 0) (.leaf 571 824 29 4))),
  (60, 2, .node 342 (.node 315 (.leaf 192 315 18 1) (.leaf 316 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))),
  (60, 3, .node 342 (.node 306 (.leaf 192 306 18 1) (.leaf 307 342 19 1)) (.node 546 (.leaf 343
  546 24 0) (.node 822 (.leaf 547 822 29 7) (.leaf 823 824 29 4)))),
  (60, 4, .node 342 (.node 300 (.leaf 192 300 18 1) (.leaf 301 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.node 771 (.leaf 532 771 28 7) (.leaf 772 824 29 4)))),
  (61, 0, .node 342 (.leaf 192 342 19 1) (.node 591 (.leaf 343 591 25 0) (.leaf 592 824 29 4))),
  (61, 1, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 578 (.leaf 343
  578 25 0) (.leaf 579 824 29 4))),
  (61, 2, .node 342 (.node 324 (.leaf 192 324 18 1) (.leaf 325 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.leaf 559 824 29 7))),
  (61, 3, .node 342 (.node 312 (.leaf 192 312 18 1) (.leaf 313 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.node 803 (.leaf 553 803 29 7) (.leaf 804 824 29 4)))),
  (62, 0, .node 342 (.leaf 192 342 19 1) (.node 600 (.leaf 343 600 25 0) (.leaf 601 824 29 4))),
  (62, 1, .node 342 (.leaf 192 342 19 1) (.node 588 (.leaf 343 588 25 0) (.leaf 589 824 29 4))),
  (62, 2, .node 342 (.node 326 (.leaf 192 326 19 1) (.leaf 327 342 19 1)) (.node 575 (.leaf 343
  575 24 0) (.leaf 576 824 29 7))),
  (63, 0, .node 342 (.leaf 192 342 19 1) (.node 603 (.leaf 343 603 25 0) (.leaf 604 824 29 4))),
  (63, 1, .node 342 (.leaf 192 342 19 1) (.node 588 (.leaf 343 588 25 0) (.leaf 589 824 29 4))),
  (64, 0, .node 342 (.leaf 192 342 19 1) (.node 603 (.leaf 343 603 25 0) (.leaf 604 824 29 4))) ]

private lemma k8CertsP3_15_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP3_15 = true := rfl

private def k8ChunksPart3 : List (List (ℕ × ℕ × QCert)) := [
  k8CertsP3_0, k8CertsP3_1, k8CertsP3_2, k8CertsP3_3, k8CertsP3_4, k8CertsP3_5, k8CertsP3_6,
  k8CertsP3_7, k8CertsP3_8, k8CertsP3_9, k8CertsP3_10, k8CertsP3_11, k8CertsP3_12, k8CertsP3_13,
  k8CertsP3_14, k8CertsP3_15 ]

private lemma k8ChunksPart3_valid :
    checkChunks 128 7 343 920 192 824 k8ChunksPart3 = true := by
  dsimp [k8ChunksPart3]
  rw [checkChunks_cons, k8CertsP3_0_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_1_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_2_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_3_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_4_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_5_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_6_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_7_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_8_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_9_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_10_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_11_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_12_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_13_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_14_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP3_15_valid, Bool.true_and]
  rfl

private def k8CoversPart3 : Bool :=
  (List.range 23).all fun da ↦
    let a := 42 + da
    (List.range (65 - a)).all fun b ↦
      if ((a == 42 && 1 ≤ b) || (43 ≤ a && a ≤ 64)) && isApproxGrid 7 a b then
        k8ChunksPart3.any (gridContains a b)
      else true

private lemma k8CoversPart3_valid : k8CoversPart3 = true := rfl

/-- Certified $k = 8$ `QCert` optimality check for Part 3 grid points:
`(a = 42 ∧ 1 ≤ b) ∨ (43 ≤ a ∧ a ≤ 64)`. -/
theorem k8Part3_checkQCert {a b : ℕ}
    (hdom : (a = 42 ∧ 1 ≤ b) ∨ (43 ≤ a ∧ a ≤ 64))
    (hab : a + b ≤ 64) (hgrid : isApproxGrid 7 a b = true) :
    ∃ c, checkQCert 128 7 343 920 a b 192 824 c = true := by
  have hcov := k8CoversPart3_valid
  dsimp [k8CoversPart3] at hcov
  simp only [List.all_eq_true, List.mem_range] at hcov
  have hda : a - 42 < 23 := by omega
  have ha_eq : 42 + (a - 42) = a := by omega
  have hb : b < 65 - (42 + (a - 42)) := by omega
  have h1 := hcov (a - 42) hda b hb
  rw [ha_eq] at h1
  have hcond : ((((a == 42 && decide (1 ≤ b)) || (decide (43 ≤ a) && decide (a ≤ 64))) &&
      isApproxGrid 7 a b)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨?_, hgrid⟩
    rcases hdom with ⟨rfl, hb1⟩ | ⟨ha1, ha2⟩
    · exact Or.inl ⟨rfl, hb1⟩
    · exact Or.inr ⟨ha1, ha2⟩
  simp only [hcond, ↓reduceIte] at h1
  obtain ⟨ch, hch, c, hmem⟩ := any_gridContains_mem h1
  exact ⟨c, checkChunks_mem 128 7 343 920 192 824 ⟨ch, hch, hmem⟩ k8ChunksPart3_valid⟩

end Papers.arxiv_2301_08298
