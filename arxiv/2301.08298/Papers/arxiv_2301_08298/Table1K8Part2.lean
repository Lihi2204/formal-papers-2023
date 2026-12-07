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
# Table 1 ($k = 8$) Discrete Grid Certificates (Part 2 of 3)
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

private def k8CertsP2_0 : List (ℕ × ℕ × QCert) := [
  (34, 14, .node 371 (.node 276 (.node 222 (.leaf 192 222 15 1) (.node 251 (.leaf 223 251 16 1)
  (.leaf 252 276 17 1))) (.node 324 (.node 300 (.leaf 277 300 18 1) (.leaf 301 324 18 1)) (.node
  342 (.leaf 325 342 19 1) (.leaf 343 371 20 0)))) (.node 522 (.node 435 (.node 399 (.leaf 372 399
  20 7) (.leaf 400 435 21 7)) (.node 474 (.leaf 436 474 22 7) (.leaf 475 522 23 7))) (.node 687
  (.node 587 (.leaf 523 587 25 7) (.leaf 588 687 27 8)) (.node 822 (.leaf 688 822 29 7) (.leaf 823
  824 29 4))))),
  (34, 16, .node 371 (.node 276 (.node 222 (.leaf 192 222 15 1) (.node 251 (.leaf 223 251 16 1)
  (.leaf 252 276 17 1))) (.node 324 (.node 300 (.leaf 277 300 18 1) (.leaf 301 324 18 1)) (.node
  342 (.leaf 325 342 19 1) (.leaf 343 371 20 0)))) (.node 522 (.node 435 (.node 399 (.leaf 372 399
  20 7) (.leaf 400 435 21 7)) (.node 474 (.leaf 436 474 22 7) (.leaf 475 522 23 7))) (.node 683
  (.node 587 (.leaf 523 587 25 7) (.leaf 588 683 27 7)) (.node 816 (.leaf 684 816 29 7) (.leaf 817
  824 29 4))))),
  (34, 17, .node 372 (.node 290 (.node 224 (.leaf 192 224 15 6) (.node 258 (.leaf 225 258 17 1)
  (.leaf 259 290 18 1))) (.node 323 (.leaf 291 323 18 1) (.node 342 (.leaf 324 342 19 1) (.leaf
  343 372 20 0)))) (.node 480 (.node 402 (.leaf 373 402 21 4) (.node 438 (.leaf 403 438 21 7)
  (.leaf 439 480 22 7))) (.node 627 (.node 542 (.leaf 481 542 24 7) (.leaf 543 627 26 5)) (.node
  740 (.leaf 628 740 28 7) (.leaf 741 824 29 4))))) ]

private lemma k8CertsP2_0_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_0 = true := rfl

private def k8CertsP2_1 : List (ℕ × ℕ × QCert) := [
  (34, 18, .node 378 (.node 300 (.node 227 (.leaf 192 227 16 1) (.node 258 (.leaf 228 258 17 1)
  (.leaf 259 300 18 6))) (.node 336 (.leaf 301 336 19 1) (.node 342 (.leaf 337 342 19 1) (.leaf
  343 378 20 0)))) (.node 498 (.node 411 (.leaf 379 411 21 4) (.node 447 (.leaf 412 447 22 4)
  (.leaf 448 498 23 7))) (.node 675 (.node 566 (.leaf 499 566 24 7) (.leaf 567 675 26 7)) (.node
  792 (.leaf 676 792 29 7) (.leaf 793 824 29 4))))),
  (34, 20, .node 399 (.node 300 (.node 243 (.leaf 192 243 16 1) (.leaf 244 300 18 6)) (.node 342
  (.leaf 301 342 19 1) (.leaf 343 399 20 0))) (.node 531 (.node 462 (.leaf 400 462 22 7) (.leaf
  463 531 24 7)) (.node 650 (.leaf 532 650 26 7) (.node 767 (.leaf 651 767 28 7) (.leaf 768 824 29
  4))))),
  (34, 21, .node 416 (.node 312 (.node 251 (.leaf 192 251 16 6) (.leaf 252 312 18 6)) (.node 342
  (.leaf 313 342 19 1) (.leaf 343 416 21 0))) (.node 591 (.node 488 (.leaf 417 488 23 7) (.leaf
  489 591 25 7)) (.node 720 (.leaf 592 720 27 7) (.leaf 721 824 29 7)))),
  (34, 22, .node 435 (.node 332 (.node 258 (.leaf 192 258 17 6) (.leaf 259 332 19 1)) (.node 342
  (.leaf 333 342 19 1) (.leaf 343 435 21 0))) (.node 660 (.node 531 (.leaf 436 531 24 4) (.leaf
  532 660 26 7)) (.node 776 (.leaf 661 776 28 7) (.leaf 777 824 29 4)))),
  (34, 24, .node 468 (.node 267 (.leaf 192 267 17 1) (.node 342 (.leaf 268 342 19 1) (.leaf 343
  468 22 0))) (.node 618 (.leaf 469 618 25 7) (.node 756 (.leaf 619 756 28 7) (.leaf 757 824 29
  4)))) ]

private lemma k8CertsP2_1_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_1 = true := rfl

private def k8CertsP2_2 : List (ℕ × ℕ × QCert) := [
  (34, 25, .node 486 (.node 272 (.leaf 192 272 17 1) (.node 342 (.leaf 273 342 19 1) (.leaf 343
  486 23 0))) (.node 656 (.leaf 487 656 26 7) (.node 792 (.leaf 657 792 29 7) (.leaf 793 824 29
  4)))),
  (34, 26, .node 342 (.node 288 (.leaf 192 288 17 6) (.leaf 289 342 19 1)) (.node 510 (.leaf 343
  510 23 0) (.node 687 (.leaf 511 687 27 7) (.leaf 688 824 29 7)))),
  (34, 28, .node 342 (.node 315 (.leaf 192 315 18 1) (.leaf 316 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.node 762 (.leaf 553 762 28 7) (.leaf 763 824 29 4)))),
  (34, 29, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 578 (.leaf 343
  578 25 0) (.node 792 (.leaf 579 792 29 7) (.leaf 793 824 29 4)))),
  (34, 30, .node 342 (.leaf 192 342 19 1) (.node 600 (.leaf 343 600 25 0) (.leaf 601 824 29 7))),
  (35, 0, .node 342 (.leaf 192 342 19 1) (.node 591 (.leaf 343 591 25 0) (.leaf 592 824 29 4))),
  (35, 1, .node 342 (.node 324 (.leaf 192 324 18 6) (.leaf 325 342 19 1)) (.node 570 (.leaf 343
  570 24 0) (.leaf 571 824 29 4))),
  (35, 4, .node 342 (.node 278 (.leaf 192 278 17 1) (.leaf 279 342 19 1)) (.node 498 (.leaf 343
  498 23 0) (.node 702 (.leaf 499 702 27 7) (.leaf 703 824 29 4)))),
  (35, 5, .node 342 (.node 272 (.leaf 192 272 17 1) (.leaf 273 342 19 1)) (.node 480 (.leaf 343
  480 22 0) (.node 660 (.leaf 481 660 26 7) (.leaf 661 824 29 4)))) ]

private lemma k8CertsP2_2_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_2 = true := rfl

private def k8CertsP2_3 : List (ℕ × ℕ × QCert) := [
  (35, 8, .node 342 (.node 255 (.leaf 192 255 16 6) (.node 324 (.leaf 256 324 18 1) (.leaf 325 342
  19 1))) (.node 540 (.node 431 (.leaf 343 431 21 0) (.leaf 432 540 24 7)) (.node 702 (.leaf 541
  702 27 8) (.leaf 703 824 29 4)))),
  (35, 9, .node 411 (.node 300 (.node 243 (.leaf 192 243 16 1) (.leaf 244 300 18 1)) (.node 342
  (.leaf 301 342 19 1) (.leaf 343 411 21 0))) (.node 623 (.node 495 (.leaf 412 495 23 7) (.leaf
  496 623 25 8)) (.node 786 (.leaf 624 786 29 8) (.leaf 787 824 29 4)))),
  (35, 12, .node 342 (.node 246 (.node 218 (.leaf 192 218 15 1) (.leaf 219 246 16 1)) (.node 278
  (.leaf 247 278 17 1) (.node 324 (.leaf 279 324 18 1) (.leaf 325 342 19 1)))) (.node 506 (.node
  387 (.leaf 343 387 20 0) (.node 438 (.leaf 388 438 21 7) (.leaf 439 506 23 7))) (.node 596
  (.leaf 507 596 25 7) (.node 732 (.leaf 597 732 28 7) (.leaf 733 824 29 4))))),
  (35, 13, .node 380 (.node 276 (.node 216 (.leaf 192 216 15 1) (.node 246 (.leaf 217 246 16 3)
  (.leaf 247 276 17 1))) (.node 308 (.leaf 277 308 18 1) (.node 342 (.leaf 309 342 19 1) (.leaf
  343 380 20 0)))) (.node 552 (.node 426 (.leaf 381 426 21 4) (.node 480 (.leaf 427 480 22 7)
  (.leaf 481 552 24 7))) (.node 650 (.leaf 553 650 26 7) (.node 810 (.leaf 651 810 29 8) (.leaf
  811 824 29 4))))),
  (35, 16, .node 380 (.node 276 (.node 216 (.leaf 192 216 15 1) (.node 246 (.leaf 217 246 16 3)
  (.leaf 247 276 17 1))) (.node 308 (.leaf 277 308 18 1) (.node 342 (.leaf 309 342 19 1) (.leaf
  343 380 20 0)))) (.node 552 (.node 426 (.leaf 381 426 21 4) (.node 480 (.leaf 427 480 22 7)
  (.leaf 481 552 24 7))) (.node 650 (.leaf 553 650 26 7) (.node 786 (.leaf 651 786 29 8) (.leaf
  787 824 29 4))))) ]

private lemma k8CertsP2_3_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_3 = true := rfl

private def k8CertsP2_4 : List (ℕ × ℕ × QCert) := [
  (35, 17, .node 342 (.node 246 (.node 218 (.leaf 192 218 15 1) (.leaf 219 246 16 1)) (.node 278
  (.leaf 247 278 17 1) (.node 324 (.leaf 279 324 18 1) (.leaf 325 342 19 1)))) (.node 506 (.node
  387 (.leaf 343 387 20 0) (.node 438 (.leaf 388 438 21 7) (.leaf 439 506 23 7))) (.node 596
  (.leaf 507 596 25 7) (.node 720 (.leaf 597 720 27 7) (.leaf 721 824 29 4))))),
  (35, 20, .node 411 (.node 300 (.node 243 (.leaf 192 243 16 1) (.leaf 244 300 18 1)) (.node 342
  (.leaf 301 342 19 1) (.leaf 343 411 21 0))) (.node 623 (.node 495 (.leaf 412 495 23 7) (.leaf
  496 623 25 8)) (.node 755 (.leaf 624 755 28 8) (.leaf 756 824 29 4)))),
  (35, 21, .node 431 (.node 324 (.node 255 (.leaf 192 255 16 6) (.leaf 256 324 18 1)) (.node 342
  (.leaf 325 342 19 1) (.leaf 343 431 21 0))) (.node 678 (.node 540 (.leaf 432 540 24 7) (.leaf
  541 678 27 7)) (.node 816 (.leaf 679 816 29 7) (.leaf 817 824 29 4)))),
  (35, 24, .node 480 (.node 272 (.leaf 192 272 17 1) (.node 342 (.leaf 273 342 19 1) (.leaf 343
  480 22 0))) (.node 650 (.leaf 481 650 26 7) (.node 792 (.leaf 651 792 29 7) (.leaf 793 824 29
  4)))),
  (35, 25, .node 342 (.node 278 (.leaf 192 278 17 1) (.leaf 279 342 19 1)) (.node 498 (.leaf 343
  498 23 0) (.node 678 (.leaf 499 678 27 7) (.leaf 679 824 29 7)))),
  (35, 28, .node 342 (.node 324 (.leaf 192 324 18 6) (.leaf 325 342 19 1)) (.node 570 (.leaf 343
  570 24 0) (.node 783 (.leaf 571 783 28 7) (.leaf 784 824 29 4)))),
  (35, 29, .node 591 (.node 342 (.leaf 192 342 19 1) (.leaf 343 591 25 0)) (.node 818 (.leaf 592
  818 29 7) (.leaf 819 824 29 4))) ]

private lemma k8CertsP2_4_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_4 = true := rfl

private def k8CertsP2_5 : List (ℕ × ℕ × QCert) := [
  (36, 0, .node 342 (.node 326 (.leaf 192 326 19 1) (.leaf 327 342 19 1)) (.node 587 (.leaf 343
  587 25 0) (.leaf 588 824 29 4))),
  (36, 1, .node 342 (.node 312 (.leaf 192 312 18 1) (.leaf 313 342 19 1)) (.node 555 (.leaf 343
  555 24 0) (.leaf 556 824 29 4))),
  (36, 2, .node 342 (.node 303 (.leaf 192 303 18 1) (.leaf 304 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.node 803 (.leaf 532 803 29 7) (.leaf 804 824 29 4)))),
  (36, 3, .node 342 (.node 291 (.leaf 192 291 18 1) (.leaf 292 342 19 1)) (.node 510 (.leaf 343
  510 23 0) (.node 756 (.leaf 511 756 28 7) (.leaf 757 824 29 4)))),
  (36, 4, .node 342 (.node 282 (.leaf 192 282 17 6) (.leaf 283 342 19 1)) (.node 486 (.leaf 343
  486 23 0) (.node 708 (.leaf 487 708 27 7) (.leaf 709 824 29 4)))),
  (36, 8, .node 342 (.node 243 (.leaf 192 243 16 1) (.node 306 (.leaf 244 306 18 6) (.leaf 307 342
  19 1))) (.node 548 (.node 432 (.leaf 343 432 21 0) (.leaf 433 548 24 7)) (.node 731 (.leaf 549
  731 28 7) (.leaf 732 824 29 4)))),
  (36, 9, .node 342 (.node 240 (.leaf 192 240 16 6) (.node 288 (.leaf 241 288 17 1) (.leaf 289 342
  19 1))) (.node 510 (.node 416 (.leaf 343 416 21 0) (.leaf 417 510 23 7)) (.node 660 (.leaf 511
  660 26 7) (.leaf 661 824 29 7)))),
  (36, 10, .node 342 (.node 258 (.node 227 (.leaf 192 227 16 1) (.leaf 228 258 17 1)) (.node 303
  (.leaf 259 303 18 1) (.leaf 304 342 19 1))) (.node 488 (.node 408 (.leaf 343 408 21 0) (.leaf
  409 488 23 7)) (.node 603 (.leaf 489 603 25 7) (.node 771 (.leaf 604 771 28 7) (.leaf 772 824 29
  4))))) ]

private lemma k8CertsP2_5_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_5 = true := rfl

private def k8CertsP2_6 : List (ℕ × ℕ × QCert) := [
  (36, 11, .node 342 (.node 246 (.node 218 (.leaf 192 218 15 6) (.leaf 219 246 16 1)) (.node 278
  (.leaf 247 278 17 1) (.node 330 (.leaf 279 330 19 1) (.leaf 331 342 19 1)))) (.node 470 (.node
  398 (.leaf 343 398 20 0) (.leaf 399 470 22 7)) (.node 570 (.leaf 471 570 24 7) (.node 720 (.leaf
  571 720 27 7) (.leaf 721 824 29 4))))),
  (36, 12, .node 342 (.node 243 (.node 216 (.leaf 192 216 15 1) (.leaf 217 243 16 3)) (.node 278
  (.leaf 244 278 17 6) (.node 324 (.leaf 279 324 18 1) (.leaf 325 342 19 1)))) (.node 467 (.node
  396 (.leaf 343 396 20 0) (.leaf 397 467 22 7)) (.node 566 (.leaf 468 566 24 7) (.node 699 (.leaf
  567 699 27 8) (.leaf 700 824 29 4))))),
  (36, 16, .node 342 (.node 243 (.node 216 (.leaf 192 216 15 1) (.leaf 217 243 16 3)) (.node 278
  (.leaf 244 278 17 6) (.node 324 (.leaf 279 324 18 1) (.leaf 325 342 19 1)))) (.node 467 (.node
  396 (.leaf 343 396 20 0) (.leaf 397 467 22 7)) (.node 566 (.leaf 468 566 24 7) (.node 683 (.leaf
  567 683 27 8) (.leaf 684 824 29 7))))),
  (36, 17, .node 342 (.node 246 (.node 218 (.leaf 192 218 15 6) (.leaf 219 246 16 1)) (.node 278
  (.leaf 247 278 17 1) (.node 330 (.leaf 279 330 19 1) (.leaf 331 342 19 1)))) (.node 470 (.node
  398 (.leaf 343 398 20 0) (.leaf 399 470 22 7)) (.node 570 (.leaf 471 570 24 7) (.node 687 (.leaf
  571 687 27 7) (.leaf 688 824 29 7))))),
  (36, 18, .node 342 (.node 258 (.node 227 (.leaf 192 227 16 1) (.leaf 228 258 17 1)) (.node 303
  (.leaf 259 303 18 1) (.leaf 304 342 19 1))) (.node 488 (.node 408 (.leaf 343 408 21 0) (.leaf
  409 488 23 7)) (.node 596 (.leaf 489 596 25 7) (.node 726 (.leaf 597 726 27 7) (.leaf 727 824 29
  4))))) ]

private lemma k8CertsP2_6_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_6 = true := rfl

private def k8CertsP2_7 : List (ℕ × ℕ × QCert) := [
  (36, 19, .node 416 (.node 288 (.node 240 (.leaf 192 240 16 6) (.leaf 241 288 17 1)) (.node 342
  (.leaf 289 342 19 1) (.leaf 343 416 21 0))) (.node 632 (.node 510 (.leaf 417 510 23 7) (.leaf
  511 632 26 7)) (.node 771 (.leaf 633 771 28 7) (.leaf 772 824 29 4)))),
  (36, 20, .node 342 (.node 243 (.leaf 192 243 16 1) (.node 306 (.leaf 244 306 18 6) (.leaf 307
  342 19 1))) (.node 548 (.node 432 (.leaf 343 432 21 0) (.leaf 433 548 24 7)) (.node 687 (.leaf
  549 687 27 7) (.leaf 688 824 29 7)))),
  (36, 24, .node 342 (.node 282 (.leaf 192 282 17 6) (.leaf 283 342 19 1)) (.node 486 (.leaf 343
  486 23 0) (.node 668 (.leaf 487 668 26 7) (.leaf 669 824 29 7)))),
  (36, 25, .node 342 (.node 291 (.leaf 192 291 18 1) (.leaf 292 342 19 1)) (.node 510 (.leaf 343
  510 23 0) (.node 702 (.leaf 511 702 27 7) (.leaf 703 824 29 4)))),
  (36, 26, .node 342 (.node 303 (.leaf 192 303 18 1) (.leaf 304 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.node 728 (.leaf 532 728 27 7) (.leaf 729 824 29 4)))),
  (36, 27, .node 342 (.node 312 (.leaf 192 312 18 1) (.leaf 313 342 19 1)) (.node 555 (.leaf 343
  555 24 0) (.node 768 (.leaf 556 768 28 7) (.leaf 769 824 29 4)))),
  (36, 28, .node 342 (.node 326 (.leaf 192 326 19 1) (.leaf 327 342 19 1)) (.node 587 (.leaf 343
  587 25 0) (.node 816 (.leaf 588 816 29 7) (.leaf 817 824 29 4)))),
  (37, 0, .node 342 (.node 332 (.leaf 192 332 19 1) (.leaf 333 342 19 1)) (.node 570 (.leaf 343
  570 24 0) (.leaf 571 824 29 4))),
  (37, 1, .node 342 (.node 323 (.leaf 192 323 18 6) (.leaf 324 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))) ]

private lemma k8CertsP2_7_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_7 = true := rfl

private def k8CertsP2_8 : List (ℕ × ℕ × QCert) := [
  (37, 2, .node 342 (.node 306 (.leaf 192 306 18 6) (.leaf 307 342 19 1)) (.node 524 (.leaf 343
  524 23 0) (.node 812 (.leaf 525 812 29 7) (.leaf 813 824 29 4)))),
  (37, 3, .node 342 (.node 291 (.leaf 192 291 18 1) (.leaf 292 342 19 1)) (.node 495 (.leaf 343
  495 23 0) (.node 756 (.leaf 496 756 28 8) (.leaf 757 824 29 4)))),
  (37, 8, .node 342 (.node 240 (.leaf 192 240 16 1) (.node 290 (.leaf 241 290 18 1) (.leaf 291 342
  19 1))) (.node 576 (.node 438 (.leaf 343 438 21 0) (.leaf 439 576 24 7)) (.node 776 (.leaf 577
  776 28 7) (.leaf 777 824 29 4)))),
  (37, 9, .node 342 (.node 267 (.node 228 (.leaf 192 228 16 6) (.leaf 229 267 17 1)) (.node 315
  (.leaf 268 315 18 1) (.leaf 316 342 19 1))) (.node 546 (.node 426 (.leaf 343 426 21 0) (.leaf
  427 546 24 7)) (.node 723 (.leaf 547 723 27 7) (.leaf 724 824 29 4)))),
  (37, 10, .node 326 (.node 242 (.node 216 (.leaf 192 216 15 1) (.leaf 217 242 16 6)) (.node 276
  (.leaf 243 276 17 1) (.leaf 277 326 19 1))) (.node 416 (.node 342 (.leaf 327 342 19 1) (.leaf
  343 416 21 0)) (.node 515 (.leaf 417 515 23 7) (.node 668 (.leaf 516 668 26 7) (.leaf 669 824 29
  4))))),
  (37, 11, .node 342 (.node 228 (.node 210 (.leaf 192 210 15 1) (.leaf 211 228 16 1)) (.node 258
  (.leaf 229 258 17 6) (.node 300 (.leaf 259 300 18 1) (.leaf 301 342 19 1)))) (.node 498 (.node
  408 (.leaf 343 408 21 0) (.leaf 409 498 23 7)) (.node 636 (.leaf 499 636 26 7) (.node 818 (.leaf
  637 818 29 7) (.leaf 819 824 29 4))))),
  (37, 16, .node 342 (.node 228 (.node 210 (.leaf 192 210 15 1) (.leaf 211 228 16 1)) (.node 258
  (.leaf 229 258 17 6) (.node 300 (.leaf 259 300 18 1) (.leaf 301 342 19 1)))) (.node 498 (.node
  408 (.leaf 343 408 21 0) (.leaf 409 498 23 7)) (.node 623 (.leaf 499 623 25 7) (.node 771 (.leaf
  624 771 28 8) (.leaf 772 824 29 4))))) ]

private lemma k8CertsP2_8_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_8 = true := rfl

private def k8CertsP2_9 : List (ℕ × ℕ × QCert) := [
  (37, 17, .node 342 (.node 242 (.node 216 (.leaf 192 216 15 1) (.leaf 217 242 16 6)) (.node 276
  (.leaf 243 276 17 1) (.node 326 (.leaf 277 326 19 1) (.leaf 327 342 19 1)))) (.node 515 (.node
  416 (.leaf 343 416 21 0) (.leaf 417 515 23 7)) (.node 636 (.leaf 516 636 26 7) (.node 786 (.leaf
  637 786 29 8) (.leaf 787 824 29 4))))),
  (37, 18, .node 342 (.node 267 (.node 228 (.leaf 192 228 16 6) (.leaf 229 267 17 1)) (.node 315
  (.leaf 268 315 18 1) (.leaf 316 342 19 1))) (.node 546 (.node 426 (.leaf 343 426 21 0) (.leaf
  427 546 24 7)) (.node 678 (.leaf 547 678 27 7) (.leaf 679 824 29 7)))),
  (37, 19, .node 342 (.node 240 (.leaf 192 240 16 1) (.node 290 (.leaf 241 290 18 1) (.leaf 291
  342 19 1))) (.node 558 (.node 438 (.leaf 343 438 21 0) (.leaf 439 558 24 7)) (.node 702 (.leaf
  559 702 27 7) (.leaf 703 824 29 4)))),
  (37, 24, .node 342 (.node 291 (.leaf 192 291 18 1) (.leaf 292 342 19 1)) (.node 495 (.leaf 343
  495 23 0) (.node 678 (.leaf 496 678 27 7) (.leaf 679 824 29 4)))),
  (37, 25, .node 342 (.node 306 (.leaf 192 306 18 6) (.leaf 307 342 19 1)) (.node 524 (.leaf 343
  524 23 0) (.node 722 (.leaf 525 722 27 7) (.leaf 723 824 29 4)))),
  (37, 26, .node 342 (.node 323 (.leaf 192 323 18 6) (.leaf 324 342 19 1)) (.node 546 (.leaf 343
  546 24 0) (.node 762 (.leaf 547 762 28 7) (.leaf 763 824 29 4)))),
  (37, 27, .node 342 (.node 332 (.leaf 192 332 19 1) (.leaf 333 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.node 776 (.leaf 559 776 28 7) (.leaf 777 824 29 4)))),
  (38, 0, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.leaf 559 824 29 4))) ]

private lemma k8CertsP2_9_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_9 = true := rfl

private def k8CertsP2_10 : List (ℕ × ℕ × QCert) := [
  (38, 1, .node 342 (.node 324 (.leaf 192 324 18 1) (.leaf 325 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.leaf 532 824 29 4))),
  (38, 2, .node 342 (.node 306 (.leaf 192 306 18 1) (.leaf 307 342 19 1)) (.node 507 (.leaf 343
  507 23 0) (.node 803 (.leaf 508 803 29 7) (.leaf 804 824 29 4)))),
  (38, 8, .node 342 (.node 267 (.node 228 (.leaf 192 228 16 1) (.leaf 229 267 17 1)) (.node 323
  (.leaf 268 323 18 6) (.leaf 324 342 19 1))) (.node 602 (.node 447 (.leaf 343 447 22 0) (.leaf
  448 602 25 7)) (.node 818 (.leaf 603 818 29 7) (.leaf 819 824 29 4)))),
  (38, 9, .node 336 (.node 246 (.node 218 (.leaf 192 218 15 1) (.leaf 219 246 16 1)) (.node 282
  (.leaf 247 282 17 1) (.leaf 283 336 19 1))) (.node 440 (.node 342 (.leaf 337 342 19 1) (.leaf
  343 440 21 0)) (.node 587 (.leaf 441 587 25 7) (.node 786 (.leaf 588 786 29 7) (.leaf 787 824 29
  4))))),
  (38, 10, .node 300 (.node 228 (.node 210 (.leaf 192 210 15 1) (.leaf 211 228 16 1)) (.node 258
  (.leaf 229 258 17 6) (.leaf 259 300 18 1))) (.node 435 (.node 342 (.leaf 301 342 19 1) (.leaf
  343 435 21 0)) (.node 558 (.leaf 436 558 24 7) (.node 728 (.leaf 559 728 27 7) (.leaf 729 824 29
  4))))),
  (38, 16, .node 300 (.node 228 (.node 210 (.leaf 192 210 15 1) (.leaf 211 228 16 1)) (.node 258
  (.leaf 229 258 17 6) (.leaf 259 300 18 1))) (.node 435 (.node 342 (.leaf 301 342 19 1) (.leaf
  343 435 21 0)) (.node 552 (.leaf 436 552 24 7) (.node 687 (.leaf 553 687 27 7) (.leaf 688 824 29
  4))))),
  (38, 17, .node 336 (.node 246 (.node 218 (.leaf 192 218 15 1) (.leaf 219 246 16 1)) (.node 282
  (.leaf 247 282 17 1) (.leaf 283 336 19 1))) (.node 440 (.node 342 (.leaf 337 342 19 1) (.leaf
  343 440 21 0)) (.node 558 (.leaf 441 558 24 7) (.node 708 (.leaf 559 708 27 7) (.leaf 709 824 29
  4))))) ]

private lemma k8CertsP2_10_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_10 = true := rfl

private def k8CertsP2_11 : List (ℕ × ℕ × QCert) := [
  (38, 18, .node 342 (.node 267 (.node 228 (.leaf 192 228 16 1) (.leaf 229 267 17 1)) (.node 323
  (.leaf 268 323 18 6) (.leaf 324 342 19 1))) (.node 576 (.node 447 (.leaf 343 447 22 0) (.leaf
  448 576 24 7)) (.node 726 (.leaf 577 726 27 7) (.leaf 727 824 29 4)))),
  (38, 24, .node 342 (.node 306 (.leaf 192 306 18 1) (.leaf 307 342 19 1)) (.node 506 (.leaf 343
  506 23 0) (.node 699 (.leaf 507 699 27 7) (.leaf 700 824 29 4)))),
  (38, 25, .node 342 (.node 324 (.leaf 192 324 18 1) (.leaf 325 342 19 1)) (.node 522 (.leaf 343
  522 23 0) (.node 723 (.leaf 523 723 27 7) (.leaf 724 824 29 4)))),
  (38, 26, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 542 (.leaf 343
  542 24 0) (.node 762 (.leaf 543 762 28 7) (.leaf 763 824 29 4)))),
  (39, 0, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))),
  (39, 1, .node 342 (.node 324 (.leaf 192 324 18 6) (.leaf 325 342 19 1)) (.node 528 (.leaf 343
  528 23 0) (.leaf 529 824 29 4))),
  (39, 8, .node 300 (.node 222 (.leaf 192 222 15 1) (.node 255 (.leaf 223 255 16 1) (.leaf 256 300
  18 1))) (.node 467 (.node 342 (.leaf 301 342 19 1) (.leaf 343 467 22 0)) (.node 636 (.leaf 468
  636 26 7) (.leaf 637 824 29 4)))),
  (39, 9, .node 335 (.node 242 (.node 216 (.leaf 192 216 15 6) (.leaf 217 242 16 3)) (.node 276
  (.leaf 243 276 17 2) (.leaf 277 335 19 1))) (.node 452 (.node 342 (.leaf 336 342 19 1) (.leaf
  343 452 22 0)) (.node 606 (.leaf 453 606 25 7) (.node 818 (.leaf 607 818 29 7) (.leaf 819 824 29
  4))))) ]

private lemma k8CertsP2_11_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_11 = true := rfl

private def k8CertsP2_12 : List (ℕ × ℕ × QCert) := [
  (39, 16, .node 335 (.node 242 (.node 216 (.leaf 192 216 15 6) (.leaf 217 242 16 3)) (.node 276
  (.leaf 243 276 17 2) (.leaf 277 335 19 1))) (.node 452 (.node 342 (.leaf 336 342 19 1) (.leaf
  343 452 22 0)) (.node 578 (.leaf 453 578 25 7) (.node 732 (.leaf 579 732 28 7) (.leaf 733 824 29
  4))))),
  (39, 17, .node 342 (.node 255 (.node 222 (.leaf 192 222 15 1) (.leaf 223 255 16 1)) (.node 300
  (.leaf 256 300 18 1) (.leaf 301 342 19 1))) (.node 600 (.node 467 (.leaf 343 467 22 0) (.leaf
  468 600 25 7)) (.node 768 (.leaf 601 768 28 7) (.leaf 769 824 29 4)))),
  (39, 24, .node 342 (.node 324 (.leaf 192 324 18 6) (.leaf 325 342 19 1)) (.node 506 (.leaf 343
  506 23 0) (.node 708 (.leaf 507 708 27 7) (.leaf 709 824 29 4)))),
  (39, 25, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 515 (.leaf 343
  515 23 0) (.node 720 (.leaf 516 720 27 7) (.leaf 721 824 29 4)))),
  (40, 0, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))),
  (40, 1, .node 342 (.node 312 (.leaf 192 312 18 1) (.leaf 313 342 19 1)) (.node 528 (.leaf 343
  528 23 0) (.leaf 529 824 29 4))),
  (40, 2, .node 342 (.node 300 (.leaf 192 300 18 6) (.leaf 301 342 19 1)) (.node 507 (.leaf 343
  507 23 0) (.node 818 (.leaf 508 818 29 7) (.leaf 819 824 29 4)))),
  (40, 3, .node 342 (.node 278 (.leaf 192 278 17 6) (.leaf 279 342 19 1)) (.node 506 (.leaf 343
  506 23 0) (.node 792 (.leaf 507 792 29 7) (.leaf 793 824 29 4)))),
  (40, 4, .node 342 (.node 267 (.leaf 192 267 17 1) (.leaf 268 342 19 1)) (.node 495 (.leaf 343
  495 23 0) (.node 767 (.leaf 496 767 28 7) (.leaf 768 824 29 4)))) ]

private lemma k8CertsP2_12_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_12 = true := rfl

private def k8CertsP2_13 : List (ℕ × ℕ × QCert) := [
  (40, 5, .node 342 (.node 251 (.leaf 192 251 16 6) (.node 323 (.leaf 252 323 18 1) (.leaf 324 342
  19 1))) (.node 495 (.leaf 343 495 23 0) (.node 740 (.leaf 496 740 28 7) (.leaf 741 824 29 4)))),
  (40, 6, .node 342 (.node 240 (.leaf 192 240 16 1) (.node 291 (.leaf 241 291 18 6) (.leaf 292 342
  19 1))) (.node 495 (.leaf 343 495 23 0) (.node 722 (.leaf 496 722 27 8) (.leaf 723 824 29 4)))),
  (40, 7, .node 312 (.node 224 (.leaf 192 224 15 6) (.node 258 (.leaf 225 258 17 1) (.leaf 259 312
  18 6))) (.node 486 (.node 342 (.leaf 313 342 19 1) (.leaf 343 486 23 0)) (.node 687 (.leaf 487
  687 27 7) (.leaf 688 824 29 4)))),
  (40, 8, .node 278 (.node 216 (.leaf 192 216 15 1) (.node 243 (.leaf 217 243 16 3) (.leaf 244 278
  17 6))) (.node 480 (.node 342 (.leaf 279 342 19 1) (.leaf 343 480 22 0)) (.node 672 (.leaf 481
  672 26 7) (.leaf 673 824 29 4)))),
  (40, 16, .node 342 (.node 243 (.node 216 (.leaf 192 216 15 1) (.leaf 217 243 16 3)) (.node 278
  (.leaf 244 278 17 6) (.leaf 279 342 19 1))) (.node 606 (.node 468 (.leaf 343 468 22 0) (.leaf
  469 606 25 7)) (.node 783 (.leaf 607 783 28 7) (.leaf 784 824 29 4)))),
  (40, 17, .node 342 (.node 258 (.node 224 (.leaf 192 224 15 6) (.leaf 225 258 17 1)) (.node 312
  (.leaf 259 312 18 6) (.leaf 313 342 19 1))) (.node 612 (.node 468 (.leaf 343 468 22 0) (.leaf
  469 612 25 7)) (.node 792 (.leaf 613 792 29 7) (.leaf 793 824 29 4)))),
  (40, 18, .node 342 (.node 240 (.leaf 192 240 16 1) (.node 291 (.leaf 241 291 18 6) (.leaf 292
  342 19 1))) (.node 612 (.node 468 (.leaf 343 468 22 0) (.leaf 469 612 25 7)) (.node 786 (.leaf
  613 786 29 7) (.leaf 787 824 29 4)))),
  (40, 19, .node 342 (.node 251 (.leaf 192 251 16 6) (.node 323 (.leaf 252 323 18 1) (.leaf 324
  342 19 1))) (.node 618 (.node 467 (.leaf 343 467 22 0) (.leaf 468 618 25 7)) (.node 792 (.leaf
  619 792 29 7) (.leaf 793 824 29 4)))) ]

private lemma k8CertsP2_13_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_13 = true := rfl

private def k8CertsP2_14 : List (ℕ × ℕ × QCert) := [
  (40, 20, .node 468 (.node 267 (.leaf 192 267 17 1) (.node 342 (.leaf 268 342 19 1) (.leaf 343
  468 22 0))) (.node 632 (.leaf 469 632 26 7) (.node 818 (.leaf 633 818 29 7) (.leaf 819 824 29
  4)))),
  (40, 21, .node 342 (.node 278 (.leaf 192 278 17 6) (.leaf 279 342 19 1)) (.node 468 (.leaf 343
  468 22 0) (.node 636 (.leaf 469 636 26 7) (.leaf 637 824 29 7)))),
  (40, 22, .node 342 (.node 300 (.leaf 192 300 18 6) (.leaf 301 342 19 1)) (.node 474 (.leaf 343
  474 22 0) (.node 656 (.leaf 475 656 26 7) (.leaf 657 824 29 4)))),
  (40, 23, .node 342 (.node 312 (.leaf 192 312 18 1) (.leaf 313 342 19 1)) (.node 483 (.leaf 343
  483 22 0) (.node 674 (.leaf 484 674 26 7) (.leaf 675 824 29 4)))),
  (40, 24, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 495 (.leaf 343
  495 23 0) (.node 687 (.leaf 496 687 27 8) (.leaf 688 824 29 4)))),
  (41, 0, .node 342 (.node 330 (.leaf 192 330 19 1) (.leaf 331 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.leaf 553 824 29 4))),
  (41, 1, .node 342 (.node 306 (.leaf 192 306 18 1) (.leaf 307 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.leaf 532 824 29 4))),
  (41, 2, .node 342 (.node 288 (.leaf 192 288 17 6) (.leaf 289 342 19 1)) (.node 528 (.leaf 343
  528 23 0) (.leaf 529 824 29 4))),
  (41, 3, .node 342 (.node 272 (.leaf 192 272 17 1) (.leaf 273 342 19 1)) (.node 512 (.leaf 343
  512 23 0) (.node 818 (.leaf 513 818 29 7) (.leaf 819 824 29 4)))),
  (41, 4, .node 342 (.node 255 (.leaf 192 255 16 1) (.node 336 (.leaf 256 336 19 1) (.leaf 337 342
  19 1))) (.node 510 (.leaf 343 510 23 0) (.node 792 (.leaf 511 792 29 7) (.leaf 793 824 29 4)))) ]

private lemma k8CertsP2_14_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_14 = true := rfl

private def k8CertsP2_15 : List (ℕ × ℕ × QCert) := [
  (41, 5, .node 342 (.node 240 (.leaf 192 240 16 1) (.node 300 (.leaf 241 300 18 1) (.leaf 301 342
  19 1))) (.node 510 (.leaf 343 510 23 0) (.node 771 (.leaf 511 771 28 7) (.leaf 772 824 29 4)))),
  (41, 6, .node 342 (.node 227 (.leaf 192 227 16 6) (.node 272 (.leaf 228 272 17 1) (.leaf 273 342
  19 1))) (.node 510 (.leaf 343 510 23 0) (.node 755 (.leaf 511 755 28 7) (.leaf 756 824 29 4)))),
  (41, 7, .node 291 (.node 216 (.leaf 192 216 15 1) (.node 246 (.leaf 217 246 16 1) (.leaf 247 291
  18 1))) (.node 498 (.node 342 (.leaf 292 342 19 1) (.leaf 343 498 23 0)) (.node 720 (.leaf 499
  720 27 7) (.leaf 721 824 29 4)))),
  (41, 16, .node 342 (.node 246 (.node 216 (.leaf 192 216 15 1) (.leaf 217 246 16 1)) (.node 291
  (.leaf 247 291 18 1) (.leaf 292 342 19 1))) (.node 624 (.node 470 (.leaf 343 470 22 0) (.leaf
  471 624 25 7)) (.node 816 (.leaf 625 816 29 7) (.leaf 817 824 29 4)))),
  (41, 17, .node 342 (.node 227 (.leaf 192 227 16 6) (.node 272 (.leaf 228 272 17 1) (.leaf 273
  342 19 1))) (.node 618 (.node 468 (.leaf 343 468 22 0) (.leaf 469 618 25 7)) (.node 810 (.leaf
  619 810 29 7) (.leaf 811 824 29 4)))),
  (41, 18, .node 342 (.node 240 (.leaf 192 240 16 1) (.node 300 (.leaf 241 300 18 1) (.leaf 301
  342 19 1))) (.node 623 (.node 467 (.leaf 343 467 22 0) (.leaf 468 623 25 7)) (.node 816 (.leaf
  624 816 29 7) (.leaf 817 824 29 4)))),
  (41, 19, .node 342 (.node 255 (.leaf 192 255 16 1) (.node 336 (.leaf 256 336 19 1) (.leaf 337
  342 19 1))) (.node 630 (.node 467 (.leaf 343 467 22 0) (.leaf 468 630 26 7)) (.node 818 (.leaf
  631 818 29 7) (.leaf 819 824 29 4)))),
  (41, 20, .node 467 (.node 272 (.leaf 192 272 17 1) (.node 342 (.leaf 273 342 19 1) (.leaf 343
  467 22 0))) (.node 632 (.leaf 468 632 26 7) (.node 822 (.leaf 633 822 29 7) (.leaf 823 824 29
  4)))) ]

private lemma k8CertsP2_15_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_15 = true := rfl

private def k8CertsP2_16 : List (ℕ × ℕ × QCert) := [
  (41, 21, .node 342 (.node 288 (.leaf 192 288 17 6) (.leaf 289 342 19 1)) (.node 468 (.leaf 343
  468 22 0) (.node 636 (.leaf 469 636 26 7) (.leaf 637 824 29 7)))),
  (41, 22, .node 342 (.node 306 (.leaf 192 306 18 1) (.leaf 307 342 19 1)) (.node 470 (.leaf 343
  470 22 0) (.node 636 (.leaf 471 636 26 7) (.leaf 637 824 29 7)))),
  (41, 23, .node 342 (.node 330 (.leaf 192 330 19 1) (.leaf 331 342 19 1)) (.node 480 (.leaf 343
  480 22 0) (.node 656 (.leaf 481 656 26 7) (.leaf 657 824 29 4)))),
  (42, 0, .node 342 (.node 315 (.leaf 192 315 18 1) (.leaf 316 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.leaf 559 824 29 4))) ]

private lemma k8CertsP2_16_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP2_16 = true := rfl

private def k8ChunksPart2 : List (List (ℕ × ℕ × QCert)) := [
  k8CertsP2_0, k8CertsP2_1, k8CertsP2_2, k8CertsP2_3, k8CertsP2_4, k8CertsP2_5, k8CertsP2_6,
  k8CertsP2_7, k8CertsP2_8, k8CertsP2_9, k8CertsP2_10, k8CertsP2_11, k8CertsP2_12, k8CertsP2_13,
  k8CertsP2_14, k8CertsP2_15, k8CertsP2_16 ]

private lemma k8ChunksPart2_valid :
    checkChunks 128 7 343 920 192 824 k8ChunksPart2 = true := by
  dsimp [k8ChunksPart2]
  rw [checkChunks_cons, k8CertsP2_0_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_1_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_2_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_3_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_4_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_5_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_6_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_7_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_8_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_9_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_10_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_11_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_12_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_13_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_14_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_15_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP2_16_valid, Bool.true_and]
  rfl

private def k8CoversPart2 : Bool :=
  (List.range 9).all fun da ↦
    let a := 34 + da
    (List.range (65 - a)).all fun b ↦
      if ((a == 34 && 14 ≤ b) || (35 ≤ a && a ≤ 41) || (a == 42 && b == 0)) &&
          isApproxGrid 7 a b then
        k8ChunksPart2.any (gridContains a b)
      else true

private lemma k8CoversPart2_valid : k8CoversPart2 = true := rfl

/-- Certified $k = 8$ `QCert` optimality check for Part 2 grid points:
`(a = 34 ∧ 14 ≤ b) ∨ (35 ≤ a ∧ a ≤ 41) ∨ (a = 42 ∧ b = 0)`. -/
theorem k8Part2_checkQCert {a b : ℕ}
    (hdom : (a = 34 ∧ 14 ≤ b) ∨ (35 ≤ a ∧ a ≤ 41) ∨ (a = 42 ∧ b = 0))
    (hab : a + b ≤ 64) (hgrid : isApproxGrid 7 a b = true) :
    ∃ c, checkQCert 128 7 343 920 a b 192 824 c = true := by
  have hcov := k8CoversPart2_valid
  dsimp [k8CoversPart2] at hcov
  simp only [List.all_eq_true, List.mem_range] at hcov
  have hda : a - 34 < 9 := by omega
  have ha_eq : 34 + (a - 34) = a := by omega
  have hb : b < 65 - (34 + (a - 34)) := by omega
  have h1 := hcov (a - 34) hda b hb
  rw [ha_eq] at h1
  have hcond : ((((a == 34 && decide (14 ≤ b)) || (decide (35 ≤ a) && decide (a ≤ 41)) ||
      (a == 42 && b == 0)) && isApproxGrid 7 a b)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨?_, hgrid⟩
    rcases hdom with ⟨rfl, hb14⟩ | ⟨ha1, ha2⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inl ⟨rfl, hb14⟩)
    · exact Or.inl (Or.inr ⟨ha1, ha2⟩)
    · exact Or.inr ⟨rfl, rfl⟩
  simp only [hcond, ↓reduceIte] at h1
  obtain ⟨ch, hch, c, hmem⟩ := any_gridContains_mem h1
  exact ⟨c, checkChunks_mem 128 7 343 920 192 824 ⟨ch, hch, hmem⟩ k8ChunksPart2_valid⟩

end Papers.arxiv_2301_08298
