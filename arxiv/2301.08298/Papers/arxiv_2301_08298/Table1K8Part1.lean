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
# Table 1 ($k = 8$) Discrete Grid Certificates (Part 1 of 3)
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

private def k8CertsP1_0 : List (ℕ × ℕ × QCert) := [
  (32, 0, .node 342 (.leaf 192 342 19 1) (.node 603 (.leaf 343 603 25 0) (.leaf 604 824 29 4))),
  (32, 1, .node 588 (.node 342 (.leaf 192 342 19 1) (.leaf 343 588 25 0)) (.node 818 (.leaf 589
  818 29 7) (.leaf 819 824 29 4))),
  (32, 2, .node 342 (.node 326 (.leaf 192 326 19 1) (.leaf 327 342 19 1)) (.node 575 (.leaf 343
  575 24 0) (.node 783 (.leaf 576 783 28 7) (.leaf 784 824 29 4)))),
  (32, 3, .node 342 (.node 312 (.leaf 192 312 18 1) (.leaf 313 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.node 740 (.leaf 553 740 28 7) (.leaf 741 824 29 4)))),
  (32, 4, .node 342 (.node 300 (.leaf 192 300 18 1) (.leaf 301 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.node 702 (.leaf 532 702 27 7) (.leaf 703 824 29 4)))),
  (32, 5, .node 512 (.node 282 (.leaf 192 282 17 1) (.node 342 (.leaf 283 342 19 1) (.leaf 343 512
  23 0))) (.node 656 (.leaf 513 656 26 7) (.node 792 (.leaf 657 792 29 7) (.leaf 793 824 29 4)))),
  (32, 6, .node 495 (.node 272 (.leaf 192 272 17 1) (.node 342 (.leaf 273 342 19 1) (.leaf 343 495
  23 0))) (.node 627 (.leaf 496 627 26 8) (.node 755 (.leaf 628 755 28 7) (.leaf 756 824 29 4)))),
  (32, 7, .node 470 (.node 270 (.leaf 192 270 17 1) (.node 342 (.leaf 271 342 19 1) (.leaf 343 470
  22 0))) (.node 702 (.node 587 (.leaf 471 587 25 7) (.leaf 588 702 27 8)) (.node 818 (.leaf 703
  818 29 7) (.leaf 819 824 29 4)))) ]

private lemma k8CertsP1_0_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_0 = true := rfl

private def k8CertsP1_1 : List (ℕ × ℕ × QCert) := [
  (32, 8, .node 447 (.node 258 (.leaf 192 258 17 1) (.node 342 (.leaf 259 342 19 1) (.leaf 343 447
  22 0))) (.node 636 (.node 542 (.leaf 448 542 24 7) (.leaf 543 636 26 7)) (.node 731 (.leaf 637
  731 28 7) (.leaf 732 824 29 7)))),
  (32, 9, .node 426 (.node 336 (.node 258 (.leaf 192 258 17 6) (.leaf 259 336 19 1)) (.node 342
  (.leaf 337 342 19 1) (.leaf 343 426 21 0))) (.node 588 (.node 506 (.leaf 427 506 23 7) (.leaf
  507 588 25 7)) (.node 675 (.leaf 589 675 26 7) (.node 768 (.leaf 676 768 28 7) (.leaf 769 824 29
  4))))),
  (32, 10, .node 456 (.node 315 (.node 251 (.leaf 192 251 16 1) (.leaf 252 315 18 1)) (.node 342
  (.leaf 316 342 19 1) (.node 402 (.leaf 343 402 21 0) (.leaf 403 456 22 7)))) (.node 587 (.node
  515 (.leaf 457 515 23 7) (.leaf 516 587 25 7)) (.node 672 (.leaf 588 672 26 7) (.node 756 (.leaf
  673 756 28 7) (.leaf 757 824 29 7))))),
  (32, 11, .node 470 (.node 342 (.node 246 (.leaf 192 246 16 1) (.node 303 (.leaf 247 303 18 1)
  (.leaf 304 342 19 1))) (.node 387 (.leaf 343 387 20 0) (.node 431 (.leaf 388 431 21 7) (.leaf
  432 470 22 7)))) (.node 642 (.node 515 (.leaf 471 515 23 7) (.node 576 (.leaf 516 576 24 7)
  (.leaf 577 642 26 7))) (.node 720 (.leaf 643 720 27 7) (.node 803 (.leaf 721 803 29 7) (.leaf
  804 824 29 4))))) ]

private lemma k8CertsP1_1_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_1 = true := rfl

private def k8CertsP1_2 : List (ℕ × ℕ × QCert) := [
  (32, 12, .node 431 (.node 335 (.node 243 (.leaf 192 243 16 1) (.node 300 (.leaf 244 300 18 1)
  (.leaf 301 335 19 1))) (.node 371 (.node 342 (.leaf 336 342 19 1) (.leaf 343 371 20 0)) (.node
  398 (.leaf 372 398 20 7) (.leaf 399 431 21 7)))) (.node 591 (.node 495 (.node 462 (.leaf 432 462
  22 7) (.leaf 463 495 23 7)) (.node 540 (.leaf 496 540 24 7) (.leaf 541 591 25 7))) (.node 732
  (.node 656 (.leaf 592 656 26 7) (.leaf 657 732 28 7)) (.node 816 (.leaf 733 816 29 7) (.leaf 817
  824 29 4))))),
  (32, 13, .node 416 (.node 332 (.node 282 (.node 243 (.leaf 192 243 16 6) (.leaf 244 282 17 6))
  (.node 308 (.leaf 283 308 18 1) (.leaf 309 332 19 1))) (.node 363 (.node 342 (.leaf 333 342 19
  1) (.leaf 343 363 20 0)) (.node 380 (.leaf 364 380 20 7) (.node 398 (.leaf 381 398 20 4) (.leaf
  399 416 21 7))))) (.node 528 (.node 452 (.node 435 (.leaf 417 435 21 7) (.leaf 436 452 22 7))
  (.node 470 (.leaf 453 470 22 7) (.node 495 (.leaf 471 495 23 7) (.leaf 496 528 23 8)))) (.node
  630 (.node 570 (.leaf 529 570 24 7) (.leaf 571 630 26 7)) (.node 708 (.leaf 631 708 27 7) (.node
  786 (.leaf 709 786 29 7) (.leaf 787 824 29 4)))))) ]

private lemma k8CertsP1_2_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_2 = true := rfl

private def k8CertsP1_3 : List (ℕ × ℕ × QCert) := [
  (32, 14, .node 411 (.node 336 (.node 291 (.node 240 (.leaf 192 240 16 1) (.node 270 (.leaf 241
  270 17 1) (.leaf 271 291 18 6))) (.node 306 (.leaf 292 306 18 1) (.node 323 (.leaf 307 323 18 1)
  (.leaf 324 336 19 1)))) (.node 371 (.node 342 (.leaf 337 342 19 1) (.node 360 (.leaf 343 360 19
  0) (.leaf 361 371 20 4))) (.node 386 (.leaf 372 386 20 7) (.node 399 (.leaf 387 399 20 7) (.leaf
  400 411 21 7))))) (.node 507 (.node 447 (.node 426 (.leaf 412 426 21 7) (.node 438 (.leaf 427
  438 21 7) (.leaf 439 447 22 7))) (.node 467 (.leaf 448 467 22 7) (.node 483 (.leaf 468 483 22 7)
  (.leaf 484 507 23 7)))) (.node 596 (.node 531 (.leaf 508 531 24 7) (.node 558 (.leaf 532 558 24
  7) (.leaf 559 596 25 7))) (.node 731 (.node 656 (.leaf 597 656 26 7) (.leaf 657 731 28 7))
  (.node 816 (.leaf 732 816 29 7) (.leaf 817 824 29 4)))))) ]

private lemma k8CertsP1_3_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_3 = true := rfl

private def k8CertsP1_4 : List (ℕ × ℕ × QCert) := [
  (32, 15, .node 398 (.node 324 (.node 288 (.node 255 (.node 228 (.leaf 192 228 16 1) (.leaf 229
  255 16 6)) (.node 272 (.leaf 256 272 17 1) (.leaf 273 288 17 1))) (.node 308 (.node 300 (.leaf
  289 300 18 1) (.leaf 301 308 18 1)) (.node 315 (.leaf 309 315 18 1) (.leaf 316 324 18 1))))
  (.node 360 (.node 342 (.node 335 (.leaf 325 335 19 1) (.leaf 336 342 19 1)) (.node 350 (.leaf
  343 350 19 0) (.leaf 351 360 19 4))) (.node 378 (.node 371 (.leaf 361 371 20 4) (.leaf 372 378
  20 4)) (.node 387 (.leaf 379 387 20 4) (.leaf 388 398 20 4))))) (.node 506 (.node 456 (.node 426
  (.node 408 (.leaf 399 408 21 4) (.leaf 409 426 21 7)) (.node 440 (.leaf 427 440 21 7) (.leaf 441
  456 22 7))) (.node 480 (.node 470 (.leaf 457 470 22 7) (.leaf 471 480 22 7)) (.node 488 (.leaf
  481 488 23 7) (.leaf 489 506 23 7)))) (.node 588 (.node 531 (.node 515 (.leaf 507 515 23 7)
  (.leaf 516 531 24 7)) (.node 552 (.leaf 532 552 24 7) (.leaf 553 588 25 7))) (.node 720 (.node
  636 (.leaf 589 636 26 7) (.leaf 637 720 27 7)) (.node 810 (.leaf 721 810 29 7) (.leaf 811 824 29
  4)))))) ]

private lemma k8CertsP1_4_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_4 = true := rfl

private def k8CertsP1_5 : List (ℕ × ℕ × QCert) := [
  (32, 16, .node 387 (.node 324 (.node 278 (.node 246 (.node 227 (.leaf 192 227 16 1) (.leaf 228
  246 16 1)) (.node 267 (.leaf 247 267 17 1) (.leaf 268 278 17 6))) (.node 303 (.node 291 (.leaf
  279 291 18 1) (.leaf 292 303 18 1)) (.node 312 (.leaf 304 312 18 1) (.node 315 (.leaf 313 315 18
  1) (.leaf 316 324 18 1))))) (.node 350 (.node 342 (.node 335 (.leaf 325 335 19 1) (.leaf 336 342
  19 1)) (.node 348 (.leaf 343 348 19 0) (.leaf 349 350 19 4))) (.node 363 (.node 360 (.leaf 351
  360 19 4) (.leaf 361 363 20 7)) (.node 371 (.leaf 364 371 20 4) (.node 378 (.leaf 372 378 20 4)
  (.leaf 379 387 20 7)))))) (.node 486 (.node 447 (.node 416 (.node 399 (.leaf 388 399 20 7)
  (.leaf 400 416 21 4)) (.node 435 (.leaf 417 435 21 8) (.leaf 436 447 22 7))) (.node 470 (.node
  462 (.leaf 448 462 22 7) (.leaf 463 470 22 7)) (.node 480 (.leaf 471 480 22 7) (.node 483 (.leaf
  481 483 22 7) (.leaf 484 486 23 7))))) (.node 552 (.node 507 (.node 495 (.leaf 487 495 23 7)
  (.leaf 496 507 23 7)) (.node 515 (.leaf 508 515 23 7) (.node 528 (.leaf 516 528 23 7) (.leaf 529
  552 24 7)))) (.node 632 (.node 588 (.leaf 553 588 25 7) (.leaf 589 632 26 7)) (.node 710 (.leaf
  633 710 27 7) (.node 792 (.leaf 711 792 29 7) (.leaf 793 824 29 4))))))) ]

private lemma k8CertsP1_5_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_5 = true := rfl

private def k8CertsP1_6 : List (ℕ × ℕ × QCert) := [
  (32, 17, .node 398 (.node 324 (.node 288 (.node 255 (.node 228 (.leaf 192 228 16 1) (.leaf 229
  255 16 6)) (.node 272 (.leaf 256 272 17 1) (.leaf 273 288 17 1))) (.node 308 (.node 300 (.leaf
  289 300 18 1) (.leaf 301 308 18 1)) (.node 315 (.leaf 309 315 18 1) (.leaf 316 324 18 1))))
  (.node 360 (.node 342 (.node 335 (.leaf 325 335 19 1) (.leaf 336 342 19 1)) (.node 350 (.leaf
  343 350 19 0) (.leaf 351 360 19 4))) (.node 378 (.node 371 (.leaf 361 371 20 4) (.leaf 372 378
  20 4)) (.node 387 (.leaf 379 387 20 4) (.leaf 388 398 20 4))))) (.node 506 (.node 456 (.node 426
  (.node 408 (.leaf 399 408 21 4) (.leaf 409 426 21 7)) (.node 440 (.leaf 427 440 21 7) (.leaf 441
  456 22 7))) (.node 480 (.node 470 (.leaf 457 470 22 7) (.leaf 471 480 22 7)) (.node 488 (.leaf
  481 488 23 7) (.leaf 489 506 23 7)))) (.node 588 (.node 531 (.node 515 (.leaf 507 515 23 7)
  (.leaf 516 531 24 7)) (.node 552 (.leaf 532 552 24 7) (.leaf 553 588 25 7))) (.node 720 (.node
  636 (.leaf 589 636 26 7) (.leaf 637 720 27 7)) (.node 810 (.leaf 721 810 29 7) (.leaf 811 824 29
  4)))))) ]

private lemma k8CertsP1_6_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_6 = true := rfl

private def k8CertsP1_7 : List (ℕ × ℕ × QCert) := [
  (32, 18, .node 411 (.node 336 (.node 291 (.node 240 (.leaf 192 240 16 1) (.node 270 (.leaf 241
  270 17 1) (.leaf 271 291 18 6))) (.node 306 (.leaf 292 306 18 1) (.node 323 (.leaf 307 323 18 1)
  (.leaf 324 336 19 1)))) (.node 371 (.node 342 (.leaf 337 342 19 1) (.node 360 (.leaf 343 360 19
  0) (.leaf 361 371 20 4))) (.node 386 (.leaf 372 386 20 7) (.node 399 (.leaf 387 399 20 7) (.leaf
  400 411 21 7))))) (.node 507 (.node 447 (.node 426 (.leaf 412 426 21 7) (.node 438 (.leaf 427
  438 21 7) (.leaf 439 447 22 7))) (.node 467 (.leaf 448 467 22 7) (.node 483 (.leaf 468 483 22 7)
  (.leaf 484 507 23 7)))) (.node 596 (.node 531 (.leaf 508 531 24 7) (.node 558 (.leaf 532 558 24
  7) (.leaf 559 596 25 7))) (.node 731 (.node 656 (.leaf 597 656 26 7) (.leaf 657 731 28 7))
  (.node 812 (.leaf 732 812 29 7) (.leaf 813 824 29 4)))))),
  (32, 19, .node 416 (.node 332 (.node 282 (.node 243 (.leaf 192 243 16 6) (.leaf 244 282 17 6))
  (.node 308 (.leaf 283 308 18 1) (.leaf 309 332 19 1))) (.node 363 (.node 342 (.leaf 333 342 19
  1) (.leaf 343 363 20 0)) (.node 380 (.leaf 364 380 20 7) (.node 398 (.leaf 381 398 20 4) (.leaf
  399 416 21 7))))) (.node 528 (.node 452 (.node 435 (.leaf 417 435 21 7) (.leaf 436 452 22 7))
  (.node 470 (.leaf 453 470 22 7) (.node 495 (.leaf 471 495 23 7) (.leaf 496 528 23 8)))) (.node
  630 (.node 570 (.leaf 529 570 24 7) (.leaf 571 630 26 7)) (.node 708 (.leaf 631 708 27 7) (.node
  776 (.leaf 709 776 28 7) (.leaf 777 824 29 7)))))) ]

private lemma k8CertsP1_7_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_7 = true := rfl

private def k8CertsP1_8 : List (ℕ × ℕ × QCert) := [
  (32, 20, .node 431 (.node 335 (.node 243 (.leaf 192 243 16 1) (.node 300 (.leaf 244 300 18 1)
  (.leaf 301 335 19 1))) (.node 371 (.node 342 (.leaf 336 342 19 1) (.leaf 343 371 20 0)) (.node
  398 (.leaf 372 398 20 7) (.leaf 399 431 21 7)))) (.node 591 (.node 495 (.node 462 (.leaf 432 462
  22 7) (.leaf 463 495 23 7)) (.node 540 (.leaf 496 540 24 7) (.leaf 541 591 25 7))) (.node 732
  (.node 656 (.leaf 592 656 26 7) (.leaf 657 732 28 7)) (.node 803 (.leaf 733 803 29 7) (.leaf 804
  824 29 4))))),
  (32, 21, .node 470 (.node 342 (.node 246 (.leaf 192 246 16 1) (.node 303 (.leaf 247 303 18 1)
  (.leaf 304 342 19 1))) (.node 387 (.leaf 343 387 20 0) (.node 431 (.leaf 388 431 21 7) (.leaf
  432 470 22 7)))) (.node 642 (.node 515 (.leaf 471 515 23 7) (.node 576 (.leaf 516 576 24 7)
  (.leaf 577 642 26 7))) (.node 720 (.leaf 643 720 27 7) (.node 792 (.leaf 721 792 29 7) (.leaf
  793 824 29 4))))),
  (32, 22, .node 456 (.node 315 (.node 251 (.leaf 192 251 16 1) (.leaf 252 315 18 1)) (.node 342
  (.leaf 316 342 19 1) (.node 402 (.leaf 343 402 21 0) (.leaf 403 456 22 7)))) (.node 587 (.node
  515 (.leaf 457 515 23 7) (.leaf 516 587 25 7)) (.node 672 (.leaf 588 672 26 7) (.node 756 (.leaf
  673 756 28 7) (.leaf 757 824 29 7))))),
  (32, 23, .node 426 (.node 336 (.node 258 (.leaf 192 258 17 6) (.leaf 259 336 19 1)) (.node 342
  (.leaf 337 342 19 1) (.leaf 343 426 21 0))) (.node 588 (.node 506 (.leaf 427 506 23 7) (.leaf
  507 588 25 7)) (.node 675 (.leaf 589 675 26 7) (.node 767 (.leaf 676 767 28 7) (.leaf 768 824 29
  7))))) ]

private lemma k8CertsP1_8_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_8 = true := rfl

private def k8CertsP1_9 : List (ℕ × ℕ × QCert) := [
  (32, 24, .node 542 (.node 342 (.node 258 (.leaf 192 258 17 1) (.leaf 259 342 19 1)) (.node 447
  (.leaf 343 447 22 0) (.leaf 448 542 24 7))) (.node 731 (.node 636 (.leaf 543 636 26 7) (.leaf
  637 731 28 7)) (.node 818 (.leaf 732 818 29 7) (.leaf 819 824 29 4)))),
  (32, 25, .node 470 (.node 270 (.leaf 192 270 17 1) (.node 342 (.leaf 271 342 19 1) (.leaf 343
  470 22 0))) (.node 702 (.node 587 (.leaf 471 587 25 7) (.leaf 588 702 27 8)) (.node 810 (.leaf
  703 810 29 8) (.leaf 811 824 29 4)))),
  (32, 26, .node 495 (.node 272 (.leaf 192 272 17 1) (.node 342 (.leaf 273 342 19 1) (.leaf 343
  495 23 0))) (.node 627 (.leaf 496 627 26 8) (.node 755 (.leaf 628 755 28 7) (.leaf 756 824 29
  4)))),
  (32, 27, .node 512 (.node 282 (.leaf 192 282 17 1) (.node 342 (.leaf 283 342 19 1) (.leaf 343
  512 23 0))) (.node 656 (.leaf 513 656 26 7) (.node 786 (.leaf 657 786 29 7) (.leaf 787 824 29
  4)))),
  (32, 28, .node 342 (.node 300 (.leaf 192 300 18 1) (.leaf 301 342 19 1)) (.node 531 (.leaf 343
  531 24 0) (.node 702 (.leaf 532 702 27 7) (.leaf 703 824 29 7)))),
  (32, 29, .node 342 (.node 312 (.leaf 192 312 18 1) (.leaf 313 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.node 740 (.leaf 553 740 28 7) (.leaf 741 824 29 4)))),
  (32, 30, .node 342 (.node 326 (.leaf 192 326 19 1) (.leaf 327 342 19 1)) (.node 575 (.leaf 343
  575 24 0) (.node 776 (.leaf 576 776 28 7) (.leaf 777 824 29 4)))) ]

private lemma k8CertsP1_9_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_9 = true := rfl

private def k8CertsP1_10 : List (ℕ × ℕ × QCert) := [
  (32, 31, .node 588 (.node 342 (.leaf 192 342 19 1) (.leaf 343 588 25 0)) (.node 812 (.leaf 589
  812 29 8) (.leaf 813 824 29 4))),
  (32, 32, .node 342 (.leaf 192 342 19 1) (.node 603 (.leaf 343 603 25 0) (.leaf 604 824 29 7))),
  (33, 0, .node 342 (.leaf 192 342 19 1) (.node 603 (.leaf 343 603 25 0) (.leaf 604 824 29 4))),
  (33, 1, .node 342 (.leaf 192 342 19 1) (.node 588 (.leaf 343 588 25 0) (.leaf 589 824 29 7))),
  (33, 2, .node 342 (.node 324 (.leaf 192 324 18 1) (.leaf 325 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.node 783 (.leaf 559 783 28 7) (.leaf 784 824 29 4)))),
  (33, 3, .node 342 (.node 306 (.leaf 192 306 18 1) (.leaf 307 342 19 1)) (.node 546 (.leaf 343
  546 24 0) (.node 755 (.leaf 547 755 28 7) (.leaf 756 824 29 4)))),
  (33, 4, .node 342 (.node 290 (.leaf 192 290 18 1) (.leaf 291 342 19 1)) (.node 522 (.leaf 343
  522 23 0) (.node 702 (.leaf 523 702 27 7) (.leaf 703 824 29 4)))),
  (33, 5, .node 506 (.node 276 (.leaf 192 276 17 1) (.node 342 (.leaf 277 342 19 1) (.leaf 343 506
  23 0))) (.node 660 (.leaf 507 660 26 7) (.node 822 (.leaf 661 822 29 7) (.leaf 823 824 29 4)))),
  (33, 6, .node 480 (.node 272 (.leaf 192 272 17 1) (.node 342 (.leaf 273 342 19 1) (.leaf 343 480
  22 0))) (.node 623 (.leaf 481 623 25 7) (.node 771 (.leaf 624 771 28 7) (.leaf 772 824 29 4)))),
  (33, 7, .node 467 (.node 258 (.leaf 192 258 17 1) (.node 342 (.leaf 259 342 19 1) (.leaf 343 467
  22 0))) (.node 588 (.leaf 468 588 25 7) (.node 720 (.leaf 589 720 27 7) (.leaf 721 824 29 4)))) ]

private lemma k8CertsP1_10_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_10 = true := rfl

private def k8CertsP1_11 : List (ℕ × ℕ × QCert) := [
  (33, 8, .node 438 (.node 336 (.node 258 (.leaf 192 258 17 1) (.leaf 259 336 19 1)) (.node 342
  (.leaf 337 342 19 1) (.leaf 343 438 21 0))) (.node 651 (.node 540 (.leaf 439 540 24 7) (.leaf
  541 651 26 8)) (.node 776 (.leaf 652 776 28 7) (.leaf 777 824 29 4)))),
  (33, 9, .node 420 (.node 326 (.node 255 (.leaf 192 255 16 1) (.leaf 256 326 19 1)) (.node 342
  (.leaf 327 342 19 1) (.leaf 343 420 21 0))) (.node 587 (.node 488 (.leaf 421 488 23 7) (.leaf
  489 587 25 7)) (.node 702 (.leaf 588 702 27 7) (.node 822 (.leaf 703 822 29 7) (.leaf 823 824 29
  4))))),
  (33, 10, .node 402 (.node 303 (.node 246 (.leaf 192 246 16 1) (.leaf 247 303 18 1)) (.node 342
  (.leaf 304 342 19 1) (.leaf 343 402 21 0))) (.node 522 (.node 456 (.leaf 403 456 22 4) (.leaf
  457 522 23 7)) (.node 612 (.leaf 523 612 25 7) (.node 720 (.leaf 613 720 27 7) (.leaf 721 824 29
  7))))),
  (33, 11, .node 432 (.node 300 (.node 243 (.leaf 192 243 16 1) (.leaf 244 300 18 6)) (.node 342
  (.leaf 301 342 19 1) (.node 387 (.leaf 343 387 20 0) (.leaf 388 432 21 7)))) (.node 602 (.node
  474 (.leaf 433 474 22 7) (.node 524 (.leaf 475 524 23 7) (.leaf 525 602 25 7))) (.node 699
  (.leaf 603 699 27 7) (.node 816 (.leaf 700 816 29 7) (.leaf 817 824 29 4))))) ]

private lemma k8CertsP1_11_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_11 = true := rfl

private def k8CertsP1_12 : List (ℕ × ℕ × QCert) := [
  (33, 12, .node 402 (.node 315 (.node 240 (.leaf 192 240 16 1) (.node 278 (.leaf 241 278 17 1)
  (.leaf 279 315 18 1))) (.node 342 (.leaf 316 342 19 1) (.node 372 (.leaf 343 372 20 0) (.leaf
  373 402 21 4)))) (.node 510 (.node 435 (.leaf 403 435 21 7) (.node 470 (.leaf 436 470 22 7)
  (.leaf 471 510 23 7))) (.node 650 (.node 570 (.leaf 511 570 24 7) (.leaf 571 650 26 7)) (.node
  767 (.leaf 651 767 28 8) (.leaf 768 824 29 4))))),
  (33, 13, .node 398 (.node 300 (.node 236 (.leaf 192 236 16 1) (.node 272 (.leaf 237 272 17 1)
  (.leaf 273 300 18 1))) (.node 342 (.node 326 (.leaf 301 326 19 1) (.leaf 327 342 19 1)) (.node
  366 (.leaf 343 366 20 0) (.leaf 367 398 20 7)))) (.node 522 (.node 452 (.node 426 (.leaf 399 426
  21 7) (.leaf 427 452 22 7)) (.node 480 (.leaf 453 480 22 7) (.leaf 481 522 23 7))) (.node 650
  (.node 576 (.leaf 523 576 24 7) (.leaf 577 650 26 7)) (.node 762 (.leaf 651 762 28 7) (.leaf 763
  824 29 4))))),
  (33, 14, .node 396 (.node 300 (.node 258 (.node 227 (.leaf 192 227 16 1) (.leaf 228 258 17 1))
  (.node 282 (.leaf 259 282 17 1) (.leaf 283 300 18 1))) (.node 335 (.node 315 (.leaf 301 315 18
  1) (.leaf 316 335 19 6)) (.node 342 (.leaf 336 342 19 1) (.node 366 (.leaf 343 366 20 0) (.leaf
  367 396 20 7))))) (.node 506 (.node 440 (.node 416 (.leaf 397 416 21 4) (.leaf 417 440 21 8))
  (.node 468 (.leaf 441 468 22 7) (.leaf 469 506 23 7))) (.node 596 (.node 546 (.leaf 507 546 24
  7) (.leaf 547 596 25 7)) (.node 678 (.leaf 597 678 27 7) (.node 792 (.leaf 679 792 29 8) (.leaf
  793 824 29 4)))))) ]

private lemma k8CertsP1_12_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_12 = true := rfl

private def k8CertsP1_13 : List (ℕ × ℕ × QCert) := [
  (33, 15, .node 378 (.node 290 (.node 246 (.node 224 (.leaf 192 224 15 1) (.leaf 225 246 16 1))
  (.node 270 (.leaf 247 270 17 1) (.leaf 271 290 18 6))) (.node 324 (.node 306 (.leaf 291 306 18
  1) (.leaf 307 324 18 1)) (.node 342 (.leaf 325 342 19 1) (.node 360 (.leaf 343 360 19 0) (.leaf
  361 378 20 4))))) (.node 498 (.node 420 (.node 398 (.leaf 379 398 20 4) (.leaf 399 420 21 7))
  (.node 443 (.leaf 421 443 22 7) (.node 470 (.leaf 444 470 22 7) (.leaf 471 498 23 7)))) (.node
  558 (.node 524 (.leaf 499 524 23 8) (.leaf 525 558 24 7)) (.node 623 (.leaf 559 623 25 7) (.node
  722 (.leaf 624 722 27 7) (.leaf 723 824 29 7)))))),
  (33, 16, .node 378 (.node 290 (.node 246 (.node 224 (.leaf 192 224 15 1) (.leaf 225 246 16 1))
  (.node 270 (.leaf 247 270 17 1) (.leaf 271 290 18 6))) (.node 324 (.node 306 (.leaf 291 306 18
  1) (.leaf 307 324 18 1)) (.node 342 (.leaf 325 342 19 1) (.node 360 (.leaf 343 360 19 0) (.leaf
  361 378 20 4))))) (.node 498 (.node 420 (.node 398 (.leaf 379 398 20 4) (.leaf 399 420 21 7))
  (.node 443 (.leaf 421 443 22 7) (.node 470 (.leaf 444 470 22 7) (.leaf 471 498 23 7)))) (.node
  558 (.node 524 (.leaf 499 524 23 8) (.leaf 525 558 24 7)) (.node 623 (.leaf 559 623 25 7) (.node
  722 (.leaf 624 722 27 7) (.leaf 723 824 29 7)))))) ]

private lemma k8CertsP1_13_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_13 = true := rfl

private def k8CertsP1_14 : List (ℕ × ℕ × QCert) := [
  (33, 17, .node 396 (.node 300 (.node 258 (.node 227 (.leaf 192 227 16 1) (.leaf 228 258 17 1))
  (.node 282 (.leaf 259 282 17 1) (.leaf 283 300 18 1))) (.node 335 (.node 315 (.leaf 301 315 18
  1) (.leaf 316 335 19 6)) (.node 342 (.leaf 336 342 19 1) (.node 366 (.leaf 343 366 20 0) (.leaf
  367 396 20 7))))) (.node 506 (.node 440 (.node 416 (.leaf 397 416 21 4) (.leaf 417 440 21 8))
  (.node 468 (.leaf 441 468 22 7) (.leaf 469 506 23 7))) (.node 596 (.node 546 (.leaf 507 546 24
  7) (.leaf 547 596 25 7)) (.node 678 (.leaf 597 678 27 7) (.node 783 (.leaf 679 783 28 7) (.leaf
  784 824 29 4)))))),
  (33, 18, .node 398 (.node 300 (.node 236 (.leaf 192 236 16 1) (.node 272 (.leaf 237 272 17 1)
  (.leaf 273 300 18 1))) (.node 342 (.node 326 (.leaf 301 326 19 1) (.leaf 327 342 19 1)) (.node
  366 (.leaf 343 366 20 0) (.leaf 367 398 20 7)))) (.node 522 (.node 452 (.node 426 (.leaf 399 426
  21 7) (.leaf 427 452 22 7)) (.node 480 (.leaf 453 480 22 7) (.leaf 481 522 23 7))) (.node 650
  (.node 576 (.leaf 523 576 24 7) (.leaf 577 650 26 7)) (.node 756 (.leaf 651 756 28 8) (.leaf 757
  824 29 7))))),
  (33, 19, .node 402 (.node 315 (.node 240 (.leaf 192 240 16 1) (.node 278 (.leaf 241 278 17 1)
  (.leaf 279 315 18 1))) (.node 342 (.leaf 316 342 19 1) (.node 372 (.leaf 343 372 20 0) (.leaf
  373 402 21 4)))) (.node 510 (.node 435 (.leaf 403 435 21 7) (.node 470 (.leaf 436 470 22 7)
  (.leaf 471 510 23 7))) (.node 650 (.node 570 (.leaf 511 570 24 7) (.leaf 571 650 26 7)) (.node
  755 (.leaf 651 755 28 7) (.leaf 756 824 29 7))))) ]

private lemma k8CertsP1_14_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_14 = true := rfl

private def k8CertsP1_15 : List (ℕ × ℕ × QCert) := [
  (33, 20, .node 432 (.node 300 (.node 243 (.leaf 192 243 16 1) (.leaf 244 300 18 6)) (.node 342
  (.leaf 301 342 19 1) (.node 387 (.leaf 343 387 20 0) (.leaf 388 432 21 7)))) (.node 602 (.node
  474 (.leaf 433 474 22 7) (.node 524 (.leaf 475 524 23 7) (.leaf 525 602 25 7))) (.node 699
  (.leaf 603 699 27 7) (.node 792 (.leaf 700 792 29 7) (.leaf 793 824 29 4))))),
  (33, 21, .node 456 (.node 303 (.node 246 (.leaf 192 246 16 1) (.leaf 247 303 18 1)) (.node 342
  (.leaf 304 342 19 1) (.node 402 (.leaf 343 402 21 0) (.leaf 403 456 22 4)))) (.node 612 (.node
  522 (.leaf 457 522 23 7) (.leaf 523 612 25 7)) (.node 720 (.leaf 613 720 27 7) (.node 816 (.leaf
  721 816 29 7) (.leaf 817 824 29 4))))),
  (33, 22, .node 420 (.node 326 (.node 255 (.leaf 192 255 16 1) (.leaf 256 326 19 1)) (.node 342
  (.leaf 327 342 19 1) (.leaf 343 420 21 0))) (.node 587 (.node 488 (.leaf 421 488 23 7) (.leaf
  489 587 25 7)) (.node 702 (.leaf 588 702 27 7) (.node 795 (.leaf 703 795 29 8) (.leaf 796 824 29
  4))))),
  (33, 23, .node 438 (.node 336 (.node 258 (.leaf 192 258 17 1) (.leaf 259 336 19 1)) (.node 342
  (.leaf 337 342 19 1) (.leaf 343 438 21 0))) (.node 651 (.node 540 (.leaf 439 540 24 7) (.leaf
  541 651 26 8)) (.node 768 (.leaf 652 768 28 8) (.leaf 769 824 29 4)))),
  (33, 24, .node 467 (.node 258 (.leaf 192 258 17 1) (.node 342 (.leaf 259 342 19 1) (.leaf 343
  467 22 0))) (.node 720 (.node 588 (.leaf 468 588 25 7) (.leaf 589 720 27 7)) (.node 822 (.leaf
  721 822 29 7) (.leaf 823 824 29 4)))) ]

private lemma k8CertsP1_15_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_15 = true := rfl

private def k8CertsP1_16 : List (ℕ × ℕ × QCert) := [
  (33, 25, .node 480 (.node 272 (.leaf 192 272 17 1) (.node 342 (.leaf 273 342 19 1) (.leaf 343
  480 22 0))) (.node 623 (.leaf 481 623 25 7) (.node 762 (.leaf 624 762 28 8) (.leaf 763 824 29
  4)))),
  (33, 26, .node 506 (.node 276 (.leaf 192 276 17 1) (.node 342 (.leaf 277 342 19 1) (.leaf 343
  506 23 0))) (.node 660 (.leaf 507 660 26 7) (.node 792 (.leaf 661 792 29 7) (.leaf 793 824 29
  4)))),
  (33, 27, .node 342 (.node 290 (.leaf 192 290 18 1) (.leaf 291 342 19 1)) (.node 522 (.leaf 343
  522 23 0) (.node 702 (.leaf 523 702 27 7) (.leaf 703 824 29 7)))),
  (33, 28, .node 342 (.node 306 (.leaf 192 306 18 1) (.leaf 307 342 19 1)) (.node 546 (.leaf 343
  546 24 0) (.node 740 (.leaf 547 740 28 7) (.leaf 741 824 29 4)))),
  (33, 29, .node 342 (.node 324 (.leaf 192 324 18 1) (.leaf 325 342 19 1)) (.node 558 (.leaf 343
  558 24 0) (.node 768 (.leaf 559 768 28 7) (.leaf 769 824 29 4)))),
  (33, 30, .node 588 (.node 342 (.leaf 192 342 19 1) (.leaf 343 588 25 0)) (.node 810 (.leaf 589
  810 29 7) (.leaf 811 824 29 4))),
  (33, 31, .node 342 (.leaf 192 342 19 1) (.node 603 (.leaf 343 603 25 0) (.leaf 604 824 29 7))),
  (34, 0, .node 342 (.leaf 192 342 19 1) (.node 600 (.leaf 343 600 25 0) (.leaf 601 824 29 4))),
  (34, 1, .node 342 (.node 335 (.leaf 192 335 19 1) (.leaf 336 342 19 1)) (.node 578 (.leaf 343
  578 25 0) (.leaf 579 824 29 4))) ]

private lemma k8CertsP1_16_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_16 = true := rfl

private def k8CertsP1_17 : List (ℕ × ℕ × QCert) := [
  (34, 2, .node 342 (.node 315 (.leaf 192 315 18 1) (.leaf 316 342 19 1)) (.node 552 (.leaf 343
  552 24 0) (.node 792 (.leaf 553 792 29 7) (.leaf 793 824 29 4)))),
  (34, 4, .node 342 (.node 288 (.leaf 192 288 17 6) (.leaf 289 342 19 1)) (.node 510 (.leaf 343
  510 23 0) (.node 702 (.leaf 511 702 27 7) (.leaf 703 824 29 4)))),
  (34, 5, .node 342 (.node 272 (.leaf 192 272 17 1) (.leaf 273 342 19 1)) (.node 486 (.leaf 343
  486 23 0) (.node 656 (.leaf 487 656 26 7) (.leaf 657 824 29 7)))),
  (34, 6, .node 468 (.node 267 (.leaf 192 267 17 1) (.node 342 (.leaf 268 342 19 1) (.leaf 343 468
  22 0))) (.node 618 (.leaf 469 618 25 7) (.node 792 (.leaf 619 792 29 7) (.leaf 793 824 29 4)))),
  (34, 8, .node 435 (.node 332 (.node 258 (.leaf 192 258 17 6) (.leaf 259 332 19 1)) (.node 342
  (.leaf 333 342 19 1) (.leaf 343 435 21 0))) (.node 660 (.node 531 (.leaf 436 531 24 4) (.leaf
  532 660 26 7)) (.node 818 (.leaf 661 818 29 7) (.leaf 819 824 29 4)))),
  (34, 9, .node 416 (.node 312 (.node 251 (.leaf 192 251 16 6) (.leaf 252 312 18 6)) (.node 342
  (.leaf 313 342 19 1) (.leaf 343 416 21 0))) (.node 591 (.node 488 (.leaf 417 488 23 7) (.leaf
  489 591 25 7)) (.node 728 (.leaf 592 728 27 7) (.leaf 729 824 29 4)))),
  (34, 10, .node 399 (.node 300 (.node 243 (.leaf 192 243 16 1) (.leaf 244 300 18 6)) (.node 342
  (.leaf 301 342 19 1) (.leaf 343 399 20 0))) (.node 531 (.node 462 (.leaf 400 462 22 7) (.leaf
  463 531 24 7)) (.node 650 (.leaf 532 650 26 7) (.node 792 (.leaf 651 792 29 7) (.leaf 793 824 29
  4))))) ]

private lemma k8CertsP1_17_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_17 = true := rfl

private def k8CertsP1_18 : List (ℕ × ℕ × QCert) := [
  (34, 12, .node 378 (.node 300 (.node 227 (.leaf 192 227 16 1) (.node 258 (.leaf 228 258 17 1)
  (.leaf 259 300 18 6))) (.node 336 (.leaf 301 336 19 1) (.node 342 (.leaf 337 342 19 1) (.leaf
  343 378 20 0)))) (.node 498 (.node 411 (.leaf 379 411 21 4) (.node 447 (.leaf 412 447 22 4)
  (.leaf 448 498 23 7))) (.node 675 (.node 566 (.leaf 499 566 24 7) (.leaf 567 675 26 7)) (.node
  816 (.leaf 676 816 29 7) (.leaf 817 824 29 4))))),
  (34, 13, .node 372 (.node 290 (.node 224 (.leaf 192 224 15 6) (.node 258 (.leaf 225 258 17 1)
  (.leaf 259 290 18 1))) (.node 323 (.leaf 291 323 18 1) (.node 342 (.leaf 324 342 19 1) (.leaf
  343 372 20 0)))) (.node 480 (.node 402 (.leaf 373 402 21 4) (.node 438 (.leaf 403 438 21 7)
  (.leaf 439 480 22 7))) (.node 627 (.node 542 (.leaf 481 542 24 7) (.leaf 543 627 26 5)) (.node
  756 (.leaf 628 756 28 7) (.leaf 757 824 29 4))))) ]

private lemma k8CertsP1_18_valid :
    checkGridCert 128 7 343 920 192 824 k8CertsP1_18 = true := rfl

private def k8ChunksPart1 : List (List (ℕ × ℕ × QCert)) := [
  k8CertsP1_0, k8CertsP1_1, k8CertsP1_2, k8CertsP1_3, k8CertsP1_4, k8CertsP1_5, k8CertsP1_6,
  k8CertsP1_7, k8CertsP1_8, k8CertsP1_9, k8CertsP1_10, k8CertsP1_11, k8CertsP1_12, k8CertsP1_13,
  k8CertsP1_14, k8CertsP1_15, k8CertsP1_16, k8CertsP1_17, k8CertsP1_18 ]

private lemma k8ChunksPart1_valid :
    checkChunks 128 7 343 920 192 824 k8ChunksPart1 = true := by
  dsimp [k8ChunksPart1]
  rw [checkChunks_cons, k8CertsP1_0_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_1_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_2_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_3_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_4_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_5_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_6_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_7_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_8_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_9_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_10_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_11_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_12_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_13_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_14_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_15_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_16_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_17_valid, Bool.true_and]
  rw [checkChunks_cons, k8CertsP1_18_valid, Bool.true_and]
  rfl

private def k8CoversPart1 : Bool :=
  (List.range 3).all fun da ↦
    let a := 32 + da
    (List.range (65 - a)).all fun b ↦
      if ((32 ≤ a && a < 34) || (a == 34 && b ≤ 13)) && isApproxGrid 7 a b then
        k8ChunksPart1.any (gridContains a b)
      else true

private lemma k8CoversPart1_valid : k8CoversPart1 = true := rfl

/-- Certified $k = 8$ `QCert` optimality check for Part 1 grid points:
`(32 ≤ a ∧ a < 34) ∨ (a = 34 ∧ b ≤ 13)`. -/
theorem k8Part1_checkQCert {a b : ℕ}
    (hdom : (32 ≤ a ∧ a < 34) ∨ (a = 34 ∧ b ≤ 13))
    (hab : a + b ≤ 64) (hgrid : isApproxGrid 7 a b = true) :
    ∃ c, checkQCert 128 7 343 920 a b 192 824 c = true := by
  have hcov := k8CoversPart1_valid
  dsimp [k8CoversPart1] at hcov
  simp only [List.all_eq_true, List.mem_range] at hcov
  have hda : a - 32 < 3 := by omega
  have ha_eq : 32 + (a - 32) = a := by omega
  have hb : b < 65 - (32 + (a - 32)) := by omega
  have h1 := hcov (a - 32) hda b hb
  rw [ha_eq] at h1
  have hcond : ((((decide (32 ≤ a) && decide (a < 34)) ||
      (a == 34 && decide (b ≤ 13))) && isApproxGrid 7 a b)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨?_, hgrid⟩
    rcases hdom with ⟨ha1, ha2⟩ | ⟨rfl, hb13⟩
    · exact Or.inl ⟨ha1, ha2⟩
    · exact Or.inr ⟨rfl, hb13⟩
  simp only [hcond, ↓reduceIte] at h1
  obtain ⟨ch, hch, c, hmem⟩ := any_gridContains_mem h1
  exact ⟨c, checkChunks_mem 128 7 343 920 192 824 ⟨ch, hch, hmem⟩ k8ChunksPart1_valid⟩

end Papers.arxiv_2301_08298
