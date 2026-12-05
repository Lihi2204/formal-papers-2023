/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Brown, Carson Cheng, Tanner Jacobi,
   Maia Karpovich, Matthias Merzenich, David Raucci, Mitchell Riley, "Conway's Game of Life is
   Omniperiodic", arXiv:2312.02799 (v1), https://arxiv.org/abs/2312.02799v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2312_02799.BitboardWitness

/-!
# Gallery Oscillators (Periods 1–20)

Bitboard oscillator certificates for the Gallery patterns of periods `1` through `20` in
`omniperiodicity.tex` (`arXiv:2312.02799v1`).

## Main declarations

* `Papers.arxiv_2312_02799.gallery1Config` .. `gallery20Config`: decoded initial configurations.
* `Papers.arxiv_2312_02799.isFiniteOscillator_gallery1` .. `isFiniteOscillator_gallery20`:
  exact minimal-period finite oscillator proofs for `1 ≤ p ≤ 20`.
* `Papers.arxiv_2312_02799.isStillLife_gallery1`: `(p1) Block` is a still life of
  `Dynamics.conwayLife`.
* `Papers.arxiv_2312_02799.isStrictlyVolatile_gallery1`: `(p1) Block` is strictly volatile of
  period `1`.
* `Papers.arxiv_2312_02799.not_isStrictlyVolatile_gallery2` .. `not_isStrictlyVolatile_gallery7`,
  `not_isStrictlyVolatile_gallery9` .. `not_isStrictlyVolatile_gallery13`,
  `not_isStrictlyVolatile_gallery16` .. `not_isStrictlyVolatile_gallery20`: negative
  strict-volatility certificates via constant-live stator cells.

## Source correspondence

* Gallery, patterns `(p1)` through `(p20)` (`lines 720–853` of `omniperiodicity.tex`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_02799

/-- Initial `4 × 4` packed bitboard for Gallery period-1 pattern `(p1) Block`. -/
def gallery1Bitboard : ℕ := 1632

/-- Gallery period-1 oscillator `(p1) Block` decoded onto `ℤ × ℤ → Bool`. -/
def gallery1Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 4 4 gallery1Bitboard

/-- Definitional expansion of `gallery1Config`. -/
theorem gallery1Config_def :
    gallery1Config = Dynamics.decodeBitboard 4 4 gallery1Bitboard := rfl

private def gallery1Trace : List ℕ := [
    1632
  ]

/-- `(p1) Block` is a finite oscillator of `Dynamics.conwayLife` of exact period `1`. -/
theorem isFiniteOscillator_gallery1 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery1Config 1 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery1Trace) rfl

/-- `(p1) Block` is a still life of `Dynamics.conwayLife`. -/
theorem isStillLife_gallery1 :
    Dynamics.IsStillLife Dynamics.conwayLife gallery1Config :=
  Dynamics.isStillLife_def Dynamics.conwayLife gallery1Config ▸ isFiniteOscillator_gallery1

/-- `(p1) Block` is strictly volatile of period `1`. -/
theorem isStrictlyVolatile_gallery1 :
    Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery1Config 1 :=
  isStillLife_gallery1.isStrictlyVolatile

/-- Initial `5 × 5` packed bitboard for Gallery period-2 pattern `(p2) Blinker`. -/
def gallery2Bitboard : ℕ := 14336

/-- Gallery period-2 oscillator `(p2) Blinker` decoded onto `ℤ × ℤ → Bool`. -/
def gallery2Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 5 5 gallery2Bitboard

/-- Definitional expansion of `gallery2Config`. -/
theorem gallery2Config_def :
    gallery2Config = Dynamics.decodeBitboard 5 5 gallery2Bitboard := rfl

private def gallery2Trace : List ℕ := [
    135296,
    14336
  ]

/-- `(p2) Blinker` is a finite oscillator of `Dynamics.conwayLife` of exact period `2`. -/
theorem isFiniteOscillator_gallery2 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery2Config 2 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery2Trace) rfl

/-- `(p2) Blinker` is not strictly volatile of period `2`. -/
theorem not_isStrictlyVolatile_gallery2 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery2Config 2 := by
  rw [gallery2Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery2Trace) rfl
    (by decide) 12 (by decide) rfl

/-- Initial `17 × 17` packed bitboard for Gallery period-3 pattern `(p3) Pulsar`. -/
def gallery3Bitboard : ℕ := 0x71c000004284214210a1038e000000e3810a10850842840000071c000000000

/-- Gallery period-3 oscillator `(p3) Pulsar` decoded onto `ℤ × ℤ → Bool`. -/
def gallery3Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 17 17 gallery3Bitboard

/-- Definitional expansion of `gallery3Config`. -/
theorem gallery3Config_def :
    gallery3Config = Dynamics.decodeBitboard 17 17 gallery3Bitboard := rfl

private def gallery3Trace : List ℕ := [
    0x4100208018c0000073670aaa018c0000006300aaa1cd9c000006300208010400000,
    0x60c018c04aa43b6e0aaa038e000000e380aaa0edb84aa40630060c000000000,
    0x71c000004284214210a1038e000000e3810a10850842840000071c000000000
  ]

/-- `(p3) Pulsar` is a finite oscillator of `Dynamics.conwayLife` of exact period `3`. -/
theorem isFiniteOscillator_gallery3 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery3Config 3 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery3Trace) rfl

/-- `(p3) Pulsar` is not strictly volatile of period `3`. -/
theorem not_isStrictlyVolatile_gallery3 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery3Config 3 := by
  rw [gallery3Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery3Trace) rfl
    (by decide) 87 (by decide) rfl

/-- Initial `14 × 14` packed bitboard for Gallery period-4 pattern `(p4) Pinwheel`. -/
def gallery4Bitboard : ℕ := 0x6001800000781a106c402560a581e000001800600000

/-- Gallery period-4 oscillator `(p4) Pinwheel` decoded onto `ℤ × ℤ → Bool`. -/
def gallery4Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 14 14 gallery4Bitboard

/-- Definitional expansion of `gallery4Config`. -/
theorem gallery4Config_def :
    gallery4Config = Dynamics.decodeBitboard 14 14 gallery4Bitboard := rfl

private def gallery4Trace : List ℕ := [
    0x6001800000781a506c4029608581e000001800600000,
    0x6001800000781a506a4023608581e000001800600000,
    0x6001800000781a1069402360a581e000001800600000,
    0x6001800000781a106c402560a581e000001800600000
  ]

/-- `(p4) Pinwheel` is a finite oscillator of `Dynamics.conwayLife` of exact period `4`. -/
theorem isFiniteOscillator_gallery4 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery4Config 4 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery4Trace) rfl

/-- `(p4) Pinwheel` is not strictly volatile of period `4`. -/
theorem not_isStrictlyVolatile_gallery4 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery4Config 4 := by
  rw [gallery4Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery4Trace) rfl
    (by decide) 71 (by decide) rfl

/-- Initial `10 × 10` packed bitboard for Gallery period-5 pattern `(p5) Octagon 2`. -/
def gallery5Bitboard : ℕ := 0x301208440902210480c000

/-- Gallery period-5 oscillator `(p5) Octagon 2` decoded onto `ℤ × ℤ → Bool`. -/
def gallery5Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 10 10 gallery5Bitboard

/-- Definitional expansion of `gallery5Config`. -/
theorem gallery5Config_def :
    gallery5Config = Dynamics.decodeBitboard 10 10 gallery5Bitboard := rfl

private def gallery5Trace : List ℕ := [
    0x301e08461986210780c000,
    0x48121b6120486d84812000,
    0x120b4120482d04800000,
    0x1e0b4330cc2d07800000,
    0x301208440902210480c000
  ]

/-- `(p5) Octagon 2` is a finite oscillator of `Dynamics.conwayLife` of exact period `5`. -/
theorem isFiniteOscillator_gallery5 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery5Config 5 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery5Trace) rfl

/-- `(p5) Octagon 2` is not strictly volatile of period `5`. -/
theorem not_isStrictlyVolatile_gallery5 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery5Config 5 := by
  rw [gallery5Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery5Trace) rfl
    (by decide) 32 (by decide) rfl

/-- Initial `14 × 13` packed bitboard for Gallery period-6 pattern `(p6) $rats`. -/
def gallery6Bitboard : ℕ := 0x60008004002e00841b9050583d600800800300000

/-- Gallery period-6 oscillator `(p6) $rats` decoded onto `ℤ × ℤ → Bool`. -/
def gallery6Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 14 13 gallery6Bitboard

/-- Definitional expansion of `gallery6Config`. -/
theorem gallery6Config_def :
    gallery6Config = Dynamics.decodeBitboard 14 13 gallery6Bitboard := rfl

private def gallery6Trace : List ℕ := [
    0x60008004002e00841b3051583d600800800300000,
    0x60008004002e00a41b1051583d600800800300000,
    0x60008004002e00a41b9051583d600800800300000,
    0x60008004002e00841ad051583d600800800300000,
    0x60008004002e00841bd050583d600800800300000,
    0x60008004002e00841b9050583d600800800300000
  ]

/-- `(p6) $rats` is a finite oscillator of `Dynamics.conwayLife` of exact period `6`. -/
theorem isFiniteOscillator_gallery6 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery6Config 6 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery6Trace) rfl

/-- `(p6) $rats` is not strictly volatile of period `6`. -/
theorem not_isStrictlyVolatile_gallery6 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery6Config 6 := by
  rw [gallery6Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery6Trace) rfl
    (by decide) 57 (by decide) rfl

/-- Initial `12 × 13` packed bitboard for Gallery period-7 pattern `(p7) Burloaferimeter`. -/
def gallery7Bitboard : ℕ := 0x600600001e02565162501d0020040060000

/-- Gallery period-7 oscillator `(p7) Burloaferimeter` decoded onto `ℤ × ℤ → Bool`. -/
def gallery7Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 12 13 gallery7Bitboard

/-- Definitional expansion of `gallery7Config`. -/
theorem gallery7Config_def :
    gallery7Config = Dynamics.decodeBitboard 12 13 gallery7Bitboard := rfl

private def gallery7Trace : List ℕ := [
    0x600600001e02565962501d0020040060000,
    0x600600001e02165d62501d0020040060000,
    0x600600001e02165d62101d0020040060000,
    0x600600001e02165962101d0020040060000,
    0x600600001e02165362501d0020040060000,
    0x600600001e02165162501d0020040060000,
    0x600600001e02565162501d0020040060000
  ]

/-- `(p7) Burloaferimeter` is a finite oscillator of `Dynamics.conwayLife` of exact period `7`. -/
theorem isFiniteOscillator_gallery7 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery7Config 7 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery7Trace) rfl

/-- `(p7) Burloaferimeter` is not strictly volatile of period `7`. -/
theorem not_isStrictlyVolatile_gallery7 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery7Config 7 := by
  rw [gallery7Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery7Trace) rfl
    (by decide) 73 (by decide) rfl

/-- Initial `12 × 12` packed bitboard for Gallery period-8 pattern `(p8) Figure eight`. -/
def gallery8Bitboard : ℕ := 0x1c01c01c0038038038000000000

/-- Gallery period-8 oscillator `(p8) Figure eight` decoded onto `ℤ × ℤ → Bool`. -/
def gallery8Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 12 12 gallery8Bitboard

/-- Definitional expansion of `gallery8Config`. -/
theorem gallery8Config_def :
    gallery8Config = Dynamics.decodeBitboard 12 12 gallery8Bitboard := rfl

private def gallery8Trace : List ℕ := [
    0x80140220110088044028010000000,
    0x801c03a011008805c038010000000,
    0x1c02002202500a4044004038000000,
    0x801802c07201500a804e034018010000,
    0x1800004404201500a8042022000018000,
    0x800002e00d00b0074000010000000,
    0x1801a0010080058018000000000,
    0x1c01c01c0038038038000000000
  ]

/-- `(p8) Figure eight` is a finite oscillator of `Dynamics.conwayLife` of exact period `8`. -/
theorem isFiniteOscillator_gallery8 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery8Config 8 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery8Trace) rfl

/-- Initial `18 × 13` packed bitboard for Gallery period-9 pattern `(p9) Worker bee`. -/
def gallery9Bitboard : ℕ := 0x600188004280506018000000fc0000006018280508004600180000

/-- Gallery period-9 oscillator `(p9) Worker bee` decoded onto `ℤ × ℤ → Bool`. -/
def gallery9Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 18 13 gallery9Bitboard

/-- Definitional expansion of `gallery9Config`. -/
theorem gallery9Config_def :
    gallery9Config = Dynamics.decodeBitboard 18 13 gallery9Bitboard := rfl

private def gallery9Trace : List ℕ := [
    0x60018800428050601801e00078001e006018280508004600180000,
    0x600188004280506318012000840012006318280508004600180000,
    0x60018800428050631801e000cc001e006318280508004600180000,
    0x600188004280506498021000840021006498280508004600180000,
    0x600188004280507038073801ce0073807038280508004600180000,
    0x6001880042c0d040080120023100120040082c0d08004600180000,
    0x60018800428050601800c00078000c006018280508004600180000,
    0x600188004280506018012000480012006018280508004600180000,
    0x600188004280506018000000fc0000006018280508004600180000
  ]

/-- `(p9) Worker bee` is a finite oscillator of `Dynamics.conwayLife` of exact period `9`. -/
theorem isFiniteOscillator_gallery9 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery9Config 9 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery9Trace) rfl

/-- `(p9) Worker bee` is not strictly volatile of period `9`. -/
theorem not_isStrictlyVolatile_gallery9 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery9Config 9 := by
  rw [gallery9Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery9Trace) rfl
    (by decide) 19 (by decide) rfl

/-- Initial `15 × 15` packed bitboard for Gallery period-10 pattern `(p10) 42P10.3`. -/
def gallery10Bitboard : ℕ := 0x60012001201da14243510081c17c810801e0000006000c00000

/-- Gallery period-10 oscillator `(p10) 42P10.3` decoded onto `ℤ × ℤ → Bool`. -/
def gallery10Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 15 15 gallery10Bitboard

/-- Definitional expansion of `gallery10Config`. -/
theorem gallery10Config_def :
    gallery10Config = Dynamics.decodeBitboard 15 15 gallery10Bitboard := rfl

private def gallery10Trace : List ℕ := [
    0x60012001201da14a436100a9c17c810801e0000006000c00000,
    0x60012001201da14a435300a9c154810801e0000006000c00000,
    0x60012001201da14a435700a9c144810801e0000006000c00000,
    0x60012001201da148435500a9c16c812801e0000006000c00000,
    0x60012001201da14a435300a9c144810801e0000006000c00000,
    0x60012001201da14a435700a1c16c812801e0000006000c00000,
    0x60012001201da148435700a1c17c810801e0000006000c00000,
    0x60012001201da148435300a1c17c810801e0000006000c00000,
    0x60012001201da14a435900a1c17c810801e0000006000c00000,
    0x60012001201da14243510081c17c810801e0000006000c00000
  ]

/-- `(p10) 42P10.3` is a finite oscillator of `Dynamics.conwayLife` of exact period `10`. -/
theorem isFiniteOscillator_gallery10 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery10Config 10 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery10Trace) rfl

/-- `(p10) 42P10.3` is not strictly volatile of period `10`. -/
theorem not_isStrictlyVolatile_gallery10 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery10Config 10 := by
  rw [gallery10Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery10Trace) rfl
    (by decide) 91 (by decide) rfl

/-- Initial `14 × 14` packed bitboard for Gallery period-11 pattern `(p11) 38P11.1`. -/
def gallery11Bitboard : ℕ := 0x3000c010007f000206341050205841608401500360000

/-- Gallery period-11 oscillator `(p11) 38P11.1` decoded onto `ℤ × ℤ → Bool`. -/
def gallery11Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 14 14 gallery11Bitboard

/-- Definitional expansion of `gallery11Config`. -/
theorem gallery11Config_def :
    gallery11Config = Dynamics.decodeBitboard 14 14 gallery11Bitboard := rfl

private def gallery11Trace : List ℕ := [
    0x3000c010007f0022063410d0205843608401500360000,
    0x3000c010007f0022066410d0215843608401500360000,
    0x3000c010007f000206641150235841608401500360000,
    0x3000c010007f000206741150235841608401500360000,
    0x3000c010007f000206541110235841608401500360000,
    0x3000c010007f000206241150225841608401500360000,
    0x3000c010007f002206341150225843608401500360000,
    0x3000c010007f002206741150235843608401500360000,
    0x3000c010007f000206d41110235845608401500360000,
    0x3000c010007f000206e4175023584d60a401500360000,
    0x3000c010007f000206341050205841608401500360000
  ]

/-- `(p11) 38P11.1` is a finite oscillator of `Dynamics.conwayLife` of exact period `11`. -/
theorem isFiniteOscillator_gallery11 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery11Config 11 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery11Trace) rfl

/-- `(p11) 38P11.1` is not strictly volatile of period `11`. -/
theorem not_isStrictlyVolatile_gallery11 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery11Config 11 := by
  rw [gallery11Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery11Trace) rfl
    (by decide) 57 (by decide) rfl

/-- Initial `15 × 15` packed bitboard for Gallery period-12 pattern `(p12) Dinner table`. -/
def gallery12Bitboard : ℕ := 0x8001c060408185000c01c00380000060014302040c0700020000

/-- Gallery period-12 oscillator `(p12) Dinner table` decoded onto `ℤ × ℤ → Bool`. -/
def gallery12Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 15 15 gallery12Bitboard

/-- Definitional expansion of `gallery12Config`. -/
theorem gallery12Config_def :
    gallery12Config = Dynamics.decodeBitboard 15 15 gallery12Bitboard := rfl

private def gallery12Trace : List ℕ := [
    0x8001c06040818501dc01600280020060014302040c0700020000,
    0x8001c06040810d0244000002c0020060014302040c0700020000,
    0x8001c060408185000c00c00180030060014302040c0700020000,
    0x8001c060408185001c00e00240030063014302040c0700020000,
    0x8001c06040818d000400800240020064814102040c0700020000,
    0x8001c060408185000c00000380070060014302040c0700020000,
    0x8001c060408185000c008002800d0077014302040c0700020000,
    0x8001c060408185000c00800680000044816102040c0700020000,
    0x8001c060408185000c01800300060060014302040c0700020000,
    0x8001c060408185018c018004800e0070014302040c0700020000,
    0x8001c060408105024c00800480020040016302040c0700020000,
    0x8001c060408185000c01c00380000060014302040c0700020000
  ]

/-- `(p12) Dinner table` is a finite oscillator of `Dynamics.conwayLife` of exact period `12`. -/
theorem isFiniteOscillator_gallery12 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery12Config 12 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery12Trace) rfl

/-- `(p12) Dinner table` is not strictly volatile of period `12`. -/
theorem not_isStrictlyVolatile_gallery12 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery12Config 12 := by
  rw [gallery12Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery12Trace) rfl
    (by decide) 181 (by decide) rfl

/-- Initial `27 × 17` packed bitboard for Gallery period-13 pattern `(p13) Buckingham's p13`. -/
def gallery13Bitboard : ℕ :=
    (0x4a400003600000280000088000b001a076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320))

/-- Gallery period-13 oscillator `(p13) Buckingham's p13` decoded onto `ℤ × ℤ → Bool`. -/
def gallery13Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 27 17 gallery13Bitboard

/-- Definitional expansion of `gallery13Config`. -/
theorem gallery13Config_def :
    gallery13Config = Dynamics.decodeBitboard 27 17 gallery13Bitboard := rfl

private def gallery13Trace : List ℕ := [
    (0x6ac00003600000280000000000b001a076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x6ac000055000006c0000000000b001a076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x2a80000d5800006c0000000000b001a076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x2a80000d580000ee0000000000b001a076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x2a800009480001ab0000088000b001a076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x2a800009480001ab000018c000b001a076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x2a80000948000129000038e000b001a076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x2a80000d58000329800078f000ba0ba076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x2a800015540000280000088000a318a075005710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x2a8000094800002800001dc00093192072002710800211d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x2a800001400000aa000015400082a8207e003f10800211d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x4a400001400000280000356000a000a076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320)),
    (0x4a400003600000280000088000b001a076003710000011d800dc0a000a014001401000100000000
      ||| (0x4000001400003298000555000
        <<< 320))
  ]

/-- `(p13) Buckingham's p13` is a finite oscillator of `Dynamics.conwayLife` of exact period
`13`. -/
theorem isFiniteOscillator_gallery13 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery13Config 13 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery13Trace) rfl

/-- `(p13) Buckingham's p13` is not strictly volatile of period `13`. -/
theorem not_isStrictlyVolatile_gallery13 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery13Config 13 := by
  rw [gallery13Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery13Trace) rfl
    (by decide) 136 (by decide) rfl

/-- Initial `11 × 9` packed bitboard for Gallery period-14 pattern `(p14) Tumbler`. -/
def gallery14Bitboard : ℕ := 0x1b0360281542a863000000

/-- Gallery period-14 oscillator `(p14) Tumbler` decoded onto `ℤ × ℤ → Bool`. -/
def gallery14Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 11 9 gallery14Bitboard

/-- Definitional expansion of `gallery14Config`. -/
theorem gallery14Config_def :
    gallery14Config = Dynamics.decodeBitboard 11 9 gallery14Bitboard := rfl

private def gallery14Trace : List ℕ := [
    0x1b0000280506ac63000000,
    0x360000506ace3800000,
    0x6c0884a4a2882000,
    0x6c18c1b0a2882000,
    0xee1040a036082000,
    0x220c61540a036044000,
    0x630aa1540a03606c000,
    0x631ab0500a00006c000,
    0xe39ab05000036000000,
    0x208a29290881b000000000,
    0x208a286c18c1b000000000,
    0x208360281043b800000000,
    0x1103602815431822000000,
    0x1b0360281542a863000000
  ]

/-- `(p14) Tumbler` is a finite oscillator of `Dynamics.conwayLife` of exact period `14`. -/
theorem isFiniteOscillator_gallery14 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery14Config 14 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery14Trace) rfl

/-- Initial `18 × 11` packed bitboard for Gallery period-15 pattern `(p15) Pentadecathlon`. -/
def gallery15Bitboard : ℕ := 0x8400dec00840000000000000000000

/-- Gallery period-15 oscillator `(p15) Pentadecathlon` decoded onto `ℤ × ℤ → Bool`. -/
def gallery15Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 18 11 gallery15Bitboard

/-- Definitional expansion of `gallery15Config`. -/
theorem gallery15Config_def :
    gallery15Config = Dynamics.decodeBitboard 18 11 gallery15Bitboard := rfl

private def gallery15Trace : List ℕ := [
    0x1fe005e801fe0000000000000000000,
    0x3f00102008040102003f000000000000000,
    0x78003f001fe00c0c01fe003f000780000000000,
    0xc00084004080201008040201004080084000c000000,
    0x408030301c0e03030040800000000000000,
    0xc0c048481212048480c0c00000000000000,
    0xc0c048483f3f048480c0c00000000000000,
    0xc0c084842121084840c0c00000000000000,
    0x484873f384848000000000000000000,
    0x4b481ede04b48000000000000000000,
    0x4b48321304b48000000000000000000,
    0xc48c3e1f0c48c000000000000000000,
    0x9864473889864000000000000000000,
    0x14a06925814a0000000000000000000,
    0x8400dec00840000000000000000000
  ]

/-- `(p15) Pentadecathlon` is a finite oscillator of `Dynamics.conwayLife` of exact period `15`. -/
theorem isFiniteOscillator_gallery15 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery15Config 15 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery15Trace) rfl

/-- Initial `26 × 20` packed bitboard for Gallery period-16 pattern `(p16) Two pre-L hassler`. -/
def gallery16Bitboard : ℕ :=
    (0x3000000e00007000000c00000300000000000200101d9866e78618781800600000000000000
      ||| (0x600181e1861e76619b80800400000000000c
        <<< 320))

/-- Gallery period-16 oscillator `(p16) Two pre-L hassler` decoded onto `ℤ × ℤ → Bool`. -/
def gallery16Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 26 20 gallery16Bitboard

/-- Definitional expansion of `gallery16Config`. -/
theorem gallery16Config_def :
    gallery16Config = Dynamics.decodeBitboard 26 20 gallery16Bitboard := rfl

private def gallery16Trace : List ℕ := [
    (0x4000008a000051000002000003000000000026001911986624061808f0003c0000000000000
      ||| (0x3c000f101860246619889800640000000000c
        <<< 320)),
    (0x4000008c000031000002000001000000000006001819986665261928e0001c1800060000000
      ||| (0x600018380007149864a666199818006000000000008
        <<< 320)),
    (0x500000cc00003300000a00000000000000000600181a5869642619081000202800050000000
      ||| (0xa0001404000810986426961a5818006000000000000
        <<< 320)),
    (0x100000f200004f0000080000000000000000060018187878666e1d981000200000000000000
      ||| (0x4000819b876661e1e1818006000000000000
        <<< 320)),
    (0x1800000c2000043000001800000000000000003c0f0180840666211981902600000000000000
      ||| (0x64098198846660210180f03c000000000000
        <<< 320)),
    (0x3800000e4000027000001c00000000006018001c0e0192852666619981800600000000000000
      ||| (0x60018199866664a149807038001806000000
        <<< 320)),
    (0x280000104000020800001400000200005028002001019084266961a581800600000000000000
      ||| (0x600181a5869664210980800400140a000040
        <<< 320)),
    (0x3000001c0000003800000c0000030000000000200101d9866e78618781800600000000000000
      ||| (0x600181e1861e76619b8080040000000000c0
        <<< 320)),
    (0x80000144000022800001000000300000000026001911986624061808f0003c0000000000000
      ||| (0x3c000f10186024661988980064000000000c0
        <<< 320)),
    (0x800000c4000023000001000000200000000006001819986665261928e0001c1800060000000
      ||| (0x600018380007149864a666199818006000000000040
        <<< 320)),
    (0x2800000cc00003300000140000000000000000600181a5869642619081000202800050000000
      ||| (0xa0001404000810986426961a5818006000000000000
        <<< 320)),
    (0x20000013c00003c8000004000000000000000060018187878666e1d981000200000000000000
      ||| (0x4000819b876661e1e1818006000000000000
        <<< 320)),
    (0x6000010c000030800006000000000000000003c0f0180840666211981902600000000000000
      ||| (0x64098198846660210180f03c000000000000
        <<< 320)),
    (0x7000009c00003900000e000000000006018001c0e0192852666619981800600000000000000
      ||| (0x60018199866664a149807038001806000000
        <<< 320)),
    (0x5000008200004100000a000001000005028002001019084266961a581800600000000000000
      ||| (0x600181a5869664210980800400140a000008
        <<< 320)),
    (0x3000000e00007000000c00000300000000000200101d9866e78618781800600000000000000
      ||| (0x600181e1861e76619b80800400000000000c
        <<< 320))
  ]

/-- `(p16) Two pre-L hassler` is a finite oscillator of `Dynamics.conwayLife` of exact period
`16`. -/
theorem isFiniteOscillator_gallery16 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery16Config 16 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery16Trace) rfl

/-- `(p16) Two pre-L hassler` is not strictly volatile of period `16`. -/
theorem not_isStrictlyVolatile_gallery16 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery16Config 16 := by
  rw [gallery16Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery16Trace) rfl
    (by decide) 79 (by decide) rfl

/-- Initial `17 × 15` packed bitboard for Gallery period-17 pattern `(p17) 54P17.1`. -/
def gallery17Bitboard : ℕ := 0x600028005400558028a066d014ab25b49a05011ac0c500028000800000

/-- Gallery period-17 oscillator `(p17) 54P17.1` decoded onto `ℤ × ℤ → Bool`. -/
def gallery17Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 17 15 gallery17Bitboard

/-- Definitional expansion of `gallery17Config`. -/
theorem gallery17Config_def :
    gallery17Config = Dynamics.decodeBitboard 17 15 gallery17Bitboard := rfl

private def gallery17Trace : List ℕ := [
    0x60002800540055802a206750140b25f49a45011ac0c500028000800000,
    0x60002800540055802aa06590142b25f49a85011ac0c500028000800000,
    0x60002800540055802aa06550142b25f49a85011ac0c500028000800000,
    0x60002800540055802aa06450142b25f49a85011ac0c500028000800000,
    0x600028005400558028a0665014ab25f49a85011ac0c500028000800000,
    0x600028005400558028a06650142b25549a85011ac0c500028000800000,
    0x600028005400558028a066d0142b25b49a25011ac0c500028000800000,
    0x60002800540055802a2066d0140b25f49a05011ac0c500028000800000,
    0x60002800540055802a206790140b25f49a05011ac0c500028000800000,
    0x600028005400558028a065b0142b25f49a05011ac0c500028000800000,
    0x60002800540055802a206690140b25f49a05011ac0c500028000800000,
    0x60002800540055802aa06730142b25f49a05011ac0c500028000800000,
    0x60002800540055802aa06550142b25f49a05011ac0c500028000800000,
    0x60002800540055802aa06450142b25f49a05011ac0c500028000800000,
    0x600028005400558028a0665014ab25f49a05011ac0c500028000800000,
    0x600028005400558028a06650142b25d49a05011ac0c500028000800000,
    0x600028005400558028a066d014ab25b49a05011ac0c500028000800000
  ]

/-- `(p17) 54P17.1` is a finite oscillator of `Dynamics.conwayLife` of exact period `17`. -/
theorem isFiniteOscillator_gallery17 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery17Config 17 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery17Trace) rfl

/-- `(p17) 54P17.1` is not strictly volatile of period `17`. -/
theorem not_isStrictlyVolatile_gallery17 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery17Config 17 := by
  rw [gallery17Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery17Trace) rfl
    (by decide) 103 (by decide) rfl

/-- Initial `41 × 32` packed bitboard for Gallery period-18 pattern `(p18) 117P18`. -/
def gallery18Bitboard : ℕ :=
    ((0x846f600001bd88400000210003000300000140028000002001000000180180000000000000000000
        ||| (0x400000000ce0000000060000000000000600600000020010000005000a000003000300021000000
          <<< 320))
      ||| ((0xc000c000005000a00000080040000006006000000000000060000000003000000001800000000
        ||| (0x1801800000080040000014002800000c000c0008400000211bd800006f62100000084
          <<< 320))
        <<< 640))

/-- Gallery period-18 oscillator `(p18) 117P18` decoded onto `ℤ × ℤ → Bool`. -/
def gallery18Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 41 32 gallery18Bitboard

/-- Definitional expansion of `gallery18Config`. -/
theorem gallery18Config_def :
    gallery18Config = Dynamics.decodeBitboard 41 32 gallery18Bitboard := rfl

private def gallery18Trace : List ℕ := [
    ((0xfe2f400000bd1fe000007f8003000300000140028000002001000000180180000000000000000000
        ||| (0x1200000000c60000000062000000000000600600000020010000005000a00000300030007f800001
          <<< 320))
      ||| ((0xc000c000005000a00000080040000006006000000000000060000000003000000001800000000
        ||| (0x1801800000080040000014002800000c000c001fe000007f8bd000002f47f800001fe
          <<< 320))
        <<< 640)),
    ((0x24020000100902000004087e300031f800140028000002001000000180180000000000000000000
        ||| (0x1200000000ce0000000063000000000000600600000020010000005000a0007e300031f840800001
          <<< 320))
      ||| ((0x1f8c000c7e0005000a00000080040000006006000000000000060000000003000000001800000000
        ||| (0x18018000000800400000140028001f8c000c7e1020000040900800004024080000102
          <<< 320))
        <<< 640)),
    ((0xfe60600001819fe000007f87e300031f81e140028780002001000000180180000000000000000000
        ||| (0x1200000000c90000000065000000000000600600000020010000785000a1e07e300031f87f800001
          <<< 320))
      ||| ((0x1f8c000c7e0785000a1e000080040000006006000000000000060000000003000000001800000000
        ||| (0x1801800000080040001e140028781f8c000c7e1fe000007f981800006067f800001fe
          <<< 320))
        <<< 640)),
    ((0x14020000100a0100000804813000320421140028840602001018000180180000000000000000000
        ||| (0x1200000000db0000000062000000000000600600006020010180845000a210813000320480400002
          <<< 320))
      ||| ((0x204c000c810845000a21018080040600006006000000000000060000000003000000001800000000
        ||| (0x1801800018080040602114002884204c000c812010000080500800004028040000201
          <<< 320))
        <<< 640)),
    ((0x36070000381b0380001c0e8170003a0400140028000002001000000180180000000000000000000
        ||| (0x3200000000fb0000000077000000000080600600000020010000005000a0008170003a05c0e00007
          <<< 320))
      ||| ((0xa05c000e810005000a00000080040000006006000000000000060000000003000000001800000000
        ||| (0x1801800000080040000014002800205c000e8170380001c0d81c0000e06c0e0000703
          <<< 320))
        <<< 640)),
    ((0x8410880004420840000021281100022040034002c000002001000000180180000000000000000000
        ||| (0x820000000081000000004400000000108060060000002001000000d000b000811000220521000000
          <<< 320))
      ||| ((0xa044000881000d000b00000080040000006006000000000000060000000003000000003800000000
        ||| (0x1801800000080040000034002c0020440008814840000021042200011082100000084
          <<< 320))
        <<< 640)),
    ((0x8639c00000e718600000618003000300000140028000002001000000180180000000000000000000
        ||| (0xa00000000c00000000060000000000000600600000020010000005000a000003000300061800001
          <<< 320))
      ||| ((0xc000c000005000a00000080040000006006000000000000060000000023000000001800000000
        ||| (0x1801800000080040000014002800000c000c0018600000618e70000039c6180000186
          <<< 320))
        <<< 640)),
    ((0x4a492000012494a00000528003000300000140028000002001000000180180000000000000000000
        ||| (0x800000000c00000000060000000000000600600000020010000005000a000003000300052800001
          <<< 320))
      ||| ((0xc000c000005000a00000080040000006006000000000000060000000033000000003000000000
        ||| (0x1801800000080040000014002800000c000c0014a000005292480000492528000014a
          <<< 320))
        <<< 640)),
    ((0x846f600001bd88400000210003000300000140028000002001000000180180000000000000000000
        ||| (0x1800000000c00000000060000000000000600600000020010000005000a000003000300021000000
          <<< 320))
      ||| ((0xc000c000005000a00000080040000006006000000000000060000000073000000002000000000
        ||| (0x1801800000080040000014002800000c000c0008400000211bd800006f62100000084
          <<< 320))
        <<< 640)),
    ((0xfe2f400000bd1fe000007f8003000300000140028000002001000000180180000000000000000000
        ||| (0x1800000000c00000000060000000000000600600000020010000005000a00000300030007f800001
          <<< 320))
      ||| ((0xc000c000005000a00000080040000006006000000000000460000000063000000004800000000
        ||| (0x1801800000080040000014002800000c000c001fe000007f8bd000002f47f800001fe
          <<< 320))
        <<< 640)),
    ((0x24020000100902000004087e300031f800140028000002001000000180180000000000000000000
        ||| (0x1800000000c00000000060000000000000600600000020010000005000a0007e300031f840800001
          <<< 320))
      ||| ((0x1f8c000c7e0005000a00000080040000006006000000000000c60000000073000000004800000000
        ||| (0x18018000000800400000140028001f8c000c7e1020000040900800004024080000102
          <<< 320))
        <<< 640)),
    ((0xfe60600001819fe000007f87e300031f81e140028780002001000000180180000000000000000000
        ||| (0x1800000000c00000000060000000000000600600000020010000785000a1e07e300031f87f800001
          <<< 320))
      ||| ((0x1f8c000c7e0785000a1e000080040000006006000000000000a60000000093000000004800000000
        ||| (0x1801800000080040001e140028781f8c000c7e1fe000007f981800006067f800001fe
          <<< 320))
        <<< 640)),
    ((0x14020000100a0100000804813000320421140028840602001018000180180000000000000000000
        ||| (0x1800000000c00000000060000000000000600600006020010180845000a210813000320480400002
          <<< 320))
      ||| ((0x204c000c810845000a210180800406000060060000000000004600000000db000000004800000000
        ||| (0x1801800018080040602114002884204c000c812010000080500800004028040000201
          <<< 320))
        <<< 640)),
    ((0x36070000381b0380001c0e8170003a0400140028000002001000000180180000000000000000000
        ||| (0x1800000000c00000000060000000000000600600000020010000005000a0008170003a05c0e00007
          <<< 320))
      ||| ((0xa05c000e810005000a00000080040000006006010000000000ee00000000df000000004c00000000
        ||| (0x1801800000080040000014002800205c000e8170380001c0d81c0000e06c0e0000703
          <<< 320))
        <<< 640)),
    ((0x8410880004420840000021281100022040034002c000002001000000180180000000000000000000
        ||| (0x1c00000000c0000000006000000000000060060000002001000000d000b000811000220521000000
          <<< 320))
      ||| ((0xa044000881000d000b00000080040000006006010800000000220000000081000000004100000000
        ||| (0x1801800000080040000034002c0020440008814840000021042200011082100000084
          <<< 320))
        <<< 640)),
    ((0x8639c00000e718600000618003000300000140028000002001000000180180000000000000000000
        ||| (0x1800000000c40000000060000000000000600600000020010000005000a000003000300061800001
          <<< 320))
      ||| ((0xc000c000005000a00000080040000006006000000000000060000000003000000005000000000
        ||| (0x1801800000080040000014002800000c000c0018600000618e70000039c6180000186
          <<< 320))
        <<< 640)),
    ((0x4a492000012494a00000528003000300000140028000002001000000180180000000000000000000
        ||| (0xc00000000cc0000000060000000000000600600000020010000005000a000003000300052800001
          <<< 320))
      ||| ((0xc000c000005000a00000080040000006006000000000000060000000003000000001000000000
        ||| (0x1801800000080040000014002800000c000c0014a000005292480000492528000014a
          <<< 320))
        <<< 640)),
    ((0x846f600001bd88400000210003000300000140028000002001000000180180000000000000000000
        ||| (0x400000000ce0000000060000000000000600600000020010000005000a000003000300021000000
          <<< 320))
      ||| ((0xc000c000005000a00000080040000006006000000000000060000000003000000001800000000
        ||| (0x1801800000080040000014002800000c000c0008400000211bd800006f62100000084
          <<< 320))
        <<< 640))
  ]

/-- `(p18) 117P18` is a finite oscillator of `Dynamics.conwayLife` of exact period `18`. -/
theorem isFiniteOscillator_gallery18 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery18Config 18 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery18Trace) rfl

/-- `(p18) 117P18` is not strictly volatile of period `18`. -/
theorem not_isStrictlyVolatile_gallery18 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery18Config 18 := by
  rw [gallery18Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery18Trace) rfl
    (by decide) 821 (by decide) rfl

/-- Initial `34 × 23` packed bitboard for Gallery period-19 pattern `(p19) Cribbage`. -/
def gallery19Bitboard : ℕ :=
    (0x230007000f2000000028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c0005000000013c00380031001103030708214082211040a104383030220
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320))

/-- Gallery period-19 oscillator `(p19) Cribbage` decoded onto `ℤ × ℤ → Bool`. -/
def gallery19Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 34 23 gallery19Bitboard

/-- Definitional expansion of `gallery19Config`. -/
theorem gallery19Config_def :
    gallery19Config = Dynamics.decodeBitboard 34 23 gallery19Bitboard := rfl

private def gallery19Trace : List ℕ := [
    (0x4230007000f2000e00028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c00050001c0013c00380031081f0303070c614083e1f040a18c3830303e0
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0xe230008000f2001100028000400f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc0080005000220013c000400311c2083030888214084120840a104443030410
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0xe230008010f2000000028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c0005000000013c200400311c0183030f9c714086331840a38e7c3030600
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x1230018038f2000000028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c0005000000013c70060031222243031054914088804440a24a823030911
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0xf630018038f2000004028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c0005008000013c70060031be2243033009b9408c1e0c40a764033030911
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x1030018045f200000e028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c000501c000013e880600302206230307ed8940801e0040a46df83031181
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x5a3000c056f200000e428000c10f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc20c000509c000013da80c0031680c4303070f814080000040a07c3830308c0
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0xa30006000f2000001c28000c39f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000be70c00050e0000013c00180031400103030f04814080000040a0483c3030200
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x7630004004f2000007828000c1c74000204440000700640000400b00000002000000018000000000
      ||| ((0x8038000088810000b8e0c0005078000013c80080031b80503030e00014082409040a0001c3030280
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x4630004000f2000004a28000c2034000204240000700640000400b00000002000000018000000000
      ||| ((0x8038000090810000b010c0005148000013c00080031880203030100814082805040a040203030100
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x63000000032000000628000c3174000200040000700640000400b00000002000000018000000000
      ||| ((0x8038000080010000ba30c0005180000013000000031800703030701c14081806040a0e0383030380
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x413000400052000000628000c0174000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000ba00c0005180000012800080032080503030502014080000040a010283030280
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x413000400072000000428000c0174000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000ba00c0005080000013800080032080603030200014080804040a000103030180
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x130006000f2000000028000c0174000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000ba00c0005000000013c00180032000603030701814080000040a060383030180
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x4230006000f2000000028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c0005000000013c00180031080903030201814080408040a060103030240
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x230006000f2000000028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c0005000000013c0018003100090303030381408140a040a070303030240
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x230006000f2000000028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c0005000000013c00180031000903030306c14081212040a0d8303030240
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x230006000f2000000028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c0005000000013c00180031001903030306c14083213040a0d8303030260
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320)),
    (0x230007000f2000000028000c00f4000200240000700640000400b00000002000000018000000000
      ||| ((0x8038000090010000bc00c0005000000013c00380031001103030708214082211040a104383030220
        ||| (0x60000000100000003400800009
          <<< 320))
        <<< 320))
  ]

/-- `(p19) Cribbage` is a finite oscillator of `Dynamics.conwayLife` of exact period `19`. -/
theorem isFiniteOscillator_gallery19 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery19Config 19 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery19Trace) rfl

/-- `(p19) Cribbage` is not strictly volatile of period `19`. -/
theorem not_isStrictlyVolatile_gallery19 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery19Config 19 := by
  rw [gallery19Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery19Trace) rfl
    (by decide) 239 (by decide) rfl

/-- Initial `18 × 18` packed bitboard for Gallery period-20 pattern `(p20) octagon on HW
emulator`. -/
def gallery20Bitboard : ℕ :=
0xc00c48049cfce0c0c040081a160030000000009000240036c00240009000db00090002400000

/-- Gallery period-20 oscillator `(p20) octagon on HW emulator` decoded onto `ℤ × ℤ → Bool`. -/
def gallery20Config : ℤ × ℤ → Bool :=
  Dynamics.decodeBitboard 18 18 gallery20Bitboard

/-- Definitional expansion of `gallery20Config`. -/
theorem gallery20Config_def :
    gallery20Config = Dynamics.decodeBitboard 18 18 gallery20Bitboard := rfl

private def gallery20Trace : List ℕ := [
    0xc00c49e49cfce0ffc04008180600000004000000002400168002400090005a00090000000000,
    0xc30c4a149c00e0c0c04fc8180600000000000000003c00168006600198005a000f0000000000,
    0xc00c48049c00e0ffc04fc819e600000000000060002400108008100204004200090001800000,
    0xc00c48049cfce0c0c040081a1600300000000060003c0010800c30030c0042000f0001800000,
    0xc00c49e49cfce0ffc0400818060000000000009000240036c00240009000db00090002400000,
    0xc30c4a149c00e0c0c04fc8180600000000000000002400168002400090005a00090000000000,
    0xc00c48049c00e0ffc04fc819e600000000000000003c00168006600198005a000f0000000000,
    0xc00c48049cfce0c0c040081a1600300000000060002400108008100204004200090001800000,
    0xc00c49e49cfce0ffc04008180600000000000060003c0010800c30030c0042000f0001800000,
    0xc30c4a149c00e0c0c04fc818060000000000009000240036c00240009000db00090002400000,
    0xc00c48049c00e0ffc04fc819e600000000000000002400168002400090005a00090000000000,
    0xc00c48049cfce0c0c040081a1600300000000000003c00168006600198005a000f0000000000,
    0xc00c49e49cfce0ffc04008180600000000000060002400108008100204004200090001800000,
    0xc30c4a149c00e0c0c04fc8180600000000000060003c0010800c30030c0042000f0001800000,
    0xc00c48049c00e0ffc04fc819e60000000000009000240036c00240009000db00090002400000,
    0xc00c48049cfce0c0c040081a1600300000000000002400168002400090005a00090000000000,
    0xc00c49e49cfce0ffc04008180600000000000000003c00168006600198005a000f0000000000,
    0xc30c4a149c00e0c0c04fc8180600000000000060002400108008100204004200090001800000,
    0xc00c48049c00e0ffc04fc819e600000000000060003c0010800c30030c0042000f0001800000,
    0xc00c48049cfce0c0c040081a160030000000009000240036c00240009000db00090002400000
  ]

/-- `(p20) octagon on HW emulator` is a finite oscillator of `Dynamics.conwayLife` of exact period
`20`. -/
theorem isFiniteOscillator_gallery20 :
    Dynamics.IsFiniteOscillator Dynamics.conwayLife gallery20Config 20 :=
  isFiniteOscillator_decodeBitboard_of_check (gs := gallery20Trace) rfl

/-- `(p20) octagon on HW emulator` is not strictly volatile of period `20`. -/
theorem not_isStrictlyVolatile_gallery20 :
    ¬ Dynamics.IsStrictlyVolatile Dynamics.conwayLife gallery20Config 20 := by
  rw [gallery20Config_def]
  exact not_isStrictlyVolatile_decodeBitboard_of_stator (gs := gallery20Trace) rfl
    (by decide) 253 (by decide) rfl

end Papers.arxiv_2312_02799
