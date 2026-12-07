module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilizimbeye Edjeou, Bernadette Faye, "Pell
   and Pell-Lucas numbers as difference of two repdigits", arXiv:2310.08422,
   https://arxiv.org/abs/2310.08422v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08422/README.md.
-/

public import PaperLib.Data.Rat.Interval
public import Papers.arxiv_2310_08422.ReductionLemmas

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integer-Scaled Interval Arithmetic and Series Enclosures (`arXiv:2310.08422`)

This module extends `PaperLib.Data.Rat.Interval` (`ScaledInterval`, `ScaledInterval.mem`)
with natural-number scaling/downscaling combinators, nearest-integer distance lower-bound
certificates (`distInt_ge_of_enc`, `checkDistIntGap`), and sound partial-sum evaluators for
`log ((1 + x) / (1 - x)) = 2 * atanh x` and `-log (1 - u)` used in the computational logarithm
bounds and Baker–Davenport reductions for `arXiv:2310.08422v1`.

## Main declarations

* `Papers.arxiv_2310_08422.scaleHi`, `Papers.arxiv_2310_08422.scaleS`,
  `Papers.arxiv_2310_08422.scaleBD2`: canonical natural scales `10 ^ 68`, `10 ^ 42`, and
  `10 ^ 28`, with exact downscaling factors `scaleDiff` and `scaleDiff28`.
* `Papers.arxiv_2310_08422.ivSmulNat`, `Papers.arxiv_2310_08422.ivDivNat`,
  `Papers.arxiv_2310_08422.ivDownscale`, together with soundness theorems `mem_ivSmulNat`,
  `mem_ivDivNat`, and `mem_ivDownscale`.
* `Papers.arxiv_2310_08422.distInt_ge_of_enc`, `Papers.arxiv_2310_08422.checkDistIntGap`,
  `Papers.arxiv_2310_08422.distInt_ge_of_checkDistIntGap`: nearest-integer distance gap
  certificates.
* `Papers.arxiv_2310_08422.ivAtanh2`, `Papers.arxiv_2310_08422.mem_ivAtanh2`,
  `Papers.arxiv_2310_08422.ivNegLogOneSub`,
  `Papers.arxiv_2310_08422.mem_ivNegLogOneSub`: certified series enclosures for
  `2 * atanh x` and `-log (1 - u)`.

## Source correspondence

* Supports certified logarithm evaluation and Baker–Davenport gap checks in Section 3 and the
  unnumbered section "Proof of Theorem 2" of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08422

/-! ### Natural-Number Scales -/

/-- High-precision natural scale `10 ^ 68` for fundamental constants and `q₇₀(τ₁)` checks. -/
abbrev scaleHi : ℕ := 10 ^ 68

/-- Downscaling ratio `10 ^ 26` between `scaleHi = 10 ^ 68` and `scaleS = 10 ^ 42`. -/
abbrev scaleDiff : ℕ := 10 ^ 26

/-- Intermediate natural scale `10 ^ 42` for `q₄₂(τ₁)` and `q₄₆(τ₂)` checks. -/
abbrev scaleS : ℕ := 10 ^ 42

/-- Working natural scale `10 ^ 28` for fast `q₄₆(τ₂)` Baker–Davenport checks. -/
abbrev scaleBD2 : ℕ := 10 ^ 28

/-- Downscaling ratio `10 ^ 40` between `scaleHi = 10 ^ 68` and `scaleBD2 = 10 ^ 28`. -/
abbrev scaleDiff28 : ℕ := 10 ^ 40

/-! ### Interval Operations and Soundness Theorems -/

/-- Interval scalar multiplication by a natural number. -/
@[expose] def ivSmulNat (c : ℕ) (I : ScaledInterval) : ScaledInterval :=
  ⟨(c : ℤ) * I.lo, (c : ℤ) * I.hi⟩

/-- Interval division by a positive natural number. -/
@[expose] def ivDivNat (I : ScaledInterval) (k : ℕ) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv I.lo k, ScaledInterval.ceilDiv I.hi k⟩

/-- Interval downscaling by `D` (`S * D ↦ S`). -/
@[expose] def ivDownscale (D : ℕ) (I : ScaledInterval) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv I.lo D, ScaledInterval.ceilDiv I.hi D⟩

/-- Soundness of natural-number interval scaling. -/
theorem mem_ivSmulNat {S : ℕ} (c : ℕ) {I : ScaledInterval} {x : ℝ} (hx : I.mem S x) :
    (ivSmulNat c I).mem S ((c : ℝ) * x) := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  refine ⟨?_, ?_⟩
  · change (((c : ℤ) * I.lo : ℤ) : ℝ) / S ≤ (c : ℝ) * x
    push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx.1 hc
  · change (c : ℝ) * x ≤ (((c : ℤ) * I.hi : ℤ) : ℝ) / S
    push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hx.2 hc

/-- Soundness of natural-number interval division. -/
theorem mem_ivDivNat {S : ℕ} (hS : 0 < S) {k : ℕ} (hk : 1 ≤ k) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S x) : (ivDivNat I k).mem S (x / k) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  refine ⟨?_, ?_⟩
  · calc (ScaledInterval.floorDiv I.lo k : ℝ) / S
        ≤ ((I.lo : ℝ) / k) / S :=
          div_le_div_of_nonneg_right (ScaledInterval.floorDiv_le_div hk) hSR.le
      _ = ((I.lo : ℝ) / S) / k := by ring
      _ ≤ x / k := div_le_div_of_nonneg_right hx.1 hkR.le
  · calc x / k ≤ ((I.hi : ℝ) / S) / k := div_le_div_of_nonneg_right hx.2 hkR.le
      _ = ((I.hi : ℝ) / k) / S := by ring
      _ ≤ (ScaledInterval.ceilDiv I.hi k : ℝ) / S :=
          div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv hk) hSR.le

/-- Soundness of interval downscaling `S * D ↦ S`. -/
theorem mem_ivDownscale {S D : ℕ} (hS : 0 < S) (hD : 0 < D) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem (S * D) x) : (ivDownscale D I).mem S x := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  refine ⟨?_, ?_⟩
  · calc (ScaledInterval.floorDiv I.lo D : ℝ) / S
        ≤ ((I.lo : ℝ) / D) / S :=
          div_le_div_of_nonneg_right (ScaledInterval.floorDiv_le_div hD) hSR.le
      _ = (I.lo : ℝ) / ((S * D : ℕ) : ℝ) := by push_cast; ring
      _ ≤ x := hx.1
  · calc x ≤ (I.hi : ℝ) / ((S * D : ℕ) : ℝ) := hx.2
      _ = ((I.hi : ℝ) / D) / S := by push_cast; ring
      _ ≤ (ScaledInterval.ceilDiv I.hi D : ℝ) / S :=
          div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv hD) hSR.le

/-! ### Nearest-Integer Distance Gap Certificates -/

/-- Nearest-integer distance lower bound from a `ScaledInterval` enclosure `I` of `μ`. -/
theorem distInt_ge_of_enc {S : ℕ} {E : ℤ} (hS : 0 < S) {q : ℕ} {μ : ℝ} {I : ScaledInterval}
    (hμ : I.mem S μ)
    (hgap : ((((q : ℤ) * I.lo) / (S : ℤ)) * (S : ℤ) + E ≤ (q : ℤ) * I.lo) ∧
            ((q : ℤ) * I.hi ≤ ((((q : ℤ) * I.lo) / (S : ℤ)) + 1) * (S : ℤ) - E)) :
    (E : ℝ) / S ≤ distInt (μ * q) := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  set mZ : ℤ := ((q : ℤ) * I.lo) / (S : ℤ)
  have hlo : (mZ : ℝ) + (E : ℝ) / S ≤ μ * q := by
    have h1 : ((mZ * (S : ℤ) + E : ℤ) : ℝ) / S ≤ (((q : ℤ) * I.lo : ℤ) : ℝ) / S :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgap.1) hSR.le
    calc (mZ : ℝ) + (E : ℝ) / S
        = ((mZ * (S : ℤ) + E : ℤ) : ℝ) / S := by push_cast; field_simp [hSR.ne']
      _ ≤ (((q : ℤ) * I.lo : ℤ) : ℝ) / S := h1
      _ = ((I.lo : ℝ) / S) * q := by push_cast; ring
      _ ≤ μ * q := mul_le_mul_of_nonneg_right hμ.1 (Nat.cast_nonneg q)
  have hhi : μ * q ≤ (mZ : ℝ) + 1 - (E : ℝ) / S := by
    have h2 : (((q : ℤ) * I.hi : ℤ) : ℝ) / S ≤ (((mZ + 1) * (S : ℤ) - E : ℤ) : ℝ) / S :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgap.2) hSR.le
    calc μ * q ≤ ((I.hi : ℝ) / S) * q := mul_le_mul_of_nonneg_right hμ.2 (Nat.cast_nonneg q)
      _ = (((q : ℤ) * I.hi : ℤ) : ℝ) / S := by push_cast; ring
      _ ≤ (((mZ + 1) * (S : ℤ) - E : ℤ) : ℝ) / S := h2
      _ = (mZ : ℝ) + 1 - (E : ℝ) / S := by push_cast; field_simp [hSR.ne']
  obtain ⟨n, hn⟩ := exists_int_distInt_eq (μ * q)
  rw [hn]
  rcases le_or_gt n mZ with hle | hgt
  · have hnR : (n : ℝ) ≤ mZ := by exact_mod_cast hle
    exact le_trans (by linarith) (le_abs_self _)
  · have hnR : (mZ : ℝ) + 1 ≤ n := by exact_mod_cast hgt
    exact le_trans (by linarith) (neg_le_abs _)

/-- Boolean gap checker used by `decide` in Dujella–Pethő elimination steps. -/
@[expose] def checkDistIntGap (S : ℕ) (E : ℤ) (q : ℕ) (I : ScaledInterval) : Bool :=
  let L := (q : ℤ) * I.lo
  let U := (q : ℤ) * I.hi
  let m := L / (S : ℤ)
  decide (m * (S : ℤ) + E ≤ L ∧ U ≤ (m + 1) * (S : ℤ) - E)

/-- Soundness of `checkDistIntGap`: a `true` check gives `(E : ℝ) / S ≤ distInt (μ * q)`. -/
theorem distInt_ge_of_checkDistIntGap {S : ℕ} {E : ℤ} (hS : 0 < S) {q : ℕ} {μ : ℝ}
    {I : ScaledInterval} (hμ : I.mem S μ) (hcheck : checkDistIntGap S E q I = true) :
    (E : ℝ) / S ≤ distInt (μ * q) := by
  simp only [checkDistIntGap, decide_eq_true_eq] at hcheck
  exact distInt_ge_of_enc hS hμ hcheck

/-! ### Series Interval Evaluators (`atanh` and `-log(1 - u)`) -/

/-- Auxiliary accumulator loop for `ivAtanh2`. -/
@[expose] def ivAtanh2Loop (S : ℕ) (ix2 : ScaledInterval) :
    ℕ → ℕ → ScaledInterval → ScaledInterval → ScaledInterval × ScaledInterval
  | 0, _, p, acc => (acc, p)
  | k + 1, i, p, acc =>
    ivAtanh2Loop S ix2 k (i + 1) (p.mul S ix2) (acc.add (ivDivNat p (2 * i + 1)))

/-- Integer-scaled enclosure for `log ((1 + x) / (1 - x)) = 2 * atanh x` using `n` terms. -/
@[expose] def ivAtanh2 (S : ℕ) (ix : ScaledInterval) (n : ℕ) : ScaledInterval :=
  let ix2 := ix.mul S ix
  let (s, p) := ivAtanh2Loop S ix2 n 0 ix ⟨0, 0⟩
  let remDen : ℤ := (S : ℤ) * S - ix.hi * ix.hi
  let remHi := ScaledInterval.ceilDiv (2 * p.hi * (S : ℤ) * S) remDen.toNat
  ⟨2 * s.lo, 2 * s.hi + remHi⟩

private theorem two_mul_sum_range_le_log_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) ≤
      Real.log ((1 + x) / (1 - x)) := by
  linarith [Real.sum_range_le_log_div hx0 hx1 n]

private theorem log_div_le_two_mul_sum_range_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * i + 1)) +
        2 * x ^ (2 * n + 1) / (1 - x ^ 2) := by
  have h := Real.log_div_le_sum_range_add hx0 hx1 n
  have hrew : 2 * (x ^ (2 * n + 1) / (1 - x ^ 2)) = 2 * x ^ (2 * n + 1) / (1 - x ^ 2) :=
    (mul_div_assoc 2 _ _).symm
  linarith

private theorem ivAtanh2Loop_spec {S : ℕ} (hS : 0 < S) {x : ℝ} {ix2 : ScaledInterval}
    (hx2 : ix2.mem S (x ^ 2)) :
    ∀ (k i : ℕ) (p acc : ScaledInterval) (s₀ : ℝ),
      p.mem S (x ^ (2 * i + 1)) → acc.mem S s₀ →
      let res := ivAtanh2Loop S ix2 k i p acc
      res.1.mem S
          (s₀ + ∑ j ∈ Finset.range k, x ^ (2 * (i + j) + 1) / ((2 * (i + j) + 1 : ℕ) : ℝ)) ∧
        res.2.mem S (x ^ (2 * (i + k) + 1))
  | 0, _, _, _, _, hp, hacc => by
    simp [ivAtanh2Loop, hp, hacc]
  | k + 1, i, p, acc, s₀, hp, hacc => by
    have hterm : (ivDivNat p (2 * i + 1)).mem S (x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) :=
      mem_ivDivNat hS (k := 2 * i + 1) (by omega) hp
    have hp' : (p.mul S ix2).mem S (x ^ (2 * (i + 1) + 1)) := by
      rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
      exact ScaledInterval.mem_mul hS hp hx2
    have ih := ivAtanh2Loop_spec hS hx2 k (i + 1) (p.mul S ix2)
      (acc.add (ivDivNat p (2 * i + 1))) (s₀ + x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
      hp' (ScaledInterval.mem_add hacc hterm)
    have hsum_eq :
        s₀ + ∑ j ∈ Finset.range (k + 1), x ^ (2 * (i + j) + 1) / ((2 * (i + j) + 1 : ℕ) : ℝ) =
        (s₀ + x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) +
          ∑ j ∈ Finset.range k,
            x ^ (2 * ((i + 1) + j) + 1) / ((2 * ((i + 1) + j) + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      have hcon :
          ∑ j ∈ Finset.range k,
            x ^ (2 * (i + (j + 1)) + 1) / ((2 * (i + (j + 1)) + 1 : ℕ) : ℝ) =
          ∑ j ∈ Finset.range k,
            x ^ (2 * ((i + 1) + j) + 1) / ((2 * ((i + 1) + j) + 1 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show i + (j + 1) = (i + 1) + j by omega]
      rw [hcon, Nat.add_zero]
      push_cast; ring
    have hpow_eq : 2 * (i + (k + 1)) + 1 = 2 * ((i + 1) + k) + 1 := by omega
    rw [ivAtanh2Loop, hsum_eq, hpow_eq]
    exact ih

/-- Soundness of `ivAtanh2` for `0 ≤ ix.lo ≤ ix.hi < S`. -/
theorem mem_ivAtanh2 {S : ℕ} (hS : 0 < S) {x : ℝ} {ix : ScaledInterval}
    (hx0 : 0 ≤ ix.lo) (hx1 : ix.hi < S) (hx : ix.mem S x) (n : ℕ) :
    (ivAtanh2 S ix n).mem S (Real.log ((1 + x) / (1 - x))) := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hx_nn : 0 ≤ x := (div_nonneg (Int.cast_nonneg_iff.mpr hx0) hSR.le).trans hx.1
  have hx2_lt : (ix.hi : ℝ) / S < 1 := (div_lt_one hSR).mpr (Int.cast_lt.mpr hx1)
  have hx_lt1 : x < 1 := hx.2.trans_lt hx2_lt
  set ix2 := ix.mul S ix
  have hx2_enc : ix2.mem S (x ^ 2) := by
    rw [sq]; exact ScaledInterval.mem_mul hS hx hx
  have hloop := ivAtanh2Loop_spec hS hx2_enc n 0 ix ⟨0, 0⟩ 0
    (by simpa using hx) (by simp)
  simp only [zero_add] at hloop
  obtain ⟨hsum_enc, hp_enc⟩ := hloop
  set res := ivAtanh2Loop S ix2 n 0 ix ⟨0, 0⟩
  have hlo := two_mul_sum_range_le_log_div hx_nn hx_lt1 n
  have hhi := log_div_le_two_mul_sum_range_add hx_nn hx_lt1 n
  have hle : ix.lo ≤ ix.hi := Int.cast_le.mp <|
    (div_le_div_iff_of_pos_right hSR).mp (hx.1.trans hx.2)
  have hix2_nn : 0 ≤ ix.hi := hx0.trans hle
  have hSZ : (0 : ℤ) < S := Int.natCast_pos.mpr hS
  have hremDenZ_pos : 0 < (S : ℤ) * S - ix.hi * ix.hi := by nlinarith
  have hremDenN_pos : 0 < ((S : ℤ) * S - ix.hi * ix.hi).toNat := by omega
  have hremDenN_eq : (((((S : ℤ) * S - ix.hi * ix.hi).toNat : ℕ) : ℝ)) =
      (S : ℝ) ^ 2 - (ix.hi : ℝ) ^ 2 := by
    have h1 : (((((S : ℤ) * S - ix.hi * ix.hi).toNat : ℕ) : ℤ)) = (S : ℤ) * S - ix.hi * ix.hi :=
      Int.toNat_of_nonneg hremDenZ_pos.le
    have h2 : (((((S : ℤ) * S - ix.hi * ix.hi).toNat : ℕ) : ℝ)) =
        (((S : ℤ) * S - ix.hi * ix.hi : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith [sq (S : ℝ), sq (ix.hi : ℝ)]
  have h1mx2 : 0 < 1 - ((ix.hi : ℝ) / S) ^ 2 := by
    nlinarith [hx2_lt, div_nonneg (Int.cast_nonneg_iff.mpr hix2_nn) hSR.le]
  have hrem_le : 2 * x ^ (2 * n + 1) / (1 - x ^ 2) ≤
      (ScaledInterval.ceilDiv (2 * res.2.hi * (S : ℤ) * S)
        ((S : ℤ) * S - ix.hi * ix.hi).toNat : ℝ) / S := by
    set P := res.2.hi
    set D : ℕ := ((S : ℤ) * S - ix.hi * ix.hi).toNat
    have hnum_le : 2 * x ^ (2 * n + 1) ≤ 2 * ((P : ℝ) / S) := by linarith [hp_enc.2]
    have hden_ge : 1 - ((ix.hi : ℝ) / S) ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.2, hx_nn]
    have hDR_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hremDenN_pos
    calc 2 * x ^ (2 * n + 1) / (1 - x ^ 2)
        ≤ (2 * ((P : ℝ) / S)) / (1 - ((ix.hi : ℝ) / S) ^ 2) :=
          div_le_div₀ (by linarith [pow_nonneg hx_nn (2 * n + 1), hp_enc.2]) hnum_le h1mx2 hden_ge
      _ = (((2 * P * (S : ℤ) * S : ℤ) : ℝ) / D) / S := by
          push_cast; rw [hremDenN_eq]; field_simp [hSR.ne', h1mx2.ne', hDR_pos.ne']
      _ ≤ (ScaledInterval.ceilDiv (2 * P * (S : ℤ) * S) D : ℝ) / S :=
          div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv hremDenN_pos) hSR.le
  have hsum_cast : (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1) := by
    simp [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [hsum_cast] at hsum_enc
  refine ⟨?_, ?_⟩
  · change ((2 * res.1.lo : ℤ) : ℝ) / S ≤ _
    have h1 : ((2 * res.1.lo : ℤ) : ℝ) / S = 2 * ((res.1.lo : ℝ) / S) := by push_cast; ring
    linarith [h1, hsum_enc.1, hlo]
  · change _ ≤ ((2 * res.1.hi + _ : ℤ) : ℝ) / S
    have h2 : ((2 * res.1.hi +
          ScaledInterval.ceilDiv (2 * res.2.hi * (S : ℤ) * S)
            ((S : ℤ) * S - ix.hi * ix.hi).toNat : ℤ) : ℝ) / S =
        2 * ((res.1.hi : ℝ) / S) +
          (ScaledInterval.ceilDiv (2 * res.2.hi * (S : ℤ) * S)
            ((S : ℤ) * S - ix.hi * ix.hi).toNat : ℝ) / S := by
      push_cast; ring
    linarith [h2, hsum_enc.2, hrem_le, hhi]

/-- Auxiliary accumulator loop for `ivNegLogOneSub`. -/
@[expose] def ivNegLogOneSubLoop (S : ℕ) (iu : ScaledInterval) :
    ℕ → ℕ → ScaledInterval → ScaledInterval → ScaledInterval × ScaledInterval
  | 0, _, p, acc => (acc, p)
  | k + 1, i, p, acc =>
    ivNegLogOneSubLoop S iu k (i + 1) (p.mul S iu) (acc.add (ivDivNat p (i + 1)))

/-- Integer-scaled enclosure for `-log (1 - u)` using `n` terms. -/
@[expose] def ivNegLogOneSub (S : ℕ) (iu : ScaledInterval) (n : ℕ) : ScaledInterval :=
  let (s, p) := ivNegLogOneSubLoop S iu n 0 iu ⟨0, 0⟩
  let remDen : ℤ := ((n : ℤ) + 1) * ((S : ℤ) - iu.hi)
  let remHi := ScaledInterval.ceilDiv (p.hi * (S : ℤ)) remDen.toNat
  ⟨s.lo, s.hi + remHi⟩

private theorem sum_range_le_neg_log_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, u ^ (i + 1) / (i + 1) ≤ -Real.log (1 - u) := by
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rwa [abs_of_nonneg hu0])
  exact sum_le_hasSum (Finset.range n) (fun k _ ↦ by positivity) hsum

private theorem neg_log_one_sub_le_sum_range_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    -Real.log (1 - u) ≤
      (∑ i ∈ Finset.range n, u ^ (i + 1) / (i + 1)) +
        u ^ (n + 1) / ((n + 1 : ℝ) * (1 - u)) := by
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (x := u) (by rwa [abs_of_nonneg hu0])
  have htail : HasSum (fun k : ℕ ↦ u ^ (k + n + 1) / ((k + n : ℕ) + 1))
      (-Real.log (1 - u) - ∑ i ∈ Finset.range n, u ^ (i + 1) / (i + 1)) :=
    (hasSum_nat_add_iff' n).mpr hsum
  have hgeom : HasSum (fun k : ℕ ↦ (u ^ (n + 1) / (n + 1 : ℝ)) * u ^ k)
      ((u ^ (n + 1) / (n + 1 : ℝ)) * (1 - u)⁻¹) :=
    (hasSum_geometric_of_lt_one hu0 hu1).mul_left (u ^ (n + 1) / (n + 1 : ℝ))
  have hle := hasSum_le (fun k ↦ by
      rw [show k + n + 1 = (n + 1) + k by omega, pow_add, div_mul_eq_mul_div]
      gcongr
      have hk : (n : ℝ) ≤ (k + n : ℕ) := by exact_mod_cast Nat.le_add_left n k
      linarith)
    htail hgeom
  have hrhs : (u ^ (n + 1) / (n + 1 : ℝ)) * (1 - u)⁻¹ =
      u ^ (n + 1) / ((n + 1 : ℝ) * (1 - u)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  linarith

private theorem ivNegLogOneSubLoop_spec {S : ℕ} (hS : 0 < S) {u : ℝ} {iu : ScaledInterval}
    (hu : iu.mem S u) :
    ∀ (k i : ℕ) (p acc : ScaledInterval) (s₀ : ℝ),
      p.mem S (u ^ (i + 1)) → acc.mem S s₀ →
      let res := ivNegLogOneSubLoop S iu k i p acc
      res.1.mem S (s₀ + ∑ j ∈ Finset.range k, u ^ (i + j + 1) / ((i + j + 1 : ℕ) : ℝ)) ∧
        res.2.mem S (u ^ (i + k + 1))
  | 0, _, _, _, _, hp, hacc => by
    simp [ivNegLogOneSubLoop, hp, hacc]
  | k + 1, i, p, acc, s₀, hp, hacc => by
    have hterm : (ivDivNat p (i + 1)).mem S (u ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) :=
      mem_ivDivNat hS (k := i + 1) (by omega) hp
    have hp' : (p.mul S iu).mem S (u ^ (i + 1 + 1)) := by
      rw [show i + 1 + 1 = (i + 1) + 1 by omega, pow_succ]
      exact ScaledInterval.mem_mul hS hp hu
    have ih := ivNegLogOneSubLoop_spec hS hu k (i + 1) (p.mul S iu)
      (acc.add (ivDivNat p (i + 1))) (s₀ + u ^ (i + 1) / ((i + 1 : ℕ) : ℝ))
      hp' (ScaledInterval.mem_add hacc hterm)
    have hsum_eq :
        s₀ + ∑ j ∈ Finset.range (k + 1), u ^ (i + j + 1) / ((i + j + 1 : ℕ) : ℝ) =
        (s₀ + u ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) +
          ∑ j ∈ Finset.range k, u ^ ((i + 1) + j + 1) / (((i + 1) + j + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      have hcon :
          ∑ j ∈ Finset.range k, u ^ (i + (j + 1) + 1) / ((i + (j + 1) + 1 : ℕ) : ℝ) =
          ∑ j ∈ Finset.range k, u ^ ((i + 1) + j + 1) / (((i + 1) + j + 1 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show i + (j + 1) + 1 = (i + 1) + j + 1 by omega]
      rw [hcon, Nat.add_zero]
      push_cast; ring
    have hpow_eq : i + (k + 1) + 1 = (i + 1) + k + 1 := by omega
    rw [ivNegLogOneSubLoop, hsum_eq, hpow_eq]
    exact ih

/-- Soundness of `ivNegLogOneSub` for `0 ≤ iu.lo ≤ iu.hi < S`. -/
theorem mem_ivNegLogOneSub {S : ℕ} (hS : 0 < S) {u : ℝ} {iu : ScaledInterval}
    (hu0 : 0 ≤ iu.lo) (hu1 : iu.hi < S) (hu : iu.mem S u) (n : ℕ) :
    (ivNegLogOneSub S iu n).mem S (-Real.log (1 - u)) := by
  have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hu_nn : 0 ≤ u := (div_nonneg (Int.cast_nonneg_iff.mpr hu0) hSR.le).trans hu.1
  have hu2_lt : (iu.hi : ℝ) / S < 1 := (div_lt_one hSR).mpr (Int.cast_lt.mpr hu1)
  have hu_lt1 : u < 1 := hu.2.trans_lt hu2_lt
  have hloop := ivNegLogOneSubLoop_spec hS hu n 0 iu ⟨0, 0⟩ 0 (by simpa using hu) (by simp)
  simp only [zero_add] at hloop
  obtain ⟨hsum_enc, hp_enc⟩ := hloop
  set res := ivNegLogOneSubLoop S iu n 0 iu ⟨0, 0⟩
  have hlo := sum_range_le_neg_log_one_sub hu_nn hu_lt1 n
  have hhi := neg_log_one_sub_le_sum_range_add hu_nn hu_lt1 n
  have hremDenZ_pos : 0 < ((n : ℤ) + 1) * ((S : ℤ) - iu.hi) := by
    have h1 : 0 < (n : ℤ) + 1 := by omega
    have h2 : 0 < (S : ℤ) - iu.hi := by omega
    exact mul_pos h1 h2
  have hremDenN_pos : 0 < (((n : ℤ) + 1) * ((S : ℤ) - iu.hi)).toNat := by omega
  have hremDenN_eq : ((((((n : ℤ) + 1) * ((S : ℤ) - iu.hi)).toNat : ℕ) : ℝ)) =
      ((n : ℝ) + 1) * ((S : ℝ) - iu.hi) := by
    have h1 : ((((((n : ℤ) + 1) * ((S : ℤ) - iu.hi)).toNat : ℕ) : ℤ)) =
        ((n : ℤ) + 1) * ((S : ℤ) - iu.hi) := Int.toNat_of_nonneg hremDenZ_pos.le
    have h2 : ((((((n : ℤ) + 1) * ((S : ℤ) - iu.hi)).toNat : ℕ) : ℝ)) =
        ((((n : ℤ) + 1) * ((S : ℤ) - iu.hi) : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; exact h2
  have h1mu : 0 < 1 - (iu.hi : ℝ) / S := sub_pos.mpr hu2_lt
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrem_le : u ^ (n + 1) / ((n + 1 : ℝ) * (1 - u)) ≤
      (ScaledInterval.ceilDiv (res.2.hi * (S : ℤ))
        (((n : ℤ) + 1) * ((S : ℤ) - iu.hi)).toNat : ℝ) / S := by
    set P := res.2.hi
    set D : ℕ := (((n : ℤ) + 1) * ((S : ℤ) - iu.hi)).toNat
    have hden_ge : (n + 1 : ℝ) * (1 - (iu.hi : ℝ) / S) ≤ (n + 1 : ℝ) * (1 - u) := by
      gcongr; exact hu.2
    have hDR_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hremDenN_pos
    calc u ^ (n + 1) / ((n + 1 : ℝ) * (1 - u))
        ≤ ((P : ℝ) / S) / ((n + 1 : ℝ) * (1 - (iu.hi : ℝ) / S)) :=
          div_le_div₀ (by linarith [pow_nonneg hu_nn (n + 1), hp_enc.2]) hp_enc.2
            (mul_pos hn1_pos h1mu) hden_ge
      _ = (((P * (S : ℤ) : ℤ) : ℝ) / D) / S := by
          push_cast; rw [hremDenN_eq]; field_simp [hSR.ne', h1mu.ne', hn1_pos.ne', hDR_pos.ne']
      _ ≤ (ScaledInterval.ceilDiv (P * (S : ℤ)) D : ℝ) / S :=
          div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv hremDenN_pos) hSR.le
  have hsum_cast : (∑ i ∈ Finset.range n, u ^ (i + 1) / ((i + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range n, u ^ (i + 1) / (i + 1 : ℝ) := by
    simp [Nat.cast_add, Nat.cast_one]
  rw [hsum_cast] at hsum_enc
  refine ⟨?_, ?_⟩
  · exact hsum_enc.1.trans hlo
  · change _ ≤ ((res.1.hi + _ : ℤ) : ℝ) / S
    have h2 : ((res.1.hi +
          ScaledInterval.ceilDiv (res.2.hi * (S : ℤ))
            (((n : ℤ) + 1) * ((S : ℤ) - iu.hi)).toNat : ℤ) : ℝ) / S =
        (res.1.hi : ℝ) / S +
          (ScaledInterval.ceilDiv (res.2.hi * (S : ℤ))
            (((n : ℤ) + 1) * ((S : ℤ) - iu.hi)).toNat : ℝ) / S := by
      push_cast; ring
    linarith [h2, hsum_enc.2, hrem_le, hhi]

end Papers.arxiv_2310_08422
