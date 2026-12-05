module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viveck R. Cadambe, Ateet Devulapalli,
   Haewon Jeong, Flavio P. Calmon, "Differentially Private Secure Multiplication: Hiding
   Information in the Rubble of Noise", arXiv:2309.16105 (v1), https://arxiv.org/abs/2309.16105.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16105.Defs
public import Papers.arxiv_2309_16105.SNR
public import Papers.arxiv_2309_16105.DitherQuantizer
public import Papers.arxiv_2309_16105.LayeredScheme
public import Papers.arxiv_2309_16105.AchievabilityDP
public import Papers.arxiv_2309_16105.Precision

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Precision Achievability (`K > 3/2`) and Real-Valued BGW Precision (`1/2` Threshold)

Formalization of finite-precision achievability for the `N = t + 1` layered coding scheme for
every precision rate `K > 3/2` (`arXiv:2309.16105v1`, Section 7.3), together with the matching
`K > 1/2` achievability and `≥ 1/2` lower bound for real-valued BGW / Shamir secret sharing
(Appendix C and Table 1) under standard Lean axioms.

## Main declarations

* `precision_achievability`: finite-precision achievability for the `N = t + 1` layered coding
  scheme for every `K > 3/2` with `eq:limits`, `privSNR → 1 / x²`, and uniformity over all
  zero-mean unit-variance noise laws `μ₁` and Assumption 2.1 input distributions (`η = 1`).
* `precision_dp_achievability`: Table 1 Row 2 `ε`-DP precision achievability combining
  `precision_achievability` with `exists_singleNodeDP_lt_var` and `layeredScheme_isTNodeDP`.
* `exactScheme_precision_achievability`: finite-precision achievability for any exact-accuracy
  zero-mean finite-second-moment coding scheme for every `K > 1/2`.
* `bgw_precision_achievability`: existence of a `t`-node `ε`-DP real-valued BGW coding scheme
  (`N ≥ 2t + 1`) achieving finite-precision MSE `≤ δ` with `K log₂(1/δ)` bits for any `K > 1/2`.
* `bgw_precision_lower_bound`, `bgw_precision_lower_bound_tendsto`: non-asymptotic and asymptotic
  `≥ 1/2` precision lower bounds for any exact-accuracy scheme (justifying Table 1's `0.5`).

## Source correspondence

* `precision.tex`: Section 7.3 (lines 58–62, 144–168) and Table 1.
* `appendix1.tex`: Appendix C (`app:BGWprecision`, lines 94–123).

## Formalization notes

* `precision.tex:145` sets `α₂ = α₁^(2/3)`, for which `(α₂² / α₁)² = α₁^(2/3)` decays slower
  than `α₁ = Θ(δ)`; `precision_achievability` uses `α₂ = α₁^(4/5)`, which satisfies all limit
  conditions and yields `(α₂² / α₁)² = α₁^(6/5) = o(δ)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology Papers.arxiv_2309_16105

namespace Papers.arxiv_2309_16105

/-- A coding scheme `C` satisfies the `M`-bit per-node quantized-share entropy budget at step size
`Δ` under input distributions `(μA, μB)` if, for every node `i` and every dither shift
`u ∈ [-Δ/2, Δ/2]`, the discrete Shannon entropy of both quantized shares `Q_Δ(A_i - u)` and
`Q_Δ(B_i - u)` is at most `M log 2` nats (`M` bits). -/
def CodingScheme.HasQuantizedBitBudget {N : ℕ} (C : CodingScheme N) (Δ M : ℝ)
    (μA μB : Measure ℝ) : Prop :=
  ∀ (i : Fin N) (u : ℝ), u ∈ Set.Icc (-Δ / 2) (Δ / 2) →
    InformationTheory.shannonEntropyRV
      (fun ω₀ ↦ latticeBucket Δ (C.shareA i ω₀ - u)) (C.jointMeasure μA μB) ≤
      ENNReal.ofReal (M * Real.log 2) ∧
    InformationTheory.shannonEntropyRV
      (fun ω₀ ↦ latticeBucket Δ (C.shareB i ω₀ - u)) (C.jointMeasure μA μB) ≤
      ENNReal.ofReal (M * Real.log 2)

@[simp]
theorem CodingScheme.hasQuantizedBitBudget_iff {N : ℕ} (C : CodingScheme N) (Δ M : ℝ)
    (μA μB : Measure ℝ) :
    C.HasQuantizedBitBudget Δ M μA μB ↔
      ∀ (i : Fin N) (u : ℝ), u ∈ Set.Icc (-Δ / 2) (Δ / 2) →
        InformationTheory.shannonEntropyRV
          (fun ω₀ ↦ latticeBucket Δ (C.shareA i ω₀ - u)) (C.jointMeasure μA μB) ≤
          ENNReal.ofReal (M * Real.log 2) ∧
        InformationTheory.shannonEntropyRV
          (fun ω₀ ↦ latticeBucket Δ (C.shareB i ω₀ - u)) (C.jointMeasure μA μB) ≤
          ENNReal.ofReal (M * Real.log 2) :=
  Iff.rfl

/-! ### 1. Precision Achievability for the Layered Scheme (`K > 3/2`) -/

section LayeredAchievability

private noncomputable def layeredAccConst {t : ℕ} (ht : 0 < t) : ℝ :=
  ∑ m₁ : Fin (t - 1), ∑ m₂ : Fin (t - 1),
    (∑ j : Fin t, vandermondeGamma ht j * vandermondeG t m₁ j * vandermondeG t m₂ j) ^ 2

private lemma layeredAccConst_nonneg {t : ℕ} (ht : 0 < t) : 0 ≤ layeredAccConst ht :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma layeredScheme_explicit_lmse_le {t : ℕ} (ht : 0 < t) {x α₁ α₂ : ℝ}
    (hx : 0 < x) (hα₁ : 0 < α₁) {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁]
    (hμ₁_lp : MemLp id 2 μ₁) (hμ₁_0 : ∫ y, y ∂μ₁ = 0) (hμ₁_sq : ∫ y, y ^ 2 ∂μ₁ = 1)
    {μA μB : Measure ℝ} (hμA : IsInputDist 1 μA) (hμB : IsInputDist 1 μB) :
    let s : ℝ := (1 + 2 * x ^ 2) / (1 + x ^ 2) ^ 2
    let d₀ : ℝ := -x / (1 + x ^ 2)
    let q : ℝ := d₀ / α₁
    let p : ℝ := s - q
    let w : Fin (t + 1) → ℝ := fun i ↦
      if hi : i.1 < t then q * vandermondeGamma ht ⟨i.1, hi⟩ else p
    let C := layeredScheme (t + 1) t x α₁ α₂ μ₁
    (C.withDecoder w 0).lmse μA μB ≤
      x ^ 4 / (1 + x ^ 2) ^ 2 + 2 * α₁ * x ^ 3 / (1 + x ^ 2) ^ 3 +
        α₁ ^ 2 * x ^ 2 / (1 + x ^ 2) ^ 2 +
        x ^ 2 / (1 + x ^ 2) ^ 2 * (α₂ ^ 2 / α₁) ^ 2 * layeredAccConst ht := by
  intro s d₀ q p w C
  rcases (isInputDist_iff 1 μA).mp hμA with ⟨_, hLA, hA0, hA2_le⟩
  rcases (isInputDist_iff 1 μB).mp hμB with ⟨_, hLB, hB0, hB2_le⟩
  have hZm := layeredScheme_isZeroMean (N := t + 1) (t := t) (x := x) (α₁ := α₁) (α₂ := α₂)
    hμ₁_lp hμ₁_0 hμ₁_sq
  have hSm := layeredScheme_hasFiniteSecondMoment (N := t + 1) (t := t) (x := x) (α₁ := α₁)
    (α₂ := α₂) hμ₁_lp hμ₁_0 hμ₁_sq
  have hvA0 : 0 ≤ ∫ y, y ^ 2 ∂μA := integral_nonneg fun _ ↦ sq_nonneg _
  have hvB0 : 0 ≤ ∫ y, y ^ 2 ∂μB := integral_nonneg fun _ ↦ sq_nonneg _
  let ν : Fin (t + 1) → ℝ := fun i ↦ C.a i * C.b i
  have hquad := (C.withDecoder w 0).lmse_eq_quad (by simpa using hZm) (by simpa using hSm)
    hLA hLB hA0 hB0
  dsimp only at hquad
  have hcovR : (C.withDecoder w 0).noiseCovR = C.noiseCovR := by ext i j; simp
  have hcovS : (C.withDecoder w 0).noiseCovS = C.noiseCovS := by ext i j; simp
  rw [hcovR, hcovS, CodingScheme.withDecoder_a, CodingScheme.withDecoder_b,
    CodingScheme.withDecoder_w, CodingScheme.withDecoder_w₀, zero_pow two_ne_zero,
    add_zero] at hquad
  let MS : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
    Matrix.of fun i j ↦ C.a i * C.a j * C.noiseCovS i j
  let MR : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
    Matrix.of fun i j ↦ C.b i * C.b j * C.noiseCovR i j
  have hMS : MS.PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star C.a).hadamard (C.posSemidef_noiseCovS hSm)
  have hMR : MR.PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star C.b).hadamard (C.posSemidef_noiseCovR hSm)
  have hMS_nn : 0 ≤ w ⬝ᵥ (MS *ᵥ w) := by simpa using hMS.dotProduct_mulVec_nonneg w
  have hMR_nn : 0 ≤ w ⬝ᵥ (MR *ᵥ w) := by simpa using hMR.dotProduct_mulVec_nonneg w
  have hacc_dot : w ⬝ᵥ (MS *ᵥ w) + w ⬝ᵥ (MR *ᵥ w) +
      w ⬝ᵥ ((Matrix.of fun i j ↦ C.noiseCovR i j * C.noiseCovS i j) *ᵥ w) =
      w ⬝ᵥ (C.accNoiseCov 1 *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, MS, MR, Matrix.of_apply, CodingScheme.accNoiseCov_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hle_acc : (C.withDecoder w 0).lmse μA μB ≤
      (w ⬝ᵥ ν - 1) ^ 2 + w ⬝ᵥ (C.accNoiseCov 1 *ᵥ w) := by
    have hprod_le : (∫ y, y ^ 2 ∂μA) * (∫ y, y ^ 2 ∂μB) ≤ 1 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg (w ⬝ᵥ ν - 1))
    have h2 := mul_le_mul_of_nonneg_right hA2_le hMS_nn
    have h3 := mul_le_mul_of_nonneg_right hB2_le hMR_nn
    dsimp only [MS, MR, ν] at h1 h2 h3 hacc_dot ⊢; linarith
  let L := layeredMatrix (t + 1) t x α₁ α₂
  have htN : t < t + 1 := Nat.lt_succ_self t
  have ha1 (i : Fin (t + 1)) : C.a i = 1 := by simp [C, show i.1 ≤ t from Nat.lt_succ_iff.mp i.2]
  have hb1 (i : Fin (t + 1)) : C.b i = 1 := by simp [C, show i.1 ≤ t from Nat.lt_succ_iff.mp i.2]
  have hw_lt (j : Fin t) : w ⟨j.1, lt_trans j.2 htN⟩ = q * vandermondeGamma ht j := by
    simp [w, j.2]
  have hw_t : w ⟨t, htN⟩ = p := by simp [w]
  have hL_t0 : L ⟨t, htN⟩ ⟨0, lt_trans ht htN⟩ = x := by
    dsimp only [L]; rw [layeredMatrix_apply_eq (N := t + 1) (t := t) x α₁ α₂ (i := ⟨t, htN⟩) rfl]
    simp
  have hL_tm (m : Fin (t - 1)) :
      L ⟨t, htN⟩ ⟨m.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m.2) htN⟩ = 0 := by
    have h := layeredMatrix_apply_eq (N := t + 1) (t := t) x α₁ α₂
      (i := ⟨t, htN⟩) (k := ⟨m.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m.2) htN⟩) rfl
    simpa [L] using h
  have hwa : w ⬝ᵥ ν = s := by
    simp only [dotProduct, ν, ha1, hb1, mul_one]
    rw [sum_finN_le_t htN (fun i hi ↦ by omega)]
    simp only [hw_lt, hw_t, ← Finset.mul_sum, sum_vandermondeGamma ht]; dsimp only [p]; ring
  have hlin_ge (k : Fin (t + 1)) (hk : t ≤ k.1) : ∑ i : Fin (t + 1), w i * C.a i * L i k = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      dsimp only [L]
      rw [layeredMatrix_le_ge ht x α₁ α₂ (Nat.lt_succ_iff.mp i.2) hk, mul_zero]
  have hsum1 : ∑ k : Fin (t + 1), (∑ i : Fin (t + 1), w i * C.a i * L i k) ^ 2 =
      (s * x + d₀) ^ 2 := by
    rw [sum_finN_zero_mid ht htN (fun k hk ↦ by rw [hlin_ge k hk, zero_pow two_ne_zero])]
    have h0 : ∑ i : Fin (t + 1), w i * C.a i * L i ⟨0, lt_trans ht htN⟩ = s * x + d₀ := by
      rw [sum_finN_le_t htN (fun i hi ↦ by omega)]
      simp only [hw_lt, hw_t, ha1, mul_one, hL_t0, L, layeredMatrix_lt_zero ht htN]
      have h1 : ∑ j : Fin t, q * vandermondeGamma ht j * (x + α₁) = q * (x + α₁) := by
        rw [show ∑ j : Fin t, q * vandermondeGamma ht j * (x + α₁) =
            (q * (x + α₁)) * ∑ j : Fin t, vandermondeGamma ht j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          sum_vandermondeGamma ht, mul_one]
      rw [h1]; dsimp only [p, q]; field_simp [hα₁.ne']; ring
    have hm (m : Fin (t - 1)) :
        ∑ i : Fin (t + 1), w i * C.a i *
          L i ⟨m.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m.2) htN⟩ = 0 := by
      rw [sum_finN_le_t htN (fun i hi ↦ by omega)]
      simp only [hw_lt, hw_t, ha1, mul_one, hL_tm, mul_zero, add_zero, L, layeredMatrix_lt_mid htN]
      calc _ = (q * α₂) * ∑ j : Fin t, vandermondeGamma ht j * vandermondeG t m j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [sum_vandermondeGamma_mul_vandermondeG ht m, mul_zero]
    rw [h0, Finset.sum_eq_zero fun m _ ↦ by rw [hm m, zero_pow two_ne_zero], add_zero]
  have hpq_ge {k₁ k₂ : Fin (t + 1)} (h : t ≤ k₁.1 ∨ t ≤ k₂.1) :
      ∑ i : Fin (t + 1), w i * L i k₁ * L i k₂ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rcases h with h1 | h2
      · dsimp only [L]; rw [layeredMatrix_le_ge ht x α₁ α₂ (Nat.lt_succ_iff.mp i.2) h1]; ring
      · dsimp only [L]; rw [layeredMatrix_le_ge ht x α₁ α₂ (Nat.lt_succ_iff.mp i.2) h2]; ring
  have h0m (m : Fin (t - 1)) :
      ∑ i : Fin (t + 1), w i * L i ⟨0, lt_trans ht htN⟩ *
        L i ⟨m.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m.2) htN⟩ = 0 := by
    rw [sum_finN_le_t htN (fun i hi ↦ by omega)]
    simp only [hw_lt, hw_t, hL_t0, hL_tm, mul_zero, add_zero, L, layeredMatrix_lt_zero ht htN,
      layeredMatrix_lt_mid htN]
    calc _ = (q * (x + α₁) * α₂) * ∑ j : Fin t, vandermondeGamma ht j * vandermondeG t m j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [sum_vandermondeGamma_mul_vandermondeG ht m, mul_zero]
  have hsum2 : ∑ k₁ : Fin (t + 1), ∑ k₂ : Fin (t + 1),
      (∑ i : Fin (t + 1), w i * L i k₁ * L i k₂) ^ 2 =
      (s * x ^ 2 + (2 * x + α₁) * d₀) ^ 2 + (q * α₂ ^ 2) ^ 2 * layeredAccConst ht := by
    rw [sum_finN_zero_mid ht htN (fun k₁ hk₁ ↦ Finset.sum_eq_zero fun k₂ _ ↦ by
      rw [hpq_ge (Or.inl hk₁), zero_pow two_ne_zero])]
    have h0_row : ∑ k₂ : Fin (t + 1),
        (∑ i : Fin (t + 1), w i * L i ⟨0, lt_trans ht htN⟩ * L i k₂) ^ 2 =
        (s * x ^ 2 + (2 * x + α₁) * d₀) ^ 2 := by
      rw [sum_finN_zero_mid ht htN (fun k₂ hk₂ ↦ by rw [hpq_ge (Or.inr hk₂), zero_pow two_ne_zero])]
      have h0m_sum : ∑ m : Fin (t - 1),
          (∑ i : Fin (t + 1), w i * L i ⟨0, lt_trans ht htN⟩ *
            L i ⟨m.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m.2) htN⟩) ^ 2 = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [h0m m, zero_pow two_ne_zero]
      rw [h0m_sum, add_zero]; congr 1
      rw [sum_finN_le_t htN (fun i hi ↦ by omega)]
      simp only [hw_lt, hw_t, hL_t0, L, layeredMatrix_lt_zero ht htN]
      have h1 : ∑ j : Fin t, q * vandermondeGamma ht j * (x + α₁) * (x + α₁) =
          q * (x + α₁) ^ 2 := by
        rw [show ∑ j : Fin t, q * vandermondeGamma ht j * (x + α₁) * (x + α₁) =
            (q * (x + α₁) ^ 2) * ∑ j : Fin t, vandermondeGamma ht j by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          sum_vandermondeGamma ht, mul_one]
      rw [h1]; dsimp only [p, q]; field_simp [hα₁.ne']; ring
    have hm_row (m₁ : Fin (t - 1)) :
        ∑ k₂ : Fin (t + 1),
          (∑ i : Fin (t + 1),
            w i * L i ⟨m₁.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₁.2) htN⟩ * L i k₂) ^ 2 =
          (q * α₂ ^ 2) ^ 2 * ∑ m₂ : Fin (t - 1),
            (∑ j : Fin t, vandermondeGamma ht j *
              vandermondeG t m₁ j * vandermondeG t m₂ j) ^ 2 := by
      rw [sum_finN_zero_mid ht htN (fun k₂ hk₂ ↦ by rw [hpq_ge (Or.inr hk₂), zero_pow two_ne_zero])]
      have hm0 : ∑ i : Fin (t + 1),
          w i * L i ⟨m₁.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₁.2) htN⟩ *
            L i ⟨0, lt_trans ht htN⟩ = 0 := by
        rw [show ∑ i : Fin (t + 1),
              w i * L i ⟨m₁.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₁.2) htN⟩ *
                L i ⟨0, lt_trans ht htN⟩ =
            ∑ i : Fin (t + 1),
              w i * L i ⟨0, lt_trans ht htN⟩ *
                L i ⟨m₁.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₁.2) htN⟩ from
          Finset.sum_congr rfl fun _ _ ↦ by ring, h0m m₁]
      rw [hm0, zero_pow two_ne_zero, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      have hmm : ∑ i : Fin (t + 1),
          w i * L i ⟨m₁.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₁.2) htN⟩ *
            L i ⟨m₂.1 + 1, lt_trans (Nat.add_lt_of_lt_sub m₂.2) htN⟩ =
          (q * α₂ ^ 2) * ∑ j : Fin t,
            vandermondeGamma ht j * vandermondeG t m₁ j * vandermondeG t m₂ j := by
        rw [sum_finN_le_t htN (fun i hi ↦ by omega)]
        simp only [hw_lt, hw_t, hL_tm, mul_zero, add_zero, L, layeredMatrix_lt_mid htN]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmm, mul_pow]
    rw [h0_row]; simp_rw [hm_row]; rw [← Finset.mul_sum]; rfl
  rw [hwa, accNoiseCov_quad_eq hμ₁_lp hμ₁_0 hμ₁_sq w, hsum1, hsum2] at hle_acc
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have hid : (s - 1) ^ 2 + (2 * 1 * (s * x + d₀) ^ 2 +
      ((s * x ^ 2 + (2 * x + α₁) * d₀) ^ 2 + (q * α₂ ^ 2) ^ 2 * layeredAccConst ht)) =
      x ^ 4 / (1 + x ^ 2) ^ 2 + 2 * α₁ * x ^ 3 / (1 + x ^ 2) ^ 3 +
        α₁ ^ 2 * x ^ 2 / (1 + x ^ 2) ^ 2 +
        x ^ 2 / (1 + x ^ 2) ^ 2 * (α₂ ^ 2 / α₁) ^ 2 * layeredAccConst ht := by
    dsimp only [s, d₀, q]; field_simp [hden, hα₁.ne']; ring
  linarith

private lemma layeredScheme_share_sq_le {t : ℕ} (ht : 0 < t) {x α₁ α₂ : ℝ}
    (hx : 0 < x) (hα₁0 : 0 < α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 < α₂) (hα₂1 : α₂ ≤ 1)
    {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁]
    (hμ₁_lp : MemLp id 2 μ₁) (hμ₁_0 : ∫ y, y ∂μ₁ = 0) (hμ₁_sq : ∫ y, y ^ 2 ∂μ₁ = 1)
    {μA μB : Measure ℝ} (hμA : IsInputDist 1 μA) (hμB : IsInputDist 1 μB) (i : Fin (t + 1)) :
    let C := layeredScheme (t + 1) t x α₁ α₂ μ₁
    let V := 1 + (x + 1) ^ 2 + ∑ j : Fin t, ∑ m : Fin (t - 1), (vandermondeG t m j) ^ 2
    ∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB) ≤ V ∧
      ∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB) ≤ V := by
  intro C V
  rcases (isInputDist_iff 1 μA).mp hμA with ⟨_, hLA, _, hA2_le⟩
  rcases (isInputDist_iff 1 μB).mp hμB with ⟨_, hLB, _, hB2_le⟩
  have hZm := layeredScheme_isZeroMean (N := t + 1) (t := t) (x := x) (α₁ := α₁) (α₂ := α₂)
    hμ₁_lp hμ₁_0 hμ₁_sq
  have hSm := layeredScheme_hasFiniteSecondMoment (N := t + 1) (t := t) (x := x) (α₁ := α₁)
    (α₂ := α₂) hμ₁_lp hμ₁_0 hμ₁_sq
  have hcovR := layeredScheme_noiseCovR_eq (N := t + 1) (t := t) (x := x) (α₁ := α₁) (α₂ := α₂)
    hμ₁_lp hμ₁_0 hμ₁_sq
  have hcovS := layeredScheme_noiseCovS_eq (N := t + 1) (t := t) (x := x) (α₁ := α₁) (α₂ := α₂)
    hμ₁_lp hμ₁_0 hμ₁_sq
  have hcov_le : C.noiseCovR i i ≤
      (x + 1) ^ 2 + ∑ j : Fin t, ∑ m : Fin (t - 1), (vandermondeG t m j) ^ 2 := by
    rw [hcovR, Matrix.mul_apply]
    have hdiag : ∑ k : Fin (t + 1),
        layeredMatrix (t + 1) t x α₁ α₂ i k * (layeredMatrix (t + 1) t x α₁ α₂)ᵀ k i =
        ∑ k : Fin (t + 1), (layeredMatrix (t + 1) t x α₁ α₂ i k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.transpose_apply, sq]
    rw [hdiag, sum_finN_zero_mid ht (Nat.lt_succ_self t) (fun k hk ↦ by
      rw [layeredMatrix_le_ge ht x α₁ α₂ (Nat.lt_succ_iff.mp i.2) hk, zero_pow two_ne_zero])]
    by_cases hi : i.1 < t
    · have h0 : layeredMatrix (t + 1) t x α₁ α₂ i ⟨0, Nat.zero_lt_succ t⟩ = x + α₁ := by
        rw [layeredMatrix_apply_lt x α₁ α₂ hi]; simp
      have hm (m : Fin (t - 1)) :
          layeredMatrix (t + 1) t x α₁ α₂ i ⟨m.1 + 1, by omega⟩ =
            α₂ * vandermondeG t m ⟨i.1, hi⟩ := by
        have h := layeredMatrix_lt_mid (Nat.lt_succ_self t) x α₁ α₂ ⟨i.1, hi⟩ m
        rwa [show (⟨i.1, lt_trans hi (Nat.lt_succ_self t)⟩ : Fin (t + 1)) = i from Fin.ext rfl] at h
      rw [h0]; simp_rw [hm]
      have h1 : (x + α₁) ^ 2 ≤ (x + 1) ^ 2 := by nlinarith
      have hα₂_sq : α₂ ^ 2 ≤ 1 := by nlinarith
      have h2 : ∑ m : Fin (t - 1), (α₂ * vandermondeG t m ⟨i.1, hi⟩) ^ 2 ≤
          ∑ m : Fin (t - 1), (vandermondeG t m ⟨i.1, hi⟩) ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ by
          rw [mul_pow]; nlinarith [sq_nonneg (vandermondeG t m ⟨i.1, hi⟩)]
      have h3 : ∑ m : Fin (t - 1), (vandermondeG t m ⟨i.1, hi⟩) ^ 2 ≤
          ∑ j : Fin t, ∑ m : Fin (t - 1), (vandermondeG t m j) ^ 2 :=
        Finset.single_le_sum
          (f := fun j : Fin t ↦ ∑ m : Fin (t - 1), (vandermondeG t m j) ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (⟨i.1, hi⟩ : Fin t))
      linarith
    · have hieq : i.1 = t := by omega
      rw [layeredMatrix_apply_eq x α₁ α₂ hieq]; simp only [↓reduceIte]
      have hm0 : ∑ m : Fin (t - 1),
          (layeredMatrix (t + 1) t x α₁ α₂ i ⟨m.1 + 1, by omega⟩) ^ 2 = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [layeredMatrix_apply_eq x α₁ α₂ hieq]; simp
      rw [hm0, add_zero]
      have hsum_nn : 0 ≤ ∑ j : Fin t, ∑ m : Fin (t - 1), (vandermondeG t m j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
  have hai : C.a i = 1 := by simp [C, show i.1 ≤ t from Nat.lt_succ_iff.mp i.2]
  have hbi : C.b i = 1 := by simp [C, show i.1 ≤ t from Nat.lt_succ_iff.mp i.2]
  refine ⟨?_, ?_⟩
  · rw [C.integral_sq_shareA hZm hSm hLA i, hai, one_pow, one_mul]; linarith
  · rw [C.integral_sq_shareB hZm hSm hLB i, hbi, one_pow, one_mul, hcovS]; linarith

private lemma exists_pos_of_eventually_nhdsGT {p : ℝ → Prop}
    (hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ) :
    ∃ δMax : ℝ, 0 < δMax ∧ ∀ {δ : ℝ}, 0 < δ → δ < δMax → p δ := by
  obtain ⟨δMax, hδMax, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hp)
  refine ⟨δMax, hδMax, fun {δ} hδ hδlt ↦ ?_⟩
  exact hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ]; exact hδlt) hδ

private lemma layeredDecoder_sum_sq_le {t : ℕ} (ht : 0 < t) {s d₀ α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) :
    ∑ i : Fin (t + 1),
      (if hi : i.1 < t then (d₀ / α) * vandermondeGamma ht ⟨i.1, hi⟩ else s - d₀ / α) ^ 2 ≤
      (d₀ ^ 2 * (∑ j : Fin t, (vandermondeGamma ht j) ^ 2) + 2 * s ^ 2 + 2 * d₀ ^ 2) / α ^ 2 := by
  rw [sum_finN_le_t (Nat.lt_succ_self t) (fun i hi ↦ by omega)]
  have hlt : ∑ j : Fin t, (if hi : j.1 < t then (d₀ / α) * vandermondeGamma ht ⟨j.1, hi⟩
      else s - d₀ / α) ^ 2 =
      (d₀ ^ 2 * ∑ j : Fin t, (vandermondeGamma ht j) ^ 2) / α ^ 2 := by
    have h1 : ∀ j : Fin t, (if hi : j.1 < t then (d₀ / α) * vandermondeGamma ht ⟨j.1, hi⟩
        else s - d₀ / α) ^ 2 = (d₀ ^ 2 / α ^ 2) * (vandermondeGamma ht j) ^ 2 := fun j ↦ by
      simp only [j.2, ↓reduceDIte]; ring
    simp_rw [h1, ← Finset.mul_sum]; ring
  have hlast : (if hi : t < t then (d₀ / α) * vandermondeGamma ht ⟨t, hi⟩ else s - d₀ / α) ^ 2 ≤
      (2 * s ^ 2 + 2 * d₀ ^ 2) / α ^ 2 := by
    simp only [lt_irrefl, ↓reduceDIte]
    have h1 : (s - d₀ / α) ^ 2 ≤ 2 * s ^ 2 + 2 * (d₀ / α) ^ 2 := by
      nlinarith [sq_nonneg (s + d₀ / α)]
    have h2 : s ^ 2 ≤ s ^ 2 / α ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hα)]
      nlinarith [sq_nonneg s, show α ^ 2 ≤ 1 by nlinarith]
    rw [div_pow] at h1
    rw [show (2 * s ^ 2 + 2 * d₀ ^ 2) / α ^ 2 = 2 * (s ^ 2 / α ^ 2) + 2 * (d₀ ^ 2 / α ^ 2) by ring]
    linarith
  rw [hlt]
  have hcomb : (d₀ ^ 2 * ∑ j : Fin t, (vandermondeGamma ht j) ^ 2) / α ^ 2 +
      (2 * s ^ 2 + 2 * d₀ ^ 2) / α ^ 2 =
      (d₀ ^ 2 * (∑ j : Fin t, (vandermondeGamma ht j) ^ 2) + 2 * s ^ 2 + 2 * d₀ ^ 2) / α ^ 2 := by
    ring
  linarith

/-- **Section 7 finite-precision achievability (`precision.tex:38, 58-62, 144-168`)**: for any
`t ≥ 1`, `x > 0`, and precision rate `K > 3/2`, setting `M(δ) = K log₂(1/δ)`, there exist
`δMax > 0` and parameter schedules `(α₁, α₂, Δ, d)` satisfying all four `eq:limits` conditions
(`α₁ → 0`, `α₂ → 0`, `α₁ / α₂ → 0`, `α₂² / α₁ → 0`) and `privSNR t 1 → 1 / x²` as `δ → 0⁺`,
such that for every zero-mean unit-variance `L²` base noise law `μ₁`, every `0 < δ < δMax`, and
ALL Assumption 2.1 input distributions `μA, μB` (`η = 1`), every quantized share bucket has
discrete entropy at most `M(δ) log 2` (for every dither realization in `[-Δ/2, Δ/2]`) and the
quantized LMSE is at most `x⁴ / (1 + x²)² + δ`. -/
theorem precision_achievability {t : ℕ} (ht : 0 < t) {x K : ℝ} (hx : 0 < x)
    (hK : (3 : ℝ) / 2 < K) :
    ∃ (δMax : ℝ) (α₁ α₂ Δ : ℝ → ℝ) (d : ℝ → Fin (t + 1) → ℝ), 0 < δMax ∧
      Tendsto α₁ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto α₂ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ α₁ δ / α₂ δ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ α₂ δ ^ 2 / α₁ δ) (𝓝[>] 0) (𝓝 0) ∧
      (∀ {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁],
        MemLp id 2 μ₁ → ∫ y, y ∂μ₁ = 0 → ∫ y, y ^ 2 ∂μ₁ = 1 →
          Tendsto (fun δ ↦ (layeredScheme (t + 1) t x (α₁ δ) (α₂ δ) μ₁).privSNR t 1)
            (𝓝[>] 0) (𝓝 (1 / x ^ 2))) ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δMax →
        let M := K * (Real.log (1 / δ) / Real.log 2)
        0 < α₁ δ ∧ 0 < α₂ δ ∧ 0 < Δ δ ∧ 0 < M ∧
        (∀ {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁],
          MemLp id 2 μ₁ → ∫ y, y ∂μ₁ = 0 → ∫ y, y ^ 2 ∂μ₁ = 1 →
          ∀ {μA μB : Measure ℝ}, IsInputDist 1 μA → IsInputDist 1 μB →
            let C := layeredScheme (t + 1) t x (α₁ δ) (α₂ δ) μ₁
            C.HasQuantizedBitBudget (Δ δ) M μA μB ∧
            C.quantizedLMSE (Δ δ) (d δ) μA μB ≤ x ^ 4 / (1 + x ^ 2) ^ 2 + δ) := by
  let V : ℝ := 1 + (x + 1) ^ 2 + ∑ j : Fin t, ∑ m : Fin (t - 1), (vandermondeG t m j) ^ 2
  have hV_nn : 0 ≤ V := by
    have : 0 ≤ ∑ j : Fin t, ∑ m : Fin (t - 1), (vandermondeG t m j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [V]; positivity
  obtain ⟨C_ent, C₀_ent, hC_ent, hC₀_ent, hstep_ent⟩ := exists_step_shannonEntropy_le hV_nn
  let c₁ : ℝ := (1 + x ^ 2) ^ 3 / (8 * x ^ 3)
  have hc₁ : 0 < c₁ := by positivity
  let Mf : ℝ → ℝ := fun δ ↦ K * (Real.log (1 / δ) / Real.log 2)
  let α₁ : ℝ → ℝ := fun δ ↦ c₁ * δ
  let α₂ : ℝ → ℝ := fun δ ↦ (c₁ * δ) ^ ((4 : ℝ) / 5)
  let Δ : ℝ → ℝ := fun δ ↦ C_ent * (2 : ℝ) ^ (-Mf δ)
  let s : ℝ := (1 + 2 * x ^ 2) / (1 + x ^ 2) ^ 2
  let d₀ : ℝ := -x / (1 + x ^ 2)
  let d : ℝ → Fin (t + 1) → ℝ := fun δ i ↦
    if hi : i.1 < t then (d₀ / α₁ δ) * vandermondeGamma ht ⟨i.1, hi⟩ else s - d₀ / α₁ δ
  let W_c : ℝ := d₀ ^ 2 * (∑ j : Fin t, (vandermondeGamma ht j) ^ 2) + 2 * s ^ 2 + 2 * d₀ ^ 2
  have hW_nn : 0 ≤ W_c := by
    have : 0 ≤ ∑ j : Fin t, (vandermondeGamma ht j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [W_c]; positivity
  let Q_c : ℝ := (W_c / c₁ ^ 2) * (2 * V + 1) * (C_ent ^ 2 / 12)
  have hQ_nn : 0 ≤ Q_c := by positivity
  let A_c : ℝ := x ^ 2 / (1 + x ^ 2) ^ 2 * layeredAccConst ht * c₁ ^ ((6 : ℝ) / 5)
  have hA_nn : 0 ≤ A_c :=
    mul_nonneg (mul_nonneg (by positivity) (layeredAccConst_nonneg ht)) (by positivity)
  have hK_pos : 0 < K := by linarith
  have hid_tend : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have htend_α₁ : Tendsto α₁ (𝓝[>] 0) (𝓝 0) := by
    simpa [α₁] using (tendsto_const_nhds (x := c₁)).mul hid_tend
  have htend_α₂ : Tendsto α₂ (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ ↦ c₁ ^ ((4 : ℝ) / 5) * δ ^ ((4 : ℝ) / 5)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c₁ ^ ((4 : ℝ) / 5))).mul
        (tendsto_rpow_nhdsGT_zero (by norm_num))
    refine h0.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_))
    dsimp only [α₂]; rw [Real.mul_rpow hc₁.le (Set.mem_Ioi.mp hδ).le]
  have htend_ratio1 : Tendsto (fun δ ↦ α₁ δ / α₂ δ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ ↦ c₁ ^ ((1 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c₁ ^ ((1 : ℝ) / 5))).mul
        (tendsto_rpow_nhdsGT_zero (by norm_num))
    refine h0.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_))
    have hδp : 0 < δ := Set.mem_Ioi.mp hδ
    have hα₁p : 0 < α₁ δ := mul_pos hc₁ hδp
    have hsub := Real.rpow_sub hα₁p 1 ((4 : ℝ) / 5)
    rw [Real.rpow_one] at hsub
    rw [← Real.mul_rpow hc₁.le hδp.le, show (1 : ℝ) / 5 = 1 - (4 : ℝ) / 5 by norm_num, hsub]
  have htend_ratio2 : Tendsto (fun δ ↦ α₂ δ ^ 2 / α₁ δ) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ ↦ c₁ ^ ((3 : ℝ) / 5) * δ ^ ((3 : ℝ) / 5)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c₁ ^ ((3 : ℝ) / 5))).mul
        (tendsto_rpow_nhdsGT_zero (by norm_num))
    refine h0.congr' (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_))
    have hδp : 0 < δ := Set.mem_Ioi.mp hδ
    have hα₁p : 0 < α₁ δ := mul_pos hc₁ hδp
    have hsq : α₂ δ ^ 2 = α₁ δ ^ ((8 : ℝ) / 5) := by
      dsimp only [α₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul hα₁p.le]; norm_num
    have hsub := Real.rpow_sub hα₁p ((8 : ℝ) / 5) 1
    rw [Real.rpow_one] at hsub
    rw [← Real.mul_rpow hc₁.le hδp.le, show (3 : ℝ) / 5 = 8 / 5 - 1 by norm_num, hsub, ← hsq]
  have htend_priv : ∀ {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁],
      MemLp id 2 μ₁ → ∫ y, y ∂μ₁ = 0 → ∫ y, y ^ 2 ∂μ₁ = 1 →
        Tendsto (fun δ ↦ (layeredScheme (t + 1) t x (α₁ δ) (α₂ δ) μ₁).privSNR t 1)
          (𝓝[>] 0) (𝓝 (1 / x ^ 2)) := by
    intro μ₁ _ hμ₁_lp hμ₁_0 hμ₁_sq
    obtain ⟨ρ, hρ, hG⟩ := exists_vandermondeG_sub_lower_bound ht
    have hle_lb : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        1 / x ^ 2 ≤ (layeredScheme (t + 1) t x (α₁ δ) (α₂ δ) μ₁).privSNR t 1 := by
      refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_)
      have hδp : 0 < δ := Set.mem_Ioi.mp hδ
      exact layeredScheme_privSNR_ge ht (Nat.lt_succ_self t) hx (mul_pos hc₁ hδp)
        (Real.rpow_pos_of_pos (mul_pos hc₁ hδp) _) zero_lt_one hμ₁_lp hμ₁_0 hμ₁_sq
    have hle_ub : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (layeredScheme (t + 1) t x (α₁ δ) (α₂ δ) μ₁).privSNR t 1 ≤
          (1 / x ^ 2) * (1 + (t : ℝ) / ρ ^ 2 * (α₁ δ / α₂ δ) ^ 2) := by
      refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun δ hδ ↦ ?_)
      have hδp : 0 < δ := Set.mem_Ioi.mp hδ
      exact layeredScheme_privSNR_le_explicit ht (Nat.lt_succ_self t) hx (mul_pos hc₁ hδp)
        (Real.rpow_pos_of_pos (mul_pos hc₁ hδp) _) zero_lt_one hρ hG hμ₁_lp hμ₁_0 hμ₁_sq
    have htend_ub :
        Tendsto (fun δ ↦ (1 / x ^ 2) * (1 + (t : ℝ) / ρ ^ 2 * (α₁ δ / α₂ δ) ^ 2))
          (𝓝[>] 0) (𝓝 (1 / x ^ 2)) := by
      have h := (tendsto_const_nhds (x := 1 / x ^ 2)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (t : ℝ) / ρ ^ 2)).mul (htend_ratio1.pow 2)))
      simpa only [zero_pow two_ne_zero, mul_zero, add_zero, mul_one] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_ub hle_lb hle_ub
  have hev_M : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C₀_ent ≤ Mf δ :=
    (Filter.Tendsto.const_mul_atTop hK_pos tendsto_log_inv_div_log_two).eventually
      (Ici_mem_atTop C₀_ent)
  have hev_Δ1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C_ent * δ ^ K ≤ 1 := by
    have htend : Tendsto (fun δ : ℝ ↦ C_ent * δ ^ K) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_ent)).mul (tendsto_rpow_nhdsGT_zero hK_pos)
    exact htend.eventually (Iic_mem_nhds zero_lt_one)
  have hev_α₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c₁ * δ ≤ 1 := by
    have htend : Tendsto (fun δ : ℝ ↦ c₁ * δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c₁)).mul hid_tend
    exact htend.eventually (Iic_mem_nhds zero_lt_one)
  have hev_t2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c₁ ^ 2 * x ^ 2 / (1 + x ^ 2) ^ 2 * δ ≤ 1 / 4 := by
    have htend : Tendsto (fun δ : ℝ ↦ c₁ ^ 2 * x ^ 2 / (1 + x ^ 2) ^ 2 * δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := c₁ ^ 2 * x ^ 2 / (1 + x ^ 2) ^ 2)).mul hid_tend
    exact htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_t3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), A_c * δ ^ ((1 : ℝ) / 5) ≤ 1 / 4 := by
    have htend : Tendsto (fun δ : ℝ ↦ A_c * δ ^ ((1 : ℝ) / 5)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := A_c)).mul (tendsto_rpow_nhdsGT_zero (by norm_num))
    exact htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_t4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Q_c * δ ^ (2 * K - 3) ≤ 1 / 4 := by
    have htend : Tendsto (fun δ : ℝ ↦ Q_c * δ ^ (2 * K - 3)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Q_c)).mul (tendsto_rpow_nhdsGT_zero (by linarith))
    exact htend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨δMax, hδMax, hball⟩ := exists_pos_of_eventually_nhdsGT
    (((((hev_M.and hev_Δ1).and hev_α₁).and hev_t2).and hev_t3).and hev_t4)
  refine ⟨δMax, α₁, α₂, Δ, d, hδMax, htend_α₁, htend_α₂, htend_ratio1, htend_ratio2, htend_priv,
    ?_⟩
  intro δ hδ hδlt
  obtain ⟨⟨⟨⟨⟨hM_ge, hΔ_le1⟩, hα₁_le1⟩, ht2_le⟩, ht3_le⟩, ht4_le⟩ := hball hδ hδlt
  have hα₁_pos : 0 < α₁ δ := mul_pos hc₁ hδ
  have hα₂_pos : 0 < α₂ δ := Real.rpow_pos_of_pos hα₁_pos _
  have hα₂_le1 : α₂ δ ≤ 1 := Real.rpow_le_one hα₁_pos.le hα₁_le1 (by norm_num)
  have hΔ_eq : Δ δ = C_ent * δ ^ K := by
    dsimp only [Δ, Mf]; rw [two_rpow_neg_K_log2 hδ]
  have hΔ_pos : 0 < Δ δ := by rw [hΔ_eq]; exact mul_pos hC_ent (Real.rpow_pos_of_pos hδ K)
  have hM_pos : 0 < Mf δ := lt_of_lt_of_le hC₀_ent hM_ge
  refine ⟨hα₁_pos, hα₂_pos, hΔ_pos, hM_pos, ?_⟩
  intro μ₁ _ hμ₁_lp hμ₁_0 hμ₁_sq μA μB hμA hμB
  rcases (isInputDist_iff 1 μA).mp hμA with ⟨_, hLA, _, _⟩
  rcases (isInputDist_iff 1 μB).mp hμB with ⟨_, hLB, _, _⟩
  let C := layeredScheme (t + 1) t x (α₁ δ) (α₂ δ) μ₁
  have _ : IsProbabilityMeasure (C.jointMeasure μA μB) := C.isProbabilityMeasure_jointMeasure μA μB
  have hSm := layeredScheme_hasFiniteSecondMoment (N := t + 1) (t := t) (x := x) (α₁ := α₁ δ)
    (α₂ := α₂ δ) hμ₁_lp hμ₁_0 hμ₁_sq
  have hsh := fun i : Fin (t + 1) ↦
    layeredScheme_share_sq_le ht hx hα₁_pos hα₁_le1 hα₂_pos hα₂_le1 hμ₁_lp hμ₁_0 hμ₁_sq hμA hμB i
  refine ⟨fun i u hu ↦ ⟨hstep_ent hM_ge (C.memLp_shareA hSm hLA i) (hsh i).1 hu,
      hstep_ent hM_ge (C.memLp_shareB hSm hLB i) (hsh i).2 hu⟩, ?_⟩
  have hdecomp := C.quantizedLMSE_eq hSm hΔ_pos (d δ) hLA hLB
  have hunq := layeredScheme_explicit_lmse_le (α₂ := α₂ δ) ht hx hα₁_pos hμ₁_lp hμ₁_0 hμ₁_sq
    hμA hμB
  have ht1 : 2 * α₁ δ * x ^ 3 / (1 + x ^ 2) ^ 3 = δ / 4 := by
    dsimp only [α₁, c₁]; field_simp [hx.ne', (by positivity : (1 + x ^ 2) ^ 3 ≠ 0)]; ring
  have ht2 : (α₁ δ) ^ 2 * x ^ 2 / (1 + x ^ 2) ^ 2 ≤ δ / 4 := by
    have heq : (α₁ δ) ^ 2 * x ^ 2 / (1 + x ^ 2) ^ 2 =
        (c₁ ^ 2 * x ^ 2 / (1 + x ^ 2) ^ 2 * δ) * δ := by dsimp only [α₁]; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_right ht2_le hδ.le).trans (le_of_eq (by ring))
  have hrpow_a2 : ((α₂ δ) ^ 2 / α₁ δ) ^ 2 = c₁ ^ ((6 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5) * δ := by
    have hsq : (α₂ δ) ^ 2 = (α₁ δ) ^ ((8 : ℝ) / 5) := by
      dsimp only [α₂, α₁]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hc₁ hδ).le]; norm_num
    have hdiv : (α₂ δ) ^ 2 / α₁ δ = (α₁ δ) ^ ((3 : ℝ) / 5) := by
      have hsub := Real.rpow_sub hα₁_pos ((8 : ℝ) / 5) 1
      rw [Real.rpow_one] at hsub
      rw [hsq, ← hsub]; norm_num
    have hδ65 : δ ^ ((6 : ℝ) / 5) = δ ^ ((1 : ℝ) / 5) * δ := by
      have h := Real.rpow_add hδ ((1 : ℝ) / 5) 1
      rw [Real.rpow_one] at h; rw [← h]; norm_num
    rw [hdiv, ← Real.rpow_natCast, ← Real.rpow_mul hα₁_pos.le,
      show (3 : ℝ) / 5 * (2 : ℕ) = 6 / 5 by norm_num,
      show α₁ δ = c₁ * δ from rfl, Real.mul_rpow hc₁.le hδ.le, hδ65]
    ring
  have ht3 : x ^ 2 / (1 + x ^ 2) ^ 2 * ((α₂ δ) ^ 2 / α₁ δ) ^ 2 * layeredAccConst ht ≤ δ / 4 := by
    rw [hrpow_a2, show x ^ 2 / (1 + x ^ 2) ^ 2 *
        (c₁ ^ ((6 : ℝ) / 5) * δ ^ ((1 : ℝ) / 5) * δ) * layeredAccConst ht =
        (A_c * δ ^ ((1 : ℝ) / 5)) * δ by dsimp only [A_c]; ring]
    exact (mul_le_mul_of_nonneg_right ht3_le hδ.le).trans (le_of_eq (by ring))
  have hd_sum_le : ∑ i : Fin (t + 1), d δ i ^ 2 ≤ W_c / (α₁ δ) ^ 2 :=
    layeredDecoder_sum_sq_le ht hα₁_pos hα₁_le1
  have hΔsq_le1 : Δ δ ^ 2 / 12 ≤ 1 := by
    have h1 : Δ δ ≤ 1 := by rwa [hΔ_eq]
    have hsq : Δ δ ^ 2 ≤ 1 := by simpa [sq] using mul_le_mul h1 h1 hΔ_pos.le zero_le_one
    linarith only [hsq]
  have hq_le : ∑ i : Fin (t + 1), d δ i ^ 2 *
      (((∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB)) +
        (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB))) * (Δ δ ^ 2 / 12) +
       (Δ δ ^ 2 / 12) ^ 2) ≤ δ / 4 := by
    have hterm_le (i : Fin (t + 1)) :
        d δ i ^ 2 *
          (((∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB)) +
            (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB))) * (Δ δ ^ 2 / 12) +
           (Δ δ ^ 2 / 12) ^ 2) ≤
        d δ i ^ 2 * ((2 * V + 1) * (Δ δ ^ 2 / 12)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hsum_sh : (∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB)) +
          (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB)) ≤ 2 * V := by
        linarith only [(hsh i).1, (hsh i).2]
      have hnn : (0 : ℝ) ≤ Δ δ ^ 2 / 12 := by positivity
      have hm1 := mul_le_mul_of_nonneg_right hsum_sh hnn
      have hm2 : (Δ δ ^ 2 / 12) ^ 2 ≤ 1 * (Δ δ ^ 2 / 12) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hΔsq_le1 hnn
      linarith only [hm1, hm2]
    have h1 : ∑ i : Fin (t + 1), d δ i ^ 2 *
        (((∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB)) +
          (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB))) * (Δ δ ^ 2 / 12) +
         (Δ δ ^ 2 / 12) ^ 2) ≤
        (W_c / (α₁ δ) ^ 2) * ((2 * V + 1) * (Δ δ ^ 2 / 12)) :=
      (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans (by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hd_sum_le (by positivity))
    have hΔsq_eq : Δ δ ^ 2 / 12 = (C_ent ^ 2 / 12) * δ ^ (2 * K) := by
      rw [hΔ_eq, mul_pow, ← Real.rpow_natCast (δ ^ K) 2, ← Real.rpow_mul hδ.le,
        show K * (2 : ℕ) = 2 * K by push_cast; ring]; ring
    have hrpow_K : δ ^ (2 * K) / δ ^ 2 = δ ^ (2 * K - 3) * δ := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_sub hδ]
      have h := Real.rpow_add hδ (2 * K - 3) 1
      rw [Real.rpow_one] at h; rw [← h]; congr 1; push_cast; ring
    have h2 : (W_c / (α₁ δ) ^ 2) * ((2 * V + 1) * (Δ δ ^ 2 / 12)) =
        (Q_c * δ ^ (2 * K - 3)) * δ := by
      rw [hΔsq_eq, show (α₁ δ) ^ 2 = c₁ ^ 2 * δ ^ 2 by dsimp only [α₁]; ring]
      rw [show W_c / (c₁ ^ 2 * δ ^ 2) * ((2 * V + 1) * (C_ent ^ 2 / 12 * δ ^ (2 * K))) =
          Q_c * (δ ^ (2 * K) / δ ^ 2) by
            dsimp only [Q_c]; field_simp [hc₁.ne', hδ.ne'], hrpow_K]
      ring
    rw [h2] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right ht4_le hδ.le).trans (le_of_eq (by ring)))
  dsimp only [C] at hdecomp hq_le
  linarith only [hdecomp, hunq, ht1, ht2, ht3, hq_le]

/-- **Table 1 Row 2 `ε`-DP finite-precision achievability (`precision.tex:16, 19`)**: for any
`t ≥ 1`, privacy parameter `ε > 0`, arbitrary `σ*(ε)`-gap margin `γ > 0`, and precision rate
`K > 3/2`, there exist `x > 0`, `δMax > 0`, schedules `(α₁, α₂, Δ, d)` satisfying `eq:limits`,
and an `N = t + 1` coding scheme family `C(δ)` such that `C(δ).privSNR t 1 → 1 / x²`, and for
all `0 < δ < δMax`, `C(δ)` is zero-mean, finite-second-moment, `t`-node `ε`-DP, uses at most
`M(δ) = K log₂(1/δ)` bits per node, and achieves quantized LMSE at most
`(σ*(ε))⁴ / (1 + (σ*(ε))²)² + γ + δ` uniformly over all Assumption 2.1 inputs (`η = 1`). -/
theorem precision_dp_achievability {t : ℕ} (ht : 0 < t) {ε γ K : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ) (hK : (3 : ℝ) / 2 < K) :
    ∃ (x δMax : ℝ) (α₁ α₂ Δ : ℝ → ℝ) (d : ℝ → Fin (t + 1) → ℝ)
      (C : ℝ → CodingScheme (t + 1)),
      0 < x ∧ 0 < δMax ∧
      x ^ 4 / (1 + x ^ 2) ^ 2 ≤
        (optimalDPVar ε) ^ 2 / (1 + optimalDPVar ε) ^ 2 + γ ∧
      Tendsto α₁ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto α₂ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ α₁ δ / α₂ δ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ α₂ δ ^ 2 / α₁ δ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ ↦ (C δ).privSNR t 1) (𝓝[>] 0) (𝓝 (1 / x ^ 2)) ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δMax →
        let M := K * (Real.log (1 / δ) / Real.log 2)
        0 < α₁ δ ∧ 0 < α₂ δ ∧ 0 < Δ δ ∧ 0 < M ∧
        (C δ).IsZeroMean ∧ (C δ).HasFiniteSecondMoment ∧ IsTNodeDP (C δ) t ε ∧
        (∀ {μA μB : Measure ℝ}, IsInputDist 1 μA → IsInputDist 1 μB →
          (C δ).HasQuantizedBitBudget (Δ δ) M μA μB ∧
          (C δ).quantizedLMSE (Δ δ) (d δ) μA μB ≤
            (optimalDPVar ε) ^ 2 / (1 + optimalDPVar ε) ^ 2 + γ + δ) := by
  let vStar : ℝ := optimalDPVar ε
  have hvStar_pos : 0 < vStar := optimalDPVar_pos hε
  let g : ℝ → ℝ := fun v ↦ v ^ 2 / (1 + v) ^ 2
  have hg_cont : ContinuousAt g vStar :=
    (continuousAt_id.pow 2).div ((continuousAt_const.add continuousAt_id).pow 2) (by positivity)
  have hev_v := hg_cont.tendsto.eventually (Iio_mem_nhds (by linarith : g vStar < g vStar + γ))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev_v
  let v₀ : ℝ := vStar + r / 2
  have hv₀_gt : vStar < v₀ := by dsimp only [v₀]; linarith
  have hgv₀ : g v₀ < g vStar + γ := hr_sub (by
    rw [Real.dist_eq, show v₀ - vStar = r / 2 by dsimp only [v₀]; ring, abs_of_pos (by linarith)]
    linarith)
  obtain ⟨ε', hε'_pos, hε'_lt, μ, hμ_DP, hμ_Mem, hμ_mean, hμ_var_pos, hμ_var_lt⟩ :=
    exists_singleNodeDP_lt_var hε hv₀_gt
  have _ : IsProbabilityMeasure μ := ((isSingleNodeDP_iff _ _).mp hμ_DP).2.1
  let x : ℝ := Real.sqrt (variance id μ)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hμ_var_pos
  have hx_sq : x ^ 2 = variance id μ := Real.sq_sqrt hμ_var_pos.le
  let μ₁ : Measure ℝ := μ.map (fun y ↦ y / x)
  have _ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hμ₁_Mem : MemLp id 2 μ₁ := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr ?_
    have hmul : MemLp (fun y ↦ x⁻¹ * y) 2 μ := hμ_Mem.const_mul x⁻¹
    exact hmul.ae_eq (Filter.Eventually.of_forall fun y ↦ by simp [div_eq_mul_inv, mul_comm])
  have hμ₁_zero : ∫ y, y ∂μ₁ = 0 := by
    change ∫ y, id y ∂(μ.map (fun y ↦ y / x)) = 0
    rw [integral_map (by fun_prop) aestronglyMeasurable_id]
    simp [integral_div, hμ_mean]
  have hμ₁_sq : ∫ y, y ^ 2 ∂μ₁ = 1 := by
    have hmd : AEMeasurable (fun y : ℝ ↦ y / x) μ := (measurable_id.div_const x).aemeasurable
    change ∫ y, y ^ 2 ∂(μ.map (fun y ↦ y / x)) = 1
    rw [integral_map hmd (continuous_pow 2).aestronglyMeasurable]
    have hvar : ∫ y, y ^ 2 ∂μ = variance id μ := by
      have h := variance_eq_sub hμ_Mem; simp [hμ_mean] at h; exact h.symm
    simp_rw [div_pow]; rw [integral_div, hvar, hx_sq, div_self hμ_var_pos.ne']
  have hμ₁_DP : IsSingleNodeDP ε' (μ₁.map (fun y ↦ x * y)) := by
    have heq : μ₁.map (fun y ↦ x * y) = μ := by
      dsimp only [μ₁]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hid : (fun y ↦ x * y) ∘ (fun y ↦ y / x) = id :=
        funext fun y ↦ mul_div_cancel₀ y hx_pos.ne'
      rw [hid, Measure.map_id]
    rwa [heq]
  have hgx_le : x ^ 4 / (1 + x ^ 2) ^ 2 ≤ g vStar + γ := by
    have hmono : x ^ 4 / (1 + x ^ 2) ^ 2 ≤ g v₀ := by
      have ha : x ^ 2 / (1 + x ^ 2) ≤ v₀ / (1 + v₀) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_le_mul_of_nonneg_left (hx_sq ▸ hμ_var_lt.le) zero_le_one, mul_comm (x ^ 2) v₀]
      have hsq := sq_le_sq'
        (by linarith [div_nonneg (sq_nonneg x) (by positivity : 0 ≤ 1 + x ^ 2)]) ha
      rw [div_pow, div_pow] at hsq
      simpa [g, show (x ^ 2) ^ 2 = x ^ 4 by ring] using hsq
    linarith
  obtain ⟨δMax₀, α₁, α₂, Δ, d, hδMax₀, ht1, ht2, ht3, ht4, htpriv, hach⟩ :=
    precision_achievability ht hx_pos hK
  have hdp_tend :
      Tendsto (fun δ ↦ ε' + Real.sqrt 2 * (α₁ δ / (α₂ δ * x)) * dpConst ht)
        (𝓝[>] 0) (𝓝 ε') := by
    have hq : Tendsto (fun δ ↦ α₁ δ / (α₂ δ * x)) (𝓝[>] 0) (𝓝 0) := by
      rw [show (fun δ ↦ α₁ δ / (α₂ δ * x)) = fun δ ↦ (α₁ δ / α₂ δ) / x from
        funext fun δ ↦ (div_div _ _ _).symm]
      simpa using ht3.div_const x
    simpa using (tendsto_const_nhds (x := ε')).add
      (((tendsto_const_nhds (x := Real.sqrt 2)).mul hq).mul (tendsto_const_nhds (x := dpConst ht)))
  have hev_dp : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ε' + Real.sqrt 2 * (α₁ δ / (α₂ δ * x)) * dpConst ht ≤ ε :=
    (hdp_tend.eventually (Iio_mem_nhds hε'_lt)).mono fun _ h ↦ h.le
  obtain ⟨δMax₁, hδMax₁, hdp_ball⟩ := exists_pos_of_eventually_nhdsGT hev_dp
  let δMax : ℝ := min δMax₀ δMax₁
  let C : ℝ → CodingScheme (t + 1) := fun δ ↦ layeredScheme (t + 1) t x (α₁ δ) (α₂ δ) μ₁
  refine ⟨x, δMax, α₁, α₂, Δ, d, C, hx_pos, lt_min hδMax₀ hδMax₁, hgx_le, ht1, ht2, ht3, ht4,
    htpriv hμ₁_Mem hμ₁_zero hμ₁_sq, ?_⟩
  intro δ hδ hδlt
  have hδ0 : δ < δMax₀ := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδ1 : δ < δMax₁ := lt_of_lt_of_le hδlt (min_le_right _ _)
  obtain ⟨hα₁, hα₂, hΔ, hM, hrest⟩ := hach hδ hδ0
  have hZm := layeredScheme_isZeroMean (N := t + 1) (t := t) (x := x) (α₁ := α₁ δ) (α₂ := α₂ δ)
    hμ₁_Mem hμ₁_zero hμ₁_sq
  have hSm := layeredScheme_hasFiniteSecondMoment (N := t + 1) (t := t) (x := x) (α₁ := α₁ δ)
    (α₂ := α₂ δ) hμ₁_Mem hμ₁_zero hμ₁_sq
  have hDP := layeredScheme_isTNodeDP ht (Nat.lt_succ_self t) hx_pos hα₁ hα₂ hε'_pos.le
    hμ₁_DP (hdp_ball hδ hδ1)
  refine ⟨hα₁, hα₂, hΔ, hM, hZm, hSm, hDP, fun hμA hμB ↦ ?_⟩
  obtain ⟨hbud, hmse⟩ := hrest hμ₁_Mem hμ₁_zero hμ₁_sq hμA hμB
  exact ⟨hbud, by dsimp only [C]; linarith⟩

end LayeredAchievability

/-! ### 2. Appendix C: Real-Valued BGW Finite-Precision Analysis (`1/2` Threshold) -/

section BGWPrecision

private lemma exactScheme_w_dot_and_offset {N : ℕ} {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment)
    (hzero : C.lmse (gaussianReal 0 1) (gaussianReal 0 1) = 0) :
    C.w ⬝ᵥ (fun i ↦ C.a i * C.b i) = 1 ∧ C.w₀ = 0 := by
  let μG := gaussianReal 0 1
  have hG_lp : MemLp id 2 μG := memLp_id_gaussianReal 2
  have hG_0 : ∫ y, y ∂μG = 0 := integral_id_gaussianReal
  have hG_2 : ∫ y, y ^ 2 ∂μG = 1 := by
    rw [TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num
  have hquad := C.lmse_eq_quad hZm hSm hG_lp hG_lp hG_0 hG_0
  dsimp only at hquad
  rw [hzero, hG_2, mul_one, one_mul, one_mul] at hquad
  have hMS : (Matrix.of fun i j ↦ C.a i * C.a j * C.noiseCovS i j).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star C.a).hadamard (C.posSemidef_noiseCovS hSm)
  have hMR : (Matrix.of fun i j ↦ C.b i * C.b j * C.noiseCovR i j).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star C.b).hadamard (C.posSemidef_noiseCovR hSm)
  have hMRS : (Matrix.of fun i j ↦ C.noiseCovR i j * C.noiseCovS i j).PosSemidef :=
    (C.posSemidef_noiseCovR hSm).hadamard (C.posSemidef_noiseCovS hSm)
  have h1 : 0 ≤ C.w ⬝ᵥ ((Matrix.of fun i j ↦ C.a i * C.a j * C.noiseCovS i j) *ᵥ C.w) := by
    simpa using hMS.dotProduct_mulVec_nonneg C.w
  have h2 : 0 ≤ C.w ⬝ᵥ ((Matrix.of fun i j ↦ C.b i * C.b j * C.noiseCovR i j) *ᵥ C.w) := by
    simpa using hMR.dotProduct_mulVec_nonneg C.w
  have h3 : 0 ≤ C.w ⬝ᵥ ((Matrix.of fun i j ↦ C.noiseCovR i j * C.noiseCovS i j) *ᵥ C.w) := by
    simpa using hMRS.dotProduct_mulVec_nonneg C.w
  have hw0_sq : C.w₀ ^ 2 = 0 := by nlinarith [sq_nonneg (C.w ⬝ᵥ (fun i ↦ C.a i * C.b i) - 1)]
  have hdot_sq : (C.w ⬝ᵥ (fun i ↦ C.a i * C.b i) - 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg C.w₀]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hdot_sq), sq_eq_zero_iff.mp hw0_sq⟩

/-- **Exact-accuracy scheme precision achievability (`appendix1.tex:114-122`)**: for any
zero-mean, finite-second-moment coding scheme `C` achieving exact zero infinite-precision LMSE
on all Assumption 2.1 inputs (`η = 1`) and any rate `K > 1/2`, setting `M(δ) = K log₂(1/δ)`,
there exist `δMax > 0` and step schedule `Δ(δ) > 0` such that for all `0 < δ < δMax` and ALL
Assumption 2.1 input distributions (`η = 1`), every quantized share bucket has discrete entropy
at most `M(δ) log 2` and the quantized LMSE is at most `δ`. -/
theorem exactScheme_precision_achievability {N : ℕ} {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment)
    (hexact : ∀ {μA μB : Measure ℝ}, IsInputDist 1 μA → IsInputDist 1 μB → C.lmse μA μB = 0)
    {K : ℝ} (hK : (1 : ℝ) / 2 < K) :
    ∃ (δMax : ℝ) (Δ : ℝ → ℝ), 0 < δMax ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δMax →
        let M := K * (Real.log (1 / δ) / Real.log 2)
        0 < Δ δ ∧ 0 < M ∧
        (∀ {μA μB : Measure ℝ}, IsInputDist 1 μA → IsInputDist 1 μB →
          C.HasQuantizedBitBudget (Δ δ) M μA μB ∧
          C.quantizedLMSE (Δ δ) C.w μA μB ≤ δ) := by
  have hRnn (i : Fin N) : 0 ≤ C.noiseCovR i i := by
    rw [C.noiseCovR_eq_integral_mul hZm hSm i i]; exact integral_nonneg fun r ↦ mul_self_nonneg _
  have hSnn (i : Fin N) : 0 ≤ C.noiseCovS i i := by
    rw [C.noiseCovS_eq_integral_mul hZm hSm i i]; exact integral_nonneg fun s ↦ mul_self_nonneg _
  let V : ℝ := ∑ i : Fin N, (C.a i ^ 2 + C.noiseCovR i i + C.b i ^ 2 + C.noiseCovS i i)
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ by
    linarith [sq_nonneg (C.a i), hRnn i, sq_nonneg (C.b i), hSnn i]
  obtain ⟨C_ent, C₀_ent, hC_ent, hC₀_ent, hstep_ent⟩ := exists_step_shannonEntropy_le hV_nn
  let Mf : ℝ → ℝ := fun δ ↦ K * (Real.log (1 / δ) / Real.log 2)
  let Δ : ℝ → ℝ := fun δ ↦ C_ent * (2 : ℝ) ^ (-Mf δ)
  let W_c : ℝ := ∑ i : Fin N, C.w i ^ 2
  have hW_nn : 0 ≤ W_c := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let Q_c : ℝ := W_c * (2 * V + 1) * (C_ent ^ 2 / 12)
  have hQ_nn : 0 ≤ Q_c := by positivity
  have hK_pos : 0 < K := by linarith
  have hev_M : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C₀_ent ≤ Mf δ :=
    (Filter.Tendsto.const_mul_atTop hK_pos tendsto_log_inv_div_log_two).eventually
      (Ici_mem_atTop C₀_ent)
  have hev_Δ1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C_ent * δ ^ K ≤ 1 := by
    have htend : Tendsto (fun δ : ℝ ↦ C_ent * δ ^ K) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_ent)).mul (tendsto_rpow_nhdsGT_zero hK_pos)
    exact htend.eventually (Iic_mem_nhds zero_lt_one)
  have hev_Q : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Q_c * δ ^ (2 * K - 1) ≤ 1 := by
    have htend : Tendsto (fun δ : ℝ ↦ Q_c * δ ^ (2 * K - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Q_c)).mul (tendsto_rpow_nhdsGT_zero (by linarith))
    exact htend.eventually (Iic_mem_nhds zero_lt_one)
  obtain ⟨δMax, hδMax, hball⟩ := exists_pos_of_eventually_nhdsGT ((hev_M.and hev_Δ1).and hev_Q)
  have hw0 : C.w₀ = 0 :=
    (exactScheme_w_dot_and_offset hZm hSm
      (hexact isInputDist_gaussianReal_zero_one isInputDist_gaussianReal_zero_one)).2
  have hwith : C.withDecoder C.w 0 = C := by
    ext <;> simp [hw0]
  refine ⟨δMax, Δ, hδMax, ?_⟩
  intro δ hδ hδlt
  obtain ⟨⟨hM_ge, hΔ_le1⟩, hQ_le1⟩ := hball hδ hδlt
  have hΔ_eq : Δ δ = C_ent * δ ^ K := by dsimp only [Δ, Mf]; rw [two_rpow_neg_K_log2 hδ]
  have hΔ_pos : 0 < Δ δ := by rw [hΔ_eq]; exact mul_pos hC_ent (Real.rpow_pos_of_pos hδ K)
  have hM_pos : 0 < Mf δ := lt_of_lt_of_le hC₀_ent hM_ge
  refine ⟨hΔ_pos, hM_pos, ?_⟩
  intro μA μB hμA hμB
  rcases (isInputDist_iff 1 μA).mp hμA with ⟨_, hLA, _, hA2_le⟩
  rcases (isInputDist_iff 1 μB).mp hμB with ⟨_, hLB, _, hB2_le⟩
  have _ : IsProbabilityMeasure (C.jointMeasure μA μB) := C.isProbabilityMeasure_jointMeasure μA μB
  have hsh (i : Fin N) :
      ∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB) ≤ V ∧
        ∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB) ≤ V := by
    have hle_V : C.a i ^ 2 + C.noiseCovR i i + C.b i ^ 2 + C.noiseCovS i i ≤ V :=
      Finset.single_le_sum
        (f := fun j : Fin N ↦ C.a j ^ 2 + C.noiseCovR j j + C.b j ^ 2 + C.noiseCovS j j)
        (fun j _ ↦ by linarith [sq_nonneg (C.a j), hRnn j, sq_nonneg (C.b j), hSnn j])
        (Finset.mem_univ i)
    refine ⟨?_, ?_⟩
    · rw [C.integral_sq_shareA hZm hSm hLA i]
      nlinarith [sq_nonneg (C.a i), sq_nonneg (C.b i), hSnn i]
    · rw [C.integral_sq_shareB hZm hSm hLB i]
      nlinarith [sq_nonneg (C.a i), sq_nonneg (C.b i), hRnn i]
  refine ⟨fun i u hu ↦ ⟨hstep_ent hM_ge (C.memLp_shareA hSm hLA i) (hsh i).1 hu,
      hstep_ent hM_ge (C.memLp_shareB hSm hLB i) (hsh i).2 hu⟩, ?_⟩
  have hdecomp := C.quantizedLMSE_eq hSm hΔ_pos C.w hLA hLB
  rw [hwith, hexact hμA hμB, zero_add] at hdecomp
  have hΔsq_le1 : Δ δ ^ 2 / 12 ≤ 1 := by
    have h1 : Δ δ ≤ 1 := by rwa [hΔ_eq]
    nlinarith
  have hbound : ∑ i : Fin N, C.w i ^ 2 *
      (((∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB)) +
        (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB))) * (Δ δ ^ 2 / 12) +
       (Δ δ ^ 2 / 12) ^ 2) ≤
      W_c * ((2 * V + 1) * (Δ δ ^ 2 / 12)) := by
    rw [show W_c * ((2 * V + 1) * (Δ δ ^ 2 / 12)) =
        ∑ i : Fin N, C.w i ^ 2 * ((2 * V + 1) * (Δ δ ^ 2 / 12)) by
      dsimp only [W_c]; rw [Finset.sum_mul]]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hsum_sh : (∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μA μB)) +
        (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μA μB)) ≤ 2 * V := by
      linarith [(hsh i).1, (hsh i).2]
    nlinarith [show (0 : ℝ) ≤ Δ δ ^ 2 / 12 by positivity]
  have hΔsq_eq : Δ δ ^ 2 / 12 = (C_ent ^ 2 / 12) * (δ ^ (2 * K - 1) * δ) := by
    rw [hΔ_eq, mul_pow, ← Real.rpow_natCast (δ ^ K) 2, ← Real.rpow_mul hδ.le]
    have hrpow : δ ^ (K * (2 : ℕ)) = δ ^ (2 * K - 1) * δ := by
      have h := Real.rpow_add hδ (2 * K - 1) 1
      rw [Real.rpow_one] at h; rw [← h]; congr 1; push_cast; ring
    rw [hrpow]; ring
  rw [hdecomp]
  refine le_trans hbound ?_
  rw [hΔsq_eq, show W_c * ((2 * V + 1) * ((C_ent ^ 2 / 12) * (δ ^ (2 * K - 1) * δ))) =
      (Q_c * δ ^ (2 * K - 1)) * δ by dsimp only [Q_c]; ring]
  nlinarith

/-- **Appendix C BGW finite-precision achievability (`appendix1.tex:94-123`, Table 1)**:
for `0 < t`, `N ≥ 2t + 1`, any privacy parameters `ε > 0`, `δp > 0`, and any precision rate
`K > 1/2`, there exists a `t`-node `ε`-DP real-valued BGW scheme `C` with `privSNR < δp`,
exact zero infinite-precision LMSE, and a quantizer schedule `Δ(δ)` using at most
`M(δ) = K log₂(1/δ)` bits per node that achieves quantized LMSE `≤ δ` for all sufficiently small
`δ > 0` and all Assumption 2.1 input distributions (`η = 1`). -/
theorem bgw_precision_achievability {N t : ℕ} (ht : 0 < t) (hN : 2 * t + 1 ≤ N)
    {ε δp K : ℝ} (hε : 0 < ε) (hδp : 0 < δp) (hK : (1 : ℝ) / 2 < K) :
    ∃ (C : CodingScheme N) (δMax : ℝ) (Δ : ℝ → ℝ),
      C.IsZeroMean ∧ C.HasFiniteSecondMoment ∧ IsTNodeDP C t ε ∧ C.privSNR t 1 < δp ∧
      (∀ {μA μB : Measure ℝ}, IsInputDist 1 μA → IsInputDist 1 μB → C.lmse μA μB = 0) ∧
      0 < δMax ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δMax →
        let M := K * (Real.log (1 / δ) / Real.log 2)
        0 < Δ δ ∧ 0 < M ∧
        (∀ {μA μB : Measure ℝ}, IsInputDist 1 μA → IsInputDist 1 μB →
          C.HasQuantizedBitBudget (Δ δ) M μA μB ∧
          C.quantizedLMSE (Δ δ) C.w μA μB ≤ δ) := by
  obtain ⟨C, hZm, hSm, hDP, _, hpriv, hexact⟩ := remark1_real_bgw ht hN hε zero_lt_one hδp
  obtain ⟨δMax, Δ, hδMax, hach⟩ :=
    exactScheme_precision_achievability hZm hSm (fun hA hB ↦ hexact _ _ hA hB) hK
  exact ⟨C, δMax, Δ, hZm, hSm, hDP, hpriv, fun hA hB ↦ hexact _ _ hA hB, hδMax, hach⟩

/-- **BGW / exact-scheme finite-precision lower bound (`precision.tex: Table 1`,
`appendix1.tex:111`)**: for any zero-mean, finite-second-moment coding scheme `C` achieving exact
zero infinite-precision LMSE on unit Gaussian inputs (including every real-valued BGW scheme),
achieving quantized LMSE `≤ δ` under an `M`-bit entropy budget requires
`M ≥ (1/2) log₂(1/δ) + C_bgw` for every `δ > 0`. -/
theorem bgw_precision_lower_bound {N : ℕ} {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment)
    (hzero : C.lmse (gaussianReal 0 1) (gaussianReal 0 1) = 0) :
    ∃ C_bgw : ℝ,
      ∀ {δ Δ M : ℝ}, 0 < δ → 0 < Δ → 0 ≤ M →
        (∀ i : Fin N, ∃ u : ℝ,
          InformationTheory.shannonEntropyRV
            (fun ω₀ ↦ latticeBucket Δ (C.shareA i ω₀ - u))
            (C.jointMeasure (gaussianReal 0 1) (gaussianReal 0 1)) ≤
          ENNReal.ofReal (M * Real.log 2)) →
        C.quantizedLMSE Δ C.w (gaussianReal 0 1) (gaussianReal 0 1) ≤ δ →
        (1 : ℝ) / 2 * (Real.log (1 / δ) / Real.log 2) + C_bgw ≤ M := by
  have hdot : ∑ i : Fin N, C.w i * (C.a i * C.b i) = 1 :=
    (exactScheme_w_dot_and_offset hZm hSm hzero).1
  have hex_nz : ∃ i₀ : Fin N, C.w i₀ * (C.a i₀ * C.b i₀) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i : Fin N, C.w i * (C.a i * C.b i) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_nz
  have hwi₀ : C.w i₀ ≠ 0 := fun h ↦ hi₀ (by simp [h])
  have hai₀ : C.a i₀ ≠ 0 := fun h ↦ hi₀ (by simp [h])
  let cQ : ℝ := Real.pi * Real.exp 1 / 6
  have hcQ : 0 < cQ := by positivity [Real.pi_pos]
  let K_bgw : ℝ := C.w i₀ ^ 2 * C.a i₀ ^ 2 * (C.a i₀ ^ 2 * cQ)
  have hK_bgw : 0 < K_bgw := by positivity
  let C_bgw : ℝ := Real.log K_bgw / (2 * Real.log 2)
  refine ⟨C_bgw, ?_⟩
  intro δ Δ M hδ hΔ hM hH hmse
  let μG := gaussianReal 0 1
  have hG_lp : MemLp id 2 μG := memLp_id_gaussianReal 2
  have hG_2 : ∫ y, y ^ 2 ∂μG = 1 := by
    rw [TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num
  have hdecomp := C.quantizedLMSE_eq hSm hΔ C.w hG_lp hG_lp
  obtain ⟨u₀, hH₀⟩ := hH i₀
  have hstep : C.a i₀ ^ 2 * cQ * (2 : ℝ) ^ (-2 * M) ≤ Δ ^ 2 / 12 :=
    quantizer_step_lower_bound_of_shareA C hai₀ hΔ hM u₀ hH₀
  have hshareA_ge : C.a i₀ ^ 2 ≤ ∫ ω₀, C.shareA i₀ ω₀ ^ 2 ∂(C.jointMeasure μG μG) := by
    rw [C.integral_sq_shareA hZm hSm hG_lp i₀, hG_2, mul_one]
    have hRnn : 0 ≤ C.noiseCovR i₀ i₀ := by
      rw [C.noiseCovR_eq_integral_mul hZm hSm i₀ i₀]
      exact integral_nonneg fun r ↦ mul_self_nonneg _
    linarith
  have hshareB_nn : 0 ≤ ∫ ω₀, C.shareB i₀ ω₀ ^ 2 ∂(C.jointMeasure μG μG) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hterm_ge : K_bgw * (2 : ℝ) ^ (-2 * M) ≤
      C.w i₀ ^ 2 *
        (((∫ ω₀, C.shareA i₀ ω₀ ^ 2 ∂(C.jointMeasure μG μG)) +
          (∫ ω₀, C.shareB i₀ ω₀ ^ 2 ∂(C.jointMeasure μG μG))) * (Δ ^ 2 / 12) +
         (Δ ^ 2 / 12) ^ 2) := by
    have h1 : C.a i₀ ^ 2 * (C.a i₀ ^ 2 * cQ * (2 : ℝ) ^ (-2 * M)) ≤
        ((∫ ω₀, C.shareA i₀ ω₀ ^ 2 ∂(C.jointMeasure μG μG)) +
          (∫ ω₀, C.shareB i₀ ω₀ ^ 2 ∂(C.jointMeasure μG μG))) * (Δ ^ 2 / 12) +
         (Δ ^ 2 / 12) ^ 2 := by
      have hmul := mul_le_mul (by linarith : C.a i₀ ^ 2 ≤
        (∫ ω₀, C.shareA i₀ ω₀ ^ 2 ∂(C.jointMeasure μG μG)) +
          (∫ ω₀, C.shareB i₀ ω₀ ^ 2 ∂(C.jointMeasure μG μG))) hstep (by positivity)
        (by linarith [sq_nonneg (C.a i₀)])
      linarith [sq_nonneg (Δ ^ 2 / 12)]
    have hmul2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (C.w i₀))
    dsimp only [K_bgw]; linarith
  have hsum_ge : K_bgw * (2 : ℝ) ^ (-2 * M) ≤
      ∑ i : Fin N, C.w i ^ 2 *
        (((∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μG μG)) +
          (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μG μG))) * (Δ ^ 2 / 12) +
         (Δ ^ 2 / 12) ^ 2) :=
    le_trans hterm_ge (Finset.single_le_sum
      (f := fun i : Fin N ↦ C.w i ^ 2 *
        (((∫ ω₀, C.shareA i ω₀ ^ 2 ∂(C.jointMeasure μG μG)) +
          (∫ ω₀, C.shareB i ω₀ ^ 2 ∂(C.jointMeasure μG μG))) * (Δ ^ 2 / 12) +
         (Δ ^ 2 / 12) ^ 2))
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (add_nonneg
        (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
        (by positivity)) (sq_nonneg _)))
      (Finset.mem_univ i₀))
  have hlmse_nn : 0 ≤ (C.withDecoder C.w 0).lmse μG μG := CodingScheme.lmse_nonneg _ _ _
  have hpow_le : K_bgw * (2 : ℝ) ^ (-2 * M) ≤ δ := by
    dsimp only [μG] at hdecomp hlmse_nn hsum_ge; linarith
  have hlog := Real.log_le_log (by positivity) hpow_le
  rw [Real.log_mul hK_bgw.ne' (Real.rpow_pos_of_pos zero_lt_two _).ne',
    Real.log_rpow zero_lt_two] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [show (1 : ℝ) / δ = δ⁻¹ from one_div δ, Real.log_inv]
  have hdiv := (div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)).mpr (by linarith :
    -Real.log δ + Real.log K_bgw ≤ M * (2 * Real.log 2))
  have hrhs : (-Real.log δ + Real.log K_bgw) / (2 * Real.log 2) =
      (1 : ℝ) / 2 * (-Real.log δ / Real.log 2) + C_bgw := by
    dsimp only [C_bgw]; field_simp [hlog2.ne']
  linarith

/-- **Asymptotic BGW / exact-scheme finite-precision lower bound (`precision.tex: Table 1`)**:
any family of quantizers achieving MSE `≤ δ` as `δ → 0⁺` on an exact-accuracy scheme satisfies
`lim_{δ → 0⁺} M(δ) / log₂(1/δ) ≥ 1/2`. -/
theorem bgw_precision_lower_bound_tendsto {N : ℕ} {C : CodingScheme N}
    (hZm : C.IsZeroMean) (hSm : C.HasFiniteSecondMoment)
    (hzero : C.lmse (gaussianReal 0 1) (gaussianReal 0 1) = 0) {L : ℝ} {Δ M : ℝ → ℝ}
    (hspec : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < Δ δ ∧ 0 ≤ M δ ∧
      (∀ i : Fin N, ∃ u : ℝ,
        InformationTheory.shannonEntropyRV
          (fun ω₀ ↦ latticeBucket (Δ δ) (C.shareA i ω₀ - u))
          (C.jointMeasure (gaussianReal 0 1) (gaussianReal 0 1)) ≤
        ENNReal.ofReal (M δ * Real.log 2)) ∧
      C.quantizedLMSE (Δ δ) C.w (gaussianReal 0 1) (gaussianReal 0 1) ≤ δ)
    (hlim : Tendsto (fun δ ↦ M δ / (Real.log (1 / δ) / Real.log 2)) (𝓝[>] 0) (𝓝 L)) :
    (1 : ℝ) / 2 ≤ L := by
  obtain ⟨C_bgw, hlb⟩ := bgw_precision_lower_bound hZm hSm hzero
  have hconst_tend : Tendsto (fun δ : ℝ ↦ (1 : ℝ) / 2 + C_bgw / (Real.log (1 / δ) / Real.log 2))
      (𝓝[>] 0) (𝓝 ((1 : ℝ) / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ) / 2)).add
      (tendsto_const_nhds.div_atTop tendsto_log_inv_div_log_two)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (1 : ℝ) / 2 + C_bgw / (Real.log (1 / δ) / Real.log 2) ≤
        M δ / (Real.log (1 / δ) / Real.log 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hspec] with δ hδ ⟨hΔ, hM, hH, hmse⟩
    have hden_pos : 0 < Real.log (1 / δ) / Real.log 2 :=
      div_pos (Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)) (Real.log_pos one_lt_two)
    have hM_ge := hlb hδ.1 hΔ hM hH hmse
    rw [le_div_iff₀ hden_pos, add_mul, div_mul_cancel₀ _ hden_pos.ne']
    exact hM_ge
  exact le_of_tendsto_of_tendsto hconst_tend hlim hev

end BGWPrecision

end Papers.arxiv_2309_16105
