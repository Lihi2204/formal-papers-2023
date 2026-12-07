module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xu, Xiuwu Zhu, "Error term in the
   Cohen-Lenstra heuristic via random matrix approach", arXiv:2308.02232,
   https://arxiv.org/abs/2308.02232. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02232.FiniteFieldCorank
public import Papers.arxiv_2308_02232.QSeriesHelpers
public import Papers.arxiv_2308_02232.SpectralMarkov
public import Papers.arxiv_2308_02232.UniformChain
public import Papers.arxiv_2308_02232.WeightedL2

/-!
# Uniform Random Matrix Corank Asymptotics and Skew Centrosymmetric Reduction

This module formalizes the tridiagonal Markov distribution bridge, the first-order and
second-order total variation and coordinate asymptotics for the uniform random matrix Markov
chain $P_m$, the comparison bounds against Fulman--Goldstein, the skew centrosymmetric corank
asymptotics, and the proof-norm counterexample from Sections 1.3, 4.1, and 4.2 of Xu and Zhu
(*Error term in the Cohen-Lenstra heuristic via random matrix approach*, `arXiv:2308.02232`) in
standard Lean axioms.

## Main declarations

* **Tridiagonal `markovDist`--`markovPow`--`markovOp` bridge**:
  `markovDist_eq_markovPow`, `markovOp_pow_delta_zero_eq_markovDist`, and
  `tvNorm_markovOp_pow_delta_sub_piVec`.
* **Uniform moments and leading $q^{-1}$-eigenvector**:
  `thetaM_lt_one`, `uniformMoment`, `uniformMoment_zero`, `uniformMoment_one`,
  `eigenCoeff_two_one`, `eigenCoeff_two_zero`, `uniformMoment_two`, `uniformLeadVec`,
  `mem_eigenspace_uniformLeadVec`, `eigenspace_uniformOp_q_inv_one_eq_span`,
  `norm_sq_uniformLeadVec`, `inner_uniformLeadVec_delta_zero`, `proj_delta_zero_uniform`,
  `tvNorm_uniformLeadVec`, and `tvNorm_proj_delta_zero_uniform`.
* **Second-order coordinate estimate and total variation asymptotics**:
  `uniformLeadVec_proj_coeff_re`, `abs_markovDist_transUniform_sub_approx_le`,
  `abs_markovDist_transUniform_sub_approx_lt`, `uniform_tv_convergence`,
  `uniform_tv_convergence_lt`, `cor_uniform_le`, `cor_uniform`,
  `cor_uniform_norm_sq_erratum_counterexample`, and `compare_to_FG15`.
* **Skew centrosymmetric asymptotics**:
  `tsum_skewCentrosymCorankProb_even_sub_eq`, `tsum_skewCentrosymCorankProb_odd_sub_eq`,
  `skewCentrosym_even_tv_asymptotic`, `skewCentrosym_even_full_tv_asymptotic`,
  `skewCentrosym_odd_tv_asymptotic`, and `skewCentrosym_odd_full_tv_asymptotic`.

## Source correspondence

* `Error_term.tex`:
  - Section 1.3 (lines 305--342) and Section 4.1 (`cor:uniform`, lines 738--809):
    `markovDist_eq_markovPow`, `uniformMoment`, `uniformLeadVec`, `proj_delta_zero_uniform`,
    `abs_markovDist_transUniform_sub_approx_le`, `uniform_tv_convergence`, `cor_uniform`.
  - Section 4.1 (`rmk:comparetoFG15`, lines 812--826): `compare_to_FG15`.
  - Section 4.2 (lines 915--930): `skewCentrosym_even_tv_asymptotic`,
    `skewCentrosym_even_full_tv_asymptotic`, `skewCentrosym_odd_tv_asymptotic`,
    `skewCentrosym_odd_full_tv_asymptotic`.

## Formalization Notes

* Section 4.1 (proof line 807): `cor_uniform_norm_sq_erratum_counterexample` shows that
  `‖δ₀‖_π^2 - (δ₀ · 1)^2 = π_m(0)⁻¹ - 1` is strictly smaller than the stated
  `π_m(0)⁻¹ ^ 2 - 1` whenever `1 < q` and `-1 < m`. The corollary's stated upper bound
  with `(π_m(0)^{-2} - 1)^{1/2}` remains strictly valid.
-/

public section

namespace Papers.arxiv_2308_02232

open Module.End
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

/-! ### Section 1: Generic Tridiagonal `markovDist`--`markovPow`--`markovOp` Bridge -/

section MarkovDistBridge

/-- For any transition matrix `P : ℕ → ℕ → ℝ` that jumps at most `+1` per step
(`i + 1 < j → P i j = 0`), `markovDist P n k` equals `markovPow P n 0 k`. -/
theorem markovDist_eq_markovPow (P : ℕ → ℕ → ℝ) (hP_up : ∀ i j, i + 1 < j → P i j = 0)
    (n k : ℕ) : markovDist P n k = markovPow P n 0 k := by
  induction n generalizing k with
  | zero => simp [markovDist_zero, markovPow_zero, eq_comm]
  | succ n ih =>
    rw [markovDist_succ_eq_tsum P hP_up, markovPow_succ]
    exact tsum_congr fun i ↦ by rw [ih i]

/-- Under `i + 1 < j → P i j = 0`, the `k`-th coordinate of `(markovOp hπ hP hrev ^ n) (delta hπ 0)`
equals `(markovDist P n k : ℂ)`. -/
theorem markovOp_pow_delta_zero_eq_markovDist {π : ℕ → ℝ} (hπ : ∀ i, 0 < π i)
    {P : ℕ → ℕ → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (hP_up : ∀ i j, i + 1 < j → P i j = 0) (n k : ℕ) :
    ((markovOp hπ hP hrev ^ n) (delta hπ 0)) k = (markovDist P n k : ℂ) := by
  rw [markovOp_pow_delta hπ hP hrev, markovDist_eq_markovPow P hP_up]

/-- Modified total variation distance between `(markovOp hπ hP hrev ^ n) (delta hπ 0)` and
`piVec hπ hπ_sum` expressed directly as `∑' k : ℕ, |markovDist P n k - π k|`. -/
theorem tvNorm_markovOp_pow_delta_sub_piVec {π : ℕ → ℝ} (hπ : ∀ i, 0 < π i)
    (hπ_sum : Summable π) {P : ℕ → ℕ → ℝ} (hP : IsMarkovMatrix P) (hrev : IsReversible P π)
    (hP_up : ∀ i j, i + 1 < j → P i j = 0) (n : ℕ) :
    tvNorm ((markovOp hπ hP hrev ^ n) (delta hπ 0) - piVec hπ hπ_sum) =
      ∑' k : ℕ, |markovDist P n k - π k| := by
  rw [tvNorm_def]
  refine tsum_congr fun k ↦ ?_
  rw [WeightedL2.sub_apply, markovOp_pow_delta_zero_eq_markovDist hπ hP hrev hP_up n k,
    piVec_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

end MarkovDistBridge

/-! ### Section 2: Uniform Chain Moments and Leading $q^{-1}$-Eigenvector -/

section UniformMomentsAndLeadVec

private lemma tvNorm_smul_weightedL2 {I : Type*} {π : I → ℝ} (hπ : ∀ i, 0 < π i)
    (c : ℂ) (μ : WeightedL2 hπ) : tvNorm (c • μ) = ‖c‖ * tvNorm μ := by
  rw [show (⇑(c • μ) : I → ℂ) = fun i ↦ c * μ i from funext (WeightedL2.smul_apply c μ)]
  exact tvNorm_smul c (⇑μ)

private lemma sqrt_inv_sub_one_lt_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sqrt (x⁻¹ - 1) < Real.sqrt (x⁻¹ ^ 2 - 1) := by
  have hinv : 1 < x⁻¹ := one_lt_inv₀ hx0 |>.mpr hx1
  exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)

/-- Strict upper bound `thetaM q m < 1` for `1 < q` and `-1 < m`. -/
theorem thetaM_lt_one {q m : ℝ} (hq : 1 < q) (hm : -1 < m) : thetaM q m < 1 := by
  have hsum := (summable_piUniform hq hm).sum_le_tsum (Finset.range 2)
    (fun k _ ↦ (piUniform_pos hq hm k).le)
  rw [Finset.sum_range_succ, Finset.sum_range_one, piUniform_zero, tsum_piUniform hq hm] at hsum
  linarith [piUniform_pos hq hm 1]

/-- The `k`-th `q`-power moment `∑' i : ℕ, piUniform q m i * q ^ (k * i)` of `piUniform q m`. -/
@[expose] def uniformMoment (q m : ℝ) (k : ℕ) : ℝ :=
  ∑' i : ℕ, piUniform q m i * q ^ (k * i)

theorem uniformMoment_def (q m : ℝ) (k : ℕ) :
    uniformMoment q m k = ∑' i : ℕ, piUniform q m i * q ^ (k * i) := rfl

/-- Summability of `i ↦ piUniform q m i * q ^ (k * i)` for `1 < q` and `-1 < m`. -/
theorem summable_piUniform_mul_pow {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    Summable fun i : ℕ ↦ piUniform q m i * q ^ (k * i) := by
  have hwc : Summable (⇑(uniformScaleVec hq hm k)) :=
    summable_of_weightedL2 (summable_piUniform hq hm) (uniformScaleVec hq hm k)
  refine Complex.summable_ofReal.mp (hwc.congr fun i ↦ ?_)
  rw [uniformScaleVec_apply, Complex.ofReal_mul, Complex.ofReal_pow]

theorem dotOne_uniformScaleVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (k : ℕ) :
    dotOne (piUniform_pos hq hm) (uniformScaleVec hq hm k) = (uniformMoment q m k : ℂ) := by
  rw [dotOne_def, uniformMoment_def,
    ← (Complex.hasSum_ofReal.mpr (summable_piUniform_mul_pow hq hm k).hasSum).tsum_eq]
  exact tsum_congr fun i ↦ by rw [uniformScaleVec_apply, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Zeroth moment `uniformMoment q m 0 = 1`. -/
theorem uniformMoment_zero {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    uniformMoment q m 0 = 1 := by
  simpa [uniformMoment_def] using tsum_piUniform hq hm

/-- First moment `uniformMoment q m 1 = 1 + q ^ (-m)`. -/
theorem uniformMoment_one {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    uniformMoment q m 1 = 1 + q ^ (-m) := by
  have hne : (q ^ (-1 : ℤ) : ℂ) ≠ 1 := by
    intro h
    have hre : q ^ (-1 : ℤ) = 1 := by exact_mod_cast h
    rw [zpow_neg_one] at hre
    linarith [inv_lt_one_of_one_lt₀ hq]
  have hdot := dotOne_eq_zero_of_mem_eigenspace_ne_one (piUniform_pos hq hm)
    (hasSum_piUniform hq hm) (transUniform_isMarkovMatrix hq hm)
    (transUniform_isReversible hq hm) hne (hasEigenvector_uniformEigenvector hq hm 1).1
  rw [uniformEigenvector_one, dotOne_add (hπ_sum := summable_piUniform hq hm),
    dotOne_smul, dotOne_uniformScaleVec hq hm 0, dotOne_uniformScaleVec hq hm 1,
    uniformMoment_zero hq hm, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_eq_zero] at hdot
  linarith

/-- Explicit formula `eigenCoeff q m 2 1 = -(1 + q ^ (-m)) * (q + 1)`. -/
theorem eigenCoeff_two_one {q : ℝ} (hq : 1 < q) (m : ℝ) :
    eigenCoeff q m 2 1 = -(1 + q ^ (-m)) * (q + 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrec := eigenCoeff_recurrence (m := m) hq 2 1 (by omega)
  rw [eigenCoeff_self, eigenCoeff_of_lt q m (by omega : 2 < 3)] at hrec
  have hr1 : q ^ (-(1 : ℕ) : ℝ) = q⁻¹ := by simp [Real.rpow_neg_one]
  have hr2 : q ^ (-(2 : ℕ) : ℝ) = (q ^ 2)⁻¹ := by
    rw [Nat.cast_ofNat, Real.rpow_neg hq0.le, Real.rpow_two]
  have hr12 : q ^ (-1 - ((1 : ℕ) : ℝ)) = (q ^ 2)⁻¹ := by
    rw [Nat.cast_one, show (-1 - (1 : ℝ)) = -(2 : ℝ) by ring, Real.rpow_neg hq0.le, Real.rpow_two]
  rw [hr1, hr2, hr12, mul_one, mul_zero, add_zero] at hrec
  have hden : q⁻¹ - (q ^ 2)⁻¹ ≠ 0 := by
    have hq1 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
    have hlt : (q ^ 2)⁻¹ < q⁻¹ := inv_strictAnti₀ (by positivity) (by nlinarith)
    linarith
  have hq_ne : q ≠ 0 := hq0.ne'
  field_simp [hden, hq_ne] at hrec
  apply mul_left_cancel₀ (sub_ne_zero.mpr hq.ne')
  linear_combination hrec

/-- Explicit formula `eigenCoeff q m 2 0 = q + (q + 1) * q ^ (-m) + q * q ^ (-2 * m)`. -/
theorem eigenCoeff_two_zero {q : ℝ} (hq : 1 < q) (m : ℝ) :
    eigenCoeff q m 2 0 = q + (q + 1) * q ^ (-m) + q * q ^ (-2 * m) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hrec := eigenCoeff_recurrence (m := m) hq 2 0 (Nat.zero_le 2)
  rw [eigenCoeff_two_one hq m, eigenCoeff_self, mul_one] at hrec
  have hr0 : q ^ (-(0 : ℕ) : ℝ) = 1 := by simp
  have hr2 : q ^ (-(2 : ℕ) : ℝ) = (q ^ 2)⁻¹ := by
    rw [Nat.cast_ofNat, Real.rpow_neg hq0.le, Real.rpow_two]
  have hr10 : q ^ (-1 - ((0 : ℕ) : ℝ)) = q⁻¹ := by simp [Real.rpow_neg_one]
  have hr2m : q ^ (-2 - ((0 : ℕ) : ℝ) - m) = (q ^ 2)⁻¹ * q ^ (-m) := by
    rw [Nat.cast_zero, sub_zero, show (-2 - m : ℝ) = -2 + -m by ring, Real.rpow_add hq0,
      Real.rpow_neg hq0.le, Real.rpow_two]
  have hr1p : q ^ (((0 : ℕ) : ℝ) + 1 - m) = q * q ^ (-m) := by
    rw [Nat.cast_zero, zero_add, show (1 - m : ℝ) = 1 + -m by ring, Real.rpow_add hq0,
      Real.rpow_one]
  have hr1m : q ^ (-1 - m) = q⁻¹ * q ^ (-m) := by
    rw [show (-1 - m : ℝ) = -1 + -m by ring, Real.rpow_add hq0, Real.rpow_neg_one]
  have hm2 : q ^ (-2 * m) = q ^ (-m) * q ^ (-m) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  rw [hr0, hr2, hr10, hr2m, hr1p, hr1m] at hrec
  rw [hm2]
  have hden : 1 - (q ^ 2)⁻¹ ≠ 0 := by
    have hq1 : 1 < q ^ 2 := one_lt_pow₀ hq two_ne_zero
    linarith [inv_lt_one_of_one_lt₀ hq1]
  have hq_ne : q ≠ 0 := hq0.ne'
  field_simp [hden, hq_ne] at hrec
  have hq2_ne : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq two_ne_zero).ne'
  apply mul_left_cancel₀ hq2_ne
  linear_combination hrec

/-- Second moment `uniformMoment q m 2 = 1 + (q + 1) * q ^ (-m) + q ^ (-2 * m)`. -/
theorem uniformMoment_two {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    uniformMoment q m 2 = 1 + (q + 1) * q ^ (-m) + q ^ (-2 * m) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hne : (q ^ (-2 : ℤ) : ℂ) ≠ 1 := by
    intro h
    have hre : q ^ (-2 : ℤ) = 1 := by exact_mod_cast h
    have hlt : q ^ (-2 : ℤ) < 1 := by
      rw [zpow_neg, zpow_two, ← sq]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq two_ne_zero)
    linarith
  have hdot := dotOne_eq_zero_of_mem_eigenspace_ne_one (piUniform_pos hq hm)
    (hasSum_piUniform hq hm) (transUniform_isMarkovMatrix hq hm)
    (transUniform_isReversible hq hm) hne (hasEigenvector_uniformEigenvector hq hm 2).1
  rw [uniformEigenvector_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    dotOne_add (hπ_sum := summable_piUniform hq hm),
    dotOne_add (hπ_sum := summable_piUniform hq hm),
    dotOne_smul, dotOne_smul, dotOne_smul,
    dotOne_uniformScaleVec hq hm 0, dotOne_uniformScaleVec hq hm 1,
    dotOne_uniformScaleVec hq hm 2,
    eigenCoeff_two_zero hq m, eigenCoeff_two_one hq m, eigenCoeff_self,
    uniformMoment_zero hq hm, uniformMoment_one hq hm] at hdot
  have hreal : (q + (q + 1) * q ^ (-m) + q * q ^ (-2 * m)) * 1 +
      (-(1 + q ^ (-m)) * (q + 1)) * (1 + q ^ (-m)) + 1 * uniformMoment q m 2 = 0 := by
    have hre := congrArg Complex.re hdot
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.zero_re] at hre
    exact hre
  have h2m : q ^ (-2 * m) = q ^ (-m) * q ^ (-m) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  rw [h2m] at hreal ⊢
  linarith

/-- Leading $q^{-1}$-eigenvector `ν = π_m - (1 + q^{-m})⁻¹ • (π_m ∘ q)` in
`WeightedL2 (piUniform_pos hq hm)`. -/
@[expose] def uniformLeadVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    WeightedL2 (piUniform_pos hq hm) :=
  uniformScaleVec hq hm 0 - (((1 + q ^ (-m))⁻¹ : ℝ) : ℂ) • uniformScaleVec hq hm 1

theorem uniformLeadVec_def {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    uniformLeadVec hq hm =
      uniformScaleVec hq hm 0 - (((1 + q ^ (-m))⁻¹ : ℝ) : ℂ) • uniformScaleVec hq hm 1 := rfl

@[simp, grind =]
theorem uniformLeadVec_apply {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i : ℕ) :
    uniformLeadVec hq hm i =
      ((piUniform q m i * (1 - (1 + q ^ (-m))⁻¹ * q ^ i) : ℝ) : ℂ) := by
  simp [uniformLeadVec_def, uniformScaleVec_apply]
  ring

theorem uniformLeadVec_re {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (i : ℕ) :
    (uniformLeadVec hq hm i).re = piUniform q m i * (1 - (1 + q ^ (-m))⁻¹ * q ^ i) := by
  rw [uniformLeadVec_apply, Complex.ofReal_re]

theorem uniformLeadVec_eq_smul_uniformEigenvector_one {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    uniformLeadVec hq hm = -(((1 + q ^ (-m))⁻¹ : ℝ) : ℂ) • uniformEigenvector hq hm 1 := by
  have hpos : 0 < 1 + q ^ (-m) := by positivity
  have h1 : -(((1 + q ^ (-m))⁻¹ : ℝ) : ℂ) * ((-(1 + q ^ (-m)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul]
    norm_cast
    field_simp [hpos.ne']
  rw [uniformLeadVec_def, uniformEigenvector_one, smul_add, smul_smul, h1, one_smul,
    sub_eq_add_neg, neg_smul]

/-- `uniformLeadVec hq hm` belongs to the `q⁻¹`-eigenspace of `uniformOp hq hm`. -/
theorem mem_eigenspace_uniformLeadVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    uniformLeadVec hq hm ∈
      eigenspace (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm)))
        (q ^ (-1 : ℤ) : ℂ) := by
  rw [uniformLeadVec_eq_smul_uniformEigenvector_one]
  exact Submodule.smul_mem _ _ (hasEigenvector_uniformEigenvector hq hm 1).1

theorem uniformLeadVec_ne_zero {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    uniformLeadVec hq hm ≠ 0 := by
  rw [uniformLeadVec_eq_smul_uniformEigenvector_one]
  have hpos : 0 < 1 + q ^ (-m) := by positivity
  exact smul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')))
    (uniformEigenvector_ne_zero hq hm 1)

/-- The `q⁻¹`-eigenspace of `uniformOp hq hm` is spanned by `uniformLeadVec hq hm`. -/
theorem eigenspace_uniformOp_q_inv_one_eq_span {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    eigenspace (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm)))
        (q ^ (-1 : ℤ) : ℂ) = ℂ ∙ uniformLeadVec hq hm := by
  refine le_antisymm (fun v hv ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_eigenspace_uniformLeadVec hq hm))
  rw [eigenspace_uniformOp_subsingleton_or_dim_one hq hm (q ^ (-1 : ℤ) : ℂ)
    (mem_eigenspace_iff.mp hv) (mem_eigenspace_iff.mp (mem_eigenspace_uniformLeadVec hq hm))
    (uniformLeadVec_ne_zero hq hm)]
  exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

/-- Exact squared norm `‖uniformLeadVec hq hm‖ ^ 2 = (q - 1) * q ^ m / (q ^ m + 1) ^ 2`. -/
theorem norm_sq_uniformLeadVec {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    ‖uniformLeadVec hq hm‖ ^ 2 = (q - 1) * q ^ m / (q ^ m + 1) ^ 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let c : ℝ := (1 + q ^ (-m))⁻¹
  have hs0 : Summable fun i : ℕ ↦ piUniform q m i * q ^ (0 * i) :=
    summable_piUniform_mul_pow hq hm 0
  have hs1 : Summable fun i : ℕ ↦ 2 * c * (piUniform q m i * q ^ (1 * i)) :=
    (summable_piUniform_mul_pow hq hm 1).mul_left (2 * c)
  have hs2 : Summable fun i : ℕ ↦ c ^ 2 * (piUniform q m i * q ^ (2 * i)) :=
    (summable_piUniform_mul_pow hq hm 2).mul_left (c ^ 2)
  have hterm : ∀ i : ℕ, ‖uniformLeadVec hq hm i‖ ^ 2 / piUniform q m i =
      piUniform q m i * q ^ (0 * i) - 2 * c * (piUniform q m i * q ^ (1 * i)) +
        c ^ 2 * (piUniform q m i * q ^ (2 * i)) := fun i ↦ by
    rw [uniformLeadVec_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, sq,
      mul_assoc, mul_div_cancel_left₀ _ (piUniform_ne_zero hq hm i)]
    have hq2i : q ^ (2 * i) = (q ^ i) ^ 2 := by rw [mul_comm, pow_mul]
    simp only [zero_mul, pow_zero, mul_one, one_mul]
    rw [hq2i]; dsimp [c]; ring
  rw [WeightedL2.norm_sq_eq_tsum, tsum_congr hterm, (hs0.sub hs1).tsum_add hs2,
    hs0.tsum_sub hs1, tsum_mul_left, tsum_mul_left, ← uniformMoment_def, ← uniformMoment_def,
    ← uniformMoment_def, uniformMoment_zero hq hm, uniformMoment_one hq hm,
    uniformMoment_two hq hm]
  have hqm : 0 < q ^ m := Real.rpow_pos_of_pos hq0 m
  have h1m : 0 < 1 + q ^ (-m) := by positivity
  have h2m : q ^ (-2 * m) = q ^ (-m) * q ^ (-m) := by
    rw [← Real.rpow_add hq0]; congr 1; ring
  rw [h2m, Real.rpow_neg hq0.le]
  dsimp [c]
  rw [Real.rpow_neg hq0.le] at h1m ⊢
  field_simp [hqm.ne', h1m.ne', (show q ^ m + 1 ≠ 0 by positivity)]
  ring

/-- Inner product `⟪uniformLeadVec hq hm, delta (piUniform_pos hq hm) 0⟫_ℂ = (q ^ m + 1)⁻¹`. -/
theorem inner_uniformLeadVec_delta_zero {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    ⟪uniformLeadVec hq hm, delta (piUniform_pos hq hm) 0⟫_ℂ = (((q ^ m + 1)⁻¹ : ℝ) : ℂ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [WeightedL2.inner_eq_tsum, tsum_eq_single 0]
  · simp only [delta_apply, ↓reduceIte, mul_one, uniformLeadVec_apply, Complex.conj_ofReal,
      pow_zero, mul_one]
    have hpi : (piUniform q m 0 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (piUniform_ne_zero hq hm 0)
    rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ hpi]
    congr 1
    have hqm : 0 < q ^ m := Real.rpow_pos_of_pos hq0 m
    have h1 : 0 < 1 + q ^ (-m) := by positivity
    rw [Real.rpow_neg hq0.le]
    field_simp [hqm.ne', h1.ne']
    ring
  · intro i hi; simp [hi]

/-- Exact orthogonal projection of `δ₀` onto the `q⁻¹`-eigenspace of `uniformOp hq hm`. -/
theorem proj_delta_zero_uniform {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    (eigenspace (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm)))
        (q ^ (-1 : ℤ) : ℂ)).starProjection (delta (piUniform_pos hq hm) 0) =
      (((q ^ m + 1) / ((q - 1) * q ^ m) : ℝ) : ℂ) • uniformLeadVec hq hm := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqm : 0 < q ^ m := Real.rpow_pos_of_pos hq0 m
  have hqp1 : 0 < q ^ m + 1 := by positivity
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  rw [starProjection_eigenspace_eq_smul_of_span (eigenspace_uniformOp_q_inv_one_eq_span hq hm),
    inner_uniformLeadVec_delta_zero, norm_sq_uniformLeadVec, ← Complex.ofReal_div]
  congr 2
  field_simp [hqp1.ne', hqm1.ne', hqm.ne']

theorem uniformLeadVec_zero_re {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    (uniformLeadVec hq hm 0).re = piUniform q m 0 / (q ^ m + 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqm : 0 < q ^ m := Real.rpow_pos_of_pos hq0 m
  have h1 : 0 < 1 + q ^ (-m) := by positivity
  rw [uniformLeadVec_re, pow_zero, mul_one, Real.rpow_neg hq0.le]
  rw [Real.rpow_neg hq0.le] at h1
  field_simp [hqm.ne', h1.ne']
  ring

theorem uniformLeadVec_succ_re_nonpos {q m : ℝ} {hq : 1 < q} {hm : -1 < m}
    (hq2 : 2 ≤ q) (hm0 : 0 ≤ m) (k : ℕ) :
    (uniformLeadVec hq hm (k + 1)).re ≤ 0 := by
  rw [uniformLeadVec_re]
  have h1m : 1 + q ^ (-m) ≤ 2 := by
    have hqnm : q ^ (-m) ≤ 1 := by
      rw [← Real.rpow_zero q]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
    linarith
  have hqk : 2 ≤ q ^ (k + 1) := hq2.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero k))
  have h1p : 0 < 1 + q ^ (-m) := by positivity
  have hfac : 1 - (1 + q ^ (-m))⁻¹ * q ^ (k + 1) ≤ 0 := by
    rw [sub_nonpos, inv_mul_eq_div, one_le_div h1p]
    exact h1m.trans hqk
  exact mul_nonpos_of_nonneg_of_nonpos (piUniform_pos hq hm (k + 1)).le hfac

/-- Exact modified total variation norm `tvNorm (uniformLeadVec hq hm) = 2 * π_m(0) / (q ^ m + 1)`
for `2 ≤ q` and `0 ≤ m`. -/
theorem tvNorm_uniformLeadVec {q m : ℝ} {hq : 1 < q} {hm : -1 < m}
    (hq2 : 2 ≤ q) (hm0 : 0 ≤ m) :
    tvNorm (uniformLeadVec hq hm) = 2 * piUniform q m 0 / (q ^ m + 1) := by
  have hne : (q ^ (-1 : ℤ) : ℂ) ≠ 1 := by
    intro h
    have hre : q ^ (-1 : ℤ) = 1 := by exact_mod_cast h
    rw [zpow_neg_one] at hre
    linarith [inv_lt_one_of_one_lt₀ hq]
  have hdot := dotOne_eq_zero_of_mem_eigenspace_ne_one (piUniform_pos hq hm)
    (hasSum_piUniform hq hm) (transUniform_isMarkovMatrix hq hm)
    (transUniform_isReversible hq hm) hne (mem_eigenspace_uniformLeadVec hq hm)
  have hsum_re : Summable fun i : ℕ ↦ (uniformLeadVec hq hm i).re :=
    Complex.reCLM.summable (summable_of_weightedL2 (summable_piUniform hq hm)
      (uniformLeadVec hq hm))
  have htsum_re_zero : ∑' i : ℕ, (uniformLeadVec hq hm i).re = 0 := by
    have h0 := congrArg Complex.reCLM hdot
    rw [dotOne_def, Complex.reCLM.map_tsum (summable_of_weightedL2 (summable_piUniform hq hm)
      (uniformLeadVec hq hm))] at h0
    simpa [Complex.reCLM_apply] using h0
  have htail_re : ∑' k : ℕ, (uniformLeadVec hq hm (k + 1)).re = -(uniformLeadVec hq hm 0).re := by
    linarith [hsum_re.tsum_eq_zero_add]
  have hnorm_eq : ∀ i : ℕ, ‖uniformLeadVec hq hm i‖ = |(uniformLeadVec hq hm i).re| := fun i ↦ by
    rw [uniformLeadVec_apply, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  have hsum_norm : Summable fun i : ℕ ↦ ‖uniformLeadVec hq hm i‖ :=
    summable_norm_of_weightedL2 (summable_piUniform hq hm) (uniformLeadVec hq hm)
  have h0nn : 0 ≤ (uniformLeadVec hq hm 0).re := by
    rw [uniformLeadVec_zero_re hq hm]
    exact div_nonneg (piUniform_pos hq hm 0).le (by positivity)
  rw [tvNorm_def, hsum_norm.tsum_eq_zero_add, hnorm_eq 0, abs_of_nonneg h0nn]
  have htail_norm : ∑' k : ℕ, ‖uniformLeadVec hq hm (k + 1)‖ =
      -∑' k : ℕ, (uniformLeadVec hq hm (k + 1)).re := by
    rw [← tsum_neg]
    exact tsum_congr fun k ↦ by
      rw [hnorm_eq (k + 1), abs_of_nonpos (uniformLeadVec_succ_re_nonpos hq2 hm0 k)]
  rw [htail_norm, htail_re, neg_neg, uniformLeadVec_zero_re hq hm]
  ring

/-- Exact modified total variation norm of the `q⁻¹`-component of `δ₀` for `2 ≤ q` and
`0 ≤ m`. -/
theorem tvNorm_proj_delta_zero_uniform {q m : ℝ} {hq : 1 < q} {hm : -1 < m}
    (hq2 : 2 ≤ q) (hm0 : 0 ≤ m) :
    tvNorm ((eigenspace (uniformOp hq hm : Module.End ℂ (WeightedL2 (piUniform_pos hq hm)))
        (q ^ (-1 : ℤ) : ℂ)).starProjection (delta (piUniform_pos hq hm) 0)) =
      2 * piUniform q m 0 / ((q - 1) * q ^ m) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqm : 0 < q ^ m := Real.rpow_pos_of_pos hq0 m
  have hqp1 : 0 < q ^ m + 1 := by positivity
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hcoeff : 0 ≤ (q ^ m + 1) / ((q - 1) * q ^ m) := by positivity
  rw [proj_delta_zero_uniform, tvNorm_smul_weightedL2, Complex.norm_real,
    Real.norm_of_nonneg hcoeff, tvNorm_uniformLeadVec hq2 hm0]
  field_simp [hqp1.ne', hqm1.ne', hqm.ne']

end UniformMomentsAndLeadVec

/-! ### Section 3: Second-Order Coordinate Estimate and Uniform Convergence -/

section UniformConvergence

/-- Algebraic simplification of the second-order coordinate coefficient at state `r : ℕ`. -/
theorem uniformLeadVec_proj_coeff_re {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (r : ℕ) :
    ((q ^ m + 1) / ((q - 1) * q ^ m)) * (uniformLeadVec hq hm r).re =
      piUniform q m r * (1 + q ^ (-m) - q ^ (r : ℤ)) / (q - 1) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqm : 0 < q ^ m := Real.rpow_pos_of_pos hq0 m
  have hqp1 : 0 < q ^ m + 1 := by positivity
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have h1m : 0 < 1 + q ^ (-m) := by positivity
  rw [uniformLeadVec_re, zpow_natCast, Real.rpow_neg hq0.le]
  rw [Real.rpow_neg hq0.le] at h1m
  field_simp [hqm.ne', hqp1.ne', hqm1.ne', h1m.ne']

theorem uniformLeadVec_proj_coeff_re_pow {q m : ℝ} (hq : 1 < q) (hm : -1 < m) (r : ℕ) :
    ((q ^ m + 1) / ((q - 1) * q ^ m)) * (uniformLeadVec hq hm r).re =
      piUniform q m r * (1 + q ^ (-m) - q ^ r) / (q - 1) := by
  simpa only [zpow_natCast] using uniformLeadVec_proj_coeff_re hq hm r

/-- Second-order spectral remainder bound in `tvNorm` for the uniform Markov chain starting from
`δ₀`, valid for all real `q > 1` and `m > -1`. -/
theorem tvNorm_uniformOp_pow_delta_zero_sub_approx_le {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    (n : ℕ) :
    let hπ := piUniform_pos hq hm
    let lead : WeightedL2 hπ :=
      (((q ^ m + 1) / ((q - 1) * q ^ m) : ℝ) : ℂ) • uniformLeadVec hq hm
    tvNorm ((uniformOp hq hm ^ n) (delta hπ 0) -
        (piVec hπ (summable_piUniform hq hm) + (q ^ (-(n : ℤ)) : ℂ) • lead)) ≤
      Real.sqrt ((piUniform q m 0)⁻¹ - 1) * q ^ (-2 * (n : ℤ)) := by
  intro hπ lead
  have hq0 : 0 < q := zero_lt_one.trans hq
  let s : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else q ^ (-1 : ℤ)
  have hs_inj : Function.Injective s := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [Fin.isValue, s] at hab
      rw [zpow_neg_one] at hab
      exact absurd hab (inv_lt_one_of_one_lt₀ hq).ne'
    · simp only [Fin.isValue, s] at hab
      rw [zpow_neg_one] at hab
      exact absurd hab.symm (inv_lt_one_of_one_lt₀ hq).ne'
    · rfl
  have hrlt2 : q ^ (-2 : ℤ) < 1 := by
    rw [zpow_neg, zpow_two, ← sq]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq two_ne_zero)
  have hpow2 : ∀ i : ℕ, (q ^ (-(i : ℤ))) ^ 2 = (q ^ (-2 : ℤ)) ^ i := fun i ↦ by
    rw [← zpow_natCast (q ^ (-(i : ℤ))) 2, ← zpow_mul, ← zpow_natCast (q ^ (-2 : ℤ)) i,
      ← zpow_mul]
    congr 1; ring
  have hhs : Summable fun i : ℕ ↦ (q ^ (-(i : ℤ))) ^ 2 :=
    (summable_geometric_of_lt_one (zpow_nonneg hq0.le (-2)) hrlt2).congr fun i ↦ (hpow2 i).symm
  have hbound : ∀ i : ℕ, q ^ (-(i : ℤ)) ∉ Set.range s → |q ^ (-(i : ℤ))| ≤ q ^ (-2 : ℤ) := by
    intro i hi
    have hi0 : i ≠ 0 := fun h ↦ hi ⟨0, by simp [s, h]⟩
    have hi1 : i ≠ 1 := fun h ↦ hi ⟨1, by simp [s, h]⟩
    rw [abs_of_nonneg (zpow_nonneg hq0.le _)]
    exact zpow_le_zpow_right₀ hq.le (by omega)
  have hspec := (tvNorm_pow_sub_sum_proj_le_of_hilbertBasis hπ (hasSum_piUniform hq hm)
    (transUniform_isMarkovMatrix hq hm) (transUniform_isReversible hq hm)
    (transUniform_isIrreducible hq hm) (uniformEigenbasis hq hm)
    (fun i ↦ by
      have hb := uniformOp_apply_uniformEigenbasis hq hm i
      rw [uniformOp_def, ← Complex.ofReal_zpow] at hb
      exact hb)
    hhs s hs_inj rfl (zpow_nonneg hq0.le (-2)) hbound (delta hπ 0) n).2.1
  have hp0 : (eigenspace (markovOp hπ (transUniform_isMarkovMatrix hq hm)
      (transUniform_isReversible hq hm) : Module.End ℂ (WeightedL2 hπ)) 1).starProjection
        (delta hπ 0) = piVec hπ (summable_piUniform hq hm) := by
    rw [proj_eigenspace_one_eq hπ (hasSum_piUniform hq hm) (transUniform_isMarkovMatrix hq hm)
      (transUniform_isReversible hq hm) (transUniform_isIrreducible hq hm),
      dotOne_delta, one_smul]
  have hp1 : (eigenspace (markovOp hπ (transUniform_isMarkovMatrix hq hm)
      (transUniform_isReversible hq hm) : Module.End ℂ (WeightedL2 hπ))
        ((q ^ (-1 : ℤ) : ℝ) : ℂ)).starProjection (delta hπ 0) = lead := by
    simpa only [uniformOp_def, Complex.ofReal_zpow] using proj_delta_zero_uniform hq hm
  have hsum_eq : ∑ j : Fin 2, (s j : ℂ) ^ n •
      (eigenspace (markovOp hπ (transUniform_isMarkovMatrix hq hm)
        (transUniform_isReversible hq hm) : Module.End ℂ (WeightedL2 hπ))
        (s j : ℂ)).starProjection (delta hπ 0) =
      piVec hπ (summable_piUniform hq hm) + (q ^ (-(n : ℤ)) : ℂ) • lead := by
    rw [Fin.sum_univ_two]
    simp only [s, ↓reduceIte, Fin.isValue, Fin.reduceEq, Complex.ofReal_one, one_pow, one_smul]
    rw [hp0, hp1, Complex.ofReal_zpow, ← zpow_natCast, ← zpow_mul, neg_one_mul,
      ← Complex.ofReal_zpow]
  have hsqrt_eq : Real.sqrt (‖delta hπ 0‖ ^ 2 - ‖dotOne hπ (delta hπ 0)‖ ^ 2) =
      Real.sqrt ((piUniform q m 0)⁻¹ - 1) := by
    rw [delta_norm_sq, dotOne_delta, norm_one, one_pow]
  have hr_pow : (q ^ (-2 : ℤ)) ^ n = q ^ (-2 * (n : ℤ)) := by
    rw [← zpow_natCast (q ^ (-2 : ℤ)) n, ← zpow_mul]
  rw [hsum_eq, hsqrt_eq, hr_pow, ← uniformOp_def] at hspec
  exact hspec

/-- Second-order coordinate estimate for `markovDist (transUniform q m) n r`, needed for $p$-adic
cokernel asymptotics (`1 < q`, `-1 < m`). -/
theorem abs_markovDist_transUniform_sub_approx_le {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    (n r : ℕ) :
    |markovDist (transUniform q m) n r -
        (piUniform q m r +
          ((q ^ m + 1) / ((q - 1) * q ^ m)) * (uniformLeadVec hq hm r).re * q ^ (-(n : ℤ)))| ≤
      Real.sqrt ((piUniform q m 0)⁻¹ - 1) * q ^ (-2 * (n : ℤ)) := by
  have hπ := piUniform_pos hq hm
  let lead : WeightedL2 (piUniform_pos hq hm) :=
    (((q ^ m + 1) / ((q - 1) * q ^ m) : ℝ) : ℂ) • uniformLeadVec hq hm
  let diff := (uniformOp hq hm ^ n) (delta hπ 0) -
    (piVec hπ (summable_piUniform hq hm) + (q ^ (-(n : ℤ)) : ℂ) • lead)
  have hpt := abs_apply_le_tvNorm (summable_norm_of_weightedL2 (summable_piUniform hq hm) diff) r
  have hcoord : ‖diff r‖ =
      |markovDist (transUniform q m) n r -
        (piUniform q m r +
          ((q ^ m + 1) / ((q - 1) * q ^ m)) * (uniformLeadVec hq hm r).re * q ^ (-(n : ℤ)))| := by
    have hlead_r : lead r =
        (((q ^ m + 1) / ((q - 1) * q ^ m) * (uniformLeadVec hq hm r).re : ℝ) : ℂ) := by
      rw [show lead = (((q ^ m + 1) / ((q - 1) * q ^ m) : ℝ) : ℂ) • uniformLeadVec hq hm
          from rfl,
        WeightedL2.smul_apply, uniformLeadVec_re, uniformLeadVec_apply, ← Complex.ofReal_mul]
    have hdiff_r : diff r =
        ((markovDist (transUniform q m) n r -
          (piUniform q m r +
            ((q ^ m + 1) / ((q - 1) * q ^ m)) * (uniformLeadVec hq hm r).re *
              q ^ (-(n : ℤ))) : ℝ) : ℂ) := by
      dsimp [diff]
      rw [WeightedL2.sub_apply, WeightedL2.add_apply, WeightedL2.smul_apply, hlead_r,
        uniformOp_def, markovOp_pow_delta_zero_eq_markovDist hπ (transUniform_isMarkovMatrix hq hm)
          (transUniform_isReversible hq hm) (fun i j ↦ transUniform_eq_zero_of_lt_succ q m) n r,
        piVec_apply, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← Complex.ofReal_sub]
      congr 1; ring
    rw [hdiff_r, Complex.norm_real, Real.norm_eq_abs]
  exact hcoord ▸ hpt.trans (tvNorm_uniformOp_pow_delta_zero_sub_approx_le hq hm n)

/-- Strict weakened-constant form of `abs_markovDist_transUniform_sub_approx_le` with bound
`Real.sqrt ((piUniform q m 0)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ))`. -/
theorem abs_markovDist_transUniform_sub_approx_lt {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    (n r : ℕ) :
    |markovDist (transUniform q m) n r -
        (piUniform q m r +
          ((q ^ m + 1) / ((q - 1) * q ^ m)) * (uniformLeadVec hq hm r).re * q ^ (-(n : ℤ)))| <
      Real.sqrt ((piUniform q m 0)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  have hlt := sqrt_inv_sub_one_lt_sq (piUniform_pos hq hm 0)
    (by rw [piUniform_zero]; exact thetaM_lt_one hq hm)
  have hqpow : 0 < q ^ (-2 * (n : ℤ)) := zpow_pos (zero_lt_one.trans hq) _
  exact (abs_markovDist_transUniform_sub_approx_le hq hm n r).trans_lt
    (mul_lt_mul_of_pos_right hlt hqpow)

/-- Explicit second-order coordinate bound with simplified linear coefficient
`piUniform q m r * (1 + q ^ (-m) - q ^ r) / (q - 1)`. -/
theorem abs_markovDist_transUniform_sub_main_le {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    (n r : ℕ) :
    |markovDist (transUniform q m) n r -
        (piUniform q m r +
          (piUniform q m r * (1 + q ^ (-m) - q ^ r) / (q - 1)) * q ^ (-(n : ℤ)))| ≤
      Real.sqrt ((piUniform q m 0)⁻¹ - 1) * q ^ (-2 * (n : ℤ)) := by
  simpa only [uniformLeadVec_proj_coeff_re_pow hq hm r] using
    abs_markovDist_transUniform_sub_approx_le hq hm n r

/-- Strict weakened-constant form of `abs_markovDist_transUniform_sub_main_le` with bound
`Real.sqrt ((piUniform q m 0)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ))`. -/
theorem abs_markovDist_transUniform_sub_main_lt {q m : ℝ} (hq : 1 < q) (hm : -1 < m)
    (n r : ℕ) :
    |markovDist (transUniform q m) n r -
        (piUniform q m r +
          (piUniform q m r * (1 + q ^ (-m) - q ^ r) / (q - 1)) * q ^ (-(n : ℤ)))| <
      Real.sqrt ((piUniform q m 0)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  simpa only [uniformLeadVec_proj_coeff_re_pow hq hm r] using
    abs_markovDist_transUniform_sub_approx_lt hq hm n r

/-- Quantitative first-order total variation asymptotic for `transUniform q m` with `2 ≤ q` and
`0 ≤ m`, with sharp implicit constant `Real.sqrt ((piUniform q m 0)⁻¹ - 1)`. -/
theorem uniform_tv_convergence {q m : ℝ} (hq : 2 ≤ q) (hm : 0 ≤ m) (n : ℕ) :
    |(∑' i : ℕ, |markovDist (transUniform q m) n i - piUniform q m i|) -
        (2 * piUniform q m 0 / ((q - 1) * q ^ m)) * q ^ (-(n : ℤ))| ≤
      Real.sqrt ((piUniform q m 0)⁻¹ - 1) * q ^ (-2 * (n : ℤ)) := by
  have hq1 : 1 < q := by linarith
  have hm1 : -1 < m := by linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hπ := piUniform_pos hq1 hm1
  have hrlt2 : q ^ (-2 : ℤ) < 1 := by
    rw [zpow_neg, zpow_two, ← sq]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq1 two_ne_zero)
  have hpow2 : ∀ i : ℕ, (q ^ (-(i : ℤ))) ^ 2 = (q ^ (-2 : ℤ)) ^ i := fun i ↦ by
    rw [← zpow_natCast (q ^ (-(i : ℤ))) 2, ← zpow_mul, ← zpow_natCast (q ^ (-2 : ℤ)) i,
      ← zpow_mul]
    congr 1; ring
  have hhs : Summable fun i : ℕ ↦ (q ^ (-(i : ℤ))) ^ 2 :=
    (summable_geometric_of_lt_one (zpow_nonneg hq0.le (-2)) hrlt2).congr fun i ↦ (hpow2 i).symm
  have h1 : q ^ (-1 : ℤ) ≠ 1 := by
    rw [zpow_neg_one]; exact (inv_lt_one_of_one_lt₀ hq1).ne
  have hbound : ∀ i : ℕ, q ^ (-(i : ℤ)) ≠ 1 → q ^ (-(i : ℤ)) ≠ q ^ (-1 : ℤ) →
      |q ^ (-(i : ℤ))| ≤ q ^ (-2 : ℤ) := by
    intro i hi0 hi1
    have hne0 : i ≠ 0 := fun h ↦ hi0 (by simp [h])
    have hne1 : i ≠ 1 := fun h ↦ hi1 (by simp [h])
    rw [abs_of_nonneg (zpow_nonneg hq0.le _)]
    exact zpow_le_zpow_right₀ hq1.le (by omega)
  have hspec := abs_tvNorm_pow_sub_pi_sub_proj_le_of_hilbertBasis hπ (hasSum_piUniform hq1 hm1)
    (transUniform_isMarkovMatrix hq1 hm1) (transUniform_isReversible hq1 hm1)
    (transUniform_isIrreducible hq1 hm1) (uniformEigenbasis hq1 hm1)
    (fun i ↦ by
      have hb := uniformOp_apply_uniformEigenbasis hq1 hm1 i
      rw [uniformOp_def, ← Complex.ofReal_zpow] at hb
      exact hb)
    hhs h1 (zpow_nonneg hq0.le (-2)) hbound (delta hπ 0) n
  dsimp only at hspec
  have hproj1 : tvNorm ((eigenspace (markovOp hπ (transUniform_isMarkovMatrix hq1 hm1)
      (transUniform_isReversible hq1 hm1) : Module.End ℂ (WeightedL2 hπ))
        ((q ^ (-1 : ℤ) : ℝ) : ℂ)).starProjection (delta hπ 0)) =
      2 * piUniform q m 0 / ((q - 1) * q ^ m) := by
    simpa only [uniformOp_def, Complex.ofReal_zpow] using
      tvNorm_proj_delta_zero_uniform (hq := hq1) (hm := hm1) hq hm
  rw [dotOne_delta, one_smul, tvNorm_markovOp_pow_delta_sub_piVec hπ (summable_piUniform hq1 hm1)
      (transUniform_isMarkovMatrix hq1 hm1) (transUniform_isReversible hq1 hm1)
      (fun i j ↦ transUniform_eq_zero_of_lt_succ q m),
    hproj1, abs_of_nonneg (zpow_nonneg hq0.le (-1)), delta_norm_sq, norm_one,
    one_pow, ← zpow_natCast (q ^ (-1 : ℤ)) n, ← zpow_mul, neg_one_mul,
    ← zpow_natCast (q ^ (-2 : ℤ)) n, ← zpow_mul] at hspec
  exact hspec

/-- Strict weakened-constant form of `uniform_tv_convergence` with bound
`Real.sqrt ((piUniform q m 0)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ))`. -/
theorem uniform_tv_convergence_lt {q m : ℝ} (hq : 2 ≤ q) (hm : 0 ≤ m) (n : ℕ) :
    |(∑' i : ℕ, |markovDist (transUniform q m) n i - piUniform q m i|) -
        (2 * piUniform q m 0 / ((q - 1) * q ^ m)) * q ^ (-(n : ℤ))| <
      Real.sqrt ((piUniform q m 0)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  have hq1 : 1 < q := by linarith
  have hm1 : -1 < m := by linarith
  have hlt := sqrt_inv_sub_one_lt_sq (piUniform_pos hq1 hm1 0)
    (by rw [piUniform_zero]; exact thetaM_lt_one hq1 hm1)
  have hqpow : 0 < q ^ (-2 * (n : ℤ)) := zpow_pos (zero_lt_one.trans hq1) _
  exact (uniform_tv_convergence hq hm n).trans_lt (mul_lt_mul_of_pos_right hlt hqpow)

/-- Sharp finite-field uniform corank total variation asymptotic (`≤ Real.sqrt (η_m / η_∞ - 1)`). -/
theorem cor_uniform_le (n m : ℕ) (F : Type*) [Field F] [Fintype F] :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' i : ℕ, |corankProb n m i F - piUniform q m i|) -
        (2 * (etaInf q / etaFin m q) / ((q - 1) * q ^ m)) * q ^ (-(n : ℤ))| ≤
      Real.sqrt (etaFin m q / etaInf q - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    exact_mod_cast (by have := Fintype.one_lt_card (α := F); omega : 2 ≤ Fintype.card F)
  have hq1 : 1 < q := by linarith
  have h := uniform_tv_convergence hq2 (Nat.cast_nonneg m) n
  dsimp only [q] at *
  simp_rw [← gerth_uniform_corank n m _ F] at h
  rwa [piUniform_zero, thetaM_natCast hq1 m, inv_div, Real.rpow_natCast] at h

/-- Finite-field uniform corank total variation asymptotic: the total
variation distance between the corank distribution of `n × (n + m)` matrices over `F` and
`piUniform q m` has leading term `(2 * (etaInf q / etaFin m q) / ((q - 1) * q ^ m)) * q ^ (-n)`
with error strictly bounded by `Real.sqrt ((etaFin m q / etaInf q) ^ 2 - 1) * q ^ (-2 * n)`. -/
theorem cor_uniform (n m : ℕ) (F : Type*) [Field F] [Fintype F] :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' i : ℕ, |corankProb n m i F - piUniform q m i|) -
        (2 * (etaInf q / etaFin m q) / ((q - 1) * q ^ m)) * q ^ (-(n : ℤ))| <
      Real.sqrt ((etaFin m q / etaInf q) ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    exact_mod_cast (by have := Fintype.one_lt_card (α := F); omega : 2 ≤ Fintype.card F)
  have hq1 : 1 < q := by linarith
  have h := uniform_tv_convergence_lt hq2 (Nat.cast_nonneg m) n
  dsimp only [q] at *
  simp_rw [← gerth_uniform_corank n m _ F] at h
  rwa [piUniform_zero, thetaM_natCast hq1 m, inv_div, Real.rpow_natCast] at h

end UniformConvergence

/-! ### Section 4: Proof-Norm Erratum Witness and Fulman--Goldstein Comparison -/

section ErratumAndComparison

/-- Counterexample refuting the proof-line equality `‖δ₀‖_π^2 - (δ₀ · 1)^2 = π_m(0)⁻² - 1`:
for every `1 < q` and `-1 < m`, `‖δ₀‖_π^2 - (δ₀ · 1)^2 = π_m(0)⁻¹ - 1`, which is strictly
smaller than `π_m(0)⁻¹ ^ 2 - 1`. -/
theorem cor_uniform_norm_sq_erratum_counterexample {q m : ℝ} (hq : 1 < q) (hm : -1 < m) :
    ‖delta (piUniform_pos hq hm) 0‖ ^ 2 -
        ‖dotOne (piUniform_pos hq hm) (delta (piUniform_pos hq hm) 0)‖ ^ 2 =
      (piUniform q m 0)⁻¹ - 1 ∧
    (piUniform q m 0)⁻¹ - 1 < (piUniform q m 0)⁻¹ ^ 2 - 1 ∧
    (piUniform q m 0)⁻¹ - 1 ≠ (piUniform q m 0)⁻¹ ^ 2 - 1 := by
  have hnorm : ‖delta (piUniform_pos hq hm) 0‖ ^ 2 -
      ‖dotOne (piUniform_pos hq hm) (delta (piUniform_pos hq hm) 0)‖ ^ 2 =
      (piUniform q m 0)⁻¹ - 1 := by
    rw [delta_norm_sq, dotOne_delta, norm_one, one_pow]
  have hinv : 1 < (piUniform q m 0)⁻¹ :=
    one_lt_inv₀ (piUniform_pos hq hm 0) |>.mpr (by rw [piUniform_zero]; exact thetaM_lt_one hq hm)
  have hlt : (piUniform q m 0)⁻¹ - 1 < (piUniform q m 0)⁻¹ ^ 2 - 1 := by nlinarith
  exact ⟨hnorm, hlt, hlt.ne⟩

/-- Improvement over Fulman--Goldstein: for all `2 ≤ q` and
`m : ℕ`, the leading coefficient `2 * (etaInf q / etaFin m q) / ((q - 1) * q ^ m)` satisfies
`(4 * q ^ (m + 1))⁻¹ < 2 * (etaInf q / etaFin m q) / ((q - 1) * q ^ m) < 6 / q ^ (m + 1)`. -/
theorem compare_to_FG15 {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    (4 * q ^ (m + 1))⁻¹ < 2 * (etaInf q / etaFin m q) / ((q - 1) * q ^ m) ∧
      2 * (etaInf q / etaFin m q) / ((q - 1) * q ^ m) < 6 / q ^ (m + 1) := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hqm : 0 < q ^ m := pow_pos hq0 m
  have hqm1 : 0 < q ^ (m + 1) := pow_pos hq0 (m + 1)
  have hden : 0 < (q - 1) * q ^ m := mul_pos (sub_pos.mpr hq1) hqm
  have heta_inf : (1 / 4 : ℝ) < etaInf q :=
    etaInf_two_gt_quarter.trans_le (etaInf_le_etaInf_of_le one_lt_two hq)
  have heta_fin_pos : 0 < etaFin m q := etaFin_pos hq1 m
  have heta_fin_le : etaFin m q ≤ 1 := etaFin_le_one hq1 m
  have heta_lt : etaInf q < etaFin m q := etaInf_lt_etaFin hq1 m
  have hlow1 : (4 * q ^ (m + 1))⁻¹ < 2 * etaInf q / ((q - 1) * q ^ m) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hden, pow_succ']
    have hcoeff : q - 1 < 8 * etaInf q * q := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hcoeff hqm
    linarith
  have hlow2 : 2 * etaInf q / ((q - 1) * q ^ m) ≤
      2 * (etaInf q / etaFin m q) / ((q - 1) * q ^ m) := by
    have hdiv : etaInf q ≤ etaInf q / etaFin m q :=
      le_div_self (etaInf_pos hq1).le heta_fin_pos heta_fin_le
    gcongr
  have hup1 : 2 * (etaInf q / etaFin m q) / ((q - 1) * q ^ m) < 2 / ((q - 1) * q ^ m) := by
    have hdiv : etaInf q / etaFin m q < 1 := (div_lt_one heta_fin_pos).mpr heta_lt
    have h2 : 2 * (etaInf q / etaFin m q) < 2 := by linarith
    exact div_lt_div_of_pos_right h2 hden
  have hup2 : 2 / ((q - 1) * q ^ m) < 6 / q ^ (m + 1) := by
    rw [div_lt_div_iff₀ hden hqm1, pow_succ']
    have hcoeff : 2 * q < 6 * (q - 1) := by linarith
    have hmul := mul_lt_mul_of_pos_right hcoeff hqm
    linarith
  exact ⟨hlow1.trans_le hlow2, hup1.trans hup2⟩

end ErratumAndComparison

/-! ### Section 5: Skew Centrosymmetric Asymptotics -/

section SkewCentrosymAsymptotics

private lemma summable_corankProb_sub_piUniform (n m : ℕ) (F : Type*) [Field F] [Fintype F] :
    Summable fun k : ℕ ↦ |corankProb n m k F - piUniform (Fintype.card F) m k| := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hm1 : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  let hπ := piUniform_pos hq1 hm1
  have hnorm := summable_norm_of_weightedL2 (summable_piUniform hq1 hm1)
    ((uniformOp hq1 hm1 ^ n) (delta hπ 0) - piVec hπ (summable_piUniform hq1 hm1))
  refine hnorm.congr fun k ↦ ?_
  rw [WeightedL2.sub_apply, uniformOp_def, markovOp_pow_delta_zero_eq_markovDist hπ
      (transUniform_isMarkovMatrix hq1 hm1) (transUniform_isReversible hq1 hm1)
      (fun i j ↦ transUniform_eq_zero_of_lt_succ _ _) n k,
    piVec_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← gerth_uniform_corank n m k F]

/-- Over a finite field `F` of odd cardinality, the full total variation distance for
`2n × 2n` skew centrosymmetric matrices equals the `k`-indexed uniform `n × n` total
variation sum. -/
theorem tsum_skewCentrosymCorankProb_even_sub_eq (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    (∑' r : ℕ, |skewCentrosymCorankProb (2 * n) r F -
        (if Even r then piUniform (Fintype.card F) 0 (r / 2) else 0)|) =
      ∑' k : ℕ, |skewCentrosymCorankProb (2 * n) (2 * k) F -
        piUniform (Fintype.card F) 0 k| := by
  let f : ℕ → ℝ := fun r ↦
    |skewCentrosymCorankProb (2 * n) r F -
      (if Even r then piUniform (Fintype.card F) 0 (r / 2) else 0)|
  have hf_odd : ∀ r : ℕ, r ∉ Set.range (fun k : ℕ ↦ 2 * k) → f r = 0 := by
    intro r hr
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
    · exact (hr ⟨k, rfl⟩).elim
    · have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
      simp [f, hnot, prob_corank_skewCentrosym_even_of_odd n k F hq]
  have hcomp : f ∘ (fun k : ℕ ↦ 2 * k) =
      fun k ↦ |skewCentrosymCorankProb (2 * n) (2 * k) F - piUniform (Fintype.card F) 0 k| := by
    ext k
    simp [f, Nat.mul_div_right k two_pos]
  have hs : Summable (f ∘ fun k : ℕ ↦ 2 * k) := by
    rw [hcomp]
    exact (summable_corankProb_sub_piUniform n 0 F).congr fun k ↦ by
      rw [prob_corank_skewCentrosym_even n k F hq, Nat.cast_zero]
  have hhas : HasSum f (∑' k : ℕ, (f ∘ fun k : ℕ ↦ 2 * k) k) :=
    (Function.Injective.hasSum_iff (g := fun k : ℕ ↦ 2 * k) (fun _ _ h ↦ by dsimp at h; omega)
      hf_odd).mp hs.hasSum
  rw [hhas.tsum_eq, hcomp]

/-- Over a finite field `F` of odd cardinality, the full total variation distance for
`(2n + 1) × (2n + 1)` skew centrosymmetric matrices equals the `k`-indexed uniform
`n × (n + 1)` total variation sum. -/
theorem tsum_skewCentrosymCorankProb_odd_sub_eq (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    (∑' r : ℕ, |skewCentrosymCorankProb (2 * n + 1) r F -
        (if Odd r then piUniform (Fintype.card F) 1 (r / 2) else 0)|) =
      ∑' k : ℕ, |skewCentrosymCorankProb (2 * n + 1) (2 * k + 1) F -
        piUniform (Fintype.card F) 1 k| := by
  let f : ℕ → ℝ := fun r ↦
    |skewCentrosymCorankProb (2 * n + 1) r F -
      (if Odd r then piUniform (Fintype.card F) 1 (r / 2) else 0)|
  have hf_even : ∀ r : ℕ, r ∉ Set.range (fun k : ℕ ↦ 2 * k + 1) → f r = 0 := by
    intro r hr
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
    · have hnot : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr (even_two_mul k)
      simp [f, hnot, prob_corank_skewCentrosym_odd_of_even n k F hq]
    · exact (hr ⟨k, rfl⟩).elim
  have hcomp : f ∘ (fun k : ℕ ↦ 2 * k + 1) =
      fun k ↦ |skewCentrosymCorankProb (2 * n + 1) (2 * k + 1) F -
        piUniform (Fintype.card F) 1 k| := by
    ext k
    simp [f, odd_two_mul_add_one k, show (2 * k + 1) / 2 = k by omega]
  have hs : Summable (f ∘ fun k : ℕ ↦ 2 * k + 1) := by
    rw [hcomp]
    exact (summable_corankProb_sub_piUniform n 1 F).congr fun k ↦ by
      rw [prob_corank_skewCentrosym_odd n k F hq, Nat.cast_one]
  have hhas : HasSum f (∑' k : ℕ, (f ∘ fun k : ℕ ↦ 2 * k + 1) k) :=
    (Function.Injective.hasSum_iff (g := fun k : ℕ ↦ 2 * k + 1)
      (fun _ _ h ↦ by dsimp at h; omega) hf_even).mp hs.hasSum
  rw [hhas.tsum_eq, hcomp]

/-- Even-size skew centrosymmetric corank asymptotic (indexed by half-corank `k : ℕ`):
for odd `q = Fintype.card F`, the `k`-sum reduces to `cor_uniform` at `m = 0` with leading
term `(2 * etaInf q / (q - 1)) * q ^ (-n)` and sharp bound `Real.sqrt ((etaInf q)⁻¹ - 1)`. -/
theorem skewCentrosym_even_tv_asymptotic_le (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' k : ℕ, |skewCentrosymCorankProb (2 * n) (2 * k) F - piUniform q 0 k|) -
        (2 * etaInf q / (q - 1)) * q ^ (-(n : ℤ))| ≤
      Real.sqrt ((etaInf q)⁻¹ - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q
  have hcor := cor_uniform_le n 0 F
  dsimp only at hcor
  simp_rw [Nat.cast_zero, etaFin_zero, div_one, pow_zero, mul_one, one_div] at hcor
  rwa [show (∑' k : ℕ, |skewCentrosymCorankProb (2 * n) (2 * k) F - piUniform q 0 k|) =
      ∑' k : ℕ, |corankProb n 0 k F - piUniform q 0 k| from
    tsum_congr fun k ↦ by rw [prob_corank_skewCentrosym_even n k F hq]]

/-- Even-size skew centrosymmetric corank asymptotic (indexed by half-corank `k : ℕ`):
for odd `q = Fintype.card F`, the `k`-sum has leading term `(2 * etaInf q / (q - 1)) * q ^ (-n)`
and error strictly bounded by `Real.sqrt ((etaInf q)⁻¹ ^ 2 - 1) * q ^ (-2 * n)`. -/
theorem skewCentrosym_even_tv_asymptotic (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' k : ℕ, |skewCentrosymCorankProb (2 * n) (2 * k) F - piUniform q 0 k|) -
        (2 * etaInf q / (q - 1)) * q ^ (-(n : ℤ))| <
      Real.sqrt ((etaInf q)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q
  have hcor := cor_uniform n 0 F
  dsimp only at hcor
  simp_rw [Nat.cast_zero, etaFin_zero, div_one, pow_zero, mul_one, one_div] at hcor
  rwa [show (∑' k : ℕ, |skewCentrosymCorankProb (2 * n) (2 * k) F - piUniform q 0 k|) =
      ∑' k : ℕ, |corankProb n 0 k F - piUniform q 0 k| from
    tsum_congr fun k ↦ by rw [prob_corank_skewCentrosym_even n k F hq]]

/-- Full `ℕ`-indexed total variation asymptotic for `2n × 2n` skew centrosymmetric matrices over
a finite field `F` of odd cardinality. -/
theorem skewCentrosym_even_full_tv_asymptotic (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' r : ℕ, |skewCentrosymCorankProb (2 * n) r F -
        (if Even r then piUniform q 0 (r / 2) else 0)|) -
        (2 * etaInf q / (q - 1)) * q ^ (-(n : ℤ))| <
      Real.sqrt ((etaInf q)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q
  rw [tsum_skewCentrosymCorankProb_even_sub_eq n F hq]
  exact skewCentrosym_even_tv_asymptotic n F hq

/-- Odd-size skew centrosymmetric corank asymptotic (indexed by `(r - 1) / 2 = k`):
for odd `q = Fintype.card F`, the `k`-sum reduces to `cor_uniform` at `m = 1` with leading
term `(2 * etaInf q / (q - 1) ^ 2) * q ^ (-n)` and sharp bound
`Real.sqrt ((1 - q⁻¹) / etaInf q - 1)`. -/
theorem skewCentrosym_odd_tv_asymptotic_le (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' k : ℕ, |skewCentrosymCorankProb (2 * n + 1) (2 * k + 1) F - piUniform q 1 k|) -
        (2 * etaInf q / (q - 1) ^ 2) * q ^ (-(n : ℤ))| ≤
      Real.sqrt ((1 - q⁻¹) / etaInf q - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q
  have hq1 : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hqm1 : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
  have h1q : 1 - q⁻¹ ≠ 0 := by rw [← etaFin_one]; exact etaFin_ne_zero hq1 1
  have hcor := cor_uniform_le n 1 F
  dsimp only at hcor
  rw [etaFin_one, pow_one, show 2 * (etaInf q / (1 - q⁻¹)) / ((q - 1) * q) =
      2 * etaInf q / (q - 1) ^ 2 by field_simp [hq0, hqm1, h1q]] at hcor
  simp_rw [Nat.cast_one] at hcor
  rwa [show (∑' k : ℕ, |skewCentrosymCorankProb (2 * n + 1) (2 * k + 1) F -
      piUniform q 1 k|) = ∑' k : ℕ, |corankProb n 1 k F - piUniform q 1 k| from
    tsum_congr fun k ↦ by rw [prob_corank_skewCentrosym_odd n k F hq]]

/-- Odd-size skew centrosymmetric corank asymptotic (indexed by `(r - 1) / 2 = k`):
for odd `q = Fintype.card F`, the `k`-sum has leading term `(2 * etaInf q / (q - 1) ^ 2) * q ^ (-n)`
and error strictly bounded by `Real.sqrt (((1 - q⁻¹) / etaInf q) ^ 2 - 1) * q ^ (-2 * n)`. -/
theorem skewCentrosym_odd_tv_asymptotic (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' k : ℕ, |skewCentrosymCorankProb (2 * n + 1) (2 * k + 1) F - piUniform q 1 k|) -
        (2 * etaInf q / (q - 1) ^ 2) * q ^ (-(n : ℤ))| <
      Real.sqrt (((1 - q⁻¹) / etaInf q) ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q
  have hq1 : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hqm1 : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
  have h1q : 1 - q⁻¹ ≠ 0 := by rw [← etaFin_one]; exact etaFin_ne_zero hq1 1
  have hcor := cor_uniform n 1 F
  dsimp only at hcor
  rw [etaFin_one, pow_one, show 2 * (etaInf q / (1 - q⁻¹)) / ((q - 1) * q) =
      2 * etaInf q / (q - 1) ^ 2 by field_simp [hq0, hqm1, h1q]] at hcor
  simp_rw [Nat.cast_one] at hcor
  rwa [show (∑' k : ℕ, |skewCentrosymCorankProb (2 * n + 1) (2 * k + 1) F -
      piUniform q 1 k|) = ∑' k : ℕ, |corankProb n 1 k F - piUniform q 1 k| from
    tsum_congr fun k ↦ by rw [prob_corank_skewCentrosym_odd n k F hq]]

/-- Full `ℕ`-indexed total variation asymptotic for `(2n + 1) × (2n + 1)` skew centrosymmetric
matrices over a finite field `F` of odd cardinality. -/
theorem skewCentrosym_odd_full_tv_asymptotic (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) :
    let q : ℝ := (Fintype.card F : ℝ)
    |(∑' r : ℕ, |skewCentrosymCorankProb (2 * n + 1) r F -
        (if Odd r then piUniform q 1 (r / 2) else 0)|) -
        (2 * etaInf q / (q - 1) ^ 2) * q ^ (-(n : ℤ))| <
      Real.sqrt (((1 - q⁻¹) / etaInf q) ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q
  rw [tsum_skewCentrosymCorankProb_odd_sub_eq n F hq]
  exact skewCentrosym_odd_tv_asymptotic n F hq

end SkewCentrosymAsymptotics

end

end Papers.arxiv_2308_02232
