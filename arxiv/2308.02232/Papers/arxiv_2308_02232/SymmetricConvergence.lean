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

public import Papers.arxiv_2308_02232.QSeriesHelpers
public import Papers.arxiv_2308_02232.SpecialCorank
public import Papers.arxiv_2308_02232.SpectralMarkov
public import Papers.arxiv_2308_02232.SymmetricChain
public import Papers.arxiv_2308_02232.UniformAsymptotics
public import Papers.arxiv_2308_02232.WeightedL2

/-!
# Symmetric Random Matrix Corank Moments and Convergence Rate

This module formalizes the moments, leading eigenvectors, spectral projections, parity-dependent
total variation convergence rate, and parity-split remark for the symmetric random matrix Markov
chain `transSym` from Section 4.3 of Xu and Zhu (*Error term in the Cohen-Lenstra heuristic via
random matrix approach*, `arXiv:2308.02232`) under standard Lean axioms.

## Main declarations

* **Moments of `piSym`**: `symMoment`, `symMoment_def`, `summable_piSym_mul_pow`,
  `dotOne_symScaleVecPos`, `symMoment_zero`, `symMoment_one`, `symEigenCoeffPos_two_one`,
  `symEigenCoeffPos_two_zero`, `symMoment_two`.
* **Leading eigenvectors and projections of `delta hπ 0`**: `symLeadVecPos`, `symLeadVecNeg`,
  `mem_eigenspace_symLeadVecPos`, `mem_eigenspace_symLeadVecNeg`, `norm_sq_symLeadVecPos`,
  `norm_sq_symLeadVecNeg`, `inner_symLeadVecPos_delta_zero`, `inner_symLeadVecNeg_delta_zero`,
  `proj_delta_zero_sym_pos`, `proj_delta_zero_sym_neg`, `tvNorm_proj_delta_zero_sym_pair`.
* **Convergence rate & parity split**: `sym_tv_convergence_le`, `sym_tv_convergence_lt`,
  `cor_sym_converg`, `explain_FG15_parity_split`.

## Source correspondence

* `Error_term.tex` Section 4.3 (lines 1011--1061):
  `\label{cor:sym_converg}` (lines 1011--1057) and `\label{rmk:explainFG15}` (lines 1059--1061).
-/

public section

namespace Papers.arxiv_2308_02232

open Module.End
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

/-! ### Moments, Leading Eigenvectors, Projections, and `cor:sym_converg` -/

section SymConvergence

private lemma sqrt_inv_sub_one_lt_sq_sym {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.sqrt (x⁻¹ - 1) < Real.sqrt (x⁻¹ ^ 2 - 1) := by
  have hinv : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx1
  exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith)

/-- The `k`-th `q`-power moment `∑' i : ℕ, piSym q i * q ^ (k * i)` of `piSym q`. -/
def symMoment (q : ℝ) (k : ℕ) : ℝ := ∑' i : ℕ, piSym q i * q ^ (k * i)

theorem symMoment_def (q : ℝ) (k : ℕ) :
    symMoment q k = ∑' i : ℕ, piSym q i * q ^ (k * i) := by unfold symMoment; rfl

theorem summable_piSym_mul_pow {q : ℝ} (hq : 1 < q) (k : ℕ) :
    Summable fun i : ℕ ↦ piSym q i * q ^ (k * i) := by
  refine Complex.summable_ofReal.mp ((summable_of_weightedL2 (summable_piSym hq)
    (symScaleVecPos hq k)).congr fun i ↦ ?_)
  rw [symScaleVecPos_apply, Complex.ofReal_mul, Complex.ofReal_pow]

theorem dotOne_symScaleVecPos {q : ℝ} (hq : 1 < q) (k : ℕ) :
    dotOne (piSym_pos hq) (symScaleVecPos hq k) = (symMoment q k : ℂ) := by
  rw [dotOne_def, symMoment_def,
    ← (Complex.hasSum_ofReal.mpr (summable_piSym_mul_pow hq k).hasSum).tsum_eq]
  exact tsum_congr fun i ↦ by rw [symScaleVecPos_apply, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Zeroth moment `symMoment q 0 = 1`. -/
theorem symMoment_zero {q : ℝ} (hq : 1 < q) : symMoment q 0 = 1 := by
  simpa [symMoment_def] using tsum_piSym hq

private lemma symOp_zpow_neg_ne_one {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) :
    (q ^ (-(k : ℤ)) : ℂ) ≠ 1 := fun h ↦ by
  have hre : q ^ (-(k : ℤ)) = 1 := by exact_mod_cast h
  rw [zpow_neg, zpow_natCast] at hre
  linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (Nat.ne_zero_of_lt hk))]

/-- First moment `symMoment q 1 = 2`. -/
theorem symMoment_one {q : ℝ} (hq : 1 < q) : symMoment q 1 = 2 := by
  have hv := (hasEigenvector_symEigenvectorPos hq 1).1
  rw [symOp_def] at hv
  have hdot := dotOne_eq_zero_of_mem_eigenspace_ne_one (piSym_pos hq) (hasSum_piSym hq)
    (transSym_isMarkovMatrix hq) (transSym_isReversible hq) (symOp_zpow_neg_ne_one hq le_rfl) hv
  rw [symEigenvectorPos_one, dotOne_add (hπ_sum := summable_piSym hq), dotOne_smul,
    dotOne_symScaleVecPos hq 0, dotOne_symScaleVecPos hq 1, symMoment_zero hq] at hdot
  have hre := congrArg Complex.re hdot; norm_num at hre; linarith

theorem symEigenCoeffPos_two_one {q : ℝ} (hq : 1 < q) : symEigenCoeffPos q 2 1 = -(q + 1) ^ 2 := by
  have hrec := symEigenCoeffPos_recurrence hq 2 1 (by omega)
  rw [symEigenCoeffPos_self, mul_one, symStepPos_def] at hrec
  simp only [Nat.cast_one, Nat.cast_ofNat] at hrec
  rw [show q ^ (-(1 : ℤ)) = q⁻¹ from zpow_neg_one q,
    show q ^ (-(2 : ℤ)) = (q ^ 2)⁻¹ from by rw [zpow_neg, zpow_two, ← sq],
    show q ^ (-((1 + 1 : ℕ) : ℤ)) = (q ^ 2)⁻¹ from by rw [zpow_neg, zpow_natCast],
    show q ^ (1 + 1) = q ^ 2 from rfl] at hrec
  field_simp [(zero_lt_one.trans hq).ne'] at hrec
  apply mul_left_cancel₀ (sub_ne_zero.mpr hq.ne'); linear_combination hrec

theorem symEigenCoeffPos_two_zero {q : ℝ} (hq : 1 < q) :
    symEigenCoeffPos q 2 0 = 2 * q * (q + 1) := by
  have hrec := symEigenCoeffPos_recurrence hq 2 0 (by omega)
  rw [symEigenCoeffPos_two_one hq, symStepPos_def, Nat.cast_one, zpow_neg_one, pow_one,
    inv_mul_cancel₀ (zero_lt_one.trans hq).ne'] at hrec
  simp only [Nat.cast_zero, neg_zero, zpow_zero, Nat.cast_ofNat, zpow_neg, zpow_two] at hrec
  field_simp [(zero_lt_one.trans hq).ne'] at hrec
  apply mul_left_cancel₀ (sub_ne_zero.mpr (one_lt_pow₀ hq two_ne_zero).ne'); linear_combination hrec

/-- Second moment `symMoment q 2 = 2 + 2 * q`. -/
theorem symMoment_two {q : ℝ} (hq : 1 < q) : symMoment q 2 = 2 + 2 * q := by
  have hv := (hasEigenvector_symEigenvectorPos hq 2).1
  rw [symOp_def] at hv
  have hdot := dotOne_eq_zero_of_mem_eigenspace_ne_one (piSym_pos hq) (hasSum_piSym hq)
    (transSym_isMarkovMatrix hq) (transSym_isReversible hq) (symOp_zpow_neg_ne_one hq (by omega)) hv
  rw [symEigenvectorPos_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    dotOne_add (hπ_sum := summable_piSym hq), dotOne_add (hπ_sum := summable_piSym hq),
    dotOne_smul, dotOne_smul, dotOne_smul, dotOne_symScaleVecPos hq 0, dotOne_symScaleVecPos hq 1,
    dotOne_symScaleVecPos hq 2, symEigenCoeffPos_two_zero hq, symEigenCoeffPos_two_one hq,
    symEigenCoeffPos_self, symMoment_zero hq, symMoment_one hq] at hdot
  have hre := congrArg Complex.re hdot
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.zero_re] at hre
  linarith

/-- Leading `q⁻¹`-eigenvector `ν_+ = π_sym - (1/2) • (π_sym ∘ q)` in
`WeightedL2 (piSym_pos hq)`. -/
def symLeadVecPos {q : ℝ} (hq : 1 < q) : WeightedL2 (piSym_pos hq) :=
  symScaleVecPos hq 0 - ((1 / 2 : ℝ) : ℂ) • symScaleVecPos hq 1

theorem symLeadVecPos_def {q : ℝ} (hq : 1 < q) :
    symLeadVecPos hq = symScaleVecPos hq 0 - ((1 / 2 : ℝ) : ℂ) • symScaleVecPos hq 1 := by
  unfold symLeadVecPos; rfl

@[simp, grind =]
theorem symLeadVecPos_apply {q : ℝ} (hq : 1 < q) (i : ℕ) :
    symLeadVecPos hq i = ((piSym q i * (1 - (1 / 2 : ℝ) * q ^ i) : ℝ) : ℂ) := by
  simp [symLeadVecPos_def, symScaleVecPos_apply]; ring

/-- Leading `-q⁻¹`-eigenvector `ν_- = π_sym ∘ (-q)` in `WeightedL2 (piSym_pos hq)`. -/
def symLeadVecNeg {q : ℝ} (hq : 1 < q) : WeightedL2 (piSym_pos hq) := symScaleVecNeg hq 1

theorem symLeadVecNeg_def {q : ℝ} (hq : 1 < q) : symLeadVecNeg hq = symScaleVecNeg hq 1 := by
  unfold symLeadVecNeg; rfl

@[simp, grind =]
theorem symLeadVecNeg_apply {q : ℝ} (hq : 1 < q) (i : ℕ) :
    symLeadVecNeg hq i = ((piSym q i * (-1 : ℝ) ^ i * q ^ i : ℝ) : ℂ) := by
  simp [symLeadVecNeg_def, symScaleVecNeg_apply]; ring

theorem symLeadVecPos_eq_smul_eigenvector {q : ℝ} (hq : 1 < q) :
    symLeadVecPos hq = ((-1 / 2 : ℝ) : ℂ) • symEigenvectorPos hq 1 := by
  rw [symLeadVecPos_def, symEigenvectorPos_one, smul_add, smul_smul]; norm_num [sub_eq_add_neg]

theorem mem_eigenspace_symLeadVecPos {q : ℝ} (hq : 1 < q) :
    symLeadVecPos hq ∈
      eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq))) (q ^ (-1 : ℤ) : ℂ) := by
  rw [symLeadVecPos_eq_smul_eigenvector]
  exact Submodule.smul_mem _ _ (hasEigenvector_symEigenvectorPos hq 1).1

theorem mem_eigenspace_symLeadVecNeg {q : ℝ} (hq : 1 < q) :
    symLeadVecNeg hq ∈
      eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq)))
        (-(q ^ (-1 : ℤ) : ℂ)) := by
  rw [symLeadVecNeg_def, ← symEigenvectorNeg_one hq]
  exact (hasEigenvector_symEigenvectorNeg hq le_rfl).1

/-- Squared norm `‖ν_+‖^2 = (q - 1) / 2`. -/
theorem norm_sq_symLeadVecPos {q : ℝ} (hq : 1 < q) : ‖symLeadVecPos hq‖ ^ 2 = (q - 1) / 2 := by
  have hs0 := summable_piSym_mul_pow hq 0; have hs1 := summable_piSym_mul_pow hq 1
  have hs2 := (summable_piSym_mul_pow hq 2).mul_left (1 / 4 : ℝ)
  have hterm : ∀ i : ℕ, ‖symLeadVecPos hq i‖ ^ 2 / piSym q i =
      piSym q i * q ^ (0 * i) - piSym q i * q ^ (1 * i) +
        (1 / 4 : ℝ) * (piSym q i * q ^ (2 * i)) := fun i ↦ by
    rw [symLeadVecPos_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, sq, mul_assoc,
      mul_div_cancel_left₀ _ (piSym_ne_zero hq i)]
    simp only [zero_mul, pow_zero, mul_one, one_mul, show q ^ (2 * i) = (q ^ i) ^ 2 by
      rw [mul_comm, pow_mul]]; ring
  rw [WeightedL2.norm_sq_eq_tsum, tsum_congr hterm, (hs0.sub hs1).tsum_add hs2, hs0.tsum_sub hs1,
    tsum_mul_left, ← symMoment_def, ← symMoment_def, ← symMoment_def, symMoment_zero hq,
    symMoment_one hq, symMoment_two hq]; ring

/-- Squared norm `‖ν_-‖^2 = 2 + 2 * q`. -/
theorem norm_sq_symLeadVecNeg {q : ℝ} (hq : 1 < q) : ‖symLeadVecNeg hq‖ ^ 2 = 2 + 2 * q := by
  have hterm : ∀ i : ℕ, ‖symLeadVecNeg hq i‖ ^ 2 / piSym q i = piSym q i * q ^ (2 * i) := fun i ↦ by
    rw [symLeadVecNeg_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow, mul_one, sq, mul_assoc,
      mul_div_cancel_left₀ _ (piSym_ne_zero hq i)]
  rw [WeightedL2.norm_sq_eq_tsum, tsum_congr hterm, ← symMoment_def, symMoment_two hq]

theorem inner_symLeadVecPos_delta_zero {q : ℝ} (hq : 1 < q) :
    ⟪symLeadVecPos hq, delta (piSym_pos hq) 0⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
  rw [WeightedL2.inner_eq_tsum, tsum_eq_single 0 (fun i hi ↦ by simp [hi])]
  simp only [delta_apply, ↓reduceIte, mul_one, symLeadVecPos_apply, Complex.conj_ofReal, pow_zero]
  rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (piSym_ne_zero hq 0))]
  norm_num

theorem inner_symLeadVecNeg_delta_zero {q : ℝ} (hq : 1 < q) :
    ⟪symLeadVecNeg hq, delta (piSym_pos hq) 0⟫_ℂ = 1 := by
  rw [WeightedL2.inner_eq_tsum, tsum_eq_single 0 (fun i hi ↦ by simp [hi])]
  simp only [delta_apply, ↓reduceIte, mul_one, symLeadVecNeg_apply, Complex.conj_ofReal, pow_zero,
    mul_one]
  exact div_self (Complex.ofReal_ne_zero.mpr (piSym_ne_zero hq 0))

/-- Orthogonal projection `(δ₀)_+ = (1 / (q - 1)) • ν_+`. -/
theorem proj_delta_zero_sym_pos {q : ℝ} (hq : 1 < q) :
    (eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq)))
        (q ^ (-1 : ℤ) : ℂ)).starProjection (delta (piSym_pos hq) 0) =
      ((1 / (q - 1) : ℝ) : ℂ) • symLeadVecPos hq := by
  have hspan : eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq)))
      (q ^ (-1 : ℤ) : ℂ) = ℂ ∙ symLeadVecPos hq := by
    rw [show (q ^ (-1 : ℤ) : ℂ) = (q ^ (-((1 : ℕ) : ℤ)) : ℂ) by simp,
      eigenspace_symOp_pos_eq_span hq 1]
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_singleton_le_iff_mem]
    · rw [show symEigenvectorPos hq 1 = ((-2 : ℝ) : ℂ) • symLeadVecPos hq from by
        rw [symLeadVecPos_eq_smul_eigenvector, smul_smul]; norm_num]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [symLeadVecPos_eq_smul_eigenvector]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [starProjection_eigenspace_eq_smul_of_span hspan, inner_symLeadVecPos_delta_zero,
    norm_sq_symLeadVecPos, ← Complex.ofReal_div]
  congr 2; field_simp [(sub_pos.mpr hq).ne']

/-- Orthogonal projection `(δ₀)_- = (1 / (2 * (q + 1))) • ν_-`. -/
theorem proj_delta_zero_sym_neg {q : ℝ} (hq : 1 < q) :
    (eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq)))
        (-(q ^ (-1 : ℤ) : ℂ))).starProjection (delta (piSym_pos hq) 0) =
      ((1 / (2 * (q + 1)) : ℝ) : ℂ) • symLeadVecNeg hq := by
  have hspan : eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq)))
      (-(q ^ (-1 : ℤ) : ℂ)) = ℂ ∙ symLeadVecNeg hq := by
    simpa only [Nat.cast_one] using
      (by rw [eigenspace_symOp_neg_eq_span hq le_rfl, symLeadVecNeg_def, symEigenvectorNeg_one] :
        eigenspace (symOp hq : Module.End ℂ (WeightedL2 (piSym_pos hq)))
          (-(q ^ (-((1 : ℕ) : ℤ)) : ℂ)) = ℂ ∙ symLeadVecNeg hq)
  rw [starProjection_eigenspace_eq_smul_of_span hspan, inner_symLeadVecNeg_delta_zero,
    norm_sq_symLeadVecNeg, ← Complex.ofReal_one, ← Complex.ofReal_div]
  congr 2; ring

private noncomputable def symPairVec {q : ℝ} (hq : 1 < q) (n : ℕ) : WeightedL2 (piSym_pos hq) :=
  ((1 / (q - 1) : ℝ) : ℂ) • symLeadVecPos hq +
    (-1 : ℂ) ^ n • ((1 / (2 * (q + 1)) : ℝ) : ℂ) • symLeadVecNeg hq

private lemma symPairVec_eq_re {q : ℝ} (hq : 1 < q) (n i : ℕ) :
    symPairVec hq n i =
      ((piSym q i * ((1 - (1 / 2 : ℝ) * q ^ i) / (q - 1) +
        (-1 : ℝ) ^ n * (-1 : ℝ) ^ i * q ^ i / (2 * (q + 1))) : ℝ) : ℂ) := by
  dsimp only [symPairVec]
  rw [WeightedL2.add_apply, WeightedL2.smul_apply, WeightedL2.smul_apply, WeightedL2.smul_apply,
    symLeadVecPos_apply, symLeadVecNeg_apply, show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by
      push_cast; rfl]
  push_cast; ring

private lemma symPairVec_tsum_re_zero {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ∑' i : ℕ, (symPairVec hq n i).re = 0 := by
  have hdot : dotOne (piSym_pos hq) (symPairVec hq n) = 0 := by
    have hvp := mem_eigenspace_symLeadVecPos hq
    have hvn := mem_eigenspace_symLeadVecNeg hq
    rw [symOp_def] at hvp hvn
    have hdot_pos := dotOne_eq_zero_of_mem_eigenspace_ne_one (piSym_pos hq) (hasSum_piSym hq)
      (transSym_isMarkovMatrix hq) (transSym_isReversible hq) (symOp_zpow_neg_ne_one hq le_rfl) hvp
    have hdot_neg := dotOne_eq_zero_of_mem_eigenspace_ne_one (piSym_pos hq) (hasSum_piSym hq)
      (transSym_isMarkovMatrix hq) (transSym_isReversible hq)
      (fun h ↦ by have hre : -(q ^ (-1 : ℤ)) = 1 := by exact_mod_cast h
                  linarith [zpow_pos (zero_lt_one.trans hq) (-1 : ℤ)]) hvn
    dsimp only [symPairVec]
    rw [dotOne_add (hπ_sum := summable_piSym hq), dotOne_smul, dotOne_smul, dotOne_smul,
      hdot_pos, hdot_neg, mul_zero, mul_zero, mul_zero, add_zero]
  have h0 := congrArg Complex.reCLM hdot
  rw [dotOne_def, Complex.reCLM.map_tsum (summable_of_weightedL2 (summable_piSym hq)
    (symPairVec hq n))] at h0
  simpa [Complex.reCLM_apply] using h0

private lemma symPairVec_even_signs {q : ℝ} (hq : 2 ≤ q) {n : ℕ} (hn : Even n) :
    let hq1 : 1 < q := by linarith
    0 ≤ (symPairVec hq1 n 0).re ∧ ∀ i : ℕ, (symPairVec hq1 n (i + 1)).re ≤ 0 := by
  intro hq1
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1; have hqp1 : 0 < q + 1 := by positivity
  have hq2m1 : q ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 two_ne_zero)).ne'
  have hq2pos : 0 ≤ q ^ 2 - 1 := (sub_pos.mpr (one_lt_pow₀ hq1 two_ne_zero)).le
  simp only [symPairVec_eq_re, Complex.ofReal_re, hn.neg_one_pow, pow_zero, one_mul]
  refine ⟨mul_nonneg (piSym_pos hq1 0).le (by
      rw [show (1 - (1 / 2 : ℝ) * 1) / (q - 1) + 1 / (2 * (q + 1)) = q / (q ^ 2 - 1) by
        field_simp [hqm1.ne', hqp1.ne', hq2m1]; ring]
      exact div_nonneg (by linarith) hq2pos),
    fun i ↦ mul_nonpos_of_nonneg_of_nonpos (piSym_pos hq1 (i + 1)).le ?_⟩
  have hqi : 2 ≤ q ^ (i + 1) := hq.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero i))
  have hnum : (2 - q ^ (i + 1)) * (q + 1) + (-1 : ℝ) ^ (i + 1) * q ^ (i + 1) * (q - 1) ≤ 0 := by
    rcases Nat.even_or_odd (i + 1) with hev | hod
    · have hi2 : 2 ≤ i + 1 := by obtain ⟨k, hk⟩ := hev; omega
      have hq2le : q ^ 2 ≤ q ^ (i + 1) := by
        rw [show i + 1 = 2 + (i - 1) by omega, pow_add]
        exact le_mul_of_one_le_right (sq_nonneg q) (one_le_pow₀ hq1.le)
      rw [hev.neg_one_pow]; nlinarith
    · rw [hod.neg_one_pow]; nlinarith
  rw [show (1 - (1 / 2 : ℝ) * q ^ (i + 1)) / (q - 1) +
      (-1 : ℝ) ^ (i + 1) * q ^ (i + 1) / (2 * (q + 1)) =
      ((2 - q ^ (i + 1)) * (q + 1) + (-1 : ℝ) ^ (i + 1) * q ^ (i + 1) * (q - 1)) /
        (2 * (q - 1) * (q + 1)) by field_simp [hqm1.ne', hqp1.ne']]
  exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)

private lemma symPairVec_odd_signs {q : ℝ} (hq : 2 ≤ q) {n : ℕ} (hn : Odd n) :
    let hq1 : 1 < q := by linarith
    0 ≤ (symPairVec hq1 n 0).re ∧ 0 ≤ (symPairVec hq1 n 1).re ∧
      ∀ i : ℕ, (symPairVec hq1 n (i + 2)).re ≤ 0 := by
  intro hq1
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq1; have hqp1 : 0 < q + 1 := by positivity
  have hq2m1 : q ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 two_ne_zero)).ne'
  have hq2pos : 0 ≤ q ^ 2 - 1 := (sub_pos.mpr (one_lt_pow₀ hq1 two_ne_zero)).le
  simp only [symPairVec_eq_re, Complex.ofReal_re, hn.neg_one_pow, pow_zero, pow_one, mul_one]
  refine ⟨mul_nonneg (piSym_pos hq1 0).le (by
      rw [show (1 - (1 / 2 : ℝ)) / (q - 1) + -1 / (2 * (q + 1)) = 1 / (q ^ 2 - 1) by
        field_simp [hqm1.ne', hqp1.ne', hq2m1]; ring]
      exact div_nonneg zero_le_one hq2pos),
    mul_nonneg (piSym_pos hq1 1).le (by
      rw [show (1 - (1 / 2 : ℝ) * q) / (q - 1) + -1 * -1 * q / (2 * (q + 1)) = 1 / (q ^ 2 - 1) by
        field_simp [hqm1.ne', hqp1.ne', hq2m1]; ring]
      exact div_nonneg zero_le_one hq2pos),
    fun i ↦ mul_nonpos_of_nonneg_of_nonpos (piSym_pos hq1 (i + 2)).le ?_⟩
  have hqi : q ^ 2 ≤ q ^ (i + 2) := by
    rw [pow_add]; exact le_mul_of_one_le_left (sq_nonneg q) (one_le_pow₀ (by linarith))
  have hq2 : 4 ≤ q ^ 2 := by nlinarith
  have hnum : (2 - q ^ (i + 2)) * (q + 1) - (-1 : ℝ) ^ (i + 2) * q ^ (i + 2) * (q - 1) ≤ 0 := by
    rcases neg_one_pow_eq_or ℝ (i + 2) with h1 | h1 <;> [rw [h1]; rw [h1]] <;> nlinarith
  rw [show (1 - (1 / 2 : ℝ) * q ^ (i + 2)) / (q - 1) +
      -1 * (-1 : ℝ) ^ (i + 2) * q ^ (i + 2) / (2 * (q + 1)) =
      ((2 - q ^ (i + 2)) * (q + 1) - (-1 : ℝ) ^ (i + 2) * q ^ (i + 2) * (q - 1)) /
        (2 * (q - 1) * (q + 1)) by field_simp [hqm1.ne', hqp1.ne']; ring]
  exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)

/-- Exact modified total variation norm of `(δ₀)_+ + (-1)^n (δ₀)_-` for `2 ≤ q`:
`2 * q * alphaQ q / (q ^ 2 - 1)` for even `n`, and `2 * q * alphaQ q / ((q ^ 2 - 1) * (q - 1))`
for odd `n`. -/
theorem tvNorm_proj_delta_zero_sym_pair {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    let P_op := symOp (by linarith : 1 < q)
    let muPos := (eigenspace (P_op : Module.End ℂ (WeightedL2 (piSym_pos (by linarith : 1 < q))))
      (q ^ (-1 : ℤ) : ℂ)).starProjection (delta (piSym_pos (by linarith : 1 < q)) 0)
    let muNeg := (eigenspace (P_op : Module.End ℂ (WeightedL2 (piSym_pos (by linarith : 1 < q))))
      (-(q ^ (-1 : ℤ) : ℂ))).starProjection (delta (piSym_pos (by linarith : 1 < q)) 0)
    tvNorm (muPos + (-1 : ℂ) ^ n • muNeg) =
      if Even n then 2 * q * alphaQ q / (q ^ 2 - 1)
      else 2 * q * alphaQ q / ((q ^ 2 - 1) * (q - 1)) := by
  intro P_op muPos muNeg
  have hq1 : 1 < q := by linarith
  have hqm1 : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'; have hqp1 : q + 1 ≠ 0 := by positivity
  have hq2m1 : q ^ 2 - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 two_ne_zero)).ne'
  have hpair_eq : muPos + (-1 : ℂ) ^ n • muNeg = symPairVec hq1 n := by
    dsimp only [muPos, muNeg, P_op, symPairVec]
    rw [proj_delta_zero_sym_pos hq1, proj_delta_zero_sym_neg hq1]
  have hnorm_eq : ∀ i : ℕ, ‖symPairVec hq1 n i‖ = |(symPairVec hq1 n i).re| := fun i ↦ by
    rw [symPairVec_eq_re, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  have hsum_norm := summable_norm_of_weightedL2 (summable_piSym hq1) (symPairVec hq1 n)
  have hsum_re : Summable fun i : ℕ ↦ (symPairVec hq1 n i).re :=
    Complex.reCLM.summable (summable_of_weightedL2 (summable_piSym hq1) (symPairVec hq1 n))
  have htsum_re_zero := symPairVec_tsum_re_zero hq1 n
  rw [hpair_eq]
  split_ifs with hn
  · have hsigns := symPairVec_even_signs hq hn
    have htail_re : ∑' k : ℕ, (symPairVec hq1 n (k + 1)).re = -(symPairVec hq1 n 0).re := by
      linarith [hsum_re.tsum_eq_zero_add]
    have htail_norm : ∑' k : ℕ, ‖symPairVec hq1 n (k + 1)‖ =
        -∑' k : ℕ, (symPairVec hq1 n (k + 1)).re := by
      rw [← tsum_neg]; exact tsum_congr fun k ↦ by rw [hnorm_eq (k + 1), abs_of_nonpos (hsigns.2 k)]
    rw [tvNorm_def, hsum_norm.tsum_eq_zero_add, hnorm_eq 0, abs_of_nonneg hsigns.1,
      htail_norm, htail_re, neg_neg, symPairVec_eq_re, Complex.ofReal_re, hn.neg_one_pow,
      pow_zero, pow_zero, piSym_zero]
    field_simp [hqm1, hqp1, hq2m1]; ring
  · have hodd := Nat.not_even_iff_odd.mp hn
    have hsigns := symPairVec_odd_signs hq hodd
    have h1r := hsum_re.tsum_eq_zero_add
    have h2r := (hsum_re.comp_injective Nat.succ_injective).tsum_eq_zero_add
    have h1n := hsum_norm.tsum_eq_zero_add
    have h2n := (hsum_norm.comp_injective Nat.succ_injective).tsum_eq_zero_add
    simp only [Function.comp_apply] at h2r h2n
    have htail_norm : ∑' k : ℕ, ‖symPairVec hq1 n (k + 2)‖ =
        -∑' k : ℕ, (symPairVec hq1 n (k + 2)).re := by
      rw [← tsum_neg]
      exact tsum_congr fun k ↦ by rw [hnorm_eq (k + 2), abs_of_nonpos (hsigns.2.2 k)]
    rw [tvNorm_def, show ∑' k, ‖symPairVec hq1 n k‖ =
        ‖symPairVec hq1 n 0‖ + ‖symPairVec hq1 n 1‖ + ∑' k, ‖symPairVec hq1 n (k + 2)‖ by linarith,
      hnorm_eq 0, hnorm_eq 1, abs_of_nonneg hsigns.1, abs_of_nonneg hsigns.2.1, htail_norm,
      show ∑' k, (symPairVec hq1 n (k + 2)).re =
        -((symPairVec hq1 n 0).re + (symPairVec hq1 n 1).re) by linarith,
      neg_neg, symPairVec_eq_re, symPairVec_eq_re, Complex.ofReal_re, Complex.ofReal_re,
      hodd.neg_one_pow, pow_zero, pow_zero, pow_one, pow_one, piSym_zero,
      show piSym q 1 = alphaQ q / (q - 1) by simp [piSym_def]]
    field_simp [hqm1, hqp1, hq2m1]; ring

/-- Sharp real-parameter convergence rate for `transSym q` (`2 ≤ q`), with error bound
`Real.sqrt ((alphaQ q)⁻¹ - 1) * q ^ (-2 * (n : ℤ))`. -/
theorem sym_tv_convergence_le {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    let c := if Even n then 2 * q * alphaQ q / (q ^ 2 - 1)
      else 2 * q * alphaQ q / ((q ^ 2 - 1) * (q - 1))
    |(∑' i : ℕ, |markovDist (transSym q) n i - piSym q i|) - c * q ^ (-(n : ℤ))| ≤
      Real.sqrt ((alphaQ q)⁻¹ - 1) * q ^ (-2 * (n : ℤ)) := by
  intro c; have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := zero_lt_one.trans hq1; have hπ := piSym_pos hq1
  have h1 : q ^ (-1 : ℤ) ≠ 1 := by rw [zpow_neg_one]; exact (inv_lt_one_of_one_lt₀ hq1).ne
  have h2 : -(q ^ (-1 : ℤ)) ≠ 1 := by linarith [zpow_pos hq0 (-1 : ℤ)]
  have h12 : q ^ (-1 : ℤ) ≠ -(q ^ (-1 : ℤ)) := by linarith [zpow_pos hq0 (-1 : ℤ)]
  have hhs : Summable fun i : ℕ ↦ (symEigenvalue hq1 i) ^ 2 := by
    refine (hasSum_norm_symOp_eigenbasis_sq hq1).summable.congr fun i ↦ ?_
    rw [symOp_apply_symEigenbasis, norm_smul, (symEigenbasis hq1).orthonormal.1 i, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hbound : ∀ i : ℕ, symEigenvalue hq1 i ≠ 1 → symEigenvalue hq1 i ≠ q ^ (-1 : ℤ) →
      symEigenvalue hq1 i ≠ -(q ^ (-1 : ℤ)) → |symEigenvalue hq1 i| ≤ q ^ (-2 : ℤ) := by
    intro i hi0 hip hin
    cases i with
    | zero => exact absurd (symEigenvalue_zero hq1) hi0
    | succ r =>
      rw [symEigenvalue_succ hq1 r] at hip hin ⊢
      have hr_not0 : r / 2 + 1 ≠ 1 := fun h ↦ by
        split_ifs at hip hin
        · exact hip (by rw [h]; rfl)
        · exact hin (by rw [h]; rfl)
      split_ifs
      · rw [abs_of_nonneg (zpow_nonneg hq0.le _)]
        exact zpow_le_zpow_right₀ hq1.le (by omega)
      · rw [abs_neg, abs_of_nonneg (zpow_nonneg hq0.le _)]
        exact zpow_le_zpow_right₀ hq1.le (by omega)
  have hspec := abs_tvNorm_pow_sub_pi_sub_pair_proj_le_of_hilbertBasis hπ (hasSum_piSym hq1)
    (transSym_isMarkovMatrix hq1) (transSym_isReversible hq1) (transSym_isIrreducible hq1)
    (symEigenbasis hq1) (fun i ↦ by simpa only [symOp_def] using symOp_apply_symEigenbasis hq1 i)
    hhs h1 h2 h12 rfl (zpow_nonneg hq0.le (-2)) hbound (delta hπ 0) n
  dsimp only at hspec
  have hproj_tv :
      tvNorm ((eigenspace (markovOp hπ (transSym_isMarkovMatrix hq1)
        (transSym_isReversible hq1) : Module.End ℂ (WeightedL2 hπ))
        ((q ^ (-1 : ℤ) : ℝ) : ℂ)).starProjection (delta hπ 0) +
      (-1 : ℂ) ^ n • (eigenspace (markovOp hπ (transSym_isMarkovMatrix hq1)
        (transSym_isReversible hq1) : Module.End ℂ (WeightedL2 hπ))
        ((-(q ^ (-1 : ℤ)) : ℝ) : ℂ)).starProjection (delta hπ 0)) = c := by
    simpa only [symOp_def, Complex.ofReal_neg, Complex.ofReal_zpow] using
      tvNorm_proj_delta_zero_sym_pair hq n
  rw [dotOne_delta, one_smul, tvNorm_markovOp_pow_delta_sub_piVec hπ (summable_piSym hq1)
      (transSym_isMarkovMatrix hq1) (transSym_isReversible hq1)
      (fun i j ↦ transSym_eq_zero_of_lt_succ q),
    hproj_tv, abs_of_nonneg (zpow_nonneg hq0.le (-1)), delta_norm_sq, norm_one, one_pow,
    piSym_zero, ← zpow_natCast (q ^ (-1 : ℤ)) n, ← zpow_mul, neg_one_mul,
    ← zpow_natCast (q ^ (-2 : ℤ)) n, ← zpow_mul] at hspec
  exact hspec

/-- Paper-statement real-parameter convergence rate for `transSym q` (`2 ≤ q`), with strict
bound `< Real.sqrt ((alphaQ q)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ))` matching `Error_term.tex`
lines 1011--1021. -/
theorem sym_tv_convergence_lt {q : ℝ} (hq : 2 ≤ q) (n : ℕ) :
    let c := if Even n then 2 * q * alphaQ q / (q ^ 2 - 1)
      else 2 * q * alphaQ q / ((q ^ 2 - 1) * (q - 1))
    |(∑' i : ℕ, |markovDist (transSym q) n i - piSym q i|) - c * q ^ (-(n : ℤ))| <
      Real.sqrt ((alphaQ q)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  have hq1 : 1 < q := by linarith
  exact (sym_tv_convergence_le hq n).trans_lt (mul_lt_mul_of_pos_right
    (sqrt_inv_sub_one_lt_sq_sym (alphaQ_pos hq1) (alphaQ_lt_one hq1))
    (zpow_pos (zero_lt_one.trans hq1) _))

/-- **Corollary**: finite-field total variation asymptotic for
symmetric matrices over an arbitrary finite field `F` of size `q = Fintype.card F`. -/
theorem cor_sym_converg (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    let q : ℝ := (Fintype.card F : ℝ)
    let c := if Even n then 2 * q * alphaQ q / (q ^ 2 - 1)
      else 2 * q * alphaQ q / ((q ^ 2 - 1) * (q - 1))
    |(∑' i : ℕ, |symCorankProb n i F - piSym q i|) - c * q ^ (-(n : ℤ))| <
      Real.sqrt ((alphaQ q)⁻¹ ^ 2 - 1) * q ^ (-2 * (n : ℤ)) := by
  intro q c
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    exact_mod_cast (by have := Fintype.one_lt_card (α := F); omega : 2 ≤ Fintype.card F)
  have h := sym_tv_convergence_lt hq2 n
  dsimp only [q, c] at *
  simpa only [← gerth_sym_corank n _ F] using h

/-- **Remark**: for `2 ≤ q`, the even-`n` leading coefficient
`2 * q * alphaQ q / (q ^ 2 - 1)` equals the odd-`n` leading coefficient
`2 * q * alphaQ q / ((q ^ 2 - 1) * (q - 1))` when `q = 2` and strictly exceeds it when `2 < q`. -/
theorem explain_FG15_parity_split {q : ℝ} (hq : 2 ≤ q) :
    (q = 2 →
      2 * q * alphaQ q / ((q ^ 2 - 1) * (q - 1)) = 2 * q * alphaQ q / (q ^ 2 - 1)) ∧
    (2 < q →
      2 * q * alphaQ q / ((q ^ 2 - 1) * (q - 1)) < 2 * q * alphaQ q / (q ^ 2 - 1)) := by
  have hq1 : 1 < q := by linarith
  have ha : 0 < 2 * q * alphaQ q :=
    mul_pos (mul_pos two_pos (zero_lt_one.trans hq1)) (alphaQ_pos hq1)
  have hden : 0 < q ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ hq1 two_ne_zero)
  refine ⟨fun h2 ↦ by subst h2; norm_num, fun hq2 ↦ ?_⟩
  exact div_lt_div_of_pos_left ha hden (lt_mul_of_one_lt_right hden (by linarith))

end SymConvergence

end
end Papers.arxiv_2308_02232
