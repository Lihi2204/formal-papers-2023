module

/- Source paper attribution (adapted work):
Title: Dispersion entropy: A Measure of Irregularity for Graph Signals
Authors: John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
Source: arXiv:2303.18079 (https://arxiv.org/abs/2303.18079)
Copyright: Copyright © 2023 John Stewart Fabila-Carrasco, Chao Tan, and Javier Escudero
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  Legalcode: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties of any kind (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The authors/licensors do not endorse this formalization or its creators. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Algebra.Order.Round
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Map Functions, Dispersion Pattern Frequencies, and Normalized Entropy

Signal empirical statistics, the normal cumulative distribution function (`NCDF`), rounding class
maps into `Fin c`, relative frequencies of dispersion patterns over an arbitrary finite vertex
subset `S`, induced probability mass functions, and normalized Shannon dispersion entropy.

## Main declarations (in `namespace Papers.arxiv_2303_18079`)

- Empirical signal statistics: `signalMean`, `signalVar`, `signalStd`, `signalMean_eq_sampleMean`,
  `signalVar_nonneg`, `signalVar_eq_zero_iff`, `signalStd_nonneg`, `signalStd_pos_iff`,
  `signalMean_add_const`, `signalMean_const_mul`, `signalVar_add_const`, `signalVar_const_mul`,
  `signalStd_add_const`, `signalStd_const_mul`.
- Normal cumulative distribution function: `normalCdf`, `normalCdf_eq_cdf_gaussianReal_zero_one`,
  `normalCdf_eq_integral_Iic`, `normalCdf_eq_cdf_gaussianReal`, `normalCdf_eq_erf`,
  `normalCdf_pos`, `normalCdf_lt_one`, `normalCdf_mem_Ioo`, `strictMono_normalCdf`,
  `normalCdf_self`, `hasDerivAt_normalCdf`, `normalCdf_zero_std`, `normalCdf_le_zero_std`,
  `normalCdf_add_const`, `normalCdf_const_mul_pos`.
- Class rounding and NCDF map functions: `roundClassNat`, `roundClassNat_eq_natFloor_add_one`,
  `roundClassNat_mem_Icc`, `closest_int_mem_Icc_of_mem_Ioo`, `roundClass`,
  `roundClass_val_add_one`, `ncdfMap`, `signalNcdfMap`, `roundClass_two_of_mem_Ioo_half`,
  `roundClass_two_of_mem_Ico_half`, `ncdfMap_two_lt_mean`, `ncdfMap_two_ge_mean`,
  `signalNcdfMap_two_lt_mean`, `signalNcdfMap_two_ge_mean`, `ncdfMap_add_const`,
  `ncdfMap_const_mul_pos`, `signalNcdfMap_add_const`, `signalNcdfMap_const_mul_pos`.
- Dispersion pattern frequencies, PMF, and normalized entropy: `patternFreq`,
  `patternFreq_nonneg`, `patternFreq_le_one`, `sum_patternFreq_eq_one`, `patternFreq_map_emb`,
  `patternPMF`, `patternPMF_apply_toReal`, `normalizedPatternEntropy`,
  `normalizedPatternEntropy_eq_neg_sum`, `normalizedPatternEntropy_nonneg`,
  `normalizedPatternEntropy_le_one`, `normalizedPatternEntropy_mem_Icc`,
  `normalizedPatternEntropy_eq_zero_of_const`, `normalizedPatternEntropy_eq_zero_iff`,
  `normalizedPatternEntropy_eq_one_iff`, `normalizedPatternEntropy_map_finset`.

## Source correspondence

From `Dispersion_Entropy_Arxiv.tex`:
- Step 2 ("Map function", line 168) and "Map functions" (lines 186–188): `signalMean`,
  `signalVar`, `signalStd`, `normalCdf`, `roundClassNat`, `roundClass`, `ncdfMap`, `signalNcdfMap`.
- Step 4 ("Relative frequencies", lines 173–176) and Supplemental Section I Step 4 (lines 351–354,
  restricted to $V^*$): `patternFreq`, `patternPMF`.
- Step 5 ("Dispersion Entropy for Graph Signals", lines 177–180), "Shannon's entropy" (line 192),
  and Supplemental Section I Step 5 (lines 355–358): `normalizedPatternEntropy` and its `[0, 1]`
  bounds, extreme characterizations, and reindexing invariance.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_18079

/-! ### Empirical Mean, Variance, and Standard Deviation -/

section SignalStatistics

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Empirical mean $\mu = |V|^{-1} \sum_{v \in V} X(v)$ of a graph signal `X : V → ℝ`
(totalized to `0` when `V` is empty). -/
def signalMean (X : V → ℝ) : ℝ := ProbabilityTheory.sampleMean X
/-- Bridge identifying `Papers.arxiv_2303_18079.signalMean` with
`ProbabilityTheory.sampleMean`. -/
lemma signalMean_eq_sampleMean (X : V → ℝ) :
    signalMean X = ProbabilityTheory.sampleMean X := by rfl
/-- Definitional algebraic formula for `Papers.arxiv_2303_18079.signalMean`. -/
lemma signalMean_def (X : V → ℝ) : signalMean X = (∑ v : V, X v) / (Fintype.card V : ℝ) :=
  ProbabilityTheory.sampleMean_apply X
/-- Empirical mean of a constant signal on a nonempty finite vertex type equals that constant. -/
@[simp] theorem signalMean_const [Nonempty V] (c : ℝ) : signalMean (fun _ : V ↦ c) = c :=
  ProbabilityTheory.sampleMean_const c
/-- Reindexing along a vertex bijection preserves `Papers.arxiv_2303_18079.signalMean`. -/
@[simp, grind =] theorem signalMean_comp_equiv (e : V ≃ W) (X : W → ℝ) :
    signalMean (X ∘ e) = signalMean X := ProbabilityTheory.sampleMean_comp_equiv e X
/-- Constant-shift equivariance of `Papers.arxiv_2303_18079.signalMean` on nonempty vertex
types. -/
theorem signalMean_add_const [Nonempty V] (X : V → ℝ) (c : ℝ) :
    signalMean (fun v ↦ X v + c) = signalMean X + c := ProbabilityTheory.sampleMean_add_const X c
/-- Linear scaling equivariance of `Papers.arxiv_2303_18079.signalMean`. -/
theorem signalMean_const_mul (c : ℝ) (X : V → ℝ) :
    signalMean (fun v ↦ c * X v) = c * signalMean X := ProbabilityTheory.sampleMean_const_mul c X

/-- Population-normalized empirical variance
$\sigma^2 = |V|^{-1} \sum_{v \in V} (X(v) - \mu)^2$ of a graph signal `X : V → ℝ`
(totalized to `0` when `V` is empty). -/
def signalVar (X : V → ℝ) : ℝ :=
  (∑ v : V, (X v - signalMean X) ^ 2) / (Fintype.card V : ℝ)
/-- Definitional algebraic formula for `Papers.arxiv_2303_18079.signalVar`. -/
lemma signalVar_def (X : V → ℝ) :
    signalVar X = (∑ v : V, (X v - signalMean X) ^ 2) / (Fintype.card V : ℝ) := by rfl

private lemma signalVar_eq_centeredL2Norm_sq (X : V → ℝ) :
    signalVar X = ProbabilityTheory.centeredL2Norm X ^ 2 / (Fintype.card V : ℝ) := by
  rw [signalVar_def, ← ProbabilityTheory.sum_sq_centerVec]
  simp only [ProbabilityTheory.centerVec_apply, signalMean_eq_sampleMean]

/-- Empirical variance `Papers.arxiv_2303_18079.signalVar X` is nonnegative. -/
theorem signalVar_nonneg (X : V → ℝ) : 0 ≤ signalVar X := by
  rw [signalVar_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
/-- Empirical variance of a constant signal vanishes. -/
@[simp] theorem signalVar_const (c : ℝ) : signalVar (fun _ : V ↦ c) = 0 := by
  rw [signalVar_eq_centeredL2Norm_sq, ProbabilityTheory.centeredL2Norm_const, sq, zero_mul,
    zero_div]
/-- Reindexing along a vertex bijection preserves `Papers.arxiv_2303_18079.signalVar`. -/
@[simp, grind =] theorem signalVar_comp_equiv (e : V ≃ W) (X : W → ℝ) :
    signalVar (X ∘ e) = signalVar X := by
  rw [signalVar_eq_centeredL2Norm_sq, signalVar_eq_centeredL2Norm_sq,
    ProbabilityTheory.centeredL2Norm_comp_equiv, Fintype.card_congr e]
/-- Shift invariance of `Papers.arxiv_2303_18079.signalVar`. -/
theorem signalVar_add_const (X : V → ℝ) (c : ℝ) : signalVar (fun v ↦ X v + c) = signalVar X := by
  rw [signalVar_eq_centeredL2Norm_sq, signalVar_eq_centeredL2Norm_sq,
    ProbabilityTheory.centeredL2Norm_add_const]
/-- Quadratic scaling equivariance of `Papers.arxiv_2303_18079.signalVar`. -/
theorem signalVar_const_mul (c : ℝ) (X : V → ℝ) :
    signalVar (fun v ↦ c * X v) = c ^ 2 * signalVar X := by
  rw [signalVar_eq_centeredL2Norm_sq, signalVar_eq_centeredL2Norm_sq,
    ProbabilityTheory.centeredL2Norm_const_mul, mul_pow, sq_abs, mul_div_assoc]
/-- `Papers.arxiv_2303_18079.signalVar X = 0` holds if and only if all vertex values of `X` are
pairwise equal. -/
theorem signalVar_eq_zero_iff_forall_eq (X : V → ℝ) :
    signalVar X = 0 ↔ ∀ u v : V, X u = X v := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [signalVar_def, Fintype.card_eq_zero]
  · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [signalVar_eq_centeredL2Norm_sq, div_eq_zero_iff, sq_eq_zero_iff,
      ProbabilityTheory.centeredL2Norm_eq_zero_iff_const]
    simp [hcard]
/-- On a nonempty finite vertex type, `Papers.arxiv_2303_18079.signalVar X = 0` if and only if
`X` is constant. -/
theorem signalVar_eq_zero_iff [Nonempty V] (X : V → ℝ) :
    signalVar X = 0 ↔ ∃ c : ℝ, X = fun _ ↦ c := by
  rw [signalVar_eq_zero_iff_forall_eq]
  exact ⟨fun h ↦ let ⟨v₀⟩ := ‹Nonempty V›; ⟨X v₀, funext fun u ↦ h u v₀⟩,
    fun ⟨c, hc⟩ u v ↦ by rw [hc]⟩

/-- Empirical standard deviation $\sigma = \sqrt{\mathrm{Var}(X)}$ of a graph signal `X : V → ℝ`. -/
def signalStd (X : V → ℝ) : ℝ := Real.sqrt (signalVar X)
/-- Definitional algebraic formula for `Papers.arxiv_2303_18079.signalStd`. -/
lemma signalStd_def (X : V → ℝ) : signalStd X = Real.sqrt (signalVar X) := by rfl
/-- Empirical standard deviation `Papers.arxiv_2303_18079.signalStd X` is nonnegative. -/
theorem signalStd_nonneg (X : V → ℝ) : 0 ≤ signalStd X := Real.sqrt_nonneg _
/-- Squaring `Papers.arxiv_2303_18079.signalStd X` recovers `Papers.arxiv_2303_18079.signalVar
X`. -/
@[simp, grind =] theorem signalStd_sq (X : V → ℝ) : signalStd X ^ 2 = signalVar X := by
  rw [signalStd_def, Real.sq_sqrt (signalVar_nonneg X)]
/-- Empirical standard deviation of a constant signal vanishes. -/
@[simp] theorem signalStd_const (c : ℝ) : signalStd (fun _ : V ↦ c) = 0 := by
  rw [signalStd_def, signalVar_const, Real.sqrt_zero]
/-- Reindexing along a vertex bijection preserves `Papers.arxiv_2303_18079.signalStd`. -/
@[simp, grind =] theorem signalStd_comp_equiv (e : V ≃ W) (X : W → ℝ) :
    signalStd (X ∘ e) = signalStd X := by
  rw [signalStd_def, signalStd_def, signalVar_comp_equiv]
/-- Shift invariance of `Papers.arxiv_2303_18079.signalStd`. -/
theorem signalStd_add_const (X : V → ℝ) (c : ℝ) : signalStd (fun v ↦ X v + c) = signalStd X := by
  rw [signalStd_def, signalStd_def, signalVar_add_const]
/-- Positive homogeneity of `Papers.arxiv_2303_18079.signalStd`. -/
theorem signalStd_const_mul (c : ℝ) (X : V → ℝ) :
    signalStd (fun v ↦ c * X v) = |c| * signalStd X := by
  rw [signalStd_def, signalStd_def, signalVar_const_mul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]
/-- `0 < Papers.arxiv_2303_18079.signalStd X` holds if and only if
`0 < Papers.arxiv_2303_18079.signalVar X`. -/
theorem signalStd_pos_iff_var_pos (X : V → ℝ) : 0 < signalStd X ↔ 0 < signalVar X := by
  rw [signalStd_def, Real.sqrt_pos]
/-- `0 < Papers.arxiv_2303_18079.signalStd X` holds if and only if `X` takes at least two
distinct values. -/
theorem signalStd_pos_iff (X : V → ℝ) :
    0 < signalStd X ↔ ∃ u v : V, X u ≠ X v := by
  rw [signalStd_pos_iff_var_pos, lt_iff_le_and_ne, and_iff_right (signalVar_nonneg X), ne_comm,
    ne_eq, signalVar_eq_zero_iff_forall_eq]
  push Not; rfl

end SignalStatistics

/-! ### Normal Cumulative Distribution Function (`NCDF`) -/

section NormalCdf

/-- Normal cumulative distribution function
$\mathrm{NCDF}(x) = \Phi((x - \mu) / \sigma) = (\sigma \sqrt{2\pi})^{-1} \int_{-\infty}^x
\exp(-(t - \mu)^2 / (2\sigma^2))\,\mathrm{d}t$. Totalizes to `0` when `σ ≤ 0`. -/
def normalCdf (μ σ x : ℝ) : ℝ :=
  if 0 < σ then ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((x - μ) / σ) else 0
/-- Definitional unfolding of `Papers.arxiv_2303_18079.normalCdf`. -/
lemma normalCdf_def (μ σ x : ℝ) :
    normalCdf μ σ x =
      if 0 < σ then ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((x - μ) / σ)
      else 0 := by rfl
/-- When `σ ≤ 0`, `Papers.arxiv_2303_18079.normalCdf` evaluates to `0` by totalization. -/
theorem normalCdf_of_nonpos {μ σ : ℝ} (hσ : σ ≤ 0) (x : ℝ) : normalCdf μ σ x = 0 := by
  rw [normalCdf_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hσ)]
/-- When `σ ≤ 0`, `Papers.arxiv_2303_18079.normalCdf` evaluates to `0` by totalization. -/
theorem normalCdf_le_zero_std {μ σ : ℝ} (hσ : σ ≤ 0) (x : ℝ) : normalCdf μ σ x = 0 :=
  normalCdf_of_nonpos hσ x
/-- At `σ = 0`, `Papers.arxiv_2303_18079.normalCdf` evaluates to `0` by totalization. -/
@[simp, grind =] theorem normalCdf_zero_std (μ x : ℝ) : normalCdf μ 0 x = 0 :=
  normalCdf_of_nonpos le_rfl x
/-- For `0 < σ`, `Papers.arxiv_2303_18079.normalCdf μ σ x` equals
`ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((x - μ) / σ)`. -/
theorem normalCdf_eq_cdf_gaussianReal_zero_one {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    normalCdf μ σ x =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((x - μ) / σ) := by
  rw [normalCdf_def, ite_eq_left_iff.mpr fun h ↦ absurd hσ h]

private lemma varPos_ne_zero {σ : ℝ} (hσ : 0 < σ) : (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) ≠ 0 :=
  fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))

/-- For `0 < σ`, `Papers.arxiv_2303_18079.normalCdf μ σ x` equals the Gaussian cumulative
distribution function `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, _⟩) x`. -/
theorem normalCdf_eq_cdf_gaussianReal {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    normalCdf μ σ x =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [normalCdf_eq_cdf_gaussianReal_zero_one hσ,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ (varPos_ne_zero hσ) x, hsqrt]
/-- For `0 < σ`, `Papers.arxiv_2303_18079.normalCdf` satisfies the improper integral formula
$\mathrm{NCDF}(x) = (\sigma \sqrt{2\pi})^{-1} \int_{-\infty}^x
\exp(-(t - \mu)^2 / (2\sigma^2))\,\mathrm{d}t$. -/
theorem normalCdf_eq_integral_Iic {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    normalCdf μ σ x =
      (σ * Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ t in Set.Iic x, Real.exp (-((t - μ) ^ 2) / (2 * σ ^ 2)) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := varPos_ne_zero hσ
  rw [normalCdf_eq_cdf_gaussianReal hσ x, TauCeti.Probability.cdf_gaussianReal_eq μ hv x,
    ← TauCeti.Probability.integral_Iic_gaussianPDFReal μ hv x]
  simp only [ProbabilityTheory.gaussianPDFReal_def, MeasureTheory.integral_const_mul]
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) = σ * Real.sqrt (2 * Real.pi) := by
    change Real.sqrt (2 * Real.pi * σ ^ 2) = σ * Real.sqrt (2 * Real.pi)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]
  rw [hsqrt]; rfl
/-- Closed-form expression for `Papers.arxiv_2303_18079.normalCdf` in terms of `TauCeti.Real.erf`
when `0 < σ`. -/
theorem normalCdf_eq_erf {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    normalCdf μ σ x = (1 + TauCeti.Real.erf ((x - μ) / (σ * Real.sqrt 2))) / 2 := by
  rw [normalCdf_eq_cdf_gaussianReal_zero_one hσ,
    TauCeti.Probability.cdf_gaussianReal_zero_one, div_div]
/-- For `0 < σ`, `Papers.arxiv_2303_18079.normalCdf μ σ x` is strictly positive. -/
theorem normalCdf_pos {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < normalCdf μ σ x := by
  rw [normalCdf_eq_cdf_gaussianReal_zero_one hσ]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero ((x - μ) / σ)
/-- For `0 < σ`, `Papers.arxiv_2303_18079.normalCdf μ σ x` is strictly less than `1`. -/
theorem normalCdf_lt_one {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) : normalCdf μ σ x < 1 := by
  rw [normalCdf_eq_cdf_gaussianReal_zero_one hσ]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero ((x - μ) / σ)
/-- For `0 < σ`, `Papers.arxiv_2303_18079.normalCdf μ σ` maps `ℝ` into `Set.Ioo 0 1`. -/
theorem normalCdf_mem_Ioo {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) : normalCdf μ σ x ∈ Set.Ioo 0 1 :=
  ⟨normalCdf_pos hσ x, normalCdf_lt_one hσ x⟩
/-- For `0 < σ`, `Papers.arxiv_2303_18079.normalCdf μ σ` is strictly increasing. -/
theorem strictMono_normalCdf {μ σ : ℝ} (hσ : 0 < σ) : StrictMono (normalCdf μ σ) := by
  intro x y hxy
  rw [normalCdf_eq_cdf_gaussianReal hσ x, normalCdf_eq_cdf_gaussianReal hσ y]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal μ (varPos_ne_zero hσ) hxy
/-- For `0 < σ`, `Papers.arxiv_2303_18079.normalCdf μ σ μ = 1 / 2`. -/
@[simp, grind =] theorem normalCdf_self {μ σ : ℝ} (hσ : 0 < σ) : normalCdf μ σ μ = 1 / 2 := by
  rw [normalCdf_eq_cdf_gaussianReal hσ μ]
  exact TauCeti.Probability.cdf_gaussianReal_self μ (varPos_ne_zero hσ)
/-- Translation invariance of `Papers.arxiv_2303_18079.normalCdf` in mean and argument. -/
theorem normalCdf_add_const (μ σ b x : ℝ) : normalCdf (μ + b) σ (x + b) = normalCdf μ σ x := by
  simp only [normalCdf_def, add_sub_add_right_eq_sub]
/-- Positive scale invariance of `Papers.arxiv_2303_18079.normalCdf`. -/
theorem normalCdf_const_mul_pos (a : ℝ) (ha : 0 < a) (μ σ x : ℝ) :
    normalCdf (a * μ) (a * σ) (a * x) = normalCdf μ σ x := by
  by_cases hσ : 0 < σ
  · rw [normalCdf_eq_cdf_gaussianReal_zero_one (mul_pos ha hσ),
      normalCdf_eq_cdf_gaussianReal_zero_one hσ,
      show (a * x - a * μ) / (a * σ) = (x - μ) / σ by field_simp [ha.ne']]
  · have hσ' : σ ≤ 0 := not_lt.mp hσ
    rw [normalCdf_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le hσ'), normalCdf_of_nonpos hσ']
/-- For `0 < σ`, `Papers.arxiv_2303_18079.normalCdf μ σ` is differentiable everywhere with the
Gaussian density as its derivative. -/
theorem hasDerivAt_normalCdf {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (normalCdf μ σ)
      ((σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - μ) ^ 2) / (2 * σ ^ 2))) x := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := varPos_ne_zero hσ
  have hfun : normalCdf μ σ = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ v) :=
    funext fun y ↦ normalCdf_eq_cdf_gaussianReal hσ y
  rw [hfun]
  refine (TauCeti.Probability.hasDerivAt_cdf_gaussianReal μ hv x).congr_deriv ?_
  simp only [ProbabilityTheory.gaussianPDFReal_def]
  have hsqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) = σ * Real.sqrt (2 * Real.pi) := by
    change Real.sqrt (2 * Real.pi * σ ^ 2) = σ * Real.sqrt (2 * Real.pi)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le, mul_comm]
  rw [hsqrt]; rfl

end NormalCdf

/-! ### Class Rounding and NCDF Map Functions -/

section ClassMaps

variable {V W : Type*}

/-- Natural-number class assignment $\mathrm{round}(c x + 1 / 2)$ before shifting to `Fin c`. -/
def roundClassNat (c : ℕ) (x : ℝ) : ℕ := Int.toNat (round ((c : ℝ) * x + 1 / 2))
/-- Definitional unfolding of `Papers.arxiv_2303_18079.roundClassNat`. -/
lemma roundClassNat_def (c : ℕ) (x : ℝ) :
    roundClassNat c x = Int.toNat (round ((c : ℝ) * x + 1 / 2)) := by rfl
/-- For `0 ≤ x`, `Papers.arxiv_2303_18079.roundClassNat c x` equals `Nat.floor (c * x) + 1`. -/
theorem roundClassNat_eq_natFloor_add_one (c : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    roundClassNat c x = Nat.floor ((c : ℝ) * x) + 1 := by
  have hcx : 0 ≤ (c : ℝ) * x := mul_nonneg (Nat.cast_nonneg c) hx
  rw [roundClassNat_def, round_eq,
    show (c : ℝ) * x + 1 / 2 + 1 / 2 = (c : ℝ) * x + 1 by ring,
    Int.floor_add_one, ← Int.natCast_floor_eq_floor hcx]; omega
/-- Any integer `k` within distance `1 / 2` of `c * x + 1 / 2`, where `1 ≤ c` and
`x ∈ Set.Ioo 0 1`, satisfies `1 ≤ k ∧ k ≤ c`. This holds independently of how half-integer ties
are broken. -/
theorem closest_int_mem_Icc_of_mem_Ioo {c : ℕ} (hc : 1 ≤ c) {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    {k : ℤ} (hk : |(c : ℝ) * x + 1 / 2 - k| ≤ 1 / 2) : 1 ≤ k ∧ k ≤ c := by
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hcx_pos : 0 < (c : ℝ) * x := mul_pos hc_pos hx.1
  have hcx_lt : (c : ℝ) * x < c := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 hc_pos
  have habs := abs_sub_le_iff.mp hk
  have hk_gt : (0 : ℤ) < k := by exact_mod_cast (by linarith [habs.1] : (0 : ℝ) < k)
  have hk_lt : k < (c : ℤ) + 1 := by exact_mod_cast (by linarith [habs.2] : (k : ℝ) < c + 1)
  omega
/-- For `1 ≤ c` and `x ∈ Set.Ioo 0 1`, `Papers.arxiv_2303_18079.roundClassNat c x` lies in
`[1, c]`. -/
theorem roundClassNat_mem_Icc {c : ℕ} (hc : 1 ≤ c) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    1 ≤ roundClassNat c x ∧ roundClassNat c x ≤ c := by
  have hk := closest_int_mem_Icc_of_mem_Ioo hc hx (abs_sub_round ((c : ℝ) * x + 1 / 2))
  rw [roundClassNat_def]; omega

/-- Discrete class assignment `roundClass c x : Fin c` corresponding to
`round (c * x + 1 / 2) - 1`, clamped to `Fin c` outside `[0, 1)`. -/
def roundClass (c : ℕ) [NeZero c] (x : ℝ) : Fin c :=
  ⟨min (roundClassNat c x - 1) (c - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos c) Nat.one_pos)⟩
/-- Definitional unfolding of `Papers.arxiv_2303_18079.roundClass`. -/
lemma roundClass_def (c : ℕ) [NeZero c] (x : ℝ) :
    roundClass c x = ⟨min (roundClassNat c x - 1) (c - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos c) Nat.one_pos)⟩ := by
  rfl
/-- On `Set.Ioo 0 1`, `(Papers.arxiv_2303_18079.roundClass c x).val + 1` recovers the `1`-based
class `Papers.arxiv_2303_18079.roundClassNat c x`. -/
theorem roundClass_val_add_one (c : ℕ) [NeZero c] {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    (roundClass c x).val + 1 = roundClassNat c x := by
  have hmem := roundClassNat_mem_Icc (Nat.one_le_iff_ne_zero.mpr (NeZero.ne c)) hx
  rw [roundClass_def]; dsimp only; omega
/-- When `c = 1`, `Papers.arxiv_2303_18079.roundClass 1 x = 0`. -/
@[simp, grind =] theorem roundClass_one (x : ℝ) : roundClass 1 x = 0 := Subsingleton.elim _ _
/-- For `c = 2` and `x ∈ Set.Ioo 0 (1 / 2)`, `Papers.arxiv_2303_18079.roundClass 2 x = 0`. -/
theorem roundClass_two_of_mem_Ioo_half {x : ℝ} (hx : x ∈ Set.Ioo 0 (1 / 2)) :
    roundClass 2 x = 0 := by
  have hnat : roundClassNat 2 x = 1 := by
    rw [roundClassNat_eq_natFloor_add_one 2 hx.1.le, Nat.cast_ofNat,
      Nat.floor_eq_zero.mpr (by linarith [hx.2])]
  apply Fin.ext; rw [roundClass_def]; simp [hnat]
/-- For `c = 2` and `x ∈ Set.Ico (1 / 2) 1`, `Papers.arxiv_2303_18079.roundClass 2 x = 1`. -/
theorem roundClass_two_of_mem_Ico_half {x : ℝ} (hx : x ∈ Set.Ico (1 / 2) 1) :
    roundClass 2 x = 1 := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hfl : Nat.floor ((2 : ℝ) * x) = 1 :=
    (Nat.floor_eq_iff (mul_nonneg (by norm_num) hx0)).mpr
      (by rw [Nat.cast_one]; constructor <;> linarith [hx.1, hx.2])
  apply Fin.ext; rw [roundClass_def]
  simp [roundClassNat_eq_natFloor_add_one 2 hx0, hfl]
/-- `Papers.arxiv_2303_18079.roundClassNat c` is monotone in `x : ℝ`. -/
theorem monotone_roundClassNat (c : ℕ) : Monotone (roundClassNat c) := by
  intro x y hxy; rw [roundClassNat_def, roundClassNat_def, round_eq, round_eq]
  exact Int.toNat_le_toNat (Int.floor_mono (by gcongr))
/-- `Papers.arxiv_2303_18079.roundClass c` is monotone in `x : ℝ`. -/
theorem monotone_roundClass (c : ℕ) [NeZero c] : Monotone (roundClass c) := by
  intro x y hxy; simp only [roundClass_def, Fin.mk_le_mk]
  exact Nat.le_min.mpr
    ⟨(Nat.min_le_left _ _).trans (Nat.sub_le_sub_right (monotone_roundClassNat c hxy) 1),
      Nat.min_le_right _ _⟩

/-- NCDF-based map function $F(x) = G(\mathrm{NCDF}(x))$ with parameters `(μ, σ)` into `Fin c`. -/
def ncdfMap (c : ℕ) [NeZero c] (μ σ x : ℝ) : Fin c := roundClass c (normalCdf μ σ x)
/-- Definitional unfolding of `Papers.arxiv_2303_18079.ncdfMap`. -/
lemma ncdfMap_def (c : ℕ) [NeZero c] (μ σ x : ℝ) :
    ncdfMap c μ σ x = roundClass c (normalCdf μ σ x) := by rfl
/-- When `c = 1`, `Papers.arxiv_2303_18079.ncdfMap 1 μ σ x = 0`. -/
@[simp, grind =] theorem ncdfMap_one (μ σ x : ℝ) : ncdfMap 1 μ σ x = 0 := Subsingleton.elim _ _
/-- For `0 < σ`, `Papers.arxiv_2303_18079.ncdfMap c μ σ` is monotone. -/
theorem monotone_ncdfMap (c : ℕ) [NeZero c] {μ σ : ℝ} (hσ : 0 < σ) : Monotone (ncdfMap c μ σ) :=
  fun _ _ hxy ↦ monotone_roundClass c ((strictMono_normalCdf hσ).monotone hxy)
/-- Translation invariance of `Papers.arxiv_2303_18079.ncdfMap` in mean and argument. -/
theorem ncdfMap_add_const (c : ℕ) [NeZero c] (μ σ b x : ℝ) :
    ncdfMap c (μ + b) σ (x + b) = ncdfMap c μ σ x := by
  rw [ncdfMap_def, ncdfMap_def, normalCdf_add_const]
/-- Positive scale invariance of `Papers.arxiv_2303_18079.ncdfMap`. -/
theorem ncdfMap_const_mul_pos (c : ℕ) [NeZero c] (a : ℝ) (ha : 0 < a) (μ σ x : ℝ) :
    ncdfMap c (a * μ) (a * σ) (a * x) = ncdfMap c μ σ x := by
  rw [ncdfMap_def, ncdfMap_def, normalCdf_const_mul_pos a ha]

/-- Graph-signal NCDF map $F_X : \mathbb{R} \to \mathrm{Fin}\,c$ induced by `signalMean X` and
`signalStd X`. -/
def signalNcdfMap [Fintype V] (X : V → ℝ) (c : ℕ) [NeZero c] (x : ℝ) : Fin c :=
  ncdfMap c (signalMean X) (signalStd X) x
/-- Definitional unfolding of `Papers.arxiv_2303_18079.signalNcdfMap`. -/
lemma signalNcdfMap_def [Fintype V] (X : V → ℝ) (c : ℕ) [NeZero c] (x : ℝ) :
    signalNcdfMap X c x = ncdfMap c (signalMean X) (signalStd X) x := by rfl
/-- When `c = 1`, `Papers.arxiv_2303_18079.signalNcdfMap X 1 x = 0`. -/
@[simp, grind =] theorem signalNcdfMap_one [Fintype V] (X : V → ℝ) (x : ℝ) :
    signalNcdfMap X 1 x = 0 := Subsingleton.elim _ _
/-- Reindexing along a vertex bijection preserves `Papers.arxiv_2303_18079.signalNcdfMap`. -/
@[simp, grind =] theorem signalNcdfMap_comp_equiv [Fintype V] [Fintype W] (e : V ≃ W)
    (X : W → ℝ) (c : ℕ) [NeZero c] (x : ℝ) :
    signalNcdfMap (X ∘ e) c x = signalNcdfMap X c x := by
  simp only [signalNcdfMap_def, signalMean_comp_equiv, signalStd_comp_equiv]
/-- Translation invariance of `Papers.arxiv_2303_18079.signalNcdfMap`. -/
theorem signalNcdfMap_add_const [Fintype V] (X : V → ℝ) (c : ℕ) [NeZero c] (b x : ℝ) :
    signalNcdfMap (fun v ↦ X v + b) c (x + b) = signalNcdfMap X c x := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp only [signalNcdfMap_def, ncdfMap_def, signalStd_def, signalVar_def,
      Fintype.card_eq_zero, Nat.cast_zero, div_zero, Real.sqrt_zero, normalCdf_zero_std]
  · rw [signalNcdfMap_def, signalNcdfMap_def, signalMean_add_const, signalStd_add_const,
      ncdfMap_add_const]
/-- Positive scale invariance of `Papers.arxiv_2303_18079.signalNcdfMap`. -/
theorem signalNcdfMap_const_mul_pos [Fintype V] (X : V → ℝ) (c : ℕ) [NeZero c] (a : ℝ)
    (ha : 0 < a) (x : ℝ) : signalNcdfMap (fun v ↦ a * X v) c (a * x) = signalNcdfMap X c x := by
  rw [signalNcdfMap_def, signalNcdfMap_def, signalMean_const_mul, signalStd_const_mul,
    abs_of_pos ha, ncdfMap_const_mul_pos c a ha]
/-- For `c = 2` and `0 < σ`, values strictly below the mean map to class `0`. -/
theorem ncdfMap_two_lt_mean {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) (hx : x < μ) :
    ncdfMap 2 μ σ x = 0 := by
  rw [ncdfMap_def]; refine roundClass_two_of_mem_Ioo_half ⟨normalCdf_pos hσ x, ?_⟩
  rw [← normalCdf_self hσ (μ := μ)]; exact strictMono_normalCdf hσ hx
/-- For `c = 2` and `0 < σ`, values at or above the mean map to class `1`. -/
theorem ncdfMap_two_ge_mean {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) (hx : μ ≤ x) :
    ncdfMap 2 μ σ x = 1 := by
  rw [ncdfMap_def]; refine roundClass_two_of_mem_Ico_half ⟨?_, normalCdf_lt_one hσ x⟩
  rw [← normalCdf_self hσ (μ := μ)]; exact (strictMono_normalCdf hσ).monotone hx
/-- For `c = 2` and `0 < signalStd X`, values strictly below `signalMean X` map to class `0`. -/
theorem signalNcdfMap_two_lt_mean [Fintype V] {X : V → ℝ} (hσ : 0 < signalStd X)
    (x : ℝ) (hx : x < signalMean X) : signalNcdfMap X 2 x = 0 := ncdfMap_two_lt_mean hσ x hx
/-- For `c = 2` and `0 < signalStd X`, values at or above `signalMean X` map to class `1`. -/
theorem signalNcdfMap_two_ge_mean [Fintype V] {X : V → ℝ} (hσ : 0 < signalStd X)
    (x : ℝ) (hx : signalMean X ≤ x) : signalNcdfMap X 2 x = 1 := ncdfMap_two_ge_mean hσ x hx

end ClassMaps

/-! ### Dispersion Pattern Relative Frequencies, PMF, and Normalized Entropy -/

section PatternEntropy

variable {V W α : Type*}

/-- Relative frequency $p(\pi) = |\{v \in S \mid \mathrm{rows}(v) = \pi\}| / |S|$ of a
dispersion pattern `π` among vertices in `S : Finset V` (totalized to `0` when `S = ∅`). -/
def patternFreq [DecidableEq α] (rows : V → α) (S : Finset V) (π : α) : ℝ :=
  ((S.filter fun v ↦ rows v = π).card : ℝ) / (S.card : ℝ)
/-- Definitional unfolding of `Papers.arxiv_2303_18079.patternFreq`. -/
lemma patternFreq_def [DecidableEq α] (rows : V → α) (S : Finset V) (π : α) :
    patternFreq rows S π = ((S.filter fun v ↦ rows v = π).card : ℝ) / (S.card : ℝ) := by rfl
/-- On the empty vertex set, every pattern frequency is `0`. -/
@[simp, grind =] theorem patternFreq_empty [DecidableEq α] (rows : V → α) (π : α) :
    patternFreq rows ∅ π = 0 := by simp [patternFreq_def]
/-- Relative frequency `Papers.arxiv_2303_18079.patternFreq rows S π` is nonnegative. -/
theorem patternFreq_nonneg [DecidableEq α] (rows : V → α) (S : Finset V) (π : α) :
    0 ≤ patternFreq rows S π := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Relative frequency `Papers.arxiv_2303_18079.patternFreq rows S π` is at most `1`. -/
theorem patternFreq_le_one [DecidableEq α] (rows : V → α) (S : Finset V) (π : α) :
    patternFreq rows S π ≤ 1 := by
  rw [patternFreq_def]
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le S _) (Nat.cast_nonneg _)
/-- On a nonempty finite set `S`, `patternFreq rows S π = 0` iff no `v ∈ S` has `rows v = π`. -/
theorem patternFreq_eq_zero_iff [DecidableEq α] (rows : V → α) {S : Finset V} (hS : S.Nonempty)
    (π : α) : patternFreq rows S π = 0 ↔ ∀ v ∈ S, rows v ≠ π := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [patternFreq_def, div_eq_zero_iff]; simp [hcard, Finset.filter_eq_empty_iff]
/-- On a nonempty finite set `S`, `patternFreq rows S π = 1` iff every `v ∈ S` has `rows v = π`.
-/
theorem patternFreq_eq_one_iff [DecidableEq α] (rows : V → α) {S : Finset V} (hS : S.Nonempty)
    (π : α) : patternFreq rows S π = 1 ↔ ∀ v ∈ S, rows v = π := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [patternFreq_def, div_eq_one_iff_eq hcard]
  constructor
  · intro heq v hv
    have hfilt : S.filter (fun u ↦ rows u = π) = S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by exact_mod_cast heq.ge)
    rw [← hfilt] at hv; exact (Finset.mem_filter.mp hv).2
  · intro hall; rw [Finset.filter_eq_self.mpr hall]
/-- On a nonempty vertex subset `S`, pattern frequencies over a finite pattern type sum to `1`. -/
theorem sum_patternFreq_eq_one [Fintype α] [DecidableEq α] (rows : V → α) {S : Finset V}
    (hS : S.Nonempty) : ∑ π : α, patternFreq rows S π = 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  have hfib := Finset.card_eq_sum_card_fiberwise (f := rows) (s := S)
    (t := (Finset.univ : Finset α)) (fun _ _ ↦ Finset.mem_univ _)
  simp only [patternFreq_def, ← Finset.sum_div, ← Nat.cast_sum, ← hfib]; exact div_self hcard
/-- Mapping a vertex subset along an embedding `e : V ↪ W` pulls pattern frequencies back along
`e`. -/
@[simp, grind =] theorem patternFreq_map_emb [DecidableEq α] (rows : W → α) (e : V ↪ W)
    (S : Finset V) (π : α) : patternFreq rows (S.map e) π = patternFreq (rows ∘ e) S π := by
  have hfilt : (S.map e).filter (fun w ↦ rows w = π) =
      (S.filter fun v ↦ (rows ∘ e) v = π).map e := by
    ext w; simp only [Finset.mem_filter, Finset.mem_map, Function.comp_apply]
    exact ⟨by rintro ⟨⟨v, hv, rfl⟩, hrow⟩; exact ⟨v, ⟨hv, hrow⟩, rfl⟩,
      by rintro ⟨v, ⟨hv, hrow⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, hrow⟩⟩
  rw [patternFreq_def, patternFreq_def, hfilt, Finset.card_map, Finset.card_map]
/-- Reindexing along a vertex bijection preserves `Papers.arxiv_2303_18079.patternFreq` over
`Finset.univ`. -/
@[simp, grind =] theorem patternFreq_univ_comp_equiv [Fintype V] [Fintype W] [DecidableEq α]
    (e : V ≃ W) (rows : W → α) (π : α) :
    patternFreq (rows ∘ e) Finset.univ π = patternFreq rows Finset.univ π := by
  rw [← Finset.map_univ_equiv e, patternFreq_map_emb]; rfl

/-- Probability mass function on `α` induced by the relative pattern frequencies on a nonempty
finite vertex subset `S`. -/
def patternPMF [Fintype α] [DecidableEq α] (rows : V → α) (S : Finset V) (hS : S.Nonempty) :
    PMF α :=
  PMF.ofFintype (fun π ↦ ENNReal.ofReal (patternFreq rows S π)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun π _ ↦ patternFreq_nonneg rows S π,
      sum_patternFreq_eq_one rows hS, ENNReal.ofReal_one]
/-- Definitional unfolding of `Papers.arxiv_2303_18079.patternPMF`. -/
lemma patternPMF_def [Fintype α] [DecidableEq α] (rows : V → α) (S : Finset V)
    (hS : S.Nonempty) :
    patternPMF rows S hS =
      PMF.ofFintype (fun π ↦ ENNReal.ofReal (patternFreq rows S π)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun π _ ↦ patternFreq_nonneg rows S π,
          sum_patternFreq_eq_one rows hS, ENNReal.ofReal_one]) := by rfl
/-- Pointwise `ℝ≥0∞`-evaluation of `Papers.arxiv_2303_18079.patternPMF`. -/
lemma patternPMF_apply [Fintype α] [DecidableEq α] (rows : V → α) (S : Finset V)
    (hS : S.Nonempty) (π : α) :
    patternPMF rows S hS π = ENNReal.ofReal (patternFreq rows S π) := by rfl
/-- Pointwise real-valued mass of `Papers.arxiv_2303_18079.patternPMF` equals
`Papers.arxiv_2303_18079.patternFreq`. -/
@[simp, grind =] theorem patternPMF_apply_toReal [Fintype α] [DecidableEq α] (rows : V → α)
    (S : Finset V) (hS : S.Nonempty) (π : α) :
    (patternPMF rows S hS π).toReal = patternFreq rows S π := by
  rw [patternPMF_apply, ENNReal.toReal_ofReal (patternFreq_nonneg rows S π)]
/-- Mapping a vertex subset along an embedding `e : V ↪ W` pulls
`Papers.arxiv_2303_18079.patternPMF` back along `e`. -/
@[simp, grind =] theorem patternPMF_map_emb [Fintype α] [DecidableEq α] (rows : W → α)
    (e : V ↪ W) (S : Finset V) (hS : S.Nonempty) :
    patternPMF rows (S.map e) (hS.map (f := e)) = patternPMF (rows ∘ e) S hS := by
  ext π; simp only [patternPMF_apply, patternFreq_map_emb]

private theorem patternPMF_eq_pure_iff [Fintype α] [DecidableEq α] (rows : V → α) {S : Finset V}
    (hS : S.Nonempty) (π : α) : patternPMF rows S hS = PMF.pure π ↔ ∀ v ∈ S, rows v = π := by
  constructor
  · intro h
    exact (patternFreq_eq_one_iff rows hS π).mp
      (by simpa using congrArg (fun p : PMF α ↦ (p π).toReal) h)
  · intro hall; ext σ
    by_cases hσ : σ = π
    · subst hσ; simp [patternPMF_apply, (patternFreq_eq_one_iff rows hS σ).mpr hall]
    · have hfreq : patternFreq rows S σ = 0 :=
        (patternFreq_eq_zero_iff rows hS σ).mpr fun v hv ↦ by rw [hall v hv]; exact Ne.symm hσ
      simp [patternPMF_apply, hfreq, hσ]

/-- Normalized Shannon dispersion entropy
$-\frac{1}{\log |\alpha|} \sum_{\pi \in \alpha} p(\pi) \log p(\pi)$ over a vertex subset `S`
(totalized to `0` when `S = ∅` or `|α| ≤ 1`). -/
def normalizedPatternEntropy [Fintype α] [DecidableEq α] (rows : V → α) (S : Finset V) : ℝ :=
  if hS : S.Nonempty then
    InformationTheory.pmfShannonEntropyReal (patternPMF rows S hS) / Real.log (Fintype.card α)
  else 0
/-- Definitional unfolding of `Papers.arxiv_2303_18079.normalizedPatternEntropy`. -/
lemma normalizedPatternEntropy_def [Fintype α] [DecidableEq α] (rows : V → α) (S : Finset V) :
    normalizedPatternEntropy rows S =
      if hS : S.Nonempty then
        InformationTheory.pmfShannonEntropyReal (patternPMF rows S hS) / Real.log (Fintype.card α)
      else 0 := by rfl
/-- On the empty vertex set, `Papers.arxiv_2303_18079.normalizedPatternEntropy` vanishes. -/
@[simp, grind =] theorem normalizedPatternEntropy_empty [Fintype α] [DecidableEq α]
    (rows : V → α) :
    normalizedPatternEntropy rows ∅ = 0 := by simp [normalizedPatternEntropy_def]
/-- Explicit normalized negative-sum formula for
`Papers.arxiv_2303_18079.normalizedPatternEntropy`. -/
theorem normalizedPatternEntropy_eq_neg_sum [Fintype α] [DecidableEq α] (rows : V → α)
    (S : Finset V) :
    normalizedPatternEntropy rows S =
      -(∑ π : α, patternFreq rows S π * Real.log (patternFreq rows S π)) /
        Real.log (Fintype.card α) := by
  by_cases hS : S.Nonempty
  · rw [normalizedPatternEntropy_def, dite_eq_left hS,
      InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun π _ ↦ by
      rw [patternPMF_apply_toReal, Real.negMulLog]; ring
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS; simp
/-- `Papers.arxiv_2303_18079.normalizedPatternEntropy` is nonnegative. -/
theorem normalizedPatternEntropy_nonneg [Fintype α] [DecidableEq α] (rows : V → α)
    (S : Finset V) : 0 ≤ normalizedPatternEntropy rows S := by
  by_cases hS : S.Nonempty
  · rw [normalizedPatternEntropy_def, dite_eq_left hS]
    obtain ⟨v₀, _⟩ := hS
    exact div_nonneg (InformationTheory.pmfShannonEntropyReal_nonneg _)
      (Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨rows v₀⟩)))
  · rw [normalizedPatternEntropy_def, dite_eq_right hS]
/-- `Papers.arxiv_2303_18079.normalizedPatternEntropy` is at most `1`. -/
theorem normalizedPatternEntropy_le_one [Fintype α] [DecidableEq α] (rows : V → α)
    (S : Finset V) : normalizedPatternEntropy rows S ≤ 1 := by
  by_cases hS : S.Nonempty
  · rw [normalizedPatternEntropy_def, dite_eq_left hS]
    obtain ⟨v₀, _⟩ := hS
    exact div_le_one_of_le₀ (InformationTheory.pmfShannonEntropyReal_le_log_card _)
      (Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨rows v₀⟩)))
  · rw [normalizedPatternEntropy_def, dite_eq_right hS]; norm_num
/-- `Papers.arxiv_2303_18079.normalizedPatternEntropy` lies in `[0, 1]`. -/
theorem normalizedPatternEntropy_mem_Icc [Fintype α] [DecidableEq α] (rows : V → α)
    (S : Finset V) : normalizedPatternEntropy rows S ∈ Set.Icc 0 1 :=
  ⟨normalizedPatternEntropy_nonneg rows S, normalizedPatternEntropy_le_one rows S⟩
/-- If `rows` is constant on `S`, then `Papers.arxiv_2303_18079.normalizedPatternEntropy rows S =
0`. -/
theorem normalizedPatternEntropy_eq_zero_of_const [Fintype α] [DecidableEq α] {rows : V → α}
    {S : Finset V} {π : α} (hconst : ∀ v ∈ S, rows v = π) :
    normalizedPatternEntropy rows S = 0 := by
  by_cases hS : S.Nonempty
  · rw [normalizedPatternEntropy_def, dite_eq_left hS,
      (patternPMF_eq_pure_iff rows hS π).mpr hconst,
      InformationTheory.pmfShannonEntropyReal_pure, zero_div]
  · rw [normalizedPatternEntropy_def, dite_eq_right hS]
/-- A globally constant pattern map has zero normalized entropy on any vertex subset `S`. -/
@[simp] theorem normalizedPatternEntropy_const [Fintype α] [DecidableEq α] (π : α)
    (S : Finset V) : normalizedPatternEntropy (fun _ : V ↦ π) S = 0 :=
  normalizedPatternEntropy_eq_zero_of_const fun _ _ ↦ rfl
/-- For `S.Nonempty` and `2 ≤ Fintype.card α`, normalized pattern entropy vanishes if and only if
`rows` is constant on `S`. -/
theorem normalizedPatternEntropy_eq_zero_iff [Fintype α] [DecidableEq α] {rows : V → α}
    {S : Finset V} (hS : S.Nonempty) (hα : 2 ≤ Fintype.card α) :
    normalizedPatternEntropy rows S = 0 ↔ ∃ π : α, ∀ v ∈ S, rows v = π := by
  have hlog_pos : 0 < Real.log (Fintype.card α) := Real.log_pos (by exact_mod_cast hα)
  rw [normalizedPatternEntropy_def, dite_eq_left hS, div_eq_zero_iff]
  simp only [hlog_pos.ne', or_false, InformationTheory.pmfShannonEntropyReal_eq_zero_iff]
  exact exists_congr fun π ↦ patternPMF_eq_pure_iff rows hS π
/-- For `S.Nonempty` and `2 ≤ Fintype.card α`, normalized pattern entropy equals `1` if and only if
`patternPMF rows S hS` is uniform on `α`. -/
theorem normalizedPatternEntropy_eq_one_iff_patternPMF [Fintype α] [DecidableEq α] {rows : V → α}
    {S : Finset V} (hS : S.Nonempty) (hα : 2 ≤ Fintype.card α) :
    normalizedPatternEntropy rows S = 1 ↔
      patternPMF rows S hS = @PMF.uniformFintype α _ (Fintype.card_pos_iff.mp (by omega)) := by
  have hlog_pos : 0 < Real.log (Fintype.card α) := Real.log_pos (by exact_mod_cast hα)
  rw [normalizedPatternEntropy_def, dite_eq_left hS, div_eq_one_iff_eq hlog_pos.ne',
    @InformationTheory.pmfShannonEntropyReal_eq_log_card_iff α _
      (Fintype.card_pos_iff.mp (by omega)) (patternPMF rows S hS)]
/-- For `S.Nonempty` and `2 ≤ Fintype.card α`, normalized pattern entropy equals `1` if and only if
every pattern in `α` has relative frequency `(|α|)⁻¹` on `S`. -/
theorem normalizedPatternEntropy_eq_one_iff [Fintype α] [DecidableEq α] {rows : V → α}
    {S : Finset V} (hS : S.Nonempty) (hα : 2 ≤ Fintype.card α) :
    normalizedPatternEntropy rows S = 1 ↔
      ∀ π : α, patternFreq rows S π = (Fintype.card α : ℝ)⁻¹ := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr (by omega)
  rw [normalizedPatternEntropy_eq_one_iff_patternPMF hS hα, PMF.ext_iff]
  refine forall_congr' fun π ↦ ?_
  rw [patternPMF_apply,
    @PMF.uniformFintype_apply α _ (Fintype.card_pos_iff.mp (by omega)) π,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hcard_pos,
    ENNReal.ofReal_eq_ofReal_iff (patternFreq_nonneg rows S π) (inv_nonneg.mpr hcard_pos.le)]
/-- Mapping `S` along an embedding `e : V ↪ W` leaves
`Papers.arxiv_2303_18079.normalizedPatternEntropy` invariant when `rows' ∘ e = rows`. -/
theorem normalizedPatternEntropy_map_finset [Fintype α] [DecidableEq α] {rows : V → α}
    {rows' : W → α} (e : V ↪ W) (hrows : rows' ∘ e = rows) (S : Finset V) :
    normalizedPatternEntropy rows' (S.map e) = normalizedPatternEntropy rows S := by
  by_cases hS : S.Nonempty
  · rw [normalizedPatternEntropy_def, dite_eq_left (hS.map (f := e)),
      normalizedPatternEntropy_def, dite_eq_left hS, patternPMF_map_emb, hrows]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hS; simp
/-- Reindexing along a vertex bijection preserves
`Papers.arxiv_2303_18079.normalizedPatternEntropy` over `Finset.univ`. -/
@[simp, grind =] theorem normalizedPatternEntropy_univ_comp_equiv [Fintype V] [Fintype W]
    [Fintype α] [DecidableEq α] (e : V ≃ W) (rows : W → α) :
    normalizedPatternEntropy (rows ∘ e) Finset.univ =
      normalizedPatternEntropy rows Finset.univ := by
  rw [← Finset.map_univ_equiv e]
  exact (normalizedPatternEntropy_map_finset e.toEmbedding rfl Finset.univ).symm

end PatternEntropy

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: the nonconstant signal `![0, 2]` has mean `1`, variance `1`,
standard deviation `1 > 0`, and binary NCDF map separating values below and above `1`. -/
theorem exists_signalNcdfMap_two_witness :
    ∃ X : Fin 2 → ℝ, signalMean X = 1 ∧ signalVar X = 1 ∧ 0 < signalStd X ∧
      signalNcdfMap X 2 0 = 0 ∧ signalNcdfMap X 2 1 = 1 ∧ signalNcdfMap X 2 2 = 1 := by
  let X : Fin 2 → ℝ := ![0, 2]
  have hm : signalMean X = 1 := by rw [signalMean_def]; norm_num [X, Fin.sum_univ_two]
  have hv : signalVar X = 1 := by rw [signalVar_def, hm]; norm_num [X, Fin.sum_univ_two]
  have hs : 0 < signalStd X := (signalStd_pos_iff X).mpr ⟨0, 1, by norm_num [X]⟩
  exact ⟨X, hm, hv, hs, signalNcdfMap_two_lt_mean hs 0 (by rw [hm]; norm_num),
    signalNcdfMap_two_ge_mean hs 1 (by rw [hm]),
    signalNcdfMap_two_ge_mean hs 2 (by rw [hm]; norm_num)⟩

/-- Non-vacuity witness on `Fin 2`: a balanced pattern assignment attains normalized entropy `1`
whereas a constant assignment attains `0`. -/
theorem exists_normalizedPatternEntropy_zero_and_one :
    normalizedPatternEntropy (fun _ : Fin 2 ↦ (0 : Fin 2)) Finset.univ = 0 ∧
      normalizedPatternEntropy (fun i : Fin 2 ↦ i) Finset.univ = 1 := by
  refine ⟨normalizedPatternEntropy_const 0 _, ?_⟩
  refine (normalizedPatternEntropy_eq_one_iff (V := Fin 2) (α := Fin 2)
    Finset.univ_nonempty (by norm_num)).mpr fun π ↦ ?_
  have hc : (Finset.univ.filter fun v : Fin 2 ↦ v = π).card = 1 := by fin_cases π <;> decide
  rw [patternFreq_def, hc, Finset.card_univ, Fintype.card_fin]; norm_num

end Witnesses

end Papers.arxiv_2303_18079

end
