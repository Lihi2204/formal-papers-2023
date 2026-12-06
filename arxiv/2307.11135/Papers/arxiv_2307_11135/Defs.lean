module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. M Rashid, Feras Bani-Ahmad, "An
   estimate for the numerical radius of the Hilbert space operators and a numerical radius
   inequality", arXiv:2307.11135 (v1), https://arxiv.org/abs/2307.11135. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.PositiveOperator.KuboAndo
public import PaperLib.Analysis.PositiveOperator.Superquadratic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# Shared Operator Families and Remainder Functionals for `arXiv:2307.11135v1`

This module defines the scalar refinement constants, unit-sphere convexity and dispersion
remainder functionals, and mixed-Schwarz positive operator families shared across the
formalization of M. H. M. Rashid and Feras Bani-Ahmad, *An estimate for the numerical radius of
the Hilbert space operators and a numerical radius inequality* (`arXiv:2307.11135v1`,
`MOHD-1.tex`), together with their algebraic, positivity, and infimum API under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2307.11135».furuichiGamma`: midpoint Kantorovich-type scalar refinement factor
  `(1 - (1 / 8) * (1 - (M' / m')⁻¹) ^ 2)⁻¹`, with `one_le_furuichiGamma`, `furuichiGamma_pos`,
  and separated arithmetic-geometric mean bound `furuichiGamma_mul_sqrt_le_arithMean`.
* `Papers.«arxiv-2307.11135».midpointConvexityGap`,
  `Papers.«arxiv-2307.11135».midpointConvexityGapInf`: unit-sphere midpoint convexity remainder
  functional `γ(ψ)` on pairs of positive operators and its sphere infimum.
* `Papers.«arxiv-2307.11135».superquadraticModulusDispersion`,
  `Papers.«arxiv-2307.11135».superquadraticModulusDispersionInf`,
  `Papers.«arxiv-2307.11135».rpowModulusDispersion`,
  `Papers.«arxiv-2307.11135».rpowModulusDispersionInf`: unit-sphere spectral-dispersion
  remainders for superquadratic and power numerical-radius inequalities.
* `Papers.«arxiv-2307.11135».youngPowerGap`, `Papers.«arxiv-2307.11135».youngPowerGapInf`,
  `Papers.«arxiv-2307.11135».higherYoungPowerGap`,
  `Papers.«arxiv-2307.11135».higherYoungPowerGapInf`: Kittaneh–Manasrah Young-refinement
  remainder functionals `ψ(ξ)` and `η(ξ)` for operator power sums.
* `Papers.«arxiv-2307.11135».mixedSchwarzLeftOp`,
  `Papers.«arxiv-2307.11135».mixedSchwarzRightOp`,
  `Papers.«arxiv-2307.11135».mixedSchwarzPowerLeftOp`,
  `Papers.«arxiv-2307.11135».mixedSchwarzPowerRightOp`,
  `Papers.«arxiv-2307.11135».mixedSchwarzGap`, `Papers.«arxiv-2307.11135».mixedSchwarzGapInf`,
  `Papers.«arxiv-2307.11135».higherMixedSchwarzGap`,
  `Papers.«arxiv-2307.11135».higherMixedSchwarzGapInf`: positive operator families `S_{i,j}`,
  `T_{i,j}` and mixed-Schwarz remainder functionals `ρ(ξ)` and `ω(ξ)`.

## Source correspondence

`MOHD-1.tex`:
- Theorem 2.16 and Corollary 2.17 (`MOHD-1.tex:457-485`) → `furuichiGamma`,
  `furuichiGamma_mul_sqrt_le_arithMean`.
- Theorem 2.18 and Corollaries 2.19–2.21 (`MOHD-1.tex:487-595`) →
  `midpointConvexityGap`, `midpointConvexityGapInf`.
- Theorem 2.22 and Corollary 2.23 (`MOHD-1.tex:607-640`) →
  `superquadraticModulusDispersion`, `superquadraticModulusDispersionInf`,
  `rpowModulusDispersion`, `rpowModulusDispersionInf`.
- Theorems 3.9–3.10 and Corollary 3.11 (`MOHD-1.tex:766-840`) →
  `youngPowerGap`, `youngPowerGapInf`, `higherYoungPowerGap`, `higherYoungPowerGapInf`.
- Theorems 3.13, 3.17 and Corollaries 3.14–3.16, 3.18 (`MOHD-1.tex:856-971`) →
  `mixedSchwarzLeftOp`, `mixedSchwarzRightOp`, `mixedSchwarzPowerLeftOp`,
  `mixedSchwarzPowerRightOp`, `mixedSchwarzGap`, `mixedSchwarzGapInf`,
  `higherMixedSchwarzGap`, `higherMixedSchwarzGapInf`.

## Formalization notes

* In Theorem 2.16 (`MOHD-1.tex:460, 482-483`), the Furuichi separation condition from
  Corollary 2.17 (`0 < σ ≤ m' < M' ≤ τ` or swapped) is written as an outer sandwich
  `0 < m' ≤ min{σ, τ} ≤ max{σ, τ} ≤ M'`, which fails whenever `m' < M'` and `σ = τ ∈ [m', M']`
  (see `exists_furuichiGamma_mul_sqrt_gt_arithMean_of_lt`). `furuichiGamma_mul_sqrt_le_arithMean`
  records the sharp separated inequality `0 ≤ min σ τ ≤ m' ≤ M' ≤ max σ τ`.
* In Theorem 3.9 (`MOHD-1.tex:774`), the displayed definition of `ψ(ξ)` has an extra delimiter
  and omits the exponent `2` on `|(D_i C_i^{m-j})^*|`, whereas the proof (`MOHD-1.tex:786, 791`)
  uses `⟨|(D_i C_i^{m-j})^*|^2 ξ, ξ⟩^{q/2}`; `youngPowerGap` formalizes the proof-consistent
  square-modulus form.
-/

public section

namespace Papers.arxiv_2307_11135

open scoped InnerProductSpace InnerProduct

/-! ### Scalar Furuichi Midpoint Refinement Constant -/

section FuruichiGamma

/-- Midpoint Kantorovich-type scalar refinement constant
`(1 - (1 / 8) * (1 - (M' / m')⁻¹) ^ 2)⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def furuichiGamma (m' M' : ℝ) : ℝ :=
  (1 - (1 / 8 : ℝ) * (1 - (M' / m')⁻¹) ^ 2)⁻¹

theorem furuichiGamma_def :
    furuichiGamma = fun m' M' : ℝ ↦ (1 - (1 / 8 : ℝ) * (1 - (M' / m')⁻¹) ^ 2)⁻¹ := by
  rfl

@[simp]
theorem furuichiGamma_apply (m' M' : ℝ) :
    furuichiGamma m' M' = (1 - (1 / 8 : ℝ) * (1 - (M' / m')⁻¹) ^ 2)⁻¹ := by
  rfl

/-- At equal nonzero bounds `m' = M'`, the Furuichi refinement factor equals `1`. -/
theorem furuichiGamma_self {m' : ℝ} (hm : m' ≠ 0) : furuichiGamma m' m' = 1 := by
  simp [hm]

/-- For `0 < m' ≤ M'`, the Furuichi refinement factor satisfies `1 ≤ furuichiGamma m' M'`. -/
theorem one_le_furuichiGamma {m' M' : ℝ} (hm' : 0 < m') (hM' : m' ≤ M') :
    1 ≤ furuichiGamma m' M' := by
  rw [furuichiGamma_apply, inv_div]
  have hM'_pos : 0 < M' := hm'.trans_le hM'
  have hdiv_pos : 0 < m' / M' := div_pos hm' hM'_pos
  have hdiv_le : m' / M' ≤ 1 := (div_le_one hM'_pos).mpr hM'
  have hsub_nn : 0 ≤ 1 - m' / M' := sub_nonneg.mpr hdiv_le
  have hsub_lt : 1 - m' / M' < 1 := sub_lt_self 1 hdiv_pos
  have hsq_lt : (1 - m' / M') ^ 2 < 1 := by
    nlinarith
  have hdenom_pos : 0 < 1 - (1 / 8 : ℝ) * (1 - m' / M') ^ 2 := by
    linarith
  have hdenom_le : 1 - (1 / 8 : ℝ) * (1 - m' / M') ^ 2 ≤ 1 := by
    have hsq_nn : 0 ≤ (1 - m' / M') ^ 2 := sq_nonneg _
    linarith
  exact (one_le_inv₀ hdenom_pos).mpr hdenom_le

/-- For `0 < m' ≤ M'`, `furuichiGamma m' M'` is strictly positive. -/
theorem furuichiGamma_pos {m' M' : ℝ} (hm' : 0 < m') (hM' : m' ≤ M') :
    0 < furuichiGamma m' M' :=
  zero_lt_one.trans_le (one_le_furuichiGamma hm' hM')

/-- Separated scalar Furuichi refinement of the arithmetic-geometric mean inequality: whenever
`0 < m' ≤ M'` separates `0 ≤ min σ τ ≤ m'` from `M' ≤ max σ τ`,
`furuichiGamma m' M' * √(σ * τ) ≤ (σ + τ) / 2`. -/
theorem furuichiGamma_mul_sqrt_le_arithMean {m' M' σ τ : ℝ}
    (hm' : 0 < m') (hm'M' : m' ≤ M') (hnn : 0 ≤ min σ τ)
    (hmin : min σ τ ≤ m') (hmax : M' ≤ max σ τ) :
    furuichiGamma m' M' * √(σ * τ) ≤ (σ + τ) / 2 := by
  have hσ_nn : 0 ≤ σ := hnn.trans (min_le_left σ τ)
  have hτ_nn : 0 ≤ τ := hnn.trans (min_le_right σ τ)
  rcases eq_or_lt_of_le hnn with hmin_zero | hmin_pos
  · have hmul_zero : σ * τ = 0 := by
      rcases min_choice σ τ with hmin_eq | hmin_eq
      · rw [← hmin_eq, ← hmin_zero, zero_mul]
      · rw [← hmin_eq, ← hmin_zero, mul_zero]
    rw [hmul_zero, Real.sqrt_zero, mul_zero]
    linarith
  · rcases eq_or_lt_of_le hm'M' with rfl | hm'_lt_M'
    · rw [furuichiGamma_self hm'.ne', one_mul]
      have hsq : 0 ≤ (√σ - √τ) ^ 2 := sq_nonneg _
      have hexpand : (√σ - √τ) ^ 2 = σ + τ - 2 * √(σ * τ) := by
        rw [sub_sq, Real.sq_sqrt hσ_nn, Real.sq_sqrt hτ_nn, mul_assoc 2 (√σ) (√τ),
          ← Real.sqrt_mul hσ_nn]
        ring
      linarith
    · rcases le_total σ τ with hστ | hτσ
      · have hσ_pos : 0 < σ := by rwa [min_eq_left hστ] at hmin_pos
        have hσm' : σ ≤ m' := by rwa [min_eq_left hστ] at hmin
        have hM'τ : M' ≤ τ := by rwa [max_eq_right hστ] at hmax
        have h := Real.sqrt_mul_le_arithMean_furuichi hσ_pos hσm' hm'_lt_M' hM'τ
        rwa [one_div (M' / m')] at h
      · have hτ_pos : 0 < τ := by rwa [min_eq_right hτσ] at hmin_pos
        have hτm' : τ ≤ m' := by rwa [min_eq_right hτσ] at hmin
        have hM'σ : M' ≤ σ := by rwa [max_eq_left hτσ] at hmax
        have h := Real.sqrt_mul_le_arithMean_furuichi hτ_pos hτm' hm'_lt_M' hM'σ
        rw [one_div (M' / m'), mul_comm τ σ, add_comm τ σ] at h
        exact h

/-- Whenever `0 < m' < M'`, the midpoint pair `σ = τ = (m' + M') / 2` lies strictly inside
`(m', M')` and violates `furuichiGamma m' M' * √(σ * τ) ≤ (σ + τ) / 2`. -/
theorem exists_furuichiGamma_mul_sqrt_gt_arithMean_of_lt {m' M' : ℝ}
    (hm' : 0 < m') (hm'M' : m' < M') :
    ∃ σ τ : ℝ, m' < σ ∧ σ = τ ∧ τ < M' ∧
      (σ + τ) / 2 < furuichiGamma m' M' * √(σ * τ) := by
  refine ⟨(m' + M') / 2, (m' + M') / 2, by linarith, rfl, by linarith, ?_⟩
  have hmid_pos : 0 < (m' + M') / 2 := by linarith
  have hM'_pos : 0 < M' := hm'.trans hm'M'
  have hdiv_pos : 0 < m' / M' := div_pos hm' hM'_pos
  have hdiv_lt : m' / M' < 1 := (div_lt_one hM'_pos).mpr hm'M'
  have hsub_pos : 0 < 1 - m' / M' := sub_pos.mpr hdiv_lt
  have hsub_lt : 1 - m' / M' < 1 := sub_lt_self 1 hdiv_pos
  have hsq_pos : 0 < (1 - m' / M') ^ 2 := sq_pos_of_pos hsub_pos
  have hsq_lt : (1 - m' / M') ^ 2 < 1 := by nlinarith
  have hdenom_pos : 0 < 1 - (1 / 8 : ℝ) * (1 - m' / M') ^ 2 := by linarith
  have hdenom_lt : 1 - (1 / 8 : ℝ) * (1 - m' / M') ^ 2 < 1 := by linarith
  have hgt_one : 1 < furuichiGamma m' M' := by
    rw [furuichiGamma_apply, inv_div]
    exact (one_lt_inv₀ hdenom_pos).mpr hdenom_lt
  rw [← sq, Real.sqrt_sq hmid_pos.le]
  have hmean : ((m' + M') / 2 + (m' + M') / 2) / 2 = (m' + M') / 2 := by ring
  rw [hmean]
  nlinarith

end FuruichiGamma

/-! ### Unit-Sphere Midpoint Convexity Remainder -/

section MidpointConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise midpoint convexity remainder
`ψ(re ⟪ξ, X ξ⟫) + ψ(re ⟪ξ, Y ξ⟫) - 2 ψ((re ⟪ξ, X ξ⟫ + re ⟪ξ, Y ξ⟫) / 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def midpointConvexityGap (ψ : ℝ → ℝ) (X Y : H →L[ℂ] H) (ξ : H) : ℝ :=
  ψ (RCLike.re ⟪ξ, X ξ⟫_ℂ) + ψ (RCLike.re ⟪ξ, Y ξ⟫_ℂ) -
    2 * ψ ((RCLike.re ⟪ξ, X ξ⟫_ℂ + RCLike.re ⟪ξ, Y ξ⟫_ℂ) / 2)

theorem midpointConvexityGap_def (ψ : ℝ → ℝ) (X Y : H →L[ℂ] H) :
    midpointConvexityGap ψ X Y = fun ξ ↦
      ψ (RCLike.re ⟪ξ, X ξ⟫_ℂ) + ψ (RCLike.re ⟪ξ, Y ξ⟫_ℂ) -
        2 * ψ ((RCLike.re ⟪ξ, X ξ⟫_ℂ + RCLike.re ⟪ξ, Y ξ⟫_ℂ) / 2) := by
  rfl

@[simp]
theorem midpointConvexityGap_apply (ψ : ℝ → ℝ) (X Y : H →L[ℂ] H) (ξ : H) :
    midpointConvexityGap ψ X Y ξ =
      ψ (RCLike.re ⟪ξ, X ξ⟫_ℂ) + ψ (RCLike.re ⟪ξ, Y ξ⟫_ℂ) -
        2 * ψ ((RCLike.re ⟪ξ, X ξ⟫_ℂ + RCLike.re ⟪ξ, Y ξ⟫_ℂ) / 2) := by
  rfl

/-- Symmetry of `midpointConvexityGap` in the two operators `X` and `Y`. -/
theorem midpointConvexityGap_comm (ψ : ℝ → ℝ) (X Y : H →L[ℂ] H) (ξ : H) :
    midpointConvexityGap ψ X Y ξ = midpointConvexityGap ψ Y X ξ := by
  simp only [midpointConvexityGap_apply, add_comm]

/-- Infimum of `midpointConvexityGap ψ X Y` over the unit sphere `Metric.sphere 0 1`. -/
@[nolint defsWithUnderscore]
noncomputable def midpointConvexityGapInf (ψ : ℝ → ℝ) (X Y : H →L[ℂ] H) : ℝ :=
  sInf (midpointConvexityGap ψ X Y '' Metric.sphere (0 : H) 1)

theorem midpointConvexityGapInf_def (ψ : ℝ → ℝ) (X Y : H →L[ℂ] H) :
    midpointConvexityGapInf ψ X Y =
      sInf (midpointConvexityGap ψ X Y '' Metric.sphere (0 : H) 1) := by
  rfl

/-- Symmetry of `midpointConvexityGapInf` in the two operators `X` and `Y`. -/
theorem midpointConvexityGapInf_comm (ψ : ℝ → ℝ) (X Y : H →L[ℂ] H) :
    midpointConvexityGapInf ψ X Y = midpointConvexityGapInf ψ Y X := by
  rw [midpointConvexityGapInf_def, midpointConvexityGapInf_def]
  congr 1
  ext y
  simp only [Set.mem_image, midpointConvexityGap_comm ψ X Y]

/-- On a unit vector `‖ξ‖ = 1`, the real part of the quadratic form of `c • 1` equals `c`. -/
theorem re_inner_real_smul_one (c : ℝ) {ξ : H} (hξ : ‖ξ‖ = 1) :
    RCLike.re ⟪ξ, (c • (1 : H →L[ℂ] H)) ξ⟫_ℂ = c := by
  rw [← Complex.coe_smul, smul_apply, one_apply_eq_self, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hξ]
  simp

/-- Compatibility with the nested unit-vector inner-product expression for the scalar midpoint
multiple of the identity operator when `‖ξ‖ = 1`. -/
theorem re_inner_midpoint_smul_one (X Y : H →L[ℂ] H) {ξ : H} (hξ : ‖ξ‖ = 1) :
    RCLike.re ⟪ξ, (((RCLike.re ⟪ξ, X ξ⟫_ℂ + RCLike.re ⟪ξ, Y ξ⟫_ℂ) / 2) •
      (1 : H →L[ℂ] H)) ξ⟫_ℂ =
      (RCLike.re ⟪ξ, X ξ⟫_ℂ + RCLike.re ⟪ξ, Y ξ⟫_ℂ) / 2 :=
  re_inner_real_smul_one _ hξ

/-- Real part of the quadratic form of the operator arithmetic mean `(1 / 2) • (X + Y)`. -/
theorem re_inner_half_smul_add (X Y : H →L[ℂ] H) (ξ : H) :
    RCLike.re ⟪ξ, ((1 / 2 : ℝ) • (X + Y)) ξ⟫_ℂ =
      (RCLike.re ⟪ξ, X ξ⟫_ℂ + RCLike.re ⟪ξ, Y ξ⟫_ℂ) / 2 := by
  rw [← Complex.coe_smul, smul_apply, add_apply, inner_smul_right, inner_add_right]
  simp [div_eq_inv_mul]

/-- Rewriting `midpointConvexityGap` on unit vectors via the nested scalar-identity quadratic
form. -/
theorem midpointConvexityGap_eq_nested_inner (ψ : ℝ → ℝ) (X Y : H →L[ℂ] H)
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    midpointConvexityGap ψ X Y ξ =
      ψ (RCLike.re ⟪ξ, X ξ⟫_ℂ) + ψ (RCLike.re ⟪ξ, Y ξ⟫_ℂ) -
        2 * ψ (RCLike.re ⟪ξ, (((RCLike.re ⟪ξ, X ξ⟫_ℂ + RCLike.re ⟪ξ, Y ξ⟫_ℂ) / 2) •
          (1 : H →L[ℂ] H)) ξ⟫_ℂ) := by
  rw [re_inner_midpoint_smul_one X Y hξ, midpointConvexityGap_apply]

/-- Rewriting `midpointConvexityGap` via the operator midpoint `(1 / 2) • (X + Y)`. -/
theorem midpointConvexityGap_eq_half_smul_add (ψ : ℝ → ℝ) (X Y : H →L[ℂ] H) (ξ : H) :
    midpointConvexityGap ψ X Y ξ =
      ψ (RCLike.re ⟪ξ, X ξ⟫_ℂ) + ψ (RCLike.re ⟪ξ, Y ξ⟫_ℂ) -
        2 * ψ (RCLike.re ⟪ξ, ((1 / 2 : ℝ) • (X + Y)) ξ⟫_ℂ) := by
  rw [re_inner_half_smul_add, midpointConvexityGap_apply]

private lemma re_inner_nonneg_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) (ξ : H) :
    0 ≤ RCLike.re ⟪ξ, P ξ⟫_ℂ := by
  have h := (ContinuousLinearMap.le_def.mp hP).re_inner_nonneg_right ξ
  simpa using h

/-- For positive operators `0 ≤ X`, `0 ≤ Y` and `ψ` convex on `[0, ∞)`, the midpoint convexity
remainder `midpointConvexityGap ψ X Y ξ` is nonnegative at every vector `ξ`. -/
theorem midpointConvexityGap_nonneg {ψ : ℝ → ℝ} {X Y : H →L[ℂ] H}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hψ : ConvexOn ℝ (Set.Ici 0) ψ) (ξ : H) :
    0 ≤ midpointConvexityGap ψ X Y ξ := by
  rw [midpointConvexityGap_apply]
  have ha : RCLike.re ⟪ξ, X ξ⟫_ℂ ∈ Set.Ici (0 : ℝ) := re_inner_nonneg_of_nonneg hX ξ
  have hb : RCLike.re ⟪ξ, Y ξ⟫_ℂ ∈ Set.Ici (0 : ℝ) := re_inner_nonneg_of_nonneg hY ξ
  have hmid := hψ.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hmid
  have harg : (1 / 2 : ℝ) * RCLike.re ⟪ξ, X ξ⟫_ℂ + (1 / 2 : ℝ) * RCLike.re ⟪ξ, Y ξ⟫_ℂ =
      (RCLike.re ⟪ξ, X ξ⟫_ℂ + RCLike.re ⟪ξ, Y ξ⟫_ℂ) / 2 := by ring
  rw [harg] at hmid
  linarith

/-- For `0 ≤ X`, `0 ≤ Y`, and `ψ` convex on `[0, ∞)`, the image of the unit sphere under
`midpointConvexityGap ψ X Y` is bounded below. -/
theorem bddBelow_image_midpointConvexityGap {ψ : ℝ → ℝ} {X Y : H →L[ℂ] H}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hψ : ConvexOn ℝ (Set.Ici 0) ψ) :
    BddBelow (midpointConvexityGap ψ X Y '' Metric.sphere (0 : H) 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ξ, -, rfl⟩
  exact midpointConvexityGap_nonneg hX hY hψ ξ

/-- On any unit vector `‖ξ‖ = 1`, `midpointConvexityGapInf ψ X Y` is bounded above by the
pointwise value `midpointConvexityGap ψ X Y ξ`. -/
theorem midpointConvexityGapInf_le {ψ : ℝ → ℝ} {X Y : H →L[ℂ] H}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hψ : ConvexOn ℝ (Set.Ici 0) ψ) {ξ : H} (hξ : ‖ξ‖ = 1) :
    midpointConvexityGapInf ψ X Y ≤ midpointConvexityGap ψ X Y ξ := by
  rw [midpointConvexityGapInf_def]
  exact csInf_le (bddBelow_image_midpointConvexityGap hX hY hψ) ⟨ξ, by simp [hξ], rfl⟩

/-- For `0 ≤ X`, `0 ≤ Y`, and `ψ` convex on `[0, ∞)`, `0 ≤ midpointConvexityGapInf ψ X Y`. -/
theorem midpointConvexityGapInf_nonneg {ψ : ℝ → ℝ} {X Y : H →L[ℂ] H}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hψ : ConvexOn ℝ (Set.Ici 0) ψ) :
    0 ≤ midpointConvexityGapInf ψ X Y := by
  rw [midpointConvexityGapInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ξ, -, rfl⟩
  exact midpointConvexityGap_nonneg hX hY hψ ξ

end MidpointConvexity

/-! ### Superquadratic and Power Unit-Sphere Dispersion Remainders -/

section SuperquadraticDispersion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pointwise spectral-dispersion remainder
`‖cfc (fun t ↦ √(ψ t)) (CFC.abs (A.modulus - ‖A‖ • 1)) ξ‖ ^ 2` for superquadratic numerical-radius
estimates. -/
@[nolint defsWithUnderscore]
noncomputable def superquadraticModulusDispersion (ψ : ℝ → ℝ) (A : H →L[ℂ] H) (ξ : H) : ℝ :=
  ‖cfc (fun t ↦ √(ψ t)) (CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H))) ξ‖ ^ 2

theorem superquadraticModulusDispersion_def (ψ : ℝ → ℝ) (A : H →L[ℂ] H) :
    superquadraticModulusDispersion ψ A = fun ξ ↦
      ‖cfc (fun t ↦ √(ψ t)) (CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H))) ξ‖ ^ 2 := by
  rfl

@[simp]
theorem superquadraticModulusDispersion_apply (ψ : ℝ → ℝ) (A : H →L[ℂ] H) (ξ : H) :
    superquadraticModulusDispersion ψ A ξ =
      ‖cfc (fun t ↦ √(ψ t)) (CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H))) ξ‖ ^ 2 := by
  rfl

/-- Nonnegativity of `superquadraticModulusDispersion ψ A ξ`. -/
theorem superquadraticModulusDispersion_nonneg (ψ : ℝ → ℝ) (A : H →L[ℂ] H) (ξ : H) :
    0 ≤ superquadraticModulusDispersion ψ A ξ := by
  rw [superquadraticModulusDispersion_apply]
  exact sq_nonneg _

/-- Unit-sphere infimum of `superquadraticModulusDispersion ψ A`. -/
@[nolint defsWithUnderscore]
noncomputable def superquadraticModulusDispersionInf (ψ : ℝ → ℝ) (A : H →L[ℂ] H) : ℝ :=
  sInf (superquadraticModulusDispersion ψ A '' Metric.sphere (0 : H) 1)

theorem superquadraticModulusDispersionInf_def (ψ : ℝ → ℝ) (A : H →L[ℂ] H) :
    superquadraticModulusDispersionInf ψ A =
      sInf (superquadraticModulusDispersion ψ A '' Metric.sphere (0 : H) 1) := by
  rfl

/-- Lower-boundedness of the unit-sphere image of `superquadraticModulusDispersion ψ A`. -/
theorem bddBelow_image_superquadraticModulusDispersion (ψ : ℝ → ℝ) (A : H →L[ℂ] H) :
    BddBelow (superquadraticModulusDispersion ψ A '' Metric.sphere (0 : H) 1) :=
  ⟨0, by rintro _ ⟨ξ, -, rfl⟩; exact superquadraticModulusDispersion_nonneg ψ A ξ⟩

/-- Sphere-infimum bound `superquadraticModulusDispersionInf ψ A ≤
superquadraticModulusDispersion ψ A ξ` for unit vectors `‖ξ‖ = 1`. -/
theorem superquadraticModulusDispersionInf_le (ψ : ℝ → ℝ) (A : H →L[ℂ] H)
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    superquadraticModulusDispersionInf ψ A ≤ superquadraticModulusDispersion ψ A ξ := by
  rw [superquadraticModulusDispersionInf_def]
  exact csInf_le (bddBelow_image_superquadraticModulusDispersion ψ A) ⟨ξ, by simp [hξ], rfl⟩

/-- Nonnegativity of `superquadraticModulusDispersionInf ψ A`. -/
theorem superquadraticModulusDispersionInf_nonneg (ψ : ℝ → ℝ) (A : H →L[ℂ] H) :
    0 ≤ superquadraticModulusDispersionInf ψ A := by
  rw [superquadraticModulusDispersionInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ξ, -, rfl⟩
  exact superquadraticModulusDispersion_nonneg ψ A ξ

/-- Identification of `superquadraticModulusDispersionInf ψ A` with the subtype `iInf` over
`Metric.sphere (0 : H) 1`. -/
theorem superquadraticModulusDispersionInf_eq_iInf (ψ : ℝ → ℝ) (A : H →L[ℂ] H) :
    superquadraticModulusDispersionInf ψ A =
      ⨅ x : Metric.sphere (0 : H) 1,
        ‖cfc (fun t ↦ √(ψ t)) (CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H))) (x : H)‖ ^ 2 := by
  rw [superquadraticModulusDispersionInf_def, sInf_image', superquadraticModulusDispersion_def]

/-- Pointwise power spectral-dispersion remainder
`‖(CFC.abs (A.modulus - ‖A‖ • 1) ^ (r / 2)) ξ‖ ^ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def rpowModulusDispersion (r : ℝ) (A : H →L[ℂ] H) (ξ : H) : ℝ :=
  ‖(CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H)) ^ (r / 2)) ξ‖ ^ 2

theorem rpowModulusDispersion_def (r : ℝ) (A : H →L[ℂ] H) :
    rpowModulusDispersion r A = fun ξ ↦
      ‖(CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H)) ^ (r / 2)) ξ‖ ^ 2 := by
  rfl

@[simp]
theorem rpowModulusDispersion_apply (r : ℝ) (A : H →L[ℂ] H) (ξ : H) :
    rpowModulusDispersion r A ξ =
      ‖(CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H)) ^ (r / 2)) ξ‖ ^ 2 := by
  rfl

/-- Nonnegativity of `rpowModulusDispersion r A ξ`. -/
theorem rpowModulusDispersion_nonneg (r : ℝ) (A : H →L[ℂ] H) (ξ : H) :
    0 ≤ rpowModulusDispersion r A ξ := by
  rw [rpowModulusDispersion_apply]
  exact sq_nonneg _

/-- Unit-sphere infimum of `rpowModulusDispersion r A`. -/
@[nolint defsWithUnderscore]
noncomputable def rpowModulusDispersionInf (r : ℝ) (A : H →L[ℂ] H) : ℝ :=
  sInf (rpowModulusDispersion r A '' Metric.sphere (0 : H) 1)

theorem rpowModulusDispersionInf_def (r : ℝ) (A : H →L[ℂ] H) :
    rpowModulusDispersionInf r A =
      sInf (rpowModulusDispersion r A '' Metric.sphere (0 : H) 1) := by
  rfl

/-- Lower-boundedness of the unit-sphere image of `rpowModulusDispersion r A`. -/
theorem bddBelow_image_rpowModulusDispersion (r : ℝ) (A : H →L[ℂ] H) :
    BddBelow (rpowModulusDispersion r A '' Metric.sphere (0 : H) 1) :=
  ⟨0, by rintro _ ⟨ξ, -, rfl⟩; exact rpowModulusDispersion_nonneg r A ξ⟩

/-- Sphere-infimum bound `rpowModulusDispersionInf r A ≤ rpowModulusDispersion r A ξ` for unit
vectors `‖ξ‖ = 1`. -/
theorem rpowModulusDispersionInf_le (r : ℝ) (A : H →L[ℂ] H) {ξ : H} (hξ : ‖ξ‖ = 1) :
    rpowModulusDispersionInf r A ≤ rpowModulusDispersion r A ξ := by
  rw [rpowModulusDispersionInf_def]
  exact csInf_le (bddBelow_image_rpowModulusDispersion r A) ⟨ξ, by simp [hξ], rfl⟩

/-- Nonnegativity of `rpowModulusDispersionInf r A`. -/
theorem rpowModulusDispersionInf_nonneg (r : ℝ) (A : H →L[ℂ] H) :
    0 ≤ rpowModulusDispersionInf r A := by
  rw [rpowModulusDispersionInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ξ, -, rfl⟩
  exact rpowModulusDispersion_nonneg r A ξ

/-- Identification of `rpowModulusDispersionInf r A` with the subtype `iInf` over
`Metric.sphere (0 : H) 1`. -/
theorem rpowModulusDispersionInf_eq_iInf (r : ℝ) (A : H →L[ℂ] H) :
    rpowModulusDispersionInf r A =
      ⨅ x : Metric.sphere (0 : H) 1,
        ‖(CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H)) ^ (r / 2)) (x : H)‖ ^ 2 := by
  rw [rpowModulusDispersionInf_def, sInf_image', rpowModulusDispersion_def]

/-- Specialization of `superquadraticModulusDispersion` to `ψ(t) = t ^ r`. -/
theorem superquadraticModulusDispersion_rpow (r : ℝ) (A : H →L[ℂ] H) (ξ : H) :
    superquadraticModulusDispersion (fun t ↦ t ^ r) A ξ = rpowModulusDispersion r A ξ := by
  rw [superquadraticModulusDispersion_apply, rpowModulusDispersion_apply]
  set S : H →L[ℂ] H := CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H))
  have hS : 0 ≤ S := CFC.abs_nonneg _
  have hcfc : cfc (fun t : ℝ ↦ √(t ^ r)) S = S ^ (r / 2) := by
    rw [CFC.rpow_eq_cfc_real hS]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hS ht
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht0, mul_one_div]
  rw [hcfc]

/-- Specialization of `superquadraticModulusDispersionInf` to `ψ(t) = t ^ r`. -/
theorem superquadraticModulusDispersionInf_rpow (r : ℝ) (A : H →L[ℂ] H) :
    superquadraticModulusDispersionInf (fun t ↦ t ^ r) A = rpowModulusDispersionInf r A := by
  rw [superquadraticModulusDispersionInf_def, rpowModulusDispersionInf_def]
  congr 1
  ext y
  simp only [Set.mem_image, superquadraticModulusDispersion_rpow r A]

/-- Quadratic case `r = 2` of `rpowModulusDispersion`. -/
theorem rpowModulusDispersion_two (A : H →L[ℂ] H) (ξ : H) :
    rpowModulusDispersion 2 A ξ =
      ‖CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H)) ξ‖ ^ 2 := by
  rw [rpowModulusDispersion_apply, div_self two_ne_zero]
  have hS : 0 ≤ CFC.abs (A.modulus - ‖A‖ • (1 : H →L[ℂ] H)) := CFC.abs_nonneg _
  rw [CFC.rpow_one _ hS]

end SuperquadraticDispersion

/-! ### Section 3 Young-Refinement Remainder Functionals -/

section YoungPowerGaps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Kittaneh–Manasrah Young-refinement remainder functional `ψ(ξ)` for operator power sums, using
the proof-consistent square-modulus term `((D i ∘L (C i ^ (m - j)))†).modulus ^ 2`. -/
@[nolint defsWithUnderscore]
noncomputable def youngPowerGap {n : ℕ} (m : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) (ξ : H) : ℝ :=
  ((n : ℝ) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
    ((RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ 2) ξ⟫_ℂ) ^ (p / 2) -
      (RCLike.re ⟪ξ, (((D i ∘L (C i ^ (m - j)))†).modulus ^ 2) ξ⟫_ℂ) ^ (q / 2)) ^ 2

theorem youngPowerGap_def {n : ℕ} (m : ℕ) (p q : ℝ) (A C D : Fin n → H →L[ℂ] H) :
    youngPowerGap m p q A C D = fun ξ ↦
      ((n : ℝ) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ((RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ 2) ξ⟫_ℂ) ^ (p / 2) -
          (RCLike.re ⟪ξ, (((D i ∘L (C i ^ (m - j)))†).modulus ^ 2) ξ⟫_ℂ) ^ (q / 2)) ^ 2 := by
  rfl

@[simp]
theorem youngPowerGap_apply {n : ℕ} (m : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) (ξ : H) :
    youngPowerGap m p q A C D ξ =
      ((n : ℝ) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ((RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ 2) ξ⟫_ℂ) ^ (p / 2) -
          (RCLike.re ⟪ξ, (((D i ∘L (C i ^ (m - j)))†).modulus ^ 2) ξ⟫_ℂ) ^ (q / 2)) ^ 2 := by
  rfl

/-- Nonnegativity of `youngPowerGap m p q A C D ξ`. -/
theorem youngPowerGap_nonneg {n : ℕ} (m : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) (ξ : H) :
    0 ≤ youngPowerGap m p q A C D ξ := by
  rw [youngPowerGap_apply]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unit-sphere infimum of `youngPowerGap m p q A C D`. -/
@[nolint defsWithUnderscore]
noncomputable def youngPowerGapInf {n : ℕ} (m : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) : ℝ :=
  sInf (youngPowerGap m p q A C D '' Metric.sphere (0 : H) 1)

theorem youngPowerGapInf_def {n : ℕ} (m : ℕ) (p q : ℝ) (A C D : Fin n → H →L[ℂ] H) :
    youngPowerGapInf m p q A C D =
      sInf (youngPowerGap m p q A C D '' Metric.sphere (0 : H) 1) := by
  rfl

/-- Lower-boundedness of the unit-sphere image of `youngPowerGap m p q A C D`. -/
theorem bddBelow_image_youngPowerGap {n : ℕ} (m : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) :
    BddBelow (youngPowerGap m p q A C D '' Metric.sphere (0 : H) 1) :=
  ⟨0, by rintro _ ⟨ξ, -, rfl⟩; exact youngPowerGap_nonneg m p q A C D ξ⟩

/-- Sphere-infimum bound `youngPowerGapInf m p q A C D ≤ youngPowerGap m p q A C D ξ` for unit
vectors `‖ξ‖ = 1`. -/
theorem youngPowerGapInf_le {n : ℕ} (m : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) {ξ : H} (hξ : ‖ξ‖ = 1) :
    youngPowerGapInf m p q A C D ≤ youngPowerGap m p q A C D ξ := by
  rw [youngPowerGapInf_def]
  exact csInf_le (bddBelow_image_youngPowerGap m p q A C D) ⟨ξ, by simp [hξ], rfl⟩

/-- Nonnegativity of `youngPowerGapInf m p q A C D`. -/
theorem youngPowerGapInf_nonneg {n : ℕ} (m : ℕ) (p q : ℝ) (A C D : Fin n → H →L[ℂ] H) :
    0 ≤ youngPowerGapInf m p q A C D := by
  rw [youngPowerGapInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ξ, -, rfl⟩
  exact youngPowerGap_nonneg m p q A C D ξ

/-- Higher-order Kittaneh–Manasrah Young-refinement remainder functional `η(ξ)` for `2k`-th
powers of the numerical radius of operator power sums. -/
@[nolint defsWithUnderscore]
noncomputable def higherYoungPowerGap {n : ℕ} (m k : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) (ξ : H) : ℝ :=
  ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
    ((RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ (2 * p)) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
      (RCLike.re ⟪ξ, (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q)) ξ⟫_ℂ) ^
        ((k : ℝ) / 2)) ^ 2

theorem higherYoungPowerGap_def {n : ℕ} (m k : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) :
    higherYoungPowerGap m k p q A C D = fun ξ ↦
      ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ((RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ (2 * p)) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
          (RCLike.re ⟪ξ, (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q)) ξ⟫_ℂ) ^
            ((k : ℝ) / 2)) ^ 2 := by
  rfl

@[simp]
theorem higherYoungPowerGap_apply {n : ℕ} (m k : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) (ξ : H) :
    higherYoungPowerGap m k p q A C D ξ =
      ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ((RCLike.re ⟪ξ, (((C i ^ j) ∘L A i).modulus ^ (2 * p)) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
          (RCLike.re ⟪ξ, (((D i ∘L (C i ^ (m - j)))†).modulus ^ (2 * q)) ξ⟫_ℂ) ^
            ((k : ℝ) / 2)) ^ 2 := by
  rfl

/-- Nonnegativity of `higherYoungPowerGap m k p q A C D ξ`. -/
theorem higherYoungPowerGap_nonneg {n : ℕ} (m k : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) (ξ : H) :
    0 ≤ higherYoungPowerGap m k p q A C D ξ := by
  rw [higherYoungPowerGap_apply]
  exact mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unit-sphere infimum of `higherYoungPowerGap m k p q A C D`. -/
@[nolint defsWithUnderscore]
noncomputable def higherYoungPowerGapInf {n : ℕ} (m k : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) : ℝ :=
  sInf (higherYoungPowerGap m k p q A C D '' Metric.sphere (0 : H) 1)

theorem higherYoungPowerGapInf_def {n : ℕ} (m k : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) :
    higherYoungPowerGapInf m k p q A C D =
      sInf (higherYoungPowerGap m k p q A C D '' Metric.sphere (0 : H) 1) := by
  rfl

/-- Lower-boundedness of the unit-sphere image of `higherYoungPowerGap m k p q A C D`. -/
theorem bddBelow_image_higherYoungPowerGap {n : ℕ} (m k : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) :
    BddBelow (higherYoungPowerGap m k p q A C D '' Metric.sphere (0 : H) 1) :=
  ⟨0, by rintro _ ⟨ξ, -, rfl⟩; exact higherYoungPowerGap_nonneg m k p q A C D ξ⟩

/-- Sphere-infimum bound `higherYoungPowerGapInf m k p q A C D ≤
higherYoungPowerGap m k p q A C D ξ` for unit vectors `‖ξ‖ = 1`. -/
theorem higherYoungPowerGapInf_le {n : ℕ} (m k : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) {ξ : H} (hξ : ‖ξ‖ = 1) :
    higherYoungPowerGapInf m k p q A C D ≤ higherYoungPowerGap m k p q A C D ξ := by
  rw [higherYoungPowerGapInf_def]
  exact csInf_le (bddBelow_image_higherYoungPowerGap m k p q A C D) ⟨ξ, by simp [hξ], rfl⟩

/-- Nonnegativity of `higherYoungPowerGapInf m k p q A C D`. -/
theorem higherYoungPowerGapInf_nonneg {n : ℕ} (m k : ℕ) (p q : ℝ)
    (A C D : Fin n → H →L[ℂ] H) :
    0 ≤ higherYoungPowerGapInf m k p q A C D := by
  rw [higherYoungPowerGapInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ξ, -, rfl⟩
  exact higherYoungPowerGap_nonneg m k p q A C D ξ

end YoungPowerGaps

/-! ### Section 3 Mixed-Schwarz Positive Operator Families and Remainders -/

section MixedSchwarz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Left mixed-Schwarz positive operator `S_{i,j} = X ∘L cfc (ψ ^ 2) |(A ^ j)†| ∘L X†`. -/
@[nolint defsWithUnderscore]
noncomputable def mixedSchwarzLeftOp (ψ : ℝ → ℝ) (A X : H →L[ℂ] H) (j : ℕ) : H →L[ℂ] H :=
  X ∘L cfc (fun t ↦ ψ t ^ 2) ((A ^ j)†).modulus ∘L X†

theorem mixedSchwarzLeftOp_def (ψ : ℝ → ℝ) (A X : H →L[ℂ] H) (j : ℕ) :
    mixedSchwarzLeftOp ψ A X j = X ∘L cfc (fun t ↦ ψ t ^ 2) ((A ^ j)†).modulus ∘L X† := by
  rfl

@[simp]
theorem mixedSchwarzLeftOp_apply (ψ : ℝ → ℝ) (A X : H →L[ℂ] H) (j : ℕ) (ξ : H) :
    mixedSchwarzLeftOp ψ A X j ξ = X (cfc (fun t ↦ ψ t ^ 2) ((A ^ j)†).modulus ((X†) ξ)) := by
  rfl

/-- Right mixed-Schwarz positive operator
`T_{i,j} = (A ^ (m - j) ∘L B)† ∘L cfc (φ ^ 2) |A ^ j| ∘L (A ^ (m - j) ∘L B)`. -/
@[nolint defsWithUnderscore]
noncomputable def mixedSchwarzRightOp (φ : ℝ → ℝ) (A B : H →L[ℂ] H) (m j : ℕ) :
    H →L[ℂ] H :=
  ((A ^ (m - j)) ∘L B)† ∘L cfc (fun t ↦ φ t ^ 2) (A ^ j).modulus ∘L ((A ^ (m - j)) ∘L B)

theorem mixedSchwarzRightOp_def (φ : ℝ → ℝ) (A B : H →L[ℂ] H) (m j : ℕ) :
    mixedSchwarzRightOp φ A B m j =
      ((A ^ (m - j)) ∘L B)† ∘L cfc (fun t ↦ φ t ^ 2) (A ^ j).modulus ∘L
        ((A ^ (m - j)) ∘L B) := by
  rfl

@[simp]
theorem mixedSchwarzRightOp_apply (φ : ℝ → ℝ) (A B : H →L[ℂ] H) (m j : ℕ) (ξ : H) :
    mixedSchwarzRightOp φ A B m j ξ =
      (((A ^ (m - j)) ∘L B)†)
        (cfc (fun t ↦ φ t ^ 2) (A ^ j).modulus (((A ^ (m - j)) ∘L B) ξ)) := by
  rfl

/-- Power specialization `X ∘L |(A ^ j)†| ^ (2 * rlam) ∘L X†` of `mixedSchwarzLeftOp`. -/
@[nolint defsWithUnderscore]
noncomputable def mixedSchwarzPowerLeftOp (rlam : ℝ) (A X : H →L[ℂ] H) (j : ℕ) :
    H →L[ℂ] H :=
  X ∘L (((A ^ j)†).modulus ^ (2 * rlam)) ∘L X†

theorem mixedSchwarzPowerLeftOp_def (rlam : ℝ) (A X : H →L[ℂ] H) (j : ℕ) :
    mixedSchwarzPowerLeftOp rlam A X j = X ∘L (((A ^ j)†).modulus ^ (2 * rlam)) ∘L X† := by
  rfl

@[simp]
theorem mixedSchwarzPowerLeftOp_apply (rlam : ℝ) (A X : H →L[ℂ] H) (j : ℕ) (ξ : H) :
    mixedSchwarzPowerLeftOp rlam A X j ξ =
      X ((((A ^ j)†).modulus ^ (2 * rlam)) ((X†) ξ)) := by
  rfl

/-- Power specialization `(A ^ (m - j) ∘L B)† ∘L |A ^ j| ^ (2 * (1 - rlam)) ∘L (A ^ (m - j) ∘L B)`
of `mixedSchwarzRightOp`. -/
@[nolint defsWithUnderscore]
noncomputable def mixedSchwarzPowerRightOp (rlam : ℝ) (A B : H →L[ℂ] H) (m j : ℕ) :
    H →L[ℂ] H :=
  ((A ^ (m - j)) ∘L B)† ∘L ((A ^ j).modulus ^ (2 * (1 - rlam))) ∘L ((A ^ (m - j)) ∘L B)

theorem mixedSchwarzPowerRightOp_def (rlam : ℝ) (A B : H →L[ℂ] H) (m j : ℕ) :
    mixedSchwarzPowerRightOp rlam A B m j =
      ((A ^ (m - j)) ∘L B)† ∘L ((A ^ j).modulus ^ (2 * (1 - rlam))) ∘L
        ((A ^ (m - j)) ∘L B) := by
  rfl

@[simp]
theorem mixedSchwarzPowerRightOp_apply (rlam : ℝ) (A B : H →L[ℂ] H) (m j : ℕ) (ξ : H) :
    mixedSchwarzPowerRightOp rlam A B m j ξ =
      (((A ^ (m - j)) ∘L B)†)
        (((A ^ j).modulus ^ (2 * (1 - rlam))) (((A ^ (m - j)) ∘L B) ξ)) := by
  rfl

private lemma cfc_sq_nonneg (f : ℝ → ℝ) (P : H →L[ℂ] H) :
    0 ≤ cfc (fun t ↦ f t ^ 2) P := by
  by_cases hf : ContinuousOn (fun t ↦ f t ^ 2) (spectrum ℝ P)
  · exact cfc_nonneg fun t _ ↦ sq_nonneg (f t)
  · rw [cfc_apply_of_not_continuousOn P hf]

private lemma conj_adjoint_right_nonneg {Q : H →L[ℂ] H} (hQ : 0 ≤ Q) (W : H →L[ℂ] H) :
    0 ≤ W ∘L Q ∘L W† := by
  have h : 0 ≤ W * Q * star W := star_right_conjugate_nonneg hQ W
  rwa [ContinuousLinearMap.star_eq_adjoint, mul_assoc, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def] at h

private lemma conj_adjoint_left_nonneg {Q : H →L[ℂ] H} (hQ : 0 ≤ Q) (W : H →L[ℂ] H) :
    0 ≤ W† ∘L Q ∘L W := by
  have h : 0 ≤ star W * Q * W := star_left_conjugate_nonneg hQ W
  rwa [ContinuousLinearMap.star_eq_adjoint, mul_assoc, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def] at h

/-- Positivity of `mixedSchwarzLeftOp ψ A X j`. -/
theorem mixedSchwarzLeftOp_nonneg (ψ : ℝ → ℝ) (A X : H →L[ℂ] H) (j : ℕ) :
    0 ≤ mixedSchwarzLeftOp ψ A X j := by
  rw [mixedSchwarzLeftOp_def]
  exact conj_adjoint_right_nonneg (cfc_sq_nonneg ψ ((A ^ j)†).modulus) X

/-- Positivity of `mixedSchwarzRightOp φ A B m j`. -/
theorem mixedSchwarzRightOp_nonneg (φ : ℝ → ℝ) (A B : H →L[ℂ] H) (m j : ℕ) :
    0 ≤ mixedSchwarzRightOp φ A B m j := by
  rw [mixedSchwarzRightOp_def]
  exact conj_adjoint_left_nonneg (cfc_sq_nonneg φ (A ^ j).modulus)
    ((A ^ (m - j)) ∘L B)

/-- Positivity of `mixedSchwarzPowerLeftOp rlam A X j`. -/
theorem mixedSchwarzPowerLeftOp_nonneg (rlam : ℝ) (A X : H →L[ℂ] H) (j : ℕ) :
    0 ≤ mixedSchwarzPowerLeftOp rlam A X j := by
  rw [mixedSchwarzPowerLeftOp_def]
  have hpow : 0 ≤ ((A ^ j)†).modulus ^ (2 * rlam) := CFC.rpow_nonneg
  exact conj_adjoint_right_nonneg hpow X

/-- Positivity of `mixedSchwarzPowerRightOp rlam A B m j`. -/
theorem mixedSchwarzPowerRightOp_nonneg (rlam : ℝ) (A B : H →L[ℂ] H) (m j : ℕ) :
    0 ≤ mixedSchwarzPowerRightOp rlam A B m j := by
  rw [mixedSchwarzPowerRightOp_def]
  have hpow : 0 ≤ (A ^ j).modulus ^ (2 * (1 - rlam)) := CFC.rpow_nonneg
  exact conj_adjoint_left_nonneg hpow ((A ^ (m - j)) ∘L B)

/-- Power-specialization bridge `mixedSchwarzLeftOp (fun t ↦ t ^ rlam) A X j =
mixedSchwarzPowerLeftOp rlam A X j`. -/
theorem mixedSchwarzLeftOp_rpow (rlam : ℝ) (A X : H →L[ℂ] H) (j : ℕ) :
    mixedSchwarzLeftOp (fun t ↦ t ^ rlam) A X j = mixedSchwarzPowerLeftOp rlam A X j := by
  rw [mixedSchwarzLeftOp_def, mixedSchwarzPowerLeftOp_def]
  set P : H →L[ℂ] H := ((A ^ j)†).modulus
  have hP : 0 ≤ P := ((A ^ j)†).modulus_nonneg
  have hcfc : cfc (fun t : ℝ ↦ (t ^ rlam) ^ 2) P = P ^ (2 * rlam) := by
    rw [CFC.rpow_eq_cfc_real hP]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hP ht
    rw [← Real.rpow_natCast (t ^ rlam) 2, ← Real.rpow_mul ht0, Nat.cast_ofNat, mul_comm]
  rw [hcfc]

/-- Power-specialization bridge `mixedSchwarzRightOp (fun t ↦ t ^ (1 - rlam)) A B m j =
mixedSchwarzPowerRightOp rlam A B m j`. -/
theorem mixedSchwarzRightOp_rpow (rlam : ℝ) (A B : H →L[ℂ] H) (m j : ℕ) :
    mixedSchwarzRightOp (fun t ↦ t ^ (1 - rlam)) A B m j =
      mixedSchwarzPowerRightOp rlam A B m j := by
  rw [mixedSchwarzRightOp_def, mixedSchwarzPowerRightOp_def]
  set P : H →L[ℂ] H := (A ^ j).modulus
  have hP : 0 ≤ P := (A ^ j).modulus_nonneg
  have hcfc : cfc (fun t : ℝ ↦ (t ^ (1 - rlam)) ^ 2) P = P ^ (2 * (1 - rlam)) := by
    rw [CFC.rpow_eq_cfc_real hP]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hP ht
    rw [← Real.rpow_natCast (t ^ (1 - rlam)) 2, ← Real.rpow_mul ht0, Nat.cast_ofNat, mul_comm]
  rw [hcfc]

/-- Identity-operator specialization `X = 1` of `mixedSchwarzLeftOp`. -/
@[simp]
theorem mixedSchwarzLeftOp_one (ψ : ℝ → ℝ) (A : H →L[ℂ] H) (j : ℕ) :
    mixedSchwarzLeftOp ψ A 1 j = cfc (fun t ↦ ψ t ^ 2) ((A ^ j)†).modulus := by
  rw [mixedSchwarzLeftOp_def, ContinuousLinearMap.adjoint_one, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def, mul_one, one_mul]

/-- Identity-operator specialization `B = 1` of `mixedSchwarzRightOp`. -/
@[simp]
theorem mixedSchwarzRightOp_one (φ : ℝ → ℝ) (A : H →L[ℂ] H) (m j : ℕ) :
    mixedSchwarzRightOp φ A 1 m j =
      (A ^ (m - j))† ∘L cfc (fun t ↦ φ t ^ 2) (A ^ j).modulus ∘L (A ^ (m - j)) := by
  rw [mixedSchwarzRightOp_def, ← ContinuousLinearMap.mul_def (A ^ (m - j)) 1, mul_one]

/-- Identity-operator specialization `X = 1` of `mixedSchwarzPowerLeftOp`. -/
@[simp]
theorem mixedSchwarzPowerLeftOp_one (rlam : ℝ) (A : H →L[ℂ] H) (j : ℕ) :
    mixedSchwarzPowerLeftOp rlam A 1 j = ((A ^ j)†).modulus ^ (2 * rlam) := by
  rw [mixedSchwarzPowerLeftOp_def, ContinuousLinearMap.adjoint_one, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def, mul_one, one_mul]

/-- Identity-operator specialization `B = 1` of `mixedSchwarzPowerRightOp`. -/
@[simp]
theorem mixedSchwarzPowerRightOp_one (rlam : ℝ) (A : H →L[ℂ] H) (m j : ℕ) :
    mixedSchwarzPowerRightOp rlam A 1 m j =
      (A ^ (m - j))† ∘L ((A ^ j).modulus ^ (2 * (1 - rlam))) ∘L (A ^ (m - j)) := by
  rw [mixedSchwarzPowerRightOp_def, ← ContinuousLinearMap.mul_def (A ^ (m - j)) 1, mul_one]

/-- Quadratic-form identity `‖cfc ψ ((A ^ j)†).modulus ((X†) ξ)‖ ^ 2 =
re ⟪ξ, mixedSchwarzLeftOp ψ A X j ξ⟫_ℂ` when `ψ` is continuous on `[0, ∞)`. -/
theorem norm_cfc_adjoint_apply_sq_eq_re_inner_mixedSchwarzLeftOp {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Ici 0)) (A X : H →L[ℂ] H) (j : ℕ) (ξ : H) :
    ‖cfc ψ ((A ^ j)†).modulus ((X†) ξ)‖ ^ 2 =
      RCLike.re ⟪ξ, mixedSchwarzLeftOp ψ A X j ξ⟫_ℂ := by
  set P : H →L[ℂ] H := ((A ^ j)†).modulus
  have hP_nn : 0 ≤ P := ((A ^ j)†).modulus_nonneg
  have hP_spec : spectrum ℝ P ⊆ Set.Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hP_nn hr
  have hψ_spec : ContinuousOn ψ (spectrum ℝ P) := hψ.mono hP_spec
  have hsa : IsSelfAdjoint (cfc ψ P) := cfc_predicate ψ P
  have hmul : cfc ψ P ∘L cfc ψ P = cfc (fun t ↦ ψ t ^ 2) P := by
    rw [← ContinuousLinearMap.mul_def, ← cfc_mul ψ ψ P hψ_spec hψ_spec]
    exact cfc_congr fun r _ ↦ (sq (ψ r)).symm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsa.isSymmetric.apply_clm _ _,
    ← ContinuousLinearMap.comp_apply (f := cfc ψ P), hmul, inner_re_symm,
    ContinuousLinearMap.adjoint_inner_left, mixedSchwarzLeftOp_apply]

/-- Quadratic-form identity `‖cfc φ (A ^ j).modulus ((A ^ (m - j) ∘L B) ξ)‖ ^ 2 =
re ⟪ξ, mixedSchwarzRightOp φ A B m j ξ⟫_ℂ` when `φ` is continuous on `[0, ∞)`. -/
theorem norm_cfc_comp_apply_sq_eq_re_inner_mixedSchwarzRightOp {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Ici 0)) (A B : H →L[ℂ] H) (m j : ℕ) (ξ : H) :
    ‖cfc φ (A ^ j).modulus (((A ^ (m - j)) ∘L B) ξ)‖ ^ 2 =
      RCLike.re ⟪ξ, mixedSchwarzRightOp φ A B m j ξ⟫_ℂ := by
  set P : H →L[ℂ] H := (A ^ j).modulus
  have hP_nn : 0 ≤ P := (A ^ j).modulus_nonneg
  have hP_spec : spectrum ℝ P ⊆ Set.Ici 0 := fun _ hr ↦ spectrum_nonneg_of_nonneg hP_nn hr
  have hφ_spec : ContinuousOn φ (spectrum ℝ P) := hφ.mono hP_spec
  have hsa : IsSelfAdjoint (cfc φ P) := cfc_predicate φ P
  have hmul : cfc φ P ∘L cfc φ P = cfc (fun t ↦ φ t ^ 2) P := by
    rw [← ContinuousLinearMap.mul_def, ← cfc_mul φ φ P hφ_spec hφ_spec]
    exact cfc_congr fun r _ ↦ (sq (φ r)).symm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsa.isSymmetric.apply_clm _ _,
    ← ContinuousLinearMap.comp_apply (f := cfc φ P), hmul, inner_re_symm,
    ← ContinuousLinearMap.adjoint_inner_right, mixedSchwarzRightOp_apply]

/-- Mixed-Schwarz remainder functional `ρ(ξ)` parameterized by operator families `S, T`. -/
@[nolint defsWithUnderscore]
noncomputable def mixedSchwarzGap {n : ℕ} (m : ℕ) (p q r : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) (ξ : H) : ℝ :=
  ((n : ℝ) ^ (2 * r - 1) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
    ((RCLike.re ⟪ξ, (S i j ^ r) ξ⟫_ℂ) ^ (p / 2) -
      (RCLike.re ⟪ξ, (T i j ^ r) ξ⟫_ℂ) ^ (q / 2)) ^ 2

theorem mixedSchwarzGap_def {n : ℕ} (m : ℕ) (p q r : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) :
    mixedSchwarzGap m p q r S T = fun ξ ↦
      ((n : ℝ) ^ (2 * r - 1) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ((RCLike.re ⟪ξ, (S i j ^ r) ξ⟫_ℂ) ^ (p / 2) -
          (RCLike.re ⟪ξ, (T i j ^ r) ξ⟫_ℂ) ^ (q / 2)) ^ 2 := by
  rfl

@[simp]
theorem mixedSchwarzGap_apply {n : ℕ} (m : ℕ) (p q r : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) (ξ : H) :
    mixedSchwarzGap m p q r S T ξ =
      ((n : ℝ) ^ (2 * r - 1) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ((RCLike.re ⟪ξ, (S i j ^ r) ξ⟫_ℂ) ^ (p / 2) -
          (RCLike.re ⟪ξ, (T i j ^ r) ξ⟫_ℂ) ^ (q / 2)) ^ 2 := by
  rfl

/-- Nonnegativity of `mixedSchwarzGap m p q r S T ξ`. -/
theorem mixedSchwarzGap_nonneg {n : ℕ} (m : ℕ) (p q r : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) (ξ : H) :
    0 ≤ mixedSchwarzGap m p q r S T ξ := by
  rw [mixedSchwarzGap_apply]
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unit-sphere infimum of `mixedSchwarzGap m p q r S T`. -/
@[nolint defsWithUnderscore]
noncomputable def mixedSchwarzGapInf {n : ℕ} (m : ℕ) (p q r : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) : ℝ :=
  sInf (mixedSchwarzGap m p q r S T '' Metric.sphere (0 : H) 1)

theorem mixedSchwarzGapInf_def {n : ℕ} (m : ℕ) (p q r : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) :
    mixedSchwarzGapInf m p q r S T =
      sInf (mixedSchwarzGap m p q r S T '' Metric.sphere (0 : H) 1) := by
  rfl

/-- Lower-boundedness of the unit-sphere image of `mixedSchwarzGap m p q r S T`. -/
theorem bddBelow_image_mixedSchwarzGap {n : ℕ} (m : ℕ) (p q r : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) :
    BddBelow (mixedSchwarzGap m p q r S T '' Metric.sphere (0 : H) 1) :=
  ⟨0, by rintro _ ⟨ξ, -, rfl⟩; exact mixedSchwarzGap_nonneg m p q r S T ξ⟩

/-- Sphere-infimum bound `mixedSchwarzGapInf m p q r S T ≤ mixedSchwarzGap m p q r S T ξ` for
unit vectors `‖ξ‖ = 1`. -/
theorem mixedSchwarzGapInf_le {n : ℕ} (m : ℕ) (p q r : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) {ξ : H} (hξ : ‖ξ‖ = 1) :
    mixedSchwarzGapInf m p q r S T ≤ mixedSchwarzGap m p q r S T ξ := by
  rw [mixedSchwarzGapInf_def]
  exact csInf_le (bddBelow_image_mixedSchwarzGap m p q r S T) ⟨ξ, by simp [hξ], rfl⟩

/-- Nonnegativity of `mixedSchwarzGapInf m p q r S T`. -/
theorem mixedSchwarzGapInf_nonneg {n : ℕ} (m : ℕ) (p q r : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) :
    0 ≤ mixedSchwarzGapInf m p q r S T := by
  rw [mixedSchwarzGapInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ξ, -, rfl⟩
  exact mixedSchwarzGap_nonneg m p q r S T ξ

/-- Single-summand (`Fin 1`) simplification of `mixedSchwarzGap`. -/
theorem mixedSchwarzGap_fin_one (m : ℕ) (p q r : ℝ)
    (s t : ℕ → H →L[ℂ] H) (ξ : H) :
    mixedSchwarzGap m p q r (fun _ : Fin 1 ↦ s) (fun _ : Fin 1 ↦ t) ξ =
      (1 / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m,
        ((RCLike.re ⟪ξ, (s j ^ r) ξ⟫_ℂ) ^ (p / 2) -
          (RCLike.re ⟪ξ, (t j ^ r) ξ⟫_ℂ) ^ (q / 2)) ^ 2 := by
  simp [mixedSchwarzGap_apply]

/-- Higher-order mixed-Schwarz remainder functional `ω(ξ)` parameterized by operator families
`S, T`. -/
@[nolint defsWithUnderscore]
noncomputable def higherMixedSchwarzGap {n : ℕ} (m k : ℕ) (p q : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) (ξ : H) : ℝ :=
  ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
    ((RCLike.re ⟪ξ, (S i j ^ p) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
      (RCLike.re ⟪ξ, (T i j ^ q) ξ⟫_ℂ) ^ ((k : ℝ) / 2)) ^ 2

theorem higherMixedSchwarzGap_def {n : ℕ} (m k : ℕ) (p q : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) :
    higherMixedSchwarzGap m k p q S T = fun ξ ↦
      ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ((RCLike.re ⟪ξ, (S i j ^ p) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
          (RCLike.re ⟪ξ, (T i j ^ q) ξ⟫_ℂ) ^ ((k : ℝ) / 2)) ^ 2 := by
  rfl

@[simp]
theorem higherMixedSchwarzGap_apply {n : ℕ} (m k : ℕ) (p q : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) (ξ : H) :
    higherMixedSchwarzGap m k p q S T ξ =
      ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ((RCLike.re ⟪ξ, (S i j ^ p) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
          (RCLike.re ⟪ξ, (T i j ^ q) ξ⟫_ℂ) ^ ((k : ℝ) / 2)) ^ 2 := by
  rfl

/-- Nonnegativity of `higherMixedSchwarzGap m k p q S T ξ`. -/
theorem higherMixedSchwarzGap_nonneg {n : ℕ} (m k : ℕ) (p q : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) (ξ : H) :
    0 ≤ higherMixedSchwarzGap m k p q S T ξ := by
  rw [higherMixedSchwarzGap_apply]
  exact mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unit-sphere infimum of `higherMixedSchwarzGap m k p q S T`. -/
@[nolint defsWithUnderscore]
noncomputable def higherMixedSchwarzGapInf {n : ℕ} (m k : ℕ) (p q : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) : ℝ :=
  sInf (higherMixedSchwarzGap m k p q S T '' Metric.sphere (0 : H) 1)

theorem higherMixedSchwarzGapInf_def {n : ℕ} (m k : ℕ) (p q : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) :
    higherMixedSchwarzGapInf m k p q S T =
      sInf (higherMixedSchwarzGap m k p q S T '' Metric.sphere (0 : H) 1) := by
  rfl

/-- Lower-boundedness of the unit-sphere image of `higherMixedSchwarzGap m k p q S T`. -/
theorem bddBelow_image_higherMixedSchwarzGap {n : ℕ} (m k : ℕ) (p q : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) :
    BddBelow (higherMixedSchwarzGap m k p q S T '' Metric.sphere (0 : H) 1) :=
  ⟨0, by rintro _ ⟨ξ, -, rfl⟩; exact higherMixedSchwarzGap_nonneg m k p q S T ξ⟩

/-- Sphere-infimum bound `higherMixedSchwarzGapInf m k p q S T ≤
higherMixedSchwarzGap m k p q S T ξ` for unit vectors `‖ξ‖ = 1`. -/
theorem higherMixedSchwarzGapInf_le {n : ℕ} (m k : ℕ) (p q : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) {ξ : H} (hξ : ‖ξ‖ = 1) :
    higherMixedSchwarzGapInf m k p q S T ≤ higherMixedSchwarzGap m k p q S T ξ := by
  rw [higherMixedSchwarzGapInf_def]
  exact csInf_le (bddBelow_image_higherMixedSchwarzGap m k p q S T) ⟨ξ, by simp [hξ], rfl⟩

/-- Nonnegativity of `higherMixedSchwarzGapInf m k p q S T`. -/
theorem higherMixedSchwarzGapInf_nonneg {n : ℕ} (m k : ℕ) (p q : ℝ)
    (S T : Fin n → ℕ → H →L[ℂ] H) :
    0 ≤ higherMixedSchwarzGapInf m k p q S T := by
  rw [higherMixedSchwarzGapInf_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ξ, -, rfl⟩
  exact higherMixedSchwarzGap_nonneg m k p q S T ξ

end MixedSchwarz

end Papers.arxiv_2307_11135
