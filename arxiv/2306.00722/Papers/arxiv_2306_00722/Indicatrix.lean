module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, Christian Pfeifer, Antonio
   Reggio, Andrea Fuster, "A Cosmological Unicorn Solution to Finsler Gravity", arXiv:2306.00722
   (v2), https://arxiv.org/abs/2306.00722v2, DOI: https://doi.org/10.1103/PhysRevD.108.064051.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00722.LightCone
public import Papers.arxiv_2306_00722.Signature
public import Papers.arxiv_2306_00722.UnicornMetrics

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Compactness.Compact

/-!
# Light-Cone Interior Continuity Signs and Punctured Timelike Indicatrix

Detailed light-cone continuity vs. divergence classification and punctured deformed-sphere
geometry of the timelike indicatrix for the modified unicorn spacetime metrics of Heefer, Pfeifer,
Reggio, and Fuster, *A Cosmological Unicorn Solution to Finsler Gravity* (`arXiv:2306.00722v2`),
Sec. 4.2.2, proved strictly under standard Lean axioms.

## Main declarations

- **Light-cone interior signs**: `unicornDenom_pos_iff_nullForm_pos`,
  `unicornDenom_neg_iff_nullForm_neg`, `unicornDenom_nonpos_iff_nullForm_nonpos`.
- **Directional limits & continuity in signatures `(-, -, -)` and `(+, +, -)`**:
  `continuousWithinAt_modifiedUnicornMetric_spacelike_of_negDef`,
  `tendsto_modifiedUnicornPreMetric_atTop_timelike_of_negDef`,
  `continuousWithinAt_modifiedUnicornMetric_timelike_of_sig_two_one`,
  `tendsto_modifiedUnicornPreMetric_atTop_spacelike_of_sig_two_one`.
- **Punctured deformed-sphere timelike indicatrix**:
  `zero_not_mem_indicatrix_modifiedUnicornMetric`,
  `exists_unique_pos_smul_mem_indicatrix_of_timelike`,
  `timelike_indicatrix_bound_of_negDef`,
  `zero_mem_closure_future_and_past_timelike_indicatrix_of_negDef`.

## Source correspondence

- `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v2`), Sec. 4.2.2 (lines 404--415):
  Eqs. (22)--(23), reversed continuity vs. blow-up signs between negative-definite `(-, -, -)` and
  Lorentzian `(+, +, -)` spatial forms, and the bounded, origin-punctured deformed-sphere
  future/past timelike indicatrix for negative-definite `ϕ`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2306_00722

/-! ### 1. Null-Form Sign Equivalence for `unicornDenom` -/

section LightConeSigns

/-- `0 < unicornDenom ϕ y` holds if and only if `0 < (y^0)² + ϕ(ŷ)` (`0 < unicornNullForm ϕ y`).
-/
theorem unicornDenom_pos_iff_nullForm_pos (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    0 < unicornDenom ϕ y ↔ 0 < y 0 ^ 2 + ϕ (spatialVec y) := by
  rw [unicornDenom_def]
  rcases lt_trichotomy (ϕ (spatialVec y)) 0 with hneg | hzero | hpos
  · have hpos_abs : 0 < -ϕ (spatialVec y) := neg_pos.mpr hneg
    rw [Real.sign_of_neg hneg, abs_of_neg hneg, neg_one_mul]
    constructor
    · intro h
      have hlt : Real.sqrt (-ϕ (spatialVec y)) < |y 0| := by linarith
      have hsq : -ϕ (spatialVec y) < y 0 ^ 2 := by
        calc -ϕ (spatialVec y) = (Real.sqrt (-ϕ (spatialVec y))) ^ 2 :=
              (Real.sq_sqrt hpos_abs.le).symm
          _ < |y 0| ^ 2 := by nlinarith [Real.sqrt_nonneg (-ϕ (spatialVec y))]
          _ = y 0 ^ 2 := sq_abs (y 0)
      linarith
    · intro h
      have hsq : Real.sqrt (-ϕ (spatialVec y)) ^ 2 < |y 0| ^ 2 := by
        rw [Real.sq_sqrt hpos_abs.le, sq_abs]
        linarith
      have hlt : Real.sqrt (-ϕ (spatialVec y)) < |y 0| := by
        nlinarith [Real.sqrt_nonneg (-ϕ (spatialVec y)), abs_nonneg (y 0)]
      linarith
  · rw [hzero]
    simp only [Real.sign_zero, abs_zero, Real.sqrt_zero, mul_zero, add_zero, abs_pos,
      sq_pos_iff]
  · have hs : 0 < Real.sqrt |ϕ (spatialVec y)| := Real.sqrt_pos.mpr (abs_pos.mpr hpos.ne')
    rw [Real.sign_of_pos hpos, one_mul]
    exact ⟨fun _ ↦ by positivity, fun _ ↦ by linarith [abs_nonneg (y 0)]⟩

/-- `unicornDenom ϕ y < 0` holds if and only if `(y^0)² + ϕ(ŷ) < 0`. -/
theorem unicornDenom_neg_iff_nullForm_neg (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornDenom ϕ y < 0 ↔ y 0 ^ 2 + ϕ (spatialVec y) < 0 := by
  have heq := unicornDenom_eq_zero_iff ϕ y
  have hpos := unicornDenom_pos_iff_nullForm_pos ϕ y
  rcases lt_trichotomy (unicornDenom ϕ y) 0 with hlt | he0 | hgt
  · constructor
    · intro _
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos'
      · exact hlt.ne (heq.mpr h0.symm)
      · exact hlt.not_gt (hpos.mpr hpos')
    · intro _; exact hlt
  · exact ⟨fun h ↦ absurd (he0 ▸ h) (lt_irrefl 0), fun h ↦ absurd (heq.mp he0) h.ne⟩
  · exact ⟨fun h ↦ absurd h hgt.not_gt, fun h ↦ absurd (hpos.mp hgt) h.not_gt⟩

/-- `unicornDenom ϕ y ≤ 0` holds if and only if `(y^0)² + ϕ(ŷ) ≤ 0`. -/
theorem unicornDenom_nonpos_iff_nullForm_nonpos (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornDenom ϕ y ≤ 0 ↔ y 0 ^ 2 + ϕ (spatialVec y) ≤ 0 := by
  rw [← not_lt, ← not_lt, unicornDenom_pos_iff_nullForm_pos]

end LightConeSigns

/-! ### 2. Reversed Continuity and Divergence Signs in `(-, -, -)` and `(+, +, -)` -/

section BoundaryContinuitySigns

/-- When `ϕ` is negative definite (`(-ϕ).PosDef`), `modifiedUnicornMetric f ϕ x` is continuous
within the spacelike region `{y | (y^0)² + ϕ(ŷ) ≤ 0}` at every null vector
`y₀ ∈ unicornLightCone f ϕ x` (with `modifiedUnicornPreMetric` tending to `0` from the open
spacelike cone) (Sec. 4.2.2, Eq. (22), line 405). -/
theorem continuousWithinAt_modifiedUnicornMetric_spacelike_of_negDef {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y₀ : EuclideanSpace ℝ (Fin 4)}
    (hneg : (-ϕ).PosDef) (hf : f (x 0) ≠ 0) (hy₀ : y₀ ∈ unicornLightCone f ϕ x) :
    (sigPos (unicornNullForm ϕ) = 1 ∧ sigNeg (unicornNullForm ϕ) = 3) ∧
      ContinuousWithinAt (modifiedUnicornMetric f ϕ x)
        {y | y 0 ^ 2 + ϕ (spatialVec y) ≤ 0} y₀ ∧
      Tendsto (modifiedUnicornPreMetric f ϕ x)
        (𝓝[{y | y 0 ^ 2 + ϕ (spatialVec y) < 0}] y₀) (𝓝 0) := by
  have hyD : unicornDenom ϕ y₀ = 0 :=
    (modifiedUnicornMetric_eq_zero_iff_unicornDenom_eq_zero ϕ y₀ hf).mp
      ((mem_unicornLightCone_iff).mp hy₀)
  have hS1 : {y : EuclideanSpace ℝ (Fin 4) | y 0 ^ 2 + ϕ (spatialVec y) ≤ 0} =
      {y | unicornDenom ϕ y ≤ 0} := by
    ext y; exact (unicornDenom_nonpos_iff_nullForm_nonpos ϕ y).symm
  have hS2 : {y : EuclideanSpace ℝ (Fin 4) | y 0 ^ 2 + ϕ (spatialVec y) < 0} =
      {y | unicornDenom ϕ y < 0} := by
    ext y; exact (unicornDenom_neg_iff_nullForm_neg ϕ y).symm
  refine ⟨(unicornLightCone_of_negDef (f := f) hf hneg).1, ?_, ?_⟩
  · rw [hS1]; exact continuousWithinAt_modifiedUnicornMetric_denom_nonpos f ϕ x hyD
  · rw [hS2]; exact tendsto_modifiedUnicornPreMetric_zero_of_denom_neg f ϕ x hyD

/-- When `ϕ` is negative definite (`(-ϕ).PosDef`) and `0 < f (x 0)`, approaching any nonzero
null vector `y₀ ≠ 0` from the timelike cone `{y | 0 < (y^0)² + ϕ(ŷ)}` makes
`modifiedUnicornPreMetric f ϕ x` diverge to `+∞` (Sec. 4.2.2, Eq. (23), line 409). -/
theorem tendsto_modifiedUnicornPreMetric_atTop_timelike_of_negDef {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y₀ : EuclideanSpace ℝ (Fin 4)}
    (hneg : (-ϕ).PosDef) (hf : 0 < f (x 0)) (hy₀ : y₀ ∈ unicornLightCone f ϕ x)
    (hne : y₀ ≠ 0) :
    Tendsto (modifiedUnicornPreMetric f ϕ x)
      (𝓝[{y | 0 < y 0 ^ 2 + ϕ (spatialVec y)}] y₀) atTop := by
  have hyD : unicornDenom ϕ y₀ = 0 :=
    (modifiedUnicornMetric_eq_zero_iff_unicornDenom_eq_zero ϕ y₀ hf.ne').mp
      ((mem_unicornLightCone_iff).mp hy₀)
  have hy₀0 : y₀ 0 ≠ 0 := coord_zero_ne_zero_of_unicornDenom_eq_zero_of_negDef hneg hyD hne
  have hS : {y : EuclideanSpace ℝ (Fin 4) | 0 < y 0 ^ 2 + ϕ (spatialVec y)} =
      {y | 0 < unicornDenom ϕ y} := by
    ext y; exact (unicornDenom_pos_iff_nullForm_pos ϕ y).symm
  rw [hS]
  exact tendsto_modifiedUnicornPreMetric_atTop_of_denom_pos f ϕ x hyD hy₀0 hf

/-- When `ϕ` has Lorentzian signature `(+, +, -)`, `modifiedUnicornMetric f ϕ x` is continuous
within the timelike region `{y | (y^0)² + ϕ(ŷ) ≤ 0}` at every null vector
`y₀ ∈ unicornLightCone f ϕ x` (with `modifiedUnicornPreMetric` tending to `0` from the open
timelike cone) (Sec. 4.2.2, line 411). -/
theorem continuousWithinAt_modifiedUnicornMetric_timelike_of_sig_two_one {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y₀ : EuclideanSpace ℝ (Fin 4)}
    (hϕ : ϕ.Nondegenerate) (hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1) (hf : f (x 0) ≠ 0)
    (hy₀ : y₀ ∈ unicornLightCone f ϕ x) :
    (sigPos (unicornNullForm ϕ) = 3 ∧ sigNeg (unicornNullForm ϕ) = 1) ∧
      ContinuousWithinAt (modifiedUnicornMetric f ϕ x)
        {y | y 0 ^ 2 + ϕ (spatialVec y) ≤ 0} y₀ ∧
      Tendsto (modifiedUnicornPreMetric f ϕ x)
        (𝓝[{y | y 0 ^ 2 + ϕ (spatialVec y) < 0}] y₀) (𝓝 0) := by
  have hyD : unicornDenom ϕ y₀ = 0 :=
    (modifiedUnicornMetric_eq_zero_iff_unicornDenom_eq_zero ϕ y₀ hf).mp
      ((mem_unicornLightCone_iff).mp hy₀)
  have hS1 : {y : EuclideanSpace ℝ (Fin 4) | y 0 ^ 2 + ϕ (spatialVec y) ≤ 0} =
      {y | unicornDenom ϕ y ≤ 0} := by
    ext y; exact (unicornDenom_nonpos_iff_nullForm_nonpos ϕ y).symm
  have hS2 : {y : EuclideanSpace ℝ (Fin 4) | y 0 ^ 2 + ϕ (spatialVec y) < 0} =
      {y | unicornDenom ϕ y < 0} := by
    ext y; exact (unicornDenom_neg_iff_nullForm_neg ϕ y).symm
  refine ⟨(unicornLightCone_of_sig_two_one (f := f) hf hϕ hsig).1, ?_, ?_⟩
  · rw [hS1]; exact continuousWithinAt_modifiedUnicornMetric_denom_nonpos f ϕ x hyD
  · rw [hS2]; exact tendsto_modifiedUnicornPreMetric_zero_of_denom_neg f ϕ x hyD

/-- When `ϕ` has Lorentzian signature `(+, +, -)` and `0 < f (x 0)`, approaching any null vector
`y₀ ∈ unicornLightCone f ϕ x` with `spatialVec y₀ ∈ lorentzianTimelikeSet ϕ` from the spacelike
region `{y | 0 < (y^0)² + ϕ(ŷ)}` makes `modifiedUnicornPreMetric f ϕ x` diverge to `+∞`
(Sec. 4.2.2, line 411). -/
theorem tendsto_modifiedUnicornPreMetric_atTop_spacelike_of_sig_two_one {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y₀ : EuclideanSpace ℝ (Fin 4)}
    (hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1) (hf : 0 < f (x 0))
    (hy₀ : y₀ ∈ unicornLightCone f ϕ x) (htm : spatialVec y₀ ∈ lorentzianTimelikeSet ϕ) :
    Tendsto (modifiedUnicornPreMetric f ϕ x)
      (𝓝[{y | 0 < y 0 ^ 2 + ϕ (spatialVec y)}] y₀) atTop := by
  have hyD : unicornDenom ϕ y₀ = 0 :=
    (modifiedUnicornMetric_eq_zero_iff_unicornDenom_eq_zero ϕ y₀ hf.ne').mp
      ((mem_unicornLightCone_iff).mp hy₀)
  have hϕ_neg : ϕ (spatialVec y₀) < 0 :=
    (mem_lorentzianTimelikeSet_iff.mp htm).elim And.right fun h ↦ absurd h.1 (by omega)
  have hnull : y₀ 0 ^ 2 + ϕ (spatialVec y₀) = 0 := (unicornDenom_eq_zero_iff ϕ y₀).mp hyD
  have hy₀0 : y₀ 0 ≠ 0 := fun h0 ↦ by simp [h0] at hnull; linarith
  have hS : {y : EuclideanSpace ℝ (Fin 4) | 0 < y 0 ^ 2 + ϕ (spatialVec y)} =
      {y | 0 < unicornDenom ϕ y} := by
    ext y; exact (unicornDenom_pos_iff_nullForm_pos ϕ y).symm
  rw [hS]
  exact tendsto_modifiedUnicornPreMetric_atTop_of_denom_pos f ϕ x hyD hy₀0 hf

end BoundaryContinuitySigns

/-! ### 3. Punctured Deformed-Sphere Geometry of the Timelike Indicatrix -/

section TimelikeIndicatrix

/-- The zero vector never lies on the indicatrix of `modifiedUnicornMetric f ϕ x`. -/
theorem zero_not_mem_indicatrix_modifiedUnicornMetric (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4)) :
    (0 : EuclideanSpace ℝ (Fin 4)) ∉ FinslerGeometry.indicatrix (modifiedUnicornMetric f ϕ x) := by
  intro h0
  rw [FinslerGeometry.mem_indicatrix, modifiedUnicornMetric_zero] at h0
  exact zero_ne_one h0

/-- On `{y | 0 < (y^0)² + ϕ(ŷ)}` with `0 < f (x 0)`, `modifiedUnicornMetric f ϕ x y > 0` and every
timelike ray `{t • y | t > 0}` intersects the indicatrix at a unique positive parameter
`t = (F(x, y))⁻¹` (Sec. 4.2.2, line 415). -/
theorem exists_unique_pos_smul_mem_indicatrix_of_timelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : 0 < f (x 0)) (htime : 0 < y 0 ^ 2 + ϕ (spatialVec y)) :
    0 < modifiedUnicornMetric f ϕ x y ∧
      ∃! t : ℝ, 0 < t ∧ t • y ∈ FinslerGeometry.indicatrix (modifiedUnicornMetric f ϕ x) := by
  have hden_pos : 0 < unicornDenom ϕ y := (unicornDenom_pos_iff_nullForm_pos ϕ y).mpr htime
  have hF_pos : 0 < modifiedUnicornMetric f ϕ x y := by
    rw [modifiedUnicornMetric_of_denom_ne_zero f ϕ x y hden_pos.ne', modifiedUnicornPreMetric_def]
    exact mul_pos (mul_pos hf hden_pos) (Real.exp_pos _)
  refine ⟨hF_pos, (modifiedUnicornMetric f ϕ x y)⁻¹, ?_, ?_⟩
  · have hinv_pos : 0 < (modifiedUnicornMetric f ϕ x y)⁻¹ := inv_pos.mpr hF_pos
    refine ⟨hinv_pos, ?_⟩
    rw [FinslerGeometry.mem_indicatrix]
    have hhom := isPosHomogeneousOn_modifiedUnicornMetric f ϕ x Set.univ (mem_univ y) hinv_pos
    rw [Real.rpow_one, smul_eq_mul] at hhom
    rw [hhom, inv_mul_cancel₀ hF_pos.ne']
  · rintro t ⟨ht, hmem⟩
    rw [FinslerGeometry.mem_indicatrix] at hmem
    have hhom := isPosHomogeneousOn_modifiedUnicornMetric f ϕ x Set.univ (mem_univ y) ht
    rw [Real.rpow_one, smul_eq_mul] at hhom
    rw [hhom] at hmem
    exact eq_inv_of_mul_eq_one_left hmem

/-- When `ϕ` is negative definite (`(-ϕ).PosDef`) and `0 < f (x 0)`, every vector on the
indicatrix `{y | F(x, y) = 1}` is timelike (`0 < (y^0)² + ϕ(ŷ)`, `y^0 ≠ 0`) and satisfies sharp
analytic bounds `|y^0| ≤ (e f(x^0))⁻¹`, `√|ϕ(ŷ)| < (e f(x^0))⁻¹`, making the indicatrix bounded
in `EuclideanSpace ℝ (Fin 4)` (a bounded deformed sphere punctured at `0`, Sec. 4.2.2, line 415).
-/
theorem timelike_indicatrix_bound_of_negDef {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x : EuclideanSpace ℝ (Fin 4)}
    (hneg : (-ϕ).PosDef) (hf : 0 < f (x 0)) :
    (∀ y ∈ FinslerGeometry.indicatrix (modifiedUnicornMetric f ϕ x),
      0 < y 0 ^ 2 + ϕ (spatialVec y) ∧ y 0 ≠ 0 ∧
        unicornDenom ϕ y ≤ (Real.exp 1 * f (x 0))⁻¹ ∧
        |y 0| ≤ (Real.exp 1 * f (x 0))⁻¹ ∧
        Real.sqrt |ϕ (spatialVec y)| < (Real.exp 1 * f (x 0))⁻¹) ∧
      Bornology.IsBounded (FinslerGeometry.indicatrix (modifiedUnicornMetric f ϕ x)) := by
  have hpoint : ∀ y ∈ FinslerGeometry.indicatrix (modifiedUnicornMetric f ϕ x),
      0 < y 0 ^ 2 + ϕ (spatialVec y) ∧ y 0 ≠ 0 ∧
        unicornDenom ϕ y ≤ (Real.exp 1 * f (x 0))⁻¹ ∧
        |y 0| ≤ (Real.exp 1 * f (x 0))⁻¹ ∧
        Real.sqrt |ϕ (spatialVec y)| < (Real.exp 1 * f (x 0))⁻¹ := by
    intro y hy
    rw [FinslerGeometry.mem_indicatrix] at hy
    have hden_pos : 0 < unicornDenom ϕ y := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hlt
      · rw [modifiedUnicornMetric_of_denom_eq_zero _ _ _ _ h0] at hy
        exact zero_ne_one hy
      · rw [modifiedUnicornMetric_of_denom_ne_zero _ _ _ _ hlt.ne,
          modifiedUnicornPreMetric_def] at hy
        have hneg_val : f (x 0) * unicornDenom ϕ y * Real.exp (|y 0| / unicornDenom ϕ y) < 0 :=
          mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hf hlt) (Real.exp_pos _)
        linarith
    have htime : 0 < y 0 ^ 2 + ϕ (spatialVec y) :=
      (unicornDenom_pos_iff_nullForm_pos ϕ y).mp hden_pos
    have hϕ_le : ϕ (spatialVec y) ≤ 0 := by
      have h1 := hneg.nonneg (spatialVec y)
      simp only [neg_apply] at h1
      linarith
    have hy0_ne : y 0 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, zero_add] at htime
      linarith
    have hD_eq : unicornDenom ϕ y = |y 0| - Real.sqrt |ϕ (spatialVec y)| := by
      rw [unicornDenom_def]
      rcases eq_or_lt_of_le hϕ_le with h0 | hlt
      · simp [h0]
      · rw [Real.sign_of_neg hlt]; ring
    have hD_le_t : unicornDenom ϕ y ≤ |y 0| := by
      rw [hD_eq]; linarith [Real.sqrt_nonneg |ϕ (spatialVec y)|]
    have hFeq : f (x 0) * unicornDenom ϕ y * Real.exp (|y 0| / unicornDenom ϕ y) = 1 := by
      rwa [← modifiedUnicornPreMetric_def,
        ← modifiedUnicornMetric_of_denom_ne_zero f ϕ x y hden_pos.ne']
    have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hq_ge1 : 1 ≤ |y 0| / unicornDenom ϕ y := (one_le_div hden_pos).mpr hD_le_t
    have hexp_ge : Real.exp 1 ≤ Real.exp (|y 0| / unicornDenom ϕ y) :=
      Real.exp_le_exp.mpr hq_ge1
    have hD_bound : unicornDenom ϕ y ≤ (Real.exp 1 * f (x 0))⁻¹ := by
      rw [← one_div, le_div_iff₀ (mul_pos he1_pos hf)]
      calc unicornDenom ϕ y * (Real.exp 1 * f (x 0)) =
            f (x 0) * unicornDenom ϕ y * Real.exp 1 := by ring
        _ ≤ f (x 0) * unicornDenom ϕ y * Real.exp (|y 0| / unicornDenom ϕ y) :=
            mul_le_mul_of_nonneg_left hexp_ge (mul_pos hf hden_pos).le
        _ = 1 := hFeq
    have h_eul : |y 0| / unicornDenom ϕ y ≤ Real.exp (|y 0| / unicornDenom ϕ y - 1) := by
      linarith [Real.add_one_le_exp (|y 0| / unicornDenom ϕ y - 1)]
    have h_t_bound : |y 0| ≤ (Real.exp 1 * f (x 0))⁻¹ := by
      rw [← one_div, le_div_iff₀ (mul_pos he1_pos hf)]
      have hmul := mul_le_mul_of_nonneg_left h_eul (mul_pos (mul_pos hf hden_pos) he1_pos).le
      have hlhs : f (x 0) * unicornDenom ϕ y * Real.exp 1 * (|y 0| / unicornDenom ϕ y) =
          |y 0| * (Real.exp 1 * f (x 0)) := by
        field_simp [hden_pos.ne']
      have hrhs : f (x 0) * unicornDenom ϕ y * Real.exp 1 *
            Real.exp (|y 0| / unicornDenom ϕ y - 1) =
          f (x 0) * unicornDenom ϕ y * Real.exp (|y 0| / unicornDenom ϕ y) := by
        rw [mul_assoc (f (x 0) * unicornDenom ϕ y), ← Real.exp_add, add_sub_cancel]
      linarith
    have hs_lt : Real.sqrt |ϕ (spatialVec y)| < (Real.exp 1 * f (x 0))⁻¹ := by
      linarith
    exact ⟨htime, hy0_ne, hD_bound, h_t_bound, hs_lt⟩
  refine ⟨hpoint, ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq :
        ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp [EuclideanSpace.single]
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))]⟩
  let g3 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ (-ϕ) v.ofLp
  have hg3_cont : Continuous g3 :=
    (continuous_quadraticForm_fin3 (-ϕ)).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
  obtain ⟨v₀, hv₀S, hv₀Min⟩ := hS_compact.exists_isMinOn hS_ne hg3_cont.continuousOn
  have hv₀_ne : v₀.ofLp ≠ 0 := fun h0 ↦ by
    have h1 : ‖v₀‖ = 1 := by simpa [dist_zero_right] using Metric.mem_sphere.mp hv₀S
    have hv₀0 : v₀ = 0 := by ext i; exact congr_fun h0 i
    rw [hv₀0, norm_zero] at h1
    norm_num at h1
  set m := g3 v₀
  have hm_pos : 0 < m := hneg v₀.ofLp hv₀_ne
  have hm_bound : ∀ v : EuclideanSpace ℝ (Fin 3), m * ‖v‖ ^ 2 ≤ (-ϕ) v.ofLp := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hvS : ‖v‖⁻¹ • v ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hmin : m ≤ (-ϕ) ((‖v‖⁻¹ • v).ofLp) := hv₀Min hvS
      have hhom : (-ϕ) ((‖v‖⁻¹ • v).ofLp) = (‖v‖ ^ 2)⁻¹ * (-ϕ) v.ofLp := by
        change (-ϕ) (‖v‖⁻¹ • v.ofLp) = _
        rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow]
      rw [hhom, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hmin
      exact hmin
  let B : ℝ := (Real.exp 1 * f (x 0))⁻¹
  have hB_pos : 0 < B := inv_pos.mpr (mul_pos (Real.exp_pos 1) hf)
  let R : ℝ := Real.sqrt (B ^ 2 + B ^ 2 / m)
  refine Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 4)) |>.mpr ⟨R, ?_⟩
  intro y hy
  obtain ⟨_, _, _, ht_le, hs_lt⟩ := hpoint y hy
  have hϕ_bound : (-ϕ) (spatialVec y) ≤ B ^ 2 := by
    have h1 := hneg.nonneg (spatialVec y)
    have hsq : Real.sqrt |ϕ (spatialVec y)| ^ 2 ≤ B ^ 2 := by
      nlinarith [Real.sqrt_nonneg |ϕ (spatialVec y)|, hs_lt]
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_nonpos (by simpa using h1)] at hsq
    simpa using hsq
  let y3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (spatialVec y)
  have hy3_norm : ‖y3‖ ^ 2 ≤ B ^ 2 / m := by
    have h2 := hm_bound y3
    change m * ‖y3‖ ^ 2 ≤ (-ϕ) (spatialVec y) at h2
    exact (le_div_iff₀' hm_pos).mpr (h2.trans hϕ_bound)
  have hnorm_sq : ‖y‖ ^ 2 = y 0 ^ 2 + ‖y3‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [y3, spatialVec_apply]
  have hy0_sq : y 0 ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (y 0)]
    nlinarith [abs_nonneg (y 0), ht_le]
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
    _ ≤ Real.sqrt (B ^ 2 + B ^ 2 / m) := Real.sqrt_le_sqrt (by rw [hnorm_sq]; linarith)
    _ = R := rfl

/-- When `ϕ` is negative definite (`(-ϕ).PosDef`) and `0 < f (x 0)`, `0` lies in the closure of
both the future-pointing (`y^0 > 0`) and past-pointing (`y^0 < 0`) timelike indicatrices
(Sec. 4.2.2, line 415). -/
theorem zero_mem_closure_future_and_past_timelike_indicatrix_of_negDef {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x : EuclideanSpace ℝ (Fin 4)}
    (hneg : (-ϕ).PosDef) (hf : 0 < f (x 0)) :
    (0 : EuclideanSpace ℝ (Fin 4)) ∈
        closure (FinslerGeometry.indicatrix (modifiedUnicornMetric f ϕ x) ∩
          {y | 0 < y 0 ∧ 0 < y 0 ^ 2 + ϕ (spatialVec y)}) ∧
      (0 : EuclideanSpace ℝ (Fin 4)) ∈
        closure (FinslerGeometry.indicatrix (modifiedUnicornMetric f ϕ x) ∩
          {y | y 0 < 0 ∧ 0 < y 0 ^ 2 + ϕ (spatialVec y)}) := by
  let e₀ : Fin 3 → ℝ := Pi.single 0 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have := congr_fun h0 0
    simp [e₀] at this
  have hϕe_pos : 0 < (-ϕ) e₀ := hneg e₀ he₀
  let v : Fin 3 → ℝ := (Real.sqrt ((-ϕ) e₀))⁻¹ • e₀
  have hϕv : ϕ v = -1 := by
    have hv1 : (-ϕ) v = 1 := by
      rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow, Real.sq_sqrt hϕe_pos.le,
        inv_mul_cancel₀ hϕe_pos.ne']
    simpa [neg_apply] using congrArg Neg.neg hv1
  let v3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  let C : ℝ := 2 + ‖v3‖
  have hC_pos : 0 < C := by positivity
  have hbranch : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      (0 : EuclideanSpace ℝ (Fin 4)) ∈
        closure (FinslerGeometry.indicatrix (modifiedUnicornMetric f ϕ x) ∩
          {y | 0 < sgn * y 0 ∧ 0 < y 0 ^ 2 + ϕ (spatialVec y)}) := by
    intro sgn hsgn
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2 : ℝ) (ε * f (x 0) / (8 * C))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (mul_pos hε hf) (by positivity))
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε * f (x 0) / (8 * C) := min_le_right _ _
    let w : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Fin.cons (sgn * (1 + δ)) v)
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hw0_abs : |w 0| = 1 + δ := by
      change |sgn * (1 + δ)| = 1 + δ
      rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (by linarith)]
    have hsp_w : spatialVec w = v := by ext i; simp [w, spatialVec_apply]
    have hϕw : ϕ (spatialVec w) = -1 := by rw [hsp_w, hϕv]
    have hden_w : unicornDenom ϕ w = δ := by
      rw [unicornDenom_def, hw0_abs, hϕw, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0),
        abs_neg, abs_one, Real.sqrt_one]; ring
    have htime_w : 0 < w 0 ^ 2 + ϕ (spatialVec w) :=
      (unicornDenom_pos_iff_nullForm_pos ϕ w).mp (by rw [hden_w]; exact hδ_pos)
    obtain ⟨hFw_pos, t, ⟨ht_pos, ht_ind⟩, _⟩ :=
      exists_unique_pos_smul_mem_indicatrix_of_timelike hf htime_w
    have ht_eq : t = (modifiedUnicornMetric f ϕ x w)⁻¹ := by
      rw [FinslerGeometry.mem_indicatrix] at ht_ind
      have hhom := isPosHomogeneousOn_modifiedUnicornMetric f ϕ x Set.univ (mem_univ w) ht_pos
      rw [Real.rpow_one, smul_eq_mul, ht_ind] at hhom
      exact eq_inv_of_mul_eq_one_left hhom.symm
    have hFw_ge : f (x 0) / (4 * δ) ≤ modifiedUnicornMetric f ϕ x w := by
      let u : ℝ := 1 / (2 * δ)
      have hu_pos : 0 < u := div_pos one_pos (mul_pos two_pos hδ_pos)
      have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hexp_sq : u ^ 2 ≤ Real.exp (1 / δ) := by
        calc u ^ 2 ≤ (Real.exp u) ^ 2 := by nlinarith
          _ = Real.exp (u + u) := by rw [sq, ← Real.exp_add]
          _ = Real.exp (1 / δ) := by congr 1; dsimp [u]; field_simp [hδ_pos.ne']; ring
      have hexp_ge : 1 / (4 * δ ^ 2) ≤ Real.exp ((1 + δ) / δ) := by
        have h1 : (1 + δ) / δ = 1 + 1 / δ := by field_simp [hδ_pos.ne']; ring
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hmul : 1 * u ^ 2 ≤ Real.exp 1 * Real.exp (1 / δ) :=
          mul_le_mul he1 hexp_sq (sq_nonneg u) (Real.exp_pos 1).le
        rw [h1, Real.exp_add]
        calc 1 / (4 * δ ^ 2) = 1 * u ^ 2 := by dsimp [u]; ring
          _ ≤ Real.exp 1 * Real.exp (1 / δ) := hmul
      rw [modifiedUnicornMetric_of_denom_ne_zero f ϕ x w (by rw [hden_w]; exact hδ_pos.ne'),
        modifiedUnicornPreMetric_def, hden_w, hw0_abs]
      calc f (x 0) / (4 * δ) = f (x 0) * δ * (1 / (4 * δ ^ 2)) := by
            field_simp [hδ_pos.ne']
        _ ≤ f (x 0) * δ * Real.exp ((1 + δ) / δ) :=
            mul_le_mul_of_nonneg_left hexp_ge (mul_pos hf hδ_pos).le
    have hw_norm : ‖w‖ ≤ C := by
      have hnsq : ‖w‖ ^ 2 = (1 + δ) ^ 2 + ‖v3‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ,
          show ‖w 0‖ ^ 2 = (1 + δ) ^ 2 by rw [Real.norm_eq_abs, hw0_abs]]
        congr 1
      have hsq_le : ‖w‖ ^ 2 ≤ C ^ 2 := by
        rw [hnsq]; dsimp only [C]
        nlinarith [norm_nonneg v3, hδ_pos, hδ_le_half]
      nlinarith [norm_nonneg w, hC_pos]
    let y : EuclideanSpace ℝ (Fin 4) := t • w
    refine ⟨y, ⟨ht_ind, ?_, ?_⟩, ?_⟩
    · change 0 < sgn * (t * (sgn * (1 + δ)))
      have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      calc 0 < t * (1 + δ) := mul_pos ht_pos (by linarith)
        _ = sgn * (t * (sgn * (1 + δ))) := by linear_combination -(t * (1 + δ)) * hsgn2
    · change 0 < (t • w) 0 ^ 2 + ϕ (spatialVec (t • w))
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, spatialVec_smul, QuadraticMap.map_smul,
        smul_eq_mul]
      calc 0 < t ^ 2 * (w 0 ^ 2 + ϕ (spatialVec w)) := mul_pos (sq_pos_of_pos ht_pos) htime_w
        _ = (t * w 0) ^ 2 + t * t * ϕ (spatialVec w) := by ring
    · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg ht_pos.le, ht_eq]
      have ht_le : (modifiedUnicornMetric f ϕ x w)⁻¹ ≤ 4 * δ / f (x 0) := by
        rw [← one_div, div_le_iff₀ hFw_pos]
        calc (1 : ℝ) = (4 * δ / f (x 0)) * (f (x 0) / (4 * δ)) := by
              field_simp [hf.ne', hδ_pos.ne']
          _ ≤ (4 * δ / f (x 0)) * modifiedUnicornMetric f ϕ x w :=
              mul_le_mul_of_nonneg_left hFw_ge (by positivity)
      calc (modifiedUnicornMetric f ϕ x w)⁻¹ * ‖w‖ ≤ (4 * δ / f (x 0)) * C :=
            mul_le_mul ht_le hw_norm (norm_nonneg w) (by positivity)
        _ ≤ (4 * (ε * f (x 0) / (8 * C)) / f (x 0)) * C := by
            have h1 : 4 * δ / f (x 0) ≤ 4 * (ε * f (x 0) / (8 * C)) / f (x 0) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le_eps (by norm_num))
                hf.le
            exact mul_le_mul_of_nonneg_right h1 hC_pos.le
        _ = ε / 2 := by field_simp [hf.ne', hC_pos.ne']; ring
        _ < ε := half_lt_self hε
  refine ⟨?_, ?_⟩
  · simpa only [one_mul] using hbranch 1 (Or.inl rfl)
  · simpa only [neg_one_mul, neg_pos] using hbranch (-1) (Or.inr rfl)

end TimelikeIndicatrix

end Papers.arxiv_2306_00722
