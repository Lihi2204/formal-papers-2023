module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Frolov, Samuel Leigh, Shadi
   Tahvildar-Zadeh, "Joint evolution of a Lorentz-covariant massless scalar field and its
   point-charge source in one space dimension", arXiv:2307.03149,
   https://arxiv.org/abs/2307.03149, DOI: https://doi.org/10.1063/5.0166527. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Volterra.Bielecki
public import Papers.arxiv_2307_03149.FieldDefs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bielecki Well-Posedness and Smooth Bootstrap of the Joint Integral System

Formalizes the three-component Picard–Volterra integral system, Bielecki contraction proof,
global forward-time existence and uniqueness, ODE differentiation, and `C^∞` worldline bootstrap
in Section 3.1, Section 3.2, and Appendix A of Frolov, Leigh, and Tahvildar-Zadeh, *Joint
evolution of a Lorentz-covariant massless scalar field and its point-charge source in one space
dimension* (arXiv:2307.03149):

1. **Carriers**: `coordMass`, `jointPicardVec`, `jointPicardField`, `momentumLipBound`,
   `jointLipBounds`.
2. **Bielecki Lipschitz subsets, weight invariance, and contraction bridges**:
   `exists_mem_bieleckiCoordLipZeroSet_iff`, `exists_mem_bieleckiCoordLipZeroSet_iff_of_pos`,
   `isClosed_and_nonempty_bieleckiLipZeroSet`, `isClosed_and_nonempty_bieleckiCoordLipZeroSet`,
   `isClosed_and_nonempty_jointCoordLipZeroSet`, `bieleckiPicard_contraction_and_unique`.
3. **Dynamical mass lower bound and boundary counterexample**: `scaledMassLowerBound_pos`,
   `m_bare_pos_of_small`, `coordMass_eq_of_abs_le`, `scaledMassLowerBound_le_coordMass`,
   `scaledMassLowerBound_not_pos_of_eq_threshold`.
4. **Joint Picard invariance and uniform Lipschitz estimate**:
   `div_sqrt_sq_add_sq_eq_sqrt_one_sub`, `jointPicard_mapsTo_coordLipZeroSet`,
   `exists_lipschitz_jointPicardField`.
5. **Global integral solution, unconditional uniqueness, ODEs, and `C^∞` bootstrap**:
   `existsUnique_fixedPoint_jointPicard`, `IsJointIntegralSolution`,
   `existsUnique_global_integral_solution`, `IsJointIntegralSolution.zero_eval`,
   `IsJointIntegralSolution.lipschitz_bounds`, `IsJointIntegralSolution.scaledMassLowerBound_le`,
   `IsJointIntegralSolution.hasDerivWithinAt`, `IsJointIntegralSolution.hasDerivAt`,
   `IsJointIntegralSolution.abs_derivWithin_lt_one`, `IsJointIntegralSolution.abs_deriv_lt_one`,
   `IsJointIntegralSolution.contDiffOn_top`, `exists_nonzero_smooth_data_jointIntegralSolution`.

## Main declarations

* `coordMass`, `jointPicardVec`, `jointPicardField`, `momentumLipBound`, `jointLipBounds`.
* `exists_mem_bieleckiCoordLipZeroSet_iff`, `exists_mem_bieleckiCoordLipZeroSet_iff_of_pos`,
  `isClosed_and_nonempty_bieleckiLipZeroSet`, `isClosed_and_nonempty_bieleckiCoordLipZeroSet`,
  `isClosed_and_nonempty_jointCoordLipZeroSet`, `bieleckiPicard_contraction_and_unique`.
* `scaledMassLowerBound_pos`, `m_bare_pos_of_small`, `coordMass_eq_of_abs_le`,
  `scaledMassLowerBound_le_coordMass`, `scaledMassLowerBound_not_pos_of_eq_threshold`.
* `div_sqrt_sq_add_sq_eq_sqrt_one_sub`, `jointPicard_mapsTo_coordLipZeroSet`,
  `exists_lipschitz_jointPicardField`, `existsUnique_fixedPoint_jointPicard`.
* `IsJointIntegralSolution`, `existsUnique_global_integral_solution`,
  `IsJointIntegralSolution.hasDerivWithinAt`, `IsJointIntegralSolution.hasDerivAt`,
  `IsJointIntegralSolution.abs_derivWithin_lt_one`, `IsJointIntegralSolution.contDiffOn_top`,
  `exists_nonzero_smooth_data_jointIntegralSolution`.

## Source correspondence

* `FLTZ_joint_evol_final.tex`:
  * Section 3.1 (Remarks following `\label{Global}`).
  * Section 3.2 (`\label{Global Int}`,
    Remark and Lemma preceding `\label{contraction}`, and Corollary
    concluding `\label{Global Int}`).
  * Appendix A (Lemma preceding `\label{Unique Global}`).

## Formalization Notes

* In Section 3.1 (Remark following `\label{Global}`) and Section 3.2,
  the radiation smallness hypothesis is written non-strictly as
  `‖V₀‖_{L^∞} + (1 / 2) ‖V₁‖_{L^1} ≤ m_bare / |a|` while `\label{Scaled mass bound}` asserts
  strict positivity `m_V > 0`. At equality (`scaledMassLowerBound_not_pos_of_eq_threshold`),
  `m_V = 0` and `coordMass m_bare a V₀ V₁ 0 0 0 = 0`; strict positivity and well-posedness hold
  under `‖V₀‖_{L^∞} + (1 / 2) ‖V₁‖_{L^1} < m_bare / |a|`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_03149

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval NNReal

/-! ### 1. Carriers for the 3-Component Joint Picard–Volterra System -/

section Carriers

/-- Coordinate-time dynamical mass `m(t, Q, W) = m_bare - a U_stat(t, Q) - a V(t, Q) - a W`. -/
def coordMass (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) (t Q W : ℝ) : ℝ :=
  m_bare - a * statWave a (t, Q) - a * freeWave V₀ V₁ (t, Q) - a * W

/-- Definitional unfolding of `coordMass`. -/
theorem coordMass_def (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) (t Q W : ℝ) :
    coordMass m_bare a V₀ V₁ t Q W =
      m_bare - a * statWave a (t, Q) - a * freeWave V₀ V₁ (t, Q) - a * W := by rfl

@[simp, grind =]
theorem coordMass_zero (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) :
    coordMass m_bare a V₀ V₁ 0 0 0 = m_bare - a * V₀ 0 := by
  simp only [coordMass_def, statWave_zero_fst, abs_zero, mul_zero, sub_zero, freeWave_zero_fst]

/-- Three-component velocity-force-source vector field `f(q, t)` in `EuclideanSpace ℝ (Fin 3)`
for `q = (Q, p, W)` and coordinate time `t : ℝ`. -/
def jointPicardVec (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let m := coordMass m_bare a V₀ V₁ t (q 0) (q 2)
  let denom := Real.sqrt (m ^ 2 + q 1 ^ 2)
  WithLp.toLp 2
    ![q 1 / denom,
      -(a ^ 2 / 2) * (q 1 / denom) +
        a * (m / denom) * partialSpace (freeWave V₀ V₁) (t, q 0),
      (a / 2) * (m / denom)]

/-- Definitional unfolding of `jointPicardVec`. -/
theorem jointPicardVec_def (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    jointPicardVec m_bare a V₀ V₁ q t =
      let m := coordMass m_bare a V₀ V₁ t (q 0) (q 2)
      let denom := Real.sqrt (m ^ 2 + q 1 ^ 2)
      WithLp.toLp 2
        ![q 1 / denom,
          -(a ^ 2 / 2) * (q 1 / denom) +
            a * (m / denom) * partialSpace (freeWave V₀ V₁) (t, q 0),
          (a / 2) * (m / denom)] := by rfl

@[simp, grind =]
theorem jointPicardVec_zero (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    jointPicardVec m_bare a V₀ V₁ q t 0 =
      q 1 / Real.sqrt (coordMass m_bare a V₀ V₁ t (q 0) (q 2) ^ 2 + q 1 ^ 2) := by rfl

@[simp, grind =]
theorem jointPicardVec_one (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    jointPicardVec m_bare a V₀ V₁ q t 1 =
      -(a ^ 2 / 2) * (q 1 / Real.sqrt (coordMass m_bare a V₀ V₁ t (q 0) (q 2) ^ 2 + q 1 ^ 2)) +
        a * (coordMass m_bare a V₀ V₁ t (q 0) (q 2) /
          Real.sqrt (coordMass m_bare a V₀ V₁ t (q 0) (q 2) ^ 2 + q 1 ^ 2)) *
          partialSpace (freeWave V₀ V₁) (t, q 0) := by rfl

@[simp, grind =]
theorem jointPicardVec_two (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    jointPicardVec m_bare a V₀ V₁ q t 2 =
      (a / 2) * (coordMass m_bare a V₀ V₁ t (q 0) (q 2) /
        Real.sqrt (coordMass m_bare a V₀ V₁ t (q 0) (q 2) ^ 2 + q 1 ^ 2)) := by rfl

/-- Non-autonomous Picard–Volterra integrand sending `(q, t)` to `jointPicardVec ... q (t : ℝ)`. -/
def jointPicardField (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 3) × ℝ≥0 → EuclideanSpace ℝ (Fin 3) :=
  fun x ↦ jointPicardVec m_bare a V₀ V₁ x.1 (x.2 : ℝ)

/-- Definitional unfolding of `jointPicardField`. -/
theorem jointPicardField_def (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) :
    jointPicardField m_bare a V₀ V₁ =
      fun x : EuclideanSpace ℝ (Fin 3) × ℝ≥0 ↦ jointPicardVec m_bare a V₀ V₁ x.1 (x.2 : ℝ) := by
  rfl

@[simp, grind =]
theorem jointPicardField_apply (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ≥0) :
    jointPicardField m_bare a V₀ V₁ (q, t) = jointPicardVec m_bare a V₀ V₁ q (t : ℝ) := by rfl

/-- Baseline momentum Lipschitz bound `a² / 2 + |a| ‖V₀'‖_{L^∞(ℝ)} + |a| ‖V₁‖_{L^∞(ℝ)}`. -/
def momentumLipBound (a : ℝ) (V₀ V₁ : ℝ → ℝ) : ℝ :=
  a ^ 2 / 2 + |a| * MeasureTheory.lpNorm (deriv V₀) ∞ MeasureTheory.volume +
    |a| * MeasureTheory.lpNorm V₁ ∞ MeasureTheory.volume

/-- Definitional unfolding of `momentumLipBound`. -/
theorem momentumLipBound_def (a : ℝ) (V₀ V₁ : ℝ → ℝ) :
    momentumLipBound a V₀ V₁ =
      a ^ 2 / 2 + |a| * MeasureTheory.lpNorm (deriv V₀) ∞ MeasureTheory.volume +
        |a| * MeasureTheory.lpNorm V₁ ∞ MeasureTheory.volume := by rfl

/-- Nonnegativity of `momentumLipBound`. -/
theorem momentumLipBound_nonneg (a : ℝ) (V₀ V₁ : ℝ → ℝ) : 0 ≤ momentumLipBound a V₀ V₁ := by
  rw [momentumLipBound_def]
  exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (abs_nonneg a) lpNorm_nonneg))
    (mul_nonneg (abs_nonneg a) lpNorm_nonneg)

/-- Per-coordinate Lipschitz constant vector `(1, K, |a| / 2)` on `Fin 3`. -/
def jointLipBounds (a K : ℝ) : Fin 3 → ℝ := ![1, K, |a| / 2]

/-- Definitional unfolding of `jointLipBounds`. -/
theorem jointLipBounds_def (a K : ℝ) : jointLipBounds a K = ![1, K, |a| / 2] := by rfl

@[simp, grind =] theorem jointLipBounds_zero (a K : ℝ) : jointLipBounds a K 0 = 1 := by rfl
@[simp, grind =] theorem jointLipBounds_one (a K : ℝ) : jointLipBounds a K 1 = K := by rfl
@[simp, grind =] theorem jointLipBounds_two (a K : ℝ) : jointLipBounds a K 2 = |a| / 2 := by rfl

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- Coordinatewise nonnegativity of `jointLipBounds a K` when `0 ≤ K`. -/
theorem jointLipBounds_nonneg {a K : ℝ} (hK : 0 ≤ K) (i : Fin 3) : 0 ≤ jointLipBounds a K i := by
  rcases fin3_eq i with rfl | rfl | rfl
  · simp only [jointLipBounds_zero, zero_le_one]
  · simpa only [jointLipBounds_one] using hK
  · simp only [jointLipBounds_two]; positivity

end Carriers

/-! ### 2. Bielecki Subsets, Weight Invariance, and Volterra Contraction Bridges -/

section BieleckiBridges

/-- For `γ > 0` and nonnegative `k : Fin n → ℝ`, a curve `q : ℝ≥0 → EuclideanSpace ℝ (Fin n)`
lifts to `MeasureTheory.bieleckiCoordLipZeroSet γ k` iff `q 0 = 0` and each coordinate is
`k i`-Lipschitz. -/
theorem exists_mem_bieleckiCoordLipZeroSet_iff {n : ℕ} {γ : ℝ} {k : Fin n → ℝ}
    (hγ : 0 < γ) (hk : ∀ i : Fin n, 0 ≤ k i) (q : ℝ≥0 → EuclideanSpace ℝ (Fin n)) :
    (∃ q_γ ∈ MeasureTheory.bieleckiCoordLipZeroSet γ k,
        (q_γ : ℝ≥0 → EuclideanSpace ℝ (Fin n)) = q) ↔
      q 0 = 0 ∧ ∀ (i : Fin n) (t t' : ℝ≥0), |q t i - q t' i| ≤ k i * |(t : ℝ) - (t' : ℝ)| := by
  refine ⟨?_, fun ⟨hq0, hqlip⟩ ↦ ⟨BieleckiMap.ofCoordLipZero hγ hk q hq0 hqlip,
    BieleckiMap.ofCoordLipZero_mem_bieleckiCoordLipZeroSet hγ hk q hq0 hqlip, rfl⟩⟩
  rintro ⟨_, ⟨hq0, hqlip⟩, rfl⟩; exact ⟨hq0, hqlip⟩

/-- Exponential-weight invariance: for fixed nonnegative `k` and `γ₁ > 0`, `γ₂ > 0`, the sets of
underlying curves in `bieleckiCoordLipZeroSet γ₁ k` and `bieleckiCoordLipZeroSet γ₂ k` agree. -/
theorem exists_mem_bieleckiCoordLipZeroSet_iff_of_pos {n : ℕ} {γ₁ γ₂ : ℝ} {k : Fin n → ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hk : ∀ i : Fin n, 0 ≤ k i)
    (q : ℝ≥0 → EuclideanSpace ℝ (Fin n)) :
    (∃ q₁ ∈ MeasureTheory.bieleckiCoordLipZeroSet γ₁ k,
        (q₁ : ℝ≥0 → EuclideanSpace ℝ (Fin n)) = q) ↔
      ∃ q₂ ∈ MeasureTheory.bieleckiCoordLipZeroSet γ₂ k,
        (q₂ : ℝ≥0 → EuclideanSpace ℝ (Fin n)) = q := by
  rw [exists_mem_bieleckiCoordLipZeroSet_iff hγ₁ hk,
    exists_mem_bieleckiCoordLipZeroSet_iff hγ₂ hk]

/-- Closedness, nonemptiness, and underlying-curve characterization of
`MeasureTheory.bieleckiLipZeroSet γ k` for `0 < γ` and `0 ≤ k`. -/
theorem isClosed_and_nonempty_bieleckiLipZeroSet {γ k : ℝ} (hγ : 0 < γ) (hk : 0 ≤ k) :
    IsClosed (MeasureTheory.bieleckiLipZeroSet γ k) ∧
      (MeasureTheory.bieleckiLipZeroSet γ k).Nonempty ∧
      ∀ l : ℝ≥0 → ℝ,
        (∃ l_γ ∈ MeasureTheory.bieleckiLipZeroSet γ k, (l_γ : ℝ≥0 → ℝ) = l) ↔
          l 0 = 0 ∧ ∀ t t' : ℝ≥0, |l t - l t'| ≤ k * |(t : ℝ) - (t' : ℝ)| := by
  refine ⟨isClosed_bieleckiLipZeroSet γ k, nonempty_bieleckiLipZeroSet hk, fun l ↦ ⟨?_,
    fun ⟨hl0, hllip⟩ ↦ ⟨BieleckiMap.ofLipZero hγ hk l hl0 hllip,
      BieleckiMap.ofLipZero_mem_bieleckiLipZeroSet hγ hk l hl0 hllip, rfl⟩⟩⟩
  rintro ⟨_, ⟨hl0, hllip⟩, rfl⟩; exact ⟨hl0, hllip⟩

/-- Closedness, nonemptiness, and Cartesian-product coordinate characterization of
`MeasureTheory.bieleckiCoordLipZeroSet γ k` when `∀ i, 0 ≤ k i`. -/
theorem isClosed_and_nonempty_bieleckiCoordLipZeroSet {n : ℕ} (γ : ℝ) {k : Fin n → ℝ}
    (hk : ∀ i : Fin n, 0 ≤ k i) :
    IsClosed (MeasureTheory.bieleckiCoordLipZeroSet γ k) ∧
      (MeasureTheory.bieleckiCoordLipZeroSet γ k).Nonempty ∧
      ∀ q : MeasureTheory.BieleckiMap γ (EuclideanSpace ℝ (Fin n)),
        q ∈ MeasureTheory.bieleckiCoordLipZeroSet γ k ↔
          ∀ i : Fin n, q.coord i ∈ MeasureTheory.bieleckiLipZeroSet γ (k i) :=
  ⟨isClosed_bieleckiCoordLipZeroSet γ k, nonempty_bieleckiCoordLipZeroSet hk, fun _ ↦
    mem_bieleckiCoordLipZeroSet_iff_coord⟩

/-- Closedness and nonemptiness of `bieleckiCoordLipZeroSet γ (jointLipBounds a K)` for `0 ≤ K`. -/
theorem isClosed_and_nonempty_jointCoordLipZeroSet (γ a : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    IsClosed (MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K)) ∧
      (MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K)).Nonempty :=
  ⟨isClosed_bieleckiCoordLipZeroSet γ (jointLipBounds a K),
    nonempty_bieleckiCoordLipZeroSet (jointLipBounds_nonneg hK)⟩

/-- On any closed nonempty invariant subset `Y ⊆ MeasureTheory.BieleckiMap γ X` of a Banach space
`X` with continuous integrands and Lipschitz constant `L < γ` (`0 < γ`), the Picard–Volterra map
is `ContractingWith (Real.toNNReal (L / γ))` and admits a unique fixed point in `Y`. -/
theorem bieleckiPicard_contraction_and_unique {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {γ L : ℝ} (hγ : 0 < γ) (hL : L < γ)
    {x₀ : X} {f : X × ℝ≥0 → X} {Y : Set (MeasureTheory.BieleckiMap γ X)}
    (hY_closed : IsClosed Y) (hY_nonempty : Y.Nonempty)
    (hCont : ∀ q ∈ Y, Continuous fun τ : ℝ≥0 ↦ f (q τ, τ))
    (hMaps : ∀ q ∈ Y, ∃ Fq ∈ Y, ∀ t : ℝ≥0, Fq t = MeasureTheory.bieleckiPicardRaw f x₀ q t)
    (hLip : ∀ q₁ ∈ Y, ∀ q₂ ∈ Y, ∀ τ : ℝ≥0,
      ‖f (q₂ τ, τ) - f (q₁ τ, τ)‖ ≤ L * ‖q₂ τ - q₁ τ‖) :
    ContractingWith (Real.toNNReal (L / γ)) (MeasureTheory.bieleckiPicardMap hMaps) ∧
      ∃! q : MeasureTheory.BieleckiMap γ X,
        q ∈ Y ∧ ∀ t : ℝ≥0, q t = MeasureTheory.bieleckiPicardRaw f x₀ q t := by
  have hInt := fun q hq ↦ intervalIntegrable_bieleckiPicardRaw_of_continuous (hCont q hq)
  exact ⟨contractingWith_of_bieleckiPicard_of_pos hγ hL hInt hLip (bieleckiPicardMap_apply hMaps),
    existsUnique_fixedPoint_bieleckiPicard hY_closed hY_nonempty hInt hMaps hL hLip⟩

end BieleckiBridges

/-! ### 3. Dynamical Mass Lower Bound and Equality-Threshold Counterexample -/

section MassLowerBound

/-- Strict positivity `0 < scaledMassLowerBound m_bare a V₀ V₁` under `a ≠ 0` and
`‖V₀‖_{L^∞(ℝ)} + (1 / 2) ‖V₁‖_{L^1(ℝ)} < m_bare / |a|`. -/
theorem scaledMassLowerBound_pos {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ} (ha : a ≠ 0)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|) :
    0 < scaledMassLowerBound m_bare a V₀ V₁ := by
  rw [scaledMassLowerBound_def]
  linarith [(lt_div_iff₀' (abs_pos.mpr ha)).mp hsmall]

/-- Strict radiation smallness with `a ≠ 0` implies `0 < m_bare`. -/
theorem m_bare_pos_of_small {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ} (ha : a ≠ 0)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|) :
    0 < m_bare := by
  have hnn : 0 ≤ |a| * (lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume) :=
    mul_nonneg (abs_nonneg a) (add_nonneg lpNorm_nonneg (mul_nonneg (by positivity) lpNorm_nonneg))
  have hpos := scaledMassLowerBound_pos ha hsmall
  rw [scaledMassLowerBound_def] at hpos; linarith

/-- Inside the forward light cone (`0 ≤ t` and `|Q| ≤ t`), `coordMass` simplifies to
`m_bare - a V(t, Q) + (a² / 2) t - a W`. -/
theorem coordMass_eq_of_abs_le (m_bare a : ℝ) (V₀ V₁ : ℝ → ℝ) {t Q W : ℝ}
    (ht : 0 ≤ t) (hQ : |Q| ≤ t) :
    coordMass m_bare a V₀ V₁ t Q W =
      m_bare - a * freeWave V₀ V₁ (t, Q) + (a ^ 2 / 2) * t - a * W := by
  rw [coordMass_def, statWave_eq_of_abs_le (x := (t, Q)) ht hQ]; ring

/-- Lower bound `scaledMassLowerBound m_bare a V₀ V₁ ≤ coordMass m_bare a V₀ V₁ t Q W` for
`0 ≤ t`, `|Q| ≤ t`, and `|W| ≤ (|a| / 2) * t` under continuous compactly supported data. -/
theorem scaledMassLowerBound_le_coordMass {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ}
    (hV₀ : Continuous V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    {t Q W : ℝ} (ht : 0 ≤ t) (hQ : |Q| ≤ t) (hW : |W| ≤ (|a| / 2) * t) :
    scaledMassLowerBound m_bare a V₀ V₁ ≤ coordMass m_bare a V₀ V₁ t Q W := by
  rw [coordMass_eq_of_abs_le m_bare a V₀ V₁ ht hQ, scaledMassLowerBound_def]
  have haW : a * W ≤ (a ^ 2 / 2) * t := by
    calc a * W ≤ |a| * |W| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |a| * ((|a| / 2) * t) := mul_le_mul_of_nonneg_left hW (abs_nonneg a)
      _ = (|a| ^ 2 / 2) * t := by ring
      _ = (a ^ 2 / 2) * t := by rw [sq_abs]
  have haV : a * freeWave V₀ V₁ (t, Q) ≤
      |a| * (lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume) :=
    (le_abs_self _).trans <| (abs_mul a _).le.trans <|
      mul_le_mul_of_nonneg_left (abs_freeWave_le_lpNorm hV₀ hsupp₀ hV₁ hsupp₁ (t, Q))
        (abs_nonneg a)
  linarith

private lemma exists_bump_scaled (c : ℝ) :
    ∃ V₀ : ℝ → ℝ, V₀ 0 = c ∧ ContDiff ℝ (⊤ : ℕ∞) V₀ ∧ HasCompactSupport V₀ ∧
      MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume = |c| := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let V₀ : ℝ → ℝ := fun x ↦ c * b x
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) V₀ := contDiff_const.mul b.contDiff
  have hsupp : HasCompactSupport V₀ := b.hasCompactSupport.mul_left
  refine ⟨V₀, by simp [V₀, hb0], hcd, hsupp,
    lpNorm_top_eq_of_attained (x₀ := 0) hcd.continuous hsupp (fun x ↦ ?_) ?_⟩
  · rw [abs_mul, abs_of_nonneg b.nonneg]
    exact mul_le_of_le_one_right (abs_nonneg c) b.le_one
  · simp [V₀, hb0]

/-- Equality-threshold counterexample: for every `m_bare > 0` and `a ≠ 0`, there exist `C^∞`
compactly supported `V₀, V₁` satisfying `‖V₀‖_{L^∞(ℝ)} + (1 / 2) ‖V₁‖_{L^1(ℝ)} ≤ m_bare / |a|`,
yet `scaledMassLowerBound m_bare a V₀ V₁ = 0` (`¬ 0 < scaledMassLowerBound m_bare a V₀ V₁`) and
`coordMass m_bare a V₀ V₁ 0 0 0 = 0`. -/
theorem scaledMassLowerBound_not_pos_of_eq_threshold {m_bare a : ℝ}
    (hm : 0 < m_bare) (ha : a ≠ 0) :
    ∃ V₀ V₁ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) V₀ ∧ HasCompactSupport V₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) V₁ ∧ HasCompactSupport V₁ ∧
      MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
        (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume ≤ m_bare / |a| ∧
      scaledMassLowerBound m_bare a V₀ V₁ = 0 ∧
      ¬ 0 < scaledMassLowerBound m_bare a V₀ V₁ ∧
      coordMass m_bare a V₀ V₁ 0 0 0 = 0 := by
  obtain ⟨V₀, hV₀0, hcd, hsupp, hnorm⟩ := exists_bump_scaled (m_bare / a)
  rw [abs_div, abs_of_pos hm] at hnorm
  have hmV : scaledMassLowerBound m_bare a V₀ 0 = 0 := by
    rw [scaledMassLowerBound_def, hnorm, lpNorm_zero, mul_zero, add_zero,
      mul_div_cancel₀ _ (abs_ne_zero.mpr ha), sub_self]
  refine ⟨V₀, 0, hcd, hsupp, contDiff_const, HasCompactSupport.zero, ?_, hmV,
    by rw [hmV]; exact lt_irrefl 0, ?_⟩
  · rw [hnorm, lpNorm_zero, mul_zero, add_zero]
  · rw [coordMass_zero, hV₀0, mul_div_cancel₀ _ ha, sub_self]

end MassLowerBound

/-! ### 4. Invariance and Uniform Lipschitz Continuity of the Joint Picard Operator -/

section PicardEstimates

private lemma abs_le_sqrt_sq_add_sq_left (m p : ℝ) : |m| ≤ Real.sqrt (m ^ 2 + p ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p])

private lemma abs_le_sqrt_sq_add_sq_right (m p : ℝ) : |p| ≤ Real.sqrt (m ^ 2 + p ^ 2) := by
  rw [add_comm]; exact abs_le_sqrt_sq_add_sq_left p m

private lemma abs_div_sqrt_sq_add_sq_le_one_left (m p : ℝ) :
    |m / Real.sqrt (m ^ 2 + p ^ 2)| ≤ 1 := by
  by_cases hr : Real.sqrt (m ^ 2 + p ^ 2) = 0
  · simp [hr]
  · have hpos := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_le_sqrt_sq_add_sq_left m p

private lemma abs_div_sqrt_sq_add_sq_le_one_right (m p : ℝ) :
    |p / Real.sqrt (m ^ 2 + p ^ 2)| ≤ 1 := by
  rw [add_comm]; exact abs_div_sqrt_sq_add_sq_le_one_left p m

private lemma abs_div_sqrt_sq_add_sq_lt_one {m : ℝ} (hm : 0 < m) (p : ℝ) :
    |p / Real.sqrt (m ^ 2 + p ^ 2)| < 1 := by
  have hr : 0 < Real.sqrt (m ^ 2 + p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hr, div_lt_one hr, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith [sq_pos_of_pos hm])

/-- Lorentz-factor identity `m / √(m² + p²) = √(1 - (p / √(m² + p²))²)` when `0 < m`. -/
theorem div_sqrt_sq_add_sq_eq_sqrt_one_sub {m : ℝ} (hm : 0 < m) (p : ℝ) :
    m / Real.sqrt (m ^ 2 + p ^ 2) = Real.sqrt (1 - (p / Real.sqrt (m ^ 2 + p ^ 2)) ^ 2) := by
  have hpos_sq : 0 < m ^ 2 + p ^ 2 := by positivity
  have hr : 0 < Real.sqrt (m ^ 2 + p ^ 2) := Real.sqrt_pos.mpr hpos_sq
  have hsq : 1 - (p / Real.sqrt (m ^ 2 + p ^ 2)) ^ 2 = (m / Real.sqrt (m ^ 2 + p ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hpos_sq.le]; field_simp; ring
  rw [hsq, Real.sqrt_sq (div_pos hm hr).le]

private lemma abs_sqrt_sq_add_sq_sub_le (m₁ p₁ m₂ p₂ : ℝ) :
    |Real.sqrt (m₁ ^ 2 + p₁ ^ 2) - Real.sqrt (m₂ ^ 2 + p₂ ^ 2)| ≤ |m₁ - m₂| + |p₁ - p₂| := by
  set r₁ := Real.sqrt (m₁ ^ 2 + p₁ ^ 2)
  set r₂ := Real.sqrt (m₂ ^ 2 + p₂ ^ 2)
  have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
  by_cases hsum : r₁ + r₂ = 0
  · have hr₁ : r₁ = 0 := by linarith
    have hr₂ : r₂ = 0 := by linarith
    rw [hr₁, hr₂, sub_self, abs_zero]; positivity
  · have hpos : 0 < r₁ + r₂ := lt_of_le_of_ne (by positivity) (Ne.symm hsum)
    have hprod : (r₁ - r₂) * (r₁ + r₂) = (m₁ - m₂) * (m₁ + m₂) + (p₁ - p₂) * (p₁ + p₂) := by
      have h₁ : r₁ ^ 2 = m₁ ^ 2 + p₁ ^ 2 := Real.sq_sqrt (by positivity)
      have h₂ : r₂ ^ 2 = m₂ ^ 2 + p₂ ^ 2 := Real.sq_sqrt (by positivity)
      linear_combination h₁ - h₂
    have h_eq : r₁ - r₂ =
        (m₁ - m₂) * ((m₁ + m₂) / (r₁ + r₂)) + (p₁ - p₂) * ((p₁ + p₂) / (r₁ + r₂)) := by
      apply mul_right_cancel₀ hpos.ne'; rw [hprod]; field_simp
    have hm_le : |(m₁ + m₂) / (r₁ + r₂)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact (abs_add_le m₁ m₂).trans
        (add_le_add (abs_le_sqrt_sq_add_sq_left m₁ p₁) (abs_le_sqrt_sq_add_sq_left m₂ p₂))
    have hp_le : |(p₁ + p₂) / (r₁ + r₂)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact (abs_add_le p₁ p₂).trans
        (add_le_add (abs_le_sqrt_sq_add_sq_right m₁ p₁) (abs_le_sqrt_sq_add_sq_right m₂ p₂))
    rw [h_eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |m₁ - m₂| * |(m₁ + m₂) / (r₁ + r₂)| + |p₁ - p₂| * |(p₁ + p₂) / (r₁ + r₂)|
        ≤ |m₁ - m₂| * 1 + |p₁ - p₂| * 1 := by gcongr
      _ = |m₁ - m₂| + |p₁ - p₂| := by ring

private lemma abs_div_sub_div_le {a₁ a₂ r₁ r₂ m_V : ℝ} (hm_V : 0 < m_V)
    (hr₁ : m_V ≤ r₁) (hr₂ : m_V ≤ r₂) (ha₁ : |a₁| ≤ r₁) :
    |a₂ / r₂ - a₁ / r₁| ≤ (|a₂ - a₁| + |r₁ - r₂|) / m_V := by
  have hr₁_pos : 0 < r₁ := hm_V.trans_le hr₁
  have hr₂_pos : 0 < r₂ := hm_V.trans_le hr₂
  have hsplit : a₂ / r₂ - a₁ / r₁ = (a₂ - a₁) / r₂ + (a₁ / r₁) * ((r₁ - r₂) / r₂) := by
    field_simp; ring
  have ha₁_div : |a₁ / r₁| ≤ 1 := by rwa [abs_div, abs_of_pos hr₁_pos, div_le_one hr₁_pos]
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_mul, abs_div (r₁ - r₂), abs_of_pos hr₂_pos, add_div]
  refine add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hm_V hr₂) ?_
  calc |a₁ / r₁| * (|r₁ - r₂| / r₂) ≤ 1 * (|r₁ - r₂| / m_V) :=
      mul_le_mul ha₁_div (div_le_div_of_nonneg_left (abs_nonneg _) hm_V hr₂)
        (by positivity) zero_le_one
    _ = |r₁ - r₂| / m_V := one_mul _

private lemma abs_vel_and_lorentz_sub_le {m_V m₁ p₁ m₂ p₂ : ℝ}
    (hm_V : 0 < m_V) (hm₁ : m_V ≤ m₁) (hm₂ : m_V ≤ m₂) :
    |p₂ / Real.sqrt (m₂ ^ 2 + p₂ ^ 2) - p₁ / Real.sqrt (m₁ ^ 2 + p₁ ^ 2)| ≤
        (2 / m_V) * (|m₂ - m₁| + |p₂ - p₁|) ∧
      |m₂ / Real.sqrt (m₂ ^ 2 + p₂ ^ 2) - m₁ / Real.sqrt (m₁ ^ 2 + p₁ ^ 2)| ≤
        (2 / m_V) * (|m₂ - m₁| + |p₂ - p₁|) := by
  have hr₁ : m_V ≤ Real.sqrt (m₁ ^ 2 + p₁ ^ 2) :=
    hm₁.trans ((le_abs_self m₁).trans (abs_le_sqrt_sq_add_sq_left m₁ p₁))
  have hr₂ : m_V ≤ Real.sqrt (m₂ ^ 2 + p₂ ^ 2) :=
    hm₂.trans ((le_abs_self m₂).trans (abs_le_sqrt_sq_add_sq_left m₂ p₂))
  have hrad := abs_sqrt_sq_add_sq_sub_le m₁ p₁ m₂ p₂
  rw [abs_sub_comm m₁ m₂, abs_sub_comm p₁ p₂] at hrad
  refine ⟨(abs_div_sub_div_le hm_V hr₁ hr₂ (abs_le_sqrt_sq_add_sq_right m₁ p₁)).trans ?_,
    (abs_div_sub_div_le hm_V hr₁ hr₂ (abs_le_sqrt_sq_add_sq_left m₁ p₁)).trans ?_⟩ <;>
    · rw [mul_comm (2 / m_V), mul_div_assoc', div_le_div_iff_of_pos_right hm_V]
      linarith [abs_nonneg (m₂ - m₁), abs_nonneg (p₂ - p₁)]

private lemma continuous_freeWave_of_continuous {V₀ V₁ : ℝ → ℝ}
    (hV₀ : Continuous V₀) (hV₁ : Continuous V₁) : Continuous (freeWave V₀ V₁) := by
  have hprim : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, V₁ s) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hV₁.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
  have heq : freeWave V₀ V₁ = fun x : ℝ × ℝ ↦ (1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
      (1 / 2) * ((∫ s in (0 : ℝ)..(x.2 + x.1), V₁ s) - ∫ s in (0 : ℝ)..(x.2 - x.1), V₁ s) :=
    funext fun x ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hV₁.intervalIntegrable (μ := volume) 0 (x.2 - x.1))
        (hV₁.intervalIntegrable (μ := volume) (x.2 - x.1) (x.2 + x.1))
      rw [freeWave_def]; linarith
  rw [heq]
  exact (continuous_const.mul ((hV₀.comp (continuous_snd.add continuous_fst)).add
    (hV₀.comp (continuous_snd.sub continuous_fst)))).add
    (continuous_const.mul ((hprim.comp (continuous_snd.add continuous_fst)).sub
      (hprim.comp (continuous_snd.sub continuous_fst))))

private lemma continuous_statWave (a : ℝ) : Continuous (statWave a) := by
  rw [funext (statWave_def a)]
  exact continuous_const.mul
    ((continuous_snd.add continuous_fst).abs.add (continuous_snd.sub continuous_fst).abs)

private lemma continuous_partialSpace_freeWave {V₀ V₁ : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁) :
    Continuous (partialSpace (freeWave V₀ V₁)) := by
  rw [funext (partialSpace_freeWave (hV₀.differentiable one_ne_zero) hV₁)]
  have hdV₀ := hV₀.continuous_deriv_one
  exact continuous_const.mul
    ((((hdV₀.comp (continuous_snd.add continuous_fst)).add
      (hdV₀.comp (continuous_snd.sub continuous_fst))).add
      (hV₁.comp (continuous_snd.add continuous_fst))).sub
      (hV₁.comp (continuous_snd.sub continuous_fst)))

private lemma abs_jointPicardVec_le (m_bare a : ℝ) {V₀ V₁ : ℝ → ℝ} {K : ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁) (hK : momentumLipBound a V₀ V₁ ≤ K)
    (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i : Fin 3) :
    |jointPicardVec m_bare a V₀ V₁ q t i| ≤ jointLipBounds a K i := by
  set m := coordMass m_bare a V₀ V₁ t (q 0) (q 2)
  have hu : |q 1 / Real.sqrt (m ^ 2 + q 1 ^ 2)| ≤ 1 := abs_div_sqrt_sq_add_sq_le_one_right m (q 1)
  have hw : |m / Real.sqrt (m ^ 2 + q 1 ^ 2)| ≤ 1 := abs_div_sqrt_sq_add_sq_le_one_left m (q 1)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · simpa only [jointPicardVec_zero, jointLipBounds_zero] using hu
  · simp only [jointPicardVec_one, jointLipBounds_one]
    have hdV := abs_partialSpace_freeWave_le_lpNorm hV₀ hsupp₀ hV₁ hsupp₁ (t, q 0)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 2), abs_mul, abs_mul]
    calc (a ^ 2 / 2) * |q 1 / Real.sqrt (m ^ 2 + q 1 ^ 2)| +
            |a| * |m / Real.sqrt (m ^ 2 + q 1 ^ 2)| * |partialSpace (freeWave V₀ V₁) (t, q 0)|
        ≤ (a ^ 2 / 2) * 1 + |a| * 1 * (lpNorm (deriv V₀) ∞ volume + lpNorm V₁ ∞ volume) := by
          gcongr
      _ = momentumLipBound a V₀ V₁ := by rw [momentumLipBound_def]; ring
      _ ≤ K := hK
  · simp only [jointPicardVec_two, jointLipBounds_two]
    rw [abs_mul, abs_div, abs_of_pos (zero_lt_two' ℝ)]
    exact mul_le_of_le_one_right (by positivity) hw

private lemma coord_bounds_of_mem_jointCoordLipZeroSet {γ a K : ℝ}
    {q : MeasureTheory.BieleckiMap γ (EuclideanSpace ℝ (Fin 3))}
    (hq : q ∈ MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K)) (t : ℝ≥0) :
    |q t 0| ≤ (t : ℝ) ∧ |q t 2| ≤ (|a| / 2) * (t : ℝ) := by
  have h0 := hq.2 0 t 0
  have h2 := hq.2 2 t 0
  simp only [hq.1, PiLp.zero_apply, sub_zero, NNReal.coe_zero,
    abs_of_nonneg t.coe_nonneg, jointLipBounds_zero, jointLipBounds_two, one_mul] at h0 h2
  exact ⟨h0, h2⟩

private lemma bieleckiPicardRaw_coord_eq
    {f : EuclideanSpace ℝ (Fin 3) × ℝ≥0 → EuclideanSpace ℝ (Fin 3)}
    {q : ℝ≥0 → EuclideanSpace ℝ (Fin 3)} (hq : Continuous fun τ : ℝ≥0 ↦ f (q τ, τ))
    (i : Fin 3) (t : ℝ≥0) :
    MeasureTheory.bieleckiPicardRaw f 0 q t i =
      ∫ τ in (0 : ℝ)..(t : ℝ), f (q (Real.toNNReal τ), Real.toNNReal τ) i := by
  let G : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦
    (0 : EuclideanSpace ℝ (Fin 3)) + ∫ τ in (0 : ℝ)..u, f (q (Real.toNNReal τ), Real.toNNReal τ)
  have hG_deriv : ∀ u : ℝ,
      HasDerivAt (fun s ↦ G s i) (f (q (Real.toNNReal u), Real.toNNReal u) i) u := fun u ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u
      (MeasureTheory.hasDerivAt_bieleckiPicardRaw_real 0 hq u)
  have hInt_i : IntervalIntegrable
      (fun τ : ℝ ↦ f (q (Real.toNNReal τ), Real.toNNReal τ) i) volume 0 (t : ℝ) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp hq).comp
      continuous_real_toNNReal).intervalIntegrable 0 (t : ℝ)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hG_deriv u) hInt_i
  have hG0 : G 0 i = 0 := by simp [G]
  rw [hftc, hG0, sub_zero]; rfl

/-- Well-definedness and invariance of the Picard–Volterra integral operator on
`MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K)` for `γ > 0`. -/
theorem jointPicard_mapsTo_coordLipZeroSet {m_bare a K γ : ℝ} {V₀ V₁ : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hK : momentumLipBound a V₀ V₁ ≤ K) (hγ : 0 < γ)
    {q : MeasureTheory.BieleckiMap γ (EuclideanSpace ℝ (Fin 3))}
    (hq : q ∈ MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K)) :
    (Continuous fun τ : ℝ≥0 ↦ jointPicardField m_bare a V₀ V₁ (q τ, τ)) ∧
      ∃ Fq ∈ MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K),
        ∀ t : ℝ≥0,
          Fq t = MeasureTheory.bieleckiPicardRaw (jointPicardField m_bare a V₀ V₁) 0 q t := by
  have hm_V_pos : 0 < scaledMassLowerBound m_bare a V₀ V₁ := scaledMassLowerBound_pos ha hsmall
  have hqc : ∀ i : Fin 3, Continuous (fun τ : ℝ≥0 ↦ q τ i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp q.continuous
  have hpair_cont : Continuous (fun τ : ℝ≥0 ↦ ((τ : ℝ), q τ 0)) :=
    continuous_subtype_val.prodMk (hqc 0)
  have hm_cont : Continuous (fun τ : ℝ≥0 ↦ coordMass m_bare a V₀ V₁ (τ : ℝ) (q τ 0) (q τ 2)) :=
    (((continuous_const.sub (continuous_const.mul ((continuous_statWave a).comp hpair_cont))).sub
      (continuous_const.mul ((continuous_freeWave_of_continuous hV₀.continuous hV₁).comp
        hpair_cont))).sub (continuous_const.mul (hqc 2)))
  have hdenom_cont := Real.continuous_sqrt.comp ((hm_cont.pow 2).add ((hqc 1).pow 2))
  have hdenom_ne : ∀ τ : ℝ≥0,
      Real.sqrt (coordMass m_bare a V₀ V₁ (τ : ℝ) (q τ 0) (q τ 2) ^ 2 + q τ 1 ^ 2) ≠ 0 := by
    intro τ
    obtain ⟨hQτ, hWτ⟩ := coord_bounds_of_mem_jointCoordLipZeroSet hq τ
    have hmτ := hm_V_pos.trans_le
      (scaledMassLowerBound_le_coordMass hV₀.continuous hsupp₀ hV₁ hsupp₁ τ.coe_nonneg hQτ hWτ)
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hu_cont := (hqc 1).div hdenom_cont hdenom_ne
  have hw_cont := hm_cont.div hdenom_cont hdenom_ne
  have hfield_cont : Continuous (fun τ : ℝ≥0 ↦ jointPicardField m_bare a V₀ V₁ (q τ, τ)) := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp (continuous_pi fun i ↦ ?_)
    rcases fin3_eq i with rfl | rfl | rfl
    · exact hu_cont
    · exact (continuous_const.mul hu_cont).add ((continuous_const.mul hw_cont).mul
        ((continuous_partialSpace_freeWave hV₀ hV₁).comp hpair_cont))
    · exact continuous_const.mul hw_cont
  refine ⟨hfield_cont, ?_⟩
  let Fq_raw := MeasureTheory.bieleckiPicardRaw (jointPicardField m_bare a V₀ V₁) 0 q
  have hK_nn : 0 ≤ K := (momentumLipBound_nonneg a V₀ V₁).trans hK
  have hFq_lip : ∀ (i : Fin 3) (t t' : ℝ≥0),
      |Fq_raw t i - Fq_raw t' i| ≤ jointLipBounds a K i * |(t : ℝ) - (t' : ℝ)| := by
    intro i t t'
    let G : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ (0 : EuclideanSpace ℝ (Fin 3)) +
      ∫ τ in (0 : ℝ)..u, jointPicardField m_bare a V₀ V₁ (q (Real.toNNReal τ), Real.toNNReal τ)
    have hG_deriv : ∀ u : ℝ, HasDerivAt (fun s ↦ G s i)
        (jointPicardField m_bare a V₀ V₁ (q (Real.toNNReal u), Real.toNNReal u) i) u := fun u ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt u
        (MeasureTheory.hasDerivAt_bieleckiPicardRaw_real 0 hfield_cont u)
    have hG_lip : LipschitzWith (Real.toNNReal (jointLipBounds a K i)) (fun s ↦ G s i) := by
      refine lipschitzWith_of_nnNorm_deriv_le (fun u ↦ (hG_deriv u).differentiableAt) fun u ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, (hG_deriv u).deriv, Real.norm_eq_abs,
        Real.coe_toNNReal _ (jointLipBounds_nonneg hK_nn i)]
      exact abs_jointPicardVec_le m_bare a hV₀ hsupp₀ hV₁ hsupp₁ hK
        (q (Real.toNNReal u)) (Real.toNNReal u : ℝ) i
    change |G (t : ℝ) i - G (t' : ℝ) i| ≤ _
    simpa [Real.coe_toNNReal _ (jointLipBounds_nonneg hK_nn i), Real.dist_eq] using
      hG_lip.dist_le_mul (t : ℝ) (t' : ℝ)
  exact ⟨BieleckiMap.ofCoordLipZero hγ (jointLipBounds_nonneg hK_nn) Fq_raw
      (MeasureTheory.bieleckiPicardRaw_zero _ _ _) hFq_lip,
    BieleckiMap.ofCoordLipZero_mem_bieleckiCoordLipZeroSet hγ (jointLipBounds_nonneg hK_nn)
      Fq_raw (MeasureTheory.bieleckiPicardRaw_zero _ _ _) hFq_lip, fun _ ↦ rfl⟩

private lemma norm_euclidean_fin3_le_sum (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
  have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_abs (x 0), sq_abs (x 1), sq_abs (x 2),
      abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt ((|x 0| + |x 1| + |x 2|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |x 0| + |x 1| + |x 2| := Real.sqrt_sq (by positivity)

/-- Uniform `γ`-independent Lipschitz continuity of `jointPicardField` along
`MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K)`. -/
theorem exists_lipschitz_jointPicardField {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 2 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : ContDiff ℝ 1 V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (γ K : ℝ),
      ∀ q₁ ∈ MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K),
      ∀ q₂ ∈ MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K),
      ∀ t : ℝ≥0,
        ‖jointPicardField m_bare a V₀ V₁ (q₂ t, t) -
            jointPicardField m_bare a V₀ V₁ (q₁ t, t)‖ ≤ L * ‖q₂ t - q₁ t‖ := by
  set m_V := scaledMassLowerBound m_bare a V₀ V₁
  have hm_V : 0 < m_V := scaledMassLowerBound_pos ha hsmall
  obtain ⟨K_V, hK_V⟩ := exists_lipschitzWith_freeWave hV₀ hsupp₀ hV₁ hsupp₁
  obtain ⟨K', hK'⟩ := exists_lipschitzWith_partialSpace_freeWave hV₀ hsupp₀ hV₁ hsupp₁
  set B_V : ℝ := lpNorm (deriv V₀) ∞ volume + lpNorm V₁ ∞ volume
  set C_m : ℝ := |a| * (K_V : ℝ) + |a|
  set C_u : ℝ := (2 / m_V) * (C_m + 1)
  have hB_V_nn : 0 ≤ B_V := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hC_m_nn : 0 ≤ C_m := by positivity
  have hC_u_nn : 0 ≤ C_u := by positivity
  let L₁ : ℝ := (a ^ 2 / 2) * C_u + |a| * (C_u * B_V + (K' : ℝ))
  have hL₁_nn : 0 ≤ L₁ := by dsimp [L₁]; positivity
  refine ⟨C_u + L₁ + (|a| / 2) * C_u, by positivity, fun γ K q₁ hq₁ q₂ hq₂ t ↦ ?_⟩
  obtain ⟨hQ₁, hW₁⟩ := coord_bounds_of_mem_jointCoordLipZeroSet hq₁ t
  obtain ⟨hQ₂, hW₂⟩ := coord_bounds_of_mem_jointCoordLipZeroSet hq₂ t
  set d := ‖q₂ t - q₁ t‖
  have hd : ∀ i : Fin 3, |q₂ t i - q₁ t i| ≤ d := fun i ↦ by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (q₂ t - q₁ t) i
  set m₁ := coordMass m_bare a V₀ V₁ (t : ℝ) (q₁ t 0) (q₁ t 2)
  set m₂ := coordMass m_bare a V₀ V₁ (t : ℝ) (q₂ t 0) (q₂ t 2)
  have hm₁_ge : m_V ≤ m₁ := scaledMassLowerBound_le_coordMass hV₀.continuous hsupp₀
    hV₁.continuous hsupp₁ t.coe_nonneg hQ₁ hW₁
  have hm₂_ge : m_V ≤ m₂ := scaledMassLowerBound_le_coordMass hV₀.continuous hsupp₀
    hV₁.continuous hsupp₁ t.coe_nonneg hQ₂ hW₂
  have hV_diff : |freeWave V₀ V₁ ((t : ℝ), q₂ t 0) - freeWave V₀ V₁ ((t : ℝ), q₁ t 0)| ≤
      (K_V : ℝ) * d := by
    have h := hK_V.dist_le_mul ((t : ℝ), q₂ t 0) ((t : ℝ), q₁ t 0)
    rw [Real.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hd 0) K_V.coe_nonneg)
  have hdV_diff : |partialSpace (freeWave V₀ V₁) ((t : ℝ), q₂ t 0) -
      partialSpace (freeWave V₀ V₁) ((t : ℝ), q₁ t 0)| ≤ (K' : ℝ) * d := by
    have h := hK'.dist_le_mul ((t : ℝ), q₂ t 0) ((t : ℝ), q₁ t 0)
    rw [Real.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hd 0) K'.coe_nonneg)
  have hm_diff : |m₂ - m₁| ≤ C_m * d := by
    have hsub : m₂ - m₁ = -(a * (freeWave V₀ V₁ ((t : ℝ), q₂ t 0) -
        freeWave V₀ V₁ ((t : ℝ), q₁ t 0))) - a * (q₂ t 2 - q₁ t 2) := by
      rw [show m₁ = _ from coordMass_eq_of_abs_le m_bare a V₀ V₁ t.coe_nonneg hQ₁,
        show m₂ = _ from coordMass_eq_of_abs_le m_bare a V₀ V₁ t.coe_nonneg hQ₂]; ring
    rw [hsub]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    calc |a| * |freeWave V₀ V₁ ((t : ℝ), q₂ t 0) - freeWave V₀ V₁ ((t : ℝ), q₁ t 0)| +
            |a| * |q₂ t 2 - q₁ t 2|
        ≤ |a| * ((K_V : ℝ) * d) + |a| * d := add_le_add
          (mul_le_mul_of_nonneg_left hV_diff (abs_nonneg a))
          (mul_le_mul_of_nonneg_left (hd 2) (abs_nonneg a))
      _ = C_m * d := by ring
  obtain ⟨hu_raw, hw_raw⟩ := abs_vel_and_lorentz_sub_le hm_V hm₁_ge hm₂_ge
  have hu_diff : |q₂ t 1 / Real.sqrt (m₂ ^ 2 + q₂ t 1 ^ 2) -
      q₁ t 1 / Real.sqrt (m₁ ^ 2 + q₁ t 1 ^ 2)| ≤ C_u * d :=
    hu_raw.trans <| (mul_le_mul_of_nonneg_left (add_le_add hm_diff (hd 1)) (by positivity)).trans_eq
      (by ring)
  have hw_diff : |m₂ / Real.sqrt (m₂ ^ 2 + q₂ t 1 ^ 2) -
      m₁ / Real.sqrt (m₁ ^ 2 + q₁ t 1 ^ 2)| ≤ C_u * d :=
    hw_raw.trans <| (mul_le_mul_of_nonneg_left (add_le_add hm_diff (hd 1)) (by positivity)).trans_eq
      (by ring)
  set diff := jointPicardField m_bare a V₀ V₁ (q₂ t, t) -
    jointPicardField m_bare a V₀ V₁ (q₁ t, t)
  have hdiff0 : |diff 0| ≤ C_u * d := by
    simpa only [diff, PiLp.sub_apply, jointPicardField_apply, jointPicardVec_zero] using hu_diff
  have hdiff1 : |diff 1| ≤ L₁ * d := by
    have hdV₂ : |partialSpace (freeWave V₀ V₁) ((t : ℝ), q₂ t 0)| ≤ B_V :=
      abs_partialSpace_freeWave_le_lpNorm (hV₀.of_le one_le_two) hsupp₀ hV₁.continuous hsupp₁ _
    have hw₁_le : |m₁ / Real.sqrt (m₁ ^ 2 + q₁ t 1 ^ 2)| ≤ 1 :=
      abs_div_sqrt_sq_add_sq_le_one_left m₁ (q₁ t 1)
    have hsplit : diff 1 = -(a ^ 2 / 2) * (q₂ t 1 / Real.sqrt (m₂ ^ 2 + q₂ t 1 ^ 2) -
          q₁ t 1 / Real.sqrt (m₁ ^ 2 + q₁ t 1 ^ 2)) +
        a * ((m₂ / Real.sqrt (m₂ ^ 2 + q₂ t 1 ^ 2) - m₁ / Real.sqrt (m₁ ^ 2 + q₁ t 1 ^ 2)) *
            partialSpace (freeWave V₀ V₁) ((t : ℝ), q₂ t 0) +
          (m₁ / Real.sqrt (m₁ ^ 2 + q₁ t 1 ^ 2)) *
            (partialSpace (freeWave V₀ V₁) ((t : ℝ), q₂ t 0) -
              partialSpace (freeWave V₀ V₁) ((t : ℝ), q₁ t 0))) := by
      simp only [diff, PiLp.sub_apply, jointPicardField_apply, jointPicardVec_one]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ a ^ 2 / 2), abs_mul]
    calc (a ^ 2 / 2) * |q₂ t 1 / Real.sqrt (m₂ ^ 2 + q₂ t 1 ^ 2) -
              q₁ t 1 / Real.sqrt (m₁ ^ 2 + q₁ t 1 ^ 2)| +
            |a| * |(m₂ / Real.sqrt (m₂ ^ 2 + q₂ t 1 ^ 2) - m₁ / Real.sqrt (m₁ ^ 2 + q₁ t 1 ^ 2)) *
              partialSpace (freeWave V₀ V₁) ((t : ℝ), q₂ t 0) +
              (m₁ / Real.sqrt (m₁ ^ 2 + q₁ t 1 ^ 2)) *
                (partialSpace (freeWave V₀ V₁) ((t : ℝ), q₂ t 0) -
                  partialSpace (freeWave V₀ V₁) ((t : ℝ), q₁ t 0))|
        ≤ (a ^ 2 / 2) * (C_u * d) + |a| * ((C_u * d) * B_V + 1 * ((K' : ℝ) * d)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hu_diff (by positivity))
            (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg a))
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul hw_diff hdV₂ (abs_nonneg _) (by positivity))
            (mul_le_mul hw₁_le hdV_diff (abs_nonneg _) zero_le_one)
      _ = L₁ * d := by dsimp [L₁]; ring
  have hdiff2 : |diff 2| ≤ (|a| / 2) * C_u * d := by
    have hsplit : diff 2 = (a / 2) * (m₂ / Real.sqrt (m₂ ^ 2 + q₂ t 1 ^ 2) -
        m₁ / Real.sqrt (m₁ ^ 2 + q₁ t 1 ^ 2)) := by
      simp only [diff, PiLp.sub_apply, jointPicardField_apply, jointPicardVec_two]; ring
    rw [hsplit, abs_mul, abs_div, abs_of_pos (zero_lt_two' ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hw_diff (by positivity)
  calc ‖diff‖ ≤ |diff 0| + |diff 1| + |diff 2| := norm_euclidean_fin3_le_sum diff
    _ ≤ C_u * d + L₁ * d + (|a| / 2) * C_u * d := by gcongr
    _ = (C_u + L₁ + (|a| / 2) * C_u) * d := by ring

end PicardEstimates

/-! ### 5. Global Existence, Unconditional Uniqueness, ODE Reduction, and `C^∞` Bootstrap -/

section GlobalIntegralSystem

/-- Existence of `L ≥ 0` such that for every `γ > L` and `K ≥ momentumLipBound a V₀ V₁`, the joint
Picard–Volterra operator has a unique fixed point in
`MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K)`. -/
theorem existsUnique_fixedPoint_jointPicard {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 2 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : ContDiff ℝ 1 V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {γ K : ℝ}, L < γ → momentumLipBound a V₀ V₁ ≤ K →
      ∃! q : MeasureTheory.BieleckiMap γ (EuclideanSpace ℝ (Fin 3)),
        q ∈ MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K) ∧
          ∀ t : ℝ≥0,
            q t = MeasureTheory.bieleckiPicardRaw (jointPicardField m_bare a V₀ V₁) 0 q t := by
  obtain ⟨L, hL_nn, hLip⟩ := exists_lipschitz_jointPicardField ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall
  refine ⟨L, hL_nn, fun {γ K} hLγ hK ↦ ?_⟩
  have hγ : 0 < γ := hL_nn.trans_lt hLγ
  obtain ⟨hClosed, hNonempty⟩ :=
    isClosed_and_nonempty_jointCoordLipZeroSet γ a ((momentumLipBound_nonneg a V₀ V₁).trans hK)
  have hMapsAll := fun q (hq : q ∈ MeasureTheory.bieleckiCoordLipZeroSet γ (jointLipBounds a K)) ↦
    jointPicard_mapsTo_coordLipZeroSet ha (hV₀.of_le one_le_two) hsupp₀ hV₁.continuous hsupp₁
      hsmall hK hγ hq
  exact (bieleckiPicard_contraction_and_unique hγ hLγ hClosed hNonempty
    (fun q hq ↦ (hMapsAll q hq).1) (fun q hq ↦ (hMapsAll q hq).2) (hLip γ K)).2

/-- Global forward-time solution `(Q, p, W)` on `[0, ∞)` of the three coupled integral equations. -/
def IsJointIntegralSolution (m_bare a : ℝ) (V₀ V₁ Q p W : ℝ → ℝ) : Prop :=
  ContinuousOn Q (Set.Ici 0) ∧ ContinuousOn p (Set.Ici 0) ∧ ContinuousOn W (Set.Ici 0) ∧
    ∀ x₀ : ℝ, 0 ≤ x₀ →
      Q x₀ = (∫ t in (0 : ℝ)..x₀,
        p t / Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) ∧
      p x₀ = (∫ t in (0 : ℝ)..x₀,
        (-(a ^ 2 / 2) * (p t / Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) +
          a * (coordMass m_bare a V₀ V₁ t (Q t) (W t) /
            Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) *
            partialSpace (freeWave V₀ V₁) (t, Q t))) ∧
      W x₀ = ∫ t in (0 : ℝ)..x₀, (a / 2) *
        (coordMass m_bare a V₀ V₁ t (Q t) (W t) /
          Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2))

/-- Definitional unfolding of `IsJointIntegralSolution`. -/
theorem isJointIntegralSolution_iff (m_bare a : ℝ) (V₀ V₁ Q p W : ℝ → ℝ) :
    IsJointIntegralSolution m_bare a V₀ V₁ Q p W ↔
      ContinuousOn Q (Set.Ici 0) ∧ ContinuousOn p (Set.Ici 0) ∧ ContinuousOn W (Set.Ici 0) ∧
        ∀ x₀ : ℝ, 0 ≤ x₀ →
          Q x₀ = (∫ t in (0 : ℝ)..x₀,
            p t / Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) ∧
          p x₀ = (∫ t in (0 : ℝ)..x₀,
            (-(a ^ 2 / 2) *
                (p t / Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) +
              a * (coordMass m_bare a V₀ V₁ t (Q t) (W t) /
                Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) *
                partialSpace (freeWave V₀ V₁) (t, Q t))) ∧
          W x₀ = ∫ t in (0 : ℝ)..x₀, (a / 2) *
            (coordMass m_bare a V₀ V₁ t (Q t) (W t) /
              Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2)) := by rfl

private lemma sol_coord_eq {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (i : Fin 3) :
    ![Q x₀, p x₀, W x₀] i = ∫ t in (0 : ℝ)..x₀,
      jointPicardVec m_bare a V₀ V₁ (WithLp.toLp 2 ![Q t, p t, W t]) t i := by
  obtain ⟨hQ, hp, hW⟩ := hsol.2.2.2 x₀ hx₀
  rcases fin3_eq i with rfl | rfl | rfl
  · exact hQ
  · exact hp
  · exact hW

/-- Every forward-time integral solution vanishes at `x₀ = 0`. -/
theorem IsJointIntegralSolution.zero_eval {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) :
    Q 0 = 0 ∧ p 0 = 0 ∧ W 0 = 0 := by
  obtain ⟨hQ0, hp0, hW0⟩ := hsol.2.2.2 0 le_rfl
  simp only [intervalIntegral.integral_same] at hQ0 hp0 hW0
  exact ⟨hQ0, hp0, hW0⟩

private lemma intervalIntegrable_coord_of_solution {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W)
    (i : Fin 3) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    IntervalIntegrable
      (fun t : ℝ ↦ jointPicardVec m_bare a V₀ V₁ (WithLp.toLp 2 ![Q t, p t, W t]) t i)
      volume s₁ s₂ := by
  let Q₀ : ℝ → ℝ := fun t ↦ Q (max 0 t)
  let p₀ : ℝ → ℝ := fun t ↦ p (max 0 t)
  let W₀ : ℝ → ℝ := fun t ↦ W (max 0 t)
  have hQ₀ : Continuous Q₀ :=
    hsol.1.comp_continuous (continuous_const.max continuous_id) fun t ↦ le_max_left 0 t
  have hp₀ : Continuous p₀ :=
    hsol.2.1.comp_continuous (continuous_const.max continuous_id) fun t ↦ le_max_left 0 t
  have hW₀ : Continuous W₀ :=
    hsol.2.2.1.comp_continuous (continuous_const.max continuous_id) fun t ↦ le_max_left 0 t
  let g₀ : ℝ → ℝ := fun t ↦
    jointPicardVec m_bare a V₀ V₁ (WithLp.toLp 2 ![Q₀ t, p₀ t, W₀ t]) t i
  have hpair : Continuous (fun t : ℝ ↦ (t, Q₀ t)) := continuous_id.prodMk hQ₀
  have hm₀_meas : Measurable (fun t : ℝ ↦ coordMass m_bare a V₀ V₁ t (Q₀ t) (W₀ t)) :=
    (((continuous_const.sub (continuous_const.mul ((continuous_statWave a).comp hpair))).sub
      (continuous_const.mul ((continuous_freeWave_of_continuous hV₀.continuous hV₁).comp
        hpair))).sub (continuous_const.mul hW₀)).measurable
  have hdenom_meas :=
    Real.continuous_sqrt.measurable.comp ((hm₀_meas.pow_const 2).add (hp₀.measurable.pow_const 2))
  have hg₀_meas : Measurable g₀ := by
    rcases fin3_eq i with rfl | rfl | rfl
    · exact hp₀.measurable.div hdenom_meas
    · exact ((hp₀.measurable.div hdenom_meas).const_mul (-(a ^ 2 / 2))).add
        (((hm₀_meas.div hdenom_meas).const_mul a).mul
          ((continuous_partialSpace_freeWave hV₀ hV₁).comp hpair).measurable)
    · exact (hm₀_meas.div hdenom_meas).const_mul (a / 2)
  let K := momentumLipBound a V₀ V₁
  have hg₀_int : IntervalIntegrable g₀ volume s₁ s₂ := by
    refine (intervalIntegrable_const (c := jointLipBounds a K i)).mono_fun
      hg₀_meas.aestronglyMeasurable (.of_forall fun t ↦ ?_)
    change ‖g₀ t‖ ≤ ‖jointLipBounds a K i‖
    rw [Real.norm_eq_abs, Real.norm_of_nonneg
      (jointLipBounds_nonneg (momentumLipBound_nonneg a V₀ V₁) i)]
    exact abs_jointPicardVec_le m_bare a hV₀ hsupp₀ hV₁ hsupp₁ le_rfl _ t i
  refine hg₀_int.congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := by
    rcases le_total s₁ s₂ with hle | hle
    · rw [uIoc_of_le hle] at ht; exact hs₁.trans ht.1.le
    · rw [uIoc_of_ge hle] at ht; exact hs₂.trans ht.1.le
  simp only [g₀, Q₀, p₀, W₀, max_eq_right ht0]

/-- Every forward-time integral solution satisfies the `(1, K, |a| / 2)` Lipschitz bounds on
`[0, ∞)` with `K = momentumLipBound a V₀ V₁`. -/
theorem IsJointIntegralSolution.lipschitz_bounds {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W)
    {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    |Q t - Q t'| ≤ |t - t'| ∧
      |p t - p t'| ≤ momentumLipBound a V₀ V₁ * |t - t'| ∧
      |W t - W t'| ≤ (|a| / 2) * |t - t'| := by
  have hcoord : ∀ i : Fin 3, |![Q t, p t, W t] i - ![Q t', p t', W t'] i| ≤
      jointLipBounds a (momentumLipBound a V₀ V₁) i * |t - t'| := by
    intro i
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_coord_of_solution hV₀ hsupp₀ hV₁ hsupp₁ hsol i le_rfl ht')
      (intervalIntegrable_coord_of_solution hV₀ hsupp₀ hV₁ hsupp₁ hsol i ht' ht)
    have hdiff : ![Q t, p t, W t] i - ![Q t', p t', W t'] i = ∫ s in t'..t,
        jointPicardVec m_bare a V₀ V₁ (WithLp.toLp 2 ![Q s, p s, W s]) s i := by
      rw [sol_coord_eq hsol ht i, sol_coord_eq hsol ht' i]; linarith
    rw [hdiff, ← Real.norm_eq_abs, ← Real.norm_eq_abs (t - t')]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_jointPicardVec_le m_bare a hV₀ hsupp₀ hV₁ hsupp₁ le_rfl _ s i
  exact ⟨by simpa using hcoord 0, by simpa using hcoord 1, by simpa using hcoord 2⟩

/-- Along any forward-time integral solution `(Q, p, W)`, `|Q t| ≤ t`, `|W t| ≤ (|a| / 2) * t`,
and `scaledMassLowerBound` bounds `coordMass` from below on `[0, ∞)`. -/
theorem IsJointIntegralSolution.scaledMassLowerBound_le {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {t : ℝ} (ht : 0 ≤ t) :
    |Q t| ≤ t ∧ |W t| ≤ (|a| / 2) * t ∧
      coordMass m_bare a V₀ V₁ t (Q t) (W t) =
        m_bare - a * freeWave V₀ V₁ (t, Q t) + (a ^ 2 / 2) * t - a * W t ∧
      scaledMassLowerBound m_bare a V₀ V₁ ≤ coordMass m_bare a V₀ V₁ t (Q t) (W t) := by
  obtain ⟨hQ0, _, hW0⟩ := hsol.zero_eval
  obtain ⟨hQ_lip, _, hW_lip⟩ := hsol.lipschitz_bounds hV₀ hsupp₀ hV₁ hsupp₁ ht le_rfl
  rw [hQ0, sub_zero, sub_zero, abs_of_nonneg ht] at hQ_lip
  rw [hW0, sub_zero, sub_zero, abs_of_nonneg ht] at hW_lip
  exact ⟨hQ_lip, hW_lip, coordMass_eq_of_abs_le m_bare a V₀ V₁ ht hQ_lip,
    scaledMassLowerBound_le_coordMass hV₀.continuous hsupp₀ hV₁ hsupp₁ ht hQ_lip hW_lip⟩

/-- Global existence and unconditional uniqueness on `[0, ∞)` for `IsJointIntegralSolution`
under `a ≠ 0`, compactly supported data (`V₀` of class `C^2`, `V₁` of class `C^1`), and
`‖V₀‖_{L^∞(ℝ)} + (1 / 2) ‖V₁‖_{L^1(ℝ)} < m_bare / |a|`. -/
theorem existsUnique_global_integral_solution {m_bare a : ℝ} {V₀ V₁ : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 2 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : ContDiff ℝ 1 V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|) :
    ∃ Q p W : ℝ → ℝ, IsJointIntegralSolution m_bare a V₀ V₁ Q p W ∧
      ∀ Q' p' W' : ℝ → ℝ, IsJointIntegralSolution m_bare a V₀ V₁ Q' p' W' →
        Set.EqOn Q' Q (Set.Ici 0) ∧ Set.EqOn p' p (Set.Ici 0) ∧ Set.EqOn W' W (Set.Ici 0) := by
  let K := momentumLipBound a V₀ V₁
  obtain ⟨L, hL_nn, hUniqueFP⟩ :=
    existsUnique_fixedPoint_jointPicard ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall
  let γ := L + 1
  have hγ : 0 < γ := hL_nn.trans_lt (lt_add_one L)
  obtain ⟨q, ⟨hq_mem, hq_fp⟩, hq_uniq⟩ := hUniqueFP (lt_add_one L) (le_refl K)
  obtain ⟨hq_cont_field, _⟩ :=
    jointPicard_mapsTo_coordLipZeroSet ha (hV₀.of_le one_le_two) hsupp₀ hV₁.continuous hsupp₁
      hsmall (le_refl K) hγ hq_mem
  let coordFn (i : Fin 3) : ℝ → ℝ := fun t ↦ q (Real.toNNReal t) i
  have hcont : ∀ i : Fin 3, Continuous (coordFn i) := fun i ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp q.continuous).comp
      continuous_real_toNNReal
  have hsol : IsJointIntegralSolution m_bare a V₀ V₁ (coordFn 0) (coordFn 1) (coordFn 2) := by
    refine ⟨(hcont 0).continuousOn, (hcont 1).continuousOn, (hcont 2).continuousOn,
      fun x₀ hx₀ ↦ ?_⟩
    have hcoord : ∀ i : Fin 3, coordFn i x₀ = ∫ t in (0 : ℝ)..x₀, jointPicardVec m_bare a V₀ V₁
        (WithLp.toLp 2 ![coordFn 0 t, coordFn 1 t, coordFn 2 t]) t i := by
      intro i
      change q (Real.toNNReal x₀) i = _
      rw [hq_fp (Real.toNNReal x₀), bieleckiPicardRaw_coord_eq hq_cont_field i (Real.toNNReal x₀),
        Real.coe_toNNReal x₀ hx₀]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx₀] at ht
      have hvec : q (Real.toNNReal t) =
          WithLp.toLp 2 ![coordFn 0 t, coordFn 1 t, coordFn 2 t] := by
        ext j; rcases fin3_eq j with rfl | rfl | rfl <;> rfl
      rw [jointPicardField_apply, Real.coe_toNNReal t ht.1, hvec]
    exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
  refine ⟨coordFn 0, coordFn 1, coordFn 2, hsol, fun Q' p' W' hsol' ↦ ?_⟩
  let q'_raw : ℝ≥0 → EuclideanSpace ℝ (Fin 3) := fun t ↦
    WithLp.toLp 2 ![Q' (t : ℝ), p' (t : ℝ), W' (t : ℝ)]
  obtain ⟨hQ'0, hp'0, hW'0⟩ := hsol'.zero_eval
  have hq'0 : q'_raw 0 = 0 := by
    ext i; rcases fin3_eq i with rfl | rfl | rfl <;> simp [q'_raw, hQ'0, hp'0, hW'0]
  have hq'_lip : ∀ (i : Fin 3) (t t' : ℝ≥0),
      |q'_raw t i - q'_raw t' i| ≤ jointLipBounds a K i * |(t : ℝ) - (t' : ℝ)| := by
    intro i t t'
    obtain ⟨h0, h1, h2⟩ := hsol'.lipschitz_bounds (hV₀.of_le one_le_two) hsupp₀ hV₁.continuous
      hsupp₁ t.coe_nonneg t'.coe_nonneg
    rcases fin3_eq i with rfl | rfl | rfl <;> simpa [q'_raw, K]
  let q' := BieleckiMap.ofCoordLipZero hγ (jointLipBounds_nonneg (momentumLipBound_nonneg a V₀ V₁))
    q'_raw hq'0 hq'_lip
  have hq'_mem := BieleckiMap.ofCoordLipZero_mem_bieleckiCoordLipZeroSet hγ
    (jointLipBounds_nonneg (momentumLipBound_nonneg a V₀ V₁)) q'_raw hq'0 hq'_lip
  obtain ⟨hq'_cont_field, _⟩ :=
    jointPicard_mapsTo_coordLipZeroSet ha (hV₀.of_le one_le_two) hsupp₀ hV₁.continuous hsupp₁
      hsmall (le_refl K) hγ hq'_mem
  have hq'_fp : ∀ t : ℝ≥0,
      q' t = MeasureTheory.bieleckiPicardRaw (jointPicardField m_bare a V₀ V₁) 0 q' t := by
    intro t; ext i
    rw [bieleckiPicardRaw_coord_eq hq'_cont_field i t]
    change ![Q' (t : ℝ), p' (t : ℝ), W' (t : ℝ)] i = _
    refine (sol_coord_eq hsol' t.coe_nonneg i).trans (intervalIntegral.integral_congr fun s hs ↦ ?_)
    rw [uIcc_of_le t.coe_nonneg] at hs
    simp only [jointPicardField_apply, BieleckiMap.ofCoordLipZero_apply, q'_raw,
      Real.coe_toNNReal s hs.1]
  have hq'_eq : q' = q := hq_uniq q' ⟨hq'_mem, hq'_fp⟩
  have heq_coord : ∀ (i : Fin 3) {x₀ : ℝ}, 0 ≤ x₀ →
      ![Q' x₀, p' x₀, W' x₀] i = coordFn i x₀ := fun i {x₀} hx₀ ↦ by
    have h := congrArg (fun r : BieleckiMap γ (EuclideanSpace ℝ (Fin 3)) ↦
      r (Real.toNNReal x₀) i) hq'_eq
    simpa [q', q'_raw, coordFn, Real.coe_toNNReal x₀ hx₀] using h
  exact ⟨fun x₀ hx₀ ↦ heq_coord 0 hx₀, fun x₀ hx₀ ↦ heq_coord 1 hx₀, fun x₀ hx₀ ↦ heq_coord 2 hx₀⟩

private lemma hasDerivWithinAt_Ici_of_integral {F g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) (hF : ∀ x₀ : ℝ, 0 ≤ x₀ → F x₀ = ∫ t in (0 : ℝ)..x₀, g t)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) : HasDerivWithinAt F (g x₀) (Set.Ici 0) x₀ := by
  let g₀ : ℝ → ℝ := fun t ↦ g (max 0 t)
  have hg₀ : Continuous g₀ :=
    hg.comp_continuous (continuous_const.max continuous_id) fun t ↦ le_max_left 0 t
  have hprim : HasDerivWithinAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, g₀ t) (g x₀) (Set.Ici 0) x₀ := by
    simpa only [g₀, max_eq_right hx₀] using
      (hg₀.integral_hasStrictDerivAt 0 x₀).hasDerivAt.hasDerivWithinAt (s := Set.Ici 0)
  refine hprim.congr (fun u hu ↦ (hF u hu).trans (intervalIntegral.integral_congr fun t ht ↦ ?_))
    ((hF x₀ hx₀).trans (intervalIntegral.integral_congr fun t ht ↦ ?_))
  · rw [uIcc_of_le hu] at ht; simp only [g₀, max_eq_right ht.1]
  · rw [uIcc_of_le hx₀] at ht; simp only [g₀, max_eq_right ht.1]

/-- Right-hand differential equations (`HasDerivWithinAt ... (Set.Ici 0)`) satisfied by any
forward-time integral solution `(Q, p, W)` on `[0, ∞)`. -/
theorem IsJointIntegralSolution.hasDerivWithinAt {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    let m := coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀)
    let denom := Real.sqrt (m ^ 2 + p x₀ ^ 2)
    HasDerivWithinAt Q (p x₀ / denom) (Set.Ici 0) x₀ ∧
      HasDerivWithinAt p (-(a ^ 2 / 2) * (p x₀ / denom) +
        a * (m / denom) * partialSpace (freeWave V₀ V₁) (x₀, Q x₀)) (Set.Ici 0) x₀ ∧
      HasDerivWithinAt W ((a / 2) * (m / denom)) (Set.Ici 0) x₀ := by
  have hm_V_pos : 0 < scaledMassLowerBound m_bare a V₀ V₁ := scaledMassLowerBound_pos ha hsmall
  have hpair : ContinuousOn (fun t ↦ (t, Q t)) (Set.Ici 0) := continuousOn_id.prodMk hsol.1
  have hm_on : ContinuousOn (fun t ↦ coordMass m_bare a V₀ V₁ t (Q t) (W t)) (Set.Ici 0) :=
    (((continuousOn_const.sub (continuousOn_const.mul
      ((continuous_statWave a).comp_continuousOn hpair))).sub
      (continuousOn_const.mul ((continuous_freeWave_of_continuous hV₀.continuous
        hV₁).comp_continuousOn hpair))).sub (continuousOn_const.mul hsol.2.2.1))
  have hdenom_on := Real.continuous_sqrt.comp_continuousOn ((hm_on.pow 2).add (hsol.2.1.pow 2))
  have hdenom_ne : ∀ t ∈ Set.Ici (0 : ℝ),
      Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2) ≠ 0 := fun t ht ↦ by
    have hm_t := hm_V_pos.trans_le (hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ ht).2.2.2
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hu_on := hsol.2.1.div hdenom_on hdenom_ne
  have hw_on := hm_on.div hdenom_on hdenom_ne
  have hdV_on := (continuous_partialSpace_freeWave hV₀ hV₁).comp_continuousOn hpair
  exact ⟨hasDerivWithinAt_Ici_of_integral hu_on (fun u hu ↦ (hsol.2.2.2 u hu).1) hx₀,
    hasDerivWithinAt_Ici_of_integral
      ((continuousOn_const.mul hu_on).add ((continuousOn_const.mul hw_on).mul hdV_on))
      (fun u hu ↦ (hsol.2.2.2 u hu).2.1) hx₀,
    hasDerivWithinAt_Ici_of_integral (continuousOn_const.mul hw_on)
      (fun u hu ↦ (hsol.2.2.2 u hu).2.2) hx₀⟩

/-- Two-sided differential equations (`HasDerivAt`) satisfied on `(0, ∞)`. -/
theorem IsJointIntegralSolution.hasDerivAt {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    let m := coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀)
    let denom := Real.sqrt (m ^ 2 + p x₀ ^ 2)
    HasDerivAt Q (p x₀ / denom) x₀ ∧
      HasDerivAt p (-(a ^ 2 / 2) * (p x₀ / denom) +
        a * (m / denom) * partialSpace (freeWave V₀ V₁) (x₀, Q x₀)) x₀ ∧
      HasDerivAt W ((a / 2) * (m / denom)) x₀ := by
  obtain ⟨hdQ, hdp, hdW⟩ := hsol.hasDerivWithinAt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hx₀.le
  exact ⟨hdQ.hasDerivAt (Ici_mem_nhds hx₀), hdp.hasDerivAt (Ici_mem_nhds hx₀),
    hdW.hasDerivAt (Ici_mem_nhds hx₀)⟩

/-- Subluminal right-hand coordinate velocity `|derivWithin Q (Set.Ici 0) x₀| < 1` on `[0, ∞)`. -/
theorem IsJointIntegralSolution.abs_derivWithin_lt_one {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    |derivWithin Q (Set.Ici 0) x₀| < 1 := by
  rw [(hsol.hasDerivWithinAt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hx₀).1.derivWithin
    (uniqueDiffOn_Ici 0 x₀ hx₀)]
  exact abs_div_sqrt_sq_add_sq_lt_one ((scaledMassLowerBound_pos ha hsmall).trans_le
    (hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ hx₀).2.2.2) (p x₀)

/-- Subluminal two-sided coordinate velocity `|deriv Q x₀| < 1` on `(0, ∞)`. -/
theorem IsJointIntegralSolution.abs_deriv_lt_one {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    |deriv Q x₀| < 1 := by
  rw [(hsol.hasDerivAt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hx₀).1.deriv]
  exact abs_div_sqrt_sq_add_sq_lt_one ((scaledMassLowerBound_pos ha hsmall).trans_le
    (hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ hx₀.le).2.2.2) (p x₀)

/-- Smooth `C^∞` bootstrap on `[0, ∞)`: when `V₀, V₁` are `C^∞` and compactly supported, every
forward-time integral solution `(Q, p, W)` is `C^∞` on `Set.Ici 0`. -/
theorem IsJointIntegralSolution.contDiffOn_top {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ (⊤ : ℕ∞) V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) :
    ContDiffOn ℝ (⊤ : ℕ∞) Q (Set.Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ici 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) W (Set.Ici 0) := by
  have hV_sm : ContDiff ℝ (⊤ : ℕ∞) (freeWave V₀ V₁) := contDiff_freeWave hV₀ hV₁
  have hdV_sm : ContDiff ℝ (⊤ : ℕ∞) (partialSpace (freeWave V₀ V₁)) := by
    rw [funext (partialSpace_freeWave (hV₀.differentiable (by simp)) hV₁.continuous)]
    have hdV₀ : ContDiff ℝ (⊤ : ℕ∞) (deriv V₀) := hV₀.iterate_deriv 1
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ x.2 + x.1) := contDiff_snd.add contDiff_fst
    have hm : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ x.2 - x.1) := contDiff_snd.sub contDiff_fst
    exact contDiff_const.mul
      ((((hdV₀.comp hp).add (hdV₀.comp hm)).add (hV₁.comp hp)).sub (hV₁.comp hm))
  have hm_V_pos : 0 < scaledMassLowerBound m_bare a V₀ V₁ := scaledMassLowerBound_pos ha hsmall
  have h_step : ∀ {n : ℕ} {F R : ℝ → ℝ},
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt F (R t) (Set.Ici 0) t) →
      ContDiffOn ℝ n R (Set.Ici 0) → ContDiffOn ℝ (n + 1 : ℕ) F (Set.Ici 0) := by
    intro n F R hFR hR
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    exact ⟨fun t ht ↦ (hFR t ht).differentiableWithinAt, fun hω ↦ absurd hω WithTop.coe_ne_top,
      hR.congr fun t ht ↦ (hFR t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩
  have hind : ∀ n : ℕ, ContDiffOn ℝ n Q (Set.Ici 0) ∧ ContDiffOn ℝ n p (Set.Ici 0) ∧
      ContDiffOn ℝ n W (Set.Ici 0) := by
    intro n; induction n with
    | zero => exact ⟨contDiffOn_zero.mpr hsol.1, contDiffOn_zero.mpr hsol.2.1,
        contDiffOn_zero.mpr hsol.2.2.1⟩
    | succ n ih =>
      obtain ⟨hQ_n, hp_n, hW_n⟩ := ih
      have hpair_n := contDiffOn_id.prodMk hQ_n
      have hm_n : ContDiffOn ℝ n (fun t ↦ coordMass m_bare a V₀ V₁ t (Q t) (W t)) (Set.Ici 0) :=
        (((contDiffOn_const.sub (contDiffOn_const.mul ((hV_sm.of_le (by simp)).comp_contDiffOn
          hpair_n))).add (contDiffOn_const.mul contDiffOn_id)).sub
          (contDiffOn_const.mul hW_n)).congr fun t ht ↦
          (hsol.scaledMassLowerBound_le (hV₀.of_le (by simp)) hsupp₀ hV₁.continuous hsupp₁ ht).2.2.1
      have hrad_ne : ∀ t ∈ Set.Ici (0 : ℝ),
          coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2 ≠ 0 := fun t ht ↦ by
        have hm_t := hm_V_pos.trans_le
          (hsol.scaledMassLowerBound_le (hV₀.of_le (by simp)) hsupp₀ hV₁.continuous hsupp₁ ht).2.2.2
        positivity
      have hdenom_n := ((hm_n.pow 2).add (hp_n.pow 2)).sqrt hrad_ne
      have hdenom_ne : ∀ t ∈ Set.Ici (0 : ℝ),
          Real.sqrt (coordMass m_bare a V₀ V₁ t (Q t) (W t) ^ 2 + p t ^ 2) ≠ 0 :=
        fun t ht ↦ (Real.sqrt_ne_zero (by positivity)).mpr (hrad_ne t ht)
      have hu_n := hp_n.div hdenom_n hdenom_ne
      have hw_n := hm_n.div hdenom_n hdenom_ne
      have hdV_n := (hdV_sm.of_le (by simp)).comp_contDiffOn hpair_n
      have hderivs := fun t (ht : t ∈ Set.Ici (0 : ℝ)) ↦
        hsol.hasDerivWithinAt ha (hV₀.of_le (by simp)) hsupp₀ hV₁.continuous hsupp₁ hsmall ht
      exact ⟨h_step (fun t ht ↦ (hderivs t ht).1) hu_n,
        h_step (fun t ht ↦ (hderivs t ht).2.1)
          ((contDiffOn_const.mul hu_n).add ((contDiffOn_const.mul hw_n).mul hdV_n)),
        h_step (fun t ht ↦ (hderivs t ht).2.2) (contDiffOn_const.mul hw_n)⟩
  exact ⟨contDiffOn_infty.mpr fun n ↦ (hind n).1, contDiffOn_infty.mpr fun n ↦ (hind n).2.1,
    contDiffOn_infty.mpr fun n ↦ (hind n).2.2⟩

/-- Non-vacuity witness with nonzero smooth compactly supported radiation data yielding a unique
global `C^∞` forward-time integral solution. -/
theorem exists_nonzero_smooth_data_jointIntegralSolution {m_bare a : ℝ}
    (hm : 0 < m_bare) (ha : a ≠ 0) :
    ∃ V₀ V₁ Q p W : ℝ → ℝ, V₀ 0 ≠ 0 ∧ ContDiff ℝ (⊤ : ℕ∞) V₀ ∧ HasCompactSupport V₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) V₁ ∧ HasCompactSupport V₁ ∧
      MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
        (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a| ∧
      IsJointIntegralSolution m_bare a V₀ V₁ Q p W ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Q (Set.Ici 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) W (Set.Ici 0) := by
  obtain ⟨V₀, hV₀0, hcd, hsupp, hnorm⟩ := exists_bump_scaled (m_bare / (2 * a))
  have hsmall : lpNorm V₀ ∞ volume + (1 / 2) * lpNorm (0 : ℝ → ℝ) 1 volume < m_bare / |a| := by
    rw [hnorm, lpNorm_zero, mul_zero, add_zero, abs_div, abs_of_pos hm, abs_mul,
      abs_of_pos (zero_lt_two' ℝ), show m_bare / (2 * |a|) = (m_bare / |a|) / 2 by ring]
    exact half_lt_self (div_pos hm (abs_pos.mpr ha))
  obtain ⟨Q, p, W, hsol, _⟩ := existsUnique_global_integral_solution ha (hcd.of_le (by simp))
    hsupp contDiff_const HasCompactSupport.zero hsmall
  obtain ⟨hQ, hp, hW⟩ :=
    hsol.contDiffOn_top ha hcd hsupp contDiff_const HasCompactSupport.zero hsmall
  refine ⟨V₀, 0, Q, p, W, ?_, hcd, hsupp, contDiff_const, HasCompactSupport.zero,
    hsmall, hsol, hQ, hp, hW⟩
  rw [hV₀0]; exact div_ne_zero hm.ne' (mul_ne_zero two_ne_zero ha)

end GlobalIntegralSystem

end Papers.arxiv_2307_03149

end

end
