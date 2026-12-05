module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. A. Veliev, "On the differential
   operators of odd order with PT-symmetric periodic matrix coefficients", arXiv:2303.08703,
   https://arxiv.org/abs/2303.08703. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2303_08703.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# PT-Conjugate Reflection and Half-Line Solution Spaces

This module formalizes the PT-conjugate reflection operator `y(x) ↦ conj (y (-x))` on
vector-valued functions `ℝ → ℂᵐ`, its action on iterated derivatives and PT-symmetric matrix
differential expressions, the mapping of global eigenvalue ODE solutions to conjugate-eigenvalue
ODE solutions, the half-line `L²` norm reflection identity, and the antilinear isometric
bijection between the positive and negative half-line square-integrable solution spaces for real
spectral parameters under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.08703».ptReflect`, `Papers.«arxiv-2303.08703».iteratedDeriv_ptReflect`,
  `Papers.«arxiv-2303.08703».diffExpr_ptReflect`: PT-conjugate reflection and its action on
  iterated derivatives and PT-symmetric differential expressions.
* `Papers.«arxiv-2303.08703».isODESolution_ptReflect`,
  `Papers.«arxiv-2303.08703».isODESolution_ptReflect_iff`,
  `Papers.«arxiv-2303.08703».isODESolution_ptReflect_real`: conjugation of global eigenvalue ODE
  solutions under PT-symmetry.
* `Papers.«arxiv-2303.08703».setIntegral_Ioo_neg_ptReflect_norm_sq`,
  `Papers.«arxiv-2303.08703».eLpNorm_ptReflect_Iio`,
  `Papers.«arxiv-2303.08703».memLp_ptReflect_Iio_iff`,
  `Papers.«arxiv-2303.08703».lpConjReflectEquiv`: finite-interval and half-line `L²` norm
  reflection identities and the ambient antilinear isometric equivalence between `L²(0, ∞; ℂᵐ)`
  and `L²(-∞, 0; ℂᵐ)`.
* `Papers.«arxiv-2303.08703».solPlusSubmodule`, `Papers.«arxiv-2303.08703».solMinusSubmodule`,
  `Papers.«arxiv-2303.08703».solPlusLpSubmodule`,
  `Papers.«arxiv-2303.08703».solMinusLpSubmodule`: classical and `L²` half-line solution
  subspaces `S_+(λ)` and `S_-(λ)`.
* `Papers.«arxiv-2303.08703».solLpConjReflectEquiv`,
  `Papers.«arxiv-2303.08703».solSubmoduleConjReflectEquiv`,
  `Papers.«arxiv-2303.08703».finrank_solPlusSubmodule_eq_finrank_solMinusSubmodule`: antilinear
  isometric bijection between `S_+(λ)` and `S_-(λ)` for real `λ` and equality of dimensions.

## Source correspondence

* `main.tex` (`arXiv:2303.08703`, lines 144–219):
  * `Eq. (4)` and `Theorem 1(a)` (lines 152–159, 169–187):
    `Papers.«arxiv-2303.08703».iteratedDeriv_ptReflect`,
    `Papers.«arxiv-2303.08703».diffExpr_ptReflect`,
    `Papers.«arxiv-2303.08703».isODESolution_ptReflect`,
    `Papers.«arxiv-2303.08703».isODESolution_ptReflect_iff`.
  * `Eq. (5)` (lines 192–210):
    `Papers.«arxiv-2303.08703».setIntegral_Ioo_neg_ptReflect_norm_sq_eq_neg`,
    `Papers.«arxiv-2303.08703».setIntegral_Ioo_neg_ptReflect_norm_sq`,
    `Papers.«arxiv-2303.08703».eLpNorm_ptReflect_Iio`,
    `Papers.«arxiv-2303.08703».memLp_ptReflect_Iio_iff`.
  * `Theorem 1(b)` (lines 161–166, 189–219):
    `Papers.«arxiv-2303.08703».solPlusSubmodule`, `Papers.«arxiv-2303.08703».solMinusSubmodule`,
    `Papers.«arxiv-2303.08703».solPlusLpSubmodule`,
    `Papers.«arxiv-2303.08703».solMinusLpSubmodule`,
    `Papers.«arxiv-2303.08703».solLpConjReflectEquiv`,
    `Papers.«arxiv-2303.08703».solSubmoduleConjReflectEquiv`,
    `Papers.«arxiv-2303.08703».finrank_solPlusSubmodule_eq_finrank_solMinusSubmodule`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08703

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### 1. PT-Conjugate Reflection and Differential Expression Identity -/

section PTReflect

/-- PT-conjugate reflection of a vector-valued function `y : ℝ → Vec m`, mapping `x` to
`vecConj m (y (-x))`. -/
def ptReflect {m : ℕ} (y : ℝ → Vec m) (x : ℝ) : Vec m :=
  vecConj m (y (-x))

/-- Unapplied definitional expansion of `ptReflect`. -/
theorem ptReflect_def {m : ℕ} (y : ℝ → Vec m) :
    ptReflect y = fun x ↦ vecConj m (y (-x)) := by rfl

/-- Pointwise evaluation of `ptReflect`. -/
@[simp, grind =]
theorem ptReflect_apply {m : ℕ} (y : ℝ → Vec m) (x : ℝ) :
    ptReflect y x = vecConj m (y (-x)) := by rfl

/-- `ptReflect` is an involution. -/
@[simp]
theorem ptReflect_ptReflect {m : ℕ} (y : ℝ → Vec m) :
    ptReflect (ptReflect y) = y := by ext x i; simp

/-- `ptReflect` maps the zero function to zero. -/
@[simp]
theorem ptReflect_zero {m : ℕ} :
    ptReflect (0 : ℝ → Vec m) = 0 := by ext x i; simp

/-- Additivity of `ptReflect`. -/
theorem ptReflect_add {m : ℕ} (y₁ y₂ : ℝ → Vec m) :
    ptReflect (y₁ + y₂) = ptReflect y₁ + ptReflect y₂ := by ext x i; simp

/-- Negation preservation of `ptReflect`. -/
theorem ptReflect_neg {m : ℕ} (y : ℝ → Vec m) :
    ptReflect (-y) = -ptReflect y := by ext x i; simp

/-- Subtraction preservation of `ptReflect`. -/
theorem ptReflect_sub {m : ℕ} (y₁ y₂ : ℝ → Vec m) :
    ptReflect (y₁ - y₂) = ptReflect y₁ - ptReflect y₂ := by ext x i; simp

/-- Conjugate-linear scalar homogeneity of `ptReflect`. -/
theorem ptReflect_smul {m : ℕ} (c : ℂ) (y : ℝ → Vec m) :
    ptReflect (c • y) = star c • ptReflect y := by ext x i; simp

/-- Pointwise Euclidean norm invariance of `ptReflect`. -/
theorem norm_ptReflect_apply {m : ℕ} (y : ℝ → Vec m) (x : ℝ) :
    ‖ptReflect y x‖ = ‖y (-x)‖ :=
  (vecConj m).norm_map (y (-x))

private def vecConjRealLI (m : ℕ) : Vec m ≃ₗᵢ[ℝ] Vec m where
  toFun := vecConj m
  invFun := vecConj m
  left_inv := vecConj_involutive m
  right_inv := vecConj_involutive m
  map_add' := map_add (vecConj m)
  map_smul' r v := by ext i; simp
  norm_map' := (vecConj m).norm_map

private lemma deriv_vecConj_comp {m : ℕ} (g : ℝ → Vec m) (x : ℝ) :
    deriv (fun z ↦ vecConj m (g z)) x = vecConj m (deriv g x) := by
  let e : Vec m ≃L[ℝ] Vec m := (vecConjRealLI m).toContinuousLinearEquiv
  change deriv (fun z ↦ e (g z)) x = e (deriv g x)
  by_cases hg : DifferentiableAt ℝ g x
  · exact (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hg.hasDerivAt).deriv
  · have heg : ¬ DifferentiableAt ℝ (fun z ↦ e (g z)) x := fun h ↦
      hg (by simpa [Function.comp_def] using e.symm.toContinuousLinearMap.differentiableAt.comp x h)
    rw [deriv_zero_of_not_differentiableAt heg, deriv_zero_of_not_differentiableAt hg, map_zero]

private lemma iteratedDeriv_vecConj_comp {m : ℕ} :
    ∀ (k : ℕ) (g : ℝ → Vec m) (x : ℝ),
      iteratedDeriv k (fun z ↦ vecConj m (g z)) x = vecConj m (iteratedDeriv k g x)
  | 0, _, _ => by simp
  | k + 1, g, x => by
      rw [iteratedDeriv_succ, iteratedDeriv_succ,
        funext (iteratedDeriv_vecConj_comp k g), deriv_vecConj_comp]

/-- Action of `ptReflect` on iterated derivatives:
`iteratedDeriv k (ptReflect y) x = (-1 : ℂ) ^ k • vecConj m (iteratedDeriv k y (-x))`. -/
@[simp]
theorem iteratedDeriv_ptReflect {m : ℕ} (k : ℕ) (y : ℝ → Vec m) (x : ℝ) :
    iteratedDeriv k (ptReflect y) x = (-1 : ℂ) ^ k • vecConj m (iteratedDeriv k y (-x)) := by
  rw [ptReflect_def, iteratedDeriv_vecConj_comp k (fun z ↦ y (-z)) x, iteratedDeriv_comp_neg]
  ext i
  simp [Complex.real_smul]

/-- Differentiability of the `k`-th iterated derivative is preserved by `ptReflect`. -/
theorem differentiable_iteratedDeriv_ptReflect {m : ℕ} {k : ℕ} {y : ℝ → Vec m}
    (hy : Differentiable ℝ (iteratedDeriv k y)) :
    Differentiable ℝ (iteratedDeriv k (ptReflect y)) := by
  have heq : iteratedDeriv k (ptReflect y) =
      fun x ↦ (-1 : ℂ) ^ k • vecConjRealLI m (iteratedDeriv k y (-x)) :=
    funext (iteratedDeriv_ptReflect k y)
  rw [heq]
  exact (((-1 : ℂ) ^ k • ContinuousLinearMap.id ℂ (Vec m)).restrictScalars ℝ).differentiable.comp
    ((vecConjRealLI m).toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp
      (hy.comp differentiable_neg))

/-- Equivalence of differentiability of the `k`-th iterated derivative under `ptReflect`. -/
@[simp]
theorem differentiable_iteratedDeriv_ptReflect_iff {m : ℕ} {k : ℕ} {y : ℝ → Vec m} :
    Differentiable ℝ (iteratedDeriv k (ptReflect y)) ↔ Differentiable ℝ (iteratedDeriv k y) :=
  ⟨fun h ↦ by simpa only [ptReflect_ptReflect] using differentiable_iteratedDeriv_ptReflect h,
    differentiable_iteratedDeriv_ptReflect⟩

/-- For PT-symmetric coefficients `P`, the formal differential expression intertwines `ptReflect`
with coordinatewise conjugation and spatial reflection. -/
theorem diffExpr_ptReflect {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (y : ℝ → Vec m) (x : ℝ) :
    diffExpr P (ptReflect y) x = vecConj m (diffExpr P y (-x)) := by
  have hIpow : ∀ k : ℕ, Complex.I ^ k * (-1 : ℂ) ^ k = star (Complex.I ^ k) := fun k ↦ by
    rw [← mul_pow, mul_neg_one, Complex.star_def, map_pow, Complex.conj_I]
  rw [diffExpr_def, diffExpr_def, map_add, map_smulₛₗ, map_sum]
  congr 1
  · rw [iteratedDeriv_ptReflect, smul_smul, hIpow n]; rfl
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hPx : P r.rev x = (P r.rev (-x)).map star := by
      simpa only [neg_neg] using hP.conj_neg r.rev (-x)
    rw [iteratedDeriv_ptReflect, map_smul, smul_smul, hIpow (r : ℕ), hPx, ← vecConj_matCLM,
      map_smulₛₗ]
    rfl

end PTReflect

/-! ### 2. Conjugation of Global Eigenvalue ODE Solutions -/

section ODESolutionSymmetry

/-- Under PT-symmetric coefficients, if `y` is a global classical solution of the eigenvalue ODE
for `lam`, then `ptReflect y` is a global classical solution for `star lam`. -/
theorem isODESolution_ptReflect {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) {lam : ℂ} {y : ℝ → Vec m} (hy : IsODESolution P lam y) :
    IsODESolution P (star lam) (ptReflect y) := by
  rw [isODESolution_iff] at hy ⊢
  refine ⟨fun k ↦ differentiable_iteratedDeriv_ptReflect (hy.1 k), fun x ↦ ?_⟩
  rw [diffExpr_ptReflect hP y x, hy.2 (-x), map_smulₛₗ]
  rfl

/-- Equivalence characterization of `isODESolution_ptReflect`. -/
theorem isODESolution_ptReflect_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) {lam : ℂ} {y : ℝ → Vec m} :
    IsODESolution P (star lam) (ptReflect y) ↔ IsODESolution P lam y :=
  ⟨fun h ↦ by simpa only [star_star, ptReflect_ptReflect] using isODESolution_ptReflect hP h,
    isODESolution_ptReflect hP⟩

/-- For a real spectral parameter `lam : ℝ`, `ptReflect` preserves global solutions of the
eigenvalue ODE. -/
theorem isODESolution_ptReflect_real {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) {lam : ℝ} {y : ℝ → Vec m} (hy : IsODESolution P (lam : ℂ) y) :
    IsODESolution P (lam : ℂ) (ptReflect y) := by
  simpa only [Complex.star_def, Complex.conj_ofReal] using isODESolution_ptReflect hP hy

/-- Equivalence form of `isODESolution_ptReflect_real` for `lam : ℝ`. -/
theorem isODESolution_ptReflect_real_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) {lam : ℝ} {y : ℝ → Vec m} :
    IsODESolution P (lam : ℂ) (ptReflect y) ↔ IsODESolution P (lam : ℂ) y :=
  ⟨fun h ↦ by simpa only [ptReflect_ptReflect] using isODESolution_ptReflect_real hP h,
    isODESolution_ptReflect_real hP⟩

/-- Conjugate-linear equivalence between the global solution spaces `solSubmodule P lam` and
`solSubmodule P (star lam)` induced by `ptReflect`. -/
def globalSolConjReflectEquiv {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (lam : ℂ) :
    solSubmodule P lam ≃ₛₗ[starRingEnd ℂ] solSubmodule P (star lam) where
  toFun y := ⟨ptReflect y.1, mem_solSubmodule_iff.mpr
    (isODESolution_ptReflect hP (mem_solSubmodule_iff.mp y.2))⟩
  invFun y := ⟨ptReflect y.1, mem_solSubmodule_iff.mpr
    (by simpa only [star_star] using isODESolution_ptReflect hP (mem_solSubmodule_iff.mp y.2))⟩
  left_inv y := Subtype.ext (ptReflect_ptReflect y.1)
  right_inv y := Subtype.ext (ptReflect_ptReflect y.1)
  map_add' y₁ y₂ := Subtype.ext (ptReflect_add y₁.1 y₂.1)
  map_smul' c y := Subtype.ext (ptReflect_smul c y.1)

end ODESolutionSymmetry

/-! ### 3. Finite-Interval and Half-Line Norm Reflection Identities -/

section HalfLineLpReflection

/-- Pointwise norm-squared identity on `(-a, 0)` for `ptReflect y`. -/
theorem setIntegral_Ioo_neg_ptReflect_norm_sq_eq_neg {m : ℕ} (y : ℝ → Vec m) (a : ℝ) :
    (∫ x in Set.Ioo (-a) (0 : ℝ), ‖ptReflect y x‖ ^ 2) =
      ∫ x in Set.Ioo (-a) (0 : ℝ), ‖y (-x)‖ ^ 2 := by
  simp_rw [norm_ptReflect_apply]

/-- Reflection identity equating the integral of `‖ptReflect y x‖ ^ 2` over `(-a, 0)` with the
integral of `‖y u‖ ^ 2` over `(0, a)`. -/
theorem setIntegral_Ioo_neg_ptReflect_norm_sq {m : ℕ} (y : ℝ → Vec m) (a : ℝ) :
    (∫ x in Set.Ioo (-a) (0 : ℝ), ‖ptReflect y x‖ ^ 2) =
      ∫ u in Set.Ioo (0 : ℝ) a, ‖y u‖ ^ 2 := by
  rw [setIntegral_Ioo_neg_ptReflect_norm_sq_eq_neg]
  have hEmb : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hmap :=
    hEmb.setIntegral_map (μ := (volume : Measure ℝ)) (fun u ↦ ‖y u‖ ^ 2) (Set.Ioo (0 : ℝ) a)
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioo (0 : ℝ) a = Set.Ioo (-a) (0 : ℝ) := by
    ext x
    simp
  rw [hpre] at hmap
  exact hmap.symm

private lemma measurePreserving_neg_Iio_Ioi :
    MeasurePreserving (fun x : ℝ ↦ -x)
      (volume.restrict (Set.Iio (0 : ℝ))) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
  rw [← hpre]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage measurableSet_Ioi

private lemma measurePreserving_neg_Ioi_Iio :
    MeasurePreserving (fun x : ℝ ↦ -x)
      (volume.restrict (Set.Ioi (0 : ℝ))) (volume.restrict (Set.Iio (0 : ℝ))) := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext x; simp
  rw [← hpre]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage measurableSet_Iio

private lemma eLpNorm_vecConj_comp {m : ℕ} (g : ℝ → Vec m) (p : ℝ≥0∞) (μ : Measure ℝ) :
    eLpNorm (fun x ↦ vecConj m (g x)) p μ = eLpNorm g p μ := by
  have hmeas_iff :
      AEStronglyMeasurable (fun x ↦ vecConj m (g x)) μ ↔ AEStronglyMeasurable g μ :=
    (vecConj m).isometry.isEmbedding.aestronglyMeasurable_comp_iff
  by_cases hg : AEStronglyMeasurable g μ
  · exact eLpNorm_congr_norm_ae (hmeas_iff.mpr hg) hg
      (Filter.Eventually.of_forall fun x ↦ (vecConj m).norm_map (g x))
  · rw [eLpNorm_of_not_aestronglyMeasurable (mt hmeas_iff.mp hg),
      eLpNorm_of_not_aestronglyMeasurable hg]

private lemma memLp_vecConj_comp_iff {m : ℕ} (g : ℝ → Vec m) (p : ℝ≥0∞) (μ : Measure ℝ) :
    MemLp (fun x ↦ vecConj m (g x)) p μ ↔ MemLp g p μ := by
  rw [memLp_iff, memLp_iff, eLpNorm_vecConj_comp]

/-- Equality of `Lᵖ` seminorms of `ptReflect y` on `(-∞, 0)` and `y` on `(0, ∞)`. -/
theorem eLpNorm_ptReflect_Iio {m : ℕ} (y : ℝ → Vec m) (p : ℝ≥0∞) :
    eLpNorm (ptReflect y) p (volume.restrict (Set.Iio (0 : ℝ))) =
      eLpNorm y p (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [ptReflect_def, eLpNorm_vecConj_comp]
  have hEmb : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  rw [← measurePreserving_neg_Iio_Ioi.map_eq, hEmb.eLpNorm_map_measure]
  rfl

/-- Equality of `Lᵖ` seminorms of `ptReflect y` on `(0, ∞)` and `y` on `(-∞, 0)`. -/
theorem eLpNorm_ptReflect_Ioi {m : ℕ} (y : ℝ → Vec m) (p : ℝ≥0∞) :
    eLpNorm (ptReflect y) p (volume.restrict (Set.Ioi (0 : ℝ))) =
      eLpNorm y p (volume.restrict (Set.Iio (0 : ℝ))) := by
  simpa only [ptReflect_ptReflect] using (eLpNorm_ptReflect_Iio (ptReflect y) p).symm

/-- `ptReflect y` belongs to `L²(-∞, 0; ℂᵐ)` if and only if `y` belongs to `L²(0, ∞; ℂᵐ)`. -/
@[simp, grind =]
theorem memLp_ptReflect_Iio_iff {m : ℕ} {y : ℝ → Vec m} :
    MemLp (ptReflect y) 2 (volume.restrict (Set.Iio (0 : ℝ))) ↔
      MemLp y 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [ptReflect_def, memLp_vecConj_comp_iff]
  have hEmb : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  rw [← measurePreserving_neg_Iio_Ioi.map_eq, hEmb.memLp_map_measure_iff]
  rfl

/-- `ptReflect y` belongs to `L²(0, ∞; ℂᵐ)` if and only if `y` belongs to `L²(-∞, 0; ℂᵐ)`. -/
@[simp, grind =]
theorem memLp_ptReflect_Ioi_iff {m : ℕ} {y : ℝ → Vec m} :
    MemLp (ptReflect y) 2 (volume.restrict (Set.Ioi (0 : ℝ))) ↔
      MemLp y 2 (volume.restrict (Set.Iio (0 : ℝ))) := by
  simpa only [ptReflect_ptReflect] using (memLp_ptReflect_Iio_iff (y := ptReflect y)).symm

private def vecConjLp (m : ℕ) (μ : Measure ℝ) :
    Lp (Vec m) 2 μ ≃ₛₗᵢ[starRingEnd ℂ] Lp (Vec m) 2 μ :=
  let L : Vec m →SL[starRingEnd ℂ] Vec m :=
    (vecConj m).toContinuousLinearEquiv.toContinuousLinearMap
  have hinv : ∀ f : Lp (Vec m) 2 μ, L.compLpₗ 2 μ (L.compLpₗ 2 μ f) = f := fun f ↦ by
    rw [Lp.ext_iff]
    filter_upwards [L.coeFn_compLp (L.compLp f), L.coeFn_compLp f] with x hx1 hx2
    exact hx1.trans ((congrArg L hx2).trans (vecConj_involutive m (f x)))
  { toFun := L.compLpₗ 2 μ
    invFun := L.compLpₗ 2 μ
    left_inv := hinv
    right_inv := hinv
    map_add' := map_add (L.compLpₗ 2 μ)
    map_smul' := map_smulₛₗ (L.compLpₗ 2 μ)
    norm_map' f := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (L.compLp f))
        (Lp.aestronglyMeasurable f) ?_
      filter_upwards [L.coeFn_compLp f] with x hx
      exact (congrArg norm hx).trans ((vecConj m).norm_map (f x)) }

private lemma coeFn_vecConjLp_ae {m : ℕ} (μ : Measure ℝ) (f : Lp (Vec m) 2 μ) :
    (vecConjLp m μ f : ℝ → Vec m) =ᵐ[μ] fun x ↦ vecConj m (f x) :=
  ((vecConj m).toContinuousLinearEquiv.toContinuousLinearMap).coeFn_compLp f

private def negReflectLp (m : ℕ) :
    Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≃ₗᵢ[ℂ]
      Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ))) where
  toFun := Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ -x) measurePreserving_neg_Iio_Ioi
  invFun := Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ -x) measurePreserving_neg_Ioi_Iio
  left_inv f := by
    change Lp.compMeasurePreserving (fun x : ℝ ↦ -x) measurePreserving_neg_Ioi_Iio
      (Lp.compMeasurePreserving (fun x : ℝ ↦ -x) measurePreserving_neg_Iio_Ioi f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    have hid : ((fun x : ℝ ↦ -x) ∘ (fun x : ℝ ↦ -x)) = id := funext neg_neg
    convert Lp.compMeasurePreserving_id_apply (μb := volume.restrict (Set.Ioi (0 : ℝ))) f
  right_inv g := by
    change Lp.compMeasurePreserving (fun x : ℝ ↦ -x) measurePreserving_neg_Iio_Ioi
      (Lp.compMeasurePreserving (fun x : ℝ ↦ -x) measurePreserving_neg_Ioi_Iio g) = g
    rw [← Lp.compMeasurePreserving_comp_apply]
    have hid : ((fun x : ℝ ↦ -x) ∘ (fun x : ℝ ↦ -x)) = id := funext neg_neg
    convert Lp.compMeasurePreserving_id_apply (μb := volume.restrict (Set.Iio (0 : ℝ))) g
  map_add' := map_add (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ -x) measurePreserving_neg_Iio_Ioi)
  map_smul' :=
    map_smul (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ -x) measurePreserving_neg_Iio_Ioi)
  norm_map' :=
    (Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ ↦ -x) measurePreserving_neg_Iio_Ioi).norm_map

/-- Ambient antilinear isometric equivalence from `L²(0, ∞; ℂᵐ)` onto `L²(-∞, 0; ℂᵐ)` acting
almost everywhere by `f(x) ↦ vecConj m (f (-x))`. -/
def lpConjReflectEquiv (m : ℕ) :
    Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ))) ≃ₛₗᵢ[starRingEnd ℂ]
      Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ))) where
  toFun f := vecConjLp m (volume.restrict (Set.Iio (0 : ℝ))) (negReflectLp m f)
  invFun g := (negReflectLp m).symm ((vecConjLp m (volume.restrict (Set.Iio (0 : ℝ)))).symm g)
  left_inv f := by simp
  right_inv g := by simp
  map_add' f₁ f₂ := by simp
  map_smul' c f := by simp [map_smulₛₗ]
  norm_map' f := by simp

/-- Almost-everywhere pointwise action of `lpConjReflectEquiv` on `(-∞, 0)`. -/
theorem coeFn_lpConjReflectEquiv_ae {m : ℕ}
    (f : Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    (lpConjReflectEquiv m f : ℝ → Vec m) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))]
      fun x ↦ vecConj m (f (-x)) := by
  have h1 := coeFn_vecConjLp_ae (volume.restrict (Set.Iio (0 : ℝ))) (negReflectLp m f)
  have h2 : (negReflectLp m f : ℝ → Vec m) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))]
      fun x ↦ f (-x) :=
    Lp.coeFn_compMeasurePreserving f measurePreserving_neg_Iio_Ioi
  filter_upwards [h1, h2] with x hx1 hx2
  exact hx1.trans (congrArg (vecConj m) hx2)

/-- Almost-everywhere pointwise action of `(lpConjReflectEquiv m).symm` on `(0, ∞)`. -/
theorem coeFn_lpConjReflectEquiv_symm_ae {m : ℕ}
    (g : Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ)))) :
    ((lpConjReflectEquiv m).symm g : ℝ → Vec m) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun x ↦ vecConj m (g (-x)) := by
  let h := (vecConjLp m (volume.restrict (Set.Iio (0 : ℝ)))).symm g
  have h1 : ((negReflectLp m).symm h : ℝ → Vec m) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun x ↦ h (-x) :=
    Lp.coeFn_compMeasurePreserving h measurePreserving_neg_Ioi_Iio
  have h2 : (h : ℝ → Vec m) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))] fun z ↦ vecConj m (g z) :=
    coeFn_vecConjLp_ae (volume.restrict (Set.Iio (0 : ℝ))) g
  exact h1.trans (measurePreserving_neg_Ioi_Iio.quasiMeasurePreserving.ae_eq_comp h2)

/-- Compatibility of `lpConjReflectEquiv` with `MemLp.toLp` and `ptReflect`. -/
theorem lpConjReflectEquiv_toLp {m : ℕ} {y : ℝ → Vec m}
    (hy : MemLp y 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    lpConjReflectEquiv m (hy.toLp y) = (memLp_ptReflect_Iio_iff.mpr hy).toLp (ptReflect y) := by
  rw [Lp.ext_iff]
  have h1 := coeFn_lpConjReflectEquiv_ae (hy.toLp y)
  have h2 := measurePreserving_neg_Iio_Ioi.quasiMeasurePreserving.ae_eq_comp hy.coeFn_toLp
  filter_upwards [h1, h2, (memLp_ptReflect_Iio_iff.mpr hy).coeFn_toLp] with x hx1 hx2 hx3
  exact hx1.trans ((congrArg (vecConj m) hx2).trans hx3.symm)

private lemma inner_conjLinearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (e : E ≃ₛₗᵢ[starRingEnd ℂ] F) (u v : E) :
    ⟪e u, e v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four (e u) (e v), inner_eq_sum_norm_sq_div_four u v]
  simp only [RCLike.I_to_complex]
  have hI : e (Complex.I • v) = (-Complex.I) • e v := by
    simpa [Complex.conj_I] using e.map_smulₛₗ Complex.I v
  have hadd : ‖e u + e v‖ = ‖u + v‖ := by rw [← map_add, e.norm_map]
  have hsub : ‖e u - e v‖ = ‖u - v‖ := by rw [← map_sub, e.norm_map]
  have hsubI : ‖e u - Complex.I • e v‖ = ‖u + Complex.I • v‖ := by
    have : e (u + Complex.I • v) = e u - Complex.I • e v := by
      rw [map_add, hI, neg_smul, sub_eq_add_neg]
    rw [← this, e.norm_map]
  have haddI : ‖e u + Complex.I • e v‖ = ‖u - Complex.I • v‖ := by
    have : e (u - Complex.I • v) = e u + Complex.I • e v := by
      rw [map_sub, hI, neg_smul, sub_neg_eq_add]
    rw [← this, e.norm_map]
  rw [hadd, hsub, hsubI, haddI]
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat,
    Complex.star_def, Complex.conj_I, RCLike.conj_ofReal]
  ring

/-- `lpConjReflectEquiv` conjugates the `L²` inner product. -/
theorem inner_lpConjReflectEquiv {m : ℕ}
    (f g : Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ⟪lpConjReflectEquiv m f, lpConjReflectEquiv m g⟫_ℂ = star ⟪f, g⟫_ℂ :=
  inner_conjLinearIsometryEquiv (lpConjReflectEquiv m) f g

end HalfLineLpReflection

/-! ### 4. Half-Line Solution Spaces `S_+(λ)` and `S_-(λ)` and Antilinear Isometric Bijection -/

section HalfLineSolutionSpaces

/-- The subspace `S_+(λ)` of classical global ODE solutions belonging to `L²(0, ∞; ℂᵐ)`. -/
def solPlusSubmodule {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    Submodule ℂ (ℝ → Vec m) where
  carrier := {y | IsODESolution P lam y ∧ MemLp y 2 (volume.restrict (Set.Ioi (0 : ℝ)))}
  zero_mem' := ⟨mem_solSubmodule_iff.mp (solSubmodule P lam).zero_mem, MemLp.zero⟩
  add_mem' hy₁ hy₂ := ⟨mem_solSubmodule_iff.mp ((solSubmodule P lam).add_mem
    (mem_solSubmodule_iff.mpr hy₁.1) (mem_solSubmodule_iff.mpr hy₂.1)), hy₁.2.add hy₂.2⟩
  smul_mem' c _ hy := ⟨mem_solSubmodule_iff.mp
    ((solSubmodule P lam).smul_mem c (mem_solSubmodule_iff.mpr hy.1)), hy.2.const_smul c⟩

/-- Definitional carrier expansion of `solPlusSubmodule`. -/
theorem solPlusSubmodule_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    (solPlusSubmodule P lam : Set (ℝ → Vec m)) =
      {y | IsODESolution P lam y ∧ MemLp y 2 (volume.restrict (Set.Ioi (0 : ℝ)))} := by rfl

/-- Membership characterization for `solPlusSubmodule`. -/
@[simp, grind =]
theorem mem_solPlusSubmodule_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    {lam : ℂ} {y : ℝ → Vec m} :
    y ∈ solPlusSubmodule P lam ↔
      IsODESolution P lam y ∧ MemLp y 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by rfl

/-- `solPlusSubmodule P lam` is a submodule of `solSubmodule P lam`. -/
theorem solPlusSubmodule_le_solSubmodule {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    solPlusSubmodule P lam ≤ solSubmodule P lam :=
  fun _ hy ↦ mem_solSubmodule_iff.mpr hy.1

/-- The subspace `S_-(λ)` of classical global ODE solutions belonging to `L²(-∞, 0; ℂᵐ)`. -/
def solMinusSubmodule {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    Submodule ℂ (ℝ → Vec m) where
  carrier := {y | IsODESolution P lam y ∧ MemLp y 2 (volume.restrict (Set.Iio (0 : ℝ)))}
  zero_mem' := ⟨mem_solSubmodule_iff.mp (solSubmodule P lam).zero_mem, MemLp.zero⟩
  add_mem' hy₁ hy₂ := ⟨mem_solSubmodule_iff.mp ((solSubmodule P lam).add_mem
    (mem_solSubmodule_iff.mpr hy₁.1) (mem_solSubmodule_iff.mpr hy₂.1)), hy₁.2.add hy₂.2⟩
  smul_mem' c _ hy := ⟨mem_solSubmodule_iff.mp
    ((solSubmodule P lam).smul_mem c (mem_solSubmodule_iff.mpr hy.1)), hy.2.const_smul c⟩

/-- Definitional carrier expansion of `solMinusSubmodule`. -/
theorem solMinusSubmodule_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    (solMinusSubmodule P lam : Set (ℝ → Vec m)) =
      {y | IsODESolution P lam y ∧ MemLp y 2 (volume.restrict (Set.Iio (0 : ℝ)))} := by rfl

/-- Membership characterization for `solMinusSubmodule`. -/
@[simp, grind =]
theorem mem_solMinusSubmodule_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    {lam : ℂ} {y : ℝ → Vec m} :
    y ∈ solMinusSubmodule P lam ↔
      IsODESolution P lam y ∧ MemLp y 2 (volume.restrict (Set.Iio (0 : ℝ))) := by rfl

/-- `solMinusSubmodule P lam` is a submodule of `solSubmodule P lam`. -/
theorem solMinusSubmodule_le_solSubmodule {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    solMinusSubmodule P lam ≤ solSubmodule P lam :=
  fun _ hy ↦ mem_solSubmodule_iff.mpr hy.1

/-- Canonical `ℂ`-linear map sending a classical solution in `solPlusSubmodule P lam` to its
equivalence class in `L²(0, ∞; ℂᵐ)`. -/
def solPlusToLp {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    solPlusSubmodule P lam →ₗ[ℂ] Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ))) where
  toFun y := y.2.2.toLp y.1
  map_add' y₁ y₂ := (MemLp.toLp_add y₁.2.2 y₂.2.2).symm
  map_smul' c y := by rw [RingHom.id_apply]; exact (MemLp.toLp_const_smul c y.2.2).symm

/-- Almost-everywhere agreement of `solPlusToLp P lam y` with `y.1` on `(0, ∞)`. -/
theorem coeFn_solPlusToLp_ae {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam : ℂ) (y : solPlusSubmodule P lam) :
    (solPlusToLp P lam y : ℝ → Vec m) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] y.1 :=
  y.2.2.coeFn_toLp

/-- Canonical `ℂ`-linear map sending a classical solution in `solMinusSubmodule P lam` to its
equivalence class in `L²(-∞, 0; ℂᵐ)`. -/
def solMinusToLp {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    solMinusSubmodule P lam →ₗ[ℂ] Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ))) where
  toFun y := y.2.2.toLp y.1
  map_add' y₁ y₂ := (MemLp.toLp_add y₁.2.2 y₂.2.2).symm
  map_smul' c y := by rw [RingHom.id_apply]; exact (MemLp.toLp_const_smul c y.2.2).symm

/-- Almost-everywhere agreement of `solMinusToLp P lam y` with `y.1` on `(-∞, 0)`. -/
theorem coeFn_solMinusToLp_ae {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam : ℂ) (y : solMinusSubmodule P lam) :
    (solMinusToLp P lam y : ℝ → Vec m) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))] y.1 :=
  y.2.2.coeFn_toLp

/-- Conjugate-linear bijection from `solPlusSubmodule P lam` onto `solMinusSubmodule P (star lam)`
induced by `ptReflect`. -/
def solSubmoduleConjReflectStarEquiv {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (lam : ℂ) :
    solPlusSubmodule P lam ≃ₛₗ[starRingEnd ℂ] solMinusSubmodule P (star lam) where
  toFun y := ⟨ptReflect y.1, isODESolution_ptReflect hP y.2.1, memLp_ptReflect_Iio_iff.mpr y.2.2⟩
  invFun y := ⟨ptReflect y.1,
    by simpa only [star_star] using isODESolution_ptReflect hP y.2.1,
    memLp_ptReflect_Ioi_iff.mpr y.2.2⟩
  left_inv y := Subtype.ext (ptReflect_ptReflect y.1)
  right_inv y := Subtype.ext (ptReflect_ptReflect y.1)
  map_add' y₁ y₂ := Subtype.ext (ptReflect_add y₁.1 y₂.1)
  map_smul' c y := Subtype.ext (ptReflect_smul c y.1)

/-- Conjugate-linear bijection from `solPlusSubmodule P (lam : ℂ)` onto
`solMinusSubmodule P (lam : ℂ)` for real `lam : ℝ`. -/
def solSubmoduleConjReflectEquiv {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (lam : ℝ) :
    solPlusSubmodule P (lam : ℂ) ≃ₛₗ[starRingEnd ℂ] solMinusSubmodule P (lam : ℂ) where
  toFun y := ⟨ptReflect y.1, isODESolution_ptReflect_real hP y.2.1,
    memLp_ptReflect_Iio_iff.mpr y.2.2⟩
  invFun y := ⟨ptReflect y.1, isODESolution_ptReflect_real hP y.2.1,
    memLp_ptReflect_Ioi_iff.mpr y.2.2⟩
  left_inv y := Subtype.ext (ptReflect_ptReflect y.1)
  right_inv y := Subtype.ext (ptReflect_ptReflect y.1)
  map_add' y₁ y₂ := Subtype.ext (ptReflect_add y₁.1 y₂.1)
  map_smul' c y := Subtype.ext (ptReflect_smul c y.1)

/-- Coercion action of `solSubmoduleConjReflectEquiv`. -/
@[simp, grind =]
theorem solSubmoduleConjReflectEquiv_apply_coe {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hP : IsPTSymmetric P) (lam : ℝ)
    (y : solPlusSubmodule P (lam : ℂ)) :
    (solSubmoduleConjReflectEquiv hP lam y : ℝ → Vec m) = ptReflect y.1 := by rfl

/-- Inverse coercion action of `solSubmoduleConjReflectEquiv`. -/
@[simp, grind =]
theorem solSubmoduleConjReflectEquiv_symm_apply_coe {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hP : IsPTSymmetric P) (lam : ℝ)
    (y : solMinusSubmodule P (lam : ℂ)) :
    ((solSubmoduleConjReflectEquiv hP lam).symm y : ℝ → Vec m) = ptReflect y.1 := by rfl

/-- Equality of dimensions of `solPlusSubmodule P lam` and `solMinusSubmodule P (star lam)` under
PT-symmetry. -/
theorem finrank_solPlusSubmodule_eq_finrank_solMinusSubmodule_star {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hP : IsPTSymmetric P) (lam : ℂ) :
    Module.finrank ℂ (solPlusSubmodule P lam) =
      Module.finrank ℂ (solMinusSubmodule P (star lam)) :=
  (solSubmoduleConjReflectStarEquiv hP lam).finrank_eqₛₗ

/-- Equality of dimensions of `S_+(λ)` and `S_-(λ)` for real `λ` under PT-symmetry. -/
theorem finrank_solPlusSubmodule_eq_finrank_solMinusSubmodule {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hP : IsPTSymmetric P) (lam : ℝ) :
    Module.finrank ℂ (solPlusSubmodule P (lam : ℂ)) =
      Module.finrank ℂ (solMinusSubmodule P (lam : ℂ)) :=
  (solSubmoduleConjReflectEquiv hP lam).finrank_eqₛₗ

/-- The subspace of `L²(0, ∞; ℂᵐ)` consisting of elements represented almost everywhere on
`(0, ∞)` by a classical global solution of the eigenvalue ODE. -/
def solPlusLpSubmodule {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    Submodule ℂ (Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) where
  carrier := {f : Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ))) | ∃ y : ℝ → Vec m,
    IsODESolution P lam y ∧ (f : ℝ → Vec m) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] y}
  zero_mem' := ⟨0, mem_solSubmodule_iff.mp (solSubmodule P lam).zero_mem,
    Lp.coeFn_zero (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ)))⟩
  add_mem' := by
    rintro f₁ f₂ ⟨y₁, hy₁, hfy₁⟩ ⟨y₂, hy₂, hfy₂⟩
    exact ⟨y₁ + y₂, mem_solSubmodule_iff.mp ((solSubmodule P lam).add_mem
      (mem_solSubmodule_iff.mpr hy₁) (mem_solSubmodule_iff.mpr hy₂)),
      (Lp.coeFn_add f₁ f₂).trans (hfy₁.add hfy₂)⟩
  smul_mem' := by
    rintro c f ⟨y, hy, hfy⟩
    exact ⟨c • y, mem_solSubmodule_iff.mp ((solSubmodule P lam).smul_mem c
      (mem_solSubmodule_iff.mpr hy)), (Lp.coeFn_smul c f).trans (hfy.const_smul c)⟩

/-- Definitional carrier expansion of `solPlusLpSubmodule`. -/
theorem solPlusLpSubmodule_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    (solPlusLpSubmodule P lam : Set (Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ))))) =
      {f : Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ))) | ∃ y : ℝ → Vec m,
        IsODESolution P lam y ∧ (f : ℝ → Vec m) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] y} := by
  rfl

/-- Membership characterization for `solPlusLpSubmodule`. -/
@[simp, grind =]
theorem mem_solPlusLpSubmodule_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    {lam : ℂ} {f : Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ)))} :
    f ∈ solPlusLpSubmodule P lam ↔
      ∃ y : ℝ → Vec m,
        IsODESolution P lam y ∧ (f : ℝ → Vec m) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] y := by
  rfl

/-- `solPlusLpSubmodule P lam` coincides with the range of `solPlusToLp P lam`. -/
theorem solPlusLpSubmodule_eq_range_solPlusToLp {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    solPlusLpSubmodule P lam = LinearMap.range (solPlusToLp P lam) := by
  ext f
  rw [mem_solPlusLpSubmodule_iff, LinearMap.mem_range]
  refine ⟨fun ⟨y, hy_sol, hfy⟩ ↦ ?_, fun ⟨y, hf⟩ ↦ hf ▸ ⟨y.1, y.2.1, coeFn_solPlusToLp_ae P lam y⟩⟩
  have hy_lp : MemLp y 2 (volume.restrict (Set.Ioi (0 : ℝ))) := (Lp.memLp f).ae_eq hfy
  exact ⟨⟨y, hy_sol, hy_lp⟩, Lp.ext_iff.mpr (hy_lp.coeFn_toLp.trans hfy.symm)⟩

/-- The subspace of `L²(-∞, 0; ℂᵐ)` consisting of elements represented almost everywhere on
`(-∞, 0)` by a classical global solution of the eigenvalue ODE. -/
def solMinusLpSubmodule {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    Submodule ℂ (Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ)))) where
  carrier := {f : Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ))) | ∃ y : ℝ → Vec m,
    IsODESolution P lam y ∧ (f : ℝ → Vec m) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))] y}
  zero_mem' := ⟨0, mem_solSubmodule_iff.mp (solSubmodule P lam).zero_mem,
    Lp.coeFn_zero (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ)))⟩
  add_mem' := by
    rintro f₁ f₂ ⟨y₁, hy₁, hfy₁⟩ ⟨y₂, hy₂, hfy₂⟩
    exact ⟨y₁ + y₂, mem_solSubmodule_iff.mp ((solSubmodule P lam).add_mem
      (mem_solSubmodule_iff.mpr hy₁) (mem_solSubmodule_iff.mpr hy₂)),
      (Lp.coeFn_add f₁ f₂).trans (hfy₁.add hfy₂)⟩
  smul_mem' := by
    rintro c f ⟨y, hy, hfy⟩
    exact ⟨c • y, mem_solSubmodule_iff.mp ((solSubmodule P lam).smul_mem c
      (mem_solSubmodule_iff.mpr hy)), (Lp.coeFn_smul c f).trans (hfy.const_smul c)⟩

/-- Definitional carrier expansion of `solMinusLpSubmodule`. -/
theorem solMinusLpSubmodule_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    (solMinusLpSubmodule P lam : Set (Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ))))) =
      {f : Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ))) | ∃ y : ℝ → Vec m,
        IsODESolution P lam y ∧ (f : ℝ → Vec m) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))] y} := by
  rfl

/-- Membership characterization for `solMinusLpSubmodule`. -/
@[simp, grind =]
theorem mem_solMinusLpSubmodule_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    {lam : ℂ} {f : Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ)))} :
    f ∈ solMinusLpSubmodule P lam ↔
      ∃ y : ℝ → Vec m,
        IsODESolution P lam y ∧ (f : ℝ → Vec m) =ᵐ[volume.restrict (Set.Iio (0 : ℝ))] y := by
  rfl

/-- `solMinusLpSubmodule P lam` coincides with the range of `solMinusToLp P lam`. -/
theorem solMinusLpSubmodule_eq_range_solMinusToLp {n m : ℕ}
    (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    solMinusLpSubmodule P lam = LinearMap.range (solMinusToLp P lam) := by
  ext f
  rw [mem_solMinusLpSubmodule_iff, LinearMap.mem_range]
  refine ⟨fun ⟨y, hy_sol, hfy⟩ ↦ ?_,
    fun ⟨y, hf⟩ ↦ hf ▸ ⟨y.1, y.2.1, coeFn_solMinusToLp_ae P lam y⟩⟩
  have hy_lp : MemLp y 2 (volume.restrict (Set.Iio (0 : ℝ))) := (Lp.memLp f).ae_eq hfy
  exact ⟨⟨y, hy_sol, hy_lp⟩, Lp.ext_iff.mpr (hy_lp.coeFn_toLp.trans hfy.symm)⟩

private lemma lpConjReflectEquiv_mem_solMinusLpSubmodule {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hP : IsPTSymmetric P) {lam : ℂ}
    {f : Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ)))} (hf : f ∈ solPlusLpSubmodule P lam) :
    lpConjReflectEquiv m f ∈ solMinusLpSubmodule P (star lam) := by
  rw [solPlusLpSubmodule_eq_range_solPlusToLp, LinearMap.mem_range] at hf
  obtain ⟨y, rfl⟩ := hf
  rw [solMinusLpSubmodule_eq_range_solMinusToLp, LinearMap.mem_range]
  exact ⟨solSubmoduleConjReflectStarEquiv hP lam y, (lpConjReflectEquiv_toLp y.2.2).symm⟩

private lemma lpConjReflectEquiv_symm_mem_solPlusLpSubmodule {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hP : IsPTSymmetric P) {lam : ℂ}
    {g : Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ)))} (hg : g ∈ solMinusLpSubmodule P lam) :
    (lpConjReflectEquiv m).symm g ∈ solPlusLpSubmodule P (star lam) := by
  rw [solMinusLpSubmodule_eq_range_solMinusToLp, LinearMap.mem_range] at hg
  obtain ⟨y, rfl⟩ := hg
  rw [solPlusLpSubmodule_eq_range_solPlusToLp, LinearMap.mem_range]
  have hy_pos : MemLp (ptReflect y.1) 2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
    memLp_ptReflect_Ioi_iff.mpr y.2.2
  refine ⟨⟨ptReflect y.1, isODESolution_ptReflect hP y.2.1, hy_pos⟩, ?_⟩
  apply (lpConjReflectEquiv m).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change lpConjReflectEquiv m (hy_pos.toLp (ptReflect y.1)) = y.2.2.toLp y.1
  rw [lpConjReflectEquiv_toLp hy_pos]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun (ptReflect_ptReflect y.1)))

/-- Antilinear isometric bijection between `solPlusLpSubmodule P lam` and
`solMinusLpSubmodule P (star lam)` under PT-symmetry. -/
def solLpConjReflectStarEquiv {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (lam : ℂ) :
    solPlusLpSubmodule P lam ≃ₛₗᵢ[starRingEnd ℂ] solMinusLpSubmodule P (star lam) where
  toFun f := ⟨lpConjReflectEquiv m f.1, lpConjReflectEquiv_mem_solMinusLpSubmodule hP f.2⟩
  invFun g := ⟨(lpConjReflectEquiv m).symm g.1, by
    simpa only [star_star] using lpConjReflectEquiv_symm_mem_solPlusLpSubmodule hP g.2⟩
  left_inv f := Subtype.ext ((lpConjReflectEquiv m).symm_apply_apply f.1)
  right_inv g := Subtype.ext ((lpConjReflectEquiv m).apply_symm_apply g.1)
  map_add' f₁ f₂ := Subtype.ext (map_add (lpConjReflectEquiv m) f₁.1 f₂.1)
  map_smul' c f := Subtype.ext (map_smulₛₗ (lpConjReflectEquiv m) c f.1)
  norm_map' f := (lpConjReflectEquiv m).norm_map f.1

/-- Antilinear isometric bijection from the positive half-line `L²` solution space `S_+(λ)` onto
the negative half-line `L²` solution space `S_-(λ)` for real `λ` under PT-symmetry. -/
def solLpConjReflectEquiv {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (lam : ℝ) :
    solPlusLpSubmodule P (lam : ℂ) ≃ₛₗᵢ[starRingEnd ℂ] solMinusLpSubmodule P (lam : ℂ) where
  toFun f := ⟨lpConjReflectEquiv m f.1, by
    simpa only [Complex.star_def, Complex.conj_ofReal] using
      lpConjReflectEquiv_mem_solMinusLpSubmodule hP f.2⟩
  invFun g := ⟨(lpConjReflectEquiv m).symm g.1, by
    simpa only [Complex.star_def, Complex.conj_ofReal] using
      lpConjReflectEquiv_symm_mem_solPlusLpSubmodule hP g.2⟩
  left_inv f := Subtype.ext ((lpConjReflectEquiv m).symm_apply_apply f.1)
  right_inv g := Subtype.ext ((lpConjReflectEquiv m).apply_symm_apply g.1)
  map_add' f₁ f₂ := Subtype.ext (map_add (lpConjReflectEquiv m) f₁.1 f₂.1)
  map_smul' c f := Subtype.ext (map_smulₛₗ (lpConjReflectEquiv m) c f.1)
  norm_map' f := (lpConjReflectEquiv m).norm_map f.1

/-- Coercion of `solLpConjReflectEquiv` to the ambient `L²(-∞, 0; ℂᵐ)` space. -/
@[simp, grind =]
theorem solLpConjReflectEquiv_apply_coe {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (lam : ℝ) (f : solPlusLpSubmodule P (lam : ℂ)) :
    (solLpConjReflectEquiv hP lam f : Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ)))) =
      lpConjReflectEquiv m f.1 := by rfl

/-- Coercion of `(solLpConjReflectEquiv hP lam).symm` to the ambient `L²(0, ∞; ℂᵐ)` space. -/
@[simp, grind =]
theorem solLpConjReflectEquiv_symm_apply_coe {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (lam : ℝ) (g : solMinusLpSubmodule P (lam : ℂ)) :
    ((solLpConjReflectEquiv hP lam).symm g : Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) =
      (lpConjReflectEquiv m).symm g.1 := by rfl

/-- Almost-everywhere pointwise action of `solLpConjReflectEquiv` on `(-∞, 0)`. -/
theorem coeFn_solLpConjReflectEquiv_ae {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (lam : ℝ) (f : solPlusLpSubmodule P (lam : ℂ)) :
    ((solLpConjReflectEquiv hP lam f :
        Lp (Vec m) 2 (volume.restrict (Set.Iio (0 : ℝ)))) : ℝ → Vec m)
      =ᵐ[volume.restrict (Set.Iio (0 : ℝ))]
      fun x ↦ vecConj m ((f : Lp (Vec m) 2 (volume.restrict (Set.Ioi (0 : ℝ)))) (-x)) :=
  coeFn_lpConjReflectEquiv_ae f.1

/-- Inner-product conjugation property of `solLpConjReflectEquiv`. -/
theorem inner_solLpConjReflectEquiv {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (lam : ℝ) (f g : solPlusLpSubmodule P (lam : ℂ)) :
    ⟪solLpConjReflectEquiv hP lam f, solLpConjReflectEquiv hP lam g⟫_ℂ = star ⟪f, g⟫_ℂ :=
  inner_conjLinearIsometryEquiv (solLpConjReflectEquiv hP lam) f g

/-- Equality of dimensions of `solPlusLpSubmodule` and `solMinusLpSubmodule` for real `lam`. -/
theorem finrank_solPlusLpSubmodule_eq_finrank_solMinusLpSubmodule {n m : ℕ}
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} (hP : IsPTSymmetric P) (lam : ℝ) :
    Module.finrank ℂ (solPlusLpSubmodule P (lam : ℂ)) =
      Module.finrank ℂ (solMinusLpSubmodule P (lam : ℂ)) :=
  (solLpConjReflectEquiv hP lam).toLinearEquiv.finrank_eqₛₗ

/-! ### 5. Classical Half-Line Agreement of Almost-Everywhere Equal ODE Solutions -/

private lemma iteratedDeriv_eqOn_closure_open_of_ae_eq {n m : ℕ} (hn : 0 < n)
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {lam : ℂ} {y₁ y₂ : ℝ → Vec m}
    (hy₁ : IsODESolution P lam y₁) (hy₂ : IsODESolution P lam y₂)
    {U : Set ℝ} (hU : IsOpen U) (hae : y₁ =ᵐ[volume.restrict U] y₂) (k : Fin n) :
    Set.EqOn (iteratedDeriv (k : ℕ) y₁) (iteratedDeriv (k : ℕ) y₂) (closure U) := by
  rw [isODESolution_iff] at hy₁ hy₂
  have hcont₁ : Continuous y₁ := by simpa only [iteratedDeriv_zero] using (hy₁.1 ⟨0, hn⟩).continuous
  have hcont₂ : Continuous y₂ := by simpa only [iteratedDeriv_zero] using (hy₂.1 ⟨0, hn⟩).continuous
  have heq : Set.EqOn y₁ y₂ U :=
    Measure.eqOn_open_of_ae_eq hae hU hcont₁.continuousOn hcont₂.continuousOn
  have hk : Set.EqOn (iteratedDeriv (k : ℕ) y₁) (iteratedDeriv (k : ℕ) y₂) U := fun x hx ↦
    ((Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heq).iteratedDeriv (k : ℕ)).self_of_nhds
  exact hk.closure (hy₁.1 k).continuous (hy₂.1 k).continuous

/-- Two classical ODE solutions of positive order `0 < n` that agree almost everywhere on `(0, ∞)`
agree together with all derivatives of order `< n` on `[0, ∞)`. -/
theorem iteratedDeriv_eqOn_Ici_of_ae_eq_Ioi {n m : ℕ} (hn : 0 < n)
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {lam : ℂ} {y₁ y₂ : ℝ → Vec m}
    (hy₁ : IsODESolution P lam y₁) (hy₂ : IsODESolution P lam y₂)
    (hae : y₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] y₂) (k : Fin n) :
    Set.EqOn (iteratedDeriv (k : ℕ) y₁) (iteratedDeriv (k : ℕ) y₂) (Set.Ici (0 : ℝ)) := by
  rw [← closure_Ioi (0 : ℝ)]
  exact iteratedDeriv_eqOn_closure_open_of_ae_eq hn hy₁ hy₂ isOpen_Ioi hae k

/-- Two classical ODE solutions of positive order `0 < n` that agree almost everywhere on
`(-∞, 0)` agree together with all derivatives of order `< n` on `(-∞, 0]`. -/
theorem iteratedDeriv_eqOn_Iic_of_ae_eq_Iio {n m : ℕ} (hn : 0 < n)
    {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} {lam : ℂ} {y₁ y₂ : ℝ → Vec m}
    (hy₁ : IsODESolution P lam y₁) (hy₂ : IsODESolution P lam y₂)
    (hae : y₁ =ᵐ[volume.restrict (Set.Iio (0 : ℝ))] y₂) (k : Fin n) :
    Set.EqOn (iteratedDeriv (k : ℕ) y₁) (iteratedDeriv (k : ℕ) y₂) (Set.Iic (0 : ℝ)) := by
  rw [← closure_Iio (0 : ℝ)]
  exact iteratedDeriv_eqOn_closure_open_of_ae_eq hn hy₁ hy₂ isOpen_Iio hae k

end HalfLineSolutionSpaces

end Papers.arxiv_2303_08703

end
