module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Balacheff, Gil Solanes, Kroum
   Tzanev, "Projective transformations of convex bodies and volume product", arXiv:2303.17794,
   https://arxiv.org/abs/2303.17794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17794.PentagonGeometry
public import PaperLib.Geometry.IsotropicConvex.Isotropic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Triangle Moments, Area, Barycenter Criterion, and Inertia Matrix of $P_{q, b}$

This module formalizes the triangle moment formulas (Lemma `\label{lemma:inertia}`), the area
formula (`\label{area}`), the algebraic barycenter criterion (Lemma `\label{lemma:criticalP}`),
the principal inertia moments $I_{xx}(P_{q, b})$ and $I_{yy}(P_{q, b})$ (`\label{ixx}`,
`\label{iyy}`), and the concrete critical pentagon examples from Section 4 (`\label{sec:pent}`)
of Balacheff–Solanes–Tzanev (`arXiv:2303.17794`).

## Main declarations

- **Triangle moments (`\label{lemma:inertia}`)**:
  `Papers.«arxiv-2303.17794».volumeReal_originTriangle`,
  `Papers.«arxiv-2303.17794».integral_zero_originTriangle`,
  `Papers.«arxiv-2303.17794».integral_one_originTriangle`,
  `Papers.«arxiv-2303.17794».inertiaXX_originTriangle`,
  `Papers.«arxiv-2303.17794».inertiaXY_originTriangle`,
  `Papers.«arxiv-2303.17794».inertiaYY_originTriangle`,
  `Papers.«arxiv-2303.17794».inertiaMatrix_originTriangle`.
- **Area, barycenter (`\label{lemma:criticalP}`), and inertia of $P_{q, b}$**:
  `Papers.«arxiv-2303.17794».pentagonTri_pairwise_inter_zero`,
  `Papers.«arxiv-2303.17794».volumeReal_criticalPentagonSet`,
  `Papers.«arxiv-2303.17794».criticalPoly`, `Papers.«arxiv-2303.17794».criticalPoly_def`,
  `Papers.«arxiv-2303.17794».integral_zero_criticalPentagonSet`,
  `Papers.«arxiv-2303.17794».integral_one_criticalPentagonSet`,
  `Papers.«arxiv-2303.17794».integral_zero_one_criticalPentagonSet`,
  `Papers.«arxiv-2303.17794».barycenter_criticalPentagonSet_eq_zero_iff`,
  `Papers.«arxiv-2303.17794».inertiaXX_criticalPentagonSet`,
  `Papers.«arxiv-2303.17794».inertiaYY_criticalPentagonSet`.
- **Concrete critical examples**: `Papers.«arxiv-2303.17794».criticalPoly_equilateral`,
  `Papers.«arxiv-2303.17794».criticalPentagonSet_equilateral`,
  `Papers.«arxiv-2303.17794».criticalPoly_dual_equilateral`,
  `Papers.«arxiv-2303.17794».criticalPoly_regular_pentagon`,
  `Papers.«arxiv-2303.17794».criticalPoly_saddle`.

## Source correspondence

Source paper: `arXiv:2303.17794`, Section 4 (`\label{sec:pent}`).

- `\label{lemma:inertia}`: `inertiaXX_originTriangle`, `inertiaXY_originTriangle`,
  `inertiaYY_originTriangle`, `inertiaMatrix_originTriangle`.
- `\label{area}`: `volumeReal_criticalPentagonSet`.
- `\label{lemma:criticalP}`: `criticalPoly`, `barycenter_criticalPentagonSet_eq_zero_iff`.
- `\label{ixx}`: `inertiaXX_criticalPentagonSet`.
- `\label{iyy}`: `inertiaYY_criticalPentagonSet`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_17794

open Convex

/-! ### 2. Triangle moments and Lemma `lemma:inertia` -/

/-- The $2 \times 2$ inertia matrix $I(S)_{ij} = \int_S p_i p_j\,dp$ of a planar subset
$S \subseteq \mathbb{R}^2$. -/
noncomputable def inertiaMatrix (S : Set (EuclideanSpace ℝ (Fin 2))) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∫ p in S, p i * p j
/-- Definitional unfolding of `Papers.«arxiv-2303.17794».inertiaMatrix`. -/
theorem inertiaMatrix_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    inertiaMatrix S = Matrix.of fun i j ↦ ∫ p in S, p i * p j := rfl
@[simp, grind =] theorem inertiaMatrix_apply (S : Set (EuclideanSpace ℝ (Fin 2))) (i j : Fin 2) :
    inertiaMatrix S i j = ∫ p in S, p i * p j := rfl

private noncomputable def triLinMap (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.smulRight v₁ +
    (EuclideanSpace.proj (1 : Fin 2)).toLinearMap.smulRight v₂

private lemma triLinMap_image_fullSimplex (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    triLinMap v₁ v₂ '' TauCeti.fullSimplex 2 = originTriangle v₁ v₂ := by
  ext p; rw [mem_image, mem_originTriangle_iff]
  refine ⟨fun ⟨x, hx, hp⟩ ↦ ?_, fun ⟨s, t, hs, ht, hst, hp⟩ ↦ ?_⟩
  · rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two] at hx
    exact ⟨x 0, x 1, hx.1 0, hx.1 1, hx.2, hp.symm⟩
  · refine ⟨planePt s t, ?_, hp ▸ rfl⟩
    rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> simpa using ‹_›, hst⟩

private lemma det_triLinMap (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det (triLinMap v₁ v₂) = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hcol (j i : Fin 2) :
      LinearMap.toMatrix b b (triLinMap v₁ v₂) i j = if j = 0 then v₁ i else v₂ i := by
    rw [LinearMap.toMatrix_apply]; fin_cases j <;> simp [b, triLinMap]
  simp [hcol, mul_comm]

private lemma isCompact_originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (originTriangle v₁ v₂) :=
  (show ({0, v₁, v₂} : Set (EuclideanSpace ℝ (Fin 2))).Finite by simp).isCompact_convexHull ℝ

private lemma setIntegral_fullSimplex2_iter (g : ℝ → ℝ → ℝ)
    (hg : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ g (x 0) (x 1)) :
    ∫ x in TauCeti.fullSimplex 2, g (x 0) (x 1) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t), g s t := by
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ g (x 0) (x 1))
      (TauCeti.fullSimplex 2) :=
    hg.continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex 2)
  rw [TauCeti.setIntegral_fullSimplex_eq_iterated hint (0 : Fin 2)]
  have hrew : (fun y : Fin 1 → ℝ ↦ ∫ s in Icc 0 (1 - ∑ k, y k),
        g ((WithLp.toLp 2 ((0 : Fin 2).insertNth (α := fun _ ↦ ℝ) s y)).ofLp 0)
          ((WithLp.toLp 2 ((0 : Fin 2).insertNth (α := fun _ ↦ ℝ) s y)).ofLp 1)) =
      fun y : Fin 1 → ℝ ↦ ∫ s in Icc 0 (1 - y 0), g s (y 0) := by
    ext y; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fin.insertNth_apply_same]; congr 1
  have hcoord : TauCeti.coordinateSimplex (Fin 1) =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc 0 1 := by
    ext y; simp [TauCeti.mem_coordinateSimplex, Unique.forall_iff]
  rw [hrew, hcoord]
  refine ((volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    (fun t : ℝ ↦ ∫ s in Icc 0 (1 - t), g s t) (Icc 0 1)).trans ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using ht
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (sub_nonneg.mpr ht'.2)]

private lemma setIntegral_originTriangle_eq (v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ p in originTriangle v₁ v₂, f p =
      |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| *
        ∫ x in TauCeti.fullSimplex 2, f (x 0 • v₁ + x 1 • v₂) := by
  let L := triLinMap v₁ v₂
  have hdet : LinearMap.det L = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 := det_triLinMap v₁ v₂
  by_cases hd : LinearMap.det L = 0
  · have hzero : volume (originTriangle v₁ v₂) = 0 := by
      rw [← triLinMap_image_fullSimplex, Measure.addHaar_image_linearMap, hd, abs_zero,
        ENNReal.ofReal_zero, zero_mul]
    rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, ← hdet, hd, abs_zero, zero_mul]
  · let T := L.equivOfDetNeZero hd
    let e := T.toContinuousLinearEquiv.toContinuousLinearMap
    rw [← triLinMap_image_fullSimplex v₁ v₂,
      show (triLinMap v₁ v₂ : EuclideanSpace ℝ (Fin 2) → _) '' TauCeti.fullSimplex 2 =
        e '' TauCeti.fullSimplex 2 from rfl,
      integral_image_eq_integral_abs_det_fderiv_smul volume
        (TauCeti.isClosed_fullSimplex 2).measurableSet
        (fun x _ ↦ e.hasFDerivAt.hasFDerivWithinAt) T.injective.injOn]
    simp_rw [smul_eq_mul]
    rw [integral_const_mul, show e.det = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 from hdet]; rfl

private lemma intervalIntegral_one_sub_pow_mul_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ a * t ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, integral_pow,
      one_pow, zero_pow (Nat.succ_ne_zero b), sub_zero]
    rw [Nat.factorial_succ]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b), show (b : ℝ) + 1 ≠ 0 by positivity]
  | succ a ih =>
    have hbp : (b : ℝ) + 1 ≠ 0 := by positivity
    have hu (x : ℝ) : HasDerivAt (fun t ↦ (1 - t) ^ (a + 1)) (-((a + 1 : ℝ) * (1 - x) ^ a)) x := by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (a + 1)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp))
        |>.congr_deriv ?_
      simp
    have hv (x : ℝ) : HasDerivAt (fun t ↦ t ^ (b + 1) / (b + 1 : ℝ)) (x ^ b) x := by
      have h1 := (hasDerivAt_pow (b + 1) x).div_const (b + 1 : ℝ)
      refine h1.congr_deriv ?_; field_simp [hbp]; push_cast; ring
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1) (fun x _ ↦ hu x) (fun x _ ↦ hv x)
      ((by fun_prop : Continuous fun x : ℝ ↦ -((a + 1 : ℝ) * (1 - x) ^ a)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ x ^ b).intervalIntegrable _ _)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero a), zero_mul, zero_div, sub_zero,
      zero_pow (Nat.succ_ne_zero b), mul_zero] at hparts
    rw [hparts]
    have hrew : (fun x : ℝ ↦ -((a + 1 : ℝ) * (1 - x) ^ a) * (x ^ (b + 1) / (b + 1 : ℝ))) =
        fun x ↦ -(((a + 1 : ℝ) / (b + 1 : ℝ)) * ((1 - x) ^ a * x ^ (b + 1))) := by ext x; ring
    rw [hrew, intervalIntegral.integral_neg, sub_neg_eq_add, zero_add,
      intervalIntegral.integral_const_mul, ih (b + 1),
      show a + (b + 1) + 1 = a + 1 + b + 1 by omega, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    field_simp [hbp, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + 1 + b + 1))]

private lemma fullSimplex2_int_monomial (a b : ℕ) :
    ∫ x in TauCeti.fullSimplex 2, x 0 ^ a * x 1 ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 2).factorial : ℝ) := by
  rw [setIntegral_fullSimplex2_iter (fun s t ↦ s ^ a * t ^ b)
    (((PiLp.continuous_apply 2 _ (0 : Fin 2)).pow a).mul
      ((PiLp.continuous_apply 2 _ (1 : Fin 2)).pow b))]
  have hcongr : ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t), s ^ a * t ^ b =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (a + 1) * t ^ b / (a + 1 : ℝ) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero a),
        sub_zero, div_mul_eq_mul_div]
  rw [hcongr, intervalIntegral.integral_div, intervalIntegral_one_sub_pow_mul_pow (a + 1) b,
    Nat.factorial_succ a, show a + 1 + b + 1 = a + b + 2 by omega]
  push_cast
  field_simp [show (a : ℝ) + 1 ≠ 0 by positivity,
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 2))]

private lemma fullSimplex2_int_one : ∫ _ in TauCeti.fullSimplex 2, (1 : ℝ) = 1 / 2 := by
  simpa [Nat.factorial] using fullSimplex2_int_monomial 0 0
private lemma fullSimplex2_int_s : ∫ x in TauCeti.fullSimplex 2, x 0 = 1 / 6 := by
  simpa [Nat.factorial] using fullSimplex2_int_monomial 1 0
private lemma fullSimplex2_int_t : ∫ x in TauCeti.fullSimplex 2, x 1 = 1 / 6 := by
  simpa [Nat.factorial] using fullSimplex2_int_monomial 0 1
private lemma fullSimplex2_int_sq_s : ∫ x in TauCeti.fullSimplex 2, x 0 ^ 2 = 1 / 12 := by
  have h := fullSimplex2_int_monomial 2 0; norm_num [Nat.factorial] at h; exact h
private lemma fullSimplex2_int_sq_t : ∫ x in TauCeti.fullSimplex 2, x 1 ^ 2 = 1 / 12 := by
  have h := fullSimplex2_int_monomial 0 2; norm_num [Nat.factorial] at h; exact h
private lemma fullSimplex2_int_st : ∫ x in TauCeti.fullSimplex 2, x 0 * x 1 = 1 / 24 := by
  have h := fullSimplex2_int_monomial 1 1; norm_num [Nat.factorial] at h; exact h
private lemma integrableOn_fullSimplex2_coord (i : Fin 2) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) (TauCeti.fullSimplex 2) :=
  (PiLp.continuous_apply 2 _ i).continuousOn.integrableOn_compact (TauCeti.isCompact_fullSimplex 2)
private lemma integrableOn_fullSimplex2_coord_mul (i j : Fin 2) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i * x j) (TauCeti.fullSimplex 2) :=
  ((PiLp.continuous_apply 2 _ i).mul
    (PiLp.continuous_apply 2 _ j)).continuousOn.integrableOn_compact
      (TauCeti.isCompact_fullSimplex 2)

/-- Area of $\Delta(0, v_1, v_2)$: $|\Delta| = \frac{1}{2}|x_1 y_2 - y_1 x_2|$. -/
theorem volumeReal_originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    volume.real (originTriangle v₁ v₂) = |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / 2 := by
  have h1 := setIntegral_originTriangle_eq v₁ v₂ (fun _ ↦ (1 : ℝ))
  rw [setIntegral_const, smul_eq_mul, mul_one, fullSimplex2_int_one] at h1; linarith

private lemma integral_coord_originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ∫ p in originTriangle v₁ v₂, p i = (v₁ i + v₂ i) * |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / 6 := by
  rw [setIntegral_originTriangle_eq,
    show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 • v₁ + x 1 • v₂) i) =
      fun x ↦ v₁ i * x 0 + v₂ i * x 1 by ext x; simp [mul_comm],
    integral_add ((integrableOn_fullSimplex2_coord 0).const_mul _)
      ((integrableOn_fullSimplex2_coord 1).const_mul _),
    integral_const_mul, integral_const_mul, fullSimplex2_int_s, fullSimplex2_int_t]; ring

/-- First $x$-moment of $\Delta(0, v_1, v_2)$:
$\int_\Delta x\,dp = \frac{1}{6}(x_1 + x_2)|x_1 y_2 - y_1 x_2|$. -/
theorem integral_zero_originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ∫ p in originTriangle v₁ v₂, p 0 = (v₁ 0 + v₂ 0) * |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / 6 :=
  integral_coord_originTriangle v₁ v₂ 0

/-- First $y$-moment of $\Delta(0, v_1, v_2)$:
$\int_\Delta y\,dp = \frac{1}{6}(y_1 + y_2)|x_1 y_2 - y_1 x_2|$. -/
theorem integral_one_originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ∫ p in originTriangle v₁ v₂, p 1 = (v₁ 1 + v₂ 1) * |v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / 6 :=
  integral_coord_originTriangle v₁ v₂ 1

private lemma integral_coord_mul_originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ∫ p in originTriangle v₁ v₂, p i * p j =
      (|v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / 12) *
        (v₁ i * v₁ j + (v₁ i * v₂ j + v₂ i * v₁ j) / 2 + v₂ i * v₂ j) := by
  rw [setIntegral_originTriangle_eq]
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (x 0 • v₁ + x 1 • v₂) i * (x 0 • v₁ + x 1 • v₂) j) =
      fun x ↦ (v₁ i * v₁ j) * (x 0 ^ 2) +
        ((v₁ i * v₂ j + v₂ i * v₁ j) * (x 0 * x 1) + (v₂ i * v₂ j) * (x 1 ^ 2)) := by
    ext x; simp; ring
  have hsq0 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2)
      (TauCeti.fullSimplex 2) := by simpa [sq] using integrableOn_fullSimplex2_coord_mul 0 0
  have hsq1 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 ^ 2)
      (TauCeti.fullSimplex 2) := by simpa [sq] using integrableOn_fullSimplex2_coord_mul 1 1
  have hadd2 : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (v₁ i * v₂ j + v₂ i * v₁ j) * (x 0 * x 1) + (v₂ i * v₂ j) * (x 1 ^ 2))
      (TauCeti.fullSimplex 2) :=
    ((integrableOn_fullSimplex2_coord_mul 0 1).const_mul _).add (hsq1.const_mul _)
  rw [hfun, integral_add (hsq0.const_mul _) hadd2,
    integral_add ((integrableOn_fullSimplex2_coord_mul 0 1).const_mul _) (hsq1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    fullSimplex2_int_sq_s, fullSimplex2_int_st, fullSimplex2_int_sq_t]; ring

/-- The $xx$-entry of the inertia matrix of $\Delta(0, v_1, v_2)$:
$\int_\Delta x^2\,dp = \frac{D}{12}(x_1^2 + x_1 x_2 + x_2^2)$. -/
theorem inertiaXX_originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ∫ p in originTriangle v₁ v₂, p 0 * p 0 =
      (|v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / 12) * (v₁ 0 ^ 2 + v₁ 0 * v₂ 0 + v₂ 0 ^ 2) := by
  rw [integral_coord_mul_originTriangle v₁ v₂ 0 0]; ring

/-- The $xy$-entry of the inertia matrix of $\Delta(0, v_1, v_2)$:
$\int_\Delta xy\,dp = \frac{D}{12}(x_1 y_1 + \frac{x_1 y_2 + x_2 y_1}{2} + x_2 y_2)$. -/
theorem inertiaXY_originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ∫ p in originTriangle v₁ v₂, p 0 * p 1 =
      (|v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / 12) *
        (v₁ 0 * v₁ 1 + (v₁ 0 * v₂ 1 + v₂ 0 * v₁ 1) / 2 + v₂ 0 * v₂ 1) :=
  integral_coord_mul_originTriangle v₁ v₂ 0 1

/-- The $yy$-entry of the inertia matrix of $\Delta(0, v_1, v_2)$:
$\int_\Delta y^2\,dp = \frac{D}{12}(y_1^2 + y_1 y_2 + y_2^2)$. -/
theorem inertiaYY_originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    ∫ p in originTriangle v₁ v₂, p 1 * p 1 =
      (|v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / 12) * (v₁ 1 ^ 2 + v₁ 1 * v₂ 1 + v₂ 1 ^ 2) := by
  rw [integral_coord_mul_originTriangle v₁ v₂ 1 1]; ring

/-- Full $2 \times 2$ inertia matrix formula for the origin triangle $\Delta(0, v_1, v_2)$. -/
theorem inertiaMatrix_originTriangle (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    inertiaMatrix (originTriangle v₁ v₂) =
      (|v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0| / 12) •
        Matrix.of (fun i j : Fin 2 ↦
          v₁ i * v₁ j + (v₁ i * v₂ j + v₂ i * v₁ j) / 2 + v₂ i * v₂ j) := by
  ext i j
  simp only [inertiaMatrix_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact integral_coord_mul_originTriangle v₁ v₂ i j


/-! ### 4. Area, barycenter (`lemma:criticalP`), inertia matrix of $P_{q, b}$, and examples -/

private lemma volume_inter_originTriangle_zero {u v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hv₁ : 0 ≤ ⟪u, v₁⟫) (hv₂ : 0 ≤ ⟪u, v₂⟫)
    (hw₁ : ⟪u, w₁⟫ ≤ 0) (hw₂ : ⟪u, w₂⟫ ≤ 0) :
    volume (originTriangle v₁ v₂ ∩ originTriangle w₁ w₂) = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.ker (innerSL ℝ u).toLinearMap
  have hW : W ≠ ⊤ := fun htop ↦ hu (inner_self_eq_zero.mp (htop ▸ Submodule.mem_top : u ∈ W))
  refine measure_mono_null (fun p ⟨hp1, hp2⟩ ↦ ?_) (Measure.addHaar_submodule volume W hW)
  rcases mem_originTriangle_iff.mp hp1 with ⟨s₁, t₁, hs₁, ht₁, -, rfl⟩
  rcases mem_originTriangle_iff.mp hp2 with ⟨s₂, t₂, hs₂, ht₂, -, heq⟩
  change ⟪u, s₁ • v₁ + t₁ • v₂⟫ = 0
  have hge : 0 ≤ ⟪u, s₁ • v₁ + t₁ • v₂⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
  have hle : ⟪u, s₁ • v₁ + t₁ • v₂⟫ ≤ 0 := by
    rw [heq, inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
  exact le_antisymm hle hge

/-- The six triangles `pentagonTri q b` have pairwise measure-zero intersections. -/
theorem pentagonTri_pairwise_inter_zero {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b)
    (i j : Fin 6) (hij : i ≠ j) :
    volume (pentagonTri q b i ∩ pentagonTri q b j) = 0 := by
  have hr := pentagonR_pos q; have hc := pentagonC_nonneg hb hq
  have hdet2 := b_mul_pentagonR_sub_q_mul_pentagonC_nonneg hq
  have hcb_inv : 0 ≤ pentagonC q b * b⁻¹ := mul_nonneg hc (inv_nonneg.mpr hb.le)
  have hrb_inv : 0 ≤ pentagonR q * b⁻¹ := mul_nonneg hr.le (inv_nonneg.mpr hb.le)
  have hbc : 0 ≤ pentagonC q b * b := mul_nonneg hc hb.le
  have hne (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : planePt x y ≠ 0 := fun h0 ↦ h.elim
    (fun hx ↦ hx (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0))
    (fun hy ↦ hy (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0))
  have hy_sep {v₁ v₂ w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
      (h1 : 0 ≤ v₁ 1) (h2 : 0 ≤ v₂ 1) (h3 : w₁ 1 ≤ 0) (h4 : w₂ 1 ≤ 0) :
      volume (originTriangle v₁ v₂ ∩ originTriangle w₁ w₂) = 0 := by
    have hinner (v : EuclideanSpace ℝ (Fin 2)) : ⟪planePt 0 1, v⟫ = v 1 := by
      conv_lhs => rw [planePt_eq v]
      simp
    exact volume_inter_originTriangle_zero (u := planePt 0 1) (hne 0 1 (Or.inr one_ne_zero))
      (by rwa [hinner]) (by rwa [hinner]) (by rwa [hinner]) (by rwa [hinner])
  have hlt (a b' : Fin 6) (hab : a < b') : volume (pentagonTri q b a ∩ pentagonTri q b b') = 0 := by
    fin_cases a <;> fin_cases b' <;> try (exfalso; exact absurd hab (by decide))
    all_goals simp only [pentagonTri_def]
    · exact volume_inter_originTriangle_zero
        (hne (pentagonC q b) (-b) (Or.inr (neg_ne_zero.mpr hb.ne')))
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    · exact volume_inter_originTriangle_zero
        (hne (pentagonC q b) (-b) (Or.inr (neg_ne_zero.mpr hb.ne')))
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    · exact hy_sep (by simp) (by simp; linarith) (by simp) (by simp; linarith)
    · exact hy_sep (by simp) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    · exact hy_sep (by simp) (by simp; linarith) (by simp; linarith) (by simp)
    · exact volume_inter_originTriangle_zero (hne (pentagonR q) (-q) (Or.inl hr.ne'))
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    · exact hy_sep (by simp; linarith) (by simp; linarith) (by simp) (by simp; linarith)
    · exact hy_sep (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    · exact hy_sep (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp)
    · exact hy_sep (by simp; linarith) (by simp) (by simp) (by simp; linarith)
    · exact hy_sep (by simp; linarith) (by simp) (by simp; linarith) (by simp; linarith)
    · exact hy_sep (by simp; linarith) (by simp) (by simp; linarith) (by simp)
    · exact volume_inter_originTriangle_zero (hne (pentagonC q b) b (Or.inr hb.ne'))
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    · exact volume_inter_originTriangle_zero (hne (pentagonC q b) b (Or.inr hb.ne'))
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
    · exact volume_inter_originTriangle_zero (hne (pentagonR q) q (Or.inl hr.ne'))
        (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · rw [inter_comm]; exact hlt j i h

private lemma setIntegral_biUnion_finset {ι : Type*}
    {T : ι → Set (EuclideanSpace ℝ (Fin 2))} (hT_comp : ∀ k, IsCompact (T k))
    (hdisj : ∀ i j, i ≠ j → volume (T i ∩ T j) = 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) (s : Finset ι) :
    ∫ p in (⋃ k ∈ s, T k), f p = ∑ k ∈ s, ∫ p in T k, f p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
    have hae : AEDisjoint volume (T a) (⋃ k ∈ s, T k) := by
      rw [AEDisjoint, inter_iUnion₂]
      exact (measure_biUnion_null_iff (Finset.countable_toSet s)).mpr fun k hk ↦
        hdisj a k fun heq ↦ ha (heq ▸ hk)
    have hmeas : NullMeasurableSet (⋃ k ∈ s, T k) volume :=
      (MeasurableSet.biUnion (Finset.countable_toSet s) fun k _ ↦
        (hT_comp k).isClosed.measurableSet).nullMeasurableSet
    exact setIntegral_union₀ hae hmeas (hf.continuousOn.integrableOn_compact (hT_comp a))
      (hf.continuousOn.integrableOn_compact (s.isCompact_biUnion fun k _ ↦ hT_comp k))

private lemma setIntegral_criticalPentagonSet_eq_sum {q b : ℝ} (hb : 0 < b)
    (hq : q ∈ Icc (-b⁻¹) b) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    ∫ p in criticalPentagonSet q b, f p = ∑ k : Fin 6, ∫ p in pentagonTri q b k, f p := by
  rw [criticalPentagonSet_eq_iUnion_pentagonTri hb hq]
  have hcomp : ∀ k : Fin 6, IsCompact (pentagonTri q b k) := fun k ↦ by
    fin_cases k <;> exact isCompact_originTriangle _ _
  simpa using setIntegral_biUnion_finset hcomp
    (pentagonTri_pairwise_inter_zero hb hq) hf Finset.univ

private lemma pentagonTri_dets {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    |b * pentagonC q b - 0 * b| = b * pentagonC q b ∧
    |b * -pentagonC q b - 0 * b| = b * pentagonC q b ∧
    |b * pentagonR q - pentagonC q b * q| = b * pentagonR q - q * pentagonC q b ∧
    |b * -pentagonR q - -pentagonC q b * q| = b * pentagonR q - q * pentagonC q b ∧
    |q * 0 - pentagonR q * -b⁻¹| = pentagonR q / b ∧
    |q * 0 - -pentagonR q * -b⁻¹| = pentagonR q / b := by
  have hbc : 0 ≤ b * pentagonC q b := mul_nonneg hb.le (pentagonC_nonneg hb hq)
  have hdet := b_mul_pentagonR_sub_q_mul_pentagonC_nonneg hq
  have hrb : 0 ≤ pentagonR q / b := div_nonneg (pentagonR_pos q).le hb.le
  refine ⟨by rw [zero_mul, sub_zero, abs_of_nonneg hbc],
    by rw [zero_mul, sub_zero, mul_neg, abs_neg, abs_of_nonneg hbc],
    by rw [mul_comm (pentagonC q b) q, abs_of_nonneg hdet],
    by rw [show b * -pentagonR q - -pentagonC q b * q = -(b * pentagonR q - q * pentagonC q b) by
      ring, abs_neg, abs_of_nonneg hdet],
    by rw [show q * 0 - pentagonR q * -b⁻¹ = pentagonR q / b by rw [div_eq_mul_inv]; ring,
      abs_of_nonneg hrb],
    by rw [show q * 0 - -pentagonR q * -b⁻¹ = -(pentagonR q / b) by rw [div_eq_mul_inv]; ring,
      abs_neg, abs_of_nonneg hrb]⟩

/-- Area formula for the pentagon $P_{q, b}$:
$|P_{q, b}| = \frac{r}{b} + (b r - q c) + b c$. -/
theorem volumeReal_criticalPentagonSet {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    volume.real (criticalPentagonSet q b) =
      pentagonR q / b + (b * pentagonR q - q * pentagonC q b) + b * pentagonC q b := by
  have h := setIntegral_criticalPentagonSet_eq_sum hb hq (f := fun _ ↦ (1 : ℝ)) continuous_const
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := pentagonTri_dets hb hq
  simp only [setIntegral_const, smul_eq_mul, mul_one, Fin.sum_univ_six, pentagonTri_zero,
    pentagonTri_one, pentagonTri_two, pentagonTri_three, pentagonTri_four, pentagonTri_five] at h
  simp only [volumeReal_originTriangle, planePt_zero, planePt_one] at h
  rw [h, hd1, hd2, hd3, hd4, hd5, hd6]; ring
/-- The algebraic polynomial $f(q, b) = q^3 b - q^2 b^2 - q^2 + 2 q b^5 + q b + 3 b^4$ whose level
set $f(q, b) = 1$ characterizes criticality of $P_{q, b}$. -/
def criticalPoly (q b : ℝ) : ℝ :=
  q ^ 3 * b - q ^ 2 * b ^ 2 - q ^ 2 + 2 * q * b ^ 5 + q * b + 3 * b ^ 4
/-- Definitional unfolding of `Papers.«arxiv-2303.17794».criticalPoly`. -/
theorem criticalPoly_def (q b : ℝ) :
    criticalPoly q b = q ^ 3 * b - q ^ 2 * b ^ 2 - q ^ 2 + 2 * q * b ^ 5 + q * b + 3 * b ^ 4 :=
  rfl
/-- First $x$-moment of $P_{q, b}$:
$\int_{P_{q, b}} x\,dp = \frac{f(q, b) - 1}{3 b^2 r(q)}$. -/
theorem integral_zero_criticalPentagonSet {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    ∫ p in criticalPentagonSet q b, p 0 = (criticalPoly q b - 1) / (3 * b ^ 2 * pentagonR q) := by
  have h := setIntegral_criticalPentagonSet_eq_sum hb hq (f := fun p ↦ p 0)
    (PiLp.continuous_apply 2 _ 0)
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := pentagonTri_dets hb hq
  rw [h, Fin.sum_univ_six]
  simp only [pentagonTri_zero, pentagonTri_one, pentagonTri_two, pentagonTri_three,
    pentagonTri_four, pentagonTri_five]
  simp only [integral_zero_originTriangle, planePt_zero, planePt_one]
  rw [hd1, hd2, hd3, hd4, hd5, hd6, criticalPoly]
  have hr := pentagonR_pos q; have hr2 := pentagonR_sq q
  rw [pentagonC_def]; field_simp [hb.ne', hr.ne']; rw [hr2]; ring
/-- By axial symmetry, the first $y$-moment of $P_{q, b}$ vanishes. -/
theorem integral_one_criticalPentagonSet {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    ∫ p in criticalPentagonSet q b, p 1 = 0 := by
  have h := setIntegral_criticalPentagonSet_eq_sum hb hq (f := fun p ↦ p 1)
    (PiLp.continuous_apply 2 _ 1)
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := pentagonTri_dets hb hq
  rw [h, Fin.sum_univ_six]
  simp only [pentagonTri_zero, pentagonTri_one, pentagonTri_two, pentagonTri_three,
    pentagonTri_four, pentagonTri_five]
  simp only [integral_one_originTriangle, planePt_zero, planePt_one]
  rw [hd1, hd2, hd3, hd4, hd5, hd6]; ring
/-- By axial symmetry, the off-diagonal inertia integral $\int_{P_{q, b}} x y\,dp$ vanishes. -/
theorem integral_zero_one_criticalPentagonSet {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    ∫ p in criticalPentagonSet q b, p 0 * p 1 = 0 := by
  have h := setIntegral_criticalPentagonSet_eq_sum hb hq (f := fun p ↦ p 0 * p 1)
    ((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1))
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := pentagonTri_dets hb hq
  rw [h, Fin.sum_univ_six]
  simp only [pentagonTri_zero, pentagonTri_one, pentagonTri_two, pentagonTri_three,
    pentagonTri_four, pentagonTri_five]
  simp only [inertiaXY_originTriangle, planePt_zero, planePt_one]
  rw [hd1, hd2, hd3, hd4, hd5, hd6]; ring
/-- **Criticality criterion for $P_{q, b}$**: for $b > 0$ and $q \in [-b^{-1}, b]$, the barycenter
of $P_{q, b}$ lies at the origin if and only if `criticalPoly q b = 1`. -/
theorem barycenter_criticalPentagonSet_eq_zero_iff {q b : ℝ} (hb : 0 < b)
    (hq : q ∈ Icc (-b⁻¹) b) :
    Convex.barycenter (criticalPentagonSet q b) = 0 ↔ criticalPoly q b = 1 := by
  have hvol_pos : 0 < volume.real (criticalPentagonSet q b) := by
    rw [volumeReal_criticalPentagonSet hb hq]
    linarith [div_pos (pentagonR_pos q) hb, b_mul_pentagonR_sub_q_mul_pentagonC_nonneg hq,
      mul_nonneg hb.le (pentagonC_nonneg hb hq)]
  have hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ p) (criticalPentagonSet q b) :=
    continuous_id.continuousOn.integrableOn_compact (isCompact_criticalPentagonSet q b)
  have hcoord (i : Fin 2) :
      (∫ p in criticalPentagonSet q b, p) i = ∫ p in criticalPentagonSet q b, p i :=
    ((EuclideanSpace.proj i).integral_comp_comm hint).symm
  rw [Convex.barycenter_def, smul_eq_zero, or_iff_right (inv_ne_zero hvol_pos.ne')]
  refine ⟨fun h0 ↦ ?_, fun hf ↦ ?_⟩
  · have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hcoord 0, PiLp.zero_apply, integral_zero_criticalPentagonSet hb hq, div_eq_zero_iff] at hx
    have hden : 3 * b ^ 2 * pentagonR q ≠ 0 := by positivity [pentagonR_pos q]
    linarith [hx.resolve_right hden]
  · ext i; fin_cases i
    · dsimp; rw [hcoord 0, integral_zero_criticalPentagonSet hb hq, hf, sub_self, zero_div]
    · dsimp; rw [hcoord 1, integral_one_criticalPentagonSet hb hq]
/-- Repaired $xx$-inertia formula for $P_{q, b}$:
$I_{xx}(P_{q, b}) = \frac{1}{6}\left(\frac{r}{b}(b^{-2} - b^{-1} q + q^2) +
(b r - q c)(q^2 + q b + b^2) + (b c)(3 b^2)\right)$. -/
theorem inertiaXX_criticalPentagonSet {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    ∫ p in criticalPentagonSet q b, p 0 * p 0 =
      (1 / 6) * ((pentagonR q / b) * (b⁻¹ ^ 2 - b⁻¹ * q + q ^ 2) +
        (b * pentagonR q - q * pentagonC q b) * (q ^ 2 + q * b + b ^ 2) +
        (b * pentagonC q b) * (3 * b ^ 2)) := by
  have h := setIntegral_criticalPentagonSet_eq_sum hb hq (f := fun p ↦ p 0 * p 0)
    ((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 0))
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := pentagonTri_dets hb hq
  rw [h, Fin.sum_univ_six]
  simp only [pentagonTri_zero, pentagonTri_one, pentagonTri_two, pentagonTri_three,
    pentagonTri_four, pentagonTri_five]
  simp only [inertiaXX_originTriangle, planePt_zero, planePt_one]
  rw [hd1, hd2, hd3, hd4, hd5, hd6]; ring
/-- The $yy$-inertia formula for $P_{q, b}$:
$I_{yy}(P_{q, b}) = \frac{1}{6}\left(\frac{r}{b} r^2 +
(b r - q c)(r^2 + r c + c^2) + (b c) c^2\right)$. -/
theorem inertiaYY_criticalPentagonSet {q b : ℝ} (hb : 0 < b) (hq : q ∈ Icc (-b⁻¹) b) :
    ∫ p in criticalPentagonSet q b, p 1 * p 1 =
      (1 / 6) * ((pentagonR q / b) * (pentagonR q ^ 2) +
        (b * pentagonR q - q * pentagonC q b) *
          (pentagonR q ^ 2 + pentagonR q * pentagonC q b + pentagonC q b ^ 2) +
        (b * pentagonC q b) * (pentagonC q b ^ 2)) := by
  have h := setIntegral_criticalPentagonSet_eq_sum hb hq (f := fun p ↦ p 1 * p 1)
    ((PiLp.continuous_apply 2 _ 1).mul (PiLp.continuous_apply 2 _ 1))
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := pentagonTri_dets hb hq
  rw [h, Fin.sum_univ_six]
  simp only [pentagonTri_zero, pentagonTri_one, pentagonTri_two, pentagonTri_three,
    pentagonTri_four, pentagonTri_five]
  simp only [inertiaYY_originTriangle, planePt_zero, planePt_one]
  rw [hd1, hd2, hd3, hd4, hd5, hd6]; ring

/-! ### 5. Concrete critical examples -/

/-- The equilateral triangle parameters $(-1/\sqrt{2}, \sqrt{2})$ satisfy `criticalPoly = 1`. -/
theorem criticalPoly_equilateral :
    criticalPoly (-1 / Real.sqrt 2) (Real.sqrt 2) = 1 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [criticalPoly]; field_simp [h2]
  nlinarith [hsq, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
    show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring]

/-- At $(-1/\sqrt{2}, \sqrt{2})$, $P_{q, b}$ degenerates to the equilateral triangle with vertices
$(\sqrt{2}, 0)$ and $(-1/\sqrt{2}, \pm\sqrt{3/2})$, all of whose pairwise distances equal
$\sqrt{6}$. -/
theorem criticalPentagonSet_equilateral :
    let v₁ := planePt (Real.sqrt 2) 0
    let v₂ := planePt (-1 / Real.sqrt 2) (Real.sqrt (3 / 2))
    let v₃ := planePt (-1 / Real.sqrt 2) (-Real.sqrt (3 / 2))
    criticalPentagonSet (-1 / Real.sqrt 2) (Real.sqrt 2) = convexHull ℝ {v₁, v₂, v₃} ∧
      dist v₁ v₂ = Real.sqrt 6 ∧ dist v₁ v₃ = Real.sqrt 6 ∧ dist v₂ v₃ = Real.sqrt 6 := by
  intro v₁ v₂ v₃
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq32 : Real.sqrt (3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hr : pentagonR (-1 / Real.sqrt 2) = Real.sqrt (3 / 2) := by
    rw [pentagonR_def]; congr 1; field_simp [h2]; linarith
  have hc : pentagonC (-1 / Real.sqrt 2) (Real.sqrt 2) = 0 := by
    rw [pentagonC_def,
      show 1 + Real.sqrt 2 * (-1 / Real.sqrt 2) = 0 by field_simp [h2]; ring, zero_div]
  have hinv : -(Real.sqrt 2)⁻¹ = -1 / Real.sqrt 2 := by ring
  have hmid : planePt (-1 / Real.sqrt 2) 0 ∈ convexHull ℝ ({v₁, v₂, v₃} : Set _) := by
    have hv₂ : v₂ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set _) := subset_convexHull ℝ _ (by simp)
    have hv₃ : v₃ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set _) := subset_convexHull ℝ _ (by simp)
    have hcomb := convex_convexHull ℝ ({v₁, v₂, v₃} : Set _) hv₂ hv₃
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hcomb using 1
    simp only [v₂, v₃, smul_planePt, add_planePt]; exact planePt_ext (by ring) (by ring)
  have hset : criticalPentagonSet (-1 / Real.sqrt 2) (Real.sqrt 2) = convexHull ℝ {v₁, v₂, v₃} := by
    refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_min ?_ (convex_convexHull ℝ _))
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp only [pentagonVerts_def] <;> simp only [hr, hc, neg_zero, hinv]
      · exact hmid
      · exact subset_convexHull ℝ _ (by simp [v₃])
      · exact subset_convexHull ℝ _ (by simp [v₁])
      · exact subset_convexHull ℝ _ (by simp [v₁])
      · exact subset_convexHull ℝ _ (by simp [v₂])
    · rintro x (rfl | rfl | rfl)
      · have hv := pentagonVert_mem_criticalPentagonSet (-1 / Real.sqrt 2) (Real.sqrt 2) 3
        rw [pentagonVerts_def] at hv; dsimp only [v₁] at hv ⊢; rwa [hc] at hv
      · have hv := pentagonVert_mem_criticalPentagonSet (-1 / Real.sqrt 2) (Real.sqrt 2) 4
        rw [pentagonVerts_def] at hv; dsimp only [v₂] at hv ⊢; rwa [hr] at hv
      · have hv := pentagonVert_mem_criticalPentagonSet (-1 / Real.sqrt 2) (Real.sqrt 2) 1
        rw [pentagonVerts_def] at hv; dsimp only [v₃] at hv ⊢; rwa [hr] at hv
  have hdist_sq (x₁ y₁ x₂ y₂ : ℝ) :
      dist (planePt x₁ y₁) (planePt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hd (a b : EuclideanSpace ℝ (Fin 2)) (h : dist a b ^ 2 = 6) : dist a b = Real.sqrt 6 := by
    rw [← Real.sqrt_sq dist_nonneg, h]
  refine ⟨hset, hd _ _ ?_, hd _ _ ?_, hd _ _ ?_⟩
  · rw [hdist_sq]; field_simp [h2]; nlinarith [hsq2, hsq32]
  · rw [hdist_sq]; field_simp [h2]; nlinarith [hsq2, hsq32]
  · rw [hdist_sq]; nlinarith [hsq32]

/-- The dual equilateral triangle parameters $(1/\sqrt{2}, 1/\sqrt{2})$ satisfy
`criticalPoly = 1`. -/
theorem criticalPoly_dual_equilateral :
    criticalPoly (1 / Real.sqrt 2) (1 / Real.sqrt 2) = 1 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [criticalPoly]; field_simp [h2]
  nlinarith [hsq, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
    show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring]

/-- At $(q, b) = (1/\sqrt{2}, 1/\sqrt{2})$, $P_{1/\sqrt{2}, 1/\sqrt{2}}$ is the centrally
reflected (dual) equilateral triangle $-\Delta = -P_{-1/\sqrt{2}, \sqrt{2}}$. -/
theorem criticalPentagonSet_dual_equilateral :
    criticalPentagonSet (1 / Real.sqrt 2) (1 / Real.sqrt 2) =
      -criticalPentagonSet (-1 / Real.sqrt 2) (Real.sqrt 2) := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq32 : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hinv : (1 / Real.sqrt 2 : ℝ)⁻¹ = Real.sqrt 2 := by rw [one_div, inv_inv]
  have hr : pentagonR (1 / Real.sqrt 2) = Real.sqrt (3 / 2) := by
    rw [pentagonR_def]; congr 1; field_simp [h2.ne']; rw [hsq2]; ring
  have hc : pentagonC (1 / Real.sqrt 2) (1 / Real.sqrt 2) = Real.sqrt (3 / 2) := by
    rw [pentagonC_def, hr]
    have hnum : 1 + (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 3 / 2 := by
      field_simp [h2.ne']; rw [hsq2]; ring
    rw [hnum, div_eq_iff (by positivity : Real.sqrt (3 / 2) ≠ 0), ← sq, hsq32]
  rw [criticalPentagonSet_equilateral.1]
  have himg : (-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ''
      ({planePt (Real.sqrt 2) 0, planePt (-1 / Real.sqrt 2) (Real.sqrt (3 / 2)),
        planePt (-1 / Real.sqrt 2) (-Real.sqrt (3 / 2))} : Set (EuclideanSpace ℝ (Fin 2))) =
      {planePt (-Real.sqrt 2) 0, planePt (1 / Real.sqrt 2) (-Real.sqrt (3 / 2)),
        planePt (1 / Real.sqrt 2) (Real.sqrt (3 / 2))} := by
    ext p; simp [neg_div]
  have hneg_hull :
      -(convexHull ℝ ({planePt (Real.sqrt 2) 0,
        planePt (-1 / Real.sqrt 2) (Real.sqrt (3 / 2)),
        planePt (-1 / Real.sqrt 2) (-Real.sqrt (3 / 2))} :
          Set (EuclideanSpace ℝ (Fin 2)))) =
      (-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ''
        convexHull ℝ ({planePt (Real.sqrt 2) 0,
          planePt (-1 / Real.sqrt 2) (Real.sqrt (3 / 2)),
          planePt (-1 / Real.sqrt 2) (-Real.sqrt (3 / 2))} :
            Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p; simp [Set.mem_neg]
  rw [hneg_hull, LinearMap.image_convexHull (-LinearMap.id), himg, criticalPentagonSet_def]
  congr 1
  ext p
  simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff,
    pentagonVerts_def, Matrix.cons_val_zero, Matrix.cons_val_succ, hinv, hr, hc,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_false, eq_comm]
  tauto

/-- The regular pentagon parameters
$(-\cos(2\pi/5)/\sqrt{\cos(\pi/5)}, \sqrt{\cos(\pi/5)})$ satisfy `criticalPoly = 1`. -/
theorem criticalPoly_regular_pentagon :
    criticalPoly (-Real.cos (2 * Real.pi / 5) / Real.sqrt (Real.cos (Real.pi / 5)))
      (Real.sqrt (Real.cos (Real.pi / 5))) = 1 := by
  set α := Real.cos (Real.pi / 5)
  have hα_pos : 0 < α := by
    rw [show α = (1 + Real.sqrt 5) / 4 from Real.cos_pi_div_five]; positivity
  have hquad : 4 * α ^ 2 - 2 * α - 1 = 0 := Real.quadratic_root_cos_pi_div_five
  have hcos2 : Real.cos (2 * Real.pi / 5) = α - 1 / 2 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]; linarith
  set s := Real.sqrt α
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα_pos
  have hs2 : s ^ 2 = α := Real.sq_sqrt hα_pos.le
  have hs6 : s ^ 6 = α ^ 3 := by rw [show s ^ 6 = (s ^ 2) ^ 3 by ring, hs2]
  rw [criticalPoly, hcos2]; field_simp [hs_pos.ne']
  rw [hs2, hs6]
  linear_combination (-4 * α ^ 2 + 2 * α + 1) * hquad

/-- The critical saddle pentagon parameters $(0, 3^{-1/4})$ satisfy `criticalPoly = 1`. -/
theorem criticalPoly_saddle :
    criticalPoly 0 (1 / (3 : ℝ) ^ ((1 : ℝ) / 4)) = 1 := by
  rw [criticalPoly]
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero,
    zero_add, mul_zero, one_div, inv_pow]
  have h3 : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [show ((3 : ℝ) ^ (4 : ℝ)⁻¹) ^ 4 = 3 by simpa [one_div] using h3]; norm_num


end Papers.arxiv_2303_17794
