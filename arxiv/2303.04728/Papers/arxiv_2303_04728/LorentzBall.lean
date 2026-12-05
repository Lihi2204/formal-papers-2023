module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakhar Kabluchko, Joscha Prochno, Mathias
   Sonnleitner, "A probabilistic approach to Lorentz balls ℓq,1n", arXiv:2303.04728,
   https://arxiv.org/abs/2303.04728, DOI: https://doi.org/10.1016/j.jfa.2024.110682. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2303_04728.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Distributions.Uniform.Action
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Geometry, Volume, and Stochastic Representation of $\ell_{q,1}^n$ Lorentz Balls

This module establishes the polyhedral extreme-point representation, exact volume formula, and
stochastic representation for uniform random vectors on the $\ell_{q,1}^n$ unit ball
$\mathbb{B}_{q,1}^n$ and normalized ball $\widetilde{\mathbb{D}}_{q,1}^n$, together with the
Rényi cumulative-sum representation of exponential order statistics.

## Main declarations

- `summingLinearEquiv`, `kappaLinearEquiv`, `lorentzChamberEquiv`, `lorentzExtremeVertex`:
  the upper-triangular linear isomorphism mapping the unit sub-simplex onto
  $\mathbb{B}_{q,1}^n \cap W$.
- `extremePoints_lorentzUnitBall_inter_weylChamber`,
  `lorentzUnitBall_inter_weylChamber_eq_convexHull`:
  characterization of the extreme points of $\mathbb{B}_{q,1}^n \cap W$ and its convex hull.
- `volume_lorentzUnitBall_eq_prod_kappa`: exact Lebesgue volume of $\mathbb{B}_{q,1}^n$.
- `stochasticRepVec`, `stochasticRepMeasure`, `hasLaw_stochasticRep_lorentzUnitBall`:
  stochastic representation of a uniform vector in $\mathbb{B}_{q,1}^n$.
- `hasLaw_coord_normalizedLorentzBall`, `hasLaw_nonIncreasingAbsRearr_normalizedLorentzBall`,
  `hasLaw_lInfNorm_normalizedLorentzBall`: coordinate and rearrangement laws on
  $\widetilde{\mathbb{D}}_{q,1}^n$.
- `hasLaw_orderStatistics_expMeasure_eq_cumSum`: Rényi representation of the non-increasing
  order statistics of i.i.d. standard exponential random variables.

## Source correspondence

Corresponds to Section 3.1 (`lem:extreme`, `thm:stochastic-rep`, `eq:stochastic-rep`, `rem:one`,
and the exact volume calculation for `cor:volume`) of Zakhar Kabluchko, Joscha Prochno, and
Mathias Sonnleitner, "A probabilistic approach to Lorentz balls $\ell_{q,1}^n$"
(`arXiv:2303.04728`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Pointwise

namespace Papers.arxiv_2303_04728

/-! ### 1. Chamber Linear Equivalences and Extreme Points -/

private lemma filter_ge_eq_insert {n : ℕ} (k k' : Fin n) (hk : (k' : ℕ) = (k : ℕ) + 1) :
    Finset.univ.filter (fun j : Fin n ↦ k ≤ j) =
      insert k (Finset.univ.filter (fun j : Fin n ↦ k' ≤ j)) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.le_def, Fin.ext_iff]; omega

private lemma filter_ge_eq_singleton {n : ℕ} (k : Fin n) (hk : ¬(k : ℕ) + 1 < n) :
    Finset.univ.filter (fun j : Fin n ↦ k ≤ j) = {k} := by
  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.le_def, Fin.ext_iff]; omega

private lemma summing_left_inv (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    (WithLp.toLp 2 fun i : Fin n ↦ if h : (i : ℕ) + 1 < n then
      (∑ j : Fin n with i ≤ j, y j) - (∑ j : Fin n with ⟨(i : ℕ) + 1, h⟩ ≤ j, y j)
      else ∑ j : Fin n with i ≤ j, y j) = y := by
  ext i; simp only; split_ifs with h
  · rw [filter_ge_eq_insert i ⟨(i : ℕ) + 1, h⟩ rfl,
      Finset.sum_insert (by simp [Fin.le_def]), add_sub_cancel_right]
  · rw [filter_ge_eq_singleton i h, Finset.sum_singleton]

private lemma summing_right_inv (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin n with i ≤ j,
      if h : (j : ℕ) + 1 < n then x j - x ⟨(j : ℕ) + 1, h⟩ else x j) = x := by
  ext i; simp only
  have hdown : ∀ d : ℕ, ∀ k : Fin n, n - (k : ℕ) = d → (∑ j : Fin n with k ≤ j,
      if h : (j : ℕ) + 1 < n then x j - x ⟨(j : ℕ) + 1, h⟩ else x j) = x k := by
    intro d; induction d with | zero => intro k hk; omega | succ d ih =>
      intro k hk; by_cases hlt : (k : ℕ) + 1 < n
      · let k' : Fin n := ⟨(k : ℕ) + 1, hlt⟩
        rw [filter_ge_eq_insert k k' rfl, Finset.sum_insert (by simp [Fin.le_def, k']),
          dite_eq_left hlt, ih k' (by simp [k']; omega)]; ring
      · rw [filter_ge_eq_singleton k hlt, Finset.sum_singleton, dite_eq_right hlt]
  exact hdown (n - (i : ℕ)) i rfl

/-- Upper-triangular tail-sum linear equivalence on $\mathbb{R}^n$:
$y \mapsto (\sum_{j=i}^n y_j)_{i=1}^n$. -/
@[expose] def summingLinearEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun y := WithLp.toLp 2 fun i : Fin n ↦ ∑ j : Fin n with i ≤ j, y j
  map_add' _ _ := by ext i; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [Finset.mul_sum]
  invFun x := WithLp.toLp 2 fun i : Fin n ↦
    if h : (i : ℕ) + 1 < n then x i - x ⟨(i : ℕ) + 1, h⟩ else x i
  left_inv y := by
    ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (summing_left_inv n y)
  right_inv x := by
    ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) (summing_right_inv n x)

@[simp] theorem summingLinearEquiv_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    summingLinearEquiv n y i = ∑ j : Fin n with i ≤ j, y j := rfl

@[simp] theorem summingLinearEquiv_symm_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (summingLinearEquiv n).symm x i =
      if h : (i : ℕ) + 1 < n then x i - x ⟨(i : ℕ) + 1, h⟩ else x i := rfl

theorem det_summingLinearEquiv (n : ℕ) :
    LinearMap.det (summingLinearEquiv n).toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (summingLinearEquiv n).toLinearMap =
      Matrix.of fun i j : Fin n ↦ if i ≤ j then (1 : ℝ) else 0 := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    simp only [LinearEquiv.coe_coe, summingLinearEquiv_apply, Matrix.of_apply]
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
    · rw [ite_eq_right hij]; exact Finset.sum_eq_zero fun k hk ↦ by
        simp [show k ≠ j from fun h ↦ hij (h ▸ (Finset.mem_filter.mp hk).2)]
  rw [← LinearMap.det_toMatrix b, Matrix.det_of_isUpperTriangular fun i j hij ↦ by
    rw [hmat, Matrix.of_apply, ite_eq_right]; exact not_le.mpr hij]
  exact Finset.prod_eq_one fun i _ ↦ by simp [hmat]

theorem summingLinearEquiv_mem_weylChamber_iff (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    summingLinearEquiv n y ∈ weylChamber n ↔ ∀ i : Fin n, 0 ≤ y i := by
  constructor
  · intro hy i; rw [← congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      ((summingLinearEquiv n).symm_apply_apply y), summingLinearEquiv_symm_apply]
    split_ifs <;> [exact sub_nonneg.mpr (hy.1 (Fin.mk_le_mk.mpr (Nat.le_succ _))); exact hy.2 i]
  · intro hy; refine ⟨fun i k hik ↦ ?_, fun i ↦ ?_⟩
    · simp only [summingLinearEquiv_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hik.trans (Finset.mem_filter.mp hj).2⟩) (fun j _ _ ↦ hy j)
    · simp only [summingLinearEquiv_apply]; exact Finset.sum_nonneg fun j _ ↦ hy j

theorem summingLinearEquiv_strictAnti_pos_iff (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    (StrictAnti (summingLinearEquiv n y) ∧ ∀ i : Fin n, 0 < summingLinearEquiv n y i) ↔
      ∀ i : Fin n, 0 < y i := by
  constructor
  · intro ⟨hanti, hpos⟩ i; rw [← congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      ((summingLinearEquiv n).symm_apply_apply y), summingLinearEquiv_symm_apply]
    split_ifs <;> [exact sub_pos.mpr (hanti (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))); exact hpos i]
  · intro hy; refine ⟨fun i k hik ↦ ?_, fun i ↦ ?_⟩
    · simp only [summingLinearEquiv_apply]
      exact Finset.sum_lt_sum_of_subset (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hik.le.trans (Finset.mem_filter.mp hj).2⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
        (by simp [hik.not_ge]) (hy i) (fun j _ _ ↦ (hy j).le)
    · simp only [summingLinearEquiv_apply]
      exact Finset.sum_pos (fun j _ ↦ hy j) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩

theorem lorentzNorm_one_summingLinearEquiv (q : ℝ≥0∞) {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i : Fin n, 0 ≤ y i) :
    lorentzNorm q 1 (summingLinearEquiv n y) = ∑ j : Fin n, kappa q ((j : ℕ) + 1) * y j := by
  rw [lorentzNorm_one]; simp_rw [nonIncreasingAbsRearr_eq_of_mem_weylChamber
    ((summingLinearEquiv_mem_weylChamber_iff n y).mpr hy), summingLinearEquiv_apply]
  rw [show (∑ i : Fin n, ((i : ℕ) + 1 : ℝ) ^ (invExp q - 1) * ∑ j : Fin n with i ≤ j, y j) =
      ∑ i : Fin n, ∑ j : Fin n, (if i ≤ j then ((i : ℕ) + 1 : ℝ) ^ (invExp q - 1) * y j else 0)
      from Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.sum_filter],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (∑ i : Fin n, if i ≤ j then ((i : ℕ) + 1 : ℝ) ^ (invExp q - 1) * y j else 0) =
      (∑ i : Fin n with i ≤ j, ((i : ℕ) + 1 : ℝ) ^ (invExp q - 1)) * y j by
    rw [Finset.sum_mul, Finset.sum_filter]]
  congr 1; rw [kappa_eq_sum_range]; exact Finset.sum_bij (fun (i : Fin n) _ ↦ (i : ℕ))
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
    (fun (i₁ : Fin n) _ (i₂ : Fin n) _ (h : (i₁ : ℕ) = (i₂ : ℕ)) ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) j.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩)
    (fun i _ ↦ by norm_cast)

/-- Diagonal scaling equivalence multiplying coordinate $j$ by $\kappa_q(j+1)^{-1}$. -/
@[expose] def kappaLinearEquiv (q : ℝ≥0∞) (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 fun j : Fin n ↦ (kappa q ((j : ℕ) + 1))⁻¹ * z j
  map_add' _ _ := by ext j; simp [mul_add]
  map_smul' _ _ := by ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun y := WithLp.toLp 2 fun j : Fin n ↦ kappa q ((j : ℕ) + 1) * y j
  left_inv _ := by ext j; simp [(kappa_pos q (Nat.succ_pos _)).ne']
  right_inv _ := by ext j; simp [(kappa_pos q (Nat.succ_pos _)).ne']

@[simp] theorem kappaLinearEquiv_apply (q : ℝ≥0∞) (n : ℕ) (z : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : kappaLinearEquiv q n z j = (kappa q ((j : ℕ) + 1))⁻¹ * z j := rfl

@[simp] theorem kappaLinearEquiv_symm_apply (q : ℝ≥0∞) (n : ℕ) (y : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : (kappaLinearEquiv q n).symm y j = kappa q ((j : ℕ) + 1) * y j := rfl

private lemma prod_fin_kappa_inv (q : ℝ≥0∞) (n : ℕ) :
    ∏ j : Fin n, (kappa q ((j : ℕ) + 1))⁻¹ = ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹ :=
  Finset.prod_bij (fun j _ ↦ (j : ℕ) + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun i hi ↦ have := Finset.mem_Icc.mp hi
      ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩) (fun _ _ ↦ rfl)

theorem det_kappaLinearEquiv (q : ℝ≥0∞) (n : ℕ) :
    LinearMap.det (kappaLinearEquiv q n).toLinearMap = ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹ := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (kappaLinearEquiv q n).toLinearMap =
      Matrix.diagonal fun j : Fin n ↦ (kappa q ((j : ℕ) + 1))⁻¹ := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    simp only [LinearEquiv.coe_coe, kappaLinearEquiv_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> [subst hij; skip] <;> [simp; simp [hij]]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, prod_fin_kappa_inv]

/-- The linear equivalence $M : \mathbb{R}^n \xrightarrow{\sim} \mathbb{R}^n$ with
$(Mz)_i = \sum_{j=i}^n \kappa_q(j)^{-1} z_j$, mapping the unit sub-simplex onto
$\mathbb{B}_{q,1}^n \cap W$. -/
def lorentzChamberEquiv (q : ℝ≥0∞) (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (kappaLinearEquiv q n).trans (summingLinearEquiv n)

@[simp] theorem lorentzChamberEquiv_apply (q : ℝ≥0∞) (n : ℕ) (z : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : lorentzChamberEquiv q n z i =
      ∑ j : Fin n with i ≤ j, (kappa q ((j : ℕ) + 1))⁻¹ * z j := by simp [lorentzChamberEquiv]

theorem det_lorentzChamberEquiv (q : ℝ≥0∞) (n : ℕ) :
    LinearMap.det (lorentzChamberEquiv q n).toLinearMap = ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹ := by
  change LinearMap.det ((summingLinearEquiv n).toLinearMap.comp
    (kappaLinearEquiv q n).toLinearMap) = _
  rw [LinearMap.det_comp, det_summingLinearEquiv, det_kappaLinearEquiv, one_mul]

theorem det_lorentzChamberEquiv_pos (q : ℝ≥0∞) (n : ℕ) :
    0 < LinearMap.det (lorentzChamberEquiv q n).toLinearMap := by
  rw [det_lorentzChamberEquiv]
  exact Finset.prod_pos fun i hi ↦ inv_pos.mpr (kappa_pos q (Finset.mem_Icc.mp hi).1)

/-- The unit sub-simplex $\{z \in \mathbb{R}^n : z_i \ge 0,\; \sum_{i=1}^n z_i \le 1\}$. -/
def unitSubSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1}

theorem mem_unitSubSimplex_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ unitSubSimplex n ↔ (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1 := Iff.rfl

theorem convex_unitSubSimplex (n : ℕ) : Convex ℝ (unitSubSimplex n) := by
  intro x hx y hy a b ha hb _
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [hx.2, hy.2]

theorem isClosed_unitSubSimplex (n : ℕ) : IsClosed (unitSubSimplex n) := by
  rw [show unitSubSimplex n = (⋂ i : Fin n, {z | 0 ≤ z i}) ∩ {z | ∑ i, z i ≤ 1} by
    ext z; simp [mem_unitSubSimplex_iff]]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const
    (EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous).inter (isClosed_le (continuous_finsetSum _
    fun i _ ↦ (EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous) continuous_const)

theorem measurableSet_unitSubSimplex (n : ℕ) : MeasurableSet (unitSubSimplex n) :=
  (isClosed_unitSubSimplex n).measurableSet

/-- The open interior of the unit sub-simplex,
$\{z \in \mathbb{R}^n : z_i > 0,\; \sum z_i < 1\}$. -/
def unitSubSimplexOpen (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | (∀ i, 0 < z i) ∧ ∑ i, z i < 1}

theorem mem_unitSubSimplexOpen_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ unitSubSimplexOpen n ↔ (∀ i, 0 < z i) ∧ ∑ i, z i < 1 := Iff.rfl

theorem isOpen_unitSubSimplexOpen (n : ℕ) : IsOpen (unitSubSimplexOpen n) := by
  rw [show unitSubSimplexOpen n = (⋂ i : Fin n, {z | 0 < z i}) ∩ {z | ∑ i, z i < 1} by
    ext z; simp [mem_unitSubSimplexOpen_iff]]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
    (EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous).inter (isOpen_lt (continuous_finsetSum _
    fun i _ ↦ (EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous) continuous_const)

theorem measurableSet_unitSubSimplexOpen (n : ℕ) : MeasurableSet (unitSubSimplexOpen n) :=
  (isOpen_unitSubSimplexOpen n).measurableSet

theorem lorentzChamberEquiv_mem_inter_iff (q : ℝ≥0∞) (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    lorentzChamberEquiv q n z ∈ lorentzUnitBall q 1 n ∩ weylChamber n ↔ z ∈ unitSubSimplex n := by
  have h1 : summingLinearEquiv n (kappaLinearEquiv q n z) ∈ weylChamber n ↔
      ∀ i : Fin n, 0 ≤ z i := by
    rw [summingLinearEquiv_mem_weylChamber_iff]; exact forall_congr' fun i ↦ by
      simp only [kappaLinearEquiv_apply]
      exact mul_nonneg_iff_of_pos_left (inv_pos.mpr (kappa_pos q (Nat.succ_pos _)))
  constructor
  · rintro ⟨hball, hw⟩; have hz_nn := h1.mp hw; refine ⟨hz_nn, ?_⟩
    rw [mem_lorentzUnitBall_iff, lorentzChamberEquiv, LinearEquiv.trans_apply,
      lorentzNorm_one_summingLinearEquiv q fun i ↦
        mul_nonneg (inv_pos.mpr (kappa_pos q (Nat.succ_pos _))).le (hz_nn i)] at hball
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
      simp [(kappa_pos q (Nat.succ_pos _)).ne'])) hball
  · intro hz; refine ⟨?_, h1.mpr hz.1⟩
    rw [mem_lorentzUnitBall_iff, lorentzChamberEquiv, LinearEquiv.trans_apply,
      lorentzNorm_one_summingLinearEquiv q fun i ↦
        mul_nonneg (inv_pos.mpr (kappa_pos q (Nat.succ_pos _))).le (hz.1 i)]
    exact (Finset.sum_congr rfl fun j _ ↦
      by simp [(kappa_pos q (Nat.succ_pos _)).ne']).trans_le hz.2

theorem lorentzChamberEquiv_image_unitSubSimplex (q : ℝ≥0∞) (n : ℕ) :
    lorentzChamberEquiv q n '' unitSubSimplex n = lorentzUnitBall q 1 n ∩ weylChamber n := by
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩; exact (lorentzChamberEquiv_mem_inter_iff q n z).mpr hz
  · intro hx; refine ⟨(lorentzChamberEquiv q n).symm x, ?_,
      (lorentzChamberEquiv q n).apply_symm_apply x⟩
    rwa [← lorentzChamberEquiv_mem_inter_iff q n, (lorentzChamberEquiv q n).apply_symm_apply]

/-- The $j$-th nonzero extreme vertex $M e_j$ of $\mathbb{B}_{q,1}^n \cap W$, whose first
$j + 1$ coordinates equal $\kappa_q(j + 1)^{-1}$ and remaining coordinates are $0$. -/
def lorentzExtremeVertex (q : ℝ≥0∞) {n : ℕ} (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  lorentzChamberEquiv q n (EuclideanSpace.single j (1 : ℝ))

@[simp] theorem lorentzExtremeVertex_apply (q : ℝ≥0∞) {n : ℕ} (j i : Fin n) :
    lorentzExtremeVertex q j i = if i ≤ j then (kappa q ((j : ℕ) + 1))⁻¹ else 0 := by
  rw [lorentzExtremeVertex, lorentzChamberEquiv_apply]; by_cases hij : i ≤ j
  · rw [ite_eq_left hij, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
  · rw [ite_eq_right hij]; exact Finset.sum_eq_zero fun k hk ↦ by
      simp [show k ≠ j from fun h ↦ hij (h ▸ (Finset.mem_filter.mp hk).2)]

theorem lorentzExtremeVertex_ne_zero (q : ℝ≥0∞) {n : ℕ} (j : Fin n) :
    lorentzExtremeVertex q j ≠ 0 := fun h ↦ by
  have hjj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) h
  simp only [lorentzExtremeVertex_apply, le_refl, ↓reduceIte, PiLp.zero_apply] at hjj
  exact (inv_pos.mpr (kappa_pos q (Nat.succ_pos _))).ne' hjj

theorem lorentzExtremeVertex_injective (q : ℝ≥0∞) (n : ℕ) :
    Function.Injective (lorentzExtremeVertex q (n := n)) := fun _ _ h ↦
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.injective (by
    simpa [lorentzExtremeVertex, EuclideanSpace.basisFun_apply] using
      (lorentzChamberEquiv q n).injective h)

private lemma unitSubSimplex_eq_convexHull_aux (n : ℕ) :
    unitSubSimplex n = convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin n))
        (Set.range fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ))) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_unitSubSimplex n))
  · intro z hz; let w₀ : ℝ := 1 - ∑ j : Fin n, z j
    have hcomb : z = w₀ • (0 : EuclideanSpace ℝ (Fin n)) +
        ∑ j : Fin n, z j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
        Finset.sum_apply, PiLp.zero_apply]
      rw [Finset.sum_eq_single i]; · simp
      · intro j _ hji; simp [hji.symm]
      · simp
    rw [hcomb, show w₀ • (0 : EuclideanSpace ℝ (Fin n)) +
        ∑ j : Fin n, z j • EuclideanSpace.single j (1 : ℝ) = ∑ k : Option (Fin n),
        (Option.elim k w₀ z) • (Option.elim k (0 : EuclideanSpace ℝ (Fin n))
          fun j ↦ EuclideanSpace.single j (1 : ℝ)) by rw [Fintype.sum_option]; rfl]
    refine (convex_convexHull ℝ _).sum_mem (fun k _ ↦ ?_) (by rw [Fintype.sum_option]; simp [w₀])
      fun k _ ↦ subset_convexHull ℝ _ ?_
    · cases k with | none => exact sub_nonneg.mpr hz.2 | some j => exact hz.1 j
    · cases k with
      | none => exact Set.mem_insert _ _ | some j => exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
  · rintro x (rfl | ⟨j, rfl⟩)
    · exact ⟨fun _ ↦ le_rfl, by simp⟩
    · exact ⟨fun i ↦ by by_cases hij : i = j <;> simp [PiLp.single_apply, hij],
        by simp [PiLp.single_apply]⟩

private lemma extremePoints_unitSubSimplex (n : ℕ) : (unitSubSimplex n).extremePoints ℝ =
    insert (0 : EuclideanSpace ℝ (Fin n))
      (Set.range fun j : Fin n ↦ EuclideanSpace.single j (1 : ℝ)) := by
  refine Set.Subset.antisymm
    (unitSubSimplex_eq_convexHull_aux n ▸ extremePoints_convexHull_subset) ?_
  rintro x (rfl | ⟨j, rfl⟩)
  · refine mem_extremePoints_iff_left.mpr ⟨⟨fun _ ↦ le_rfl, by simp⟩, ?_⟩
    rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, _, hx⟩; ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi
    change x₁ i = (0 : EuclideanSpace ℝ (Fin n)) i
    rw [show (0 : EuclideanSpace ℝ (Fin n)) i = 0 from rfl]; nlinarith [hx₁.1 i, hx₂.1 i]
  · refine mem_extremePoints_iff_left.mpr ⟨⟨fun i ↦ by by_cases hij : i = j <;>
        simp [PiLp.single_apply, hij], by simp [PiLp.single_apply]⟩, ?_⟩
    rintro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hx⟩
    have hsum1 : ∑ i : Fin n, x₁ i = 1 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ i, v i) hx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, PiLp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      nlinarith [hx₁.2, hx₂.2]
    ext i; by_cases hij : i = j
    · subst hij; rw [PiLp.single_apply, ite_eq_left rfl, ← hsum1]
      refine (Finset.sum_eq_single i (fun k _ hki ↦ ?_)
        (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).symm
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_eq_right hki] at hk; nlinarith [hx₁.1 k, hx₂.1 k]
    · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_eq_right hij] at hi
      rw [PiLp.single_apply, ite_eq_right hij]; nlinarith [hx₁.1 i, hx₂.1 i]

/-- **Extreme points of $\mathbb{B}_{q,1}^n \cap W$** (`lem:extreme`): for $q \in [0, \infty]$
(in particular $1 \le q \le \infty$), the extreme points of $\mathbb{B}_{q,1}^n \cap W$ are
precisely $0$ together with the vectors $M e_j$ ($j \in \mathrm{Fin}\ n$). -/
theorem extremePoints_lorentzUnitBall_inter_weylChamber (q : ℝ≥0∞) (n : ℕ) :
    (lorentzUnitBall q 1 n ∩ weylChamber n).extremePoints ℝ = insert (0 : EuclideanSpace ℝ (Fin n))
      (Set.range fun j : Fin n ↦ lorentzExtremeVertex q j) := by
  rw [← lorentzChamberEquiv_image_unitSubSimplex q n,
    ← image_extremePoints (lorentzChamberEquiv q n), extremePoints_unitSubSimplex n]
  ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_range]; constructor
  · rintro ⟨z, rfl | ⟨j, rfl⟩, rfl⟩ <;> [exact Or.inl (map_zero _); exact Or.inr ⟨j, rfl⟩]
  · rintro (rfl | ⟨j, rfl⟩) <;> [exact ⟨0, Or.inl rfl, map_zero _⟩;
      exact ⟨EuclideanSpace.single j 1, Or.inr ⟨j, rfl⟩, rfl⟩]

/-- $\mathbb{B}_{q,1}^n \cap W$ is the convex hull of its extreme points. -/
theorem lorentzUnitBall_inter_weylChamber_eq_convexHull {q : ℝ≥0∞} (hq : 1 ≤ q) (n : ℕ) :
    lorentzUnitBall q 1 n ∩ weylChamber n =
      convexHull ℝ ((lorentzUnitBall q 1 n ∩ weylChamber n).extremePoints ℝ) := by
  have _ : Convex ℝ (lorentzUnitBall q 1 n ∩ weylChamber n) :=
    (convex_lorentzUnitBall hq n).inter (convex_weylChamber n)
  rw [← lorentzChamberEquiv_image_unitSubSimplex q n,
    ← image_extremePoints (lorentzChamberEquiv q n), extremePoints_unitSubSimplex n]
  change (lorentzChamberEquiv q n).toLinearMap '' unitSubSimplex n = _
  rw [unitSubSimplex_eq_convexHull_aux n]
  exact (lorentzChamberEquiv q n).toLinearMap.image_convexHull _

/-! ### 2. Volume of $\mathbb{B}_{q,1}^n$ and Chamber Uniform Measures -/

/-- Projection onto the first $n$ coordinates from $\mathbb{R}^{n+1}$ to $\mathbb{R}^n$. -/
@[expose] def projFirst (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ WithLp.toLp 2 fun i : Fin n ↦ x i.castSucc

@[simp] theorem projFirst_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    projFirst n x i = x i.castSucc := rfl

@[fun_prop] theorem continuous_projFirst (n : ℕ) : Continuous (projFirst n) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj i.castSucc : _ →L[ℝ] ℝ).continuous)

@[fun_prop] theorem measurable_projFirst (n : ℕ) : Measurable (projFirst n) :=
  (continuous_projFirst n).measurable

private lemma volume_hyperplane_zero (n : ℕ) (i : Fin n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {x | x i = 0} = 0 := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := (EuclideanSpace.proj i : _ →L[ℝ] ℝ).toLinearMap
  exact Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ by
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    simp [L] at hmem

private lemma volume_hyperplane_sum_eq_one (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) {x | ∑ i, x i = 1} = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [show {x : EuclideanSpace ℝ (Fin 0) | ∑ i, x i = 1} = ∅ by ext x; simp, measure_empty]
  · let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      ∑ i : Fin n, (EuclideanSpace.proj i : _ →L[ℝ] ℝ).toLinearMap
    let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := AffineSubspace.mk' x₀ (LinearMap.ker L)
    have hS_eq : {x : EuclideanSpace ℝ (Fin n) | ∑ i, x i = 1} = (S : Set _) := by
      ext x; change ∑ i : Fin n, x i = 1 ↔ L (x - x₀) = 0
      simp only [map_sub, sub_eq_zero, LinearMap.sum_apply, L]
      have hx₀ : ∑ i : Fin n, x₀ i = 1 := by simp [x₀, PiLp.single_apply]
      change ∑ i : Fin n, x i = 1 ↔ ∑ i, x i = ∑ i, x₀ i; rw [hx₀, eq_comm]
    rw [hS_eq]; exact Measure.addHaar_affineSubspace volume S fun htop ↦ by
      have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈ (S : Set _) :=
        htop ▸ AffineSubspace.mem_top ℝ (EuclideanSpace ℝ (Fin n)) 0
      rw [← hS_eq] at hmem; simp at hmem

private lemma volume_unitSubSimplex_diff_open (n : ℕ) :
    volume (unitSubSimplex n \ unitSubSimplexOpen n) = 0 := by
  refine measure_mono_null (fun x ⟨hx, hno⟩ ↦ ?_) (measure_union_null
    (measure_iUnion_null (volume_hyperplane_zero n)) (volume_hyperplane_sum_eq_one n))
  by_cases hall : ∀ i, 0 < x i
  · exact Or.inr (le_antisymm hx.2 (le_of_not_gt fun hlt ↦ hno ⟨hall, hlt⟩))
  · push Not at hall; obtain ⟨i, hi⟩ := hall
    exact Or.inl (Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hx.1 i)⟩)

private lemma volume_restrict_congr_null {n : ℕ} (s t : Set (EuclideanSpace ℝ (Fin n)))
    {N : Set (EuclideanSpace ℝ (Fin n))} (hN : volume N = 0)
    (hst : ∀ x, (x ∈ s ↔ x ∈ t) ∨ x ∈ N) : volume.restrict s = volume.restrict t := by
  refine Measure.restrict_congr_set ?_; rw [Filter.EventuallyEqSet, ae_iff]
  exact measure_mono_null (fun x hx ↦ (hst x).resolve_left hx) hN

private lemma volume_restrict_unitSubSimplexOpen (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (unitSubSimplexOpen n) =
      volume.restrict (unitSubSimplex n) :=
  volume_restrict_congr_null (unitSubSimplexOpen n) (unitSubSimplex n)
    (volume_unitSubSimplex_diff_open n) fun x ↦ by
      by_cases h1 : x ∈ unitSubSimplexOpen n
      · exact Or.inl ⟨fun _ ↦ ⟨fun i ↦ (h1.1 i).le, h1.2.le⟩, fun _ ↦ h1⟩
      · by_cases h2 : x ∈ unitSubSimplex n
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨fun h ↦ False.elim (h1 h), fun h ↦ False.elim (h2 h)⟩

private lemma map_projFirst_dirichletMeasure_ones_aux (n : ℕ) :
    (TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ (1 : ℝ))).map (projFirst n) =
      (n.factorial : ℝ≥0∞) • volume.restrict (unitSubSimplexOpen n) := by
  classical
  let J := {i : Fin (n + 1) // i ≠ Fin.last n}; let e : Fin n ≃ J := finSuccAboveEquiv (Fin.last n)
  let r : (J → ℝ) ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) e).symm
  let Φ : (J → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := r.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ))
  have hr (z : J → ℝ) (i : Fin n) : r z i = z ⟨i.castSucc, Fin.castSucc_ne_last i⟩ :=
    (Equiv.piCongrLeft_symm_apply _ e z i).trans
      (congrArg z (TauCeti.finSuccAboveEquiv_last_apply n i))
  have hΦ_eq : projFirst n ∘ TauCeti.Probability.dirichletChart (Fin.last n) = Φ := by
    funext z; ext i; simp [projFirst_apply, Φ, hr]
  have hmp_Φ : MeasurePreserving Φ volume volume := (PiLp.volume_preserving_toLp (Fin n)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : J ↦ ℝ) e).symm
  have hpre : Φ ⁻¹' unitSubSimplexOpen n =
      TauCeti.Probability.dirichletChartRegion (Fin.last n) := by
    ext z; simp only [Set.mem_preimage, mem_unitSubSimplexOpen_iff]
    have hsum : ∑ i : Fin n, Φ z i = ∑ j : J, z j := by
      simp only [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp, hr]
      exact TauCeti.sum_finSuccAboveEquiv_last n fun j ↦ z j
    have hpos : (∀ i : Fin n, 0 < Φ z i) ↔ ∀ j : J, 0 < z j := by
      simp only [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp, hr]
      refine ⟨fun h j ↦ ?_, fun h i ↦ h _⟩; have h' := h (e.symm j)
      rwa [show (⟨(e.symm j).castSucc, Fin.castSucc_ne_last _⟩ : J) = j by
        rw [← TauCeti.finSuccAboveEquiv_last_apply n (e.symm j)]; exact e.apply_symm_apply j] at h'
    rw [hpos, hsum, TauCeti.Probability.mem_dirichletChartRegion_iff]
  have hpdf : TauCeti.Probability.dirichletChartPDF (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (Fin.last n) =
      (TauCeti.Probability.dirichletChartRegion (Fin.last n)).indicator
        fun _ ↦ (n.factorial : ℝ≥0∞) := by
    ext z; by_cases hz : z ∈ TauCeti.Probability.dirichletChartRegion (Fin.last n) <;>
      simp [hz, Real.Gamma_nat_eq_factorial]
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF
      (fun _ ↦ zero_lt_one) (Fin.last n),
    Measure.map_map (measurable_projFirst n) TauCeti.Probability.measurable_dirichletChart,
    hΦ_eq, hpdf, withDensity_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion _),
    withDensity_const, Measure.map_smul _ Φ.measurable.aemeasurable, ← hpre,
    ← Measure.restrict_map Φ.measurable (measurableSet_unitSubSimplexOpen n), hmp_Φ.map_eq]

theorem volume_unitSubSimplex (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (unitSubSimplex n) = (n.factorial : ℝ≥0∞)⁻¹ := by
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ (1 : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one
  have hprob : ((TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ (1 : ℝ))).map
      (projFirst n)) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_projFirst n) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  rw [map_projFirst_dirichletMeasure_ones_aux n, volume_restrict_unitSubSimplexOpen n,
    _root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, mul_comm] at hprob
  exact ENNReal.eq_inv_of_mul_eq_one_left hprob

theorem map_projFirst_dirichletMeasure_ones (n : ℕ) :
    (TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ (1 : ℝ))).map (projFirst n) =
      Convex.uniformBodyMeasure (unitSubSimplex n) := by
  rw [map_projFirst_dirichletMeasure_ones_aux n, volume_restrict_unitSubSimplexOpen n,
    Convex.uniformBodyMeasure_def, volume_unitSubSimplex n, inv_inv]

theorem uniformBodyMeasure_map_linearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hKm : MeasurableSet K) :
    (Convex.uniformBodyMeasure K).map T = Convex.uniformBodyMeasure (T '' K) := by
  have hdet_ne : LinearMap.det T.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' T).ne_zero
  have hdet_pos : 0 < |LinearMap.det T.toLinearMap| := abs_pos.mpr hdet_ne
  have hTc : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have hTKm : MeasurableSet (T '' K) :=
    T.image_eq_preimage_symm K ▸ T.symm.toLinearMap.continuous_of_finiteDimensional.measurable hKm
  have hrest : (volume.restrict K).map T =
      ENNReal.ofReal |(LinearMap.det T.toLinearMap)⁻¹| • volume.restrict (T '' K) := by
    conv_lhs => rw [← Set.preimage_image_eq K T.injective,
      ← Measure.restrict_map hTc.measurable hTKm]
    change (volume.map T.toLinearMap).restrict (T '' K) = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, Measure.restrict_smul]
  have hvol : volume (T '' K) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume K :=
    Measure.addHaar_image_linearMap volume T.toLinearMap K
  rw [Convex.uniformBodyMeasure_def, Convex.uniformBodyMeasure_def,
    Measure.map_smul _ hTc.measurable.aemeasurable, hrest, smul_smul, hvol,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hdet_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
    abs_inv, ENNReal.ofReal_inv_of_pos hdet_pos, mul_comm ((volume K)⁻¹)]

theorem volume_lorentzUnitBall_inter_weylChamber (q : ℝ≥0∞) (n : ℕ) :
    volume (lorentzUnitBall q 1 n ∩ weylChamber n) =
      ENNReal.ofReal (∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹) * (n.factorial : ℝ≥0∞)⁻¹ := by
  rw [← lorentzChamberEquiv_image_unitSubSimplex q n]
  change volume ((lorentzChamberEquiv q n).toLinearMap '' unitSubSimplex n) = _
  rw [Measure.addHaar_image_linearMap volume (lorentzChamberEquiv q n).toLinearMap,
    abs_of_pos (det_lorentzChamberEquiv_pos q n), det_lorentzChamberEquiv, volume_unitSubSimplex]

private lemma volume_lorentzUnitBall_inter_weylChamber_pos_lt_top (q : ℝ≥0∞) (n : ℕ) :
    volume (lorentzUnitBall q 1 n ∩ weylChamber n) ≠ 0 ∧
      volume (lorentzUnitBall q 1 n ∩ weylChamber n) ≠ ⊤ := by
  rw [volume_lorentzUnitBall_inter_weylChamber q n]
  exact ⟨mul_ne_zero (ENNReal.ofReal_pos.mpr (Finset.prod_pos fun i hi ↦ inv_pos.mpr
    (kappa_pos q (Finset.mem_Icc.mp hi).1))).ne'
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'))⟩

private def symmTransform {n : ℕ} (b : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (permVec σ).trans (signVecMul (fun i ↦ if b i then 1 else -1) (fun i ↦ by cases b i <;> simp))

@[simp] private lemma symmTransform_apply {n : ℕ} (b : Fin n → Bool) (σ : Equiv.Perm (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    symmTransform b σ w i = (if b i then (1 : ℝ) else -1) * w (σ i) := by simp [symmTransform]

private def weylChamberStrict (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w | StrictAnti w ∧ ∀ i : Fin n, 0 < w i}

private lemma measurableSet_weylChamberStrict (n : ℕ) : MeasurableSet (weylChamberStrict n) := by
  rw [show weylChamberStrict n =
      (⋂ i : Fin n, ⋂ j : Fin n, if i < j then {w | w j < w i} else Set.univ) ∩
        (⋂ i : Fin n, {w | 0 < w i}) by
    ext w; simp only [weylChamberStrict, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun ⟨ha, hp⟩ ↦ ⟨fun i j ↦ by split_ifs with hij <;> [exact ha hij; exact Set.mem_univ _],
      hp⟩, fun ⟨ha, hp⟩ ↦ ⟨fun i j hij ↦ by simpa [hij] using ha i j, hp⟩⟩]
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
    (MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const (EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous.measurable)
  split_ifs <;> [exact measurableSet_lt (EuclideanSpace.proj j : _ →L[ℝ] ℝ).continuous.measurable
    (EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous.measurable; exact MeasurableSet.univ]

private def hyperplaneNullSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (⋃ i : Fin n, {x | x i = 0}) ∪
    (⋃ i : Fin n, ⋃ j : Fin n, if i ≠ j then {x | x i = x j} ∪ {x | x i = -x j} else ∅)

private lemma volume_hyperplaneNullSet (n : ℕ) : volume (hyperplaneNullSet n) = 0 := by
  rw [hyperplaneNullSet, measure_union_null_iff]
  refine ⟨measure_iUnion_null (volume_hyperplane_zero n),
    measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_⟩
  split_ifs with hij
  · rw [measure_union_null_iff]; refine ⟨?_, ?_⟩
    · let L₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := (EuclideanSpace.proj i : _ →L[ℝ]
        ℝ).toLinearMap - (EuclideanSpace.proj j : _ →L[ℝ] ℝ).toLinearMap
      rw [show {x : EuclideanSpace ℝ (Fin n) | x i = x j} = (LinearMap.ker L₁ : Set _) by
        ext x; simp [L₁, sub_eq_zero]]
      exact Measure.addHaar_submodule volume _ fun htop ↦ by
        have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker L₁ := htop ▸ Submodule.mem_top
        simp [L₁, hij.symm] at hmem
    · let L₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := (EuclideanSpace.proj i : _ →L[ℝ]
        ℝ).toLinearMap + (EuclideanSpace.proj j : _ →L[ℝ] ℝ).toLinearMap
      rw [show {x : EuclideanSpace ℝ (Fin n) | x i = -x j} = (LinearMap.ker L₂ : Set _) by
        ext x; simp [L₂, eq_neg_iff_add_eq_zero]]
      exact Measure.addHaar_submodule volume _ fun htop ↦ by
        have hmem : EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.ker L₂ := htop ▸ Submodule.mem_top
        simp [L₂, hij.symm] at hmem
  · simp

private lemma weylChamber_sdiff_strict_subset (n : ℕ) :
    weylChamber n \ weylChamberStrict n ⊆ hyperplaneNullSet n := by
  intro w ⟨hw, hns⟩; by_cases hpos : ∀ i : Fin n, 0 < w i
  · obtain ⟨i, j, hwij, hij⟩ := Function.not_injective_iff.mp fun hinj ↦
      hns ⟨hw.1.strictAnti_of_injective hinj, hpos⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩)
    rw [ite_eq_left hij]; exact Or.inl hwij
  · push Not at hpos; obtain ⟨i, hi⟩ := hpos
    exact Or.inl (Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hw.2 i)⟩)

private lemma strictChamberPiece_pairwise_disjoint (q : ℝ≥0∞) (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun p : (Fin n → Bool) × Equiv.Perm (Fin n) ↦
      symmTransform p.1 p.2 '' (lorentzUnitBall q 1 n ∩ weylChamberStrict n)) := by
  rintro ⟨b₁, σ₁⟩ ⟨b₂, σ₂⟩ hne; rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨w₁, hw₁, hx₁⟩ ⟨w₂, hw₂, hx₂⟩
  have heq : symmTransform b₁ σ₁ w₁ = symmTransform b₂ σ₂ w₂ := hx₁.trans hx₂.symm
  have habs : ∀ i : Fin n, w₁ (σ₁ i) = w₂ (σ₂ i) := fun i ↦ by
    have hci := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ |v i|) heq
    simp only [symmTransform_apply, abs_mul] at hci
    have hs₁ : |(if b₁ i then (1 : ℝ) else -1)| = 1 := by cases b₁ i <;> simp
    have hs₂ : |(if b₂ i then (1 : ℝ) else -1)| = 1 := by cases b₂ i <;> simp
    rwa [hs₁, hs₂, one_mul, one_mul, abs_of_pos (hw₁.2.2 _), abs_of_pos (hw₂.2.2 _)] at hci
  have hb : b₁ = b₂ := funext fun i ↦ by
    have hci := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) heq
    simp only [symmTransform_apply, ← habs i] at hci; have hw₁pos := hw₁.2.2 (σ₁ i)
    cases hb₁ : b₁ i <;> cases hb₂ : b₂ i
    · rfl
    · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] at hci; linarith
    · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] at hci; linarith
    · rfl
  have hcomp : (fun i : Fin n ↦ w₁ (Fin.rev i)) = (fun i : Fin n ↦ w₂ (Fin.rev i)) ∘
      ⇑(Fin.revPerm.trans ((σ₁.symm.trans σ₂).trans Fin.revPerm)) := by
    funext i; simp only [Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
    rw [← habs (σ₁.symm (Fin.rev i)), Equiv.apply_symm_apply]
  have hm₁' : Monotone ((fun i : Fin n ↦ w₂ (Fin.rev i)) ∘
      ⇑(Fin.revPerm.trans ((σ₁.symm.trans σ₂).trans Fin.revPerm))) := by
    rw [← hcomp]; exact fun _ _ hij ↦ hw₁.2.1.antitone (Fin.rev_le_rev.mpr hij)
  have hm₂' : Monotone ((fun i : Fin n ↦ w₂ (Fin.rev i)) ∘ ⇑(1 : Equiv.Perm (Fin n))) :=
    fun _ _ hij ↦ hw₂.2.1.antitone (Fin.rev_le_rev.mpr hij)
  have hw_eq : w₁ = w₂ := by
    ext i; have hpt := congrFun (hcomp.trans (Tuple.unique_monotone hm₂' hm₁').symm) (Fin.rev i)
    simpa using hpt
  exact hne (Prod.ext hb (Equiv.ext fun i ↦ hw₁.2.1.injective (by simpa [hw_eq] using habs i)))

private lemma lorentzUnitBall_sdiff_iUnion_strict_subset (q : ℝ≥0∞) (n : ℕ) :
    lorentzUnitBall q 1 n \ (⋃ p : (Fin n → Bool) × Equiv.Perm (Fin n),
        symmTransform p.1 p.2 '' (lorentzUnitBall q 1 n ∩ weylChamberStrict n)) ⊆
      hyperplaneNullSet n := by
  intro x ⟨hx, hxnot⟩; let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (nonIncreasingAbsRearr x)
  have hw_chamber : w ∈ weylChamber n :=
    ⟨nonIncreasingAbsRearr_antitone x, nonIncreasingAbsRearr_nonneg x⟩
  have hw_ball : w ∈ lorentzUnitBall q 1 n := by
    rw [mem_lorentzUnitBall_iff, lorentzNorm_one] at hx ⊢
    simpa [w, nonIncreasingAbsRearr_eq_of_mem_weylChamber hw_chamber] using hx
  let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort (fun j ↦ |x j|))
  have hw_eq : ∀ i : Fin n, |x (τ i)| = w i := fun i ↦ by
    simp [w, nonIncreasingAbsRearr_def, TauCeti.orderStatistic_def, τ]
  have hsym : symmTransform (fun i ↦ decide (0 ≤ x i)) τ.symm w = x := by
    ext i; simp only [symmTransform_apply, ← hw_eq (τ.symm i), Equiv.apply_symm_apply]
    by_cases hxi : 0 ≤ x i <;>
      [simp [hxi, abs_of_nonneg hxi]; simp [hxi, abs_of_neg (lt_of_not_ge hxi)]]
  rcases weylChamber_sdiff_strict_subset n ⟨hw_chamber, fun hws ↦
      hxnot (Set.mem_iUnion.mpr ⟨(_, τ.symm), ⟨w, ⟨hw_ball, hws⟩, hsym⟩⟩)⟩ with h0 | hij
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h0
    simp only [Set.mem_ofPred_eq, ← hw_eq i, abs_eq_zero] at hi
    exact Or.inl (Set.mem_iUnion.mpr ⟨τ i, hi⟩)
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hij; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
    split_ifs at hj with hne
    · rcases hj with heq | heq
      · simp only [Set.mem_ofPred_eq, ← hw_eq, abs_eq_abs] at heq
        refine Or.inr (Set.mem_iUnion.mpr ⟨τ i, Set.mem_iUnion.mpr ⟨τ j, ?_⟩⟩)
        rw [ite_eq_left (τ.injective.ne hne)]; exact heq
      · simp only [Set.mem_ofPred_eq] at heq
        have hw0 : w i = 0 := by linarith [hw_chamber.2 i, hw_chamber.2 j]
        rw [← hw_eq i, abs_eq_zero] at hw0; exact Or.inl (Set.mem_iUnion.mpr ⟨τ i, hw0⟩)
    · exact False.elim hj

private lemma restrict_lorentzUnitBall_eq_sum (q : ℝ≥0∞) (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (lorentzUnitBall q 1 n) =
      ∑ p : (Fin n → Bool) × Equiv.Perm (Fin n),
        (volume.restrict (lorentzUnitBall q 1 n ∩ weylChamber n)).map (symmTransform p.1 p.2) := by
  let KW := lorentzUnitBall q 1 n ∩ weylChamber n
  let KS := lorentzUnitBall q 1 n ∩ weylChamberStrict n
  let P (p : (Fin n → Bool) × Equiv.Perm (Fin n)) := symmTransform p.1 p.2 '' KS
  have hKS_m : MeasurableSet KS :=
    (measurableSet_lorentzUnitBall q 1 n).inter (measurableSet_weylChamberStrict n)
  have hP_m : ∀ p, MeasurableSet (P p) := fun p ↦ by
    rw [show P p = (symmTransform p.1 p.2).symm ⁻¹' KS from
      (symmTransform p.1 p.2).toLinearEquiv.image_eq_preimage_symm KS]
    exact (symmTransform p.1 p.2).symm.continuous.measurable hKS_m
  have hrest_KW : volume.restrict KW = volume.restrict KS :=
    volume_restrict_congr_null KW KS (volume_hyperplaneNullSet n) fun x ↦ by
      by_cases h1 : x ∈ KS
      · exact Or.inl ⟨fun _ ↦ h1, fun _ ↦ ⟨h1.1, ⟨h1.2.1.antitone, fun i ↦ (h1.2.2 i).le⟩⟩⟩
      · by_cases h2 : x ∈ KW
        · exact Or.inr (weylChamber_sdiff_strict_subset n ⟨h2.2, fun h ↦ h1 ⟨h2.1, h⟩⟩)
        · exact Or.inl ⟨fun h ↦ False.elim (h2 h), fun h ↦ False.elim (h1 h)⟩
  have hmap_piece (p : (Fin n → Bool) × Equiv.Perm (Fin n)) :
      (volume.restrict KW).map (symmTransform p.1 p.2) = volume.restrict (P p) := by
    rw [hrest_KW]; conv_lhs => rw [← Set.preimage_image_eq KS (symmTransform p.1 p.2).injective,
      ← Measure.restrict_map (symmTransform p.1 p.2).continuous.measurable (hP_m p)]
    rw [(symmTransform p.1 p.2).measurePreserving.map_eq]
  have hrest_union : volume.restrict (lorentzUnitBall q 1 n) = volume.restrict (⋃ p, P p) :=
    volume_restrict_congr_null (lorentzUnitBall q 1 n) (⋃ p, P p) (volume_hyperplaneNullSet n)
      fun x ↦ by
        by_cases h1 : x ∈ ⋃ p, P p
        · obtain ⟨p, w, hw, rfl⟩ := Set.mem_iUnion.mp h1; refine Or.inl ⟨fun _ ↦ h1, fun _ ↦ ?_⟩
          rw [mem_lorentzUnitBall_iff]; simp only [symmTransform, LinearIsometryEquiv.trans_apply,
            lorentzNorm_signVecMul, lorentzNorm_permVec]; exact hw.1
        · by_cases h2 : x ∈ lorentzUnitBall q 1 n
          · exact Or.inr (lorentzUnitBall_sdiff_iUnion_strict_subset q n ⟨h2, h1⟩)
          · exact Or.inl ⟨fun h ↦ False.elim (h2 h), fun h ↦ False.elim (h1 h)⟩
  rw [hrest_union, Measure.restrict_iUnion (strictChamberPiece_pairwise_disjoint q n) hP_m,
    Measure.sum_fintype]; exact Finset.sum_congr rfl fun p _ ↦ (hmap_piece p).symm

private lemma volume_lorentzUnitBall_eq_card_mul_inter (q : ℝ≥0∞) (n : ℕ) :
    volume (lorentzUnitBall q 1 n) =
      (2 ^ n * n.factorial : ℝ≥0∞) * volume (lorentzUnitBall q 1 n ∩ weylChamber n) := by
  have hvol := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦ μ Set.univ)
    (restrict_lorentzUnitBall_eq_sum q n)
  simp only [Measure.restrict_apply_univ, FunLike.coe_sum, Finset.sum_apply] at hvol
  simp_rw [show ∀ p : (Fin n → Bool) × Equiv.Perm (Fin n),
      ((volume.restrict (lorentzUnitBall q 1 n ∩ weylChamber n)).map (symmTransform p.1 p.2))
        Set.univ = volume (lorentzUnitBall q 1 n ∩ weylChamber n) from fun p ↦ by
    rw [Measure.map_apply (symmTransform p.1 p.2).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ],
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] at hvol; exact hvol

/-- **Exact volume of $\mathbb{B}_{q,1}^n$**: for $q \in [0, \infty]$ (in particular
$1 \le q \le \infty$) and $n \in \mathbb{N}$,
$\mathrm{vol}_n(\mathbb{B}_{q,1}^n) = 2^n \prod_{i=1}^n \kappa_q(i)^{-1}$. -/
theorem volume_lorentzUnitBall_eq_prod_kappa (q : ℝ≥0∞) (n : ℕ) :
    volume (lorentzUnitBall q 1 n) =
      ENNReal.ofReal ((2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹) := by
  rw [volume_lorentzUnitBall_eq_card_mul_inter q n, volume_lorentzUnitBall_inter_weylChamber]
  have hfac_ne : (n.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have h2 : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by simp
  calc (2 : ℝ≥0∞) ^ n * (n.factorial : ℝ≥0∞) *
        (ENNReal.ofReal (∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹) * (n.factorial : ℝ≥0∞)⁻¹)
      = (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹) *
          ((n.factorial : ℝ≥0∞) * (n.factorial : ℝ≥0∞)⁻¹) := by ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal (∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hfac_ne (ENNReal.natCast_ne_top _), mul_one, h2]
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹) :=
          (ENNReal.ofReal_mul (pow_nonneg zero_le_two _)).symm

/-- Real-valued form of `volume_lorentzUnitBall_eq_prod_kappa`. -/
theorem volume_real_lorentzUnitBall_eq_prod_kappa (q : ℝ≥0∞) (n : ℕ) :
    volume.real (lorentzUnitBall q 1 n) = (2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹ := by
  have hnn : 0 ≤ (2 : ℝ) ^ n * ∏ i ∈ Finset.Icc 1 n, (kappa q i)⁻¹ :=
    mul_nonneg (pow_nonneg zero_le_two _)
      (Finset.prod_nonneg fun i hi ↦ (inv_pos.mpr (kappa_pos q (Finset.mem_Icc.mp hi).1)).le)
  rw [Measure.real, volume_lorentzUnitBall_eq_prod_kappa q n, ENNReal.toReal_ofReal hnn]

/-! ### 3. Stochastic Representation (`thm:stochastic-rep`, `eq:stochastic-rep`) -/

/-- Deterministic chamber map sending $(E_0,\dots,E_n)$ to the ordered Lorentz vector
$\big(\frac{\sum_{j=i}^{n-1} \kappa_q(j+1)^{-1} E_j}{\sum_{k=0}^n E_k}\big)_{i=0}^{n-1}$. -/
def lorentzChamberRep (q : ℝ≥0∞) {n : ℕ} (E : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  lorentzChamberEquiv q n (projFirst n (TauCeti.Probability.dirichletNormalize E))

@[simp] theorem lorentzChamberRep_apply (q : ℝ≥0∞) {n : ℕ} (E : Fin (n + 1) → ℝ) (i : Fin n) :
    lorentzChamberRep q E i =
      (∑ j : Fin n with i ≤ j, (kappa q ((j : ℕ) + 1))⁻¹ * E j.castSucc) /
        ∑ k : Fin (n + 1), E k := by
  simp only [lorentzChamberRep, lorentzChamberEquiv_apply, projFirst_apply,
    TauCeti.Probability.dirichletNormalize_apply, Finset.sum_div, mul_div_assoc]

@[fun_prop] theorem measurable_lorentzChamberRep (q : ℝ≥0∞) (n : ℕ) :
    Measurable (lorentzChamberRep q (n := n)) :=
  (lorentzChamberEquiv q n).toLinearMap.continuous_of_finiteDimensional.measurable.comp
    ((measurable_projFirst n).comp TauCeti.Probability.measurable_dirichletNormalize)

theorem lorentzChamberRep_mem_weylChamber {q : ℝ≥0∞} {n : ℕ} {E : Fin (n + 1) → ℝ}
    (hE : ∀ k, 0 ≤ E k) : lorentzChamberRep q E ∈ weylChamber n := by
  rw [lorentzChamberRep, lorentzChamberEquiv, LinearEquiv.trans_apply,
    summingLinearEquiv_mem_weylChamber_iff]
  intro j; simp only [kappaLinearEquiv_apply, projFirst_apply,
    TauCeti.Probability.dirichletNormalize_apply]
  exact mul_nonneg (inv_pos.mpr (kappa_pos q (Nat.succ_pos _))).le
    (div_nonneg (hE _) (Finset.sum_nonneg fun k _ ↦ hE k))

private lemma pi_expMeasure_one_eq_pi_gammaMeasure (n : ℕ) : (Measure.pi fun _ : Fin n ↦
    expMeasure 1) = Measure.pi fun _ : Fin n ↦ ProbabilityTheory.gammaMeasure 1 1 := rfl

theorem hasLaw_lorentzChamberRep (q : ℝ≥0∞) (n : ℕ) : HasLaw (lorentzChamberRep q (n := n))
    (Convex.uniformBodyMeasure (lorentzUnitBall q 1 n ∩ weylChamber n))
    (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1) := by
  refine ⟨(measurable_lorentzChamberRep q n).aemeasurable, ?_⟩
  have h1 : (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).map
      TauCeti.Probability.dirichletNormalize =
      TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ 1) := by
    rw [pi_expMeasure_one_eq_pi_gammaMeasure]
    exact TauCeti.Probability.map_dirichletNormalize_pi_gammaMeasure
      (a := fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) zero_lt_one
  have hcT : Continuous (lorentzChamberEquiv q n) :=
    (lorentzChamberEquiv q n).toLinearMap.continuous_of_finiteDimensional
  calc (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).map (lorentzChamberRep q (n := n))
      = (((Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).map
          TauCeti.Probability.dirichletNormalize).map (projFirst n)).map
          (lorentzChamberEquiv q n) := by
        rw [Measure.map_map hcT.measurable (measurable_projFirst n), Measure.map_map
          (hcT.measurable.comp (measurable_projFirst n))
          TauCeti.Probability.measurable_dirichletNormalize]; rfl
    _ = Convex.uniformBodyMeasure (lorentzUnitBall q 1 n ∩ weylChamber n) := by
        rw [h1, map_projFirst_dirichletMeasure_ones, uniformBodyMeasure_map_linearEquiv _ _
          (measurableSet_unitSubSimplex n), lorentzChamberEquiv_image_unitSubSimplex]

/-- The stochastic representation vector in $\mathbb{R}^n$:
$\big(\varepsilon_i \frac{\sum_{j=\sigma(i)}^{n-1} \kappa_q(j+1)^{-1} E_j}
{\sum_{k=0}^n E_k}\big)_{i=0}^{n-1}$. -/
def stochasticRepVec (q : ℝ≥0∞) {n : ℕ} (E : Fin (n + 1) → ℝ) (ε : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ ε i * lorentzChamberRep q E (σ i)

@[simp] theorem stochasticRepVec_apply (q : ℝ≥0∞) {n : ℕ} (E : Fin (n + 1) → ℝ) (ε : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : stochasticRepVec q E ε σ i =
      ε i * ((∑ j : Fin n with σ i ≤ j, (kappa q ((j : ℕ) + 1))⁻¹ * E j.castSucc) /
        ∑ k : Fin (n + 1), E k) := by simp [stochasticRepVec]

private lemma measurable_prod_of_finite {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Finite β] [MeasurableSingletonClass β] {f : α × β → γ}
    (hf : ∀ b : β, Measurable fun a ↦ f (a, b)) : Measurable f := fun s hs ↦ by
  rw [show f ⁻¹' s = ⋃ b : β, ((fun a ↦ f (a, b)) ⁻¹' s) ×ˢ ({b} : Set β) by ext ⟨a, b⟩; simp]
  exact MeasurableSet.iUnion fun b ↦ (hf b hs).prod (measurableSet_singleton b)

private lemma measurable_symmRaw (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    Measurable fun z : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
      WithLp.toLp 2 fun i : Fin n ↦ z.2.1 i * z.1 (z.2.2 i) := by
  rw [show (fun z : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
        WithLp.toLp 2 fun i : Fin n ↦ z.2.1 i * z.1 (z.2.2 i)) =
      (fun z : (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) × Equiv.Perm (Fin n) ↦
        WithLp.toLp 2 fun i : Fin n ↦ z.1.2 i * z.1.1 (z.2 i)) ∘
        fun z ↦ ((z.1, z.2.1), z.2.2) from rfl]
  refine Measurable.comp (measurable_prod_of_finite fun σ ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ ((measurable_pi_apply i).comp measurable_snd).mul
        ((EuclideanSpace.proj (σ i) : _ →L[ℝ] ℝ).continuous.measurable.comp measurable_fst)))
    (by fun_prop)

@[fun_prop] theorem measurable_stochasticRepVec (q : ℝ≥0∞) (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    Measurable fun z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
      stochasticRepVec q z.1 z.2.1 z.2.2 :=
  (measurable_symmRaw n).comp ((measurable_lorentzChamberRep q n).prodMap measurable_id)

/-- Canonical product probability measure on $(E, \varepsilon, \sigma)$ where
$E_0,\dots,E_n$ are i.i.d. $\mathrm{Exp}(1)$, $\varepsilon$ is uniform on $\{-1,1\}^n$,
and $\sigma$ is uniform on $S_n$. -/
@[expose] def stochasticRepMeasure (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    Measure ((Fin (n + 1) → ℝ) × (Fin n → ℝ) × Equiv.Perm (Fin n)) :=
  (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).prod
    ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).prod
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))))

theorem stochasticRepMeasure_def (n : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] :
    stochasticRepMeasure n = (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).prod
      ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).prod
        (uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))) := rfl

scoped instance isProbabilityMeasure_stochasticRepMeasure (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] :
    IsProbabilityMeasure (stochasticRepMeasure n) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [stochasticRepMeasure_def]; infer_instance

private def boolToSign (b : Bool) : ℝ := if b then 1 else -1

private lemma uniformOn_univ_eq_smul_count (α : Type*) [Fintype α] [MeasurableSpace α] :
    (uniformOn (Set.univ : Set α)) = (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count := by
  ext s _; rw [uniformOn_univ, smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]

private lemma map_uniformOn_bool_boolToSign :
    (uniformOn (Set.univ : Set Bool)).map boolToSign = TauCeti.Probability.rademacherMeasure := by
  rw [TauCeti.Probability.rademacherMeasure_eq]; ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs, uniformOn_univ_eq_smul_count Bool,
    Fintype.card_bool, smul_apply, smul_eq_mul, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    ← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
    lintegral_count, tsum_fintype, Fintype.sum_bool]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (-1 : ℝ) ∈ s <;> simp [boolToSign, h1, h2]; ring

private lemma pi_rademacherMeasure_eq_map_uniformOn_bool (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      (uniformOn (Set.univ : Set (Fin n → Bool))).map (fun b i ↦ boolToSign (b i)) := by
  have hset : (Set.univ : Set (Fin n → Bool)) = Set.univ.pi fun _ ↦ (Set.univ : Set Bool) := by
    ext; simp
  rw [← map_uniformOn_bool_boolToSign, ← Measure.pi_map_pi fun _ ↦
    (measurable_of_countable boolToSign).aemeasurable, hset, uniformOn_pi]

private lemma map_symm_chamber_eq_lorentzUniformMeasure (q : ℝ≥0∞) (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    ((Convex.uniformBodyMeasure (lorentzUnitBall q 1 n ∩ weylChamber n)).prod
        ((Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).prod
          (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))))).map
      (fun z : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
        WithLp.toLp 2 fun i : Fin n ↦ z.2.1 i * z.1 (z.2.2 i)) = lorentzUniformMeasure q 1 n := by
  classical
  let KW := lorentzUnitBall q 1 n ∩ weylChamber n
  let μW := Convex.uniformBodyMeasure KW; let μB : Measure (Fin n → Bool) := uniformOn Set.univ
  let μP : Measure (Equiv.Perm (Fin n)) := uniformOn Set.univ
  obtain ⟨hvolW_pos, hvolW_top⟩ := volume_lorentzUnitBall_inter_weylChamber_pos_lt_top q n
  have _ : IsProbabilityMeasure μW :=
    Convex.isProbabilityMeasure_uniformBodyMeasure hvolW_pos hvolW_top
  have hBP : (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).prod μP =
      (μB.prod μP).map (Prod.map (fun b i ↦ boolToSign (b i)) id) := by
    rw [pi_rademacherMeasure_eq_map_uniformOn_bool n,
      ← Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id, Measure.map_id]
  have hWBP : μW.prod ((μB.prod μP).map (Prod.map (fun b i ↦ boolToSign (b i)) id)) =
      (μW.prod (μB.prod μP)).map (Prod.map id (Prod.map (fun b i ↦ boolToSign (b i)) id)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id]
  rw [hBP, hWBP, Measure.map_map (measurable_symmRaw n) (by fun_prop)]
  have hmeas_g : Measurable fun z : EuclideanSpace ℝ (Fin n) × (Fin n → Bool) × Equiv.Perm (Fin n) ↦
      symmTransform z.2.1 z.2.2 z.1 :=
    measurable_prod_of_finite fun p ↦ (symmTransform p.1 p.2).continuous.measurable
  rw [show ((fun z : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
        WithLp.toLp 2 fun i : Fin n ↦ z.2.1 i * z.1 (z.2.2 i)) ∘
        Prod.map id (Prod.map (fun b i ↦ boolToSign (b i)) id)) =
      fun z ↦ symmTransform z.2.1 z.2.2 z.1 by funext ⟨w, b, σ⟩; ext i; simp [boolToSign]]
  have hLHS : ((μW.prod (μB.prod μP)).map fun z ↦ symmTransform z.2.1 z.2.2 z.1) =
      ((2 ^ n * n.factorial : ℝ≥0∞)⁻¹) •
        ∑ p : (Fin n → Bool) × Equiv.Perm (Fin n), μW.map (symmTransform p.1 p.2) := by
    ext s hs; rw [Measure.map_apply hmeas_g hs, Measure.prod_apply (hmeas_g hs)]
    simp only [_root_.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
    have hprod_fin : ∀ w : EuclideanSpace ℝ (Fin n),
        (μB.prod μP) (Prod.mk w ⁻¹' ((fun z ↦ symmTransform z.2.1 z.2.2 z.1) ⁻¹' s)) =
          ((2 ^ n * n.factorial : ℝ≥0∞)⁻¹) * ∑ p : (Fin n → Bool) × Equiv.Perm (Fin n),
              (symmTransform p.1 p.2 ⁻¹' s).indicator 1 w := fun w ↦ by
      rw [Measure.prod_apply (DiscreteMeasurableSpace.forall_measurableSet _),
        show μB = (2 ^ n : ℝ≥0∞)⁻¹ • Measure.count by
          simpa using uniformOn_univ_eq_smul_count (Fin n → Bool),
        lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul,
        show μP = (n.factorial : ℝ≥0∞)⁻¹ • Measure.count by
          simpa [Fintype.card_perm] using uniformOn_univ_eq_smul_count (Equiv.Perm (Fin n))]
      simp_rw [smul_apply, smul_eq_mul,
        ← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
        lintegral_count, tsum_fintype, ← Finset.mul_sum]
      rw [← mul_assoc, show (2 ^ n : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)⁻¹ =
          (2 ^ n * n.factorial : ℝ≥0∞)⁻¹ by
        rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
          (Or.inr (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')), mul_comm],
        Fintype.sum_prod_type]
      refine congrArg _ (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_)
      by_cases hmem : symmTransform b σ w ∈ s <;> simp [hmem]
    have hm_ind : ∀ p : (Fin n → Bool) × Equiv.Perm (Fin n), Measurable fun w ↦
        (symmTransform p.1 p.2 ⁻¹' s).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) w :=
      fun p ↦ measurable_const.indicator ((symmTransform p.1 p.2).continuous.measurable hs)
    simp_rw [hprod_fin, lintegral_const_mul _ (Finset.measurable_sum _ fun p _ ↦ hm_ind p)]
    congr 1; rw [lintegral_finsetSum _ fun p _ ↦ hm_ind p]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Measure.map_apply (symmTransform p.1 p.2).continuous.measurable hs,
      ← lintegral_indicator_one ((symmTransform p.1 p.2).continuous.measurable hs)]
  rw [hLHS]; simp_rw [show ∀ p : (Fin n → Bool) × Equiv.Perm (Fin n),
      μW.map (symmTransform p.1 p.2) =
        (volume KW)⁻¹ • (volume.restrict KW).map (symmTransform p.1 p.2) from fun p ↦ by
    rw [show μW = (volume KW)⁻¹ • volume.restrict KW from Convex.uniformBodyMeasure_def KW,
      Measure.map_smul _ (symmTransform p.1 p.2).continuous.measurable.aemeasurable],
    ← Finset.smul_sum, smul_smul]
  rw [show ∑ p : (Fin n → Bool) × Equiv.Perm (Fin n),
      (volume.restrict KW).map (symmTransform p.1 p.2) = volume.restrict (lorentzUnitBall q 1 n)
      from (restrict_lorentzUnitBall_eq_sum q n).symm, mul_comm (2 ^ n * n.factorial : ℝ≥0∞)⁻¹,
    ← ENNReal.mul_inv (Or.inl hvolW_pos) (Or.inl hvolW_top), mul_comm (volume KW),
    ← volume_lorentzUnitBall_eq_card_mul_inter q n]; rfl

/-- **Stochastic representation of a uniform vector in $\mathbb{B}_{q,1}^n$**
(`thm:stochastic-rep`): for $q \in [0, \infty]$ ($1 \le q \le \infty$) and $n \in \mathbb{N}$,
$(\varepsilon_i \frac{\sum_{j=\sigma(i)}^{n-1} \kappa_q(j+1)^{-1} E_j}
{\sum_{k=0}^n E_k})_{i=0}^{n-1}$
is uniformly distributed on $\mathbb{B}_{q,1}^n$ under `stochasticRepMeasure n`. -/
theorem hasLaw_stochasticRep_lorentzUnitBall (q : ℝ≥0∞) (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    HasLaw (fun z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
        stochasticRepVec q z.1 z.2.1 z.2.2)
      (lorentzUniformMeasure q 1 n) (stochasticRepMeasure n) := by
  refine ⟨(measurable_stochasticRepVec q n).aemeasurable, ?_⟩
  rw [show (fun z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
        stochasticRepVec q z.1 z.2.1 z.2.2) =
      (fun z : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
        WithLp.toLp 2 fun i : Fin n ↦ z.2.1 i * z.1 (z.2.2 i)) ∘
        Prod.map (lorentzChamberRep q (n := n)) id from rfl,
    ← Measure.map_map (measurable_symmRaw n)
      ((measurable_lorentzChamberRep q n).prodMap measurable_id),
    stochasticRepMeasure_def, ← Measure.map_prod_map _ _ (measurable_lorentzChamberRep q n)
      measurable_id, Measure.map_id, (hasLaw_lorentzChamberRep q n).map_eq]
  exact map_symm_chamber_eq_lorentzUniformMeasure q n

/-- Arbitrary-probability-space form of `hasLaw_stochasticRep_lorentzUnitBall`. -/
theorem hasLaw_stochasticRep_lorentzUnitBall_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (q : ℝ≥0∞) (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    {E : Fin (n + 1) → Ω → ℝ} {ε : Fin n → Ω → ℝ} {σ : Ω → Equiv.Perm (Fin n)}
    (hE_ind : iIndepFun E P) (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hε_ind : iIndepFun ε P) (hε_law : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hσ_law : HasLaw σ (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) P)
    (h_E_rest : IndepFun (fun ω k ↦ E k ω) (fun ω ↦ (fun i ↦ ε i ω, σ ω)) P)
    (h_ε_σ : IndepFun (fun ω i ↦ ε i ω) σ P) :
    HasLaw (fun ω ↦ stochasticRepVec q (fun k ↦ E k ω) (fun i ↦ ε i ω) (σ ω))
      (lorentzUniformMeasure q 1 n) P := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : IsProbabilityMeasure P := (hE_law 0).isProbabilityMeasure
  exact (hasLaw_stochasticRep_lorentzUnitBall q n).fun_comp (h_E_rest.hasLaw_prod
    (hE_ind.hasLaw_pi hE_law) (h_ε_σ.hasLaw_prod (hε_ind.hasLaw_pi hε_law) hσ_law))

/-- Canonical product probability measure for a single coordinate of the stochastic
representation (`eq:stochastic-rep`), on $(E, \varepsilon_1, u_n)$. -/
@[expose] def coordRepMeasure (n : ℕ) : Measure ((Fin (n + 1) → ℝ) × ℝ × Fin n) :=
  (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).prod
    (TauCeti.Probability.rademacherMeasure.prod (uniformOn (Set.univ : Set (Fin n))))

theorem coordRepMeasure_def (n : ℕ) : coordRepMeasure n =
    (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).prod
      (TauCeti.Probability.rademacherMeasure.prod (uniformOn (Set.univ : Set (Fin n)))) := rfl

theorem isProbabilityMeasure_coordRepMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (coordRepMeasure n) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [coordRepMeasure_def]; infer_instance

private lemma map_eval_perm_uniformOn_univ {n : ℕ} (i : Fin n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map (fun σ ↦ σ i) =
      uniformOn (Set.univ : Set (Fin n)) := by
  let _ : MulAction (Equiv.Perm (Fin n)) (Fin n) := Equiv.Perm.applyMulAction (Fin n)
  have _ : MulAction.IsPretransitive (Equiv.Perm (Fin n)) (Fin n) :=
    ⟨fun a b ↦ ⟨Equiv.swap a b, Equiv.swap_apply_left a b⟩⟩
  exact TauCeti.Probability.map_smul_uniformOn_univ (G := Equiv.Perm (Fin n)) (α := Fin n) i

/-- **Coordinate marginal of $\widetilde{\mathbb{D}}_{q,1}^n$** (`eq:stochastic-rep`):
for $q \in [0, \infty)$, $n \ge 1$, and $i \in \mathrm{Fin}\ n$, the $i$-th coordinate of a
uniform vector in $\widetilde{\mathbb{D}}_{q,1}^n$ has the law of
$\varepsilon_1 \frac{\frac{1}{n} \sum_{j=u_n}^{n-1} \frac{n^{1/q}}{\kappa_q(j+1)} E_j}
{\frac{1}{n} \sum_{k=0}^n E_k}$. -/
theorem hasLaw_coord_normalizedLorentzBall {q : ℝ≥0∞} (hqt : q ≠ ⊤)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    HasLaw (fun z : (Fin (n + 1) → ℝ) × ℝ × Fin n ↦ z.2.1 * (((n : ℝ)⁻¹ *
          ∑ j : Fin n with z.2.2 ≤ j,
            ((n : ℝ) ^ invExp q / kappa q ((j : ℕ) + 1)) * z.1 j.castSucc) /
          ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), z.1 k)))
      ((normalizedLorentzUniformMeasure q 1 n).map (fun x ↦ x i)) (coordRepMeasure n) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := inferInstance
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hpi : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous.measurable
  have hcoord : (normalizedLorentzUniformMeasure q 1 n).map (fun x ↦ x i) =
      (stochasticRepMeasure n).map
        (fun z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
          normScale q n * stochasticRepVec q z.1 z.2.1 z.2.2 i) := by
    rw [normalizedLorentzUniformMeasure_eq_map_smul hn,
      ← (hasLaw_stochasticRep_lorentzUnitBall q n).map_eq,
      Measure.map_map hpi (continuous_const_smul _).measurable,
      Measure.map_map (hpi.comp (continuous_const_smul _).measurable)
        (measurable_stochasticRepVec q n)]; rfl
  let proj : (Fin (n + 1) → ℝ) × (Fin n → ℝ) × Equiv.Perm (Fin n) →
      (Fin (n + 1) → ℝ) × ℝ × Fin n := Prod.map id (Prod.map (fun ε ↦ ε i) (fun σ ↦ σ i))
  have hproj_meas : Measurable proj :=
    measurable_id.prodMap ((measurable_pi_apply i).prodMap (measurable_of_countable _))
  have hproj_map : (stochasticRepMeasure n).map proj = coordRepMeasure n := by
    rw [stochasticRepMeasure_def, coordRepMeasure_def, ← Measure.map_prod_map _ _ measurable_id
      ((measurable_pi_apply i).prodMap (measurable_of_countable _)), Measure.map_id,
      ← Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_of_countable _),
      (measurePreserving_eval _ i).map_eq, map_eval_perm_uniformOn_univ i]
  let g : ((Fin (n + 1) → ℝ) × ℝ) × Fin n → ℝ := fun z ↦ z.1.2 * (((n : ℝ)⁻¹ *
    ∑ j : Fin n with z.2 ≤ j, ((n : ℝ) ^ invExp q / kappa q ((j : ℕ) + 1)) * z.1.1 j.castSucc) /
    ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), z.1.1 k))
  let f : (Fin (n + 1) → ℝ) × ℝ × Fin n → ℝ := g ∘ fun z ↦ ((z.1, z.2.1), z.2.2)
  have hf_meas : Measurable f := (measurable_prod_of_finite fun u ↦ by
    change Measurable fun a : (Fin (n + 1) → ℝ) × ℝ ↦
      a.2 * (((n : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ u ≤ j),
        ((n : ℝ) ^ invExp q / kappa q ((j : ℕ) + 1)) * a.1 j.castSucc) /
        ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), a.1 k))
    exact measurable_snd.mul (Measurable.div
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j.castSucc).comp measurable_fst)))
      (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (measurable_pi_apply k).comp measurable_fst)))).comp (by fun_prop)
  have hf_comp : (fun z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
        normScale q n * stochasticRepVec q z.1 z.2.1 z.2.2 i) = f ∘ proj := by
    funext ⟨E, ε, σ⟩
    have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    simp only [Function.comp_apply, f, g, proj, Prod.map_apply, id_eq, stochasticRepVec_apply,
      normScale_of_ne_top hqt]; rw [mul_left_comm]; congr 1
    rw [mul_div_assoc', Finset.mul_sum, show (∑ j : Fin n with σ i ≤ j,
          (n : ℝ) ^ invExp q * ((kappa q ((j : ℕ) + 1))⁻¹ * E j.castSucc)) =
        ∑ j : Fin n with σ i ≤ j, ((n : ℝ) ^ invExp q / kappa q ((j : ℕ) + 1)) * E j.castSucc
        from Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_assoc]]
    exact (mul_div_mul_left _ _ hinv_ne).symm
  change HasLaw f ((normalizedLorentzUniformMeasure q 1 n).map (fun x ↦ x i)) (coordRepMeasure n)
  refine ⟨hf_meas.aemeasurable, ?_⟩
  rw [hcoord, hf_comp, ← Measure.map_map hf_meas hproj_meas, hproj_map]

/-- Arbitrary-probability-space form of `hasLaw_coord_normalizedLorentzBall`. -/
theorem hasLaw_coord_normalizedLorentzBall_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ≥0∞} (hqt : q ≠ ⊤) {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    {E : Fin (n + 1) → Ω → ℝ} {ε₁ : Ω → ℝ} {u : Ω → Fin n}
    (hE_ind : iIndepFun E P) (hE_law : ∀ k, HasLaw (E k) (expMeasure 1) P)
    (hε_law : HasLaw ε₁ TauCeti.Probability.rademacherMeasure P)
    (hu_law : HasLaw u (uniformOn (Set.univ : Set (Fin n))) P)
    (h_E_rest : IndepFun (fun ω k ↦ E k ω) (fun ω ↦ (ε₁ ω, u ω)) P) (h_ε_u : IndepFun ε₁ u P) :
    HasLaw (fun ω ↦ ε₁ ω * (((n : ℝ)⁻¹ * ∑ j : Fin n with u ω ≤ j,
          ((n : ℝ) ^ invExp q / kappa q ((j : ℕ) + 1)) * E j.castSucc ω) /
        ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k ω)))
      ((normalizedLorentzUniformMeasure q 1 n).map (fun x ↦ x i)) P := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : IsProbabilityMeasure P := hε_law.isProbabilityMeasure
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  exact (hasLaw_coord_normalizedLorentzBall hqt hn i).fun_comp
    (h_E_rest.hasLaw_prod (hE_ind.hasLaw_pi hE_law) (h_ε_u.hasLaw_prod hε_law hu_law))

/-- Joint law of the non-increasing rearrangement of $|\widetilde{X}^{(n)}|$ under
`normalizedLorentzUniformMeasure q 1 n` for all $q \in [0, \infty]$ and $n \ge 1$. -/
theorem hasLaw_nonIncreasingAbsRearr_normalizedLorentzBall (q : ℝ≥0∞)
    {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun (E : Fin (n + 1) → ℝ) (i : Fin n) ↦ ((n : ℝ)⁻¹ *
          ∑ j : Fin n with i ≤ j, (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc) /
        ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k))
      ((normalizedLorentzUniformMeasure q 1 n).map (fun x i ↦ nonIncreasingAbsRearr x i))
      (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := inferInstance
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  let g : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun E i ↦ ((n : ℝ)⁻¹ *
    ∑ j : Fin n with i ≤ j, (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc) /
    ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k)
  have hg_meas : Measurable g := measurable_pi_iff.mpr fun i ↦ Measurable.div
    (measurable_const.mul (Finset.measurable_sum _ fun (j : Fin n) _ ↦
      measurable_const.mul (measurable_pi_apply j.castSucc)))
    (measurable_const.mul (Finset.measurable_sum _ fun (k : Fin (n + 1)) _ ↦ measurable_pi_apply k))
  refine ⟨hg_meas.aemeasurable, ?_⟩
  have hg_eq : g = fun E i ↦ normScale q n * lorentzChamberRep q E i := by
    funext E i; dsimp only [g]; rw [lorentzChamberRep_apply, mul_div_mul_left _ _ hinv_ne]
    rw [show (∑ j : Fin n with i ≤ j, (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc) =
        normScale q n * ∑ j : Fin n with i ≤ j, (kappa q ((j : ℕ) + 1))⁻¹ * E j.castSucc by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [div_eq_mul_inv, mul_assoc]]
    exact (mul_div_assoc' _ _ _).symm
  have hrearr_meas : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      fun i : Fin n ↦ nonIncreasingAbsRearr x i :=
    measurable_pi_iff.mpr fun i ↦ (continuous_nonIncreasingAbsRearr i).measurable
  rw [normalizedLorentzUniformMeasure_eq_map_smul hn,
    Measure.map_map hrearr_meas (continuous_const_smul _).measurable,
    ← (hasLaw_stochasticRep_lorentzUnitBall q n).map_eq,
    Measure.map_map (hrearr_meas.comp (continuous_const_smul _).measurable)
      (measurable_stochasticRepVec q n)]
  have hae : (fun z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦ fun i : Fin n ↦
        nonIncreasingAbsRearr (normScale q n • stochasticRepVec q z.1 z.2.1 z.2.2) i)
      =ᵐ[stochasticRepMeasure n] (fun z ↦ g z.1) := by
    have hE_prod : ∀ᵐ z ∂stochasticRepMeasure n, ∀ k, 0 ≤ z.1 k :=
      (measurePreserving_fst (μ := Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1)
        (ν := (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure).prod
          (uniformOn Set.univ))).quasiMeasurePreserving.ae
        ((TauCeti.Probability.ae_pos_pi_gammaMeasure (fun _ : Fin (n + 1) ↦ (1 : ℝ))
          (fun _ ↦ 1)).mono fun _ hE k ↦ (hE k).le)
    have hε_prod : ∀ᵐ z ∂stochasticRepMeasure n, ∀ i, z.2.1 i = 1 ∨ z.2.1 i = -1 :=
      (((measurePreserving_fst (μ := Measure.pi fun _ : Fin n ↦
              TauCeti.Probability.rademacherMeasure)
            (ν := uniformOn (Set.univ : Set (Equiv.Perm (Fin n))))).comp
          (measurePreserving_snd (μ := Measure.pi fun _ : Fin (n + 1) ↦
            expMeasure 1))).quasiMeasurePreserving.ae (ae_all_iff.mpr fun i ↦
              (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)
                i).quasiMeasurePreserving.ae
                (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
                  (μ := TauCeti.Probability.rademacherMeasure) Measure.map_id)))
    filter_upwards [hE_prod, hε_prod] with z hzE hzε; ext i
    have hrep : stochasticRepVec q z.1 z.2.1 z.2.2 =
        signVecMul z.2.1 hzε (permVec z.2.2 (lorentzChamberRep q z.1)) := by ext j; simp
    rw [nonIncreasingAbsRearr_smul, abs_of_pos (normScale_pos hn), hrep,
      nonIncreasingAbsRearr_signVecMul, nonIncreasingAbsRearr_permVec,
      nonIncreasingAbsRearr_eq_of_mem_weylChamber (lorentzChamberRep_mem_weylChamber hzE), hg_eq]
  change Measure.map g (Measure.pi fun _ ↦ expMeasure 1) = Measure.map (fun z ↦ fun i ↦
    nonIncreasingAbsRearr (normScale q n • stochasticRepVec q z.1 z.2.1 z.2.2) i)
    (stochasticRepMeasure n)
  rw [Measure.map_congr hae, show (fun z : (Fin (n + 1) → ℝ) × (Fin n → ℝ) × Equiv.Perm (Fin n) ↦
      g z.1) = g ∘ Prod.fst from rfl, ← Measure.map_map hg_meas measurable_fst,
    stochasticRepMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Law of the $\ell_\infty$ norm $\|\widetilde{X}^{(n)}\|_\infty$ under
`normalizedLorentzUniformMeasure q 1 n` for all $q \in [0, \infty]$ and $n \ge 1$. -/
theorem hasLaw_lInfNorm_normalizedLorentzBall (q : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun E : Fin (n + 1) → ℝ ↦ ((n : ℝ)⁻¹ * ∑ j : Fin n,
        (normScale q n / kappa q ((j : ℕ) + 1)) * E j.castSucc) /
        ((n : ℝ)⁻¹ * ∑ k : Fin (n + 1), E k))
      ((normalizedLorentzUniformMeasure q 1 n).map lInfNorm)
      (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 := (HasLaw.mk (measurable_pi_apply (0 : Fin (m + 1))).aemeasurable rfl).comp
    (hasLaw_nonIncreasingAbsRearr_normalizedLorentzBall q hn)
  have hmap : ((normalizedLorentzUniformMeasure q 1 (m + 1)).map
        (fun x i ↦ nonIncreasingAbsRearr x i)).map (fun y ↦ y 0) =
      (normalizedLorentzUniformMeasure q 1 (m + 1)).map lInfNorm := by
    rw [Measure.map_map (measurable_pi_apply 0)
      (measurable_pi_iff.mpr fun i ↦ (continuous_nonIncreasingAbsRearr i).measurable)]
    exact congrArg (fun φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ ↦
      (normalizedLorentzUniformMeasure q 1 (m + 1)).map φ)
      (funext fun x ↦ (lInfNorm_eq_nonIncreasingAbsRearr_zero x).symm)
  rw [hmap] at h0; refine h0.congr (ae_of_all _ fun E ↦ ?_)
  simp only [Function.comp_apply, Fin.zero_le, Finset.filter_true]

/-! ### 4. Rényi Cumulative-Sum Representation of Exponential Order Statistics (`rem:one`) -/

/-- Non-increasing order statistics $(E_{(1)}, \dots, E_{(n)})$ of
$E : \mathrm{Fin}\ n \to \mathbb{R}$, indexed from largest ($i = 0$) to smallest ($i = n - 1$). -/
def expOrderStats {n : ℕ} (E : Fin n → ℝ) (i : Fin n) : ℝ := TauCeti.orderStatistic (Fin.rev i) E

/-- Rényi cumulative sum $\big(\sum_{j=i}^{n-1} E_j / (j + 1)\big)_{i=0}^{n-1}$. -/
def expCumSum {n : ℕ} (E : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n with i ≤ j, E j / ((j : ℕ) + 1 : ℝ)

@[fun_prop] theorem measurable_expOrderStats (n : ℕ) : Measurable (expOrderStats (n := n)) :=
  measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic (Fin.rev i)

@[fun_prop] theorem measurable_expCumSum (n : ℕ) : Measurable (expCumSum (n := n)) :=
  measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum (Finset.univ.filter (fun j : Fin n ↦ i ≤ j))
    fun j _ ↦ (measurable_pi_apply j).div_const _

private def cumSumLinearEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans
    ((lorentzChamberEquiv 1 n).trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)))

private lemma coe_cumSumLinearEquiv (n : ℕ) : ⇑(cumSumLinearEquiv n) = expCumSum (n := n) := by
  funext y i; change (lorentzChamberEquiv 1 n (WithLp.toLp 2 y)) i = expCumSum y i
  rw [lorentzChamberEquiv_apply]; simp only [expCumSum, div_eq_mul_inv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (kappa 1 ((j : ℕ) + 1))⁻¹ * y j = y j * ((j : ℝ) + 1)⁻¹
  rw [kappa_one_eq_natCast, Nat.cast_add, Nat.cast_one, mul_comm]

private lemma prod_Icc_eq_factorial (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, (i : ℝ) = (n.factorial : ℝ) := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma det_cumSumLinearEquiv (n : ℕ) :
    LinearMap.det (cumSumLinearEquiv n).toLinearMap = (n.factorial : ℝ)⁻¹ := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  change LinearMap.det (e.toLinearMap ∘ₗ (lorentzChamberEquiv 1 n).toLinearMap ∘ₗ
    e.symm.toLinearMap) = _
  rw [LinearMap.det_conj (lorentzChamberEquiv 1 n).toLinearMap e, det_lorentzChamberEquiv]
  simp_rw [kappa_one_eq_natCast]; rw [Finset.prod_inv_distrib, prod_Icc_eq_factorial]

private lemma sum_cumSumLinearEquiv (n : ℕ) (y : Fin n → ℝ) :
    ∑ i : Fin n, cumSumLinearEquiv n y i = ∑ j : Fin n, y j := by
  rw [coe_cumSumLinearEquiv, show ∑ i : Fin n, expCumSum y i =
      ∑ i : Fin n, ∑ j : Fin n, (if i ≤ j then y j / ((j : ℕ) + 1 : ℝ) else 0) from
    Finset.sum_congr rfl fun i _ ↦ by simp [expCumSum, Finset.sum_filter], Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (∑ i : Fin n, if i ≤ j then y j / ((j : ℕ) + 1 : ℝ) else 0) =
      ((Finset.Iic j).card : ℝ) * (y j / ((j : ℕ) + 1 : ℝ)) by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun i : Fin n ↦ i ≤ j) = Finset.Iic j by
      ext i; simp, Finset.sum_const, nsmul_eq_mul], Fin.card_Iic, Nat.cast_add, Nat.cast_one]
  have hj_ne : ((j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hj_ne]

private lemma cumSumLinearEquiv_symm_pos_iff (n : ℕ) (x : Fin n → ℝ) :
    (∀ j : Fin n, 0 < (cumSumLinearEquiv n).symm x j) ↔ StrictAnti x ∧ ∀ i : Fin n, 0 < x i := by
  have hpos_iff : (∀ j : Fin n, 0 < (cumSumLinearEquiv n).symm x j) ↔
      ∀ j : Fin n, 0 < (summingLinearEquiv n).symm (WithLp.toLp 2 x) j := by
    refine forall_congr' fun j ↦ ?_
    change 0 < (kappaLinearEquiv 1 n).symm ((summingLinearEquiv n).symm (WithLp.toLp 2 x)) j ↔ _
    rw [kappaLinearEquiv_symm_apply, kappa_one_eq_natCast]
    exact mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (Nat.succ_pos _))
  rw [hpos_iff]; have heq := summingLinearEquiv_strictAnti_pos_iff n
    ((summingLinearEquiv n).symm (WithLp.toLp 2 x))
  rw [(summingLinearEquiv n).apply_symm_apply] at heq; exact heq.symm

private def expOrthantPDF (n : ℕ) (y : Fin n → ℝ) : ℝ≥0∞ :=
  ({y : Fin n → ℝ | ∀ j, 0 < y j}.indicator fun y ↦ ENNReal.ofReal (Real.exp (-∑ j, y j))) y

private lemma measurable_expOrthantPDF (n : ℕ) : Measurable (expOrthantPDF n) := by
  have hset : MeasurableSet {y : Fin n → ℝ | ∀ j, 0 < y j} := by
    rw [show {y : Fin n → ℝ | ∀ j, 0 < y j} = ⋂ j : Fin n, {y | 0 < y j} by ext y; simp]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)
  exact Measurable.indicator (Real.continuous_exp.comp (continuous_neg.comp
    (continuous_finsetSum _ fun j _ ↦ continuous_apply j))).measurable.ennreal_ofReal hset

private lemma pi_expMeasure_eq_withDensity (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1) =
      (volume : Measure (Fin n → ℝ)).withDensity (expOrthantPDF n) := by
  rw [pi_expMeasure_one_eq_pi_gammaMeasure, TauCeti.Probability.pi_gammaMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), ∀ j : Fin n, y j ≠ 0 := ae_all_iff.mpr fun j ↦
    by let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j; rw [ae_iff]; simp_rw [not_not]
       exact Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ by
         have hmem : Pi.single j (1 : ℝ) ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
         simp [L] at hmem
  filter_upwards [hne0] with y hy; by_cases hpos : ∀ j : Fin n, 0 < y j
  · simp only [expOrthantPDF, Set.indicator_of_mem (show y ∈ {y : Fin n → ℝ | ∀ j, 0 < y j} from
      hpos), show ∀ j : Fin n, ProbabilityTheory.gammaPDF 1 1 (y j) = ENNReal.ofReal (Real.exp
        (-y j)) from fun j ↦ by rw [ProbabilityTheory.gammaPDF_of_nonneg (hpos j).le]; simp,
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
      Finset.sum_neg_distrib]
  · simp only [expOrthantPDF, Set.indicator_of_notMem (show y ∉ {y : Fin n → ℝ | ∀ j, 0 < y j} from
      hpos)]; push Not at hpos; obtain ⟨j, hj⟩ := hpos
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (ProbabilityTheory.gammaPDF_of_neg (lt_of_le_of_ne hj (hy j)))

/-- Joint equality in law on the canonical product space (`rem:one`):
the non-increasing order statistics of $n$ i.i.d. standard exponential random variables
have the same joint law as $\big(\sum_{j=i}^{n-1} E_j / (j + 1)\big)_{i=0}^{n-1}$. -/
theorem map_orderStatistics_pi_expMeasure_eq_map_cumSum (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).map (expOrderStats (n := n)) =
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).map (expCumSum (n := n)) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let revEquiv : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm
  have hrev_comp : revEquiv ∘ (fun (x : Fin n → ℝ) (i : Fin n) ↦ TauCeti.orderStatistic i x) =
      expOrderStats := by
    funext x i; change revEquiv (fun j ↦ TauCeti.orderStatistic j x) i =
      TauCeti.orderStatistic (Fin.rev i) x; nth_rw 1 [← Fin.rev_rev i]
    rw [show Fin.rev (Fin.rev i) = Fin.revPerm (Fin.rev i) from rfl,
      MeasurableEquiv.piCongrLeft_apply_apply]
  have hrev_symm : ∀ x : Fin n → ℝ, revEquiv.symm x = fun i ↦ x (Fin.rev i) := fun x ↦ by
    ext i; exact Equiv.piCongrLeft_symm_apply _ Fin.revPerm x i
  have hStrictMono_m : MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
    rw [show {x : Fin n → ℝ | StrictMono x} =
        ⋂ i : Fin n, ⋂ j : Fin n, if i < j then {x | x i < x j} else Set.univ by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j ↦ by split_ifs with hij <;> [exact h hij; exact Set.mem_univ _],
        fun h i j hij ↦ by simpa [hij] using h i j⟩]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs <;> [exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j);
      exact MeasurableSet.univ]
  have hLHS : (Measure.pi fun _ : Fin n ↦ expMeasure 1).map expOrderStats =
      volume.withDensity (fun x : Fin n → ℝ ↦ if StrictAnti x ∧ ∀ i, 0 < x i then
          (n.factorial : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-∑ i, x i)) else 0) := by
    have hord : (Measure.pi fun _ : Fin n ↦ expMeasure 1).map
        (fun x i ↦ TauCeti.orderStatistic i x) = (n.factorial : ℝ≥0∞) •
          (Measure.pi fun _ : Fin n ↦ expMeasure 1).restrict {x | StrictMono x} := by
      simpa only [← Nat.cast_smul_eq_nsmul ℝ≥0∞] using
        TauCeti.Probability.map_orderStatistics_pi (n := n) (μ := expMeasure 1)
    rw [← hrev_comp, ← Measure.map_map revEquiv.measurable
        (measurable_pi_iff.mpr fun i ↦ TauCeti.measurable_orderStatistic i), hord,
      Measure.map_smul _ revEquiv.measurable.aemeasurable, pi_expMeasure_eq_withDensity,
      restrict_withDensity hStrictMono_m, ← withDensity_indicator hStrictMono_m,
      MeasurableEquiv.map_withDensity,
      (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm).map_eq]
    change (n.factorial : ℝ≥0∞) • volume.withDensity
        (({x | StrictMono x}.indicator (expOrthantPDF n)) ∘ revEquiv.symm) = _
    rw [← withDensity_smul _
      (((measurable_expOrthantPDF n).indicator hStrictMono_m).comp revEquiv.symm.measurable)]
    refine congrArg volume.withDensity (funext fun x ↦ ?_)
    change (n.factorial : ℝ≥0∞) *
        ({x | StrictMono x}.indicator (expOrthantPDF n) (revEquiv.symm x)) = _; rw [hrev_symm]
    have hsm : StrictMono (fun i : Fin n ↦ x (Fin.rev i)) ↔ StrictAnti x :=
      ⟨fun h i j hij ↦ by simpa using h (Fin.rev_lt_rev.mpr hij),
        fun h i j hij ↦ h (Fin.rev_lt_rev.mpr hij)⟩
    have hpos_rev : (∀ j : Fin n, 0 < x (Fin.rev j)) ↔ ∀ i : Fin n, 0 < x i :=
      ⟨fun h i ↦ by simpa using h (Fin.rev i), fun h j ↦ h _⟩
    have hsum_rev : ∑ j : Fin n, x (Fin.rev j) = ∑ i : Fin n, x i :=
      Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
    by_cases hs : StrictAnti x
    · by_cases hp : ∀ i, 0 < x i
      · simp [Set.indicator_of_mem, hsm.mpr hs, expOrthantPDF, hpos_rev.mpr hp, hsum_rev, hs, hp]
      · simp [Set.indicator_of_mem, hsm.mpr hs, expOrthantPDF, hpos_rev.not.mpr hp, hs, hp]
    · simp [Set.indicator_of_notMem, mt hsm.mp hs, hs]
  let eL : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (cumSumLinearEquiv n).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet_ne : LinearMap.det (cumSumLinearEquiv n).toLinearMap ≠ 0 := by
    rw [det_cumSumLinearEquiv]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
  have hvol_eL : (volume : Measure (Fin n → ℝ)).map eL = (n.factorial : ℝ≥0∞) • volume := by
    change (volume : Measure (Fin n → ℝ)).map (cumSumLinearEquiv n).toLinearMap = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, det_cumSumLinearEquiv,
      inv_inv, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hRHS : (Measure.pi fun _ : Fin n ↦ expMeasure 1).map expCumSum =
      volume.withDensity (fun x : Fin n → ℝ ↦ if StrictAnti x ∧ ∀ i, 0 < x i then
          (n.factorial : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-∑ i, x i)) else 0) := by
    rw [← coe_cumSumLinearEquiv n, show ⇑(cumSumLinearEquiv n) = ⇑eL from rfl,
      pi_expMeasure_eq_withDensity, MeasurableEquiv.map_withDensity, hvol_eL,
      withDensity_smul_measure]
    change (n.factorial : ℝ≥0∞) • volume.withDensity (expOrthantPDF n ∘ eL.symm) = _
    rw [← withDensity_smul _ ((measurable_expOrthantPDF n).comp eL.symm.measurable)]
    refine congrArg volume.withDensity (funext fun x ↦ ?_)
    have hsum_eq : ∑ j : Fin n, (cumSumLinearEquiv n).symm x j = ∑ i : Fin n, x i := by
      have h := sum_cumSumLinearEquiv n ((cumSumLinearEquiv n).symm x)
      rw [(cumSumLinearEquiv n).apply_symm_apply] at h; exact h.symm
    change (n.factorial : ℝ≥0∞) * expOrthantPDF n ((cumSumLinearEquiv n).symm x) = _
    by_cases hcond : StrictAnti x ∧ ∀ i : Fin n, 0 < x i
    · have hpos : (cumSumLinearEquiv n).symm x ∈ {y : Fin n → ℝ | ∀ j, 0 < y j} :=
        (cumSumLinearEquiv_symm_pos_iff n x).mpr hcond
      simp [expOrthantPDF, Set.indicator_of_mem hpos, hsum_eq, hcond]
    · have hnpos : (cumSumLinearEquiv n).symm x ∉ {y : Fin n → ℝ | ∀ j, 0 < y j} :=
        fun h ↦ hcond ((cumSumLinearEquiv_symm_pos_iff n x).mp h)
      simp [expOrthantPDF, Set.indicator_of_notMem hnpos, hcond]
  exact hLHS.trans hRHS.symm

/-- **Rényi cumulative-sum representation of exponential order statistics** (`rem:one`):
for i.i.d. standard exponential random variables $E_0, \dots, E_{n-1}$, the non-increasing
order statistics $(E_{(1)}, \dots, E_{(n)})$ have the joint law of
$\big(\sum_{j=i}^{n-1} E_j / (j + 1)\big)_{i=0}^{n-1}$. -/
theorem hasLaw_orderStatistics_expMeasure_eq_cumSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {E : Fin n → Ω → ℝ}
    (hindep : iIndepFun E P) (hE : ∀ i, HasLaw (E i) (expMeasure 1) P) :
    HasLaw (fun ω i ↦ TauCeti.orderStatistic (Fin.rev i) fun j ↦ E j ω)
      ((Measure.pi fun _ : Fin n ↦ expMeasure 1).map (expCumSum (n := n))) P := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← map_orderStatistics_pi_expMeasure_eq_map_cumSum n]
  exact (HasLaw.mk (measurable_expOrderStats n).aemeasurable rfl).comp (hindep.hasLaw_pi hE)

/-- `IdentDistrib` form of `hasLaw_orderStatistics_expMeasure_eq_cumSum`. -/
theorem identDistrib_orderStatistics_expMeasure_cumSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {E : Fin n → Ω → ℝ}
    (hindep : iIndepFun E P) (hE : ∀ i, HasLaw (E i) (expMeasure 1) P) :
    IdentDistrib (fun ω i ↦ TauCeti.orderStatistic (Fin.rev i) fun j ↦ E j ω)
      (fun ω i ↦ ∑ j : Fin n with i ≤ j, E j ω / ((j : ℕ) + 1 : ℝ)) P P := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  exact (hasLaw_orderStatistics_expMeasure_eq_cumSum hindep hE).identDistrib
    ((HasLaw.mk (measurable_expCumSum n).aemeasurable rfl).comp (hindep.hasLaw_pi hE))

/-- Maximum coordinate case of `rem:one`: for $n \ge 1$ i.i.d. standard exponentials,
$\max_{0 \le j < n} E_j \overset{\mathrm{d}}{=} \sum_{j=0}^{n-1} E_j / (j + 1)$. -/
theorem identDistrib_max_expMeasure_eq_sum_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {E : Fin n → Ω → ℝ}
    (hindep : iIndepFun E P) (hE : ∀ i, HasLaw (E i) (expMeasure 1) P) :
    IdentDistrib (fun ω ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j ↦ E j ω)
      (fun ω ↦ ∑ j : Fin n, E j ω / ((j : ℕ) + 1 : ℝ)) P P := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmax : (fun ω ↦ (fun i ↦ TauCeti.orderStatistic (Fin.rev i) fun j ↦ E j ω) 0) =
      fun ω ↦ Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun j ↦ E j ω := by
    funext ω; change TauCeti.orderStatistic (Fin.rev (0 : Fin (m + 1))) (fun j ↦ E j ω) = _
    rw [show Fin.rev (0 : Fin (m + 1)) = Fin.last m by ext; simp, TauCeti.orderStatistic_last]
  have hsum : (fun ω ↦ ∑ j : Fin (m + 1) with (0 : Fin (m + 1)) ≤ j,
        E j ω / ((j : ℕ) + 1 : ℝ)) = fun ω ↦ ∑ j : Fin (m + 1), E j ω / ((j : ℕ) + 1 : ℝ) := by
    funext ω; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  simpa [Function.comp_def, hmax, hsum] using
    (identDistrib_orderStatistics_expMeasure_cumSum hindep hE).comp (measurable_pi_apply 0)

end Papers.arxiv_2303_04728
