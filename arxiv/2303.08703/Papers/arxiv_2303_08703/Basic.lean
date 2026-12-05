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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Canonical Euclidean Carriers, PT-Symmetric Coefficients, and Differential Expressions

This module defines the canonical complex Euclidean space carrier `ℂᵐ`, continuous linear matrix
action, coordinatewise complex conjugation, PT-symmetric `1`-periodic matrix coefficients
(`Eq. (2)`), the formal `n`-th order matrix differential expression (`Eq. (1)`), classical global
solutions of the eigenvalue ODE (`Eq. (3)`), and bounded `L²` matrix multiplication operators
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2303.08703».Vec`, `Papers.«arxiv-2303.08703».matCLM`,
  `Papers.«arxiv-2303.08703».vecConj`: canonical Euclidean space `ℂᵐ`, continuous linear matrix
  action, and coordinatewise conjugate-linear isometric involution.
* `Papers.«arxiv-2303.08703».IsPTSymmetric`, `Papers.«arxiv-2303.08703».diffExpr`,
  `Papers.«arxiv-2303.08703».IsODESolution`, `Papers.«arxiv-2303.08703».solSubmodule`,
  `Papers.«arxiv-2303.08703».exists_coeff_norm_le`: `Eq. (2)` PT-symmetry and `1`-periodicity,
  differential expression `Eq. (1)`, classical ODE solutions `Eq. (3)`, and uniform norm bounds.
* `Papers.«arxiv-2303.08703».hasWeakLineDerivOn_complex_smul`,
  `Papers.«arxiv-2303.08703».mulPeriodicMatLp`, `Papers.«arxiv-2303.08703».mulIntervalMatLp`:
  complex scalar preservation of weak line derivatives and bounded `L²` matrix multiplication.

## Source correspondence

* `main.tex` (`arXiv:2303.08703`, lines 106–151):
  * `Eq. (1)`: `Papers.«arxiv-2303.08703».diffExpr`.
  * `Eq. (2)`: `Papers.«arxiv-2303.08703».IsPTSymmetric`.
  * `Eq. (3)`: `Papers.«arxiv-2303.08703».IsODESolution`, `Papers.«arxiv-2303.08703».solSubmodule`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_08703

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Matrix Topology

/-! ### 1. Canonical Euclidean Space, Matrix Action & Conjugation -/

section EuclideanAndMatrix

/-- Canonical `m`-dimensional complex Euclidean space `ℂᵐ` (`EuclideanSpace ℂ (Fin m)`). -/
abbrev Vec (m : ℕ) := EuclideanSpace ℂ (Fin m)

/-- Continuous linear operator on `Vec m` induced by an `m × m` complex matrix via
`Matrix.toLpLin 2 2`. -/
noncomputable def matCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : Vec m →L[ℂ] Vec m :=
  (Matrix.toLpLin 2 2 A).toContinuousLinearMap

/-- Definitional expansion of `matCLM`. -/
theorem matCLM_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    matCLM A = (Matrix.toLpLin 2 2 A).toContinuousLinearMap := by
  rfl

/-- Evaluation of `matCLM` on a vector `v : Vec m`. -/
@[simp, grind =]
theorem matCLM_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (v : Vec m) :
    matCLM A v = WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) := by
  rfl

/-- Coordinate evaluation of `matCLM A v`. -/
theorem matCLM_apply_coord {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (v : Vec m) (i : Fin m) :
    matCLM A v i = ∑ j : Fin m, A i j * v j := by
  rfl

/-- Explicit operator norm bound `‖matCLM A‖ ≤ ∑ i, ∑ j, ‖A i j‖` in terms of entry norms. -/
theorem norm_matCLM_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖matCLM A‖ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hcoord : ∀ i : Fin m, ‖matCLM A v i‖ ≤ (∑ j : Fin m, ‖A i j‖) * ‖v‖ := fun i ↦ by
    rw [matCLM_apply_coord]
    calc
      ‖∑ j : Fin m, A i j * v j‖ ≤ ∑ j : Fin m, ‖A i j * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, ‖A i j‖ * ‖v j‖ := by simp_rw [norm_mul]
      _ ≤ ∑ j : Fin m, ‖A i j‖ * ‖v‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j)
            (norm_nonneg _)
      _ = (∑ j : Fin m, ‖A i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
  have hsq : ‖matCLM A v‖ ^ 2 ≤ ((∑ i : Fin m, ∑ j : Fin m, ‖A i j‖) * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i : Fin m, ‖matCLM A v i‖ ^ 2
          ≤ ∑ i : Fin m, ((∑ j : Fin m, ‖A i j‖) * ‖v‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = (∑ i : Fin m, (∑ j : Fin m, ‖A i j‖) ^ 2) * ‖v‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
      _ ≤ (∑ i : Fin m, ∑ j : Fin m, ‖A i j‖) ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (sq_nonneg _)
      _ = ((∑ i : Fin m, ∑ j : Fin m, ‖A i j‖) * ‖v‖) ^ 2 := (mul_pow _ _ _).symm
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Multiplicativity of `matCLM`. -/
@[simp]
theorem matCLM_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    matCLM (A * B) = matCLM A * matCLM B := by
  ext v
  simp [matCLM_def, Matrix.toLpLin_mul_same]

/-- Identity preservation of `matCLM`. -/
@[simp]
theorem matCLM_one {m : ℕ} : matCLM (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  ext v
  simp [matCLM_def]

/-- Zero preservation of `matCLM`. -/
@[simp]
theorem matCLM_zero {m : ℕ} : matCLM (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
  ext v
  simp [matCLM_def]

/-- Additivity of `matCLM`. -/
@[simp]
theorem matCLM_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    matCLM (A + B) = matCLM A + matCLM B := by
  ext v
  simp [matCLM_def]

/-- Complex scalar homogeneity of `matCLM`. -/
@[simp]
theorem matCLM_smul {m : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    matCLM (c • A) = c • matCLM A := by
  ext v
  simp [matCLM_def]

/-- Negation preservation of `matCLM`. -/
@[simp]
theorem matCLM_neg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    matCLM (-A) = -matCLM A := by
  ext v
  simp [matCLM_def]

/-- Subtraction preservation of `matCLM`. -/
@[simp]
theorem matCLM_sub {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    matCLM (A - B) = matCLM A - matCLM B := by
  ext v
  simp [matCLM_def]

/-- Continuity of `matCLM` with respect to the entrywise product topology on
`Matrix (Fin m) (Fin m) ℂ`. -/
theorem continuous_matCLM {m : ℕ} : Continuous (matCLM (m := m)) := by
  let L : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] (Vec m →L[ℂ] Vec m) :=
    { toFun := matCLM
      map_add' := matCLM_add
      map_smul' := matCLM_smul }
  exact L.continuous_of_finiteDimensional

/-- Componentwise complex conjugation on `Vec m`, as a conjugate-linear isometric involution. -/
noncomputable def vecConj (m : ℕ) : Vec m ≃ₛₗᵢ[starRingEnd ℂ] Vec m where
  toFun v := WithLp.toLp 2 (fun i ↦ star (v i))
  invFun v := WithLp.toLp 2 (fun i ↦ star (v i))
  left_inv v := by
    ext i
    simp
  right_inv v := by
    ext i
    simp
  map_add' u v := by
    ext i
    simp
  map_smul' c v := by
    ext i
    simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [PiLp.norm_sq_eq_of_L2]

/-- Coordinate evaluation of `vecConj`. -/
@[simp, grind =]
theorem vecConj_apply {m : ℕ} (v : Vec m) (i : Fin m) :
    vecConj m v i = star (v i) := by
  rfl

/-- `vecConj` is an involution. -/
@[simp, grind =]
theorem vecConj_involutive (m : ℕ) (v : Vec m) :
    vecConj m (vecConj m v) = v := by
  ext i
  simp

/-- `vecConj` is its own inverse. -/
@[simp]
theorem vecConj_symm (m : ℕ) : (vecConj m).symm = vecConj m :=
  LinearIsometryEquiv.ext fun v ↦
    (vecConj m).symm_apply_eq.mpr (vecConj_involutive m v).symm

/-- Conjugating a matrix action conjugates the matrix entries. -/
theorem vecConj_matCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (v : Vec m) :
    vecConj m (matCLM A v) = matCLM (A.map star) (vecConj m v) := by
  ext i
  rw [vecConj_apply, matCLM_apply_coord, matCLM_apply_coord]
  simp

/-- Componentwise conjugation conjugates the complex inner product on `Vec m`. -/
theorem inner_vecConj {m : ℕ} (u v : Vec m) :
    ⟪vecConj m u, vecConj m v⟫_ℂ = star ⟪u, v⟫_ℂ := by
  simp [PiLp.inner_apply, mul_comm]

end EuclideanAndMatrix

/-! ### 2. PT-Symmetric Periodic Coefficients and Differential Expression -/

section DifferentialExpression

/-- PT-symmetric `1`-periodic matrix coefficients: each `P k` (representing `P_{k+1}`) is
`1`-periodic and satisfies `P k (-x) = (P k x).map star`. -/
def IsPTSymmetric {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ k : Fin n, Function.Periodic (P k) 1 ∧ ∀ x : ℝ, P k (-x) = (P k x).map star

/-- Definitional unfolding of `IsPTSymmetric`. -/
theorem isPTSymmetric_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) :
    IsPTSymmetric P =
      ∀ k : Fin n, Function.Periodic (P k) 1 ∧ ∀ x : ℝ, P k (-x) = (P k x).map star := by
  rfl

/-- Characterization of `IsPTSymmetric`. -/
@[simp, grind =]
theorem isPTSymmetric_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ} :
    IsPTSymmetric P ↔
      ∀ k : Fin n, Function.Periodic (P k) 1 ∧ ∀ x : ℝ, P k (-x) = (P k x).map star := by
  rfl

/-- Periodicity projection from `IsPTSymmetric`. -/
theorem IsPTSymmetric.periodic {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (k : Fin n) : Function.Periodic (P k) 1 :=
  (hP k).1

/-- PT-conjugation symmetry projection from `IsPTSymmetric`. -/
theorem IsPTSymmetric.conj_neg {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    (hP : IsPTSymmetric P) (k : Fin n) (x : ℝ) : P k (-x) = (P k x).map star :=
  (hP k).2 x

/-- Formal `n`-th order differential expression:
`i^n y^(n)(x) + ∑_{r < n} i^r P_{n - r}(x) y^(r)(x)`, where `P k` encodes `P_{k+1}`. -/
noncomputable def diffExpr {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (y : ℝ → Vec m) (x : ℝ) : Vec m :=
  Complex.I ^ n • iteratedDeriv n y x +
    ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (iteratedDeriv (r : ℕ) y x)

/-- Definitional unfolding of `diffExpr`. -/
theorem diffExpr_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (y : ℝ → Vec m) (x : ℝ) :
    diffExpr P y x =
      Complex.I ^ n • iteratedDeriv n y x +
        ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (iteratedDeriv (r : ℕ) y x) := by
  rfl

private lemma iteratedDeriv_add_of_differentiable {n m : ℕ} {y₁ y₂ : ℝ → Vec m}
    (hy₁ : ∀ k : Fin n, Differentiable ℝ (iteratedDeriv (k : ℕ) y₁))
    (hy₂ : ∀ k : Fin n, Differentiable ℝ (iteratedDeriv (k : ℕ) y₂)) :
    ∀ k : ℕ, k ≤ n → iteratedDeriv k (y₁ + y₂) = iteratedDeriv k y₁ + iteratedDeriv k y₂
  | 0, _ => by
      ext x i
      simp [iteratedDeriv_zero]
  | k + 1, hk => by
      have hk_lt : k < n := hk
      have ih := iteratedDeriv_add_of_differentiable hy₁ hy₂ k hk_lt.le
      ext x
      rw [iteratedDeriv_succ, ih, Pi.add_apply,
        deriv_add (hy₁ ⟨k, hk_lt⟩ x) (hy₂ ⟨k, hk_lt⟩ x),
        ← iteratedDeriv_succ, ← iteratedDeriv_succ]

/-- Additivity of `diffExpr` for functions whose derivatives up to order `n - 1`
are differentiable everywhere on `ℝ`. -/
theorem diffExpr_add {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    {y₁ y₂ : ℝ → Vec m}
    (hy₁ : ∀ k : Fin n, Differentiable ℝ (iteratedDeriv (k : ℕ) y₁))
    (hy₂ : ∀ k : Fin n, Differentiable ℝ (iteratedDeriv (k : ℕ) y₂)) (x : ℝ) :
    diffExpr P (y₁ + y₂) x = diffExpr P y₁ x + diffExpr P y₂ x := by
  simp only [diffExpr_def]
  rw [iteratedDeriv_add_of_differentiable hy₁ hy₂ n le_rfl, Pi.add_apply, smul_add]
  have hsum :
      ∑ r : Fin n,
          Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (iteratedDeriv (r : ℕ) (y₁ + y₂) x) =
        (∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (iteratedDeriv (r : ℕ) y₁ x)) +
          ∑ r : Fin n, Complex.I ^ (r : ℕ) • matCLM (P r.rev x) (iteratedDeriv (r : ℕ) y₂ x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [iteratedDeriv_add_of_differentiable hy₁ hy₂ r.val r.isLt.le, Pi.add_apply,
      map_add, smul_add]
  rw [hsum]
  abel

/-- Complex scalar homogeneity of `diffExpr`. -/
theorem diffExpr_smul {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (c : ℂ) (y : ℝ → Vec m) (x : ℝ) :
    diffExpr P (c • y) x = c • diffExpr P y x := by
  simp only [diffExpr_def, iteratedDeriv_const_smul_field, smul_comm _ c, map_smul,
    Finset.smul_sum, smul_add]

/-- Classical global solution of the `n`-th order eigenvalue ODE `diffExpr P y x = lam • y x`. -/
def IsODESolution {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam : ℂ) (y : ℝ → Vec m) : Prop :=
  (∀ k : Fin n, Differentiable ℝ (iteratedDeriv (k : ℕ) y)) ∧
    ∀ x : ℝ, diffExpr P y x = lam • y x

/-- Definitional unfolding of `IsODESolution`. -/
theorem isODESolution_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (lam : ℂ) (y : ℝ → Vec m) :
    IsODESolution P lam y =
      ((∀ k : Fin n, Differentiable ℝ (iteratedDeriv (k : ℕ) y)) ∧
        ∀ x : ℝ, diffExpr P y x = lam • y x) := by
  rfl

/-- Characterization of `IsODESolution`. -/
@[simp, grind =]
theorem isODESolution_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    {lam : ℂ} {y : ℝ → Vec m} :
    IsODESolution P lam y ↔
      (∀ k : Fin n, Differentiable ℝ (iteratedDeriv (k : ℕ) y)) ∧
        ∀ x : ℝ, diffExpr P y x = lam • y x := by
  rfl

/-- The complex vector space of global solutions to `diffExpr P y x = lam • y x`. -/
def solSubmodule {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    Submodule ℂ (ℝ → Vec m) where
  carrier := {y | IsODESolution P lam y}
  zero_mem' := ⟨fun k ↦ by
    have h0 : (iteratedDeriv k.val (0 : ℝ → Vec m)) = fun _ ↦ 0 := by
      funext x
      change iteratedDeriv k.val (fun _ : ℝ ↦ (0 : Vec m)) x = 0
      rw [@iteratedDeriv_const ℝ _ (Vec m) _ _ k.val 0 x]
      split_ifs <;> rfl
    rw [h0]
    exact differentiable_const (0 : Vec m),
    fun x ↦ by simp [diffExpr_def]⟩
  add_mem' {y₁ y₂} hy₁ hy₂ := by
    refine ⟨fun k ↦ ?_, fun x ↦ ?_⟩
    · rw [iteratedDeriv_add_of_differentiable hy₁.1 hy₂.1 k.val k.isLt.le]
      exact (hy₁.1 k).add (hy₂.1 k)
    · rw [diffExpr_add P hy₁.1 hy₂.1 x, hy₁.2 x, hy₂.2 x, Pi.add_apply, smul_add]
  smul_mem' c y hy := by
    refine ⟨fun k ↦ ?_, fun x ↦ ?_⟩
    · have heq : iteratedDeriv (k : ℕ) (c • y) = fun x ↦ c • iteratedDeriv (k : ℕ) y x := by
        ext x
        simp [iteratedDeriv_const_smul_field]
      rw [heq]
      exact ((c • ContinuousLinearMap.id ℂ (Vec m)).restrictScalars ℝ).differentiable.comp
        (hy.1 k)
    · rw [diffExpr_smul, hy.2 x, Pi.smul_apply, smul_comm]

/-- Definitional unfolding of `solSubmodule`. -/
theorem solSubmodule_def {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ) (lam : ℂ) :
    (solSubmodule P lam : Set (ℝ → Vec m)) = {y | IsODESolution P lam y} := by
  rfl

/-- Membership characterization for `solSubmodule`. -/
@[simp, grind =]
theorem mem_solSubmodule_iff {n m : ℕ} {P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ}
    {lam : ℂ} {y : ℝ → Vec m} :
    y ∈ solSubmodule P lam ↔ IsODESolution P lam y := by
  rfl

/-- Uniform operator-norm bound for continuous `1`-periodic matrix coefficients on `ℝ`. -/
theorem exists_coeff_norm_le {n m : ℕ} (P : Fin n → ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hP_cont : ∀ k, Continuous (P k)) (hP_per : ∀ k, Function.Periodic (P k) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k x, ‖matCLM (P k x)‖ ≤ M := by
  have hk_bound : ∀ k : Fin n, ∃ M_k : ℝ, 0 ≤ M_k ∧ ∀ x : ℝ, ‖matCLM (P k x)‖ ≤ M_k := by
    intro k
    have hcont : Continuous (fun x : ℝ ↦ ‖matCLM (P k x)‖) :=
      (continuous_matCLM.comp (hP_cont k)).norm
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
    refine ⟨max (‖matCLM (P k x₀)‖) 0, le_max_right _ _, fun x ↦ ?_⟩
    have hx_fract : Int.fract x ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hper : P k x = P k (Int.fract x) := by
      rw [Int.fract, ← (hP_per k).sub_int_mul_eq ⌊x⌋, mul_one]
    calc
      ‖matCLM (P k x)‖ = ‖matCLM (P k (Int.fract x))‖ := by rw [hper]
      _ ≤ ‖matCLM (P k x₀)‖ := hx₀ hx_fract
      _ ≤ max (‖matCLM (P k x₀)‖) 0 := le_max_left _ _
  choose M_k hM_nonneg hM_le using hk_bound
  refine ⟨∑ k : Fin n, M_k k, Finset.sum_nonneg fun k _ ↦ hM_nonneg k, fun k x ↦ ?_⟩
  exact (hM_le k x).trans (Finset.single_le_sum (fun j _ ↦ hM_nonneg j) (Finset.mem_univ k))

end DifferentialExpression

/-! ### 3. Weak-Derivative Scaling and Bounded `L²` Matrix Multiplication -/

section MatrixMultiplicationLp

/-- Complex scalar multiplication preserves `TauCeti.HasWeakLineDerivOn`. -/
theorem hasWeakLineDerivOn_complex_smul {Ω : Opens ℝ} {μ : Measure ℝ}
    {m : ℕ} {u u' : ℝ → Vec m} (h : TauCeti.HasWeakLineDerivOn μ Ω u u' 1) (c : ℂ) :
    TauCeti.HasWeakLineDerivOn μ Ω (fun x ↦ c • u x) (fun x ↦ c • u' x) 1 :=
  h.clm_comp ((c • ContinuousLinearMap.id ℂ (Vec m)).restrictScalars ℝ)

private lemma aestronglyMeasurable_matCLM_apply {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hA_cont : Continuous A) {μ : Measure ℝ} (f : ℝ → Vec m) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x ↦ matCLM (A x) (f x)) μ :=
  (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := Vec m) (F := Vec m)
    ).continuous.comp_aestronglyMeasurable
    ((continuous_matCLM.comp hA_cont).aestronglyMeasurable.prodMk hf)

private lemma memLp_matCLM_apply {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hA_cont : Continuous A) {μ : Measure ℝ} {M : ℝ}
    (hA_bound : ∀ᵐ x ∂μ, ‖matCLM (A x)‖ ≤ M) {f : ℝ → Vec m} (hf : MemLp f 2 μ) :
    MemLp (fun x ↦ matCLM (A x) (f x)) 2 μ := by
  refine hf.of_le_mul (c := M)
    (aestronglyMeasurable_matCLM_apply A hA_cont f hf.aestronglyMeasurable) ?_
  filter_upwards [hA_bound] with x hx
  exact (matCLM (A x)).le_of_opNorm_le hx (f x)

private noncomputable def mulBoundedMatLp {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hA_cont : Continuous A) (μ : Measure ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (hA_bound : ∀ᵐ x ∂μ, ‖matCLM (A x)‖ ≤ M) :
    Lp (Vec m) 2 μ →L[ℂ] Lp (Vec m) 2 μ :=
  LinearMap.mkContinuous
    { toFun f := (memLp_matCLM_apply A hA_cont hA_bound (Lp.memLp f)).toLp
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, map_add]
        rfl
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, map_smul]
        rfl }
    M fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [MemLp.coeFn_toLp (memLp_matCLM_apply A hA_cont hA_bound (Lp.memLp f)),
        hA_bound] with x hx hAx
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx]
      exact (matCLM (A x)).le_of_opNorm_le hAx (f x)

private lemma coeFn_mulBoundedMatLp_ae {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hA_cont : Continuous A) (μ : Measure ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hA_bound : ∀ᵐ x ∂μ, ‖matCLM (A x)‖ ≤ M) (f : Lp (Vec m) 2 μ) :
    (mulBoundedMatLp A hA_cont μ hM hA_bound f : ℝ → Vec m) =ᵐ[μ]
      fun x ↦ matCLM (A x) (f x) :=
  MemLp.coeFn_toLp (memLp_matCLM_apply A hA_cont hA_bound (Lp.memLp f))

/-- Pointwise multiplication on `Lp (Vec m) 2 μ` by a continuous `1`-periodic matrix function
`A : ℝ → Matrix (Fin m) (Fin m) ℂ`, for any measure `μ : Measure ℝ`. -/
noncomputable def mulPeriodicMatLp {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hA_cont : Continuous A) (hA_per : Function.Periodic A 1) (μ : Measure ℝ) :
    Lp (Vec m) 2 μ →L[ℂ] Lp (Vec m) 2 μ :=
  have hM := (exists_coeff_norm_le (fun _ : Fin 1 ↦ A)
    (fun _ ↦ hA_cont) (fun _ ↦ hA_per)).choose_spec
  mulBoundedMatLp A hA_cont μ hM.1 (Filter.Eventually.of_forall fun x ↦ hM.2 0 x)

/-- Almost-everywhere pointwise action of `mulPeriodicMatLp`. -/
theorem coeFn_mulPeriodicMatLp_ae {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hA_cont : Continuous A) (hA_per : Function.Periodic A 1) (μ : Measure ℝ)
    (f : Lp (Vec m) 2 μ) :
    (mulPeriodicMatLp A hA_cont hA_per μ f : ℝ → Vec m) =ᵐ[μ] fun x ↦ matCLM (A x) (f x) := by
  dsimp only [mulPeriodicMatLp]
  exact coeFn_mulBoundedMatLp_ae A hA_cont μ _ _ f

private lemma exists_interval_coeff_norm_le {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hA_cont : Continuous A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ioo (0 : ℝ) 1, ‖matCLM (A x)‖ ≤ M := by
  have hcont : Continuous (fun x : ℝ ↦ ‖matCLM (A x)‖) :=
    (continuous_matCLM.comp hA_cont).norm
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  refine ⟨max (‖matCLM (A x₀)‖) 0, le_max_right _ _, fun x hx ↦ ?_⟩
  exact (hx₀ (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)

/-- Pointwise multiplication on `Lp (Vec m) 2 (volume.restrict (Ioo 0 1))` by a continuous
matrix function `A : ℝ → Matrix (Fin m) (Fin m) ℂ`. -/
noncomputable def mulIntervalMatLp {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hA_cont : Continuous A) :
    Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℂ]
      Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  have hM := (exists_interval_coeff_norm_le A hA_cont).choose_spec
  mulBoundedMatLp A hA_cont (volume.restrict (Ioo (0 : ℝ) 1)) hM.1
    ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hM.2))

/-- Almost-everywhere pointwise action of `mulIntervalMatLp`. -/
theorem coeFn_mulIntervalMatLp_ae {m : ℕ} (A : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (hA_cont : Continuous A) (f : Lp (Vec m) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (mulIntervalMatLp A hA_cont f : ℝ → Vec m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ matCLM (A x) (f x) := by
  dsimp only [mulIntervalMatLp]
  exact coeFn_mulBoundedMatLp_ae A hA_cont (volume.restrict (Ioo (0 : ℝ) 1)) _ _ f

end MatrixMultiplicationLp

end Papers.arxiv_2303_08703

end
