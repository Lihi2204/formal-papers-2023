module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06069.FilteredMLMC

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Factored Linear and Matrix Transfer Operators for MLMC and F-MLMC

Formalization of Section 2.5.3–2.6 of Briant et al. (`arXiv:2311.06069`):
matrix-level composed prolongation and restriction operators, Gram-preserving norm invariance across
arbitrary level spans, linear factored formulations `mlmcTransferredEstimator_eq_factored` and
`fmlmcEstimator_eq_factored` together with their `WeightedVec` matrix specializations, and a
concrete two-level Rademacher variance witness.

## Source correspondence

- `body-final.tex`, Section 2.5:
  - Matrix transfer:
    `matIdOfEq`, `composedProlongationMat`, `composedRestrictionMat`,
    `composedProlongation_stepProlongationCLM`, `composedProlongationMat_transpose_mul_self`,
    `norm_composedProlongation_stepProlongationCLM_eq`.
  - Factored estimators: `levelProlongation`, `levelRestriction`,
    `composedProlongationLM`, `mlmcTransferredEstimator_eq_factored`,
    `mlmcTransferredEstimatorMat_eq_factored`, `fmlmcEstimator_eq_factored`,
    `fmlmcEstimatorMat_eq_factored`.
  - Non-vacuity witness: `P0_witness_transpose_mul_W1_mul_P0`, `R0_witness_mul_P0_witness`,
    `norm_matrixCLM_P0_witness`, `two_level_rademacher_variance_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06069

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Linear and matrix transfer factorization -/

section LinearMatrixTransfer

open Matrix

/-- Transported identity matrix between equal level dimensions `n a` and `n b`. -/
def matIdOfEq {n : ℕ → ℕ} {a b : ℕ} (h : a = b) : Matrix (Fin (n b)) (Fin (n a)) ℝ :=
  Eq.ndrec (motive := fun c ↦ Matrix (Fin (n c)) (Fin (n a)) ℝ) 1 h

/-- Simplification of `matIdOfEq` for reflexive level indices. -/
@[simp] lemma matIdOfEq_rfl {n : ℕ → ℕ} {a : ℕ} (h : a = a) : matIdOfEq (n := n) h = 1 := rfl

/-- Composed prolongation matrix $\mathbf{P}_\ell^{\ell'} \in \mathbb{R}^{n_{\ell'} \times
n_\ell}$ from successive step matrices. -/
def composedProlongationMat {n : ℕ → ℕ} (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (ℓ : ℕ) : ∀ ℓ', ℓ ≤ ℓ' → Matrix (Fin (n ℓ')) (Fin (n ℓ)) ℝ
  | 0, h => matIdOfEq (Nat.le_zero.mp h)
  | m + 1, h => if heq : ℓ = m + 1 then matIdOfEq heq
    else P_mat m * composedProlongationMat P_mat ℓ m (by omega)

/-- Composed restriction matrix $\mathbf{R}_{\ell'}^\ell \in \mathbb{R}^{n_\ell \times
n_{\ell'}}$ from successive step matrices. -/
def composedRestrictionMat {n : ℕ → ℕ} (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ)
    (ℓ : ℕ) : ∀ ℓ', ℓ ≤ ℓ' → Matrix (Fin (n ℓ)) (Fin (n ℓ')) ℝ
  | 0, h => matIdOfEq (Nat.le_zero.mp h).symm
  | m + 1, h => if heq : ℓ = m + 1 then matIdOfEq heq.symm
    else composedRestrictionMat R_mat ℓ m (by omega) * R_mat m

/-- Self-composition of `composedProlongationMat` is the identity matrix. -/
@[simp, grind =] theorem composedProlongationMat_self {n : ℕ → ℕ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) (ℓ : ℕ) (h : ℓ ≤ ℓ) :
    composedProlongationMat P_mat ℓ ℓ h = 1 := by cases ℓ <;> simp [composedProlongationMat]

/-- Single-step specialization of `composedProlongationMat`. -/
@[simp, grind =] theorem composedProlongationMat_succ {n : ℕ → ℕ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) (ℓ : ℕ) (h : ℓ ≤ ℓ + 1) :
    composedProlongationMat P_mat ℓ (ℓ + 1) h = P_mat ℓ := by simp [composedProlongationMat]

/-- Right-step recursion for `composedProlongationMat`. -/
theorem composedProlongationMat_step_right {n : ℕ → ℕ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) {ℓ m : ℕ} (h : ℓ ≤ m) (h' : ℓ ≤ m + 1) :
    composedProlongationMat P_mat ℓ (m + 1) h' =
      P_mat m * composedProlongationMat P_mat ℓ m h := by
  simp [composedProlongationMat, Nat.ne_of_lt (Nat.lt_succ_of_le h)]

/-- Associativity / functoriality of `composedProlongationMat`. -/
theorem composedProlongationMat_comp {n : ℕ → ℕ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) {ℓ ℓ' ℓ'' : ℕ} (h₁ : ℓ ≤ ℓ')
    (h₂ : ℓ' ≤ ℓ'') :
    composedProlongationMat P_mat ℓ' ℓ'' h₂ * composedProlongationMat P_mat ℓ ℓ' h₁ =
      composedProlongationMat P_mat ℓ ℓ'' (h₁.trans h₂) := by
  induction ℓ'', h₂ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [composedProlongationMat_step_right P_mat hk (Nat.le_succ_of_le hk), Matrix.mul_assoc, ih,
      ← composedProlongationMat_step_right P_mat (h₁.trans hk) (h₁.trans (Nat.le_succ_of_le hk))]

/-- Left-step factoring of `composedProlongationMat`. -/
theorem composedProlongationMat_step_left {n : ℕ → ℕ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) {ℓ ℓ' : ℕ} (h : ℓ + 1 ≤ ℓ')
    (h' : ℓ ≤ ℓ') :
    composedProlongationMat P_mat ℓ ℓ' h' =
      composedProlongationMat P_mat (ℓ + 1) ℓ' h * P_mat ℓ := by
  have hc := composedProlongationMat_comp P_mat (Nat.le_succ ℓ) h
  rw [composedProlongationMat_succ] at hc; exact hc.symm

/-- Self-composition of `composedRestrictionMat` is the identity matrix. -/
@[simp, grind =] theorem composedRestrictionMat_self {n : ℕ → ℕ}
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) (ℓ : ℕ) (h : ℓ ≤ ℓ) :
    composedRestrictionMat R_mat ℓ ℓ h = 1 := by cases ℓ <;> simp [composedRestrictionMat]

/-- Single-step specialization of `composedRestrictionMat`. -/
@[simp, grind =] theorem composedRestrictionMat_succ {n : ℕ → ℕ}
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) (ℓ : ℕ) (h : ℓ ≤ ℓ + 1) :
    composedRestrictionMat R_mat ℓ (ℓ + 1) h = R_mat ℓ := by simp [composedRestrictionMat]

/-- Right-step recursion for `composedRestrictionMat`. -/
theorem composedRestrictionMat_step_right {n : ℕ → ℕ}
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) {ℓ m : ℕ} (h : ℓ ≤ m) (h' : ℓ ≤ m + 1) :
    composedRestrictionMat R_mat ℓ (m + 1) h' = composedRestrictionMat R_mat ℓ m h * R_mat m := by
  simp [composedRestrictionMat, Nat.ne_of_lt (Nat.lt_succ_of_le h)]

/-- Associativity / functoriality of `composedRestrictionMat`. -/
theorem composedRestrictionMat_comp {n : ℕ → ℕ}
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) {ℓ ℓ' ℓ'' : ℕ} (h₁ : ℓ ≤ ℓ')
    (h₂ : ℓ' ≤ ℓ'') :
    composedRestrictionMat R_mat ℓ ℓ' h₁ * composedRestrictionMat R_mat ℓ' ℓ'' h₂ =
      composedRestrictionMat R_mat ℓ ℓ'' (h₁.trans h₂) := by
  induction ℓ'', h₂ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [composedRestrictionMat_step_right R_mat hk (Nat.le_succ_of_le hk), ← Matrix.mul_assoc, ih,
      ← composedRestrictionMat_step_right R_mat (h₁.trans hk) (h₁.trans (Nat.le_succ_of_le hk))]

/-- Left-step factoring of `composedRestrictionMat`. -/
theorem composedRestrictionMat_step_left {n : ℕ → ℕ}
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) {ℓ ℓ' : ℕ} (h : ℓ + 1 ≤ ℓ')
    (h' : ℓ ≤ ℓ') :
    composedRestrictionMat R_mat ℓ ℓ' h' =
      R_mat ℓ * composedRestrictionMat R_mat (ℓ + 1) ℓ' h := by
  have hc := composedRestrictionMat_comp R_mat (Nat.le_succ ℓ) h
  rw [composedRestrictionMat_succ] at hc; exact hc.symm

/-- Agreement of `composedProlongation` of matrix-induced `stepProlongationCLM` with
`composedProlongationMat`. -/
theorem composedProlongation_stepProlongationCLM {n : ℕ → ℕ}
    {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ} [∀ m, Fact (W m).PosDef]
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ')
    (u : WeightedVec (W ℓ)) :
    (composedProlongation (H := fun m ↦ WeightedVec (W m))
      (fun m ↦ (WeightedVec.stepProlongationCLM P_mat m : _ → _)) ℓ ℓ' h u).toEuclidean =
      (composedProlongationMat P_mat ℓ ℓ' h).toEuclideanLin u.toEuclidean := by
  induction ℓ', h using Nat.le_induction with
  | base => simp [toEuclideanLin, toLpLin_one]
  | succ k hk ih =>
    rw [composedProlongation_step_right _ hk (Nat.le_succ_of_le hk),
      composedProlongationMat_step_right P_mat hk (Nat.le_succ_of_le hk),
      WeightedVec.stepProlongationCLM_def, WeightedVec.matrixCLM_apply, mul_toEuclideanLin_apply,
      ih]

/-- Step-wise Gram-matrix preservation `P_mᵀ W_{m+1} P_m = W_m` lifts to arbitrary composed
prolongations `P_ℓ^{ℓ'}`. -/
theorem composedProlongationMat_transpose_mul_self {n : ℕ → ℕ}
    {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ}
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) {L : ℕ}
    (hstep : ∀ m < L, (P_mat m)ᵀ * W (m + 1) * P_mat m = W m) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ')
    (hL : ℓ' ≤ L) :
    (composedProlongationMat P_mat ℓ ℓ' h)ᵀ * W ℓ' * composedProlongationMat P_mat ℓ ℓ' h =
      W ℓ := by
  induction ℓ', h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [composedProlongationMat_step_right P_mat hk (Nat.le_succ_of_le hk), Matrix.transpose_mul]
    calc ((composedProlongationMat P_mat ℓ k hk)ᵀ * (P_mat k)ᵀ) * W (k + 1) *
          (P_mat k * composedProlongationMat P_mat ℓ k hk)
        = (composedProlongationMat P_mat ℓ k hk)ᵀ * ((P_mat k)ᵀ * W (k + 1) * P_mat k) *
            composedProlongationMat P_mat ℓ k hk := by simp only [Matrix.mul_assoc]
      _ = (composedProlongationMat P_mat ℓ k hk)ᵀ * W k *
            composedProlongationMat P_mat ℓ k hk := by
              rw [hstep k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hL)]
      _ = W ℓ := ih (by omega)

/-- Composed prolongation on `WeightedVec` preserves the weighted Hilbert norm under step-wise
Gram preservation. -/
theorem norm_composedProlongation_stepProlongationCLM_eq {n : ℕ → ℕ}
    {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ} [∀ m, Fact (W m).PosDef]
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ) {L : ℕ}
    (hstep : ∀ m < L, (P_mat m)ᵀ * W (m + 1) * P_mat m = W m) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ')
    (hL : ℓ' ≤ L) (u : WeightedVec (W ℓ)) :
    ‖composedProlongation (H := fun m ↦ WeightedVec (W m))
      (fun m ↦ (WeightedVec.stepProlongationCLM P_mat m : _ → _)) ℓ ℓ' h u‖ = ‖u‖ := by
  have heq : composedProlongation (H := fun m ↦ WeightedVec (W m))
      (fun m ↦ (WeightedVec.stepProlongationCLM P_mat m : _ → _)) ℓ ℓ' h u =
      WeightedVec.matrixCLM (W₀ := W ℓ) (W₁ := W ℓ') (composedProlongationMat P_mat ℓ ℓ' h) u :=
    WeightedVec.ext (composedProlongation_stepProlongationCLM P_mat h u)
  rw [heq]
  exact WeightedVec.norm_matrixCLM_eq_of_transpose_mul_mul
    (composedProlongationMat_transpose_mul_self P_mat hstep h hL) u

/-- Totalized prolongation $P_\ell^{\ell'} : H_\ell \to H_{\ell'}$ defaulting to `0` when
$\ell > \ell'$. -/
def levelProlongation {H : ℕ → Type*} [∀ m, Zero (H m)] (P_step : ∀ m, H m → H (m + 1))
    (ℓ' ℓ : ℕ) : H ℓ → H ℓ' := if h : ℓ ≤ ℓ' then composedProlongation P_step ℓ ℓ' h else 0

/-- Totalized restriction $R_{\ell'}^\ell : H_{\ell'} \to H_\ell$ defaulting to `0` when
$\ell > \ell'$. -/
def levelRestriction {H : ℕ → Type*} [∀ m, Zero (H m)] (R_step : ∀ m, H (m + 1) → H m)
    (ℓ' ℓ : ℕ) : H ℓ' → H ℓ := if h : ℓ ≤ ℓ' then composedRestriction R_step ℓ ℓ' h else 0

/-- Definitional expansion of `levelProlongation`. -/
lemma levelProlongation_def {H : ℕ → Type*} [∀ m, Zero (H m)] (P_step : ∀ m, H m → H (m + 1))
    (ℓ' ℓ : ℕ) :
    levelProlongation P_step ℓ' ℓ =
      if h : ℓ ≤ ℓ' then composedProlongation P_step ℓ ℓ' h else 0 := rfl

/-- Definitional expansion of `levelRestriction`. -/
lemma levelRestriction_def {H : ℕ → Type*} [∀ m, Zero (H m)] (R_step : ∀ m, H (m + 1) → H m)
    (ℓ' ℓ : ℕ) :
    levelRestriction R_step ℓ' ℓ =
      if h : ℓ ≤ ℓ' then composedRestriction R_step ℓ ℓ' h else 0 := rfl

/-- Simplification of `levelProlongation` when $\ell \le \ell'$. -/
@[simp] lemma levelProlongation_of_le {H : ℕ → Type*} [∀ m, Zero (H m)]
    (P_step : ∀ m, H m → H (m + 1)) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    levelProlongation P_step ℓ' ℓ = composedProlongation P_step ℓ ℓ' h := by
  simp [levelProlongation_def, h]

/-- Simplification of `levelRestriction` when $\ell \le \ell'$. -/
@[simp] lemma levelRestriction_of_le {H : ℕ → Type*} [∀ m, Zero (H m)]
    (R_step : ∀ m, H (m + 1) → H m) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') :
    levelRestriction R_step ℓ' ℓ = composedRestriction R_step ℓ ℓ' h := by
  simp [levelRestriction_def, h]

/-- Additivity of `composedProlongation` for linear step maps. -/
theorem composedProlongation_map_add {H : ℕ → Type*} [∀ m, AddCommGroup (H m)]
    [∀ m, Module ℝ (H m)] (P_step : ∀ m, H m →ₗ[ℝ] H (m + 1)) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ')
    (x y : H ℓ) : composedProlongation (fun m ↦ P_step m) ℓ ℓ' h (x + y) =
      composedProlongation (fun m ↦ P_step m) ℓ ℓ' h x +
        composedProlongation (fun m ↦ P_step m) ℓ ℓ' h y := by
  induction ℓ', h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    simp only [composedProlongation_step_right _ hk (Nat.le_succ_of_le hk), ih, map_add]

/-- Scalar homogeneity of `composedProlongation` for linear step maps. -/
theorem composedProlongation_map_smul {H : ℕ → Type*} [∀ m, AddCommGroup (H m)]
    [∀ m, Module ℝ (H m)] (P_step : ∀ m, H m →ₗ[ℝ] H (m + 1)) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ')
    (c : ℝ) (x : H ℓ) : composedProlongation (fun m ↦ P_step m) ℓ ℓ' h (c • x) =
      c • composedProlongation (fun m ↦ P_step m) ℓ ℓ' h x := by
  induction ℓ', h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    simp only [composedProlongation_step_right _ hk (Nat.le_succ_of_le hk), ih, map_smul]

/-- Composed prolongation packaged as an `ℝ`-linear map. -/
def composedProlongationLM {H : ℕ → Type*} [∀ m, AddCommGroup (H m)] [∀ m, Module ℝ (H m)]
    (P_step : ∀ m, H m →ₗ[ℝ] H (m + 1)) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') : H ℓ →ₗ[ℝ] H ℓ' where
  toFun := composedProlongation (fun m ↦ P_step m) ℓ ℓ' h
  map_add' := composedProlongation_map_add P_step h
  map_smul' := composedProlongation_map_smul P_step h

/-- Pointwise evaluation of `composedProlongationLM`. -/
@[simp, grind =] lemma composedProlongationLM_apply {H : ℕ → Type*} [∀ m, AddCommGroup (H m)]
    [∀ m, Module ℝ (H m)] (P_step : ∀ m, H m →ₗ[ℝ] H (m + 1)) {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ')
    (x : H ℓ) :
    composedProlongationLM P_step h x = composedProlongation (fun m ↦ P_step m) ℓ ℓ' h x := rfl

/-- Factored formulation of `mlmcTransferredEstimator` pulling `P_ℓ^L` outside the sample mean at
each level. -/
theorem mlmcTransferredEstimator_eq_factored {Ω : Type*} {H : ℕ → Type*}
    [∀ m, AddCommGroup (H m)] [∀ m, Module ℝ (H m)] (P_step : ∀ m, H m →ₗ[ℝ] H (m + 1))
    (R_step : ∀ m, H (m + 1) → H m) (L : ℕ) (M : ℕ → ℕ) (fTilde : ∀ k, H k → H k)
    (X : ℕ → ℕ → Ω → H L) (ω : Ω) :
    mlmcTransferredEstimator L (fun m ↦ P_step m) R_step M fTilde X ω =
      levelProlongation (fun m ↦ P_step m) L 0
        ((M 0 : ℝ)⁻¹ • ∑ i ∈ Finset.range (M 0), fTilde 0 (levelRestriction R_step L 0 (X 0 i ω))) +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1),
          levelProlongation (fun m ↦ P_step m) L ℓ ((M ℓ : ℝ)⁻¹ • ∑ i ∈ Finset.range (M ℓ),
            (fTilde ℓ (levelRestriction R_step L ℓ (X ℓ i ω)) -
              levelProlongation (fun m ↦ P_step m) ℓ (ℓ - 1)
                (fTilde (ℓ - 1) (levelRestriction R_step L (ℓ - 1) (X ℓ i ω))))) := by
  rw [mlmcTransferredEstimator_eq_split, levelProlongation_of_le _ (Nat.zero_le L),
    levelRestriction_of_le _ (Nat.zero_le L)]
  have h0 : (M 0 : ℝ)⁻¹ • ∑ i ∈ Finset.range (M 0),
        transferredSimulator (fun m ↦ P_step m) R_step L 0 (Nat.zero_le L) (fTilde 0) (X 0 i ω) =
      composedProlongation (fun m ↦ P_step m) 0 L (Nat.zero_le L)
        ((M 0 : ℝ)⁻¹ • ∑ i ∈ Finset.range (M 0),
          fTilde 0 (composedRestriction R_step 0 L (Nat.zero_le L) (X 0 i ω))) := by
    change _ = composedProlongationLM P_step (Nat.zero_le L) _; rw [map_smul, map_sum]; rfl
  refine congrArg₂ (· + ·) h0 (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  rw [Finset.mem_Ico] at hℓ
  have hℓ_le : ℓ ≤ L := Nat.lt_succ_iff.mp hℓ.2
  have hprev_le : ℓ - 1 ≤ L := by omega
  have hprev_ℓ : ℓ - 1 ≤ ℓ := Nat.sub_le ℓ 1
  rw [levelProlongation_of_le _ hℓ_le, levelRestriction_of_le _ hℓ_le,
    levelRestriction_of_le _ hprev_le, levelProlongation_of_le _ hprev_ℓ]
  change (M ℓ : ℝ)⁻¹ • ∑ i ∈ Finset.range (M ℓ), _ = composedProlongationLM P_step hℓ_le _
  rw [map_smul, map_sum]
  refine congrArg ((M ℓ : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [transferredLevelSimulator_of_le _ _ hℓ_le, transferredLevelSimulator_of_le _ _ hprev_le,
    transferredSimulator_def, transferredSimulator_def, map_sub]
  exact congrArg (_ - ·) (composedProlongation_comp (fun m ↦ P_step m) hprev_ℓ hℓ_le _).symm

/-- Matrix-induced factored formulation of `mlmcTransferredEstimator` on `WeightedVec`. -/
theorem mlmcTransferredEstimatorMat_eq_factored {Ω : Type*} {n : ℕ → ℕ}
    {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ} [∀ m, Fact (W m).PosDef]
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) (L : ℕ) (M : ℕ → ℕ)
    (fTilde : ∀ k, WeightedVec (W k) → WeightedVec (W k))
    (X : ℕ → ℕ → Ω → WeightedVec (W L)) (ω : Ω) :
    let P_lm : ∀ m, WeightedVec (W m) →ₗ[ℝ] WeightedVec (W (m + 1)) :=
      fun m ↦ (WeightedVec.stepProlongationCLM P_mat m).toLinearMap
    let R_s : ∀ m, WeightedVec (W (m + 1)) → WeightedVec (W m) :=
      fun m ↦ WeightedVec.stepRestrictionCLM R_mat m
    mlmcTransferredEstimator (H := fun m ↦ WeightedVec (W m)) L (fun m ↦ P_lm m) R_s M fTilde X
        ω =
      levelProlongation (H := fun m ↦ WeightedVec (W m)) (fun m ↦ P_lm m) L 0
        ((M 0 : ℝ)⁻¹ • ∑ i ∈ Finset.range (M 0),
          fTilde 0 (levelRestriction (H := fun m ↦ WeightedVec (W m)) R_s L 0 (X 0 i ω))) +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1),
          levelProlongation (H := fun m ↦ WeightedVec (W m)) (fun m ↦ P_lm m) L ℓ ((M ℓ : ℝ)⁻¹ •
            ∑ i ∈ Finset.range (M ℓ),
              (fTilde ℓ (levelRestriction (H := fun m ↦ WeightedVec (W m)) R_s L ℓ (X ℓ i ω)) -
                levelProlongation (H := fun m ↦ WeightedVec (W m)) (fun m ↦ P_lm m) ℓ (ℓ - 1)
                  (fTilde (ℓ - 1) (levelRestriction (H := fun m ↦ WeightedVec (W m))
                    R_s L (ℓ - 1) (X ℓ i ω))))) :=
  mlmcTransferredEstimator_eq_factored (H := fun m ↦ WeightedVec (W m))
    (fun m ↦ (WeightedVec.stepProlongationCLM P_mat m).toLinearMap)
    (fun m ↦ WeightedVec.stepRestrictionCLM R_mat m) L M fTilde X ω

/-- Factored formulation of `fmlmcEstimator` pulling filtered prolongations outside each level
sample mean. -/
theorem fmlmcEstimator_eq_factored {Ω : Type*} {H : ℕ → Type*}
    [∀ m, AddCommGroup (H m)] [∀ m, Module ℝ (H m)] (S_pre S_post : ∀ ℓ, H ℓ →ₗ[ℝ] H ℓ)
    (P_step : ∀ m, H m →ₗ[ℝ] H (m + 1)) (R_step : ∀ m, H (m + 1) →ₗ[ℝ] H m) (L : ℕ)
    (M : ℕ → ℕ) (fTilde : ∀ k, H k → H k) (X : ℕ → ℕ → Ω → H L) (ω : Ω) :
    let P_fLM : ∀ m, H m →ₗ[ℝ] H (m + 1) := fun m ↦ (S_post (m + 1)).comp (P_step m)
    let R_f := filteredStepRestriction (fun ℓ ↦ S_pre ℓ) (fun m ↦ R_step m)
    fmlmcEstimator L (fun ℓ ↦ S_pre ℓ) (fun ℓ ↦ S_post ℓ) (fun m ↦ P_step m) (fun m ↦ R_step m)
        M fTilde X ω =
      levelProlongation (fun m ↦ P_fLM m) L 0
        ((M 0 : ℝ)⁻¹ • ∑ i ∈ Finset.range (M 0), fTilde 0 (levelRestriction R_f L 0 (X 0 i ω))) +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1),
          levelProlongation (fun m ↦ P_fLM m) L ℓ ((M ℓ : ℝ)⁻¹ • ∑ i ∈ Finset.range (M ℓ),
            (fTilde ℓ (levelRestriction R_f L ℓ (X ℓ i ω)) -
              levelProlongation (fun m ↦ P_fLM m) ℓ (ℓ - 1)
                (fTilde (ℓ - 1) (levelRestriction R_f L (ℓ - 1) (X ℓ i ω))))) := by
  rw [fmlmcEstimator_def]
  exact mlmcTransferredEstimator_eq_factored (fun m ↦ (S_post (m + 1)).comp (P_step m))
    (filteredStepRestriction (fun ℓ ↦ S_pre ℓ) (fun m ↦ R_step m)) L M fTilde X ω

/-- Matrix-induced factored formulation of `fmlmcEstimator` on `WeightedVec`. -/
theorem fmlmcEstimatorMat_eq_factored {Ω : Type*} {n : ℕ → ℕ}
    {W : ∀ m, Matrix (Fin (n m)) (Fin (n m)) ℝ} [∀ m, Fact (W m).PosDef]
    (S_pre_mat S_post_mat : ∀ ℓ, Matrix (Fin (n ℓ)) (Fin (n ℓ)) ℝ)
    (P_mat : ∀ m, Matrix (Fin (n (m + 1))) (Fin (n m)) ℝ)
    (R_mat : ∀ m, Matrix (Fin (n m)) (Fin (n (m + 1))) ℝ) (L : ℕ) (M : ℕ → ℕ)
    (fTilde : ∀ k, WeightedVec (W k) → WeightedVec (W k))
    (X : ℕ → ℕ → Ω → WeightedVec (W L)) (ω : Ω) :
    let S_pre_lm : ∀ ℓ, WeightedVec (W ℓ) →ₗ[ℝ] WeightedVec (W ℓ) :=
      fun ℓ ↦ (WeightedVec.matrixCLM (W₀ := W ℓ) (W₁ := W ℓ) (S_pre_mat ℓ)).toLinearMap
    let S_post_lm : ∀ ℓ, WeightedVec (W ℓ) →ₗ[ℝ] WeightedVec (W ℓ) :=
      fun ℓ ↦ (WeightedVec.matrixCLM (W₀ := W ℓ) (W₁ := W ℓ) (S_post_mat ℓ)).toLinearMap
    let P_lm : ∀ m, WeightedVec (W m) →ₗ[ℝ] WeightedVec (W (m + 1)) :=
      fun m ↦ (WeightedVec.stepProlongationCLM P_mat m).toLinearMap
    let R_lm : ∀ m, WeightedVec (W (m + 1)) →ₗ[ℝ] WeightedVec (W m) :=
      fun m ↦ (WeightedVec.stepRestrictionCLM R_mat m).toLinearMap
    let P_fLM : ∀ m, WeightedVec (W m) →ₗ[ℝ] WeightedVec (W (m + 1)) :=
      fun m ↦ (S_post_lm (m + 1)).comp (P_lm m)
    let R_f := filteredStepRestriction (H := fun m ↦ WeightedVec (W m))
      (fun ℓ ↦ S_pre_lm ℓ) (fun m ↦ R_lm m)
    fmlmcEstimator (H := fun m ↦ WeightedVec (W m)) L (fun ℓ ↦ S_pre_lm ℓ) (fun ℓ ↦ S_post_lm ℓ)
        (fun m ↦ P_lm m) (fun m ↦ R_lm m) M fTilde X ω =
      levelProlongation (H := fun m ↦ WeightedVec (W m)) (fun m ↦ P_fLM m) L 0
        ((M 0 : ℝ)⁻¹ • ∑ i ∈ Finset.range (M 0),
          fTilde 0 (levelRestriction (H := fun m ↦ WeightedVec (W m)) R_f L 0 (X 0 i ω))) +
        ∑ ℓ ∈ Finset.Ico 1 (L + 1),
          levelProlongation (H := fun m ↦ WeightedVec (W m)) (fun m ↦ P_fLM m) L ℓ ((M ℓ : ℝ)⁻¹ •
            ∑ i ∈ Finset.range (M ℓ),
              (fTilde ℓ (levelRestriction (H := fun m ↦ WeightedVec (W m)) R_f L ℓ (X ℓ i ω)) -
                levelProlongation (H := fun m ↦ WeightedVec (W m)) (fun m ↦ P_fLM m) ℓ (ℓ - 1)
                  (fTilde (ℓ - 1) (levelRestriction (H := fun m ↦ WeightedVec (W m))
                    R_f L (ℓ - 1) (X ℓ i ω))))) :=
  fmlmcEstimator_eq_factored (H := fun m ↦ WeightedVec (W m))
    (fun ℓ ↦ (WeightedVec.matrixCLM (W₀ := W ℓ) (W₁ := W ℓ) (S_pre_mat ℓ)).toLinearMap)
    (fun ℓ ↦ (WeightedVec.matrixCLM (W₀ := W ℓ) (W₁ := W ℓ) (S_post_mat ℓ)).toLinearMap)
    (fun m ↦ (WeightedVec.stepProlongationCLM P_mat m).toLinearMap)
    (fun m ↦ (WeightedVec.stepRestrictionCLM R_mat m).toLinearMap) L M fTilde X ω

end LinearMatrixTransfer

/-! ### Concrete two-level Rademacher non-vacuity witness -/

section Witnesses

open Matrix

/-- Coarse 2-cell uniform Gram matrix `(2 : ℝ)⁻¹ • 1`. -/
noncomputable def W0_witness : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • 1

/-- Definitional expansion of `W0_witness`. -/
lemma W0_witness_def : W0_witness = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Fine 4-cell uniform Gram matrix `(4 : ℝ)⁻¹ • 1`. -/
noncomputable def W1_witness : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℝ)⁻¹ • 1

/-- Definitional expansion of `W1_witness`. -/
lemma W1_witness_def : W1_witness = (4 : ℝ)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ) := rfl

private lemma W0_witness_posDef : W0_witness.PosDef := by
  rw [show W0_witness = diagonal (fun _ ↦ (2 : ℝ)⁻¹) by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W0_witness_def]]
  exact PosDef.diagonal fun _ ↦ by norm_num

private lemma W1_witness_posDef : W1_witness.PosDef := by
  rw [show W1_witness = diagonal (fun _ ↦ (4 : ℝ)⁻¹) by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W1_witness_def]]
  exact PosDef.diagonal fun _ ↦ by norm_num

scoped instance instFactW0WitnessPosDef : Fact W0_witness.PosDef := ⟨W0_witness_posDef⟩
scoped instance instFactW1WitnessPosDef : Fact W1_witness.PosDef := ⟨W1_witness_posDef⟩

/-- Piecewise-constant prolongation matrix from 2 coarse cells to 4 fine cells. -/
def P0_witness : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 / 2 = j.1 then 1 else 0

/-- Definitional expansion of `P0_witness`. -/
lemma P0_witness_def :
    P0_witness = Matrix.of fun i j ↦ if i.1 / 2 = j.1 then 1 else 0 := rfl

/-- Average restriction matrix `(2 : ℝ)⁻¹ • P0_witnessᵀ` from 4 fine cells to 2 coarse cells. -/
noncomputable def R0_witness : Matrix (Fin 2) (Fin 4) ℝ := (2 : ℝ)⁻¹ • P0_witnessᵀ

/-- Definitional expansion of `R0_witness`. -/
lemma R0_witness_def : R0_witness = (2 : ℝ)⁻¹ • P0_witnessᵀ := rfl

/-- Gram preservation `P0_witnessᵀ * W1_witness * P0_witness = W0_witness`. -/
theorem P0_witness_transpose_mul_W1_mul_P0 :
    P0_witnessᵀ * W1_witness * P0_witness = W0_witness := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P0_witness_def, W0_witness_def, W1_witness_def, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

/-- Left-inverse identity `R0_witness * P0_witness = 1`. -/
theorem R0_witness_mul_P0_witness : R0_witness * P0_witness = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P0_witness_def, R0_witness_def, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Norm preservation of `P0_witness` as a continuous linear map between weighted spaces. -/
theorem norm_matrixCLM_P0_witness (u : WeightedVec W0_witness) :
    ‖WeightedVec.matrixCLM (W₀ := W0_witness) (W₁ := W1_witness) P0_witness u‖ = ‖u‖ :=
  WeightedVec.norm_matrixCLM_eq_of_transpose_mul_mul P0_witness_transpose_mul_W1_mul_P0 u

/-- Symmetric Bernoulli (Rademacher) probability measure on `Bool`. -/
noncomputable def radBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

/-- Product Rademacher probability measure on `Bool × Bool`. -/
noncomputable def witnessMeasure : Measure (Bool × Bool) := radBoolMeasure.prod radBoolMeasure

/-- Definitional expansion of `witnessMeasure`. -/
lemma witnessMeasure_def : witnessMeasure = radBoolMeasure.prod radBoolMeasure := rfl

scoped instance instIsProbabilityMeasureRadBoolMeasure : IsProbabilityMeasure radBoolMeasure := by
  refine ⟨?_⟩
  simp only [radBoolMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ENNReal.inv_two_add_inv_two]

scoped instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure :=
  Measure.prod.instIsProbabilityMeasure _ _

private lemma witnessMeasure_singleton (ω : Bool × Bool) :
    (witnessMeasure {ω}).toReal = (4 : ℝ)⁻¹ := by
  have h1 : radBoolMeasure {ω.1} = (2 : ℝ≥0∞)⁻¹ := by cases ω.1 <;> simp [radBoolMeasure]
  have h2 : radBoolMeasure {ω.2} = (2 : ℝ≥0∞)⁻¹ := by cases ω.2 <;> simp [radBoolMeasure]
  rw [witnessMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod, h1, h2,
    ENNReal.toReal_mul]
  norm_num

private lemma rad_integral_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (u : H) :
    ∫ ω : Bool × Bool, (if ω.1 then (1 : ℝ) else -1) • u ∂witnessMeasure = 0 := by
  rw [integral_fintype]
  · simp only [Measure.real, witnessMeasure_singleton, Fintype.sum_prod_type, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, one_smul, neg_smul, smul_neg]
    abel
  · exact Integrable.of_finite

private lemma rad_hilbertVariance_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (u : H) :
    hilbertVariance (fun ω : Bool × Bool ↦ (if ω.1 then (1 : ℝ) else -1) • u) witnessMeasure =
      ‖u‖ ^ 2 := by
  rw [hilbertVariance_apply, rad_integral_zero]
  have hpt : ∀ ω : Bool × Bool, ‖(if ω.1 then (1 : ℝ) else -1) • u - 0‖ ^ 2 = ‖u‖ ^ 2 := by
    intro ω; rw [sub_zero, norm_smul, Real.norm_eq_abs, mul_pow]
    have hrad : |(if ω.1 then (1 : ℝ) else -1)| ^ 2 = 1 := by cases ω.1 <;> simp
    rw [hrad, one_mul]
  simp_rw [hpt]; simp [integral_const]

/-- Two-level orthogonal Rademacher witness verifying coarse projection variance `1/8`, detail
variance `1/8`, and independence of level-wise Rademacher inputs. -/
theorem two_level_rademacher_variance_witness :
    let v_ref : WeightedVec W1_witness := ⟨WithLp.toLp 2 ![1, 0, 0, 0]⟩
    let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
    let X_ref : Bool × Bool → WeightedVec W1_witness := fun ω ↦ rad ω.1 • v_ref
    let P_op := WeightedVec.matrixCLM (W₀ := W0_witness) (W₁ := W1_witness) P0_witness
    let R_op := WeightedVec.matrixCLM (W₀ := W1_witness) (W₁ := W0_witness) R0_witness
    let coarseProj : WeightedVec W1_witness → WeightedVec W1_witness := fun x ↦ P_op (R_op x)
    hilbertVariance (fun ω ↦ coarseProj (X_ref ω)) witnessMeasure = (8 : ℝ)⁻¹ ∧
      hilbertVariance (fun ω ↦ X_ref ω - coarseProj (X_ref ω)) witnessMeasure = (8 : ℝ)⁻¹ ∧
      IndepFun (fun ω : Bool × Bool ↦ rad ω.1 • v_ref)
        (fun ω : Bool × Bool ↦ rad ω.2 • v_ref) witnessMeasure := by
  intro v_ref rad X_ref P_op R_op coarseProj
  have hRv : R_op v_ref = ⟨WithLp.toLp 2 ![2⁻¹, 0]⟩ := by
    ext i; change (R0_witness *ᵥ v_ref.toEuclidean.ofLp) i = _
    fin_cases i <;> simp [R0_witness_def, P0_witness_def, v_ref, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
  have hPR : coarseProj v_ref = ⟨WithLp.toLp 2 ![2⁻¹, 2⁻¹, 0, 0]⟩ := by
    dsimp only [coarseProj]; rw [hRv]; ext i; change (P0_witness *ᵥ ![2⁻¹, 0]) i = _
    fin_cases i <;> simp [P0_witness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnorm0 : ‖coarseProj v_ref‖ ^ 2 = (8 : ℝ)⁻¹ := by
    rw [hPR, ← real_inner_self_eq_norm_sq, WeightedVec.inner_eq, weightedInner_apply]
    simp [W1_witness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  have hsub : v_ref - coarseProj v_ref = ⟨WithLp.toLp 2 ![2⁻¹, -2⁻¹, 0, 0]⟩ := by
    rw [hPR]; ext i; fin_cases i <;> simp [v_ref]; norm_num
  have hnorm1 : ‖v_ref - coarseProj v_ref‖ ^ 2 = (8 : ℝ)⁻¹ := by
    rw [hsub, ← real_inner_self_eq_norm_sq, WeightedVec.inner_eq, weightedInner_apply]
    simp [W1_witness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  have h0 : (fun ω : Bool × Bool ↦ coarseProj (X_ref ω)) =
      fun ω ↦ (if ω.1 then (1 : ℝ) else -1) • coarseProj v_ref := by
    funext ω; dsimp only [X_ref, coarseProj]; rw [map_smul, map_smul]
  have h1 : (fun ω : Bool × Bool ↦ X_ref ω - coarseProj (X_ref ω)) =
      fun ω ↦ (if ω.1 then (1 : ℝ) else -1) • (v_ref - coarseProj v_ref) := by
    funext ω; dsimp only [X_ref, coarseProj]; rw [map_smul, map_smul, ← smul_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, rad_hilbertVariance_eq, hnorm0]
  · rw [h1, rad_hilbertVariance_eq, hnorm1]
  · exact indepFun_prod (μ := radBoolMeasure) (ν := radBoolMeasure)
      (measurable_of_countable (fun b ↦ rad b • v_ref))
      (measurable_of_countable (fun b ↦ rad b • v_ref))

end Witnesses

end Papers.arxiv_2311_06069
