module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutian Tao, Eftychios Sifakis, "A Symmetric
   Multigrid-Preconditioned Krylov Subspace Solver for Stokes Equations", arXiv:2312.10615,
   https://arxiv.org/abs/2312.10615, DOI: https://doi.org/10.1016/j.camwa.2024.08.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Stationary Linear Iterations and Symmetrized Smoother Operators

This module formalizes the stationary linear iteration formulas, two-sweep symmetrized relaxation
operators, and Neumann-series smoother polynomial symmetry results used in the multigrid
preconditioner analysis of Tao and Sifakis (`arXiv:2312.10615`), proved under standard Lean axioms.

## Main declarations

- `affineIter`: the affine stationary iteration `x^{(k+1)} = A *ᵥ x^{(k)} + b` from initial vector
  `x₀`, with `@[simp]` lemmas `affineIter_zero_steps` and `affineIter_succ`.
- `affineIter_eq`: closed-form expansion
  `affineIter A b x₀ n = A ^ n *ᵥ x₀ + (∑ i ∈ Finset.range n, A ^ i) *ᵥ b`.
- `affineIter_zero_init`: specialization `affineIter A b 0 n = (∑ i ∈ Finset.range n, A ^ i) *ᵥ b`.
- `residualStep`: single residual-correction sweep `x + S *ᵥ (b - L *ᵥ x)` and its affine form
  `residualStep_eq_affineIter_one`.
- `symmetrizedOperator`: two-sweep composite operator `S₁ + S₂ - S₂ * L * S₁`, together with
  `residualStep_comp` and `isSymm_symmetrizedOperator`.
- `neumannPrecondOp`: `n`-step Neumann-series preconditioner
  `∑ i ∈ Finset.range n, (1 - P * L) ^ i * P`, with `affineIter_residualStep_zero_init`,
  `affineIter_residualStep_eq`, binomial expansion `one_sub_mul_pow_mul_right_eq_sum`, and
  symmetry theorems `isSymm_neg_mul_pow_mul_right`, `isSymm_one_sub_mul_pow_mul_right`,
  `isSymm_neumannPrecondOp`, and `one_sub_mul_pow_mul_neumannPrecondOp_comm`.

## Source correspondence

- `MGPSQMR.tex` (`arXiv:2312.10615`):
  - `\label{eq:relaxation}`: `residualStep` and `residualStep_eq_affineIter_one`.
  - `\label{lemma1}`: `affineIter_zero_init`.
  - `\label{lemma2}`: `affineIter_eq`.
  - `\label{eq:SDGS}` and `\label{eq:SMV}`: `symmetrizedOperator`, `residualStep_comp`, and
    `isSymm_symmetrizedOperator`.
  - `\label{sec:pDGS}`, and `\label{sec:pVDV}`:
    `neumannPrecondOp`, `affineIter_residualStep_zero_init`, `affineIter_residualStep_eq`,
    `isSymm_neg_mul_pow_mul_right`, `one_sub_mul_pow_mul_right_eq_sum`,
    `isSymm_one_sub_mul_pow_mul_right`, `isSymm_neumannPrecondOp`, and
    `one_sub_mul_pow_mul_neumannPrecondOp_comm`.

## Formalization Notes

Two minor typographical slips appear in the compiled appendices of `MGPSQMR.tex`
(`arXiv:2312.10615`) and are corrected in the formal statements here:
1. In `\label{theorem1}`–`\label{theorem4}`, the main statement prints
   `x^{(n)} = C x^{(0)}` where `x^{(0)} = 0`; as shown in the derivations immediately following
   each theorem, the linear action on the right-hand side is `x^{(n)} = C b`.
2. In `\label{sec:pDGS}`–`\label{sec:pVDV}`, the binomial expansion of `(I - P L)^i P` prints the
   inner summand with exponent `(-P L)^i P` instead of `(-P L)^j P`.
-/

public section

namespace Papers.arxiv_2312_10615

open scoped Matrix

private theorem isSymm_sum {I R ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix I I R) (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section BasicIteration

variable {I R : Type*} [Fintype I] [CommRing R]

/-- Stationary affine iteration `x^{(k+1)} = A *ᵥ x^{(k)} + b` starting from `x₀`. -/
@[expose] def affineIter (A : Matrix I I R) (b x₀ : I → R) : ℕ → (I → R)
  | 0 => x₀
  | k + 1 => A *ᵥ affineIter A b x₀ k + b

/-- Zero-step evaluation of `affineIter`. -/
@[simp, grind =]
theorem affineIter_zero_steps (A : Matrix I I R) (b x₀ : I → R) :
    affineIter A b x₀ 0 = x₀ :=
  rfl

/-- Recursive step equation of `affineIter`. -/
@[simp, grind =]
theorem affineIter_succ (A : Matrix I I R) (b x₀ : I → R) (k : ℕ) :
    affineIter A b x₀ (k + 1) = A *ᵥ affineIter A b x₀ k + b :=
  rfl

/-- Single residual-correction relaxation sweep `x + S *ᵥ (b - L *ᵥ x)`. -/
@[expose] def residualStep (L S : Matrix I I R) (b x : I → R) : I → R :=
  x + S *ᵥ (b - L *ᵥ x)

/-- Unapplied definitional equation for `residualStep`. -/
theorem residualStep_def :
    (residualStep (I := I) (R := R)) = fun L S b x ↦ x + S *ᵥ (b - L *ᵥ x) :=
  rfl

/-- Applied evaluation of `residualStep`. -/
@[simp, grind =]
theorem residualStep_apply (L S : Matrix I I R) (b x : I → R) :
    residualStep L S b x = x + S *ᵥ (b - L *ᵥ x) :=
  rfl

/-- Effective operator `S₁ + S₂ - S₂ * L * S₁` of two successive relaxation sweeps. -/
@[expose] def symmetrizedOperator (L S₁ S₂ : Matrix I I R) : Matrix I I R :=
  S₁ + S₂ - S₂ * L * S₁

/-- Unapplied definitional equation for `symmetrizedOperator`. -/
theorem symmetrizedOperator_def :
    (symmetrizedOperator (I := I) (R := R)) = fun L S₁ S₂ ↦ S₁ + S₂ - S₂ * L * S₁ :=
  rfl

/-- Applied evaluation of `symmetrizedOperator`. -/
@[simp, grind =]
theorem symmetrizedOperator_apply (L S₁ S₂ : Matrix I I R) :
    symmetrizedOperator L S₁ S₂ = S₁ + S₂ - S₂ * L * S₁ :=
  rfl

/-- Composition of two residual-correction sweeps equals a single sweep with
`symmetrizedOperator L S₁ S₂`. -/
theorem residualStep_comp (L S₁ S₂ : Matrix I I R) (b x : I → R) :
    residualStep L S₂ b (residualStep L S₁ b x) =
      residualStep L (symmetrizedOperator L S₁ S₂) b x := by
  rw [residualStep_apply, residualStep_apply, residualStep_apply, symmetrizedOperator_apply]
  have hr : b - L *ᵥ (x + S₁ *ᵥ (b - L *ᵥ x)) =
      (b - L *ᵥ x) - L *ᵥ (S₁ *ᵥ (b - L *ᵥ x)) := by
    rw [Matrix.mulVec_add, ← sub_sub]
  rw [hr]
  generalize b - L *ᵥ x = r
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc,
    Matrix.sub_mulVec, Matrix.add_mulVec]
  abel

/-- Symmetry of the two-sweep operator `symmetrizedOperator L S₁ S₁ᵀ` when `L` is symmetric. -/
theorem isSymm_symmetrizedOperator {L S₁ : Matrix I I R} (hL : L.IsSymm) :
    (symmetrizedOperator L S₁ S₁ᵀ).IsSymm := by
  change (symmetrizedOperator L S₁ S₁ᵀ)ᵀ = symmetrizedOperator L S₁ S₁ᵀ
  rw [symmetrizedOperator_apply, Matrix.transpose_sub, Matrix.transpose_add,
    Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hL.eq, mul_assoc, add_comm S₁ᵀ S₁]

end BasicIteration

section UnitalIteration

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Closed-form formula for `n` steps of an affine stationary iteration. -/
theorem affineIter_eq (A : Matrix I I R) (b x₀ : I → R) (n : ℕ) :
    affineIter A b x₀ n = A ^ n *ᵥ x₀ + (∑ i ∈ Finset.range n, A ^ i) *ᵥ b := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [affineIter_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ', pow_zero, Matrix.add_mulVec, Matrix.one_mulVec]
    have hsum : (∑ i ∈ Finset.range n, A ^ (i + 1)) *ᵥ b =
        A *ᵥ ((∑ i ∈ Finset.range n, A ^ i) *ᵥ b) := by
      have hpow : (∑ i ∈ Finset.range n, A ^ (i + 1)) = A * ∑ i ∈ Finset.range n, A ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
      rw [hpow, Matrix.mulVec_mulVec]
    rw [hsum]
    abel

/-- Closed-form formula for `n` steps of an affine stationary iteration from zero initial state. -/
theorem affineIter_zero_init (A : Matrix I I R) (b : I → R) (n : ℕ) :
    affineIter A b 0 n = (∑ i ∈ Finset.range n, A ^ i) *ᵥ b := by
  rw [affineIter_eq, Matrix.mulVec_zero, zero_add]

/-- Affine iteration form `(1 - S * L) *ᵥ x + S *ᵥ b` of `residualStep`. -/
theorem residualStep_eq_affineIter_one (L S : Matrix I I R) (b x : I → R) :
    residualStep L S b x = (1 - S * L) *ᵥ x + S *ᵥ b := by
  rw [residualStep_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec]
  abel

/-- Accumulated `n`-step Neumann-series smoother preconditioner
`∑ i ∈ Finset.range n, (1 - P * L) ^ i * P`. -/
@[expose] def neumannPrecondOp (P L : Matrix I I R) (n : ℕ) : Matrix I I R :=
  ∑ i ∈ Finset.range n, (1 - P * L) ^ i * P

/-- Unapplied definitional equation for `neumannPrecondOp`. -/
theorem neumannPrecondOp_def :
    (neumannPrecondOp (I := I) (R := R)) =
      fun P L n ↦ ∑ i ∈ Finset.range n, (1 - P * L) ^ i * P :=
  rfl

/-- Applied evaluation of `neumannPrecondOp`. -/
theorem neumannPrecondOp_apply (P L : Matrix I I R) (n : ℕ) :
    neumannPrecondOp P L n = ∑ i ∈ Finset.range n, (1 - P * L) ^ i * P :=
  rfl

/-- Zero-step evaluation of `neumannPrecondOp`. -/
@[simp, grind =]
theorem neumannPrecondOp_zero (P L : Matrix I I R) :
    neumannPrecondOp P L 0 = 0 := by
  simp [neumannPrecondOp]

/-- Step recurrence for `neumannPrecondOp`. -/
theorem neumannPrecondOp_succ (P L : Matrix I I R) (n : ℕ) :
    neumannPrecondOp P L (n + 1) = neumannPrecondOp P L n + (1 - P * L) ^ n * P := by
  simp [neumannPrecondOp, Finset.sum_range_succ]

/-- `n` steps of residual relaxation with preconditioner `P` from zero initial state act via
`neumannPrecondOp P L n` (`\label{sec:pDGS}`–`\label{sec:pMV}`). -/
theorem affineIter_residualStep_zero_init (L P : Matrix I I R) (b : I → R) (n : ℕ) :
    affineIter (1 - P * L) (P *ᵥ b) 0 n = neumannPrecondOp P L n *ᵥ b := by
  rw [affineIter_zero_init, neumannPrecondOp_apply, Matrix.mulVec_mulVec, Finset.sum_mul]

/-- `n` steps of residual relaxation with preconditioner `P` from arbitrary initial state `x₀`. -/
theorem affineIter_residualStep_eq (L P : Matrix I I R) (b x₀ : I → R) (n : ℕ) :
    affineIter (1 - P * L) (P *ᵥ b) x₀ n =
      (1 - P * L) ^ n *ᵥ x₀ + neumannPrecondOp P L n *ᵥ b := by
  rw [affineIter_eq, neumannPrecondOp_apply, Matrix.mulVec_mulVec, Finset.sum_mul]

/-- Symmetry of the monomial `(-(P * L)) ^ j * P` when both `P` and `L` are symmetric
(`\label{sec:pDGS}`–`\label{sec:pMV}`). -/
theorem isSymm_neg_mul_pow_mul_right {P L : Matrix I I R} (hP : P.IsSymm) (hL : L.IsSymm)
    (j : ℕ) : ((-(P * L)) ^ j * P).IsSymm := by
  induction j with
  | zero =>
    simpa using hP
  | succ j ih =>
    change ((-(P * L)) ^ (j + 1) * P)ᵀ = (-(P * L)) ^ (j + 1) * P
    change ((-(P * L)) ^ j * P)ᵀ = (-(P * L)) ^ j * P at ih
    have hcomm : (-(P * L)) ^ j * (P * L) = (P * L) * (-(P * L)) ^ j :=
      ((Commute.refl (P * L)).neg_left.pow_left j).eq
    rw [pow_succ', mul_assoc, Matrix.transpose_mul, ih, Matrix.transpose_neg,
      Matrix.transpose_mul, hL.eq, hP.eq, mul_neg, neg_mul,
      ← mul_assoc ((-(P * L)) ^ j * P) L P, mul_assoc ((-(P * L)) ^ j) P L,
      hcomm, mul_assoc (P * L)]

/-- Binomial expansion of `(1 - P * L) ^ i * P` in powers of `-(P * L)`
(`\label{sec:pDGS}`–`\label{sec:pMV}`). -/
theorem one_sub_mul_pow_mul_right_eq_sum (P L : Matrix I I R) (i : ℕ) :
    (1 - P * L) ^ i * P =
      ∑ j ∈ Finset.range (i + 1), (Nat.choose i j : R) • ((-(P * L)) ^ j * P) := by
  have hsub : 1 - P * L = -(P * L) + 1 := by
    rw [sub_eq_add_neg, add_comm]
  rw [hsub, (Commute.one_right (-(P * L))).add_pow i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, ← nsmul_eq_mul', smul_mul_assoc, Nat.cast_smul_eq_nsmul]

/-- Symmetry of `(1 - P * L) ^ i * P` when `P` and `L` are symmetric
(`\label{sec:pDGS}`–`\label{sec:pMV}`). -/
theorem isSymm_one_sub_mul_pow_mul_right {P L : Matrix I I R} (hP : P.IsSymm) (hL : L.IsSymm)
    (i : ℕ) : ((1 - P * L) ^ i * P).IsSymm := by
  rw [one_sub_mul_pow_mul_right_eq_sum]
  refine isSymm_sum (Finset.range (i + 1)) _ fun j _ ↦ ?_
  exact (isSymm_neg_mul_pow_mul_right hP hL j).smul (Nat.choose i j : R)

/-- Symmetry of the `n`-step Neumann-series preconditioner `neumannPrecondOp P L n` when `P` and
`L` are symmetric (`\label{sec:pDGS}`–`\label{sec:pMV}`). -/
theorem isSymm_neumannPrecondOp {P L : Matrix I I R} (hP : P.IsSymm) (hL : L.IsSymm) (n : ℕ) :
    (neumannPrecondOp P L n).IsSymm := by
  rw [neumannPrecondOp_apply]
  exact isSymm_sum (Finset.range n) _ fun i _ ↦ isSymm_one_sub_mul_pow_mul_right hP hL i

/-- Symmetry of the coupled product `(1 - P * L) ^ n * neumannPrecondOp P L n` appearing in the
two-level symmetric Vanka–distributive smoother composition. -/
theorem one_sub_mul_pow_mul_neumannPrecondOp_comm {P L : Matrix I I R} (hP : P.IsSymm)
    (hL : L.IsSymm) (n : ℕ) :
    ((1 - P * L) ^ n * neumannPrecondOp P L n).IsSymm := by
  rw [neumannPrecondOp_apply, Finset.mul_sum]
  refine isSymm_sum (Finset.range n) _ fun i _ ↦ ?_
  rw [← mul_assoc, ← pow_add]
  exact isSymm_one_sub_mul_pow_mul_right hP hL (n + i)

end UnitalIteration

end Papers.arxiv_2312_10615
