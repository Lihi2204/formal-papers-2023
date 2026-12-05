module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpon Jairuk, Sikarin Yoo-Kong,
   "One-parameter discrete-time Calogero-Moser system", arXiv:2305.18168 (v1),
   https://arxiv.org/abs/2305.18168v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_18168.LaxSystem
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical r-matrix analysis for the one-parameter discrete-time Calogero–Moser system

This module formalizes Section 4 of Umpon Jairuk and Sikarin Yoo-Kong,
*One-parameter discrete-time Calogero-Moser system* (`arXiv:2305.18168v1`), together with the
exact Avan–Talon classical r-matrix identity for the standard rational Calogero–Moser Lax
matrix and counterexamples to the deformed r-matrix relation `\label{OCM}`.

## Main declarations

- `kronLeft`, `kronRight`, `commutator`, `tensorSwap`: matrix Kronecker embeddings,
  commutator, and tensor-factor swap.
- `standardCMLaxMatrix`, `spatialLaxAlt`: the standard rational Calogero–Moser Lax matrix and
  the literal `\label{OCM143}` spatial Lax matrix.
- `canonicalPoissonBracket`, `matrixPoissonTensor`: coordinate-wise canonical Poisson
  bracket `{f, g}` and tensor-product bracket `{A ⊗, B}` via Mathlib `deriv`.
- `avanTalonRMatrix`, `deformedRMatrix`: the Avan–Talon dynamical `r_{12}` matrix and its
  `λ`-deformed analogue.
- `standardCMLax_rMatrix_identity`: exact proof of `{L ⊗, L} = [r_{12}, L ⊗ 1] - [r_{21}, 1 ⊗ L]`
  for all `N`.
- `literal_ocm142_fails_for_nonSkew`, `literal_ocm142_fails_all_N`,
  `poissonTensor_spatialLax_eq_zero`, `deformedRMatrix_ocm_fails`,
  `spatialLaxAlt_ne_spatialLaxMatrix`, `fakeLax_trace_sq_nonconserved_corollary`:
  disproofs of `\label{OCM142}` and `\label{OCM}`, separation of `\label{OCM143}` from
  `\label{OCM111}`, and confirmation of `main.tex:681` that `Tr(L_λ^2)` is not conserved.

## Source correspondence

- `main.tex`, Section 4 (Eqs. `\label{OCM143}`).

## Formalization Notes

- Eq. `\label{OCM143}` prints `-` on the off-diagonal instead of `+` from `\label{OCM111}`
  (`spatialLaxAlt_ne_spatialLaxMatrix`).
- Eq. `\label{OCM142}` uses `r_{12}` in both commutators instead of `r_{21}` in the second
  (`literal_ocm142_fails_for_nonSkew`, `literal_ocm142_fails_all_N`).
- Eq. `\label{OCM}` fails identically because `L_λ` is independent of momenta `P`, so
  `{L_λ ⊗, L_λ} = 0` (`poissonTensor_spatialLax_eq_zero`) while the commutator RHS is nonzero
  (`deformedRMatrix_ocm_fails`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_18168

open scoped Kronecker

section Definitions

/-- Left Kronecker embedding `A ⊗ 1`. -/
def kronLeft {K : Type*} [MulZeroOneClass K] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  A ⊗ₖ (1 : Matrix (Fin N) (Fin N) K)

theorem kronLeft_def {K : Type*} [MulZeroOneClass K] {N : ℕ} (A : Matrix (Fin N) (Fin N) K) :
    kronLeft A = A ⊗ₖ (1 : Matrix (Fin N) (Fin N) K) := by rfl

@[simp]
theorem kronLeft_apply {K : Type*} [MulZeroOneClass K] {N : ℕ}
    (A : Matrix (Fin N) (Fin N) K) (p q : Fin N × Fin N) :
    kronLeft A p q = if p.2 = q.2 then A p.1 q.1 else 0 := by
  rw [kronLeft_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Right Kronecker embedding `1 ⊗ B`. -/
def kronRight {K : Type*} [MulZeroOneClass K] {N : ℕ} (B : Matrix (Fin N) (Fin N) K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K := (1 : Matrix (Fin N) (Fin N) K) ⊗ₖ B

theorem kronRight_def {K : Type*} [MulZeroOneClass K] {N : ℕ} (B : Matrix (Fin N) (Fin N) K) :
    kronRight B = (1 : Matrix (Fin N) (Fin N) K) ⊗ₖ B := by rfl

@[simp]
theorem kronRight_apply {K : Type*} [MulZeroOneClass K] {N : ℕ}
    (B : Matrix (Fin N) (Fin N) K) (p q : Fin N × Fin N) :
    kronRight B p q = if p.1 = q.1 then B p.2 q.2 else 0 := by
  rw [kronRight_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def commutator {n K : Type*} [Fintype n] [Ring K]
    (A B : Matrix n n K) : Matrix n n K := A * B - B * A

theorem commutator_def {n K : Type*} [Fintype n] [Ring K]
    (A B : Matrix n n K) : commutator A B = A * B - B * A := by rfl

@[simp]
theorem commutator_apply {n K : Type*} [Fintype n] [Ring K]
    (A B : Matrix n n K) (p q : n) : commutator A B p q = (A * B) p q - (B * A) p q := by rfl

/-- Tensor-factor swap `R_{21}` of a matrix `R_{12}` on `Fin N × Fin N`. -/
def tensorSwap {K : Type*} {N : ℕ} (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun (i, k) (j, l) ↦ R (k, i) (l, j)

theorem tensorSwap_def {K : Type*} {N : ℕ} (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    tensorSwap R = Matrix.of fun (i, k) (j, l) ↦ R (k, i) (l, j) := by rfl

@[simp]
theorem tensorSwap_apply {K : Type*} {N : ℕ}
    (R : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (p q : Fin N × Fin N) :
    tensorSwap R p q = R (p.2, p.1) (q.2, q.1) := by rfl

/-- Standard rational Calogero–Moser spatial Lax matrix (Eq. `\label{OCM141}`):
diagonal `P i`, off-diagonal `-(x i - x j)⁻¹` (`j ≠ i`). -/
def standardCMLaxMatrix {K : Type*} [Field K] (N : ℕ) (x P : Fin N → K) :
    Matrix (Fin N) (Fin N) K := Matrix.of fun i j ↦ if i = j then P i else -(x i - x j)⁻¹

theorem standardCMLaxMatrix_def {K : Type*} [Field K] (N : ℕ) (x P : Fin N → K) :
    standardCMLaxMatrix N x P =
      Matrix.of fun i j ↦ if i = j then P i else -(x i - x j)⁻¹ := by rfl

@[simp]
theorem standardCMLaxMatrix_apply {K : Type*} [Field K] (N : ℕ) (x P : Fin N → K)
    (i j : Fin N) :
    standardCMLaxMatrix N x P i j = if i = j then P i else -(x i - x j)⁻¹ := by rfl

/-- Literal spatial Lax matrix printed in Eq. `\label{OCM143}`, with diagonal `lam⁻¹` and
off-diagonal `-(x i - x j + lam)⁻¹`. -/
def spatialLaxAlt {K : Type*} [Field K] (N : ℕ) (lam : K) (x : Fin N → K) :
    Matrix (Fin N) (Fin N) K := Matrix.of fun i j ↦ if i = j then lam⁻¹ else -(x i - x j + lam)⁻¹

theorem spatialLaxAlt_def {K : Type*} [Field K] (N : ℕ) (lam : K) (x : Fin N → K) :
    spatialLaxAlt N lam x =
      Matrix.of fun i j ↦ if i = j then lam⁻¹ else -(x i - x j + lam)⁻¹ := by rfl

@[simp]
theorem spatialLaxAlt_apply {K : Type*} [Field K] (N : ℕ) (lam : K) (x : Fin N → K)
    (i j : Fin N) :
    spatialLaxAlt N lam x i j = if i = j then lam⁻¹ else -(x i - x j + lam)⁻¹ := by rfl

/-- Canonical phase-space Poisson bracket
`{f, g} = ∑ k, (∂_{x_k} f ∂_{P_k} g - ∂_{P_k} f ∂_{x_k} g)` via Mathlib `deriv`. -/
noncomputable def canonicalPoissonBracket (N : ℕ) (f g : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x P : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N,
    (deriv (fun t : ℝ ↦ f (Function.update x k t) P) (x k) *
      deriv (fun t : ℝ ↦ g x (Function.update P k t)) (P k) -
     deriv (fun t : ℝ ↦ f x (Function.update P k t)) (P k) *
      deriv (fun t : ℝ ↦ g (Function.update x k t) P) (x k))

theorem canonicalPoissonBracket_def (N : ℕ) (f g : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x P : Fin N → ℝ) :
    canonicalPoissonBracket N f g x P =
      ∑ k : Fin N,
        (deriv (fun t : ℝ ↦ f (Function.update x k t) P) (x k) *
          deriv (fun t : ℝ ↦ g x (Function.update P k t)) (P k) -
         deriv (fun t : ℝ ↦ f x (Function.update P k t)) (P k) *
          deriv (fun t : ℝ ↦ g (Function.update x k t) P) (x k)) := by rfl

/-- Matrix tensor-product Poisson bracket `{A ⊗, B}` with `((i, k), (j, l))` entry
`{A_{ij}, B_{kl}}`. -/
noncomputable def matrixPoissonTensor (N : ℕ)
    (A B : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x P : Fin N → ℝ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.of fun (i, k) (j, l) ↦
    canonicalPoissonBracket N (fun x' P' ↦ A x' P' i j) (fun x' P' ↦ B x' P' k l) x P

theorem matrixPoissonTensor_def (N : ℕ)
    (A B : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x P : Fin N → ℝ) :
    matrixPoissonTensor N A B x P =
      Matrix.of fun (i, k) (j, l) ↦
        canonicalPoissonBracket N (fun x' P' ↦ A x' P' i j) (fun x' P' ↦ B x' P' k l) x P := by rfl

@[simp]
theorem matrixPoissonTensor_apply (N : ℕ)
    (A B : (Fin N → ℝ) → (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x P : Fin N → ℝ) (p q : Fin N × Fin N) :
    matrixPoissonTensor N A B x P p q =
      canonicalPoissonBracket N
        (fun x' P' ↦ A x' P' p.1 q.1) (fun x' P' ↦ B x' P' p.2 q.2) x P := by rfl

/-- Dynamical classical r-matrix `r_{12}` of Avan–Talon (1993) for the rational Calogero–Moser
Lax matrix: `∑_{a ≠ b} (x a - x b)⁻¹ (E_{ab} ⊗ E_{ba} + E_{aa} ⊗ E_{ab})`. -/
def avanTalonRMatrix {K : Type*} [Field K] (N : ℕ) (x : Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
    (x a - x b)⁻¹ •
      (Matrix.single a b (1 : K) ⊗ₖ Matrix.single b a (1 : K) +
       Matrix.single a a (1 : K) ⊗ₖ Matrix.single a b (1 : K))

theorem avanTalonRMatrix_def {K : Type*} [Field K] (N : ℕ) (x : Fin N → K) :
    avanTalonRMatrix N x =
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
        (x a - x b)⁻¹ •
          (Matrix.single a b (1 : K) ⊗ₖ Matrix.single b a (1 : K) +
           Matrix.single a a (1 : K) ⊗ₖ Matrix.single a b (1 : K)) := by rfl

/-- Deformed classical r-matrix `r_{12}^λ` obtained by substituting
`(x a - x b)⁻¹ ↦ (x a - x b + lam)⁻¹` (Section 4, `main.tex:677`). -/
def deformedRMatrix {K : Type*} [Field K] (N : ℕ) (lam : K) (x : Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
    (x a - x b + lam)⁻¹ •
      (Matrix.single a b (1 : K) ⊗ₖ Matrix.single b a (1 : K) +
       Matrix.single a a (1 : K) ⊗ₖ Matrix.single a b (1 : K))

theorem deformedRMatrix_def {K : Type*} [Field K] (N : ℕ) (lam : K) (x : Fin N → K) :
    deformedRMatrix N lam x =
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
        (x a - x b + lam)⁻¹ •
          (Matrix.single a b (1 : K) ⊗ₖ Matrix.single b a (1 : K) +
           Matrix.single a a (1 : K) ⊗ₖ Matrix.single a b (1 : K)) := by rfl

end Definitions

section RMatrixEntries

private def weightedRMatrix {K : Type*} [Field K] (N : ℕ) (w : Fin N → Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a,
    w a b •
      (Matrix.single a b (1 : K) ⊗ₖ Matrix.single b a (1 : K) +
       Matrix.single a a (1 : K) ⊗ₖ Matrix.single a b (1 : K))

private lemma weightedRMatrix_apply {K : Type*} [Field K] (N : ℕ)
    (w : Fin N → Fin N → K) (p q : Fin N × Fin N) :
    weightedRMatrix N w p q =
      (if p.1 = q.2 ∧ p.2 = q.1 ∧ p.1 ≠ p.2 then w p.1 p.2 else 0) +
      (if p.1 = q.1 ∧ p.2 = p.1 ∧ p.1 ≠ q.2 then w p.1 q.2 else 0) := by
  rcases p with ⟨i, k⟩
  rcases q with ⟨j, l⟩
  simp only [weightedRMatrix, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.kronecker_apply, Matrix.single_apply, smul_eq_mul, mul_add]
  rw [Finset.sum_eq_single i (fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by simp [hai])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Finset.sum_add_distrib]
  congr 1
  · by_cases hik : i = k
    · refine (Finset.sum_eq_zero fun b hb ↦ ?_).trans ?_
      · simp [hik ▸ (Finset.mem_erase.mp hb).1]
      · simp [hik]
    · rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk])
        (fun hk ↦ absurd (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩) hk)]
      rcases eq_or_ne i l with rfl | hil'
      · rcases eq_or_ne k j with rfl | hkj
        · simp [hik]
        · simp [hkj]
      · simp [hil']
  · by_cases hil : i = l
    · refine (Finset.sum_eq_zero fun b hb ↦ ?_).trans ?_
      · simp [hil ▸ (Finset.mem_erase.mp hb).1]
      · simp [hil]
    · rw [Finset.sum_eq_single l (fun b _ hbl ↦ by simp [hbl])
        (fun hl ↦ absurd (Finset.mem_erase.mpr ⟨Ne.symm hil, Finset.mem_univ l⟩) hl)]
      rcases eq_or_ne i j with rfl | hij
      · rcases eq_or_ne k i with rfl | hki
        · simp [hil]
        · simp [hki, Ne.symm hki]
      · simp [hij]

@[simp]
theorem avanTalonRMatrix_apply {K : Type*} [Field K] (N : ℕ) (x : Fin N → K)
    (p q : Fin N × Fin N) :
    avanTalonRMatrix N x p q =
      (if p.1 = q.2 ∧ p.2 = q.1 ∧ p.1 ≠ p.2 then (x p.1 - x p.2)⁻¹ else 0) +
      (if p.1 = q.1 ∧ p.2 = p.1 ∧ p.1 ≠ q.2 then (x p.1 - x q.2)⁻¹ else 0) := by
  rw [avanTalonRMatrix_def]
  exact weightedRMatrix_apply N (fun a b ↦ (x a - x b)⁻¹) p q

@[simp]
theorem deformedRMatrix_apply {K : Type*} [Field K] (N : ℕ) (lam : K) (x : Fin N → K)
    (p q : Fin N × Fin N) :
    deformedRMatrix N lam x p q =
      (if p.1 = q.2 ∧ p.2 = q.1 ∧ p.1 ≠ p.2 then (x p.1 - x p.2 + lam)⁻¹ else 0) +
      (if p.1 = q.1 ∧ p.2 = p.1 ∧ p.1 ≠ q.2 then (x p.1 - x q.2 + lam)⁻¹ else 0) := by
  rw [deformedRMatrix_def]
  exact weightedRMatrix_apply N (fun a b ↦ (x a - x b + lam)⁻¹) p q

end RMatrixEntries

section PoissonAndRMatrixIdentity

private lemma deriv_standardCMLax_x {N : ℕ} {x P : Fin N → ℝ}
    (hx : ∀ a b : Fin N, a ≠ b → x a ≠ x b) (i j m : Fin N) :
    deriv (fun t : ℝ ↦ standardCMLaxMatrix N (Function.update x m t) P i j) (x m) =
      if i = j then 0
      else if m = i then ((x i - x j) ^ 2)⁻¹
      else if m = j then -((x i - x j) ^ 2)⁻¹
      else 0 := by
  by_cases hij : i = j
  · subst hij; simp [deriv_const]
  · simp only [hij, ↓reduceIte, standardCMLaxMatrix_apply]
    have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (hx i j hij)
    by_cases hmi : m = i
    · subst hmi
      have hfn : (fun t : ℝ ↦ -(Function.update x m t m - Function.update x m t j)⁻¹) =
          fun t : ℝ ↦ -(t - x j)⁻¹ := by
        ext t; rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
      have hd : HasDerivAt (fun t : ℝ ↦ -(t - x j)⁻¹) (((x m - x j) ^ 2)⁻¹) (x m) := by
        convert (((hasDerivAt_id' (x m)).sub_const (x j)).fun_inv hne).fun_neg using 1; ring
      rw [hfn, hd.deriv, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
    · by_cases hmj : m = j
      · subst hmj
        have hfn : (fun t : ℝ ↦ -(Function.update x m t i - Function.update x m t m)⁻¹) =
            fun t : ℝ ↦ -(x i - t)⁻¹ := by
          ext t; rw [Function.update_self, Function.update_of_ne (Ne.symm hmi)]
        have hd : HasDerivAt (fun t : ℝ ↦ -(x i - t)⁻¹) (-((x i - x m) ^ 2)⁻¹) (x m) := by
          convert (((hasDerivAt_id' (x m)).const_sub (x i)).fun_inv hne).fun_neg using 1; ring
        rw [hfn, hd.deriv, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hmi),
          ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)]
      · have hfn : (fun t : ℝ ↦ -(Function.update x m t i - Function.update x m t j)⁻¹) =
            fun _ : ℝ ↦ -(x i - x j)⁻¹ := by
          ext t; rw [Function.update_of_ne (Ne.symm hmi), Function.update_of_ne (Ne.symm hmj)]
        rw [hfn, deriv_const, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hmi),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hmj)]

private lemma deriv_standardCMLax_P {N : ℕ} (x P : Fin N → ℝ) (i j m : Fin N) :
    deriv (fun t : ℝ ↦ standardCMLaxMatrix N x (Function.update P m t) i j) (P m) =
      if i = j ∧ m = i then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    by_cases hmi : m = i
    · subst hmi
      have hfn : (fun t : ℝ ↦ standardCMLaxMatrix N x (Function.update P m t) m m) =
          fun t : ℝ ↦ t := by ext t; simp [Function.update_self]
      rw [hfn, deriv_id'', ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨rfl, rfl⟩ hn)]
    · have hfn : (fun t : ℝ ↦ standardCMLaxMatrix N x (Function.update P m t) i i) =
          fun _ ↦ P i := by ext t; simp [Function.update_of_ne (Ne.symm hmi)]
      rw [hfn, deriv_const, ite_eq_right_iff.mpr (fun hp ↦ absurd hp.2 hmi)]
  · have hfn : (fun t : ℝ ↦ standardCMLaxMatrix N x (Function.update P m t) i j) =
        fun _ ↦ -(x i - x j)⁻¹ := by ext t; simp [hij]
    rw [hfn, deriv_const, ite_eq_right_iff.mpr (fun hp ↦ absurd hp.1 hij)]

private lemma poissonTensor_standardCMLax_apply {N : ℕ} {x P : Fin N → ℝ}
    (hx : ∀ a b : Fin N, a ≠ b → x a ≠ x b) (i k j l : Fin N) :
    matrixPoissonTensor N (standardCMLaxMatrix N) (standardCMLaxMatrix N) x P (i, k) (j, l) =
      (if i = j ∧ k ≠ l then
        (if i = k then -((x k - x l) ^ 2)⁻¹ else 0) +
        (if i = l then ((x k - x l) ^ 2)⁻¹ else 0)
      else 0) +
      (if i ≠ j ∧ k = l then
        (if k = i then ((x i - x j) ^ 2)⁻¹ else 0) +
        (if k = j then -((x i - x j) ^ 2)⁻¹ else 0)
      else 0) := by
  rw [matrixPoissonTensor_apply, canonicalPoissonBracket_def]
  simp only [deriv_standardCMLax_x hx, deriv_standardCMLax_P]
  by_cases hij : i = j <;> by_cases hkl : k = l
  · simp [hij, hkl]
  · subst hij
    simp only [hkl, ↓reduceIte, ne_eq, not_false_eq_true, true_and, false_and, zero_mul, zero_sub]
    rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm]) (fun hm ↦ absurd (Finset.mem_univ i) hm)]
    simp only [↓reduceIte, one_mul]
    by_cases hik : i = k
    · subst hik; simp [hkl]
    · by_cases hil : i = l
      · subst hil; simp [hik]
      · simp [hik, hil]
  · subst hkl
    simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, and_true, true_and]
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm]) (fun hm ↦ absurd (Finset.mem_univ k) hm)]
    simp only [↓reduceIte, mul_one]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  · simp [hij, hkl]

private lemma tensorSwap_mul_kronLeft {K : Type*} [Semiring K] {N : ℕ}
    (A : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (L : Matrix (Fin N) (Fin N) K) :
    tensorSwap A * kronRight L = tensorSwap (A * kronLeft L) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [tensorSwap_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronRight_apply,
    kronLeft_apply]
  exact Finset.sum_comm

private lemma kronRight_mul_tensorSwap {K : Type*} [Semiring K] {N : ℕ}
    (A : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (L : Matrix (Fin N) (Fin N) K) :
    kronRight L * tensorSwap A = tensorSwap (kronLeft L * A) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [tensorSwap_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronRight_apply,
    kronLeft_apply]
  exact Finset.sum_comm

private lemma weightedRMatrix_kronLeft_apply {K : Type*} [Field K] (N : ℕ)
    (w : Fin N → Fin N → K) (L : Matrix (Fin N) (Fin N) K) (i k j l : Fin N) :
    (weightedRMatrix N w * kronLeft L) (i, k) (j, l) =
      (if i = l ∧ i ≠ k then w i k * L k j else 0) +
      (if i = k ∧ i ≠ l then w i l * L i j else 0) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronLeft_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single l
    (fun b _ hbl ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hbl])
    (fun hl ↦ absurd (Finset.mem_univ l) hl)]
  simp only [↓reduceIte, weightedRMatrix_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single k (fun a _ hak ↦ by simp [hak.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    split_ifs <;> simp_all
  · rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [hai.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    split_ifs <;> simp_all

private lemma kronLeft_weightedRMatrix_apply {K : Type*} [Field K] (N : ℕ)
    (w : Fin N → Fin N → K) (L : Matrix (Fin N) (Fin N) K) (i k j l : Fin N) :
    (kronLeft L * weightedRMatrix N w) (i, k) (j, l) =
      (if k = j ∧ l ≠ j then L i l * w l j else 0) +
      (if k = j ∧ j ≠ l then L i j * w j l else 0) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronLeft_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single k
    (fun b _ hbk ↦ Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hbk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp only [↓reduceIte, weightedRMatrix_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single l (fun a _ hal ↦ by simp [hal])
      (fun hl ↦ absurd (Finset.mem_univ l) hl)]
    split_ifs <;> simp_all
  · rw [Finset.sum_eq_single j (fun a _ haj ↦ by simp [haj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    split_ifs <;> simp_all

private lemma tensorSwap_weightedRMatrix_kronRight_apply {K : Type*} [Field K] (N : ℕ)
    (w : Fin N → Fin N → K) (L : Matrix (Fin N) (Fin N) K) (i k j l : Fin N) :
    (tensorSwap (weightedRMatrix N w) * kronRight L) (i, k) (j, l) =
      (if k = j ∧ k ≠ i then w k i * L i l else 0) +
      (if k = i ∧ k ≠ j then w k j * L k l else 0) := by
  rw [tensorSwap_mul_kronLeft, tensorSwap_apply, weightedRMatrix_kronLeft_apply]

private lemma kronRight_tensorSwap_weightedRMatrix_apply {K : Type*} [Field K] (N : ℕ)
    (w : Fin N → Fin N → K) (L : Matrix (Fin N) (Fin N) K) (i k j l : Fin N) :
    (kronRight L * tensorSwap (weightedRMatrix N w)) (i, k) (j, l) =
      (if i = l ∧ j ≠ l then L k j * w j l else 0) +
      (if i = l ∧ l ≠ j then L k l * w l j else 0) := by
  rw [kronRight_mul_tensorSwap, tensorSwap_apply, kronLeft_weightedRMatrix_apply]

private lemma weightedRMatrix_kronRight_apply {K : Type*} [Field K] (N : ℕ)
    (w : Fin N → Fin N → K) (L : Matrix (Fin N) (Fin N) K) (i k j l : Fin N) :
    (weightedRMatrix N w * kronRight L) (i, k) (j, l) =
      (if k = j ∧ i ≠ k then w i k * L i l else 0) +
      (if i = j ∧ k = i then ∑ b ∈ Finset.univ.erase i, w i b * L b l else 0) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronRight_apply]
  rw [Finset.sum_eq_single j (fun a _ haj ↦ Finset.sum_eq_zero fun b _ ↦ by simp [haj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp only [↓reduceIte, weightedRMatrix_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    by_cases h : k = j ∧ i ≠ k <;> simp [h]
  · by_cases h : i = j ∧ k = i
    · rcases h with ⟨hij, hki⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hij, hki⟩ hn),
        ← Finset.add_sum_erase (Finset.univ : Finset (Fin N)) _ (Finset.mem_univ i)]
      simp only [hij, hki, ↓reduceIte, ne_eq, not_true_eq_false, and_false, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1.symm]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), Finset.sum_eq_zero]
      intro b _; split_ifs <;> simp_all

private lemma kronRight_weightedRMatrix_apply {K : Type*} [Field K] (N : ℕ)
    (w : Fin N → Fin N → K) (L : Matrix (Fin N) (Fin N) K) (i k j l : Fin N) :
    (kronRight L * weightedRMatrix N w) (i, k) (j, l) =
      (if i = l ∧ i ≠ j then L k j * w i j else 0) +
      (if i = j ∧ i ≠ l then L k i * w i l else 0) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronRight_apply]
  rw [Finset.sum_eq_single i (fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm hai])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp only [↓reduceIte, weightedRMatrix_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j (fun b _ hbj ↦ by simp [hbj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    split_ifs <;> simp_all
  · rw [Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    split_ifs <;> simp_all

/-- **Avan–Talon classical r-matrix identity**: for every particle number `N` and every
distinct-particle configuration `x : Fin N → ℝ` with momenta `P : Fin N → ℝ`,
`{L ⊗, L} = [r_{12}, L ⊗ 1] - [r_{21}, 1 ⊗ L]` holds for `standardCMLaxMatrix`. -/
theorem standardCMLax_rMatrix_identity {N : ℕ} {x P : Fin N → ℝ}
    (hx : ∀ i j : Fin N, i ≠ j → x i ≠ x j) :
    matrixPoissonTensor N (standardCMLaxMatrix N) (standardCMLaxMatrix N) x P =
      commutator (avanTalonRMatrix N x) (kronLeft (standardCMLaxMatrix N x P)) -
        commutator (tensorSwap (avanTalonRMatrix N x))
          (kronRight (standardCMLaxMatrix N x P)) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [poissonTensor_standardCMLax_apply hx]
  have hwr : avanTalonRMatrix N x = weightedRMatrix N (fun a b : Fin N ↦ (x a - x b)⁻¹) := rfl
  have hd : ∀ a b : Fin N, a ≠ b → x a - x b ≠ 0 := fun a b hab ↦ sub_ne_zero.mpr (hx a b hab)
  rw [hwr]
  simp only [Matrix.sub_apply, commutator_apply, weightedRMatrix_kronLeft_apply,
    kronLeft_weightedRMatrix_apply, tensorSwap_weightedRMatrix_kronRight_apply,
    kronRight_tensorSwap_weightedRMatrix_apply, standardCMLaxMatrix_apply]
  rcases eq_or_ne i j with rfl | hij <;> rcases eq_or_ne k l with rfl | hkl
  · rcases eq_or_ne i k with rfl | hik
    · simp
    · simp [hik, Ne.symm hik]
  · rcases eq_or_ne i k with rfl | hik
    · simp [hkl, Ne.symm hkl]
      have h1 := hd i l hkl; have h2 := hd l i hkl.symm; field_simp; ring
    · rcases eq_or_ne i l with rfl | hil
      · simp [hik, Ne.symm hik]
        have h1 := hd k i hik.symm; have h2 := hd i k hik; field_simp; ring
      · simp [hik, hil, Ne.symm hik, Ne.symm hil]
  · rcases eq_or_ne i k with rfl | hik
    · simp [hij, Ne.symm hij]
      have h1 := hd i j hij; have h2 := hd j i hij.symm; field_simp; ring
    · rcases eq_or_ne j k with rfl | hjk
      · simp [hik, Ne.symm hik]
        have h1 := hd i j hij; have h2 := hd j i hij.symm; field_simp; ring
      · simp [hik, hjk, Ne.symm hik, Ne.symm hjk]
  · rcases eq_or_ne i k with rfl | hik
    · simp [hij, hkl]
      have h1 := hd i l hkl; have h2 := hd i j hij; field_simp; ring
    · rcases eq_or_ne i l with rfl | hil
      · rcases eq_or_ne j k with rfl | hjk
        · simp [hij, Ne.symm hij]
          have h1 := hd i j hij; have h2 := hd j i hij.symm; field_simp; ring
        · simp [hij, hkl, hik, Ne.symm hij, Ne.symm hjk]
          have h1 := hd i k hik; have h2 := hd k i hik.symm; have h3 := hd k j hjk.symm
          have h4 := hd j k hjk; have h5 := hd i j hij; have h6 := hd j i hij.symm
          field_simp; ring
      · rcases eq_or_ne j k with rfl | hjk
        · simp [hij, hkl, hil, Ne.symm hij, Ne.symm hkl]
          have h1 := hd i l hil; have h2 := hd l i hil.symm; have h3 := hd l j hkl.symm
          have h4 := hd j l hkl; have h5 := hd i j hij; have h6 := hd j i hij.symm
          field_simp; ring
        · simp [hij, hkl, hik, hil, Ne.symm hik, Ne.symm hjk]

private lemma ocm142_diff_eq {N : ℕ} {x P : Fin N → ℝ}
    (hx : ∀ a b : Fin N, a ≠ b → x a ≠ x b) :
    commutator (avanTalonRMatrix N x) (kronLeft (standardCMLaxMatrix N x P)) -
        commutator (avanTalonRMatrix N x) (kronRight (standardCMLaxMatrix N x P)) -
        matrixPoissonTensor N (standardCMLaxMatrix N) (standardCMLaxMatrix N) x P =
      commutator (tensorSwap (avanTalonRMatrix N x)) (kronRight (standardCMLaxMatrix N x P)) -
        commutator (avanTalonRMatrix N x) (kronRight (standardCMLaxMatrix N x P)) := by
  rw [standardCMLax_rMatrix_identity hx]; abel

/-- Explicit off-diagonal commutator discrepancy at entry `((i, i), (i, j))` (`i ≠ j`)
between the literal `\label{OCM142}` RHS and `{L ⊗, L}`:
`(x i - x j)⁻¹ * (P i - P j) + ∑_{b ∉ {i, j}} (x i - x b)⁻¹ * (x b - x j)⁻¹`. -/
theorem literal_ocm142_entry_discrepancy {N : ℕ} {x P : Fin N → ℝ}
    (hx : ∀ a b : Fin N, a ≠ b → x a ≠ x b) {i j : Fin N} (hij : i ≠ j) :
    (commutator (avanTalonRMatrix N x) (kronLeft (standardCMLaxMatrix N x P)) -
        commutator (avanTalonRMatrix N x) (kronRight (standardCMLaxMatrix N x P)) -
        matrixPoissonTensor N (standardCMLaxMatrix N) (standardCMLaxMatrix N) x P)
      (i, i) (i, j) =
      (x i - x j)⁻¹ * (P i - P j) +
        ∑ b ∈ (Finset.univ.erase i).erase j, (x i - x b)⁻¹ * (x b - x j)⁻¹ := by
  have hwr : avanTalonRMatrix N x = weightedRMatrix N (fun a b : Fin N ↦ (x a - x b)⁻¹) := rfl
  rw [ocm142_diff_eq hx, Matrix.sub_apply, hwr]
  simp only [commutator_apply, tensorSwap_weightedRMatrix_kronRight_apply,
    kronRight_tensorSwap_weightedRMatrix_apply, weightedRMatrix_kronRight_apply,
    kronRight_weightedRMatrix_apply]
  simp only [hij, hij.symm, ↓reduceIte, ne_eq, not_true_eq_false, and_false, false_and,
    and_self, true_and, zero_add, sub_zero]
  rw [← Finset.add_sum_erase (Finset.univ.erase i) _
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [standardCMLaxMatrix_apply, ↓reduceIte]
  have hsum : ∑ b ∈ (Finset.univ.erase i).erase j,
      (x i - x b)⁻¹ * (if b = j then P b else -(x b - x j)⁻¹) =
      -∑ b ∈ (Finset.univ.erase i).erase j, (x i - x b)⁻¹ * (x b - x j)⁻¹ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]
  rw [hsum]; simp only [not_false_eq_true, ↓reduceIte]; ring

/-- Swap-entry discrepancy at `((i, j), (j, i))` (`i ≠ j`) between literal `\label{OCM142}` and
`{L ⊗, L}` for ALL `N`: equals `2 * (x i - x j)⁻¹ * (P j - P i) - ((x i - x j) ^ 2)⁻¹`. -/
theorem literal_ocm142_swap_discrepancy {N : ℕ} {x P : Fin N → ℝ}
    (hx : ∀ a b : Fin N, a ≠ b → x a ≠ x b) {i j : Fin N} (hij : i ≠ j) :
    (commutator (avanTalonRMatrix N x) (kronLeft (standardCMLaxMatrix N x P)) -
        commutator (avanTalonRMatrix N x) (kronRight (standardCMLaxMatrix N x P)) -
        matrixPoissonTensor N (standardCMLaxMatrix N) (standardCMLaxMatrix N) x P)
      (i, j) (j, i) =
      2 * (x i - x j)⁻¹ * (P j - P i) - ((x i - x j) ^ 2)⁻¹ := by
  have hwr : avanTalonRMatrix N x = weightedRMatrix N (fun a b : Fin N ↦ (x a - x b)⁻¹) := rfl
  rw [ocm142_diff_eq hx, Matrix.sub_apply, hwr]
  simp only [commutator_apply, tensorSwap_weightedRMatrix_kronRight_apply,
    kronRight_tensorSwap_weightedRMatrix_apply, weightedRMatrix_kronRight_apply,
    kronRight_weightedRMatrix_apply]
  simp only [hij, hij.symm, ↓reduceIte, ne_eq, not_false_eq_true, and_true,
    false_and, add_zero, standardCMLaxMatrix_apply]
  have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (hx i j hij)
  have hne' : x j - x i ≠ 0 := sub_ne_zero.mpr (hx j i hij.symm)
  field_simp; ring

/-- **Refuted Claim (Literal `\label{OCM142}` introduces `P`-dependent discrepancies when
`r_{21}` is replaced by `r_{12}`)**: for `N = 2`, distinct `x : Fin 2 → ℝ`, and `P 0 ≠ P 1`,
the `((0, 0), (0, 1))` entry of `[r_{12}, L ⊗ 1] - [r_{12}, 1 ⊗ L] - {L ⊗, L}` equals
`(x 0 - x 1)⁻¹ * (P 0 - P 1) ≠ 0`, so literal `\label{OCM142}` fails. -/
theorem literal_ocm142_fails_for_nonSkew {x P : Fin 2 → ℝ}
    (hx : ∀ a b : Fin 2, a ≠ b → x a ≠ x b) (hP : P 0 ≠ P 1) :
    (commutator (avanTalonRMatrix 2 x) (kronLeft (standardCMLaxMatrix 2 x P)) -
        commutator (avanTalonRMatrix 2 x) (kronRight (standardCMLaxMatrix 2 x P)) -
        matrixPoissonTensor 2 (standardCMLaxMatrix 2) (standardCMLaxMatrix 2) x P)
      (0, 0) (0, 1) =
      (x 0 - x 1)⁻¹ * (P 0 - P 1) ∧
    (x 0 - x 1)⁻¹ * (P 0 - P 1) ≠ 0 ∧
    commutator (avanTalonRMatrix 2 x) (kronLeft (standardCMLaxMatrix 2 x P)) -
        commutator (avanTalonRMatrix 2 x) (kronRight (standardCMLaxMatrix 2 x P)) ≠
      matrixPoissonTensor 2 (standardCMLaxMatrix 2) (standardCMLaxMatrix 2) x P := by
  have hdisc := literal_ocm142_entry_discrepancy (P := P) hx (by decide : (0 : Fin 2) ≠ 1)
  rw [(by decide : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅),
    Finset.sum_empty, add_zero] at hdisc
  have hne : (x 0 - x 1)⁻¹ * (P 0 - P 1) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (hx 0 1 (by decide)))) (sub_ne_zero.mpr hP)
  refine ⟨hdisc, hne, fun heq ↦ hne ?_⟩
  have h0 := congrFun (congrFun heq (0, 0)) (0, 1)
  rw [← hdisc]; simp [Matrix.sub_apply, h0]

/-- **Refuted Claim (Literal `\label{OCM142}` fails for EVERY `N ≥ 2` and EVERY `P`)**:
for any particle number `N ≥ 2`, distinct `x : Fin N → ℝ`, and arbitrary momenta `P : Fin N → ℝ`,
`[r_{12}, L ⊗ 1] - [r_{12}, 1 ⊗ L] ≠ {L ⊗, L}`. -/
theorem literal_ocm142_fails_all_N {N : ℕ} (hN : 2 ≤ N) {x P : Fin N → ℝ}
    (hx : ∀ a b : Fin N, a ≠ b → x a ≠ x b) :
    commutator (avanTalonRMatrix N x) (kronLeft (standardCMLaxMatrix N x P)) -
        commutator (avanTalonRMatrix N x) (kronRight (standardCMLaxMatrix N x P)) ≠
      matrixPoissonTensor N (standardCMLaxMatrix N) (standardCMLaxMatrix N) x P := by
  intro heq
  have hzero : ∀ p q : Fin N × Fin N,
      (commutator (avanTalonRMatrix N x) (kronLeft (standardCMLaxMatrix N x P)) -
        commutator (avanTalonRMatrix N x) (kronRight (standardCMLaxMatrix N x P)) -
        matrixPoissonTensor N (standardCMLaxMatrix N) (standardCMLaxMatrix N) x P) p q = 0 :=
    fun p q ↦ by simp [Matrix.sub_apply, heq]
  by_cases hN2 : N = 2
  · subst hN2
    have hd1 := literal_ocm142_entry_discrepancy (P := P) hx (by decide : (0 : Fin 2) ≠ 1)
    have hd2 := literal_ocm142_swap_discrepancy (P := P) hx (by decide : (0 : Fin 2) ≠ 1)
    rw [(by decide : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅),
      Finset.sum_empty, add_zero, hzero (0, 0) (0, 1)] at hd1
    rw [hzero (0, 1) (1, 0)] at hd2
    have hcomb : -((x 0 - x 1) ^ 2)⁻¹ = 0 := by
      calc -((x 0 - x 1) ^ 2)⁻¹
          = 2 * ((x 0 - x 1)⁻¹ * (P 0 - P 1)) +
              (2 * (x 0 - x 1)⁻¹ * (P 1 - P 0) - ((x 0 - x 1) ^ 2)⁻¹) := by ring
        _ = 0 := by rw [← hd1, ← hd2]; ring
    exact absurd (neg_eq_zero.mp hcomb)
      (inv_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hx 0 1 (by decide)))))
  · let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    let i2 : Fin N := ⟨2, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    have h20 : i2 ≠ i0 := by simp [i2, i0, Fin.ext_iff]
    have e01 := literal_ocm142_swap_discrepancy (P := P) hx h01
    have e12 := literal_ocm142_swap_discrepancy (P := P) hx h12
    have e20 := literal_ocm142_swap_discrepancy (P := P) hx h20
    rw [hzero (i0, i1) (i1, i0)] at e01
    rw [hzero (i1, i2) (i2, i1)] at e12
    rw [hzero (i2, i0) (i0, i2)] at e20
    have ha : x i0 - x i1 ≠ 0 := sub_ne_zero.mpr (hx i0 i1 h01)
    have hb : x i1 - x i2 ≠ 0 := sub_ne_zero.mpr (hx i1 i2 h12)
    have hc : x i2 - x i0 ≠ 0 := sub_ne_zero.mpr (hx i2 i0 h20)
    have hcyc : (x i0 - x i1)⁻¹ + (x i1 - x i2)⁻¹ + (x i2 - x i0)⁻¹ = 0 := by
      have h0 : (x i0 - x i1) * 0 + (x i1 - x i2) * 0 + (x i2 - x i0) * 0 = (0 : ℝ) := by ring
      nth_rewrite 1 [e01] at h0; nth_rewrite 1 [e12] at h0; nth_rewrite 1 [e20] at h0
      have h1 : (x i0 - x i1) * (2 * (x i0 - x i1)⁻¹ * (P i1 - P i0) - ((x i0 - x i1) ^ 2)⁻¹) +
          (x i1 - x i2) * (2 * (x i1 - x i2)⁻¹ * (P i2 - P i1) - ((x i1 - x i2) ^ 2)⁻¹) +
          (x i2 - x i0) * (2 * (x i2 - x i0)⁻¹ * (P i0 - P i2) - ((x i2 - x i0) ^ 2)⁻¹) =
          -((x i0 - x i1)⁻¹ + (x i1 - x i2)⁻¹ + (x i2 - x i0)⁻¹) := by field_simp; ring
      linarith [h0, h1]
    have hprod : (x i0 - x i1) * (x i1 - x i2) * (x i2 - x i0) *
        ((x i0 - x i1)⁻¹ + (x i1 - x i2)⁻¹ + (x i2 - x i0)⁻¹) = 0 := by rw [hcyc, mul_zero]
    have hpoly : (x i0 - x i1) * (x i1 - x i2) * (x i2 - x i0) *
        ((x i0 - x i1)⁻¹ + (x i1 - x i2)⁻¹ + (x i2 - x i0)⁻¹) =
        -((x i0 - x i1) ^ 2 + (x i0 - x i1) * (x i1 - x i2) + (x i1 - x i2) ^ 2) := by
      field_simp; ring
    have hid : 4 * ((x i0 - x i1) ^ 2 + (x i0 - x i1) * (x i1 - x i2) + (x i1 - x i2) ^ 2) =
        (2 * (x i0 - x i1) + (x i1 - x i2)) ^ 2 + 3 * (x i1 - x i2) ^ 2 := by ring
    linarith [hprod, hpoly, hid, sq_nonneg (2 * (x i0 - x i1) + (x i1 - x i2)),
      sq_pos_of_ne_zero hb]

end PoissonAndRMatrixIdentity

section DeformedRMatrixDisproofs

/-- Since `spatialLaxMatrix N lam x` is independent of momenta `P`, its tensor-product
canonical Poisson bracket `{L_λ ⊗, L_λ}` vanishes identically for all `N, lam, x, P`. -/
theorem poissonTensor_spatialLax_eq_zero (N : ℕ) (lam : ℝ) (x P : Fin N → ℝ) :
    matrixPoissonTensor N (fun x' _ ↦ spatialLaxMatrix N lam x')
      (fun x' _ ↦ spatialLaxMatrix N lam x') x P = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [matrixPoissonTensor_apply, canonicalPoissonBracket_def, deriv_const]

/-- Since `spatialLaxAlt N lam x` (literal Eq. `\label{OCM143}`) is independent of momenta
`P`, its tensor-product canonical Poisson bracket `{L_λ ⊗, L_λ}` also vanishes identically. -/
theorem poissonTensor_spatialLaxAlt_eq_zero (N : ℕ) (lam : ℝ) (x P : Fin N → ℝ) :
    matrixPoissonTensor N (fun x' _ ↦ spatialLaxAlt N lam x')
      (fun x' _ ↦ spatialLaxAlt N lam x') x P = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [matrixPoissonTensor_apply, canonicalPoissonBracket_def, deriv_const]

/-- **Refuted Claim (Deformed classical r-matrix relation `\label{OCM}` fails identically)**:
For `N = 2`, `lam = 3`, `x = ![0, 1]` (where every denominator `x i - x j + lam` is nonzero)
and ANY momenta `P : Fin 2 → ℝ`:
1. `{L_λ ⊗, L_λ} = 0` for both `spatialLaxMatrix` and `spatialLaxAlt`, whereas
2. `[r_{12}^λ, L_λ ⊗ 1] - [r_{21}^λ, 1 ⊗ L_λ] ≠ 0` and
   `[r_{12}^λ, L_λ ⊗ 1] - [r_{12}^λ, 1 ⊗ L_λ] ≠ 0` for BOTH `spatialLaxMatrix` and
   `spatialLaxAlt` (taking values `± 1/8` at entry `((0, 0), (0, 1))`). -/
theorem deformedRMatrix_ocm_fails (P : Fin 2 → ℝ) :
    let x : Fin 2 → ℝ := ![0, 1]
    let lam : ℝ := 3
    (∀ i j : Fin 2, x i - x j + lam ≠ 0) ∧
    matrixPoissonTensor 2 (fun x' _ ↦ spatialLaxMatrix 2 lam x')
        (fun x' _ ↦ spatialLaxMatrix 2 lam x') x P = 0 ∧
    matrixPoissonTensor 2 (fun x' _ ↦ spatialLaxAlt 2 lam x')
        (fun x' _ ↦ spatialLaxAlt 2 lam x') x P = 0 ∧
    commutator (deformedRMatrix 2 lam x) (kronLeft (spatialLaxMatrix 2 lam x)) -
        commutator (tensorSwap (deformedRMatrix 2 lam x))
          (kronRight (spatialLaxMatrix 2 lam x)) ≠ 0 ∧
    commutator (deformedRMatrix 2 lam x) (kronLeft (spatialLaxMatrix 2 lam x)) -
        commutator (deformedRMatrix 2 lam x)
          (kronRight (spatialLaxMatrix 2 lam x)) ≠ 0 ∧
    commutator (deformedRMatrix 2 lam x) (kronLeft (spatialLaxAlt 2 lam x)) -
        commutator (tensorSwap (deformedRMatrix 2 lam x))
          (kronRight (spatialLaxAlt 2 lam x)) ≠ 0 ∧
    commutator (deformedRMatrix 2 lam x) (kronLeft (spatialLaxAlt 2 lam x)) -
        commutator (deformedRMatrix 2 lam x)
          (kronRight (spatialLaxAlt 2 lam x)) ≠ 0 := by
  let x : Fin 2 → ℝ := ![0, 1]; let lam : ℝ := 3
  have hwr : deformedRMatrix 2 lam x =
      weightedRMatrix 2 (fun a b : Fin 2 ↦ (x a - x b + lam)⁻¹) := rfl
  refine ⟨?_, poissonTensor_spatialLax_eq_zero 2 lam x P,
    poissonTensor_spatialLaxAlt_eq_zero 2 lam x P, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  all_goals
    intro h
    have h0 := congrFun (congrFun h (0, 0)) (0, 1)
    rw [hwr] at h0
    simp only [Matrix.sub_apply, Matrix.zero_apply, commutator_apply,
      weightedRMatrix_kronLeft_apply, kronLeft_weightedRMatrix_apply,
      tensorSwap_weightedRMatrix_kronRight_apply, kronRight_tensorSwap_weightedRMatrix_apply,
      weightedRMatrix_kronRight_apply, kronRight_weightedRMatrix_apply,
      spatialLaxMatrix_apply, spatialLaxAlt_apply] at h0
    try (rw [(by decide : (Finset.univ : Finset (Fin 2)).erase 0 = {1}), Finset.sum_singleton]
      at h0)
    simp at h0; dsimp only [x] at h0; norm_num at h0

/-- Literal Eq. `\label{OCM143}` (`spatialLaxAlt`, `-` off-diagonal) differs from Eq.
`\label{OCM111}` (`spatialLaxMatrix`, `+` off-diagonal) whenever `2 ≤ N`, `x 0 - x 1 + lam ≠ 0`,
over any field of characteristic zero. -/
theorem spatialLaxAlt_ne_spatialLaxMatrix {K : Type*} [Field K] [CharZero K]
    {N : ℕ} (hN : 2 ≤ N) {lam : K} {x : Fin N → K}
    (hden : x ⟨0, by omega⟩ - x ⟨1, by omega⟩ + lam ≠ 0) :
    spatialLaxAlt N lam x ≠ spatialLaxMatrix N lam x := by
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  intro h
  have hent := congrFun (congrFun h i0) i1
  simp only [spatialLaxAlt_apply, spatialLaxMatrix_apply, h01, ↓reduceIte] at hent
  have h2 : (2 : K) * (x i0 - x i1 + lam)⁻¹ = 0 := by
    calc (2 : K) * (x i0 - x i1 + lam)⁻¹
        = (x i0 - x i1 + lam)⁻¹ - -(x i0 - x i1 + lam)⁻¹ := by ring
      _ = 0 := by rw [hent, sub_self]
  exact (mul_eq_zero.mp h2).elim (by norm_num) (inv_ne_zero hden)

/-- `spatialLaxAlt` and `spatialLaxMatrix` have identical `Tr(L_λ ^ 2)` over any field. -/
theorem spatialLaxAlt_sq_trace {K : Type*} [Field K] (N : ℕ) (lam : K) (x : Fin N → K) :
    (spatialLaxAlt N lam x ^ 2).trace = (spatialLaxMatrix N lam x ^ 2).trace := by
  simp only [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply, spatialLaxAlt_apply,
    spatialLaxMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, Ne.symm hik]

/-- Confirmation of `main.tex:681`: both `spatialLaxMatrix` and
`spatialLaxAlt` are fake Lax matrices failing `Tr(L_λ ^ 2)` conservation
along valid non-rigid trajectories of `oneParamDiscreteCMEq` (citing
`oneParamDiscreteCM_trace_sq_not_conserved`). -/
theorem fakeLax_trace_sq_nonconserved_corollary :
    let xm : Fin 2 → ℝ := ![-2, 3]
    let x0 : Fin 2 → ℝ := ![0, 1]
    let x1 : Fin 2 → ℝ := ![-3, 4]
    oneParamDiscreteCMEq 2 (3 : ℝ) x0 x1 xm ∧
      (spatialLaxMatrix 2 (3 : ℝ) x0 ^ 2).trace ≠
        (spatialLaxMatrix 2 (3 : ℝ) x1 ^ 2).trace ∧
      (spatialLaxAlt 2 (3 : ℝ) x0 ^ 2).trace ≠
        (spatialLaxAlt 2 (3 : ℝ) x1 ^ 2).trace := by
  refine ⟨oneParamDiscreteCM_trace_sq_not_conserved.1,
    oneParamDiscreteCM_trace_sq_not_conserved.2.2, ?_⟩
  rw [spatialLaxAlt_sq_trace 2 3 ![0, 1], spatialLaxAlt_sq_trace 2 3 ![-3, 4]]
  exact oneParamDiscreteCM_trace_sq_not_conserved.2.2

end DeformedRMatrixDisproofs

end Papers.arxiv_2305_18168

end
