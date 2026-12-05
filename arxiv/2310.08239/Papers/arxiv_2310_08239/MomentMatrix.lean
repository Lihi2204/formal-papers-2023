/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cleonice F. Bracciali, Glalco S. Costa,
   Teresa E. Pérez, "Centrosymmetric and reverse matrices in bivariate orthogonal polynomials",
   arXiv:2310.08239, https://arxiv.org/abs/2310.08239, DOI:
   https://doi.org/10.1016/j.laa.2024.03.037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2310_08239.Defs
import Mathlib.GroupTheory.Perm.Option

/-!
# Moment Matrices and Determinantal Construction of Bivariate MOPS

This module formalizes the graded-lexicographic bivariate moment matrices `M_n` and `M_{n-1}`,
the bordered polynomial moment matrices `M_{(n-k,k)}(x, y)`, the determinantal construction of the
monic orthogonal polynomial system `Q^n_{n-k,k}(x, y) = det(M_{(n-k,k)}(x, y)) / det(M_{n-1})`,
and the direct row-and-column permutation proof that a reflexive moment functional yields a
reflexive determinantal polynomial system under standard Lean axioms.

## Main declarations

* `BiIndexLT`, `BiIndexLE`, `biIndexMonomial`, `biIndexSwap`: graded-lexicographic bi-index types
  for bivariate monomials of total degree `< n` and `≤ n`, associated monomials, and degree-wise
  reversal involution.
* `momentMatrixLT`, `momentMatrix`, `borderedMomentMatrix`, `detConstructedPoly`: moment matrices
  `M_{n-1}` and `M_n`, bordered moment matrices `M_{(n-k,k)}(x, y)`, and determinantal monic
  polynomials `Q^n_{n-k,k}(x, y)`.
* `detConstructedPoly_isMonic`, `apply_det_borderedMomentMatrix_mul_biIndexMonomial`,
  `detConstructedPoly_ortho_of_totalDegree_lt`, `prop_construction_of_pol`,
  `exists_isMOPS_of_isPosDefFunctional`: determinantal MOPS construction for positive-definite
  bivariate moment functionals.
* `momentMatrixLT_submatrix_biIndexSwap`, `swapVars_det_borderedMomentMatrix`,
  `isReflexivePS_detConstructedPoly`: permutation-invariance proof that the determinantal MOPS of
  a reflexive moment functional is reflexive.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.08239`), Sections 3 and 4:
* Section 3 (lines 581–624): `\eqref{Matrix_M_n}`, `\eqref{Part_Matrix_M_n}`,
  `\eqref{matrixMalpha}`, and Proposition `\ref{construction of pol}`.
* Section 4 (lines 652–759): direct determinantal row/column permutation proof of
  Theorem `\ref{prop_sim_pol}`.
-/

public section

namespace Papers.arxiv_2310_08239

open scoped BigOperators Matrix

/-! ### 1. Graded-lexicographic bi-indices and bivariate monomials -/

/-- Graded-lexicographic bi-index `(d, k)` with `d < n` and `0 ≤ k ≤ d`, indexing all bivariate
monomials `x^{d - k} y^k` of total degree strictly less than `n`. -/
abbrev BiIndexLT (n : ℕ) := (d : Fin n) × Fin (d.val + 1)

/-- Graded-lexicographic bi-index `(d, k)` with `d ≤ n` and `0 ≤ k ≤ d`, indexing all bivariate
monomials `x^{d - k} y^k` of total degree at most `n`. -/
abbrev BiIndexLE (n : ℕ) := BiIndexLT (n + 1)

private theorem two_mul_card_biIndexLT (n : ℕ) :
    2 * Fintype.card (BiIndexLT n) = n * (n + 1) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Fintype.card_sigma, Fin.sum_univ_castSucc]
    rw [Fintype.card_sigma] at ih
    simp only [Fin.val_castSucc, Fin.val_last, Fintype.card_fin] at ih ⊢
    linarith

/-- The number of bivariate monomials of total degree `< n` is `n * (n + 1) / 2`. -/
theorem card_biIndexLT (n : ℕ) : Fintype.card (BiIndexLT n) = n * (n + 1) / 2 := by
  have h := two_mul_card_biIndexLT n
  omega

/-- The number of bivariate monomials of total degree `≤ n` is `(n + 1) * (n + 2) / 2`. -/
theorem card_biIndexLE (n : ℕ) : Fintype.card (BiIndexLE n) = (n + 1) * (n + 2) / 2 :=
  card_biIndexLT (n + 1)

/-- The bivariate monomial `x^{d - k} y^k` associated with `α = ⟨d, k⟩ : BiIndexLT n`. -/
noncomputable def biIndexMonomial {n : ℕ} (α : BiIndexLT n) : MvPolynomial (Fin 2) ℝ :=
  canonicalBasisVec α.1.val α.2

/-- Unapplied definitional expansion of `biIndexMonomial`. -/
theorem biIndexMonomial_def (n : ℕ) :
    biIndexMonomial (n := n) = fun α ↦ canonicalBasisVec α.1.val α.2 := by rfl

/-- Pointwise relation between `biIndexMonomial` and `canonicalBasisVec`. -/
theorem biIndexMonomial_eq_canonicalBasisVec {n : ℕ} (α : BiIndexLT n) :
    biIndexMonomial α = canonicalBasisVec α.1.val α.2 := by rfl

/-- Evaluation of `biIndexMonomial` on an explicit bi-index `⟨d, k⟩`. -/
@[simp]
theorem biIndexMonomial_apply {n : ℕ} (d : Fin n) (k : Fin (d.val + 1)) :
    biIndexMonomial ⟨d, k⟩ = monomialBiv (d.val - k.val) k.val := by
  rw [biIndexMonomial_eq_canonicalBasisVec, canonicalBasisVec_apply]

/-- Total degree of `biIndexMonomial α` equals `α.1.val`. -/
theorem totalDegree_biIndexMonomial {n : ℕ} (α : BiIndexLT n) :
    (biIndexMonomial α).totalDegree = α.1.val := by
  rw [biIndexMonomial_eq_canonicalBasisVec, totalDegree_canonicalBasisVec]

/-- Every `biIndexMonomial α` for `α : BiIndexLT n` has total degree strictly less than `n`. -/
theorem totalDegree_biIndexMonomial_lt {n : ℕ} (α : BiIndexLT n) :
    (biIndexMonomial α).totalDegree < n := by
  rw [totalDegree_biIndexMonomial]
  exact α.1.isLt

/-- Degree-preserving reversal involution `⟨d, k⟩ ↦ ⟨d, k.rev⟩` on `BiIndexLT n`. -/
def biIndexSwap {n : ℕ} : BiIndexLT n ≃ BiIndexLT n where
  toFun α := ⟨α.1, α.2.rev⟩
  invFun α := ⟨α.1, α.2.rev⟩
  left_inv α := by
    rcases α with ⟨d, k⟩
    simp
  right_inv α := by
    rcases α with ⟨d, k⟩
    simp

/-- Pointwise definitional expansion of `biIndexSwap`. -/
theorem biIndexSwap_def {n : ℕ} (α : BiIndexLT n) :
    biIndexSwap α = ⟨α.1, α.2.rev⟩ := by rfl

/-- Evaluation of `biIndexSwap` on an explicit bi-index `⟨d, k⟩`. -/
@[simp]
theorem biIndexSwap_apply {n : ℕ} (d : Fin n) (k : Fin (d.val + 1)) :
    biIndexSwap ⟨d, k⟩ = ⟨d, k.rev⟩ := by rfl

/-- `biIndexSwap` is self-inverse as an equivalence. -/
@[simp]
theorem biIndexSwap_symm {n : ℕ} : (biIndexSwap (n := n)).symm = biIndexSwap := by rfl

/-- Applying `biIndexSwap` twice is the identity. -/
@[simp]
theorem biIndexSwap_biIndexSwap {n : ℕ} (α : BiIndexLT n) :
    biIndexSwap (biIndexSwap α) = α :=
  biIndexSwap.left_inv α

/-- Swapping the variables `x ↔ y` permutes `biIndexMonomial` via `biIndexSwap`. -/
@[simp]
theorem swapVars_biIndexMonomial {n : ℕ} (α : BiIndexLT n) :
    swapVars (biIndexMonomial α) = biIndexMonomial (biIndexSwap α) := by
  rcases α with ⟨d, k⟩
  simpa [biIndexMonomial_eq_canonicalBasisVec] using swapVars_canonicalBasisVec d.val k

/-- The family `biIndexMonomial : BiIndexLT n → MvPolynomial (Fin 2) ℝ` is linearly independent
over `ℝ`. -/
theorem linearIndependent_biIndexMonomial (n : ℕ) :
    LinearIndependent ℝ (biIndexMonomial (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg α
  let s : Fin 2 →₀ ℕ := bivExp (α.1.val - α.2.val) α.2.val
  have hα := congrArg (fun q : MvPolynomial (Fin 2) ℝ ↦ q.coeff s) hg
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hα
  have hterm : ∀ β : BiIndexLT n,
      (g β • biIndexMonomial β).coeff s = if β = α then g α else 0 := by
    intro β
    rw [MvPolynomial.coeff_smul, smul_eq_mul, biIndexMonomial_eq_canonicalBasisVec,
      canonicalBasisVec_apply, coeff_monomialBiv]
    by_cases hβα : β = α
    · subst hβα
      simp [s]
    · have hne : bivExp (β.1.val - β.2.val) β.2.val ≠ s := by
        intro heq
        obtain ⟨hsub, h2⟩ := bivExp_injective heq
        have h1 : β.1.val = α.1.val := by
          have hβle : β.2.val ≤ β.1.val := Nat.le_of_lt_succ β.2.isLt
          have hαle : α.2.val ≤ α.1.val := Nat.le_of_lt_succ α.2.isLt
          omega
        rcases β with ⟨d₁, k₁⟩
        rcases α with ⟨d₂, k₂⟩
        simp only at h1 h2
        have hd : d₁ = d₂ := Fin.ext h1
        subst hd
        exact hβα (congrArg (Sigma.mk _) (Fin.ext h2))
      simp [hne, hβα]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hα
  exact hα

/-! ### 2. Moment matrices `M_{n-1}` and `M_n` -/

private theorem posDef_gram_of_linearIndependent {ι : Type*} [Finite ι]
    {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ} (hu : IsPosDefFunctional u)
    {v : ι → MvPolynomial (Fin 2) ℝ} (hv : LinearIndependent ℝ v) :
    (Matrix.of fun i j ↦ u (v i * v j)).PosDef := by
  cases nonempty_fintype ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [mul_comm]
  · intro x hx
    let p : MvPolynomial (Fin 2) ℝ := ∑ i : ι, x i • v i
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply hx
      ext i
      exact Fintype.linearIndependent_iff.mp hv x hp0 i
    have hquad : star x ⬝ᵥ ((Matrix.of fun i j ↦ u (v i * v j)) *ᵥ x) = u (p * p) := by
      have lhs_eq :
          star x ⬝ᵥ ((Matrix.of fun i j ↦ u (v i * v j)) *ᵥ x) =
            ∑ i : ι, ∑ j : ι, x i * (u (v i * v j) * x j) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      have rhs_eq :
          u (p * p) = ∑ i : ι, ∑ j : ι, x i * x j * u (v i * v j) := by
        dsimp only [p]
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
      rw [lhs_eq, rhs_eq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad]
    exact (isPosDefFunctional_def u).mp hu p hp_ne

/-- The truncated moment matrix `M_{n-1}` of size `n(n+1)/2 × n(n+1)/2` indexed by monomials of
total degree `< n` (`0 × 0` with determinant `1` when `n = 0`). -/
noncomputable def momentMatrixLT (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    Matrix (BiIndexLT n) (BiIndexLT n) ℝ :=
  Matrix.of fun α β ↦ u (biIndexMonomial α * biIndexMonomial β)

/-- Definitional expansion of `momentMatrixLT`. -/
theorem momentMatrixLT_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    momentMatrixLT u n = Matrix.of fun α β ↦ u (biIndexMonomial α * biIndexMonomial β) := by rfl

/-- Entrywise evaluation of `momentMatrixLT`. -/
@[simp]
theorem momentMatrixLT_apply (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (α β : BiIndexLT n) :
    momentMatrixLT u n α β = u (biIndexMonomial α * biIndexMonomial β) := by rfl

/-- Blockwise correspondence between `momentMatrixLT` and the canonical basis Gram blocks
`⟨u, 𝕏_m 𝕏_n^T⟩`. -/
theorem momentMatrixLT_mk_eq_gramMatrix (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) {n : ℕ}
    (d₁ d₂ : Fin n) (k₁ : Fin (d₁.val + 1)) (k₂ : Fin (d₂.val + 1)) :
    momentMatrixLT u n ⟨d₁, k₁⟩ ⟨d₂, k₂⟩ =
      gramMatrix u canonicalBasisVec d₁.val d₂.val k₁ k₂ := by
  rw [momentMatrixLT_apply, gramMatrix_apply]
  rfl

/-- The moment matrix `M_n` of size `(n + 1)(n + 2) / 2` indexed by all monomials of total degree
`≤ n`. -/
noncomputable def momentMatrix (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    Matrix (BiIndexLE n) (BiIndexLE n) ℝ :=
  momentMatrixLT u (n + 1)

/-- Definitional expansion of `momentMatrix`. -/
theorem momentMatrix_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    momentMatrix u n = momentMatrixLT u (n + 1) := by rfl

/-- Entrywise evaluation of `momentMatrix`. -/
@[simp]
theorem momentMatrix_apply (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (α β : BiIndexLE n) :
    momentMatrix u n α β = u (biIndexMonomial α * biIndexMonomial β) := by rfl

/-- `momentMatrixLT u n` is symmetric. -/
theorem momentMatrixLT_isSymm (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    (momentMatrixLT u n).IsSymm := by
  ext α β
  simp [mul_comm]

/-- `momentMatrix u n` is symmetric. -/
theorem momentMatrix_isSymm (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ) :
    (momentMatrix u n).IsSymm :=
  momentMatrixLT_isSymm u (n + 1)

/-- For a positive-definite moment functional `u`, `momentMatrixLT u n` is positive definite. -/
theorem momentMatrixLT_posDef_of_isPosDefFunctional {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsPosDefFunctional u) (n : ℕ) :
    (momentMatrixLT u n).PosDef :=
  posDef_gram_of_linearIndependent hu (linearIndependent_biIndexMonomial n)

/-- For a positive-definite moment functional `u`, `momentMatrix u n` is positive definite. -/
theorem momentMatrix_posDef_of_isPosDefFunctional {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsPosDefFunctional u) (n : ℕ) :
    (momentMatrix u n).PosDef :=
  momentMatrixLT_posDef_of_isPosDefFunctional hu (n + 1)

/-- For a positive-definite moment functional `u`, `(momentMatrixLT u n).det > 0`. -/
theorem momentMatrixLT_det_pos_of_isPosDefFunctional {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsPosDefFunctional u) (n : ℕ) :
    0 < (momentMatrixLT u n).det :=
  (momentMatrixLT_posDef_of_isPosDefFunctional hu n).det_pos

/-- For a positive-definite moment functional `u`, `(momentMatrixLT u n).det ≠ 0`. -/
theorem momentMatrixLT_det_ne_zero_of_isPosDefFunctional {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsPosDefFunctional u) (n : ℕ) :
    (momentMatrixLT u n).det ≠ 0 :=
  (momentMatrixLT_det_pos_of_isPosDefFunctional hu n).ne'

/-! ### 3. Bordered moment matrix `M_{(n-k,k)}(x, y)` and determinantal polynomials -/

/-- The bordered polynomial moment matrix `M_{(n-k,k)}(x, y)` indexed by `Option (BiIndexLT n)`,
with `some α` indexing the `M_{n-1}` rows/columns and `none` indexing the polynomial border row
`(𝕏_0^T, …, 𝕏_{n-1}^T, x^{n-k} y^k)` and moment border column `⟨u, x^{n-k} y^k 𝕏_j⟩`. -/
noncomputable def borderedMomentMatrix (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) :
    Matrix (Option (BiIndexLT n)) (Option (BiIndexLT n)) (MvPolynomial (Fin 2) ℝ) :=
  Matrix.of fun r c ↦
    match r, c with
    | some α, some β => MvPolynomial.C (momentMatrixLT u n α β)
    | some α, none => MvPolynomial.C (u (canonicalBasisVec n k * biIndexMonomial α))
    | none, some β => biIndexMonomial β
    | none, none => canonicalBasisVec n k

/-- Definitional expansion of `borderedMomentMatrix`. -/
theorem borderedMomentMatrix_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) :
    borderedMomentMatrix u n k =
      Matrix.of fun r c ↦
        match r, c with
        | some α, some β => MvPolynomial.C (momentMatrixLT u n α β)
        | some α, none => MvPolynomial.C (u (canonicalBasisVec n k * biIndexMonomial α))
        | none, some β => biIndexMonomial β
        | none, none => canonicalBasisVec n k := by rfl

/-- Evaluation of `borderedMomentMatrix` on `(some α, some β)` in terms of `momentMatrixLT`. -/
theorem borderedMomentMatrix_some_some_eq (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) (α β : BiIndexLT n) :
    borderedMomentMatrix u n k (some α) (some β) = MvPolynomial.C (momentMatrixLT u n α β) := by
  rfl

/-- Evaluation of `borderedMomentMatrix` on `(some α, some β)`. -/
@[simp]
theorem borderedMomentMatrix_some_some (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) (α β : BiIndexLT n) :
    borderedMomentMatrix u n k (some α) (some β) =
      MvPolynomial.C (u (biIndexMonomial α * biIndexMonomial β)) := by rfl

/-- Evaluation of `borderedMomentMatrix` on `(some α, none)` in terms of `canonicalBasisVec`. -/
theorem borderedMomentMatrix_some_none_eq (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) (α : BiIndexLT n) :
    borderedMomentMatrix u n k (some α) none =
      MvPolynomial.C (u (canonicalBasisVec n k * biIndexMonomial α)) := by rfl

/-- Evaluation of `borderedMomentMatrix` on `(some α, none)`. -/
@[simp]
theorem borderedMomentMatrix_some_none (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) (α : BiIndexLT n) :
    borderedMomentMatrix u n k (some α) none =
      MvPolynomial.C (u (monomialBiv (n - k.val) k.val * biIndexMonomial α)) := by
  rw [borderedMomentMatrix_some_none_eq, canonicalBasisVec_apply]

/-- Evaluation of `borderedMomentMatrix` on `(none, some β)`. -/
@[simp]
theorem borderedMomentMatrix_none_some (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) (β : BiIndexLT n) :
    borderedMomentMatrix u n k none (some β) = biIndexMonomial β := by rfl

/-- Evaluation of `borderedMomentMatrix` on `(none, none)` in terms of `canonicalBasisVec`. -/
theorem borderedMomentMatrix_none_none_eq (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) :
    borderedMomentMatrix u n k none none = canonicalBasisVec n k := by rfl

/-- Evaluation of `borderedMomentMatrix` on `(none, none)`. -/
@[simp]
theorem borderedMomentMatrix_none_none (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) :
    borderedMomentMatrix u n k none none = monomialBiv (n - k.val) k.val := by
  rw [borderedMomentMatrix_none_none_eq, canonicalBasisVec_apply]

/-- The determinantal bivariate polynomial
`Q^n_{n-k,k}(x, y) = det(M_{(n-k,k)}(x, y)) / det(M_{n-1})`. -/
noncomputable def detConstructedPoly (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C ((momentMatrixLT u n).det)⁻¹ * (borderedMomentMatrix u n k).det

/-- Definitional expansion of `detConstructedPoly`. -/
theorem detConstructedPoly_def (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) :
    detConstructedPoly u n k =
      MvPolynomial.C ((momentMatrixLT u n).det)⁻¹ * (borderedMomentMatrix u n k).det := by rfl

/-! ### 4. Cofactor expansion, orthogonality, and MOPS construction -/

private noncomputable def borderedScalar (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) (γ : BiIndexLT n) : Option (BiIndexLT n) → ℝ
  | some β => momentMatrixLT u n γ β
  | none => u (canonicalBasisVec n k * biIndexMonomial γ)

private theorem borderedMomentMatrix_some_eq_C (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) (γ : BiIndexLT n) (c : Option (BiIndexLT n)) :
    borderedMomentMatrix u n k (some γ) c = MvPolynomial.C (borderedScalar u n k γ c) := by
  cases c <;> rfl

/-- Expansion of `det(M_{(n-k,k)}(x, y))` along the polynomial border row into its leading term
`det(M_{n-1}) x^{n-k} y^k` plus a linear combination of lower-degree monomials `biIndexMonomial β`.
-/
theorem det_borderedMomentMatrix_eq_add_sum (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) :
    ∃ c : BiIndexLT n → ℝ,
      (borderedMomentMatrix u n k).det =
        MvPolynomial.C ((momentMatrixLT u n).det) * canonicalBasisVec n k +
          ∑ β : BiIndexLT n, MvPolynomial.C (c β) * biIndexMonomial β := by
  let M := borderedMomentMatrix u n k
  let σOf : Option (BiIndexLT n) × Equiv.Perm (BiIndexLT n) ≃ Equiv.Perm (Option (BiIndexLT n)) :=
    Equiv.Perm.decomposeOption.symm
  refine ⟨fun β ↦ ∑ e : Equiv.Perm (BiIndexLT n),
      Equiv.Perm.sign (σOf (some β, e)) •
        ∏ γ : BiIndexLT n, borderedScalar u n k γ (σOf (some β, e) (some γ)), ?_⟩
  have hdet : M.det =
      ∑ σ : Equiv.Perm (Option (BiIndexLT n)),
        MvPolynomial.C (Equiv.Perm.sign σ •
          ∏ γ : BiIndexLT n, borderedScalar u n k γ (σ (some γ))) * M none (σ none) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Fintype.prod_option]
    have hprod :
        (∏ γ : BiIndexLT n, Mᵀ (σ (some γ)) (some γ)) =
          MvPolynomial.C (∏ γ : BiIndexLT n, borderedScalar u n k γ (σ (some γ))) := by
      simp only [Matrix.transpose_apply, M, borderedMomentMatrix_some_eq_C, ← map_prod]
    rw [Matrix.transpose_apply, hprod, mul_comm (M none (σ none)), Units.smul_def,
      Units.smul_def, map_zsmul, smul_mul_assoc]
  rw [hdet, ← Equiv.sum_comp σOf, Fintype.sum_prod_type, Fintype.sum_option]
  congr 1
  · have hnone :
        (∑ e : Equiv.Perm (BiIndexLT n),
          MvPolynomial.C (Equiv.Perm.sign (σOf (none, e)) •
            ∏ γ : BiIndexLT n, borderedScalar u n k γ (σOf (none, e) (some γ))) *
            M none (σOf (none, e) none)) =
        MvPolynomial.C ((momentMatrixLT u n)ᵀ.det) * canonicalBasisVec n k := by
      rw [Matrix.det_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hsign : Equiv.Perm.sign (σOf (none, e)) = Equiv.Perm.sign e :=
        Equiv.Perm.decomposeOption_symm_sign e
      have h0 : σOf (none, e) none = none := by
        simp [σOf]
      have hγ : ∀ γ : BiIndexLT n, σOf (none, e) (some γ) = some (e γ) := fun γ ↦ by
        simp [σOf]
      rw [hsign, h0]
      simp only [hγ, borderedScalar, M, borderedMomentMatrix_none_none_eq, Matrix.transpose_apply]
    rw [hnone, Matrix.det_transpose]
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h0 : σOf (some β, e) none = some β := by
      simp [σOf]
    rw [h0]
    rfl

/-- For `n ≥ 1`, `det(M_{(n-k,k)}(x, y)) - det(M_{n-1}) x^{n-k} y^k` has total degree at most
`n - 1`. -/
theorem det_borderedMomentMatrix_sub_mem_restrictTotalDegree
    (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) :
    (borderedMomentMatrix u n k).det -
      MvPolynomial.C ((momentMatrixLT u n).det) * canonicalBasisVec n k ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ (n - 1) := by
  obtain ⟨c, hc⟩ := det_borderedMomentMatrix_eq_add_sum u n k
  rw [hc, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun β _ ↦ ?_
  rw [MvPolynomial.C_mul']
  refine Submodule.smul_mem _ (c β) ?_
  rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_biIndexMonomial]
  have hlt := β.1.isLt
  omega

/-- At degree `0`, `(borderedMomentMatrix u 0 k).det = 1`. -/
theorem det_borderedMomentMatrix_zero (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (k : Fin 1) :
    (borderedMomentMatrix u 0 k).det = 1 := by
  obtain ⟨c, hc⟩ := det_borderedMomentMatrix_eq_add_sum u 0 k
  rw [hc, Matrix.det_isEmpty, map_one, one_mul, canonicalBasisVec_zero]
  simp [BiIndexLT]

/-- At degree `0`, `detConstructedPoly u 0 k = 1` for every functional `u`. -/
@[simp]
theorem detConstructedPoly_zero (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (k : Fin 1) :
    detConstructedPoly u 0 k = 1 := by
  rw [detConstructedPoly_def, Matrix.det_isEmpty, inv_one, map_one, one_mul,
    det_borderedMomentMatrix_zero]

/-- Whenever `det(M_{n-1}) ≠ 0`, `detConstructedPoly u n k` is monic of degree `n` with leading
monomial `x^{n-k} y^k`. -/
theorem detConstructedPoly_isMonic {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ} {n : ℕ}
    (hdet : (momentMatrixLT u n).det ≠ 0) (k : Fin (n + 1)) :
    IsMonicBivPoly n k (detConstructedPoly u n k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [detConstructedPoly_zero, isMonicBivPoly_zero_iff]
  · rw [isMonicBivPoly_iff_sub_mem hn]
    obtain ⟨c, hc⟩ := det_borderedMomentMatrix_eq_add_sum u n k
    have hexp : detConstructedPoly u n k - canonicalBasisVec n k =
        ∑ β : BiIndexLT n,
          (((momentMatrixLT u n).det)⁻¹ * c β) • biIndexMonomial β := by
      rw [detConstructedPoly_def, hc, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet,
        map_one, one_mul, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← mul_assoc, ← map_mul, MvPolynomial.C_mul']
    rw [hexp]
    refine Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ ?_
    rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_biIndexMonomial]
    have hlt := β.1.isLt
    omega

/-- Orthogonality of `det(M_{(n-k,k)}(x, y))` to every lower-degree monomial `biIndexMonomial α`:
pushing `u (biIndexMonomial α * ·)` into the polynomial border row produces a scalar matrix whose
`none` row coincides with its `some α` row. -/
theorem apply_det_borderedMomentMatrix_mul_biIndexMonomial
    (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ) (k : Fin (n + 1)) (α : BiIndexLT n) :
    u (biIndexMonomial α * (borderedMomentMatrix u n k).det) = 0 := by
  let M := borderedMomentMatrix u n k
  let φ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    u.comp (LinearMap.mul ℝ (MvPolynomial (Fin 2) ℝ) (biIndexMonomial α))
  let N : Matrix (Option (BiIndexLT n)) (Option (BiIndexLT n)) ℝ :=
    Matrix.of fun r c ↦
      match r with
      | some γ => borderedScalar u n k γ c
      | none => φ (M none c)
  have hrow : N none = N (some α) := by
    funext c
    cases c with
    | none =>
      simp [N, φ, M, borderedScalar, mul_comm]
    | some β =>
      simp [N, φ, M, borderedScalar]
  have hNdet : N.det = 0 := Matrix.det_zero_of_row_eq (by simp) hrow
  have hφ : φ M.det = Nᵀ.det := by
    rw [← Matrix.det_transpose, Matrix.det_apply, Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul]
    congr 1
    rw [Fintype.prod_option, Fintype.prod_option]
    simp only [Matrix.transpose_apply, M, borderedMomentMatrix_some_eq_C, ← map_prod]
    rw [mul_comm (borderedMomentMatrix u n k none (σ none)), MvPolynomial.C_mul', map_smul,
      smul_eq_mul, mul_comm]
    rfl
  change φ M.det = 0
  rw [hφ, Matrix.det_transpose, hNdet]

/-- `detConstructedPoly u n k` is `u`-orthogonal to `biIndexMonomial α` for all `α : BiIndexLT n`.
-/
theorem detConstructedPoly_ortho_biIndex (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) (α : BiIndexLT n) :
    u (detConstructedPoly u n k * biIndexMonomial α) = 0 := by
  rw [detConstructedPoly_def, MvPolynomial.C_mul', smul_mul_assoc, map_smul, mul_comm,
    apply_det_borderedMomentMatrix_mul_biIndexMonomial, smul_eq_mul, mul_zero]

/-- `detConstructedPoly u n k` is `u`-orthogonal to every bivariate polynomial `p` of total degree
strictly less than `n`. -/
theorem detConstructedPoly_ortho_of_totalDegree_lt (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ) (n : ℕ)
    (k : Fin (n + 1)) {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree < n) :
    u (detConstructedPoly u n k * p) = 0 := by
  conv_lhs => rw [mvPolynomial_eq_sum_monomialBiv p]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs_lt : s 0 + s 1 < n := by
    rw [← degree_eq_add_fin_two]
    exact lt_of_le_of_lt (MvPolynomial.le_totalDegree hs) hp
  let α : BiIndexLT n := ⟨⟨s 0 + s 1, hs_lt⟩, ⟨s 1, by simp⟩⟩
  have hmon : monomialBiv (s 0) (s 1) = biIndexMonomial α := by
    simp [α]
  rw [hmon, MvPolynomial.C_mul', mul_smul_comm, map_smul, detConstructedPoly_ortho_biIndex,
    smul_zero]

/-- Determinantal construction of the bivariate MOPS: for every positive-definite moment functional
`u`, `{detConstructedPoly u n}_{n ≥ 0}` is a monic orthogonal polynomial system with respect to
`u`. -/
theorem prop_construction_of_pol {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsPosDefFunctional u) :
    IsMOPS u (detConstructedPoly u) := by
  have hmonic : IsMonicPS (detConstructedPoly u) :=
    (isMonicPS_def _).mpr fun n k ↦
      detConstructedPoly_isMonic (momentMatrixLT_det_ne_zero_of_isPosDefFunctional hu n) k
  have hps : IsPolynomialSystem (detConstructedPoly u) := hmonic.isPolynomialSystem
  have hdeg := ((isPolynomialSystem_def _).mp hps).1
  have hli := ((isPolynomialSystem_def _).mp hps).2
  rw [isMOPS_def, isOPS_def]
  refine ⟨⟨hps, fun n ↦ ?_, fun m n hmn ↦ ?_⟩, hmonic⟩
  · rw [gramMatrix_def]
    exact posDef_gram_of_linearIndependent hu (hli n)
  · ext i j
    simp only [gramMatrix_apply, Matrix.zero_apply]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [mul_comm]
      exact detConstructedPoly_ortho_of_totalDegree_lt u n j (by rw [hdeg m i]; exact hlt)
    · exact absurd rfl hmn
    · exact detConstructedPoly_ortho_of_totalDegree_lt u m i (by rw [hdeg n j]; exact hgt)

/-- Every positive-definite bivariate moment functional admits an associated MOPS. -/
theorem exists_isMOPS_of_isPosDefFunctional {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsPosDefFunctional u) :
    ∃ Q, IsMOPS u Q :=
  ⟨detConstructedPoly u, prop_construction_of_pol hu⟩

/-! ### 5. Permutation-invariance proof of reflexivity for determinantal MOPS -/

/-- For a reflexive moment functional `u`, simultaneously permuting the rows and columns of
`momentMatrixLT u n` by `biIndexSwap` leaves `momentMatrixLT u n` unchanged. -/
theorem momentMatrixLT_submatrix_biIndexSwap {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) (n : ℕ) :
    (momentMatrixLT u n).submatrix biIndexSwap biIndexSwap = momentMatrixLT u n := by
  have hswap := (isReflexiveFunctional_iff_swapVars u).mp hu
  ext α β
  simp only [Matrix.submatrix_apply, momentMatrixLT_apply, ← swapVars_biIndexMonomial, ← map_mul]
  exact hswap _

/-- For a reflexive moment functional `u`, applying `swapVars` entrywise to
`borderedMomentMatrix u n k` yields `borderedMomentMatrix u n k.rev` with rows and columns
simultaneously permuted by `Equiv.optionCongr biIndexSwap`. -/
theorem map_swapVars_borderedMomentMatrix {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) (n : ℕ) (k : Fin (n + 1)) :
    swapVars.mapMatrix (borderedMomentMatrix u n k) =
      (borderedMomentMatrix u n k.rev).submatrix
        (Equiv.optionCongr biIndexSwap) (Equiv.optionCongr biIndexSwap) := by
  have hswap := (isReflexiveFunctional_iff_swapVars u).mp hu
  refine Matrix.ext fun r c ↦ ?_
  cases r with
  | none =>
    cases c with
    | none =>
      simpa [borderedMomentMatrix_none_none_eq] using swapVars_canonicalBasisVec n k
    | some β =>
      simp
  | some α =>
    cases c with
    | none =>
      simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, borderedMomentMatrix_some_none_eq,
        swapVars_C, Matrix.submatrix_apply, Equiv.optionCongr_apply, Option.map_some,
        Option.map_none]
      rw [← swapVars_canonicalBasisVec, ← swapVars_biIndexMonomial, ← map_mul, hswap]
    | some β =>
      simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, borderedMomentMatrix_some_some_eq,
        swapVars_C, Matrix.submatrix_apply, Equiv.optionCongr_apply, Option.map_some]
      congr 1
      have hM := congrArg (fun A ↦ A α β) (momentMatrixLT_submatrix_biIndexSwap hu n)
      exact hM.symm

/-- For a reflexive moment functional `u`, swapping variables `x ↔ y` in
`det(M_{(n-k,k)}(x, y))` equals `det(M_{(k,n-k)}(x, y))` since simultaneous row and column
permutations preserve the determinant. -/
theorem swapVars_det_borderedMomentMatrix {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) (n : ℕ) (k : Fin (n + 1)) :
    swapVars ((borderedMomentMatrix u n k).det) = (borderedMomentMatrix u n k.rev).det := by
  rw [AlgEquiv.map_det, map_swapVars_borderedMomentMatrix hu n k, Matrix.det_submatrix_equiv_self]

/-- For a reflexive moment functional `u`, `swapVars` maps `detConstructedPoly u n k` to
`detConstructedPoly u n k.rev`. -/
theorem swapVars_detConstructedPoly {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) (n : ℕ) (k : Fin (n + 1)) :
    swapVars (detConstructedPoly u n k) = detConstructedPoly u n k.rev := by
  rw [detConstructedPoly_def, map_mul, swapVars_C, swapVars_det_borderedMomentMatrix hu n k,
    detConstructedPoly_def]

/-- For a reflexive moment functional `u`, every degree-`n` determinantal polynomial vector
`detConstructedPoly u n` is reflexive. -/
theorem isReflexivePolyVec_detConstructedPoly {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) (n : ℕ) :
    IsReflexivePolyVec (detConstructedPoly u n) := by
  rw [isReflexivePolyVec_iff_swapVars]
  exact swapVars_detConstructedPoly hu n

/-- For a reflexive moment functional `u`, the determinantal polynomial system
`detConstructedPoly u` is reflexive. -/
theorem isReflexivePS_detConstructedPoly {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu : IsReflexiveFunctional u) :
    IsReflexivePS (detConstructedPoly u) :=
  (isReflexivePS_def _).mpr (isReflexivePolyVec_detConstructedPoly hu)

/-- For a positive-definite reflexive moment functional `u`, `detConstructedPoly u` is a reflexive
MOPS associated with `u`. -/
theorem detConstructedPoly_isMOPS_and_isReflexivePS {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hu_pos : IsPosDefFunctional u) (hu_ref : IsReflexiveFunctional u) :
    IsMOPS u (detConstructedPoly u) ∧ IsReflexivePS (detConstructedPoly u) :=
  ⟨prop_construction_of_pol hu_pos, isReflexivePS_detConstructedPoly hu_ref⟩

end Papers.arxiv_2310_08239
