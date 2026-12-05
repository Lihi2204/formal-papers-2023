module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Data.Matrix.Basis

/-!
# Affine Matrix Pencils and Universal Lagrange Intersection Polynomials

This file formalizes the second-moment parameter space, Definition 1, and
the universal polynomial matrix pencils `det M(λ)`, `adj M(λ)`, row-coefficient numerators and
denominators, inconsistency polynomial, and cleared Lagrange intersection polynomial `P̃(λ)` for
Kennerberg and Wit (2023), *Optimal worst-risk minimization in structural equation models with
random coefficients* (`arXiv:2307.15350v1`).

## Main declarations

* `SymIdx`, `EnvParamIdx`, `EnvParam`, `PairParamIdx`, `PairParam` — finite-dimensional Euclidean
  coordinates for pairs of environment second moments `(G₁, b₁, c₁, G₂, b₂, c₂)` with symmetric
  covariance matrices `G₁, G₂`.
* `affineCovMatrix`, `affineTargetVec`, `affineCovMatrixAt`, `affineTargetVecAt`, `quadRiskDiff`,
  `quadRiskDiffAt` — the affine matrix pencil `M(λ) = G₁ - λ (G₁ - G₂)`, affine target vector
  `C(λ) = b₁ - λ (b₁ - b₂)`, and risk difference `g(β)`.
* `detPencilPoly`, `adjPencilPoly`, `rowCoeffDen`, `rowCoeffNum`, `inconsistencyPoly`,
  `lagrangePoly` and their `*At` specializations — universal univariate polynomials over
  `MvPolynomial (PairParamIdx p) ℝ` and specializations at `θ`.
* `eval_detPencilAt`, `eval_adjPencilAt`, `eval_rowCoeffDenAt`, `eval_rowCoeffNumAt`,
  `eval_inconsistencyAt`, `eval_lagrangePolyAt`, `eval_lagrangePolyAt_eq_det_sq_mul_quadRiskDiff`,
  `natDegree_detPencilAt_le`, `natDegree_lagrangePolyAt_le` — evaluation identities and degree
  upper bounds.

## Source correspondence

* Section 4.1 parameter space and Definition 1 → `EnvParam`, `PairParam`,
  `affineCovMatrix`, `affineTargetVec`, `quadRiskDiff`.
* Appendix A Theorem 1 Steps 3–4 polynomial definitions → `detPencilPoly`, `adjPencilPoly`,
  `rowCoeffDen`, `rowCoeffNum`, `inconsistencyPoly`, `lagrangePoly`, and
  `eval_lagrangePolyAt_eq_det_sq_mul_quadRiskDiff`.

## Formalization Notes

None in this module (the generic degree `2p` of `lagrangePoly` is witnessed in
`Papers.arxiv_2307_15350.PencilGenericity`).
-/

public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Polynomial
open scoped Topology Matrix

/-! ### Parameter Space and Definition 1 -/

/-- Upper-triangular index type parameterizing symmetric `p × p` matrices. -/
abbrev SymIdx (p : ℕ) := { e : Fin p × Fin p // e.1 ≤ e.2 }

/-- Coordinate index type for one environment's second-moment parameters `(G, b, c)`. -/
abbrev EnvParamIdx (p : ℕ) := SymIdx p ⊕ Fin p ⊕ Unit

/-- Real parameter vector for one environment. -/
abbrev EnvParam (p : ℕ) := EnvParamIdx p → ℝ

/-- Coordinate index type for a pair of environments. -/
abbrev PairParamIdx (p : ℕ) := EnvParamIdx p ⊕ EnvParamIdx p

/-- Real parameter vector for a pair of environments, endowed with product Lebesgue measure. -/
abbrev PairParam (p : ℕ) := PairParamIdx p → ℝ

/-- Canonical upper-triangular index associated to matrix entry `(i, j)`. -/
def symIdxOf {p : ℕ} (i j : Fin p) : SymIdx p :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

/-- Unfolding equation for `symIdxOf`. -/
theorem symIdxOf_def {p : ℕ} (i j : Fin p) :
    symIdxOf i j = if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩ := (rfl)

theorem symIdxOf_comm {p : ℕ} (i j : Fin p) : symIdxOf i j = symIdxOf j i := by
  simp only [symIdxOf_def]
  split_ifs with h₁ h₂ h₂
  · ext <;> exact le_antisymm (by assumption) (by assumption)
  · rfl
  · rfl
  · exfalso; exact h₁ (le_of_not_ge h₂)

theorem symIdxOf_of_le {p : ℕ} {i j : Fin p} (h : i ≤ j) : symIdxOf i j = ⟨(i, j), h⟩ := by
  rw [symIdxOf_def, dite_eq_left h]

/-- Symmetric `p × p` covariance matrix extracted from `θ : EnvParam p`. -/
def symMatrixOf {p : ℕ} (θ : EnvParam p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ θ (Sum.inl (symIdxOf i j))

/-- Unfolding equation for `symMatrixOf`. -/
theorem symMatrixOf_def {p : ℕ} (θ : EnvParam p) :
    symMatrixOf θ = Matrix.of fun i j ↦ θ (Sum.inl (symIdxOf i j)) := (rfl)

@[simp] theorem symMatrixOf_apply {p : ℕ} (θ : EnvParam p) (i j : Fin p) :
    symMatrixOf θ i j = θ (Sum.inl (symIdxOf i j)) := (rfl)

/-- The covariance matrix extracted from any environment parameter vector is symmetric. -/
theorem symMatrixOf_isSymm {p : ℕ} (θ : EnvParam p) : (symMatrixOf θ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, symMatrixOf_apply]; rw [symIdxOf_comm]

/-- Cross-moment vector `b` extracted from `θ : EnvParam p`. -/
def crossVecOf {p : ℕ} (θ : EnvParam p) : Fin p → ℝ := fun i ↦ θ (Sum.inr (Sum.inl i))

/-- Unfolding equation for `crossVecOf`. -/
theorem crossVecOf_def {p : ℕ} (θ : EnvParam p) :
    crossVecOf θ = fun i ↦ θ (Sum.inr (Sum.inl i)) := (rfl)

@[simp] theorem crossVecOf_apply {p : ℕ} (θ : EnvParam p) (i : Fin p) :
    crossVecOf θ i = θ (Sum.inr (Sum.inl i)) := (rfl)

/-- Target second moment `c` extracted from `θ : EnvParam p`. -/
def targetSqOf {p : ℕ} (θ : EnvParam p) : ℝ := θ (Sum.inr (Sum.inr ()))

/-- Unfolding equation for `targetSqOf`. -/
theorem targetSqOf_def {p : ℕ} (θ : EnvParam p) : targetSqOf θ = θ (Sum.inr (Sum.inr ())) := (rfl)

/-- Pack `(G, b, c)` into an environment parameter vector `EnvParam p`. -/
def envParamOf {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) (c : ℝ) : EnvParam p
  | Sum.inl e => G e.1.1 e.1.2
  | Sum.inr (Sum.inl i) => b i
  | Sum.inr (Sum.inr ()) => c

@[simp] theorem envParamOf_inl {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) (c : ℝ)
    (e : SymIdx p) : envParamOf G b c (Sum.inl e) = G e.1.1 e.1.2 := (rfl)

@[simp] theorem envParamOf_inr_inl {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) (c : ℝ)
    (i : Fin p) : envParamOf G b c (Sum.inr (Sum.inl i)) = b i := (rfl)

@[simp] theorem envParamOf_inr_inr {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) (c : ℝ) :
    envParamOf G b c (Sum.inr (Sum.inr ())) = c := (rfl)

@[simp] theorem symMatrixOf_envParamOf {p : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsSymm)
    (b : Fin p → ℝ) (c : ℝ) : symMatrixOf (envParamOf G b c) = G := by
  ext i j; rw [symMatrixOf_apply]
  by_cases h : i ≤ j
  · simp [symIdxOf_of_le h]
  · simp only [symIdxOf_def, dite_eq_right h, envParamOf_inl]; exact hG.apply i j

@[simp] theorem crossVecOf_envParamOf {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ)
    (c : ℝ) : crossVecOf (envParamOf G b c) = b := (rfl)

@[simp] theorem targetSqOf_envParamOf {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ)
    (c : ℝ) : targetSqOf (envParamOf G b c) = c := (rfl)

/-- First environment component of a pair parameter vector. -/
def pairLeft {p : ℕ} (θ : PairParam p) : EnvParam p := θ ∘ Sum.inl

/-- Second environment component of a pair parameter vector. -/
def pairRight {p : ℕ} (θ : PairParam p) : EnvParam p := θ ∘ Sum.inr

/-- Combine two environment parameter vectors into a pair parameter vector. -/
def pairParamOf {p : ℕ} (θ₁ θ₂ : EnvParam p) : PairParam p := Sum.elim θ₁ θ₂

/-- Unfolding equation for `pairLeft`. -/
theorem pairLeft_def {p : ℕ} (θ : PairParam p) : pairLeft θ = θ ∘ Sum.inl := (rfl)

/-- Unfolding equation for `pairRight`. -/
theorem pairRight_def {p : ℕ} (θ : PairParam p) : pairRight θ = θ ∘ Sum.inr := (rfl)

@[simp] theorem pairLeft_pairParamOf {p : ℕ} (θ₁ θ₂ : EnvParam p) :
    pairLeft (pairParamOf θ₁ θ₂) = θ₁ := (rfl)

@[simp] theorem pairRight_pairParamOf {p : ℕ} (θ₁ θ₂ : EnvParam p) :
    pairRight (pairParamOf θ₁ θ₂) = θ₂ := (rfl)

/-- The affine covariate matrix `M(λ) = G₁ - λ (G₁ - G₂)` of Definition 1. -/
def affineCovMatrix {p : ℕ} (G₁ G₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    Matrix (Fin p) (Fin p) ℝ := G₁ - lam • (G₁ - G₂)

/-- Unfolding equation for `affineCovMatrix`. -/
theorem affineCovMatrix_def {p : ℕ} (G₁ G₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    affineCovMatrix G₁ G₂ lam = G₁ - lam • (G₁ - G₂) := (rfl)

@[simp] theorem affineCovMatrix_apply {p : ℕ} (G₁ G₂ : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ)
    (i j : Fin p) : affineCovMatrix G₁ G₂ lam i j = G₁ i j - lam * (G₁ i j - G₂ i j) := by
  rw [affineCovMatrix_def]; rfl

/-- The affine covariate matrix of two symmetric matrices is symmetric. -/
theorem affineCovMatrix_isSymm {p : ℕ} {G₁ G₂ : Matrix (Fin p) (Fin p) ℝ}
    (hG₁ : G₁.IsSymm) (hG₂ : G₂.IsSymm) (lam : ℝ) : (affineCovMatrix G₁ G₂ lam).IsSymm := by
  rw [affineCovMatrix_def]; exact hG₁.sub ((hG₁.sub hG₂).smul lam)

/-- The affine target vector `C(λ) = b₁ - λ (b₁ - b₂)` of Definition 1. -/
def affineTargetVec {p : ℕ} (b₁ b₂ : Fin p → ℝ) (lam : ℝ) : Fin p → ℝ := b₁ - lam • (b₁ - b₂)

/-- Unfolding equation for `affineTargetVec`. -/
theorem affineTargetVec_def {p : ℕ} (b₁ b₂ : Fin p → ℝ) (lam : ℝ) :
    affineTargetVec b₁ b₂ lam = b₁ - lam • (b₁ - b₂) := (rfl)

@[simp] theorem affineTargetVec_apply {p : ℕ} (b₁ b₂ : Fin p → ℝ) (lam : ℝ) (i : Fin p) :
    affineTargetVec b₁ b₂ lam i = b₁ i - lam * (b₁ i - b₂ i) := by
  rw [affineTargetVec_def]; rfl

/-- Affine covariate matrix associated to `θ : PairParam p` at scalar `λ`. -/
def affineCovMatrixAt {p : ℕ} (θ : PairParam p) (lam : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  affineCovMatrix (symMatrixOf (pairLeft θ)) (symMatrixOf (pairRight θ)) lam

/-- Unfolding equation for `affineCovMatrixAt`. -/
theorem affineCovMatrixAt_def {p : ℕ} (θ : PairParam p) (lam : ℝ) :
    affineCovMatrixAt θ lam =
      affineCovMatrix (symMatrixOf (pairLeft θ)) (symMatrixOf (pairRight θ)) lam := (rfl)

/-- For every `θ : PairParam p` and `λ : ℝ`, `affineCovMatrixAt θ λ` is symmetric. -/
theorem affineCovMatrixAt_isSymm {p : ℕ} (θ : PairParam p) (lam : ℝ) :
    (affineCovMatrixAt θ lam).IsSymm :=
  affineCovMatrix_isSymm (symMatrixOf_isSymm _) (symMatrixOf_isSymm _) lam

@[simp] theorem affineCovMatrixAt_pairParamOf {p : ℕ} {G₁ G₂ : Matrix (Fin p) (Fin p) ℝ}
    (hG₁ : G₁.IsSymm) (hG₂ : G₂.IsSymm) (b₁ b₂ : Fin p → ℝ) (c₁ c₂ lam : ℝ) :
    affineCovMatrixAt (pairParamOf (envParamOf G₁ b₁ c₁) (envParamOf G₂ b₂ c₂)) lam =
      affineCovMatrix G₁ G₂ lam := by simp [affineCovMatrixAt_def, hG₁, hG₂]

/-- Affine target vector associated to `θ : PairParam p` at scalar `λ`. -/
def affineTargetVecAt {p : ℕ} (θ : PairParam p) (lam : ℝ) : Fin p → ℝ :=
  affineTargetVec (crossVecOf (pairLeft θ)) (crossVecOf (pairRight θ)) lam

/-- Unfolding equation for `affineTargetVecAt`. -/
theorem affineTargetVecAt_def {p : ℕ} (θ : PairParam p) (lam : ℝ) :
    affineTargetVecAt θ lam =
      affineTargetVec (crossVecOf (pairLeft θ)) (crossVecOf (pairRight θ)) lam := (rfl)

@[simp] theorem affineTargetVecAt_pairParamOf {p : ℕ} (G₁ G₂ : Matrix (Fin p) (Fin p) ℝ)
    (b₁ b₂ : Fin p → ℝ) (c₁ c₂ lam : ℝ) :
    affineTargetVecAt (pairParamOf (envParamOf G₁ b₁ c₁) (envParamOf G₂ b₂ c₂)) lam =
      affineTargetVec b₁ b₂ lam := by simp [affineTargetVecAt_def]

/-- Quadratic risk difference `R₁(β) - R₂(β) = βᵀ (G₁ - G₂) β - 2 (b₁ - b₂)ᵀ β + (c₁ - c₂)`. -/
def quadRiskDiff {p : ℕ} (G₁ G₂ : Matrix (Fin p) (Fin p) ℝ) (b₁ b₂ : Fin p → ℝ)
    (c₁ c₂ : ℝ) (β : Fin p → ℝ) : ℝ :=
  β ⬝ᵥ ((G₁ - G₂) *ᵥ β) - 2 * ((b₁ - b₂) ⬝ᵥ β) + (c₁ - c₂)

/-- Unfolding equation for `quadRiskDiff`. -/
theorem quadRiskDiff_def {p : ℕ} (G₁ G₂ : Matrix (Fin p) (Fin p) ℝ) (b₁ b₂ : Fin p → ℝ)
    (c₁ c₂ : ℝ) (β : Fin p → ℝ) :
    quadRiskDiff G₁ G₂ b₁ b₂ c₁ c₂ β =
      β ⬝ᵥ ((G₁ - G₂) *ᵥ β) - 2 * ((b₁ - b₂) ⬝ᵥ β) + (c₁ - c₂) := (rfl)

/-- Quadratic risk difference evaluated at `θ : PairParam p` and `β : Fin p → ℝ`. -/
def quadRiskDiffAt {p : ℕ} (θ : PairParam p) (β : Fin p → ℝ) : ℝ :=
  quadRiskDiff (symMatrixOf (pairLeft θ)) (symMatrixOf (pairRight θ))
    (crossVecOf (pairLeft θ)) (crossVecOf (pairRight θ))
    (targetSqOf (pairLeft θ)) (targetSqOf (pairRight θ)) β

/-- Unfolding equation for `quadRiskDiffAt`. -/
theorem quadRiskDiffAt_def {p : ℕ} (θ : PairParam p) (β : Fin p → ℝ) :
    quadRiskDiffAt θ β =
      quadRiskDiff (symMatrixOf (pairLeft θ)) (symMatrixOf (pairRight θ))
        (crossVecOf (pairLeft θ)) (crossVecOf (pairRight θ))
        (targetSqOf (pairLeft θ)) (targetSqOf (pairRight θ)) β := (rfl)

/-! ### Universal Polynomial Pencils and Specializations -/

/-- Universal affine covariate matrix pencil over `MvPolynomial (PairParamIdx p) ℝ`. -/
noncomputable def affineCovMatrixPoly (p : ℕ) :
    Matrix (Fin p) (Fin p) (MvPolynomial (PairParamIdx p) ℝ)[X] :=
  Matrix.of fun i j ↦
    Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl (symIdxOf i j)))) -
      Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl (symIdxOf i j))) -
        MvPolynomial.X (Sum.inr (Sum.inl (symIdxOf i j)))) * Polynomial.X

/-- Unfolding equation for `affineCovMatrixPoly`. -/
theorem affineCovMatrixPoly_def (p : ℕ) :
    affineCovMatrixPoly p = Matrix.of fun i j ↦
      Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl (symIdxOf i j)))) -
        Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl (symIdxOf i j))) -
          MvPolynomial.X (Sum.inr (Sum.inl (symIdxOf i j)))) * Polynomial.X := (rfl)

/-- Universal affine target vector pencil over `MvPolynomial (PairParamIdx p) ℝ`. -/
noncomputable def affineTargetVecPoly (p : ℕ) :
    Fin p → (MvPolynomial (PairParamIdx p) ℝ)[X] := fun i ↦
  Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl i)))) -
    Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl i))) -
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl i)))) * Polynomial.X

/-- Unfolding equation for `affineTargetVecPoly`. -/
theorem affineTargetVecPoly_def (p : ℕ) :
    affineTargetVecPoly p = fun i ↦
      Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl i)))) -
        Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl i))) -
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl i)))) * Polynomial.X := (rfl)

/-- Universal determinant polynomial `det(M(λ))`. -/
noncomputable def detPencilPoly (p : ℕ) : (MvPolynomial (PairParamIdx p) ℝ)[X] :=
  (affineCovMatrixPoly p).det

/-- Unfolding equation for `detPencilPoly`. -/
theorem detPencilPoly_def (p : ℕ) : detPencilPoly p = (affineCovMatrixPoly p).det := (rfl)

/-- Universal adjugate matrix polynomial `adj(M(λ))`. -/
noncomputable def adjPencilPoly (p : ℕ) :
    Matrix (Fin p) (Fin p) (MvPolynomial (PairParamIdx p) ℝ)[X] :=
  (affineCovMatrixPoly p).adjugate

/-- Unfolding equation for `adjPencilPoly`. -/
theorem adjPencilPoly_def (p : ℕ) : adjPencilPoly p = (affineCovMatrixPoly p).adjugate := (rfl)

/-- Universal denominator polynomial `adj(M(λ))_{p-1, p-1}` for the rational row coefficients. -/
noncomputable def rowCoeffDen (p : ℕ) (hp : 0 < p) : (MvPolynomial (PairParamIdx p) ℝ)[X] :=
  adjPencilPoly p ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩

/-- Unfolding equation for `rowCoeffDen`. -/
theorem rowCoeffDen_def (p : ℕ) (hp : 0 < p) :
    rowCoeffDen p hp =
      adjPencilPoly p ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ :=
  (rfl)

/-- Universal numerator polynomial `-adj(M(λ))_{p-1, u}` for the `u`-th row coefficient. -/
noncomputable def rowCoeffNum (p : ℕ) (hp : 0 < p) (u : Fin (p - 1)) :
    (MvPolynomial (PairParamIdx p) ℝ)[X] :=
  -adjPencilPoly p ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
    ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩

/-- Unfolding equation for `rowCoeffNum`. -/
theorem rowCoeffNum_def (p : ℕ) (hp : 0 < p) (u : Fin (p - 1)) :
    rowCoeffNum p hp u = -adjPencilPoly p ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩
      ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩ := (rfl)

/-- Universal inconsistency polynomial `(adj(M(λ)) *ᵥ C(λ))_{p-1}`. -/
noncomputable def inconsistencyPoly (p : ℕ) (hp : 0 < p) :
    (MvPolynomial (PairParamIdx p) ℝ)[X] :=
  ∑ u : Fin p, adjPencilPoly p ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ u * affineTargetVecPoly p u

/-- Unfolding equation for `inconsistencyPoly`. -/
theorem inconsistencyPoly_def (p : ℕ) (hp : 0 < p) :
    inconsistencyPoly p hp =
      ∑ u : Fin p, adjPencilPoly p ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ u *
        affineTargetVecPoly p u := (rfl)

/-- Universal cleared Lagrange intersection polynomial `P̃(λ)`. -/
noncomputable def lagrangePoly (p : ℕ) : (MvPolynomial (PairParamIdx p) ℝ)[X] :=
  let v := adjPencilPoly p *ᵥ affineTargetVecPoly p
  (∑ u : Fin p, ∑ w : Fin p, v u *
    Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl (symIdxOf u w))) -
      MvPolynomial.X (Sum.inr (Sum.inl (symIdxOf u w)))) * v w) -
    2 * detPencilPoly p * (∑ u : Fin p, Polynomial.C
      (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl u))) -
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)))) * v u) +
    Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr ()))) -
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ())))) * detPencilPoly p ^ 2

/-- Unfolding equation for `lagrangePoly`. -/
theorem lagrangePoly_def (p : ℕ) :
    lagrangePoly p =
      (∑ u : Fin p, ∑ w : Fin p,
        (adjPencilPoly p *ᵥ affineTargetVecPoly p) u *
          Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl (symIdxOf u w))) -
            MvPolynomial.X (Sum.inr (Sum.inl (symIdxOf u w)))) *
          (adjPencilPoly p *ᵥ affineTargetVecPoly p) w) -
      2 * detPencilPoly p * (∑ u : Fin p, Polynomial.C
        (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl u))) -
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)))) *
        (adjPencilPoly p *ᵥ affineTargetVecPoly p) u) +
      Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr ()))) -
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ())))) * detPencilPoly p ^ 2 := (rfl)

/-- Specialized determinant polynomial `det(M(λ))` in `ℝ[X]` at `θ : PairParam p`. -/
noncomputable def detPencilAt {p : ℕ} (θ : PairParam p) : ℝ[X] :=
  (detPencilPoly p).map (MvPolynomial.eval θ)

/-- Unfolding equation for `detPencilAt`. -/
theorem detPencilAt_def {p : ℕ} (θ : PairParam p) :
    detPencilAt θ = (detPencilPoly p).map (MvPolynomial.eval θ) := (rfl)

/-- Specialized adjugate matrix polynomial `adj(M(λ))` over `ℝ[X]` at `θ : PairParam p`. -/
noncomputable def adjPencilAt {p : ℕ} (θ : PairParam p) : Matrix (Fin p) (Fin p) ℝ[X] :=
  (adjPencilPoly p).map (Polynomial.map (MvPolynomial.eval θ))

/-- Unfolding equation for `adjPencilAt`. -/
theorem adjPencilAt_def {p : ℕ} (θ : PairParam p) :
    adjPencilAt θ = (adjPencilPoly p).map (Polynomial.map (MvPolynomial.eval θ)) := (rfl)

/-- Specialized denominator polynomial `rowCoeffDen` in `ℝ[X]` at `θ : PairParam p`. -/
noncomputable def rowCoeffDenAt {p : ℕ} (θ : PairParam p) (hp : 0 < p) : ℝ[X] :=
  (rowCoeffDen p hp).map (MvPolynomial.eval θ)

/-- Unfolding equation for `rowCoeffDenAt`. -/
theorem rowCoeffDenAt_def {p : ℕ} (θ : PairParam p) (hp : 0 < p) :
    rowCoeffDenAt θ hp = (rowCoeffDen p hp).map (MvPolynomial.eval θ) := (rfl)

/-- Specialized numerator polynomial `rowCoeffNum` in `ℝ[X]` at `θ : PairParam p`. -/
noncomputable def rowCoeffNumAt {p : ℕ} (θ : PairParam p) (hp : 0 < p) (u : Fin (p - 1)) :
    ℝ[X] := (rowCoeffNum p hp u).map (MvPolynomial.eval θ)

/-- Unfolding equation for `rowCoeffNumAt`. -/
theorem rowCoeffNumAt_def {p : ℕ} (θ : PairParam p) (hp : 0 < p) (u : Fin (p - 1)) :
    rowCoeffNumAt θ hp u = (rowCoeffNum p hp u).map (MvPolynomial.eval θ) := (rfl)

/-- Specialized inconsistency polynomial in `ℝ[X]` at `θ : PairParam p`. -/
noncomputable def inconsistencyAt {p : ℕ} (θ : PairParam p) (hp : 0 < p) : ℝ[X] :=
  (inconsistencyPoly p hp).map (MvPolynomial.eval θ)

/-- Unfolding equation for `inconsistencyAt`. -/
theorem inconsistencyAt_def {p : ℕ} (θ : PairParam p) (hp : 0 < p) :
    inconsistencyAt θ hp = (inconsistencyPoly p hp).map (MvPolynomial.eval θ) := (rfl)

/-- Specialized cleared Lagrange intersection polynomial `P̃(λ)` in `ℝ[X]` at `θ`. -/
noncomputable def lagrangePolyAt {p : ℕ} (θ : PairParam p) : ℝ[X] :=
  (lagrangePoly p).map (MvPolynomial.eval θ)

/-- Unfolding equation for `lagrangePolyAt`. -/
theorem lagrangePolyAt_def {p : ℕ} (θ : PairParam p) :
    lagrangePolyAt θ = (lagrangePoly p).map (MvPolynomial.eval θ) := (rfl)

private noncomputable def evalAtRingHom {p : ℕ} (θ : PairParam p) (lam : ℝ) :
    (MvPolynomial (PairParamIdx p) ℝ)[X] →+* ℝ :=
  (Polynomial.evalRingHom lam).comp (Polynomial.mapRingHom (MvPolynomial.eval θ))

private lemma evalAtRingHom_apply {p : ℕ} (θ : PairParam p) (lam : ℝ)
    (P : (MvPolynomial (PairParamIdx p) ℝ)[X]) :
    evalAtRingHom θ lam P = (P.map (MvPolynomial.eval θ)).eval lam := (rfl)

private lemma evalAtRingHom_C {p : ℕ} (θ : PairParam p) (lam : ℝ)
    (e : MvPolynomial (PairParamIdx p) ℝ) :
    evalAtRingHom θ lam (Polynomial.C e) = MvPolynomial.eval θ e := by
  simp [evalAtRingHom_apply]

private lemma evalAtRingHom_mapMatrix_affineCovMatrixPoly {p : ℕ} (θ : PairParam p) (lam : ℝ) :
    (evalAtRingHom θ lam).mapMatrix (affineCovMatrixPoly p) = affineCovMatrixAt θ lam := by
  ext i j; simp [evalAtRingHom_apply, affineCovMatrixPoly_def, affineCovMatrixAt_def,
    pairLeft_def, pairRight_def, mul_comm lam]

private lemma evalAtRingHom_affineTargetVecPoly {p : ℕ} (θ : PairParam p) (lam : ℝ) (i : Fin p) :
    evalAtRingHom θ lam (affineTargetVecPoly p i) = affineTargetVecAt θ lam i := by
  simp [evalAtRingHom_apply, affineTargetVecPoly_def, affineTargetVecAt_def,
    pairLeft_def, pairRight_def, mul_comm lam]

@[simp] theorem eval_detPencilAt {p : ℕ} (θ : PairParam p) (lam : ℝ) :
    (detPencilAt θ).eval lam = (affineCovMatrixAt θ lam).det := by
  rw [detPencilAt_def, detPencilPoly_def, ← evalAtRingHom_apply, RingHom.map_det,
    evalAtRingHom_mapMatrix_affineCovMatrixPoly]

@[simp] theorem eval_adjPencilAt {p : ℕ} (θ : PairParam p) (i j : Fin p) (lam : ℝ) :
    (adjPencilAt θ i j).eval lam = (affineCovMatrixAt θ lam).adjugate i j := by
  rw [adjPencilAt_def, Matrix.map_apply, ← evalAtRingHom_apply]
  change (evalAtRingHom θ lam).mapMatrix (adjPencilPoly p) i j = _
  rw [adjPencilPoly_def, RingHom.map_adjugate, evalAtRingHom_mapMatrix_affineCovMatrixPoly]

@[simp] theorem eval_rowCoeffDenAt {p : ℕ} (θ : PairParam p) (hp : 0 < p) (lam : ℝ) :
    (rowCoeffDenAt θ hp).eval lam =
      (affineCovMatrixAt θ lam).adjugate
        ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
  rw [rowCoeffDenAt_def, rowCoeffDen_def, ← eval_adjPencilAt, adjPencilAt_def, Matrix.map_apply]

@[simp] theorem eval_rowCoeffNumAt {p : ℕ} (θ : PairParam p) (hp : 0 < p) (u : Fin (p - 1))
    (lam : ℝ) : (rowCoeffNumAt θ hp u).eval lam = -(affineCovMatrixAt θ lam).adjugate
      ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ ⟨u.val, Nat.lt_of_lt_of_le u.isLt (Nat.sub_le p 1)⟩ := by
  rw [rowCoeffNumAt_def, rowCoeffNum_def, Polynomial.map_neg, Polynomial.eval_neg,
    ← eval_adjPencilAt, adjPencilAt_def, Matrix.map_apply]

@[simp] theorem eval_inconsistencyAt {p : ℕ} (θ : PairParam p) (hp : 0 < p) (lam : ℝ) :
    (inconsistencyAt θ hp).eval lam =
      ((affineCovMatrixAt θ lam).adjugate *ᵥ affineTargetVecAt θ lam)
        ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
  rw [inconsistencyAt_def, inconsistencyPoly_def, ← evalAtRingHom_apply, map_sum, Matrix.mulVec]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_mul, evalAtRingHom_affineTargetVecPoly, evalAtRingHom_apply,
    ← Matrix.map_apply (f := Polynomial.map (MvPolynomial.eval θ)), ← adjPencilAt_def,
    eval_adjPencilAt]

/-- Explicit evaluation of `lagrangePolyAt θ` at `λ : ℝ` in terms of `adj(M(λ)) *ᵥ C(λ)`
and `det(M(λ))`. -/
theorem eval_lagrangePolyAt {p : ℕ} (θ : PairParam p) (lam : ℝ) :
    (lagrangePolyAt θ).eval lam =
      let v := (affineCovMatrixAt θ lam).adjugate *ᵥ affineTargetVecAt θ lam
      v ⬝ᵥ ((symMatrixOf (pairLeft θ) - symMatrixOf (pairRight θ)) *ᵥ v) -
        2 * (affineCovMatrixAt θ lam).det *
          ((crossVecOf (pairLeft θ) - crossVecOf (pairRight θ)) ⬝ᵥ v) +
        (targetSqOf (pairLeft θ) - targetSqOf (pairRight θ)) *
          (affineCovMatrixAt θ lam).det ^ 2 := by
  rw [lagrangePolyAt_def, lagrangePoly_def, ← evalAtRingHom_apply]
  have hv (u : Fin p) :
      evalAtRingHom θ lam ((adjPencilPoly p *ᵥ affineTargetVecPoly p) u) =
        ((affineCovMatrixAt θ lam).adjugate *ᵥ affineTargetVecAt θ lam) u := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, evalAtRingHom_affineTargetVecPoly]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [evalAtRingHom_apply, ← Matrix.map_apply (f := Polynomial.map (MvPolynomial.eval θ)),
      ← adjPencilAt_def, eval_adjPencilAt]
  have hdet : evalAtRingHom θ lam (detPencilPoly p) = (affineCovMatrixAt θ lam).det := by
    rw [evalAtRingHom_apply, ← detPencilAt_def, eval_detPencilAt]
  rw [map_add, map_sub, map_sum]
  have h1 : evalAtRingHom θ lam (2 * detPencilPoly p * ∑ u : Fin p, Polynomial.C
      (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl u))) -
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)))) *
      (adjPencilPoly p *ᵥ affineTargetVecPoly p) u) =
      2 * (affineCovMatrixAt θ lam).det *
        ((crossVecOf (pairLeft θ) - crossVecOf (pairRight θ)) ⬝ᵥ
          ((affineCovMatrixAt θ lam).adjugate *ᵥ affineTargetVecAt θ lam)) := by
    rw [map_mul, map_mul, map_ofNat, hdet, map_sum, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_mul, evalAtRingHom_C, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X, hv u]
    simp [crossVecOf_apply, pairLeft_def, pairRight_def, mul_assoc]
  have h2 : evalAtRingHom θ lam (Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr ()))) -
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ())))) * detPencilPoly p ^ 2) =
      (targetSqOf (pairLeft θ) - targetSqOf (pairRight θ)) *
        (affineCovMatrixAt θ lam).det ^ 2 := by
    rw [map_mul, map_pow, hdet, evalAtRingHom_C, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]
    simp [targetSqOf_def, pairLeft_def, pairRight_def]
  rw [h1, h2]
  congr 1; congr 1
  rw [dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_sum]
  conv_rhs => rhs; rw [Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_mul, map_mul, hv u, hv w, evalAtRingHom_C, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_X]
  simp [symMatrixOf_apply, pairLeft_def, pairRight_def]
  ring

/-- When `M(λ)` is invertible, `P̃(λ) = det(M(λ)) ^ 2 * (R₁(M(λ)⁻¹ C(λ)) - R₂(M(λ)⁻¹ C(λ)))`. -/
theorem eval_lagrangePolyAt_eq_det_sq_mul_quadRiskDiff {p : ℕ} (θ : PairParam p) {lam : ℝ}
    (hdet : (affineCovMatrixAt θ lam).det ≠ 0) :
    (lagrangePolyAt θ).eval lam =
      (affineCovMatrixAt θ lam).det ^ 2 *
        quadRiskDiffAt θ ((affineCovMatrixAt θ lam)⁻¹ *ᵥ affineTargetVecAt θ lam) := by
  let M := affineCovMatrixAt θ lam; let C := affineTargetVecAt θ lam
  have hβ : M.adjugate *ᵥ C = M.det • (M⁻¹ *ᵥ C) := by
    have hinv : M⁻¹ = M.det⁻¹ • M.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hdet, one_smul]
  rw [eval_lagrangePolyAt, quadRiskDiffAt_def, quadRiskDiff_def]
  change (M.adjugate *ᵥ C) ⬝ᵥ ((symMatrixOf (pairLeft θ) - symMatrixOf (pairRight θ)) *ᵥ
      (M.adjugate *ᵥ C)) - 2 * M.det * ((crossVecOf (pairLeft θ) - crossVecOf (pairRight θ)) ⬝ᵥ
      (M.adjugate *ᵥ C)) + (targetSqOf (pairLeft θ) - targetSqOf (pairRight θ)) * M.det ^ 2 = _
  rw [hβ, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma natDegree_det_le_of_natDegree_le_one {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R[X]) (hA : ∀ i j, (A i j).natDegree ≤ 1) :
    A.det.natDegree ≤ n := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i, A (σ i) i).natDegree ≤
      (∏ i, A (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin n, (A (σ i) i).natDegree ≤ ∑ _i : Fin n, 1 :=
        Finset.sum_le_sum fun i _ ↦ hA (σ i) i
    _ = n := by simp

private lemma natDegree_adjugate_le_of_natDegree_le_one {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R[X]) (hA : ∀ i j, (A i j).natDegree ≤ 1) (i j : Fin n) :
    (A.adjugate i j).natDegree ≤ n - 1 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ k, (A.updateRow j (Pi.single i 1)) (σ k) k).natDegree
      ≤ (∏ k, (A.updateRow j (Pi.single i 1)) (σ k) k).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  let k₀ : Fin n := σ⁻¹ j
  have hσk₀ : σ k₀ = j := σ.apply_symm_apply j
  have hk₀ : ((A.updateRow j (Pi.single i 1)) (σ k₀) k₀).natDegree = 0 := by
    rw [hσk₀, Matrix.updateRow_self]
    by_cases hki : k₀ = i <;> simp [hki]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hk₀, zero_add]
  calc ∑ k ∈ Finset.univ.erase k₀, ((A.updateRow j (Pi.single i 1)) (σ k) k).natDegree
      ≤ ∑ _k ∈ Finset.univ.erase k₀, 1 := Finset.sum_le_sum fun k hk ↦ by
        have hne : σ k ≠ j := fun h ↦
          (Finset.mem_erase.mp hk).1 (σ.injective (h.trans hσk₀.symm))
        rw [Matrix.updateRow_ne hne]; exact hA (σ k) k
    _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ k₀)]

private lemma natDegree_affineCovMatrixPoly_entry_le {p : ℕ} (i j : Fin p) :
    (affineCovMatrixPoly p i j).natDegree ≤ 1 := by
  rw [affineCovMatrixPoly_def, Matrix.of_apply]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
    (Polynomial.natDegree_mul_le.trans (by simp)))

private lemma natDegree_affineTargetVecPoly_entry_le {p : ℕ} (i : Fin p) :
    (affineTargetVecPoly p i).natDegree ≤ 1 := by
  rw [affineTargetVecPoly_def]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
    (Polynomial.natDegree_mul_le.trans (by simp)))

theorem natDegree_detPencilPoly_le (p : ℕ) : (detPencilPoly p).natDegree ≤ p := by
  rw [detPencilPoly_def]
  exact natDegree_det_le_of_natDegree_le_one _ natDegree_affineCovMatrixPoly_entry_le

theorem natDegree_adjPencilPoly_le {p : ℕ} (i j : Fin p) :
    (adjPencilPoly p i j).natDegree ≤ p - 1 := by
  rw [adjPencilPoly_def]
  exact natDegree_adjugate_le_of_natDegree_le_one _ natDegree_affineCovMatrixPoly_entry_le i j

theorem natDegree_lagrangePoly_le (p : ℕ) : (lagrangePoly p).natDegree ≤ 2 * p := by
  rw [lagrangePoly_def]
  have hv (u : Fin p) : ((adjPencilPoly p *ᵥ affineTargetVecPoly p) u).natDegree ≤ p := by
    have hp : 0 < p := u.pos
    change (∑ w : Fin p, adjPencilPoly p u w * affineTargetVecPoly p w).natDegree ≤ p
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun w _ ↦ ?_
    have hadj := natDegree_adjPencilPoly_le u w
    have hvec := natDegree_affineTargetVecPoly_entry_le w
    exact Polynomial.natDegree_mul_le.trans (by omega)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun u _ ↦
        Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun w _ ↦ ?_
      let c : (MvPolynomial (PairParamIdx p) ℝ)[X] :=
        Polynomial.C (MvPolynomial.X (Sum.inl (Sum.inl (symIdxOf u w))) -
          MvPolynomial.X (Sum.inr (Sum.inl (symIdxOf u w))))
      have hc : c.natDegree = 0 := Polynomial.natDegree_C _
      have h1 : ((adjPencilPoly p *ᵥ affineTargetVecPoly p) u * c).natDegree ≤ p :=
        (Polynomial.natDegree_mul_le (p := (adjPencilPoly p *ᵥ affineTargetVecPoly p) u)
          (q := c)).trans (by rw [hc, add_zero]; exact hv u)
      exact (Polynomial.natDegree_mul_le (p := (adjPencilPoly p *ᵥ affineTargetVecPoly p) u * c)
        (q := (adjPencilPoly p *ᵥ affineTargetVecPoly p) w)).trans
        ((Nat.add_le_add h1 (hv w)).trans_eq (by ring))
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hdet : (2 * detPencilPoly p).natDegree ≤ p :=
        (Polynomial.natDegree_mul_le (p := 2) (q := detPencilPoly p)).trans
          (by simpa using natDegree_detPencilPoly_le p)
      have hsum : (∑ u : Fin p, Polynomial.C
          (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl u))) -
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl u)))) *
          (adjPencilPoly p *ᵥ affineTargetVecPoly p) u).natDegree ≤ p :=
        Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun u _ ↦
          Polynomial.natDegree_mul_le.trans (by simpa using hv u)
      omega
  · refine Polynomial.natDegree_mul_le.trans ?_
    have hsq : (detPencilPoly p ^ 2).natDegree ≤ 2 * p :=
      Polynomial.natDegree_pow_le.trans (by have := natDegree_detPencilPoly_le p; omega)
    simpa using hsq

/-- Upper bound `natDegree ≤ p` on `detPencilAt θ`. -/
theorem natDegree_detPencilAt_le {p : ℕ} (θ : PairParam p) : (detPencilAt θ).natDegree ≤ p := by
  rw [detPencilAt_def]; exact (Polynomial.natDegree_map_le).trans (natDegree_detPencilPoly_le p)

/-- Upper bound `natDegree ≤ 2 * p` on `lagrangePolyAt θ`. -/
theorem natDegree_lagrangePolyAt_le {p : ℕ} (θ : PairParam p) :
    (lagrangePolyAt θ).natDegree ≤ 2 * p := by
  rw [lagrangePolyAt_def]; exact (Polynomial.natDegree_map_le).trans (natDegree_lagrangePoly_le p)

end Papers.arxiv_2307_15350
