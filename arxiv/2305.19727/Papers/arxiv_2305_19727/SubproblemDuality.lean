module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19727.ProximalKernels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Unbalanced Low-Rank Optimal Transport: Subproblem Duality and KL Regularity

This module formalizes dual-reconstructed primal variables (`dualPrimalQ`, `dualPrimalR`,
`dualPrimalG`), `g`-subproblem completion, unconditional `Q`-subproblem strong duality and unique
attainment, and scalar KL regularity, continuity, derivative,
convexity, and perturbation lemmas for *Unbalanced Low-rank Optimal Transport Solvers*
(`arXiv:2305.19727v1`).

## Source correspondence

- `sections/appendix.tex`:
  - Appendix C.1 dual-primal reconstruction, `g`-subproblem and `Q`-subproblem duality
    `\label{eq-primal-ent-simple}` (lines 191–236): `dualPrimalQ`, `dualPrimalR`, `dualPrimalG`,
    `subproblemPrimalG_eq`, `subproblemPrimalQ`, `subproblemDualQ`,
    `subproblemPrimalQ_sub_subproblemDualQ`, `subproblemPrimalQ_attained_and_strongDuality`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### 1. Dual-Primal Reconstruction and Unconditional `Q`-Subproblem Strong Duality -/

section Subproblems

variable {ι κ ρ : Type*}

/-- Dual-reconstructed primal factor `Q(f₁, h₁) = diag(e^{γ f₁}) ξ⁽¹⁾ diag(e^{γ h₁})`. -/
def dualPrimalQ (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) : Matrix ι ρ ℝ :=
  diagScaleMat (fun i ↦ Real.exp (γ * f₁ i)) Ξ₁ (fun l ↦ Real.exp (γ * h₁ l))

theorem dualPrimalQ_def (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ) :
    dualPrimalQ γ Ξ₁ f₁ h₁ =
      diagScaleMat (fun i ↦ Real.exp (γ * f₁ i)) Ξ₁ (fun l ↦ Real.exp (γ * h₁ l)) := (rfl)

@[simp, grind =]
theorem dualPrimalQ_apply (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ)
    (i : ι) (l : ρ) :
    dualPrimalQ γ Ξ₁ f₁ h₁ i l = Real.exp (γ * f₁ i) * Ξ₁ i l * Real.exp (γ * h₁ l) := by
  rw [dualPrimalQ, diagScaleMat_apply]

/-- Dual-reconstructed primal factor `R(f₂, h₂) = diag(e^{γ f₂}) ξ⁽²⁾ diag(e^{γ h₂})`. -/
def dualPrimalR (γ : ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) : Matrix κ ρ ℝ :=
  diagScaleMat (fun j ↦ Real.exp (γ * f₂ j)) Ξ₂ (fun l ↦ Real.exp (γ * h₂ l))

theorem dualPrimalR_def (γ : ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    dualPrimalR γ Ξ₂ f₂ h₂ =
      diagScaleMat (fun j ↦ Real.exp (γ * f₂ j)) Ξ₂ (fun l ↦ Real.exp (γ * h₂ l)) := (rfl)

@[simp, grind =]
theorem dualPrimalR_apply (γ : ℝ) (Ξ₂ : Matrix κ ρ ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ)
    (j : κ) (l : ρ) :
    dualPrimalR γ Ξ₂ f₂ h₂ j l = Real.exp (γ * f₂ j) * Ξ₂ j l * Real.exp (γ * h₂ l) := by
  rw [dualPrimalR, diagScaleMat_apply]

/-- Dual-reconstructed latent mass vector `g(h₁, h₂) = ξ⁽³⁾ ⊙ e^{-γ (h₁ + h₂)}`. -/
def dualPrimalG (γ : ℝ) (ξ₃ : ρ → ℝ) (h₁ h₂ : ρ → ℝ) (l : ρ) : ℝ :=
  ξ₃ l * Real.exp (-γ * (h₁ l + h₂ l))

theorem dualPrimalG_def (γ : ℝ) (ξ₃ : ρ → ℝ) (h₁ h₂ : ρ → ℝ) (l : ρ) :
    dualPrimalG γ ξ₃ h₁ h₂ l = ξ₃ l * Real.exp (-γ * (h₁ l + h₂ l)) := (rfl)

@[simp, grind =]
theorem dualPrimalG_apply (γ : ℝ) (ξ₃ : ρ → ℝ) (h₁ h₂ : ρ → ℝ) (l : ρ) :
    dualPrimalG γ ξ₃ h₁ h₂ l = ξ₃ l * Real.exp (-γ * (h₁ l + h₂ l)) := (rfl)

/-- Strict positivity of `dualPrimalQ γ Ξ₁ f₁ h₁` when `Ξ₁` is strictly positive. -/
theorem isPosMat_dualPrimalQ (γ : ℝ) {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) : IsPosMat (dualPrimalQ γ Ξ₁ f₁ h₁) :=
  isPosMat_iff.mpr fun i l ↦ by
    rw [dualPrimalQ_apply]
    exact mul_pos (mul_pos (Real.exp_pos _) (isPosMat_iff.mp hΞ₁ i l)) (Real.exp_pos _)

/-- Strict positivity of `dualPrimalR γ Ξ₂ f₂ h₂` when `Ξ₂` is strictly positive. -/
theorem isPosMat_dualPrimalR (γ : ℝ) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    (f₂ : κ → ℝ) (h₂ : ρ → ℝ) : IsPosMat (dualPrimalR γ Ξ₂ f₂ h₂) :=
  isPosMat_iff.mpr fun j l ↦ by
    rw [dualPrimalR_apply]
    exact mul_pos (mul_pos (Real.exp_pos _) (isPosMat_iff.mp hΞ₂ j l)) (Real.exp_pos _)

/-- Strict positivity of `dualPrimalG γ ξ₃ h₁ h₂` when `ξ₃` is strictly positive. -/
theorem isPosVec_dualPrimalG (γ : ℝ) {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) (h₁ h₂ : ρ → ℝ) :
    IsPosVec (dualPrimalG γ ξ₃ h₁ h₂) :=
  isPosVec_iff.mpr fun l ↦ mul_pos (isPosVec_iff.mp hξ₃ l) (Real.exp_pos _)

/-- Row sum `(dualPrimalQ γ Ξ₁ f₁ h₁ 1_r)_i = e^{γ f₁_i} ∑_l Ξ₁_{i, l} e^{γ h₁_l}`. -/
theorem rowSum_dualPrimalQ [Fintype ρ] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ)
    (i : ι) :
    (dualPrimalQ γ Ξ₁ f₁ h₁).rowSum i =
      Real.exp (γ * f₁ i) * ∑ l, Ξ₁ i l * Real.exp (γ * h₁ l) := by
  simp only [Matrix.rowSum_apply, dualPrimalQ_apply, mul_assoc, ← Finset.mul_sum]

/-- Column sum `((dualPrimalQ γ Ξ₁ f₁ h₁)ᵀ 1_n)_l = (∑_i Ξ₁_{i, l} e^{γ f₁_i}) e^{γ h₁_l}`. -/
theorem colSum_dualPrimalQ [Fintype ι] (γ : ℝ) (Ξ₁ : Matrix ι ρ ℝ) (f₁ : ι → ℝ) (h₁ : ρ → ℝ)
    (l : ρ) :
    (dualPrimalQ γ Ξ₁ f₁ h₁).colSum l =
      (∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) * Real.exp (γ * h₁ l) := by
  simp only [Matrix.colSum_apply, dualPrimalQ_apply, ← Finset.sum_mul]
  exact congrArg (· * Real.exp (γ * h₁ l)) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

/-- Exact completion-of-KL identity for the `g`-subproblem in the Lagrangian decomposition. -/
theorem subproblemPrimalG_eq [Fintype ρ] {γ : ℝ} (hγ : γ ≠ 0) {g ξ₃ : ρ → ℝ}
    (hg : IsNonnegVec g) (hξ₃ : IsPosVec ξ₃) (lam₁ lam₂ : ρ → ℝ) :
    (1 / γ) * klDivVec g ξ₃ + g ⬝ᵥ (lam₁ + lam₂) =
      -(1 / γ) * ((fun l ↦ Real.exp (-γ * (lam₁ l + lam₂ l)) - 1) ⬝ᵥ ξ₃) +
        (1 / γ) * klDivVec g (dualPrimalG γ ξ₃ lam₁ lam₂) := by
  have h1 : (1 / γ) ≠ 0 := one_div_ne_zero hγ
  have h2 := dotProduct_sub_klPenalty_eq hg hξ₃ h1 (fun l ↦ -(lam₁ l + lam₂ l))
  have hexp : ∀ l, -(lam₁ l + lam₂ l) / (1 / γ) = -γ * (lam₁ l + lam₂ l) := fun l ↦ by
    field_simp
  have hinner : g ⬝ᵥ (fun l ↦ -(lam₁ l + lam₂ l)) = -(g ⬝ᵥ (lam₁ + lam₂)) := by
    simp only [dotProduct, Pi.add_apply, mul_neg, Finset.sum_neg_distrib]
  simp_rw [klPenalty_def, hexp, hinner] at h2
  change (1 / γ) * klDivVec g ξ₃ + g ⬝ᵥ (lam₁ + lam₂) =
    -(1 / γ) * ((fun l ↦ Real.exp (-γ * (lam₁ l + lam₂ l)) - 1) ⬝ᵥ ξ₃) +
      (1 / γ) * klDivVec g (fun l ↦ ξ₃ l * Real.exp (-γ * (lam₁ l + lam₂ l)))
  linarith

/-- Primal objective `(1 / γ) KL(Q, Ξ₁) + F_{τ₁, a}(Q 1_r) - ⟨lam₁, Qᵀ 1_n⟩` for `Q`. -/
def subproblemPrimalQ [Fintype ι] [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (lam₁ : ρ → ℝ) (Q : Matrix ι ρ ℝ) : ℝ :=
  (1 / γ) * klDivMat Q Ξ₁ + klPenalty τ₁ a Q.rowSum - lam₁ ⬝ᵥ Q.colSum

theorem subproblemPrimalQ_def [Fintype ι] [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (lam₁ : ρ → ℝ) (Q : Matrix ι ρ ℝ) :
    subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ Q =
      (1 / γ) * klDivMat Q Ξ₁ + klPenalty τ₁ a Q.rowSum - lam₁ ⬝ᵥ Q.colSum := (rfl)

/-- Dual objective `-F_{τ₁, a}^*(-f₁) - (1 / γ) ⟨e^{γ(f₁ ⊕ lam₁)} - 1, Ξ₁⟩` for `Q`. -/
def subproblemDualQ [Fintype ι] [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ) (Ξ₁ : Matrix ι ρ ℝ)
    (lam₁ : ρ → ℝ) (f₁ : ι → ℝ) : ℝ :=
  -klPenaltyConj τ₁ a (-f₁) -
    (1 / γ) * ⟪Matrix.of fun i l ↦ Real.exp (γ * (f₁ i + lam₁ l)) - 1, Ξ₁⟫_ℝ

theorem subproblemDualQ_def [Fintype ι] [Fintype ρ] (γ τ₁ : ℝ) (a : ι → ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (lam₁ : ρ → ℝ) (f₁ : ι → ℝ) :
    subproblemDualQ γ τ₁ a Ξ₁ lam₁ f₁ =
      -klPenaltyConj τ₁ a (-f₁) -
        (1 / γ) * ⟪Matrix.of fun i l ↦ Real.exp (γ * (f₁ i + lam₁ l)) - 1, Ξ₁⟫_ℝ := (rfl)

/-- Exact matrix completion-of-KL identity for the `Q`- and `R`-subproblems in the Lagrangian
decomposition. -/
theorem klMat_sub_dualPrimal_eq [Fintype ι] [Fintype ρ] {γ : ℝ} (hγ : γ ≠ 0)
    {Ξ : Matrix ι ρ ℝ} (hΞ : IsPosMat Ξ) {Q : Matrix ι ρ ℝ} (hQ : IsNonnegMat Q)
    (f : ι → ℝ) (h : ρ → ℝ) :
    (1 / γ) * klDivMat Q Ξ - Q.rowSum ⬝ᵥ f - h ⬝ᵥ Q.colSum +
        (1 / γ) * ⟪Matrix.of fun i l ↦ Real.exp (γ * (f i + h l)) - 1, Ξ⟫_ℝ =
      (1 / γ) * klDivMat Q (dualPrimalQ γ Ξ f h) := by
  have hlin : Q.rowSum ⬝ᵥ f + h ⬝ᵥ Q.colSum = ∑ i, ∑ l, Q i l * (f i + h l) := by
    simp only [dotProduct, Matrix.rowSum_apply, Matrix.colSum_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l i ↦ h l * Q i l),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h1 : (1 / γ) ≠ 0 := one_div_ne_zero hγ
  have hkl : (∑ i, ∑ l, Q i l * (f i + h l)) - (1 / γ) * klDivMat Q Ξ =
      (1 / γ) * ⟪Matrix.of fun i l ↦ Real.exp (γ * (f i + h l)) - 1, Ξ⟫_ℝ -
        (1 / γ) * klDivMat Q (dualPrimalQ γ Ξ f h) := by
    simp only [klDivMat_def, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.of_apply,
      dualPrimalQ_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hmul := mul_sub_klAtom_eq (isNonnegMat_iff.mp hQ i l) (isPosMat_iff.mp hΞ i l)
      h1 (f i + h l)
    have hexp : (f i + h l) / (1 / γ) = γ * (f i + h l) := by field_simp
    have hprod : Ξ i l * Real.exp (γ * (f i + h l)) =
        Real.exp (γ * f i) * Ξ i l * Real.exp (γ * h l) := by
      rw [mul_add, Real.exp_add]
      ring
    simp only [hexp] at hmul
    rw [hprod] at hmul
    linear_combination hmul
  linarith

/-- Exact primal–dual gap decomposition for the `Q`-subproblem. -/
theorem subproblemPrimalQ_sub_subproblemDualQ [Fintype ι] [Fintype ρ] {γ τ₁ : ℝ} (hγ : γ ≠ 0)
    (hτ₁ : 0 < τ₁) {a : ι → ℝ} (ha : IsPosVec a) {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁)
    {Q : Matrix ι ρ ℝ} (hQ : IsNonnegMat Q) (lam₁ : ρ → ℝ) (f₁ : ι → ℝ) :
    subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ Q - subproblemDualQ γ τ₁ a Ξ₁ lam₁ f₁ =
      (1 / γ) * klDivMat Q (dualPrimalQ γ Ξ₁ f₁ lam₁) +
        τ₁ * klDivVec Q.rowSum (fun i ↦ a i * Real.exp (-f₁ i / τ₁)) := by
  have hrow_Part :
      klPenalty τ₁ a Q.rowSum + Q.rowSum ⬝ᵥ f₁ + klPenaltyConj τ₁ a (-f₁) =
        τ₁ * klDivVec Q.rowSum (fun i ↦ a i * Real.exp (-f₁ i / τ₁)) := by
    have hconj := klPenaltyConj_eq ha hτ₁ (-f₁)
    have hvec := dotProduct_sub_klPenalty_eq (isNonnegVec_rowSum hQ) ha hτ₁.ne' (-f₁)
    have hneg : Q.rowSum ⬝ᵥ (-f₁) = -(Q.rowSum ⬝ᵥ f₁) := by
      simp only [dotProduct, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [hneg] at hvec
    simp only [Pi.neg_apply] at hconj hvec
    linarith
  have hmat_Part := klMat_sub_dualPrimal_eq hγ hΞ₁ hQ f₁ lam₁
  rw [subproblemPrimalQ_def, subproblemDualQ_def]
  linarith

/-- **Unconditional Strong Duality and Unique Attainment for the `Q`-Subproblem**:
For any `γ, τ₁ > 0`, `a > 0`, `Ξ₁ > 0`, `lam₁ : ρ → ℝ`, and `[Nonempty ρ]`, the `Q`-subproblem
primal `subproblemPrimalQ` attains its unique global minimum on `{Q | IsNonnegMat Q}` at a
strictly positive `Q* = dualPrimalQ γ Ξ₁ f₁* lam₁`, `subproblemDualQ` attains its global maximum at
`f₁*`, and `sInf (subproblemPrimalQ '' {Q | IsNonnegMat Q}) =
sSup (Set.range (subproblemDualQ ...))`. -/
theorem subproblemPrimalQ_attained_and_strongDuality [Fintype ι] [Fintype ρ] [Nonempty ρ]
    {γ τ₁ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) {a : ι → ℝ} (ha : IsPosVec a)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) (lam₁ : ρ → ℝ) :
    ∃ (QStar : Matrix ι ρ ℝ) (f₁Star : ι → ℝ),
      IsPosMat QStar ∧
      QStar = dualPrimalQ γ Ξ₁ f₁Star lam₁ ∧
      IsLeast (subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ '' {Q | IsNonnegMat Q})
        (subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ QStar) ∧
      IsGreatest (Set.range (subproblemDualQ γ τ₁ a Ξ₁ lam₁))
        (subproblemDualQ γ τ₁ a Ξ₁ lam₁ f₁Star) ∧
      subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ QStar = subproblemDualQ γ τ₁ a Ξ₁ lam₁ f₁Star ∧
      (∀ Q, IsNonnegMat Q →
        subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ Q = subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ QStar →
        Q = QStar) ∧
      sInf (subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ '' {Q | IsNonnegMat Q}) =
        sSup (Set.range (subproblemDualQ γ τ₁ a Ξ₁ lam₁)) := by
  let f₁Star : ι → ℝ := fun i ↦
    (1 / γ) * Real.log ((a i / ∑ l, Ξ₁ i l * Real.exp (γ * lam₁ l)) ^ (τ₁ / (τ₁ + 1 / γ)))
  let QStar : Matrix ι ρ ℝ := dualPrimalQ γ Ξ₁ f₁Star lam₁
  have hQStar_pos : IsPosMat QStar := isPosMat_dualPrimalQ γ hΞ₁ f₁Star lam₁
  have hrowQ : QStar.rowSum = fun i ↦ a i * Real.exp (-f₁Star i / τ₁) := by
    funext i
    rw [rowSum_dualPrimalQ]
    let w := ∑ l, Ξ₁ i l * Real.exp (γ * lam₁ l)
    have hw : 0 < w :=
      Finset.sum_pos (fun l _ ↦ mul_pos (isPosMat_iff.mp hΞ₁ i l) (Real.exp_pos _))
        Finset.univ_nonempty
    have hdiv : 0 < a i / w := div_pos (isPosVec_iff.mp ha i) hw
    have hfStar : f₁Star i = (1 / γ) * (τ₁ / (τ₁ + 1 / γ)) * Real.log (a i / w) := by
      simp only [f₁Star, w, Real.log_rpow hdiv]
      ring
    have hsum_log : γ * f₁Star i + f₁Star i / τ₁ = Real.log (a i / w) := by
      rw [hfStar]
      have hγne : γ ≠ 0 := hγ.ne'
      have hτne : τ₁ ≠ 0 := hτ₁.ne'
      have hden : τ₁ + 1 / γ ≠ 0 := (add_pos hτ₁ (one_div_pos.mpr hγ)).ne'
      have hcoeff : γ * ((1 / γ) * (τ₁ / (τ₁ + 1 / γ))) +
          ((1 / γ) * (τ₁ / (τ₁ + 1 / γ))) / τ₁ = 1 := by field_simp
      calc
        γ * ((1 / γ) * (τ₁ / (τ₁ + 1 / γ)) * Real.log (a i / w)) +
            ((1 / γ) * (τ₁ / (τ₁ + 1 / γ)) * Real.log (a i / w)) / τ₁
            = (γ * ((1 / γ) * (τ₁ / (τ₁ + 1 / γ))) +
                ((1 / γ) * (τ₁ / (τ₁ + 1 / γ))) / τ₁) * Real.log (a i / w) := by ring
        _ = Real.log (a i / w) := by rw [hcoeff, one_mul]
    have hexp_eq : Real.exp (γ * f₁Star i) * Real.exp (f₁Star i / τ₁) = a i / w := by
      rw [← Real.exp_add, hsum_log, Real.exp_log hdiv]
    have hexp_cancel : Real.exp (f₁Star i / τ₁) * Real.exp (-f₁Star i / τ₁) = 1 := by
      rw [← Real.exp_add, show f₁Star i / τ₁ + -f₁Star i / τ₁ = 0 by ring, Real.exp_zero]
    change Real.exp (γ * f₁Star i) * w = a i * Real.exp (-f₁Star i / τ₁)
    calc
      Real.exp (γ * f₁Star i) * w
          = Real.exp (γ * f₁Star i) * (Real.exp (f₁Star i / τ₁) * Real.exp (-f₁Star i / τ₁)) *
              w := by rw [hexp_cancel, mul_one]
      _ = (Real.exp (γ * f₁Star i) * Real.exp (f₁Star i / τ₁)) * Real.exp (-f₁Star i / τ₁) *
            w := by ring
      _ = (a i / w) * Real.exp (-f₁Star i / τ₁) * w := by rw [hexp_eq]
      _ = a i * Real.exp (-f₁Star i / τ₁) := by rw [mul_right_comm, div_mul_cancel₀ _ hw.ne']
  have hgap_zero :
      subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ QStar = subproblemDualQ γ τ₁ a Ξ₁ lam₁ f₁Star := by
    rw [← sub_eq_zero,
      subproblemPrimalQ_sub_subproblemDualQ hγ.ne' hτ₁ ha hΞ₁ hQStar_pos.isNonnegMat lam₁ f₁Star,
      klDivMat_self hQStar_pos, hrowQ,
      klDivVec_self (isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp ha i) (Real.exp_pos _))]
    ring
  have hweak : ∀ (Q : Matrix ι ρ ℝ) (f₁ : ι → ℝ), IsNonnegMat Q →
      subproblemDualQ γ τ₁ a Ξ₁ lam₁ f₁ ≤ subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ Q := by
    intro Q f₁ hQ
    rw [← sub_nonneg,
      subproblemPrimalQ_sub_subproblemDualQ hγ.ne' hτ₁ ha hΞ₁ hQ lam₁ f₁]
    exact add_nonneg
      (mul_nonneg (one_div_nonneg.mpr hγ.le)
        (klDivMat_nonneg hQ (isPosMat_dualPrimalQ γ hΞ₁ f₁ lam₁)))
      (mul_nonneg hτ₁.le (klDivVec_nonneg (isNonnegVec_rowSum hQ)
        (isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp ha i) (Real.exp_pos _))))
  have hleast : IsLeast (subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ '' {Q | IsNonnegMat Q})
      (subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ QStar) := by
    refine ⟨⟨QStar, hQStar_pos.isNonnegMat, rfl⟩, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    rw [hgap_zero]
    exact hweak Q f₁Star hQ
  have hgreatest : IsGreatest (Set.range (subproblemDualQ γ τ₁ a Ξ₁ lam₁))
      (subproblemDualQ γ τ₁ a Ξ₁ lam₁ f₁Star) := by
    refine ⟨⟨f₁Star, rfl⟩, ?_⟩
    rintro _ ⟨f₁, rfl⟩
    rw [← hgap_zero]
    exact hweak QStar f₁ hQStar_pos.isNonnegMat
  have huniq : ∀ Q, IsNonnegMat Q →
      subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ Q = subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ QStar → Q = QStar := by
    intro Q hQ hEq
    have h0 : subproblemPrimalQ γ τ₁ a Ξ₁ lam₁ Q -
        subproblemDualQ γ τ₁ a Ξ₁ lam₁ f₁Star = 0 := by linarith
    rw [subproblemPrimalQ_sub_subproblemDualQ hγ.ne' hτ₁ ha hΞ₁ hQ lam₁ f₁Star] at h0
    have h1 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivMat_nonneg hQ hQStar_pos)
    let wVec : ι → ℝ := fun i ↦ a i * Real.exp (-f₁Star i / τ₁)
    have hwVec : IsPosVec wVec :=
      isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp ha i) (Real.exp_pos _)
    have h2 := mul_nonneg hτ₁.le (klDivVec_nonneg (isNonnegVec_rowSum hQ) hwVec)
    have e1 : (1 / γ) * klDivMat Q QStar = 0 := by linarith
    have e1' : klDivMat Q QStar = 0 := (mul_eq_zero.mp e1).resolve_left (one_div_ne_zero hγ.ne')
    exact (klDivMat_eq_zero_iff hQ hQStar_pos).mp e1'
  refine ⟨QStar, f₁Star, hQStar_pos, rfl, hleast, hgreatest, hgap_zero, huniq, ?_⟩
  rw [hleast.csInf_eq, hgreatest.csSup_eq, hgap_zero]

end Subproblems

/-! ### 2. Scalar KL Regularity, Derivatives, and Convex Perturbation Bounds -/

section KLRegularity

/-- On `p ≥ 0` and `q > 0`, `klAtom p q = p * log p - p * log q + q - p` (including `p = 0`). -/
theorem klAtom_eq_mul_log_sub_of_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    klAtom p q = p * Real.log p - p * Real.log q + q - p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp [klAtom_zero_left]
  · exact klAtom_eq_mul_log_sub hp' hq

/-- Continuity of `p ↦ klAtom p q` on `[0, ∞)` for `q > 0`. -/
theorem continuousOn_klAtom_left {q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun p : ℝ ↦ klAtom p q) (Set.Ici 0) := by
  have hcont : Continuous (fun p : ℝ ↦ p * Real.log p - p * Real.log q + q - p) :=
    (((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).add continuous_const).sub
      continuous_id)
  refine hcont.continuousOn.congr fun p hp ↦ ?_
  exact klAtom_eq_mul_log_sub_of_nonneg hp hq

/-- Derivative `d/dx klAtom x q = log(p / q)` at any `p > 0`, `q > 0`. -/
theorem hasDerivAt_klAtom {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    HasDerivAt (fun x : ℝ ↦ klAtom x q) (Real.log (p / q)) p := by
  let g : ℝ → ℝ := fun x ↦ x * Real.log x - x * Real.log q + q - x
  have hg : HasDerivAt g (Real.log (p / q)) p := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log p + p * p⁻¹) p :=
      (hasDerivAt_id p).mul (Real.hasDerivAt_log hp.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ x * Real.log q) (1 * Real.log q) p :=
      (hasDerivAt_id p).mul_const (Real.log q)
    have h3 : HasDerivAt (fun x : ℝ ↦ x) 1 p := hasDerivAt_id p
    convert ((h1.sub h2).add_const q).sub h3 using 1
    rw [Real.log_div hp.ne' hq.ne', mul_inv_cancel₀ hp.ne']
    ring
  have hev : (fun x : ℝ ↦ klAtom x q) =ᶠ[nhds p] g := by
    filter_upwards [eventually_gt_nhds hp] with x hx
    exact klAtom_eq_mul_log_sub hx hq
  exact hg.congr_of_eventuallyEq hev

/-- Exact convex-combination KL identity: for `p₁, p₂ ≥ 0`, `q > 0`, `t ∈ [0, 1]`, and
`m = (1 - t) * p₁ + t * p₂ > 0`,
`(1 - t) * klAtom p₁ q + t * klAtom p₂ q - klAtom m q = (1 - t) * klAtom p₁ m + t * klAtom p₂ m`. -/
theorem klAtom_convex_combo_sub_eq {p₁ p₂ q t : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq : 0 < q)
    (hm : 0 < (1 - t) * p₁ + t * p₂) :
    (1 - t) * klAtom p₁ q + t * klAtom p₂ q - klAtom ((1 - t) * p₁ + t * p₂) q =
      (1 - t) * klAtom p₁ ((1 - t) * p₁ + t * p₂) +
        t * klAtom p₂ ((1 - t) * p₁ + t * p₂) := by
  let m := (1 - t) * p₁ + t * p₂
  rw [klAtom_eq_mul_log_sub_of_nonneg hp₁ hq, klAtom_eq_mul_log_sub_of_nonneg hp₂ hq,
    klAtom_eq_mul_log_sub hm hq, klAtom_eq_mul_log_sub_of_nonneg hp₁ hm,
    klAtom_eq_mul_log_sub_of_nonneg hp₂ hm]
  change (1 - t) * (p₁ * Real.log p₁ - p₁ * Real.log q + q - p₁) +
      t * (p₂ * Real.log p₂ - p₂ * Real.log q + q - p₂) -
      (m * Real.log m - m * Real.log q + q - m) =
    (1 - t) * (p₁ * Real.log p₁ - p₁ * Real.log m + m - p₁) +
      t * (p₂ * Real.log p₂ - p₂ * Real.log m + m - p₂)
  dsimp only [m]
  ring

/-- Convexity of `p ↦ klAtom p q` on `[0, ∞)` in difference-quotient form:
`klAtom ((1 - t) * p + t * r) q - klAtom p q ≤ t * (klAtom r q - klAtom p q)` for
`p, r ≥ 0`, `q > 0`, and `t ∈ [0, 1]`. -/
theorem klAtom_convex_combo_sub_le {p r q t : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hq : 0 < q)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    klAtom ((1 - t) * p + t * r) q - klAtom p q ≤ t * (klAtom r q - klAtom p q) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hm_nn : 0 ≤ (1 - t) * p + t * r := add_nonneg (mul_nonneg h1t hp) (mul_nonneg ht0 hr)
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hm_eq : (1 - t) * p + t * r = 0 := hm0.symm
    have h_lhs : 0 ≤ (1 - t) * klAtom p q + t * klAtom r q - klAtom ((1 - t) * p + t * r) q := by
      rw [hm_eq, klAtom_zero_left]
      have h1tp : (1 - t) * p = 0 := by linarith [mul_nonneg h1t hp, mul_nonneg ht0 hr]
      have htr : t * r = 0 := by linarith [mul_nonneg h1t hp, mul_nonneg ht0 hr]
      have hleft : (1 - t) * klAtom p q = (1 - t) * q := by
        rcases mul_eq_zero.mp h1tp with h | h
        · simp [h]
        · simp [h, klAtom_zero_left]
      have hright : t * klAtom r q = t * q := by
        rcases mul_eq_zero.mp htr with h | h
        · simp [h]
        · simp [h, klAtom_zero_left]
      rw [hleft, hright]
      linarith
    linarith
  · have h_nonneg :
        0 ≤ (1 - t) * klAtom p q + t * klAtom r q - klAtom ((1 - t) * p + t * r) q := by
      rw [klAtom_convex_combo_sub_eq hp hr hq hm_pos]
      exact add_nonneg (mul_nonneg h1t (klAtom_nonneg hp hm_pos))
        (mul_nonneg ht0 (klAtom_nonneg hr hm_pos))
    linarith

/-- Perturbation identity from `0` to `t * r > 0`:
`klAtom (t * r) q - klAtom 0 q = t * (r * log t + (r * log (r / q) - r))`. -/
theorem klAtom_mul_sub_zero {r q t : ℝ} (hr : 0 < r) (hq : 0 < q) (ht : 0 < t) :
    klAtom (t * r) q - klAtom 0 q =
      t * (r * Real.log t + (r * Real.log (r / q) - r)) := by
  rw [klAtom_zero_left, klAtom_def, Real.log_div (mul_pos ht hr).ne' hq.ne',
    Real.log_mul ht.ne' hr.ne', Real.log_div hr.ne' hq.ne']
  ring

end KLRegularity

end Papers.arxiv_2305_19727
