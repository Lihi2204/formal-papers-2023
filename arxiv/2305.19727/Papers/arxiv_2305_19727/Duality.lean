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

public import Papers.arxiv_2305_19727.SubproblemDuality

/-!
# Unbalanced Low-Rank Optimal Transport: Primal–Dual Gap, KKT Conditions, and Uniqueness

This module formalizes the primal–dual gap decomposition, weak duality, KKT characterization of
zero duality gap, `BddBelow`/`BddAbove` guards, cube-root reconstruction of the optimal latent
marginal, conditional strong duality from KKT potentials, and strict convexity / uniqueness of
the primal minimizer for Proposition 1 in Section 3.1 and Appendix C.1 of
*Unbalanced Low-rank Optimal Transport Solvers* (`arXiv:2305.19727v1`).

## Source correspondence

- `sections/contrib.tex`:
  - Proposition 1 `\label{prop-dual}` and dual objective `\label{eq-dual-barycenter}`
    (lines 42–60): `barycenterPrimalObj_sub_barycenterDualObj`,
    `barycenterDualObj_le_barycenterPrimalObj`, `barycenterPrimalObj_eq_barycenterDualObj_iff`,
    `dualOptimal_g_pow_three_eq`, `dualOptimal_g_eq_rpow`, `barycenterStrongDuality_of_kkt`,
    `barycenterPrimalObj_minimizer_unique`.
- `sections/appendix.tex`:
  - Appendix C.1 proof of Proposition 1 (lines 191–262):
    `bddBelow_barycenterPrimalObj`, `bddAbove_barycenterDualObj`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### 1. Primal–Dual Gap Decomposition, Weak Duality, KKT Equivalence, and Bounds -/

section PrimalDualGap

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Exact primal–dual gap decomposition for the proximal KL barycenter problem on `Π_r`. -/
theorem barycenterPrimalObj_sub_barycenterDualObj
    {γ τ₁ τ₂ : ℝ} (hγ : γ ≠ 0) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g -
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ =
      (1 / γ) * klDivMat Q (dualPrimalQ γ Ξ₁ f₁ h₁) +
        (1 / γ) * klDivMat R (dualPrimalR γ Ξ₂ f₂ h₂) +
        (1 / γ) * klDivVec g (dualPrimalG γ ξ₃ h₁ h₂) +
        τ₁ * klDivVec Q.rowSum (fun i ↦ a i * Real.exp (-f₁ i / τ₁)) +
        τ₂ * klDivVec R.rowSum (fun j ↦ b j * Real.exp (-f₂ j / τ₂)) := by
  rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, hcolQ, hcolR⟩
  have hQ_gap := subproblemPrimalQ_sub_subproblemDualQ hγ hτ₁ ha hΞ₁ hQ h₁ f₁
  have hR_gap := subproblemPrimalQ_sub_subproblemDualQ hγ hτ₂ hb hΞ₂ hR h₂ f₂
  have hg_gap := subproblemPrimalG_eq hγ hg hξ₃ h₁ h₂
  have hcancel : g ⬝ᵥ (h₁ + h₂) - h₁ ⬝ᵥ Q.colSum - h₂ ⬝ᵥ R.colSum = 0 := by
    rw [hcolQ, hcolR]
    simp only [dotProduct, Pi.add_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun l _ ↦ by ring
  rw [barycenterPrimalObj_def, barycenterDualObj_def, klDivTuple_def, marginalPenalty_def]
  rw [subproblemPrimalQ_def, subproblemDualQ_def] at hQ_gap hR_gap
  have hR_eq : dualPrimalR γ Ξ₂ f₂ h₂ = dualPrimalQ γ Ξ₂ f₂ h₂ := by
    rw [dualPrimalR_def, dualPrimalQ_def]
  rw [hR_eq]
  linarith

/-- Weak duality `𝒟_k(f₁, h₁, f₂, h₂) ≤ barycenterPrimalObj(Q, R, g)` for `(Q, R, g) ∈ Π_r`. -/
theorem barycenterDualObj_le_barycenterPrimalObj
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ≤
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g := by
  rw [← sub_nonneg,
    barycenterPrimalObj_sub_barycenterDualObj hγ.ne' hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ hζ]
  rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
  let wa : ι → ℝ := fun i ↦ a i * Real.exp (-f₁ i / τ₁)
  let wb : κ → ℝ := fun j ↦ b j * Real.exp (-f₂ j / τ₂)
  have hwa : IsPosVec wa :=
    isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp ha i) (Real.exp_pos _)
  have hwb : IsPosVec wb :=
    isPosVec_iff.mpr fun j ↦ mul_pos (isPosVec_iff.mp hb j) (Real.exp_pos _)
  have h1 := mul_nonneg (one_div_nonneg.mpr hγ.le)
    (klDivMat_nonneg hQ (isPosMat_dualPrimalQ γ hΞ₁ f₁ h₁))
  have h2 := mul_nonneg (one_div_nonneg.mpr hγ.le)
    (klDivMat_nonneg hR (isPosMat_dualPrimalR γ hΞ₂ f₂ h₂))
  have h3 := mul_nonneg (one_div_nonneg.mpr hγ.le)
    (klDivVec_nonneg hg (isPosVec_dualPrimalG γ hξ₃ h₁ h₂))
  have h4 := mul_nonneg hτ₁.le (klDivVec_nonneg (isNonnegVec_rowSum hQ) hwa)
  have h5 := mul_nonneg hτ₂.le (klDivVec_nonneg (isNonnegVec_rowSum hR) hwb)
  linarith

/-- Primal–dual KKT characterization of zero duality gap on `Π_r`. -/
theorem barycenterPrimalObj_eq_barycenterDualObj_iff
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ) :
    barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ ↔
      Q = dualPrimalQ γ Ξ₁ f₁ h₁ ∧ R = dualPrimalR γ Ξ₂ f₂ h₂ ∧
        g = dualPrimalG γ ξ₃ h₁ h₂ ∧
        Q.rowSum = (fun i ↦ a i * Real.exp (-f₁ i / τ₁)) ∧
        R.rowSum = (fun j ↦ b j * Real.exp (-f₂ j / τ₂)) := by
  rw [← sub_eq_zero,
    barycenterPrimalObj_sub_barycenterDualObj hγ.ne' hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ hζ]
  rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
  have hposQ := isPosMat_dualPrimalQ γ hΞ₁ f₁ h₁
  have hposR := isPosMat_dualPrimalR γ hΞ₂ f₂ h₂
  have hposG := isPosVec_dualPrimalG γ hξ₃ h₁ h₂
  let wa : ι → ℝ := fun i ↦ a i * Real.exp (-f₁ i / τ₁)
  let wb : κ → ℝ := fun j ↦ b j * Real.exp (-f₂ j / τ₂)
  have hposA : IsPosVec wa :=
    isPosVec_iff.mpr fun i ↦ mul_pos (isPosVec_iff.mp ha i) (Real.exp_pos _)
  have hposB : IsPosVec wb :=
    isPosVec_iff.mpr fun j ↦ mul_pos (isPosVec_iff.mp hb j) (Real.exp_pos _)
  have h1 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivMat_nonneg hQ hposQ)
  have h2 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivMat_nonneg hR hposR)
  have h3 := mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivVec_nonneg hg hposG)
  have h4 := mul_nonneg hτ₁.le (klDivVec_nonneg (isNonnegVec_rowSum hQ) hposA)
  have h5 := mul_nonneg hτ₂.le (klDivVec_nonneg (isNonnegVec_rowSum hR) hposB)
  have hγ' : (1 / γ) ≠ 0 := one_div_ne_zero hγ.ne'
  constructor
  · intro h
    have e1 : klDivMat Q (dualPrimalQ γ Ξ₁ f₁ h₁) = 0 :=
      (mul_eq_zero.mp (by linarith : (1 / γ) * _ = 0)).resolve_left hγ'
    have e2 : klDivMat R (dualPrimalR γ Ξ₂ f₂ h₂) = 0 :=
      (mul_eq_zero.mp (by linarith : (1 / γ) * _ = 0)).resolve_left hγ'
    have e3 : klDivVec g (dualPrimalG γ ξ₃ h₁ h₂) = 0 :=
      (mul_eq_zero.mp (by linarith : (1 / γ) * _ = 0)).resolve_left hγ'
    have e4 : klDivVec Q.rowSum wa = 0 :=
      (mul_eq_zero.mp (by linarith : τ₁ * _ = 0)).resolve_left hτ₁.ne'
    have e5 : klDivVec R.rowSum wb = 0 :=
      (mul_eq_zero.mp (by linarith : τ₂ * _ = 0)).resolve_left hτ₂.ne'
    exact ⟨(klDivMat_eq_zero_iff hQ hposQ).mp e1,
      (klDivMat_eq_zero_iff hR hposR).mp e2,
      (klDivVec_eq_zero_iff hg hposG).mp e3,
      (klDivVec_eq_zero_iff (isNonnegVec_rowSum hQ) hposA).mp e4,
      (klDivVec_eq_zero_iff (isNonnegVec_rowSum hR) hposB).mp e5⟩
  · rintro ⟨e1, e2, e3, e4, e5⟩
    have k1 : klDivMat Q (dualPrimalQ γ Ξ₁ f₁ h₁) = 0 := by rw [e1, klDivMat_self hposQ]
    have k2 : klDivMat R (dualPrimalR γ Ξ₂ f₂ h₂) = 0 := by rw [e2, klDivMat_self hposR]
    have k3 : klDivVec g (dualPrimalG γ ξ₃ h₁ h₂) = 0 := by rw [e3, klDivVec_self hposG]
    have k4 : klDivVec Q.rowSum wa = 0 := by rw [e4]; exact klDivVec_self hposA
    have k5 : klDivVec R.rowSum wb = 0 := by rw [e5]; exact klDivVec_self hposB
    rw [k1, k2, k3, k4, k5]
    ring

/-- Nonnegativity and bounded-below guard for `barycenterPrimalObj` on `lowRankFactorSet`. -/
theorem bddBelow_barycenterPrimalObj
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) :
    (∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      0 ≤ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g) ∧
    BddBelow ((fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2) ''
      lowRankFactorSet ι κ ρ) := by
  have hnn : ∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      0 ≤ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g := by
    rintro Q R g hζ
    rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
    rw [barycenterPrimalObj_def, marginalPenalty_def, klPenalty_def, klPenalty_def]
    exact add_nonneg
      (mul_nonneg (one_div_nonneg.mpr hγ.le) (klDivTuple_nonneg hQ hR hg hΞ₁ hΞ₂ hξ₃))
      (add_nonneg (mul_nonneg hτ₁ (klDivVec_nonneg (isNonnegVec_rowSum hQ) ha))
        (mul_nonneg hτ₂ (klDivVec_nonneg (isNonnegVec_rowSum hR) hb)))
  refine ⟨hnn, ⟨0, ?_⟩⟩
  rintro _ ⟨⟨Q, R, g⟩, hζ, rfl⟩
  exact hnn Q R g hζ

/-- Upper bound and `BddAbove` guard for `barycenterDualObj` over all dual potentials. -/
theorem bddAbove_barycenterDualObj
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃) :
    BddAbove (Set.range fun p : (ι → ℝ) × (ρ → ℝ) × (κ → ℝ) × (ρ → ℝ) ↦
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hzero : ((0 : Matrix ι ρ ℝ), (0 : Matrix κ ρ ℝ), (0 : ρ → ℝ)) ∈ lowRankFactorSet ι κ ρ :=
    mem_lowRankFactorSet_iff.mpr
      ⟨isNonnegMat_iff.mpr fun _ _ ↦ le_rfl, isNonnegMat_iff.mpr fun _ _ ↦ le_rfl,
        isNonnegVec_iff.mpr fun _ ↦ le_rfl,
        by funext _; simp [Matrix.colSum_apply], by funext _; simp [Matrix.colSum_apply]⟩
  refine ⟨barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ 0 0 0, ?_⟩
  rintro _ ⟨⟨f₁, h₁, f₂, h₂⟩, rfl⟩
  exact barycenterDualObj_le_barycenterPrimalObj hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ hzero f₁ h₁ f₂ h₂

omit [Fintype ρ] in
/-- Cube-power relation `g_l^3 = ξ₃_l * ((Ξ₁ᵀ e^{γ f₁})_l) * ((Ξ₂ᵀ e^{γ f₂})_l)` at optimality. -/
theorem dualOptimal_g_pow_three_eq (γ : ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ)
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hcolQ : Q.colSum = g) (hcolR : R.colSum = g)
    (hQ : Q = dualPrimalQ γ Ξ₁ f₁ h₁) (hR : R = dualPrimalR γ Ξ₂ f₂ h₂)
    (hg : g = dualPrimalG γ ξ₃ h₁ h₂) (l : ρ) :
    (g l) ^ 3 =
      ξ₃ l * (∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) * (∑ j, Ξ₂ j l * Real.exp (γ * f₂ j)) := by
  have h1 : g l = (∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) * Real.exp (γ * h₁ l) := by
    rw [← hcolQ, hQ, colSum_dualPrimalQ]
  have h2 : g l = (∑ j, Ξ₂ j l * Real.exp (γ * f₂ j)) * Real.exp (γ * h₂ l) := by
    rw [← hcolR, hR, dualPrimalR_def, ← dualPrimalQ_def, colSum_dualPrimalQ]
  have h3 : g l = ξ₃ l * Real.exp (-γ * (h₁ l + h₂ l)) := by rw [hg, dualPrimalG_apply]
  have hexp :
      Real.exp (-γ * (h₁ l + h₂ l)) * Real.exp (γ * h₁ l) * Real.exp (γ * h₂ l) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have : -γ * (h₁ l + h₂ l) + γ * h₁ l + γ * h₂ l = 0 := by ring
    rw [this, Real.exp_zero]
  calc
    (g l) ^ 3 = g l * g l * g l := by ring
    _ = (ξ₃ l * Real.exp (-γ * (h₁ l + h₂ l))) *
          ((∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) * Real.exp (γ * h₁ l)) *
          ((∑ j, Ξ₂ j l * Real.exp (γ * f₂ j)) * Real.exp (γ * h₂ l)) := by
         nth_rw 1 [h3]
         nth_rw 1 [h1]
         nth_rw 1 [h2]
    _ = ξ₃ l * (∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) *
          (∑ j, Ξ₂ j l * Real.exp (γ * f₂ j)) *
          (Real.exp (-γ * (h₁ l + h₂ l)) * Real.exp (γ * h₁ l) * Real.exp (γ * h₂ l)) := by ring
    _ = ξ₃ l * (∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) *
          (∑ j, Ξ₂ j l * Real.exp (γ * f₂ j)) := by rw [hexp, mul_one]

omit [Fintype ρ] in
/-- Cube-root reconstruction `g = (ξ⁽³⁾ ⊙ (ξ⁽¹⁾)ᵀ e^{γ f₁} ⊙ (ξ⁽²⁾)ᵀ e^{γ f₂})^{1/3}`. -/
theorem dualOptimal_g_eq_rpow (γ : ℝ)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ) (ξ₃ : ρ → ℝ)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ)
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ)
    (hQ : Q = dualPrimalQ γ Ξ₁ f₁ h₁) (hR : R = dualPrimalR γ Ξ₂ f₂ h₂)
    (hg : g = dualPrimalG γ ξ₃ h₁ h₂) (l : ρ) :
    g l =
      (ξ₃ l * (∑ i, Ξ₁ i l * Real.exp (γ * f₁ i)) *
        (∑ j, Ξ₂ j l * Real.exp (γ * f₂ j))) ^ ((1 : ℝ) / 3) := by
  have hζ' := mem_lowRankFactorSet_iff.mp hζ
  have hpow := dualOptimal_g_pow_three_eq γ Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ hζ'.2.2.2.1 hζ'.2.2.2.2 hQ hR hg l
  rw [← hpow, ← Real.rpow_natCast (g l) 3, ← Real.rpow_mul (isNonnegVec_iff.mp hζ'.2.2.1 l)]
  norm_num

/-- Strong duality and unique primal optimality from KKT potentials. -/
theorem barycenterStrongDuality_of_kkt
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    (f₁ : ι → ℝ) (h₁ : ρ → ℝ) (f₂ : κ → ℝ) (h₂ : ρ → ℝ)
    (hfe : (dualPrimalQ γ Ξ₁ f₁ h₁, dualPrimalR γ Ξ₂ f₂ h₂, dualPrimalG γ ξ₃ h₁ h₂) ∈
      lowRankFactorSet ι κ ρ)
    (hrowQ : (dualPrimalQ γ Ξ₁ f₁ h₁).rowSum = fun i ↦ a i * Real.exp (-f₁ i / τ₁))
    (hrowR : (dualPrimalR γ Ξ₂ f₂ h₂).rowSum = fun j ↦ b j * Real.exp (-f₂ j / τ₂)) :
    let QStar := dualPrimalQ γ Ξ₁ f₁ h₁
    let RStar := dualPrimalR γ Ξ₂ f₂ h₂
    let gStar := dualPrimalG γ ξ₃ h₁ h₂
    (barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂) ∧
    (∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ≤
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g ∧
      (barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
          barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ↔
        Q = QStar ∧ R = RStar ∧ g = gStar)) ∧
    (∀ f₁' h₁' f₂' h₂',
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂' ≤
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂) ∧
    (sInf ((fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2) ''
        lowRankFactorSet ι κ ρ) =
      sSup {v | ∃ f₁' h₁' f₂' h₂',
        v = barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂'}) := by
  intro QStar RStar gStar
  have heq : barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ := by
    rw [barycenterPrimalObj_eq_barycenterDualObj_iff hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ hfe]
    exact ⟨rfl, rfl, rfl, hrowQ, hrowR⟩
  have hprimal : ∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ≤
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g ∧
      (barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g =
          barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar ↔
        Q = QStar ∧ R = RStar ∧ g = gStar) := by
    intro Q R g hζ
    rw [heq]
    refine ⟨barycenterDualObj_le_barycenterPrimalObj hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ hζ
      f₁ h₁ f₂ h₂, ?_⟩
    rw [barycenterPrimalObj_eq_barycenterDualObj_iff hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ hζ]
    exact ⟨fun ⟨hq, hr, hg, _, _⟩ ↦ ⟨hq, hr, hg⟩,
      fun ⟨hq, hr, hg⟩ ↦ ⟨hq, hr, hg, hq ▸ hrowQ, hr ▸ hrowR⟩⟩
  have hdual : ∀ f₁' h₁' f₂' h₂',
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂' ≤
        barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ := fun f₁' h₁' f₂' h₂' ↦ by
    rw [← heq]
    exact barycenterDualObj_le_barycenterPrimalObj hγ hτ₁ hτ₂ ha hb hΞ₁ hΞ₂ hξ₃ hfe
      f₁' h₁' f₂' h₂'
  refine ⟨heq, hprimal, hdual, ?_⟩
  have hInf : sInf ((fun ζ ↦ barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ ζ.1 ζ.2.1 ζ.2.2) ''
        lowRankFactorSet ι κ ρ) =
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ QStar RStar gStar := by
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
      ⟨_, ⟨(QStar, RStar, gStar), hfe, rfl⟩⟩ ?_
      (fun w hw ↦ ⟨_, ⟨(QStar, RStar, gStar), hfe, rfl⟩, hw⟩)
    rintro _ ⟨⟨Q, R, g⟩, hζ, rfl⟩
    exact (hprimal Q R g hζ).1
  have hSup : sSup {v | ∃ f₁' h₁' f₂' h₂',
        v = barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁' h₁' f₂' h₂'} =
      barycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ f₁ h₁ f₂ h₂ := by
    refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨_, ⟨f₁, h₁, f₂, h₂, rfl⟩⟩ ?_ (fun w hw ↦ ⟨_, ⟨f₁, h₁, f₂, h₂, rfl⟩, hw⟩)
    rintro _ ⟨f₁', h₁', f₂', h₂', rfl⟩
    exact hdual f₁' h₁' f₂' h₂'
  rw [hInf, hSup, heq]

end PrimalDualGap

/-! ### 2. Strict Convexity of KL Divergence and Uniqueness of the Primal Minimizer -/

section StrictConvexity

variable {ι κ ρ : Type*}

private lemma sum_div_two {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ i, f i / 2) = (∑ i, f i) / 2 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

private lemma klAtom_sub_klAtom_of_pos {p q m : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hm : 0 < m) :
    klAtom p q - klAtom p m = p * (Real.log m - Real.log q) + q - m := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp [klAtom_zero_left]
  · rw [klAtom_eq_mul_log_sub hp' hq, klAtom_eq_mul_log_sub hp' hm]
    ring

private lemma klAtom_midpoint_sub {p₁ p₂ q : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq : 0 < q)
    (hm : 0 < (p₁ + p₂) / 2) :
    (klAtom p₁ q + klAtom p₂ q) / 2 - klAtom ((p₁ + p₂) / 2) q =
      (klAtom p₁ ((p₁ + p₂) / 2) + klAtom p₂ ((p₁ + p₂) / 2)) / 2 := by
  let m := (p₁ + p₂) / 2
  have h1 := klAtom_sub_klAtom_of_pos hp₁ hq hm
  have h2 := klAtom_sub_klAtom_of_pos hp₂ hq hm
  have h3 := klAtom_eq_mul_log_sub hm hq
  change (klAtom p₁ q + klAtom p₂ q) / 2 - klAtom m q = (klAtom p₁ m + klAtom p₂ m) / 2
  have hm_def : (p₁ + p₂) / 2 = m := (rfl)
  linarith

/-- Midpoint convexity of `p ↦ klAtom p q` on `[0, ∞)` for `q > 0`. -/
theorem klAtom_midpoint_le {p₁ p₂ q : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq : 0 < q) :
    klAtom ((p₁ + p₂) / 2) q ≤ (klAtom p₁ q + klAtom p₂ q) / 2 := by
  have hm_nonneg : 0 ≤ (p₁ + p₂) / 2 := by linarith
  rcases hm_nonneg.eq_or_lt with hm0 | hm_pos
  · have hp10 : p₁ = 0 := by linarith
    have hp20 : p₂ = 0 := by linarith
    subst hp10 hp20
    norm_num
  · rw [← sub_nonneg, klAtom_midpoint_sub hp₁ hp₂ hq hm_pos]
    exact div_nonneg (add_nonneg (klAtom_nonneg hp₁ hm_pos) (klAtom_nonneg hp₂ hm_pos))
      (by norm_num)

/-- Strict midpoint convexity of `p ↦ klAtom p q` on `[0, ∞)` for `q > 0`. -/
theorem klAtom_midpoint_eq_iff {p₁ p₂ q : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hq : 0 < q) :
    klAtom ((p₁ + p₂) / 2) q = (klAtom p₁ q + klAtom p₂ q) / 2 ↔ p₁ = p₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ring_nf⟩
  have hm_nonneg : 0 ≤ (p₁ + p₂) / 2 := by linarith
  rcases hm_nonneg.eq_or_lt with hm0 | hm_pos
  · linarith
  · have hsub : (klAtom p₁ ((p₁ + p₂) / 2) + klAtom p₂ ((p₁ + p₂) / 2)) / 2 = 0 := by
      rw [← klAtom_midpoint_sub hp₁ hp₂ hq hm_pos]
      linarith
    have h1 := klAtom_nonneg hp₁ hm_pos
    have h2 := klAtom_nonneg hp₂ hm_pos
    have h10 : klAtom p₁ ((p₁ + p₂) / 2) = 0 := by linarith
    have hp1m : p₁ = (p₁ + p₂) / 2 := (klAtom_eq_zero_iff hp₁ hm_pos).mp h10
    linarith

private lemma klDivVec_midpoint_le [Fintype ρ] {u₁ u₂ z : ρ → ℝ} (hu₁ : IsNonnegVec u₁)
    (hu₂ : IsNonnegVec u₂) (hz : IsPosVec z) :
    klDivVec (fun l ↦ (u₁ l + u₂ l) / 2) z ≤ (klDivVec u₁ z + klDivVec u₂ z) / 2 := by
  rw [klDivVec_def, klDivVec_def, klDivVec_def, ← Finset.sum_add_distrib, ← sum_div_two]
  exact Finset.sum_le_sum fun l _ ↦
    klAtom_midpoint_le (isNonnegVec_iff.mp hu₁ l) (isNonnegVec_iff.mp hu₂ l) (isPosVec_iff.mp hz l)

private lemma klDivVec_midpoint_eq_iff [Fintype ρ] {u₁ u₂ z : ρ → ℝ} (hu₁ : IsNonnegVec u₁)
    (hu₂ : IsNonnegVec u₂) (hz : IsPosVec z) :
    klDivVec (fun l ↦ (u₁ l + u₂ l) / 2) z = (klDivVec u₁ z + klDivVec u₂ z) / 2 ↔ u₁ = u₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h
    rw [show (fun l ↦ (u₁ l + u₁ l) / 2) = u₁ from funext fun l ↦ by ring]
    ring⟩
  have hsum : ∑ l, ((klAtom (u₁ l) (z l) + klAtom (u₂ l) (z l)) / 2 -
      klAtom ((u₁ l + u₂ l) / 2) (z l)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_div_two, Finset.sum_add_distrib, ← klDivVec_def,
      ← klDivVec_def, ← klDivVec_def]
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
    sub_nonneg.mpr (klAtom_midpoint_le (isNonnegVec_iff.mp hu₁ l) (isNonnegVec_iff.mp hu₂ l)
      (isPosVec_iff.mp hz l))).mp hsum
  funext l
  exact (klAtom_midpoint_eq_iff (isNonnegVec_iff.mp hu₁ l) (isNonnegVec_iff.mp hu₂ l)
    (isPosVec_iff.mp hz l)).mp (sub_eq_zero.mp (hall l (Finset.mem_univ l))).symm

private lemma klDivMat_midpoint_le [Fintype ι] [Fintype ρ] {P₁ P₂ Ξ : Matrix ι ρ ℝ}
    (hP₁ : IsNonnegMat P₁) (hP₂ : IsNonnegMat P₂) (hΞ : IsPosMat Ξ) :
    klDivMat (Matrix.of fun i l ↦ (P₁ i l + P₂ i l) / 2) Ξ ≤
      (klDivMat P₁ Ξ + klDivMat P₂ Ξ) / 2 := by
  rw [klDivMat_def, klDivMat_def, klDivMat_def, ← Finset.sum_add_distrib, ← sum_div_two]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← sum_div_two]
  exact Finset.sum_le_sum fun l _ ↦
    klAtom_midpoint_le (isNonnegMat_iff.mp hP₁ i l) (isNonnegMat_iff.mp hP₂ i l)
      (isPosMat_iff.mp hΞ i l)

private lemma klDivMat_midpoint_eq_iff [Fintype ι] [Fintype ρ] {P₁ P₂ Ξ : Matrix ι ρ ℝ}
    (hP₁ : IsNonnegMat P₁) (hP₂ : IsNonnegMat P₂) (hΞ : IsPosMat Ξ) :
    klDivMat (Matrix.of fun i l ↦ (P₁ i l + P₂ i l) / 2) Ξ =
      (klDivMat P₁ Ξ + klDivMat P₂ Ξ) / 2 ↔ P₁ = P₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h
    rw [show (Matrix.of fun i l ↦ (P₁ i l + P₁ i l) / 2) = P₁ from by
      ext i l; simp only [Matrix.of_apply]; ring]
    ring⟩
  have hsum : ∑ i, ∑ l, ((klAtom (P₁ i l) (Ξ i l) + klAtom (P₂ i l) (Ξ i l)) / 2 -
      klAtom ((P₁ i l + P₂ i l) / 2) (Ξ i l)) = 0 := by
    have h1 : (∑ i, ∑ l, (klAtom (P₁ i l) (Ξ i l) + klAtom (P₂ i l) (Ξ i l)) / 2) =
        (klDivMat P₁ Ξ + klDivMat P₂ Ξ) / 2 := by
      simp_rw [sum_div_two, Finset.sum_add_distrib, ← klDivMat_def]
    have h2 : (∑ i, ∑ l, klAtom ((P₁ i l + P₂ i l) / 2) (Ξ i l)) =
        klDivMat (Matrix.of fun i l ↦ (P₁ i l + P₂ i l) / 2) Ξ := by
      rw [klDivMat_def]
      rfl
    simp_rw [Finset.sum_sub_distrib]
    rw [h1, h2]
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦
    sub_nonneg.mpr (klAtom_midpoint_le (isNonnegMat_iff.mp hP₁ i l) (isNonnegMat_iff.mp hP₂ i l)
      (isPosMat_iff.mp hΞ i l))).mp hsum
  ext i l
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
    sub_nonneg.mpr (klAtom_midpoint_le (isNonnegMat_iff.mp hP₁ i l) (isNonnegMat_iff.mp hP₂ i l)
      (isPosMat_iff.mp hΞ i l))).mp (hall i (Finset.mem_univ i)) l (Finset.mem_univ l)
  exact (klAtom_midpoint_eq_iff (isNonnegMat_iff.mp hP₁ i l) (isNonnegMat_iff.mp hP₂ i l)
    (isPosMat_iff.mp hΞ i l)).mp (sub_eq_zero.mp hi).symm

/-- Unconditional uniqueness of the primal minimizer of `barycenterPrimalObj` on `Π_r`. -/
theorem barycenterPrimalObj_minimizer_unique [Fintype ι] [Fintype κ] [Fintype ρ]
    {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b)
    {Ξ₁ : Matrix ι ρ ℝ} (hΞ₁ : IsPosMat Ξ₁) {Ξ₂ : Matrix κ ρ ℝ} (hΞ₂ : IsPosMat Ξ₂)
    {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    {Q₁ Q₂ : Matrix ι ρ ℝ} {R₁ R₂ : Matrix κ ρ ℝ} {g₁ g₂ : ρ → ℝ}
    (hζ₁ : (Q₁, R₁, g₁) ∈ lowRankFactorSet ι κ ρ)
    (hζ₂ : (Q₂, R₂, g₂) ∈ lowRankFactorSet ι κ ρ)
    (hmin₁ : ∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q₁ R₁ g₁ ≤
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g)
    (hmin₂ : ∀ Q R g, (Q, R, g) ∈ lowRankFactorSet ι κ ρ →
      barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q₂ R₂ g₂ ≤
        barycenterPrimalObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃ Q R g) :
    Q₁ = Q₂ ∧ R₁ = R₂ ∧ g₁ = g₂ := by
  rcases mem_lowRankFactorSet_iff.mp hζ₁ with ⟨hQ₁, hR₁, hg₁, hcolQ₁, hcolR₁⟩
  rcases mem_lowRankFactorSet_iff.mp hζ₂ with ⟨hQ₂, hR₂, hg₂, hcolQ₂, hcolR₂⟩
  let Qm : Matrix ι ρ ℝ := Matrix.of fun i l ↦ (Q₁ i l + Q₂ i l) / 2
  let Rm : Matrix κ ρ ℝ := Matrix.of fun j l ↦ (R₁ j l + R₂ j l) / 2
  let gm : ρ → ℝ := fun l ↦ (g₁ l + g₂ l) / 2
  have hζm : (Qm, Rm, gm) ∈ lowRankFactorSet ι κ ρ := by
    refine mem_lowRankFactorSet_iff.mpr ⟨
      isNonnegMat_iff.mpr fun i l ↦
        div_nonneg (add_nonneg (isNonnegMat_iff.mp hQ₁ i l) (isNonnegMat_iff.mp hQ₂ i l))
          (by norm_num),
      isNonnegMat_iff.mpr fun j l ↦
        div_nonneg (add_nonneg (isNonnegMat_iff.mp hR₁ j l) (isNonnegMat_iff.mp hR₂ j l))
          (by norm_num),
      isNonnegVec_iff.mpr fun l ↦
        div_nonneg (add_nonneg (isNonnegVec_iff.mp hg₁ l) (isNonnegVec_iff.mp hg₂ l))
          (by norm_num), ?_, ?_⟩
    · funext l
      simp only [Matrix.colSum_apply, Qm, Matrix.of_apply]
      rw [sum_div_two, Finset.sum_add_distrib, ← Matrix.colSum_apply, ← Matrix.colSum_apply,
        hcolQ₁, hcolQ₂]
    · funext l
      simp only [Matrix.colSum_apply, Rm, Matrix.of_apply]
      rw [sum_div_two, Finset.sum_add_distrib, ← Matrix.colSum_apply, ← Matrix.colSum_apply,
        hcolR₁, hcolR₂]
  have hle1 := hmin₁ Qm Rm gm hζm
  have hle2 := hmin₂ Qm Rm gm hζm
  have hQ_mid := klDivMat_midpoint_le hQ₁ hQ₂ hΞ₁
  have hR_mid := klDivMat_midpoint_le hR₁ hR₂ hΞ₂
  have hg_mid := klDivVec_midpoint_le hg₁ hg₂ hξ₃
  have hrowQ_eq : Qm.rowSum = fun i ↦ (Q₁.rowSum i + Q₂.rowSum i) / 2 := by
    funext i
    simp only [Matrix.rowSum_apply, Qm, Matrix.of_apply]
    rw [sum_div_two, Finset.sum_add_distrib]
  have hrowR_eq : Rm.rowSum = fun j ↦ (R₁.rowSum j + R₂.rowSum j) / 2 := by
    funext j
    simp only [Matrix.rowSum_apply, Rm, Matrix.of_apply]
    rw [sum_div_two, Finset.sum_add_distrib]
  have hpenQ_mid :
      klDivVec Qm.rowSum a ≤ (klDivVec Q₁.rowSum a + klDivVec Q₂.rowSum a) / 2 := by
    rw [hrowQ_eq]
    exact klDivVec_midpoint_le (isNonnegVec_rowSum hQ₁) (isNonnegVec_rowSum hQ₂) ha
  have hpenR_mid :
      klDivVec Rm.rowSum b ≤ (klDivVec R₁.rowSum b + klDivVec R₂.rowSum b) / 2 := by
    rw [hrowR_eq]
    exact klDivVec_midpoint_le (isNonnegVec_rowSum hR₁) (isNonnegVec_rowSum hR₂) hb
  have hγ_pos : 0 < 1 / γ := one_div_pos.mpr hγ
  have h1 := mul_le_mul_of_nonneg_left hQ_mid hγ_pos.le
  have h2 := mul_le_mul_of_nonneg_left hR_mid hγ_pos.le
  have h3 := mul_le_mul_of_nonneg_left hg_mid hγ_pos.le
  have h4 := mul_le_mul_of_nonneg_left hpenQ_mid hτ₁
  have h5 := mul_le_mul_of_nonneg_left hpenR_mid hτ₂
  simp only [barycenterPrimalObj_def, klDivTuple_def, marginalPenalty_def, klPenalty_def]
    at hle1 hle2
  have heqQ : klDivMat Qm Ξ₁ = (klDivMat Q₁ Ξ₁ + klDivMat Q₂ Ξ₁) / 2 :=
    le_antisymm hQ_mid (le_of_mul_le_mul_left (by linarith) hγ_pos)
  have heqR : klDivMat Rm Ξ₂ = (klDivMat R₁ Ξ₂ + klDivMat R₂ Ξ₂) / 2 :=
    le_antisymm hR_mid (le_of_mul_le_mul_left (by linarith) hγ_pos)
  have heqg : klDivVec gm ξ₃ = (klDivVec g₁ ξ₃ + klDivVec g₂ ξ₃) / 2 :=
    le_antisymm hg_mid (le_of_mul_le_mul_left (by linarith) hγ_pos)
  exact ⟨(klDivMat_midpoint_eq_iff hQ₁ hQ₂ hΞ₁).mp heqQ,
    (klDivMat_midpoint_eq_iff hR₁ hR₂ hΞ₂).mp heqR,
    (klDivVec_midpoint_eq_iff hg₁ hg₂ hξ₃).mp heqg⟩

end StrictConvexity

end Papers.arxiv_2305_19727
