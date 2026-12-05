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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2305_19727.TISweeps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Danskin Envelope Derivative of the Translation-Invariant ULOT Dual

This module formalizes Danskin's envelope `HasDerivAt` formula for `tiBarycenterDualObj` from
Section 3.2 of *Unbalanced Low-rank Optimal Transport Solvers* (`arXiv:2305.19727v1`).

## Source correspondence

- `sections/contrib.tex`:
  - Danskin envelope derivative of `𝒟_TI` (line 145): `hasDerivAt_tiBarycenterDualObj`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real
open scoped BigOperators Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2305_19727

/-! ### Danskin Envelope Derivative of `tiBarycenterDualObj` (`contrib.tex` line 145) -/

section DanskinDerivative

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]
  [Nonempty ι] [Nonempty κ] [Nonempty ρ]

private lemma differentiableAt_tiC1 (γ τ₁ : ℝ)
    {a : ι → ℝ} (ha : IsPosVec a) {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    (f₁ df₁ : ι → ℝ) (h₁ dh₁ h₂ dh₂ : ρ → ℝ) :
    DifferentiableAt ℝ (fun t : ℝ ↦
      tiC1 γ τ₁ a ξ₃ (f₁ + t • df₁) (h₁ + t • dh₁) (h₂ + t • dh₂)) 0 := by
  have hnum_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ (fun i ↦ Real.exp (-((f₁ + t • df₁) i) / τ₁)) ⬝ᵥ a) 0 := by
    simp only [dotProduct]
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(f₁ i + t * df₁ i) / τ₁))
        (Real.exp (-f₁ i / τ₁) * (-df₁ i / τ₁)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(f₁ i + t * df₁ i) / τ₁) (-df₁ i / τ₁) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ f₁ i + t * df₁ i) (df₁ i) 0 := by
          simpa using ((hasDerivAt_id 0).mul_const (df₁ i)).const_add (f₁ i)
        simpa using (h1.neg.div_const τ₁)
      simpa using hlin.exp
    exact (hexp.mul_const (a i)).differentiableAt
  have hden_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ (fun l ↦ Real.exp (-γ * ((h₁ + t • dh₁) l + (h₂ + t • dh₂) l))) ⬝ᵥ ξ₃)
      0 := by
    simp only [dotProduct]
    refine DifferentiableAt.fun_sum fun l _ ↦ ?_
    have hexp : HasDerivAt
        (fun t : ℝ ↦ Real.exp (-γ * ((h₁ l + t * dh₁ l) + (h₂ l + t * dh₂ l))))
        (Real.exp (-γ * (h₁ l + h₂ l)) * (-γ * (dh₁ l + dh₂ l))) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ h₁ l + t * dh₁ l) (dh₁ l) 0 := by
        simpa using ((hasDerivAt_id 0).mul_const (dh₁ l)).const_add (h₁ l)
      have h2 : HasDerivAt (fun t : ℝ ↦ h₂ l + t * dh₂ l) (dh₂ l) 0 := by
        simpa using ((hasDerivAt_id 0).mul_const (dh₂ l)).const_add (h₂ l)
      simpa using ((h1.add h2).const_mul (-γ)).exp
    exact (hexp.mul_const (ξ₃ l)).differentiableAt
  have hnum_pos : 0 < (fun i ↦ Real.exp (-((f₁ + (0 : ℝ) • df₁) i) / τ₁)) ⬝ᵥ a := by
    simp only [zero_smul, add_zero]
    exact Finset.sum_pos (fun i _ ↦ mul_pos (Real.exp_pos _) (isPosVec_iff.mp ha i))
      Finset.univ_nonempty
  have hden_pos :
      0 < (fun l ↦ Real.exp (-γ * ((h₁ + (0 : ℝ) • dh₁) l + (h₂ + (0 : ℝ) • dh₂) l))) ⬝ᵥ
        ξ₃ := by
    simp only [zero_smul, add_zero]
    exact Finset.sum_pos (fun l _ ↦ mul_pos (Real.exp_pos _) (isPosVec_iff.mp hξ₃ l))
      Finset.univ_nonempty
  have hq : DifferentiableAt ℝ
      (fun t : ℝ ↦ ((fun i ↦ Real.exp (-((f₁ + t • df₁) i) / τ₁)) ⬝ᵥ a) /
        ((fun l ↦ Real.exp (-γ * ((h₁ + t • dh₁) l + (h₂ + t • dh₂) l))) ⬝ᵥ ξ₃)) 0 :=
    hnum_diff.div hden_diff hden_pos.ne'
  simp only [tiC1_def]
  exact hq.log (div_pos hnum_pos hden_pos).ne'

/-- **Danskin Envelope Theorem for `tiBarycenterDualObj`**:
along any potential perturbation `(f₁ + t df₁, h₁ + t dh₁, f₂ + t df₂, h₂ + t dh₂)`,
`t ↦ tiBarycenterDualObj ...` is differentiable at `t = 0` with derivative equal to the
directional derivative of `barycenterDualObj` evaluated at the optimal translation
`(f₁ + λ₁⋆, h₁ - λ₁⋆, f₂ + λ₂⋆, h₂ - λ₂⋆)`. -/
theorem hasDerivAt_tiBarycenterDualObj {γ τ₁ τ₂ : ℝ} (hγ : 0 < γ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    {a : ι → ℝ} (ha : IsPosVec a) {b : κ → ℝ} (hb : IsPosVec b) {ξ₃ : ρ → ℝ} (hξ₃ : IsPosVec ξ₃)
    (Ξ₁ : Matrix ι ρ ℝ) (Ξ₂ : Matrix κ ρ ℝ)
    (f₁ df₁ : ι → ℝ) (h₁ dh₁ : ρ → ℝ) (f₂ df₂ : κ → ℝ) (h₂ dh₂ : ρ → ℝ) :
    let s₁ := tiLambda1Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
    let s₂ := tiLambda2Opt γ τ₁ τ₂ a b ξ₃ f₁ h₁ f₂ h₂
    let QStar := dualPrimalQ γ Ξ₁ f₁ h₁
    let RStar := dualPrimalR γ Ξ₂ f₂ h₂
    let gStar := dualPrimalG γ ξ₃ (shiftVec h₁ (-s₁)) (shiftVec h₂ (-s₂))
    HasDerivAt
      (fun t : ℝ ↦ tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (f₁ + t • df₁) (h₁ + t • dh₁) (f₂ + t • df₂) (h₂ + t • dh₂))
      (((fun i ↦ a i * Real.exp (-shiftVec f₁ s₁ i / τ₁)) - QStar.rowSum) ⬝ᵥ df₁ +
        ((fun j ↦ b j * Real.exp (-shiftVec f₂ s₂ j / τ₂)) - RStar.rowSum) ⬝ᵥ df₂ +
        (gStar - QStar.colSum) ⬝ᵥ dh₁ + (gStar - RStar.colSum) ⬝ᵥ dh₂) 0 := by
  intro s₁ s₂ QStar RStar gStar
  let c₁f : ℝ → ℝ := fun t ↦ tiC1 γ τ₁ a ξ₃ (f₁ + t • df₁) (h₁ + t • dh₁) (h₂ + t • dh₂)
  let c₂f : ℝ → ℝ := fun t ↦ tiC2 γ τ₂ b ξ₃ (f₂ + t • df₂) (h₁ + t • dh₁) (h₂ + t • dh₂)
  have hc₁ : DifferentiableAt ℝ c₁f 0 :=
    differentiableAt_tiC1 γ τ₁ ha hξ₃ f₁ df₁ h₁ dh₁ h₂ dh₂
  have hc₂ : DifferentiableAt ℝ c₂f 0 := by
    simpa only [c₂f, tiC2_def, tiC1_def] using
      differentiableAt_tiC1 γ τ₂ hb hξ₃ f₂ df₂ h₁ dh₁ h₂ dh₂
  let s₁f : ℝ → ℝ := fun t ↦ tiLambda1Opt γ τ₁ τ₂ a b ξ₃
    (f₁ + t • df₁) (h₁ + t • dh₁) (f₂ + t • df₂) (h₂ + t • dh₂)
  let s₂f : ℝ → ℝ := fun t ↦ tiLambda2Opt γ τ₁ τ₂ a b ξ₃
    (f₁ + t • df₁) (h₁ + t • dh₁) (f₂ + t • df₂) (h₂ + t • dh₂)
  have hs₁_diff : DifferentiableAt ℝ s₁f 0 := by
    simp only [s₁f, tiLambda1Opt_def, tiLambda1_def]
    exact (((hc₁.const_mul _).sub (hc₂.const_mul _)).const_mul _)
  have hs₂_diff : DifferentiableAt ℝ s₂f 0 := by
    simp only [s₂f, tiLambda2Opt_def, tiLambda2_def]
    exact (((hc₂.const_mul _).sub (hc₁.const_mul _)).const_mul _)
  let ds₁ := deriv s₁f 0
  let ds₂ := deriv s₂f 0
  have hds₁ : HasDerivAt s₁f ds₁ 0 := hs₁_diff.hasDerivAt
  have hds₂ : HasDerivAt s₂f ds₂ 0 := hs₂_diff.hasDerivAt
  have hfn_eq : (fun t : ℝ ↦ tiBarycenterDualObj γ τ₁ τ₂ a b Ξ₁ Ξ₂ ξ₃
        (f₁ + t • df₁) (h₁ + t • dh₁) (f₂ + t • df₂) (h₂ + t • dh₂)) =
      fun t : ℝ ↦
        -τ₁ * ((fun i ↦ Real.exp (-((f₁ + t • df₁) i + s₁f t) / τ₁) - 1) ⬝ᵥ a) -
          (1 / γ) * ⟪Matrix.of fun i l ↦
            Real.exp (γ * ((f₁ + t • df₁) i + (h₁ + t • dh₁) l)) - 1, Ξ₁⟫_ℝ -
          τ₂ * ((fun j ↦ Real.exp (-((f₂ + t • df₂) j + s₂f t) / τ₂) - 1) ⬝ᵥ b) -
          (1 / γ) * ⟪Matrix.of fun j l ↦
            Real.exp (γ * ((f₂ + t • df₂) j + (h₂ + t • dh₂) l)) - 1, Ξ₂⟫_ℝ -
          (1 / γ) * ((fun l ↦ Real.exp (-γ *
            ((h₁ + t • dh₁) l - s₁f t + ((h₂ + t • dh₂) l - s₂f t))) - 1) ⬝ᵥ ξ₃) := by
    funext t
    rw [tiBarycenterDualObj_eq_barycenterDualObj_shiftVec_tiLambdaOpt
      hγ hτ₁ hτ₂ ha hb hξ₃ Ξ₁ Ξ₂]
    rw [barycenterDualObj_def, klPenaltyConj_eq ha hτ₁, klPenaltyConj_eq hb hτ₂]
    simp only [Pi.neg_apply, shiftVec_apply, neg_add_rev]
    have hx1 : (Matrix.of fun i l ↦ Real.exp (γ * ((f₁ + t • df₁) i + s₁f t +
          ((h₁ + t • dh₁) l + -s₁f t))) - 1) =
        Matrix.of fun i l ↦ Real.exp (γ * ((f₁ + t • df₁) i + (h₁ + t • dh₁) l)) - 1 := by
      ext i l; simp only [Matrix.of_apply]
      rw [show (f₁ + t • df₁) i + s₁f t + ((h₁ + t • dh₁) l + -s₁f t) =
        (f₁ + t • df₁) i + (h₁ + t • dh₁) l by ring]
    have hx2 : (Matrix.of fun j l ↦ Real.exp (γ * ((f₂ + t • df₂) j + s₂f t +
          ((h₂ + t • dh₂) l + -s₂f t))) - 1) =
        Matrix.of fun j l ↦ Real.exp (γ * ((f₂ + t • df₂) j + (h₂ + t • dh₂) l)) - 1 := by
      ext j l; simp only [Matrix.of_apply]
      rw [show (f₂ + t • df₂) j + s₂f t + ((h₂ + t • dh₂) l + -s₂f t) =
        (f₂ + t • df₂) j + (h₂ + t • dh₂) l by ring]
    have hx3 : (fun l ↦ Real.exp (-γ * ((h₁ + t • dh₁) l + -s₁f t +
          ((h₂ + t • dh₂) l + -s₂f t))) - 1) =
        fun l ↦ Real.exp (-γ * ((h₁ + t • dh₁) l - s₁f t + ((h₂ + t • dh₂) l - s₂f t))) - 1 := by
      funext l; congr 2
    rw [hx1, hx2, hx3]
    ring
  rw [hfn_eq]
  have hd_t1 : HasDerivAt
      (fun t : ℝ ↦ -τ₁ * ((fun i ↦ Real.exp (-((f₁ + t • df₁) i + s₁f t) / τ₁) - 1) ⬝ᵥ a))
      (∑ i, a i * Real.exp (-(f₁ i + s₁) / τ₁) * (df₁ i + ds₁)) 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ i, (Real.exp (-(f₁ i + t * df₁ i + s₁f t) / τ₁) - 1) * a i)
        (∑ i, (Real.exp (-(f₁ i + s₁) / τ₁) * (-(df₁ i + ds₁) / τ₁)) * a i) 0 := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have harg : HasDerivAt (fun t : ℝ ↦ -(f₁ i + t * df₁ i + s₁f t) / τ₁)
          (-(df₁ i + ds₁) / τ₁) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ f₁ i + t * df₁ i) (df₁ i) 0 := by
          simpa using ((hasDerivAt_id 0).mul_const (df₁ i)).const_add (f₁ i)
        simpa [add_assoc] using ((hlin.add hds₁).neg.div_const τ₁)
      have hexp := (harg.exp.sub_const 1).mul_const (a i)
      simpa [s₁, s₁f] using hexp
    have hmul := hsum.const_mul (-τ₁)
    rw [show (fun t : ℝ ↦ -τ₁ * ((fun i ↦ Real.exp (-((f₁ + t • df₁) i + s₁f t) / τ₁) - 1) ⬝ᵥ a)) =
        fun t : ℝ ↦ -τ₁ * ∑ i, (Real.exp (-(f₁ i + t * df₁ i + s₁f t) / τ₁) - 1) * a i by
      funext t; simp [dotProduct]]
    convert hmul using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := hτ₁.ne'
    field_simp
  have hd_t2 : HasDerivAt
      (fun t : ℝ ↦ (1 / γ) * ⟪Matrix.of fun i l ↦
        Real.exp (γ * ((f₁ + t • df₁) i + (h₁ + t • dh₁) l)) - 1, Ξ₁⟫_ℝ)
      (∑ i, ∑ l, QStar i l * (df₁ i + dh₁ l)) 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ i, ∑ l, (Real.exp (γ * ((f₁ i + t * df₁ i) + (h₁ l + t * dh₁ l))) - 1) *
          Ξ₁ i l)
        (∑ i, ∑ l, (Real.exp (γ * (f₁ i + h₁ l)) * (γ * (df₁ i + dh₁ l))) * Ξ₁ i l) 0 := by
      refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
      have h1 : HasDerivAt (fun t : ℝ ↦ f₁ i + t * df₁ i) (df₁ i) 0 := by
        simpa using ((hasDerivAt_id 0).mul_const (df₁ i)).const_add (f₁ i)
      have h2 : HasDerivAt (fun t : ℝ ↦ h₁ l + t * dh₁ l) (dh₁ l) 0 := by
        simpa using ((hasDerivAt_id 0).mul_const (dh₁ l)).const_add (h₁ l)
      simpa using ((((h1.add h2).const_mul γ).exp.sub_const 1).mul_const (Ξ₁ i l))
    have hmul := hsum.const_mul (1 / γ)
    convert hmul using 1
    · funext t
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.of_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have := hγ.ne'
      simp only [QStar, dualPrimalQ_apply, mul_add, Real.exp_add]
      field_simp
  have hd_t3 : HasDerivAt
      (fun t : ℝ ↦ τ₂ * ((fun j ↦ Real.exp (-((f₂ + t • df₂) j + s₂f t) / τ₂) - 1) ⬝ᵥ b))
      (-(∑ j, b j * Real.exp (-(f₂ j + s₂) / τ₂) * (df₂ j + ds₂))) 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ j, (Real.exp (-(f₂ j + t * df₂ j + s₂f t) / τ₂) - 1) * b j)
        (∑ j, (Real.exp (-(f₂ j + s₂) / τ₂) * (-(df₂ j + ds₂) / τ₂)) * b j) 0 := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have harg : HasDerivAt (fun t : ℝ ↦ -(f₂ j + t * df₂ j + s₂f t) / τ₂)
          (-(df₂ j + ds₂) / τ₂) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ f₂ j + t * df₂ j) (df₂ j) 0 := by
          simpa using ((hasDerivAt_id 0).mul_const (df₂ j)).const_add (f₂ j)
        simpa [add_assoc] using ((hlin.add hds₂).neg.div_const τ₂)
      simpa [s₂, s₂f] using (harg.exp.sub_const 1).mul_const (b j)
    have hmul := hsum.const_mul τ₂
    rw [show (fun t : ℝ ↦ τ₂ * ((fun j ↦ Real.exp (-((f₂ + t • df₂) j + s₂f t) / τ₂) - 1) ⬝ᵥ b)) =
        fun t : ℝ ↦ τ₂ * ∑ j, (Real.exp (-(f₂ j + t * df₂ j + s₂f t) / τ₂) - 1) * b j by
      funext t; simp [dotProduct]]
    convert hmul using 1
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := hτ₂.ne'
    field_simp
  have hd_t4 : HasDerivAt
      (fun t : ℝ ↦ (1 / γ) * ⟪Matrix.of fun j l ↦
        Real.exp (γ * ((f₂ + t • df₂) j + (h₂ + t • dh₂) l)) - 1, Ξ₂⟫_ℝ)
      (∑ j, ∑ l, RStar j l * (df₂ j + dh₂ l)) 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ j, ∑ l, (Real.exp (γ * ((f₂ j + t * df₂ j) + (h₂ l + t * dh₂ l))) - 1) *
          Ξ₂ j l)
        (∑ j, ∑ l, (Real.exp (γ * (f₂ j + h₂ l)) * (γ * (df₂ j + dh₂ l))) * Ξ₂ j l) 0 := by
      refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun l _ ↦ ?_
      have h1 : HasDerivAt (fun t : ℝ ↦ f₂ j + t * df₂ j) (df₂ j) 0 := by
        simpa using ((hasDerivAt_id 0).mul_const (df₂ j)).const_add (f₂ j)
      have h2 : HasDerivAt (fun t : ℝ ↦ h₂ l + t * dh₂ l) (dh₂ l) 0 := by
        simpa using ((hasDerivAt_id 0).mul_const (dh₂ l)).const_add (h₂ l)
      simpa using ((((h1.add h2).const_mul γ).exp.sub_const 1).mul_const (Ξ₂ j l))
    have hmul := hsum.const_mul (1 / γ)
    convert hmul using 1
    · funext t
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.of_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have := hγ.ne'
      simp only [RStar, dualPrimalR_apply, mul_add, Real.exp_add]
      field_simp
  have hd_t5 : HasDerivAt
      (fun t : ℝ ↦ (1 / γ) * ((fun l ↦ Real.exp (-γ *
        ((h₁ + t • dh₁) l - s₁f t + ((h₂ + t • dh₂) l - s₂f t))) - 1) ⬝ᵥ ξ₃))
      (-(∑ l, gStar l * (dh₁ l + dh₂ l - ds₁ - ds₂))) 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ l, (Real.exp (-γ *
          ((h₁ l + t * dh₁ l - s₁f t) + (h₂ l + t * dh₂ l - s₂f t))) - 1) * ξ₃ l)
        (∑ l, (Real.exp (-γ * ((h₁ l - s₁) + (h₂ l - s₂))) *
          (-γ * (dh₁ l + dh₂ l - ds₁ - ds₂))) * ξ₃ l) 0 := by
      refine HasDerivAt.fun_sum fun l _ ↦ ?_
      have h1 : HasDerivAt (fun t : ℝ ↦ h₁ l + t * dh₁ l - s₁f t) (dh₁ l - ds₁) 0 := by
        have ht : HasDerivAt (fun t : ℝ ↦ h₁ l + t * dh₁ l) (dh₁ l) 0 := by
          simpa using ((hasDerivAt_id 0).mul_const (dh₁ l)).const_add (h₁ l)
        exact ht.sub hds₁
      have h2 : HasDerivAt (fun t : ℝ ↦ h₂ l + t * dh₂ l - s₂f t) (dh₂ l - ds₂) 0 := by
        have ht : HasDerivAt (fun t : ℝ ↦ h₂ l + t * dh₂ l) (dh₂ l) 0 := by
          simpa using ((hasDerivAt_id 0).mul_const (dh₂ l)).const_add (h₂ l)
        exact ht.sub hds₂
      have harg := (h1.add h2).const_mul (-γ)
      have harg' : HasDerivAt
          (fun t : ℝ ↦ -γ * ((h₁ l + t * dh₁ l - s₁f t) + (h₂ l + t * dh₂ l - s₂f t)))
          (-γ * (dh₁ l + dh₂ l - ds₁ - ds₂)) 0 := by
        convert harg using 1; ring
      simpa [s₁, s₂, s₁f, s₂f] using (harg'.exp.sub_const 1).mul_const (ξ₃ l)
    have hmul := hsum.const_mul (1 / γ)
    rw [show (fun t : ℝ ↦ (1 / γ) * ((fun l ↦ Real.exp (-γ *
          ((h₁ + t • dh₁) l - s₁f t + ((h₂ + t • dh₂) l - s₂f t))) - 1) ⬝ᵥ ξ₃)) =
        fun t : ℝ ↦ (1 / γ) * ∑ l, (Real.exp (-γ *
          ((h₁ l + t * dh₁ l - s₁f t) + (h₂ l + t * dh₂ l - s₂f t))) - 1) * ξ₃ l by
      funext t; simp [dotProduct]]
    convert hmul using 1
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have := hγ.ne'
    simp only [gStar, dualPrimalG_apply, shiftVec_apply]
    have hexp : Real.exp (-γ * (h₁ l - s₁ + (h₂ l - s₂))) =
        Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) := by congr 2
    rw [hexp]; field_simp
  have htot := (((hd_t1.sub hd_t2).sub hd_t3).sub hd_t4).sub hd_t5
  convert htot using 1
  obtain ⟨hstat1, hstat2⟩ := tiLambdaOpt_stationarity hγ hτ₁ hτ₂ ha hb hξ₃ f₁ h₁ f₂ h₂
  have hds1_coeff :
      (∑ i, a i * Real.exp (-(f₁ i + s₁) / τ₁)) =
        ∑ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) := by
    have hl : (∑ i, a i * Real.exp (-(f₁ i + s₁) / τ₁)) =
        Real.exp (-s₁ / τ₁) * ((fun i ↦ Real.exp (-f₁ i / τ₁)) ⬝ᵥ a) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show -(f₁ i + s₁) / τ₁ = -s₁ / τ₁ + -f₁ i / τ₁ by ring, Real.exp_add]; ring
    have hr : (∑ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂)))) =
        Real.exp (γ * (s₁ + s₂)) * ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show -γ * (h₁ l + -s₁ + (h₂ l + -s₂)) = γ * (s₁ + s₂) + -γ * (h₁ l + h₂ l) by ring,
        Real.exp_add]; ring
    rw [hl, hr]; exact hstat1
  have hds2_coeff :
      (∑ j, b j * Real.exp (-(f₂ j + s₂) / τ₂)) =
        ∑ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) := by
    have hl : (∑ j, b j * Real.exp (-(f₂ j + s₂) / τ₂)) =
        Real.exp (-s₂ / τ₂) * ((fun j ↦ Real.exp (-f₂ j / τ₂)) ⬝ᵥ b) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show -(f₂ j + s₂) / τ₂ = -s₂ / τ₂ + -f₂ j / τ₂ by ring, Real.exp_add]; ring
    have hr : (∑ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂)))) =
        Real.exp (γ * (s₁ + s₂)) * ((fun l ↦ Real.exp (-γ * (h₁ l + h₂ l))) ⬝ᵥ ξ₃) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show -γ * (h₁ l + -s₁ + (h₂ l + -s₂)) = γ * (s₁ + s₂) + -γ * (h₁ l + h₂ l) by ring,
        Real.exp_add]; ring
    rw [hl, hr]; exact hstat2
  simp only [dotProduct, Pi.sub_apply, shiftVec_apply, Matrix.rowSum_apply, Matrix.colSum_apply,
    gStar, dualPrimalG_apply]
  have h1 : (∑ i, a i * Real.exp (-(f₁ i + s₁) / τ₁) * (df₁ i + ds₁)) =
      (∑ i, a i * Real.exp (-(f₁ i + s₁) / τ₁) * df₁ i) +
        ds₁ * (∑ i, a i * Real.exp (-(f₁ i + s₁) / τ₁)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ ds₁]
  have h2 : (∑ j, b j * Real.exp (-(f₂ j + s₂) / τ₂) * (df₂ j + ds₂)) =
      (∑ j, b j * Real.exp (-(f₂ j + s₂) / τ₂) * df₂ j) +
        ds₂ * (∑ j, b j * Real.exp (-(f₂ j + s₂) / τ₂)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ ds₂]
  have h3 : (∑ i, ∑ l, QStar i l * (df₁ i + dh₁ l)) =
      (∑ i, (∑ l, QStar i l) * df₁ i) + (∑ l, (∑ i, QStar i l) * dh₁ l) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i l ↦ QStar i l * dh₁ l)]
    simp_rw [← Finset.sum_mul]
  have h4 : (∑ j, ∑ l, RStar j l * (df₂ j + dh₂ l)) =
      (∑ j, (∑ l, RStar j l) * df₂ j) + (∑ l, (∑ j, RStar j l) * dh₂ l) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Finset.sum_comm (f := fun j l ↦ RStar j l * dh₂ l)]
    simp_rw [← Finset.sum_mul]
  have h5 : (∑ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) *
        (dh₁ l + dh₂ l - ds₁ - ds₂)) =
      (∑ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) * dh₁ l) +
        (∑ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) * dh₂ l) -
        (ds₁ + ds₂) * (∑ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂)))) := by
    have he : ∀ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) *
        (dh₁ l + dh₂ l - ds₁ - ds₂) =
        ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) * dh₁ l +
        ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) * dh₂ l -
        (ds₁ + ds₂) * (ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂)))) := fun _ ↦ by ring
    simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h6 : (∑ i, (a i * Real.exp (-(f₁ i + s₁) / τ₁) - ∑ l, QStar i l) * df₁ i) =
      (∑ i, a i * Real.exp (-(f₁ i + s₁) / τ₁) * df₁ i) - (∑ i, (∑ l, QStar i l) * df₁ i) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h7 : (∑ j, (b j * Real.exp (-(f₂ j + s₂) / τ₂) - ∑ l, RStar j l) * df₂ j) =
      (∑ j, b j * Real.exp (-(f₂ j + s₂) / τ₂) * df₂ j) - (∑ j, (∑ l, RStar j l) * df₂ j) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h8 : (∑ l, (ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) - ∑ i, QStar i l) *
        dh₁ l) =
      (∑ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) * dh₁ l) -
        (∑ l, (∑ i, QStar i l) * dh₁ l) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h9 : (∑ l, (ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) - ∑ j, RStar j l) *
        dh₂ l) =
      (∑ l, ξ₃ l * Real.exp (-γ * (h₁ l + -s₁ + (h₂ l + -s₂))) * dh₂ l) -
        (∑ l, (∑ j, RStar j l) * dh₂ l) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, hds1_coeff, hds2_coeff]
  ring

end DanskinDerivative

end Papers.arxiv_2305_19727
