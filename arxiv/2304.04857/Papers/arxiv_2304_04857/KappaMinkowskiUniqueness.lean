module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.KappaMinkowski

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the $\kappa$-Minkowski Generalised Noether Parameters (Eq. (3.3))

This module formalizes both directions of Eq. (3.3) (Section 3.1, lines 595–598) of
V. G. Kupriyanov, M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`):
for $\lambda \neq 0$, the generalised equations of motion $\mathcal{E}_G^a(\alpha, \beta)$ are
compatible with the generalised Noether identity (Eq. (2.38)) across all smooth
potentials if and only if $\beta = 4\alpha$ and $\omega = -4\alpha$.

## Main declarations

* `Papers.«arxiv-2304.04857».kappa_generalisedNoetherIdentity_param_iff`: Bidirectional equivalence
  proving $\beta = 4\alpha \wedge \omega = -4\alpha$ via explicit smooth polynomial gauge
  potentials at $x = 0$.

## Source correspondence

* Section 3.1, Eq. (3.3) (lines 595–598): `kappa_generalisedNoetherIdentity_param_iff`
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section KappaParameterUniqueness

private lemma covDeriv_at_zero_of_A_zero (lam : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (hA0 : A 0 = 0)
    (a : Fin 4) (ψ : (Fin 4 → ℝ) → ℝ) :
    covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A a ψ 0 =
      partialDeriv a ψ 0 := by
  rw [covDeriv_def]
  have hgam : kappaGamma lam (A 0) = 1 := by
    rw [hA0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kappaGamma_apply]
  have hrho : kappaRho lam (A 0) = 1 := by
    rw [hA0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kappaRho_apply]
  have hpb : ∀ m : Fin 4,
      liePoissonBracket (kappaStructureConstants lam) (fun y ↦ A y m) ψ 0 = 0 := by
    intro m
    rw [liePoissonBracket_apply]
    simp
  simp only [hrho, hgam, hpb, Matrix.one_apply, add_zero]
  fin_cases a <;> simp

private def paramCounterA1 (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 0, y 1 + y 0 * y 1, 0]

private lemma contDiff_paramCounterA1 :
    ∀ i : Fin 4, ContDiff ℝ ⊤ (fun y ↦ paramCounterA1 y i) := by
  intro i
  have hp0 : ContDiff ℝ ⊤ (fun y : Fin 4 → ℝ ↦ y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun y : Fin 4 → ℝ ↦ y 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · simpa [paramCounterA1] using hp1.add (hp0.mul hp1)
  · exact contDiff_const

private lemma covFieldStrength_paramCounterA1 (lam : ℝ) (y : Fin 4 → ℝ) (a b : Fin 4) :
    covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
        paramCounterA1 y a b =
      if a = 0 ∧ b = 2 then y 1
      else if a = 2 ∧ b = 0 then -(y 1)
      else if a = 1 ∧ b = 2 then 1 + y 0
      else if a = 2 ∧ b = 1 then -(1 + y 0)
      else 0 := by
  have hd0 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 0) y := differentiableAt_coord 0 y
  have hd1 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 1) y := differentiableAt_coord 1 y
  have hpd2 : ∀ j : Fin 4,
      partialDeriv j (fun z ↦ paramCounterA1 z 2) y =
        if j = 0 then y 1 else if j = 1 then 1 + y 0 else 0 := by
    intro j
    have hfun : (fun z ↦ paramCounterA1 z 2) = fun z ↦ z 1 + z 0 * z 1 := rfl
    rw [hfun, Dynamics.partialDeriv_add j hd1 (hd0.fun_mul hd1),
      Dynamics.partialDeriv_mul j hd0 hd1, partialDeriv_coord, partialDeriv_coord]
    fin_cases j <;> simp
  have hpd : ∀ j c : Fin 4,
      partialDeriv j (fun z ↦ paramCounterA1 z c) y =
        if c = 2 then (if j = 0 then y 1 else if j = 1 then 1 + y 0 else 0) else 0 := by
    intro j c
    by_cases hc : c = 2
    · subst hc; simp only [↓reduceIte]; exact hpd2 j
    · simp only [hc, ↓reduceIte]
      have hzero : (fun z ↦ paramCounterA1 z c) = fun _ ↦ 0 := by
        ext z; fin_cases c <;> simp_all [paramCounterA1]
      rw [hzero]
      exact Dynamics.partialDeriv_const j 0 y
  have hrho : kappaRho lam (paramCounterA1 y) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kappaRho_apply, paramCounterA1]
  have hpb : ∀ c d' : Fin 4,
      liePoissonBracket (kappaStructureConstants lam)
        (fun z ↦ paramCounterA1 z c) (fun z ↦ paramCounterA1 z d') y = 0 := by
    intro c d'
    by_cases hc : c = 2
    · subst hc
      by_cases hd' : d' = 2
      · subst hd'; exact liePoissonBracket_self _ _ _
      · have hzero : (fun z ↦ paramCounterA1 z d') = fun _ ↦ 0 := by
          ext z; fin_cases d' <;> simp [paramCounterA1] at hd' ⊢
        rw [hzero, liePoissonBracket_const_right]
    · have hzero : (fun z ↦ paramCounterA1 z c) = fun _ ↦ 0 := by
        ext z; fin_cases c <;> simp [paramCounterA1] at hc ⊢
      rw [hzero, liePoissonBracket_const_left]
  rw [covFieldStrength_def]
  simp_rw [hrho, Matrix.one_apply, hpb, add_zero, hpd]
  fin_cases a <;> fin_cases b <;>
    simp [kappaGamma_apply, paramCounterA1, Fin.sum_univ_four]

private lemma paramCounterA1_beta_eq {lam α β ω : ℝ} (hlam : lam ≠ 0)
    (hgen :
      GeneralisedNoetherIdentity (kappaStructureConstants lam) minkowskiMetric4
        (kappaGamma lam) (kappaRho lam) α β ω paramCounterA1) :
    β = 4 * α := by
  let sc := kappaStructureConstants lam
  let γ := kappaGamma lam
  let ρ := kappaRho lam
  have hA_c3 : ∀ y : Fin 4 → ℝ, ∀ i : Fin 4, ContDiffAt ℝ 3 (fun z ↦ paramCounterA1 z i) y :=
    fun y i ↦ (contDiff_paramCounterA1 i).contDiffAt.of_le le_top
  have hF_diff : ∀ y : Fin 4 → ℝ, ∀ a b : Fin 4,
      DifferentiableAt ℝ (fun z ↦ covFieldStrength sc γ ρ paramCounterA1 z a b) y := by
    intro y a b
    have hfun :
        (fun z ↦ covFieldStrength sc γ ρ paramCounterA1 z a b) =
        fun z ↦
          if a = 0 ∧ b = 2 then z 1
          else if a = 2 ∧ b = 0 then -(z 1)
          else if a = 1 ∧ b = 2 then 1 + z 0
          else if a = 2 ∧ b = 1 then -(1 + z 0)
          else 0 := by
      ext z; exact covFieldStrength_paramCounterA1 lam z a b
    rw [hfun]
    have hd0 := differentiableAt_coord 0 y
    have hd1 := differentiableAt_coord 1 y
    split_ifs <;> first
      | exact hd1
      | exact hd1.neg
      | exact (differentiableAt_const 1).fun_add hd0
      | exact ((differentiableAt_const 1).fun_add hd0).neg
      | exact differentiableAt_const 0
  have hFUp_diff : ∀ y : Fin 4 → ℝ, ∀ a b : Fin 4,
      DifferentiableAt ℝ
        (fun z ↦ covFieldStrengthUp sc minkowskiMetric4 γ ρ paramCounterA1 z a b) y := by
    intro y a b
    have hfun :
        (fun z ↦ covFieldStrengthUp sc minkowskiMetric4 γ ρ paramCounterA1 z a b) =
        fun z ↦ (minkowskiMetric4 a a * minkowskiMetric4 b b) *
          covFieldStrength sc γ ρ paramCounterA1 z a b := by
      ext z; exact kappa_covFieldStrengthUp_apply lam paramCounterA1 z a b
    rw [hfun]
    exact (differentiableAt_const _).fun_mul (hF_diff y a b)
  let R : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y a ↦
    ∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
      sc.f b e b * covFieldStrength sc γ ρ paramCounterA1 y e d' *
        covFieldStrengthUp sc minkowskiMetric4 γ ρ paramCounterA1 y d' a
  have hR_eq : ∀ y : Fin 4 → ℝ, ∀ a : Fin 4,
      R y a =
        if a = 0 then -3 * lam * y 1 ^ 2
        else if a = 1 then 3 * lam * y 1 * (1 + y 0)
        else 0 := by
    intro y a
    dsimp only [R, sc, γ, ρ]
    simp_rw [kappa_covFieldStrengthUp_apply, covFieldStrength_paramCounterA1]
    fin_cases a <;> dsimp <;>
      simp [kappaStructureConstants_f, minkowskiMetric4_diag, Fin.sum_univ_four] <;>
      ring
  have hR_diff : ∀ a : Fin 4, DifferentiableAt ℝ (fun y ↦ R y a) 0 := by
    intro a
    have hfun :
        (fun y ↦ R y a) = fun y ↦
          if a = 0 then -3 * lam * (y 1 * y 1)
          else if a = 1 then 3 * lam * y 1 * (1 + y 0)
          else 0 := by
      ext y; rw [hR_eq y a]; split_ifs <;> ring
    rw [hfun]
    have hd0 := differentiableAt_coord 0 (0 : Fin 4 → ℝ)
    have hd1 := differentiableAt_coord 1 (0 : Fin 4 → ℝ)
    fin_cases a <;> dsimp
    · exact (differentiableAt_const _).fun_mul (hd1.fun_mul hd1)
    · exact ((differentiableAt_const _).fun_mul hd1).fun_mul
        ((differentiableAt_const 1).fun_add hd0)
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
  have hκ_diff : ∀ a : Fin 4,
      DifferentiableAt ℝ (fun y ↦ kappaGenEOM lam α paramCounterA1 y a) 0 := by
    intro a
    have hfun :
        (fun y ↦ kappaGenEOM lam α paramCounterA1 y a) =
        fun y ↦
          covEOM sc minkowskiMetric4 γ ρ paramCounterA1 y a +
            (α * ∑ b : Fin 4, sc.f b a b) *
              (∑ e : Fin 4, ∑ d' : Fin 4,
                covFieldStrength sc γ ρ paramCounterA1 y e d' *
                  covFieldStrengthUp sc minkowskiMetric4 γ ρ paramCounterA1 y e d') +
            (4 * α) * R y a := by
      ext y; rw [kappaGenEOM_def, genEOM_def]
    rw [hfun]
    have hγ_c2 : ∀ r s : Fin 4, ContDiffAt ℝ 2 (fun A' ↦ γ A' r s) (paramCounterA1 0) :=
      fun r s ↦ contDiffAt_kappaGamma lam _ 2 r s
    have hρ_c2 : ∀ r s : Fin 4, ContDiffAt ℝ 2 (fun A' ↦ ρ A' r s) (paramCounterA1 0) :=
      fun r s ↦ contDiffAt_kappaRho lam _ 2 r s
    have hEC : DifferentiableAt ℝ (fun y ↦ covEOM sc minkowskiMetric4 γ ρ paramCounterA1 y a) 0 :=
      differentiableAt_covEOM sc minkowskiMetric4 γ ρ paramCounterA1 0 hγ_c2 hρ_c2 (hA_c3 0) a
    have hT1 : DifferentiableAt ℝ
        (fun y ↦ (α * ∑ b : Fin 4, sc.f b a b) *
          ∑ e : Fin 4, ∑ d' : Fin 4,
            covFieldStrength sc γ ρ paramCounterA1 y e d' *
              covFieldStrengthUp sc minkowskiMetric4 γ ρ paramCounterA1 y e d') 0 :=
      (differentiableAt_const _).fun_mul
        (DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun d' _ ↦
          (hF_diff 0 e d').fun_mul (hFUp_diff 0 e d'))
    exact (hEC.fun_add hT1).fun_add ((differentiableAt_const _).fun_mul (hR_diff a))
  have h_eval := (GeneralisedNoetherIdentity_iff _ _ _ _ _ _ _ _).mp hgen 0
  have hRHS_zero :
      (∑ c : Fin 4,
        ((1 / 2 : ℝ) *
            (∑ a : Fin 4, ∑ b : Fin 4, sc.f a b c *
              covFieldStrength sc γ ρ paramCounterA1 0 a b) +
          ω *
            (∑ a : Fin 4, ∑ b : Fin 4, sc.f a b a *
              covFieldStrength sc γ ρ paramCounterA1 0 b c)) *
          genEOM sc minkowskiMetric4 γ ρ α β paramCounterA1 0 c) = 0 := by
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    dsimp only [sc, γ, ρ]
    simp_rw [covFieldStrength_paramCounterA1]
    fin_cases c <;>
      simp [kappaStructureConstants_f, Fin.sum_univ_four]
  have hLHS_split :
      (∑ a : Fin 4, covDeriv sc γ ρ paramCounterA1 a
        (fun y ↦ genEOM sc minkowskiMetric4 γ ρ α β paramCounterA1 y a) 0) =
      (∑ a : Fin 4, covDeriv sc γ ρ paramCounterA1 a
          (fun y ↦ kappaGenEOM lam α paramCounterA1 y a) 0) +
        (β - 4 * α) * ∑ a : Fin 4, covDeriv sc γ ρ paramCounterA1 a (fun y ↦ R y a) 0 := by
    have hterm :
        ∀ a : Fin 4,
          covDeriv sc γ ρ paramCounterA1 a
            (fun y ↦ genEOM sc minkowskiMetric4 γ ρ α β paramCounterA1 y a) 0 =
          covDeriv sc γ ρ paramCounterA1 a (fun y ↦ kappaGenEOM lam α paramCounterA1 y a) 0 +
            (β - 4 * α) * covDeriv sc γ ρ paramCounterA1 a (fun y ↦ R y a) 0 := by
      intro a
      have hfun :
          (fun y ↦ genEOM sc minkowskiMetric4 γ ρ α β paramCounterA1 y a) =
          fun y ↦ kappaGenEOM lam α paramCounterA1 y a + (β - 4 * α) * R y a := by
        ext y
        rw [kappaGenEOM_def, genEOM_def, genEOM_def]
        dsimp only [R]
        ring
      rw [hfun, covDeriv_add sc γ ρ paramCounterA1 a (hκ_diff a)
        ((differentiableAt_const (β - 4 * α)).fun_mul (hR_diff a)), covDeriv_const_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hκ_zero :
      (∑ a : Fin 4, covDeriv sc γ ρ paramCounterA1 a
        (fun y ↦ kappaGenEOM lam α paramCounterA1 y a) 0) = 0 := by
    dsimp only [sc, γ, ρ]
    rw [kappa_covDeriv_kappaGenEOM lam α paramCounterA1 0 (hA_c3 0)]
    simp_rw [covFieldStrength_paramCounterA1]
    simp [kappaStructureConstants_f, Fin.sum_univ_four]
  have hA0 : paramCounterA1 0 = 0 := by
    ext i; fin_cases i <;> simp [paramCounterA1]
  have hR_sum :
      (∑ a : Fin 4, covDeriv sc γ ρ paramCounterA1 a (fun y ↦ R y a) 0) = 3 * lam := by
    dsimp only [sc, γ, ρ]
    simp_rw [covDeriv_at_zero_of_A_zero lam paramCounterA1 hA0]
    have hpd0 : partialDeriv 0 (fun y ↦ R y 0) 0 = 0 := by
      have hfun : (fun y ↦ R y 0) = fun y ↦ (-3 * lam) * (y 1 * y 1) := by
        ext y; rw [hR_eq y 0]; dsimp; ring
      have hd1 := differentiableAt_coord 1 (0 : Fin 4 → ℝ)
      rw [hfun, Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_mul 0 hd1 hd1,
        partialDeriv_coord]
      simp
    have hpd1 : partialDeriv 1 (fun y ↦ R y 1) 0 = 3 * lam := by
      have hfun : (fun y ↦ R y 1) = fun y ↦ (3 * lam) * (y 1 * (1 + y 0)) := by
        ext y; rw [hR_eq y 1]; dsimp; ring
      have hd0 := differentiableAt_coord 0 (0 : Fin 4 → ℝ)
      have hd1 := differentiableAt_coord 1 (0 : Fin 4 → ℝ)
      rw [hfun, Dynamics.partialDeriv_const_mul,
        Dynamics.partialDeriv_mul 1 hd1 ((differentiableAt_const 1).fun_add hd0),
        Dynamics.partialDeriv_add 1 (differentiableAt_const 1) hd0,
        Dynamics.partialDeriv_const, partialDeriv_coord, partialDeriv_coord]
      simp
    have hpd2 : partialDeriv 2 (fun y ↦ R y 2) 0 = 0 := by
      have hfun : (fun y ↦ R y 2) = fun _ ↦ 0 := by ext y; rw [hR_eq y 2]; simp
      rw [hfun, Dynamics.partialDeriv_const]
    have hpd3 : partialDeriv 3 (fun y ↦ R y 3) 0 = 0 := by
      have hfun : (fun y ↦ R y 3) = fun _ ↦ 0 := by ext y; rw [hR_eq y 3]; simp
      rw [hfun, Dynamics.partialDeriv_const]
    rw [Fin.sum_univ_four, hpd0, hpd1, hpd2, hpd3]
    ring
  rw [h_eval, hRHS_zero] at hLHS_split
  rw [hκ_zero, hR_sum, zero_add] at hLHS_split
  have hprod : (β - 4 * α) * lam = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hlam)

private def paramCounterA2 (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, y 0 + y 0 ^ 2, 0, 0]

private lemma contDiff_paramCounterA2 :
    ∀ i : Fin 4, ContDiff ℝ ⊤ (fun y ↦ paramCounterA2 y i) := by
  intro i
  have hp0 : ContDiff ℝ ⊤ (fun y : Fin 4 → ℝ ↦ y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff
  fin_cases i
  · exact contDiff_const
  · simpa [paramCounterA2] using hp0.add (hp0.pow 2)
  · exact contDiff_const
  · exact contDiff_const

private lemma covFieldStrength_paramCounterA2 (lam : ℝ) (y : Fin 4 → ℝ) (a b : Fin 4) :
    covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
        paramCounterA2 y a b =
      if a = 0 ∧ b = 1 then 1 + 2 * y 0
      else if a = 1 ∧ b = 0 then -(1 + 2 * y 0)
      else 0 := by
  have hd0 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 0) y := differentiableAt_coord 0 y
  have hpd1 : ∀ j : Fin 4,
      partialDeriv j (fun z ↦ paramCounterA2 z 1) y =
        if j = 0 then 1 + 2 * y 0 else 0 := by
    intro j
    have hfun : (fun z ↦ paramCounterA2 z 1) = fun z ↦ z 0 + z 0 * z 0 := by
      ext z; simp [paramCounterA2]; ring
    rw [hfun, Dynamics.partialDeriv_add j hd0 (hd0.fun_mul hd0),
      Dynamics.partialDeriv_mul j hd0 hd0, partialDeriv_coord]
    (fin_cases j <;> simp); ring
  have hpd : ∀ j c : Fin 4,
      partialDeriv j (fun z ↦ paramCounterA2 z c) y =
        if c = 1 then (if j = 0 then 1 + 2 * y 0 else 0) else 0 := by
    intro j c
    by_cases hc : c = 1
    · subst hc; simp only [↓reduceIte]; exact hpd1 j
    · simp only [hc, ↓reduceIte]
      have hzero : (fun z ↦ paramCounterA2 z c) = fun _ ↦ 0 := by
        ext z; fin_cases c <;> simp_all [paramCounterA2]
      rw [hzero]
      exact Dynamics.partialDeriv_const j 0 y
  have hrho : kappaRho lam (paramCounterA2 y) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kappaRho_apply, paramCounterA2]
  have hpb : ∀ c d' : Fin 4,
      liePoissonBracket (kappaStructureConstants lam)
        (fun z ↦ paramCounterA2 z c) (fun z ↦ paramCounterA2 z d') y = 0 := by
    intro c d'
    by_cases hc : c = 1
    · subst hc
      by_cases hd' : d' = 1
      · subst hd'; exact liePoissonBracket_self _ _ _
      · have hzero : (fun z ↦ paramCounterA2 z d') = fun _ ↦ 0 := by
          ext z; fin_cases d' <;> simp [paramCounterA2] at hd' ⊢
        rw [hzero, liePoissonBracket_const_right]
    · have hzero : (fun z ↦ paramCounterA2 z c) = fun _ ↦ 0 := by
        ext z; fin_cases c <;> simp [paramCounterA2] at hc ⊢
      rw [hzero, liePoissonBracket_const_left]
  rw [covFieldStrength_def]
  simp_rw [hrho, Matrix.one_apply, hpb, add_zero, hpd]
  fin_cases a <;> fin_cases b <;>
    simp [kappaGamma_apply, paramCounterA2]

private lemma paramCounterA2_omega_eq {lam α ω : ℝ} (hlam : lam ≠ 0)
    (hgen :
      GeneralisedNoetherIdentity (kappaStructureConstants lam) minkowskiMetric4
        (kappaGamma lam) (kappaRho lam) α (4 * α) ω paramCounterA2) :
    ω = -4 * α := by
  let sc := kappaStructureConstants lam
  let γ := kappaGamma lam
  let ρ := kappaRho lam
  have hA_c3 : ∀ y : Fin 4 → ℝ, ∀ i : Fin 4, ContDiffAt ℝ 3 (fun z ↦ paramCounterA2 z i) y :=
    fun y i ↦ (contDiff_paramCounterA2 i).contDiffAt.of_le le_top
  have hA0 : paramCounterA2 0 = 0 := by
    ext i; fin_cases i <;> simp [paramCounterA2]
  have hκ_one : kappaGenEOM lam α paramCounterA2 0 1 = -2 := by
    rw [kappaGenEOM_def, genEOM_def, covEOM_def]
    have hD : ∀ c : Fin 4,
        covDeriv sc γ ρ paramCounterA2 c
          (fun y ↦ covFieldStrengthUp sc minkowskiMetric4 γ ρ paramCounterA2 y c 1) 0 =
        if c = 0 then -2 else 0 := by
      intro c
      rw [covDeriv_at_zero_of_A_zero lam paramCounterA2 hA0]
      have hfun :
          (fun y ↦ covFieldStrengthUp sc minkowskiMetric4 γ ρ paramCounterA2 y c 1) =
          if c = 0 then fun y ↦ -(1 + 2 * y 0) else fun _ ↦ 0 := by
        ext y
        rw [kappa_covFieldStrengthUp_apply, covFieldStrength_paramCounterA2]
        fin_cases c <;> simp [minkowskiMetric4_diag]
      rw [hfun]
      by_cases hc : c = 0
      · subst hc
        simp only [↓reduceIte]
        have hneg : (fun y : Fin 4 → ℝ ↦ -(1 + 2 * y 0)) = fun y ↦ -1 + (-2) * y 0 := by
          ext y; ring
        rw [hneg, Dynamics.partialDeriv_add 0 (differentiableAt_const (-1))
            ((differentiableAt_const (-2)).fun_mul (differentiableAt_coord 0 0)),
          Dynamics.partialDeriv_const, partialDeriv_linear_coord 0 (-2) 0 0]
        simp
      · simp only [hc, ↓reduceIte]
        exact Dynamics.partialDeriv_const c 0 0
    dsimp only [sc, γ, ρ] at hD
    simp_rw [hD, kappa_covFieldStrengthUp_apply, covFieldStrength_paramCounterA2]
    simp [kappaStructureConstants_f, minkowskiMetric4_diag, Fin.sum_univ_four]
  have h_eval := (GeneralisedNoetherIdentity_iff _ _ _ _ _ _ _ _).mp hgen 0
  have hLHS :
      (∑ a : Fin 4, covDeriv sc γ ρ paramCounterA2 a
        (fun y ↦ genEOM sc minkowskiMetric4 γ ρ α (4 * α) paramCounterA2 y a) 0) =
      -(2 * lam * (1 + 12 * α)) := by
    dsimp only [sc, γ, ρ]
    simp_rw [← kappaGenEOM_def]
    rw [kappa_covDeriv_kappaGenEOM lam α paramCounterA2 0 (hA_c3 0)]
    have hF :
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (kappaStructureConstants lam).f a b c *
            covFieldStrength (kappaStructureConstants lam) (kappaGamma lam)
              (kappaRho lam) paramCounterA2 0 a b *
            kappaGenEOM lam α paramCounterA2 0 c) =
        2 * lam * kappaGenEOM lam α paramCounterA2 0 1 := by
      simp_rw [covFieldStrength_paramCounterA2]
      simp [kappaStructureConstants_f, Fin.sum_univ_four]
      ring
    rw [hF, hκ_one]
    ring
  have hRHS :
      (∑ c : Fin 4,
        ((1 / 2 : ℝ) *
            (∑ a : Fin 4, ∑ b : Fin 4, sc.f a b c *
              covFieldStrength sc γ ρ paramCounterA2 0 a b) +
          ω *
            (∑ a : Fin 4, ∑ b : Fin 4, sc.f a b a *
              covFieldStrength sc γ ρ paramCounterA2 0 b c)) *
          genEOM sc minkowskiMetric4 γ ρ α (4 * α) paramCounterA2 0 c) =
      -(2 * lam * (1 - 3 * ω)) := by
    dsimp only [sc, γ, ρ]
    simp_rw [← kappaGenEOM_def]
    have h1 : ∀ c : Fin 4,
        (∑ a : Fin 4, ∑ b : Fin 4, (kappaStructureConstants lam).f a b c *
          covFieldStrength (kappaStructureConstants lam) (kappaGamma lam)
            (kappaRho lam) paramCounterA2 0 a b) =
        if c = 1 then 2 * lam else 0 := by
      intro c
      simp_rw [covFieldStrength_paramCounterA2]
      (fin_cases c <;>
        simp [kappaStructureConstants_f, Fin.sum_univ_four])
      ring
    have h2 : ∀ c : Fin 4,
        (∑ a : Fin 4, ∑ b : Fin 4, (kappaStructureConstants lam).f a b a *
          covFieldStrength (kappaStructureConstants lam) (kappaGamma lam)
            (kappaRho lam) paramCounterA2 0 b c) =
        if c = 1 then -3 * lam else 0 := by
      intro c
      simp_rw [covFieldStrength_paramCounterA2]
      (fin_cases c <;>
        simp [kappaStructureConstants_f, Fin.sum_univ_four])
      ring
    simp_rw [h1, h2]
    rw [Fin.sum_univ_four]
    simp [hκ_one]
    ring
  rw [hLHS, hRHS] at h_eval
  have hprod : (ω + 4 * α) * lam = 0 := by linarith
  have hzero := (mul_eq_zero.mp hprod).resolve_right hlam
  linarith

/-- Section 3.1, Eq. (3.3) (line 597): for 4D $\kappa$-Minkowski non-commutativity with
$\lambda \neq 0$, the generalised equations of motion (2.37) are compatible with the
generalised Noether identity (2.38) across smooth potentials if and only if
$\beta = 4\alpha$ and $\omega = -4\alpha$. -/
theorem kappa_generalisedNoetherIdentity_param_iff {lam : ℝ} (hlam : lam ≠ 0) (α β ω : ℝ) :
    (∀ A : (Fin 4 → ℝ) → (Fin 4 → ℝ),
      (∀ i : Fin 4, ContDiff ℝ ⊤ (fun y ↦ A y i)) →
      GeneralisedNoetherIdentity (kappaStructureConstants lam) minkowskiMetric4
        (kappaGamma lam) (kappaRho lam) α β ω A) ↔
    β = 4 * α ∧ ω = -4 * α := by
  constructor
  · intro h
    have hβ : β = 4 * α :=
      paramCounterA1_beta_eq hlam (h paramCounterA1 contDiff_paramCounterA1)
    subst hβ
    have hω : ω = -4 * α :=
      paramCounterA2_omega_eq hlam (h paramCounterA2 contDiff_paramCounterA2)
    exact ⟨rfl, hω⟩
  · rintro ⟨rfl, rfl⟩ A hA
    exact kappa_generalisedNoetherIdentity lam α A
      fun x i ↦ (hA i).contDiffAt.of_le le_top

end KappaParameterUniqueness

end Papers.arxiv_2304_04857
