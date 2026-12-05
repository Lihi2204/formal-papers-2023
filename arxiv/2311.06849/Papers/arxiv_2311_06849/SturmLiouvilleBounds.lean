module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sturm-Liouville Analytic Regularity Bounds (`Proposition 1`)

This module proves the integration-by-parts identity and uniform real-analytic derivative
estimates (`prop_aux`, Proposition 1) for the second-order Sturm-Liouville boundary value problem
$-(\alpha w')' + \beta w = g$ on $I = (0, 1)$.

## Main declarations

- `sturmLiouville_ode_Icc`, `sturmLiouville_ibp`: pointwise ODE identity on $[0, 1]$ and
  integration by parts against $C^1([0, 1])$ test functions.
- `prop_aux`: uniform analytic bound $\|w^{(n)}\|_{\infty, I} \le C (C_g + |g^-| + |g^+|)
  \gamma^n n!$ (`Proposition 1`, `\label{prop:aux}`).

## Source correspondence

- `prop_aux`: Section 3.1 (`\label{prop:aux}`).
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff NNReal Topology
open Filter MeasureTheory Set

public section

/-- Pointwise Sturm-Liouville ODE on $[0, 1]$ using within-interval derivatives. -/
theorem sturmLiouville_ode_Icc {α β g w : ℝ → ℝ}
    (hα : ContDiffOn ℝ ⊤ α (Icc (0 : ℝ) 1)) (hβ : ContDiffOn ℝ ⊤ β (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1)) (hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin α (Icc (0 : ℝ) 1) x * derivWithin w (Icc (0 : ℝ) 1) x +
        α x * iteratedDerivWithin 2 w (Icc (0 : ℝ) 1) x = β x * w x - g x := by
  let s := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hcont_lhs : ContinuousOn
      (fun x ↦ derivWithin α s x * derivWithin w s x + α x * iteratedDerivWithin 2 w s x) s :=
    ((hα.continuousOn_derivWithin hs (by simp)).mul
      (hw.continuousOn_derivWithin hs (by simp))).add
      (hα.continuousOn.mul (hw.continuousOn_iteratedDerivWithin (by simp) hs))
  have hcont_rhs : ContinuousOn (fun x ↦ β x * w x - g x) s :=
    (hβ.continuousOn.mul hw.continuousOn).sub hg.continuousOn
  have hopen : ∀ x ∈ Ioo (0 : ℝ) 1,
      derivWithin α s x * derivWithin w s x + α x * iteratedDerivWithin 2 w s x =
        β x * w x - g x := by
    intro x hx
    have h1 := hode x hx; rw [sturmLiouvilleOp_def] at h1
    have hα_d : DifferentiableAt ℝ α x :=
      ((hα.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x
        (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
    have hdw_eq : deriv w =ᶠ[𝓝 x] derivWithin w s :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
        simpa [iteratedDeriv_one, iteratedDerivWithin_one] using
          (iteratedDeriv_eqOn_Ioo_and_abs_le hw 1).1 hy
    have hdw_d : DifferentiableAt ℝ (deriv w) x := by
      rw [hdw_eq.differentiableAt_iff, ← iteratedDerivWithin_one]
      exact (hw.differentiableOn_iteratedDerivWithin (by simp) hs x
        (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
    have ha1 : derivWithin α s x = deriv α x := derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    have hw1 : derivWithin w s x = deriv w x := derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    have hw2 : iteratedDerivWithin 2 w s x = deriv (deriv w) x := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using
        ((iteratedDeriv_eqOn_Ioo_and_abs_le hw 2).1 hx).symm
    rw [ha1, hw1, hw2, ← deriv_fun_mul hα_d hdw_d]; linarith
  intro x hx
  have hle1 := le_of_Ioo_of_continuousOn (hcont_lhs.sub hcont_rhs)
    (fun y hy ↦ sub_nonpos.mpr (le_of_eq (hopen y hy))) x hx
  have hle2 := le_of_Ioo_of_continuousOn (hcont_rhs.sub hcont_lhs)
    (fun y hy ↦ sub_nonpos.mpr (ge_of_eq (hopen y hy))) x hx
  dsimp only [Pi.sub_apply] at hle1 hle2
  linarith

/-- Integration by parts on $[0, 1]$ for the Sturm-Liouville operator $-(\alpha w')' + \beta w = g$
against a $C^1([0, 1])$ test function $\varphi$. -/
theorem sturmLiouville_ibp {α β g w φ : ℝ → ℝ}
    (hα : ContDiffOn ℝ ⊤ α (Icc (0 : ℝ) 1)) (hβ : ContDiffOn ℝ ⊤ β (Icc (0 : ℝ) 1))
    (hg : ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1)) (hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1))
    (hφ : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) 1))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) :
    ∫ x in (0 : ℝ)..1,
      ((β x * w x - g x) * φ x +
        α x * derivWithin w (Icc (0 : ℝ) 1) x * derivWithin φ (Icc (0 : ℝ) 1) x) =
      α 1 * derivWithin w (Icc (0 : ℝ) 1) 1 * φ 1 -
        α 0 * derivWithin w (Icc (0 : ℝ) 1) 0 * φ 0 := by
  let s := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hode_Icc := sturmLiouville_ode_Icc hα hβ hg hw hode
  have hF_deriv : ∀ x ∈ s,
      HasDerivWithinAt (fun t ↦ α t * derivWithin w s t * φ t)
        ((β x * w x - g x) * φ x + α x * derivWithin w s x * derivWithin φ s x) s x := by
    intro x hx
    have ha :=
      ((hα.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hw1 : HasDerivWithinAt (derivWithin w s) (iteratedDerivWithin 2 w s x) s x := by
      simpa [iteratedDerivWithin_one, iteratedDerivWithin_succ] using
        (hw.differentiableOn_iteratedDerivWithin (by simp : (1 : ℕ∞ω) < ⊤) hs x
          hx).hasDerivWithinAt
    have hφ1 := (hφ.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    have hmul := (ha.fun_mul hw1).fun_mul hφ1
    refine hmul.congr_deriv ?_
    have ho := hode_Icc x hx
    linear_combination φ x * ho
  have hF_cont : ContinuousOn (fun t ↦ α t * derivWithin w s t * φ t) s :=
    (hα.continuousOn.mul (hw.continuousOn_derivWithin hs (by simp))).mul hφ.continuousOn
  have hcont_int : ContinuousOn
      (fun x ↦ (β x * w x - g x) * φ x + α x * derivWithin w s x * derivWithin φ s x) s :=
    (((hβ.continuousOn.mul hw.continuousOn).sub hg.continuousOn).mul hφ.continuousOn).add
      ((hα.continuousOn.mul (hw.continuousOn_derivWithin hs (by simp))).mul
        (hφ.continuousOn_derivWithin hs (by simp)))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
    (fun x hx ↦ (hF_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (hcont_int.intervalIntegrable_of_Icc zero_le_one)

private lemma prop_aux_zero_one_bound {α β g w : ℝ → ℝ}
    {Cα γα Cβ γβ Cg γg αmin gm gp : ℝ}
    (hCα : 0 < Cα) (_hγα : 0 < γα) (hCβ : 0 < Cβ) (_hγβ : 0 < γβ)
    (hCg : 0 < Cg) (_hγg : 0 < γg)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hg : IsAnalyticBoundOnI g Cg γg)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    (hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x)
    (hw0 : w 0 = gm) (hw1 : w 1 = gp) :
    let B := Cg + |gm| + |gp|
    let C₀ := (1 + Cα + Cβ) / αmin + 1
    let C₁ := max C₀ ((Cα + Cβ * C₀ + 1) / αmin)
    supNormI w ≤ C₁ * B ∧
      supNormI (iteratedDerivWithin 1 w (Icc (0 : ℝ) 1)) ≤ C₁ * B * 1 := by
  intro B C₀ C₁
  let s := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hB : 0 < B := by dsimp [B]; positivity
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hα_ub : ∀ x ∈ s, |α x| ≤ Cα := fun x hx ↦
    le_trans (abs_le_supNormI hα.contDiffOn.continuousOn hx) (by simpa using hα.bound 0)
  have hβ_ub : ∀ x ∈ s, |β x| ≤ Cβ := fun x hx ↦
    le_trans (abs_le_supNormI hβ.contDiffOn.continuousOn hx) (by simpa using hβ.bound 0)
  have hg_ub : ∀ x ∈ s, |g x| ≤ Cg := fun x hx ↦
    le_trans (abs_le_supNormI hg.contDiffOn.continuousOn hx) (by simpa using hg.bound 0)
  let ell : ℝ → ℝ := fun x ↦ (1 - x) * gm + x * gp
  have hell_cont : ContinuousOn ell s := by dsimp [ell]; fun_prop
  have hell_ub : ∀ x ∈ s, |ell x| ≤ |gm| + |gp| := fun x hx ↦ by
    calc |ell x| ≤ |(1 - x) * gm| + |x * gp| := abs_add_le _ _
      _ = (1 - x) * |gm| + x * |gp| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2), abs_of_nonneg hx.1]
      _ ≤ |gm| + |gp| := by have := abs_nonneg gm; have := abs_nonneg gp; nlinarith [hx.1, hx.2]
  let u₀ : ℝ → ℝ := fun x ↦ w x - ell x
  have hu₀_cd : ContDiffOn ℝ 1 u₀ s := (hw.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).sub (by fun_prop)
  have hu₀_0 : u₀ 0 = 0 := by simp [u₀, ell, hw0]
  have hu₀_1 : u₀ 1 = 0 := by simp [u₀, ell, hw1]
  have hu₀_deriv : ∀ x ∈ s, derivWithin u₀ s x = derivWithin w s x - (gp - gm) := by
    intro x hx
    have h1 : HasDerivWithinAt ell (gp - gm) s x := by
      have hd : HasDerivAt ell (-1 * gm + 1 * gp) x := by
        simpa [ell] using (((hasDerivAt_id x).const_sub 1).mul_const gm).fun_add
          ((hasDerivAt_id x).mul_const gp)
      convert hd.hasDerivWithinAt using 1; ring
    have h2 : HasDerivWithinAt w (derivWithin w s x) s x :=
      ((hw.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    exact (h2.sub h1).derivWithin (hs x hx)
  have hu₀_cont : ContinuousOn u₀ s := hu₀_cd.continuousOn
  have hu₀'_cont : ContinuousOn (derivWithin u₀ s) s := hu₀_cd.continuousOn_derivWithin hs (by simp)
  set I₁ : ℝ := ∫ t in (0 : ℝ)..1, |derivWithin u₀ s t|
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hu₀_pt : ∀ x ∈ s, |u₀ x| ≤ I₁ := by
    intro x hx
    have hftc : ∫ t in (0 : ℝ)..x, derivWithin u₀ s t = u₀ x - u₀ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hu₀_cont.mono (Icc_subset_Icc_right hx.2))
        (fun t ht ↦ ((hu₀_cd.differentiableOn one_ne_zero t
          (Icc_subset_Icc_right hx.2 (Ioo_subset_Icc_self ht))).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hx.2)))
        ((hu₀'_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    rw [hu₀_0, sub_zero] at hftc
    calc |u₀ x| = |∫ t in (0 : ℝ)..x, derivWithin u₀ s t| := by rw [hftc]
      _ ≤ ∫ t in (0 : ℝ)..x, |derivWithin u₀ s t| :=
          intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ I₁ := intervalIntegral.integral_mono_interval (le_refl 0) hx.1 hx.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hu₀'_cont.abs.intervalIntegrable_of_Icc zero_le_one)
  have hibp := sturmLiouville_ibp hα.contDiffOn hβ.contDiffOn hg.contDiffOn hw hu₀_cd hode
  rw [hu₀_0, hu₀_1] at hibp; simp only [mul_zero, sub_self] at hibp
  let K₁ : ℝ := 1 + Cα + Cβ
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  set I₂ : ℝ := ∫ x in (0 : ℝ)..1, (derivWithin u₀ s x) ^ 2
  have henergy : αmin * I₂ ≤ K₁ * B * I₁ := by
    have h_eq : ∫ x in (0 : ℝ)..1, (α x * (derivWithin u₀ s x) ^ 2 + β x * (u₀ x) ^ 2) =
        ∫ x in (0 : ℝ)..1,
          (g x * u₀ x - β x * ell x * u₀ x - α x * (gp - gm) * derivWithin u₀ s x) := by
      have hi1 : IntervalIntegrable
          (fun x ↦ α x * (derivWithin u₀ s x) ^ 2 + β x * (u₀ x) ^ 2) volume 0 1 :=
        ((hα.contDiffOn.continuousOn.mul (hu₀'_cont.pow 2)).add
          (hβ.contDiffOn.continuousOn.mul (hu₀_cont.pow 2))).intervalIntegrable_of_Icc zero_le_one
      have hi2 : IntervalIntegrable
          (fun x ↦ g x * u₀ x - β x * ell x * u₀ x - α x * (gp - gm) * derivWithin u₀ s x)
          volume 0 1 :=
        (((hg.contDiffOn.continuousOn.mul hu₀_cont).sub
          ((hβ.contDiffOn.continuousOn.mul hell_cont).mul hu₀_cont)).sub
          ((hα.contDiffOn.continuousOn.mul continuousOn_const).mul
            hu₀'_cont)).intervalIntegrable_of_Icc zero_le_one
      have hsub_eq :
          (∫ x in (0 : ℝ)..1, (α x * (derivWithin u₀ s x) ^ 2 + β x * (u₀ x) ^ 2)) -
            (∫ x in (0 : ℝ)..1,
              (g x * u₀ x - β x * ell x * u₀ x - α x * (gp - gm) * derivWithin u₀ s x)) =
          ∫ x in (0 : ℝ)..1,
            ((α x * (derivWithin u₀ s x) ^ 2 + β x * (u₀ x) ^ 2) -
              (g x * u₀ x - β x * ell x * u₀ x - α x * (gp - gm) * derivWithin u₀ s x)) :=
        (intervalIntegral.integral_sub hi1 hi2).symm
      have h0 : ∫ x in (0 : ℝ)..1,
          ((α x * (derivWithin u₀ s x) ^ 2 + β x * (u₀ x) ^ 2) -
            (g x * u₀ x - β x * ell x * u₀ x - α x * (gp - gm) * derivWithin u₀ s x)) =
          ∫ x in (0 : ℝ)..1, ((β x * w x - g x) * u₀ x +
            α x * derivWithin w s x * derivWithin u₀ s x) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le zero_le_one] at hx
          have hd := hu₀_deriv x hx
          have hw_eq : w x = u₀ x + ell x := by simp [u₀]
          have hdw_eq : derivWithin w s x = derivWithin u₀ s x + (gp - gm) := by linarith
          rw [hw_eq, hdw_eq]; ring
      linarith [hsub_eq, h0, hibp]
    have h_lhs : αmin * I₂ ≤
        ∫ x in (0 : ℝ)..1, (α x * (derivWithin u₀ s x) ^ 2 + β x * (u₀ x) ^ 2) := by
      dsimp [I₂]; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_const.mul (hu₀'_cont.pow 2)).intervalIntegrable_of_Icc zero_le_one)
        (((hα.contDiffOn.continuousOn.mul (hu₀'_cont.pow 2)).add
          (hβ.contDiffOn.continuousOn.mul (hu₀_cont.pow 2))).intervalIntegrable_of_Icc
            zero_le_one)
        fun x hx ↦ ?_
      have h1 := mul_le_mul_of_nonneg_right (hα_lb x hx) (sq_nonneg (derivWithin u₀ s x))
      have h2 := mul_nonneg (hβ_lb x hx) (sq_nonneg (u₀ x))
      linarith
    have h_rhs : ∫ x in (0 : ℝ)..1,
        (g x * u₀ x - β x * ell x * u₀ x - α x * (gp - gm) * derivWithin u₀ s x) ≤
        K₁ * B * I₁ := by
      have h_int_bound : ∫ x in (0 : ℝ)..1,
          (g x * u₀ x - β x * ell x * u₀ x - α x * (gp - gm) * derivWithin u₀ s x) ≤
          ∫ x in (0 : ℝ)..1, ((1 + Cβ) * B * I₁ + Cα * B * |derivWithin u₀ s x|) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((((hg.contDiffOn.continuousOn.mul hu₀_cont).sub
            ((hβ.contDiffOn.continuousOn.mul hell_cont).mul hu₀_cont)).sub
            ((hα.contDiffOn.continuousOn.mul continuousOn_const).mul
              hu₀'_cont)).intervalIntegrable_of_Icc zero_le_one)
          ((continuousOn_const.add (continuousOn_const.mul hu₀'_cont.abs)).intervalIntegrable_of_Icc
            zero_le_one) fun x hx ↦ ?_
        have hell := hell_ub x hx
        have hgp_gm : |gp - gm| ≤ |gm| + |gp| := by
          calc |gp - gm| ≤ |gp| + |gm| := abs_sub _ _
            _ = |gm| + |gp| := add_comm _ _
        have hB1 : Cg ≤ B := by dsimp [B]; linarith [abs_nonneg gm, abs_nonneg gp]
        have hB2 : |gm| + |gp| ≤ B := by dsimp [B]; linarith
        have h1 : g x * u₀ x ≤ B * I₁ := by
          refine le_trans (le_abs_self _) ?_
          rw [abs_mul]
          exact mul_le_mul (le_trans (hg_ub x hx) hB1) (hu₀_pt x hx) (abs_nonneg _) hB.le
        have h2 : -(β x * ell x * u₀ x) ≤ Cβ * B * I₁ := by
          refine le_trans (neg_le_abs _) ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hβ_ub x hx) (le_trans hell hB2) (abs_nonneg _) hCβ.le)
            (hu₀_pt x hx) (abs_nonneg _) (by positivity)
        have h3 : -(α x * (gp - gm) * derivWithin u₀ s x) ≤
            Cα * B * |derivWithin u₀ s x| := by
          refine le_trans (neg_le_abs _) ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hα_ub x hx) (le_trans hgp_gm hB2) (abs_nonneg _) hCα.le) (abs_nonneg _)
        linarith [show (1 + Cβ) * B * I₁ = B * I₁ + Cβ * B * I₁ by ring]
      have h_eval : ∫ x in (0 : ℝ)..1,
          ((1 + Cβ) * B * I₁ + Cα * B * |derivWithin u₀ s x|) = K₁ * B * I₁ := by
        have h_add :
            (∫ x in (0 : ℝ)..1, ((1 + Cβ) * B * I₁ + Cα * B * |derivWithin u₀ s x|)) =
              (∫ _ in (0 : ℝ)..1, (1 + Cβ) * B * I₁) +
                ∫ x in (0 : ℝ)..1, Cα * B * |derivWithin u₀ s x| :=
          intervalIntegral.integral_add intervalIntegrable_const
            ((continuousOn_const.mul hu₀'_cont.abs).intervalIntegrable_of_Icc zero_le_one)
        rw [h_add, intervalIntegral.integral_const_mul (Cα * B) (fun x ↦ |derivWithin u₀ s x|)]
        simp only [intervalIntegral.integral_const, sub_zero, one_smul]
        change (1 + Cβ) * B * I₁ + Cα * B * I₁ = K₁ * B * I₁
        dsimp [K₁]; ring
      linarith
    linarith
  have hI₂_bound : I₂ ≤ (K₁ * B / αmin) ^ 2 := by
    have hamg : K₁ * B * I₁ ≤ (K₁ * B) ^ 2 / (2 * αmin) + (αmin / 2) * I₂ := by
      have h_pt : ∫ x in (0 : ℝ)..1, (K₁ * B * |derivWithin u₀ s x|) ≤
          ∫ x in (0 : ℝ)..1,
            ((K₁ * B) ^ 2 / (2 * αmin) + (αmin / 2) * (derivWithin u₀ s x) ^ 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuousOn_const.mul hu₀'_cont.abs).intervalIntegrable_of_Icc zero_le_one)
          ((continuousOn_const.add (continuousOn_const.mul
            (hu₀'_cont.pow 2))).intervalIntegrable_of_Icc zero_le_one) fun x _ ↦ ?_
        have hsq : 0 ≤ (K₁ * B - αmin * |derivWithin u₀ s x|) ^ 2 / (2 * αmin) := by positivity
        have habs2 : |derivWithin u₀ s x| ^ 2 = (derivWithin u₀ s x) ^ 2 := sq_abs _
        calc K₁ * B * |derivWithin u₀ s x|
            ≤ K₁ * B * |derivWithin u₀ s x| +
                (K₁ * B - αmin * |derivWithin u₀ s x|) ^ 2 / (2 * αmin) := by linarith
          _ = (K₁ * B) ^ 2 / (2 * αmin) + (αmin / 2) * (derivWithin u₀ s x) ^ 2 := by
              rw [← habs2]; field_simp [hαmin.ne']; ring
      have h_rhs_add :
          (∫ x in (0 : ℝ)..1,
            ((K₁ * B) ^ 2 / (2 * αmin) + (αmin / 2) * (derivWithin u₀ s x) ^ 2)) =
            (∫ _ in (0 : ℝ)..1, (K₁ * B) ^ 2 / (2 * αmin)) +
              ∫ x in (0 : ℝ)..1, (αmin / 2) * (derivWithin u₀ s x) ^ 2 :=
        intervalIntegral.integral_add intervalIntegrable_const
          ((continuousOn_const.mul (hu₀'_cont.pow 2)).intervalIntegrable_of_Icc zero_le_one)
      rw [intervalIntegral.integral_const_mul (K₁ * B) (fun x ↦ |derivWithin u₀ s x|), h_rhs_add,
        intervalIntegral.integral_const_mul (αmin / 2) (fun x ↦ derivWithin u₀ s x ^ 2)] at h_pt
      simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h_pt
      exact h_pt
    have h1 : (αmin / 2) * I₂ ≤ (K₁ * B) ^ 2 / (2 * αmin) := by linarith
    have h2 : I₂ ≤ ((K₁ * B) ^ 2 / (2 * αmin)) / (αmin / 2) := (le_div_iff₀' (by positivity)).mpr h1
    exact le_trans h2 (by field_simp [hαmin.ne']; rfl)
  set M₀ : ℝ := K₁ * B / αmin
  have hM₀ : 0 < M₀ := by positivity
  have hI₁_bound : I₁ ≤ M₀ := by
    have h_pt : I₁ ≤ ∫ x in (0 : ℝ)..1, (M₀ / 2 + (derivWithin u₀ s x) ^ 2 / (2 * M₀)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hu₀'_cont.abs.intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.add ((hu₀'_cont.pow 2).div_const _)).intervalIntegrable_of_Icc
          zero_le_one) fun x _ ↦ ?_
      have hsq : 0 ≤ (M₀ - |derivWithin u₀ s x|) ^ 2 / (2 * M₀) := by positivity
      have habs2 : |derivWithin u₀ s x| ^ 2 = (derivWithin u₀ s x) ^ 2 := sq_abs _
      calc |derivWithin u₀ s x|
          ≤ |derivWithin u₀ s x| + (M₀ - |derivWithin u₀ s x|) ^ 2 / (2 * M₀) := by linarith
        _ = M₀ / 2 + (derivWithin u₀ s x) ^ 2 / (2 * M₀) := by
            rw [← habs2]; field_simp [hM₀.ne']; ring
    have h_rhs_add :
        (∫ x in (0 : ℝ)..1, (M₀ / 2 + (derivWithin u₀ s x) ^ 2 / (2 * M₀))) =
          (∫ _ in (0 : ℝ)..1, M₀ / 2) +
            ∫ x in (0 : ℝ)..1, (derivWithin u₀ s x) ^ 2 / (2 * M₀) :=
      intervalIntegral.integral_add intervalIntegrable_const
        (((hu₀'_cont.pow 2).div_const (2 * M₀)).intervalIntegrable_of_Icc zero_le_one)
    rw [h_rhs_add, intervalIntegral.integral_div (2 * M₀) (fun x ↦ derivWithin u₀ s x ^ 2)] at h_pt
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h_pt
    calc I₁ ≤ M₀ / 2 + I₂ / (2 * M₀) := h_pt
      _ ≤ M₀ / 2 + M₀ ^ 2 / (2 * M₀) := by gcongr
      _ = M₀ := by field_simp [hM₀.ne']; ring
  have hw_bound : supNormI w ≤ C₀ * B := by
    apply supNormI_le (by positivity)
    intro x hx
    have hell : |ell x| ≤ B := (hell_ub x hx).trans (by dsimp [B]; linarith)
    have hw_split : |w x| ≤ |u₀ x| + |ell x| :=
      le_trans (by simp [u₀]) (abs_add_le (u₀ x) (ell x))
    have hM₀_eq : M₀ + B = C₀ * B := by dsimp [M₀, K₁, C₀]; ring
    linarith [hu₀_pt x hx]
  have hw_C₁ : supNormI w ≤ C₁ * B :=
    le_trans hw_bound (mul_le_mul_of_nonneg_right (le_max_left _ _) hB.le)
  obtain ⟨ξ, hξ_open, hξ_deriv⟩ :=
    exists_deriv_eq_zero zero_lt_one hu₀_cont (hu₀_0.trans hu₀_1.symm)
  have hξ_mem : ξ ∈ s := Ioo_subset_Icc_self hξ_open
  have hξ_dw : derivWithin w s ξ = gp - gm := by
    have h1 : derivWithin u₀ s ξ = deriv u₀ ξ :=
      derivWithin_of_mem_nhds (Icc_mem_nhds hξ_open.1 hξ_open.2)
    linarith [hu₀_deriv ξ hξ_mem]
  have hode_Icc := sturmLiouville_ode_Icc hα.contDiffOn hβ.contDiffOn hg.contDiffOn hw hode
  have hαw1_deriv : ∀ t ∈ s,
      HasDerivWithinAt (fun r ↦ α r * derivWithin w s r) (β t * w t - g t) s t := by
    intro t ht
    have ha := ((hα.contDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero
      t ht).hasDerivWithinAt
    have hw1 : HasDerivWithinAt (derivWithin w s) (iteratedDerivWithin 2 w s t) s t := by
      simpa [iteratedDerivWithin_one, iteratedDerivWithin_succ] using
        (hw.differentiableOn_iteratedDerivWithin (by simp : (1 : ℕ∞ω) < ⊤) hs t
          ht).hasDerivWithinAt
    exact (ha.fun_mul hw1).congr_deriv (hode_Icc t ht)
  have hαw1_cont : ContinuousOn (fun r ↦ α r * derivWithin w s r) s :=
    hα.contDiffOn.continuousOn.mul (hw.continuousOn_derivWithin hs (by simp))
  have hrhs_cont : ContinuousOn (fun t ↦ β t * w t - g t) s :=
    (hβ.contDiffOn.continuousOn.mul hw.continuousOn).sub hg.contDiffOn.continuousOn
  have hw1_bound : supNormI (iteratedDerivWithin 1 w s) ≤ C₁ * B * 1 := by
    rw [mul_one]
    apply supNormI_le (by positivity)
    intro x hx
    rw [iteratedDerivWithin_one]
    have hftc_le : ∀ a b : ℝ, a ∈ s → b ∈ s → a ≤ b →
        ∫ t in a..b, (β t * w t - g t) = α b * derivWithin w s b - α a * derivWithin w s a :=
      fun a b ha hb hab ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (hαw1_cont.mono (Icc_subset_Icc ha.1 hb.2))
        (fun t ht ↦
          (hαw1_deriv t (Icc_subset_Icc ha.1 hb.2 (Ioo_subset_Icc_self ht))).hasDerivAt
            (Icc_mem_nhds (lt_of_le_of_lt ha.1 ht.1) (lt_of_lt_of_le ht.2 hb.2)))
        ((hrhs_cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)
    have hftc : α x * derivWithin w s x - α ξ * derivWithin w s ξ =
        ∫ t in ξ..x, (β t * w t - g t) := by
      rcases le_total ξ x with hle | hle
      · exact (hftc_le ξ x hξ_mem hx hle).symm
      · rw [intervalIntegral.integral_symm, hftc_le x ξ hx hξ_mem hle]; ring
    have hrhs_pt : ∀ t ∈ s, |β t * w t - g t| ≤ (Cβ * C₀ + 1) * B := fun t ht ↦ by
      have hB1 : Cg ≤ B := by dsimp [B]; linarith [abs_nonneg gm, abs_nonneg gp]
      calc |β t * w t - g t| ≤ |β t| * |w t| + |g t| := (abs_sub _ _).trans_eq (by rw [abs_mul])
        _ ≤ Cβ * (C₀ * B) + B := add_le_add (mul_le_mul (hβ_ub t ht)
            (le_trans (abs_le_supNormI hw.continuousOn ht) hw_bound) (abs_nonneg _) hCβ.le)
            (le_trans (hg_ub t ht) hB1)
        _ = (Cβ * C₀ + 1) * B := by ring
    have hint_bd : ∀ a b : ℝ, a ∈ s → b ∈ s → a ≤ b →
        |∫ t in a..b, (β t * w t - g t)| ≤ (Cβ * C₀ + 1) * B := fun a b ha hb hab ↦ by
      calc |∫ t in a..b, (β t * w t - g t)|
          ≤ ∫ t in a..b, |β t * w t - g t| := intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ _ in a..b, ((Cβ * C₀ + 1) * B) :=
            intervalIntegral.integral_mono_on hab
              ((hrhs_cont.abs.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)
              intervalIntegrable_const fun t ht ↦ hrhs_pt t (Icc_subset_Icc ha.1 hb.2 ht)
        _ = ((Cβ * C₀ + 1) * B) * (b - a) := by
            simp [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ (Cβ * C₀ + 1) * B := by
            have : b - a ≤ 1 := by linarith [hb.2, ha.1]
            nlinarith [show 0 ≤ (Cβ * C₀ + 1) * B by positivity]
    have hint_abs : |∫ t in ξ..x, (β t * w t - g t)| ≤ (Cβ * C₀ + 1) * B := by
      rcases le_total ξ x with hle | hle
      · exact hint_bd ξ x hξ_mem hx hle
      · rw [intervalIntegral.integral_symm, abs_neg]; exact hint_bd x ξ hx hξ_mem hle
    have hξ_prod : |α ξ * derivWithin w s ξ| ≤ Cα * B := by
      rw [abs_mul, hξ_dw]
      have hgp_gm : |gp - gm| ≤ B := by
        dsimp [B]; calc |gp - gm| ≤ |gp| + |gm| := abs_sub _ _
          _ ≤ Cg + |gm| + |gp| := by linarith
      exact mul_le_mul (hα_ub ξ hξ_mem) hgp_gm (abs_nonneg _) hCα.le
    have hprod_x : |α x * derivWithin w s x| ≤ (Cα + Cβ * C₀ + 1) * B := by
      have h1 : |α x * derivWithin w s x| ≤
          |α ξ * derivWithin w s ξ| + |∫ t in ξ..x, (β t * w t - g t)| :=
        calc |α x * derivWithin w s x|
            = |(α x * derivWithin w s x - α ξ * derivWithin w s ξ) + α ξ * derivWithin w s ξ| := by
              ring_nf
          _ ≤ |α x * derivWithin w s x - α ξ * derivWithin w s ξ| + |α ξ * derivWithin w s ξ| :=
              abs_add_le _ _
          _ = |α ξ * derivWithin w s ξ| + |∫ t in ξ..x, (β t * w t - g t)| := by
              rw [hftc, add_comm]
      linarith [show (Cα + Cβ * C₀ + 1) * B = Cα * B + (Cβ * C₀ + 1) * B by ring]
    have hαx_pos : 0 < α x := lt_of_lt_of_le hαmin (hα_lb x hx)
    rw [abs_mul, abs_of_pos hαx_pos] at hprod_x
    have hdiv_le : |derivWithin w s x| ≤ ((Cα + Cβ * C₀ + 1) / αmin) * B := by
      calc |derivWithin w s x| = (α x * |derivWithin w s x|) / α x := by field_simp [hαx_pos.ne']
        _ ≤ ((Cα + Cβ * C₀ + 1) * B) / αmin :=
            div_le_div₀ (by positivity) hprod_x hαmin (hα_lb x hx)
        _ = ((Cα + Cβ * C₀ + 1) / αmin) * B := by ring
    exact le_trans hdiv_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le)
  exact ⟨hw_C₁, hw1_bound⟩

private lemma sum_half_pow_le_two (m : ℕ) :
    ∑ k ∈ Finset.range m, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have h : ∀ r : ℕ, ∑ k ∈ Finset.range r, ((1 : ℝ) / 2) ^ k = 2 - 2 * ((1 : ℝ) / 2) ^ r := by
    intro r; induction r with
    | zero => norm_num
    | succ r ihr => rw [Finset.sum_range_succ, ihr, pow_succ]; ring
  rw [h m]; linarith [show (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ m by positivity]

private lemma prop_aux_step {α β g w : ℝ → ℝ}
    {Cα γα Cβ γβ Cg γg αmin B C₁ γ : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hCg : 0 < Cg) (hγg : 0 < γg) (hC₁ : 0 < C₁) (hB : 0 < B)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hg : IsAnalyticBoundOnI g Cg γg) (hαmin : 0 < αmin)
    (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1))
    (hode_Icc : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin α (Icc (0 : ℝ) 1) x * derivWithin w (Icc (0 : ℝ) 1) x +
        α x * iteratedDerivWithin 2 w (Icc (0 : ℝ) 1) x = β x * w x - g x)
    (hCg_B : Cg ≤ B) (hγ1 : 1 ≤ γ)
    (hγα_le : 2 * γα ≤ γ) (hγβ_le : 2 * γβ ≤ γ) (hγg_le : γg ≤ γ)
    (hγ_step : (2 * Cα * γα + 2 * Cβ + 1 / C₁) / αmin ≤ γ) (n : ℕ)
    (ih : ∀ m < n + 2, supNormI (iteratedDerivWithin m w (Icc (0 : ℝ) 1)) ≤
      C₁ * B * γ ^ m * (m.factorial : ℝ)) :
    supNormI (iteratedDerivWithin (n + 2) w (Icc (0 : ℝ) 1)) ≤
      C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ) := by
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ1
  let s := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have h_eq_fn : EqOn (derivWithin (fun t ↦ α t * derivWithin w s t) s)
      (fun t ↦ β t * w t - g t) s := by
    intro x hx
    have ha := ((hα.contDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero
      x hx).hasDerivWithinAt
    have hw1' : HasDerivWithinAt (derivWithin w s) (iteratedDerivWithin 2 w s x) s x := by
      simpa [iteratedDerivWithin_one, iteratedDerivWithin_succ] using
        (hw.differentiableOn_iteratedDerivWithin (by simp : (1 : ℕ∞ω) < ⊤) hs x
          hx).hasDerivWithinAt
    rw [(ha.fun_mul hw1').derivWithin (hs x hx)]; exact hode_Icc x hx
  apply supNormI_le (by positivity)
  intro x hx
  have h_lhs : iteratedDerivWithin (n + 1) (α * derivWithin w s) s x =
      α x * iteratedDerivWithin (n + 2) w s x +
        ∑ k ∈ Finset.Icc 1 (n + 1),
          ((n + 1).choose k : ℝ) * iteratedDerivWithin k α s x *
            iteratedDerivWithin (n + 2 - k) w s x := by
    rw [iteratedDerivWithin_mul hx hs ((hα.contDiffOn x hx).of_le (by simp))
        (((hw.derivWithin hs (by simp : ((n + 1 : ℕ) : ℕ∞ω) + 1 ≤ ⊤)) x hx).of_le (by simp)),
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDerivWithin_zero,
      Nat.sub_zero, ← iteratedDerivWithin_succ']
    rw [add_comm]; congr 1
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico]
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Ico.mpr
        ⟨Nat.le_add_left 1 k, Nat.add_lt_add_right (Finset.mem_Ico.mp hk).2 1⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun b hb ↦ by
        rcases Finset.mem_Ico.mp hb with ⟨hb1, hb2⟩
        exact ⟨b - 1, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩)
      fun k hk ↦ ?_
    have hk2 : k < n + 1 := (Finset.mem_Ico.mp hk).2
    have hsub : n + 1 - (k + 1) + 1 = n + 2 - (k + 1) := by omega
    rw [hsub]
  have h_rhs : iteratedDerivWithin (n + 1) (α * derivWithin w s) s x =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDerivWithin k β s x * iteratedDerivWithin (n - k) w s x) -
        iteratedDerivWithin n g s x := by
    have h1 : iteratedDerivWithin (n + 1) (α * derivWithin w s) s x =
        iteratedDerivWithin n (derivWithin (fun t ↦ α t * derivWithin w s t) s) s x := by
      rw [iteratedDerivWithin_succ']; rfl
    have hβ_n : ContDiffWithinAt ℝ n β s x := (hβ.contDiffOn x hx).of_le (by simp)
    have hw_n : ContDiffWithinAt ℝ n w s x := (hw x hx).of_le (by simp)
    have hg_n : ContDiffWithinAt ℝ n g s x := (hg.contDiffOn x hx).of_le (by simp)
    have hsub : iteratedDerivWithin n (fun t ↦ β t * w t - g t) s x =
        iteratedDerivWithin n (β * w) s x - iteratedDerivWithin n g s x :=
      iteratedDerivWithin_sub hx hs (hβ_n.mul hw_n) hg_n
    rw [h1, iteratedDerivWithin_congr h_eq_fn hx, hsub, iteratedDerivWithin_mul hx hs hβ_n hw_n]
  have h_solve : α x * iteratedDerivWithin (n + 2) w s x =
      -(∑ k ∈ Finset.Icc 1 (n + 1),
        ((n + 1).choose k : ℝ) * iteratedDerivWithin k α s x *
          iteratedDerivWithin (n + 2 - k) w s x) +
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDerivWithin k β s x *
            iteratedDerivWithin (n - k) w s x) -
        iteratedDerivWithin n g s x := by linarith
  have h1g : 1 ≤ γ ^ 2 / γ := (le_div_iff₀ hγ_pos).mpr (by nlinarith)
  have hsum1 : |∑ k ∈ Finset.Icc 1 (n + 1),
      ((n + 1).choose k : ℝ) * iteratedDerivWithin k α s x *
        iteratedDerivWithin (n + 2 - k) w s x| ≤
      (2 * Cα * γα / γ) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
    calc |∑ k ∈ Finset.Icc 1 (n + 1), _|
        ≤ ∑ k ∈ Finset.Icc 1 (n + 1),
            |((n + 1).choose k : ℝ) * iteratedDerivWithin k α s x *
              iteratedDerivWithin (n + 2 - k) w s x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (n + 1),
            (Cα * (γα / γ) ^ k) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hαk : |iteratedDerivWithin k α s x| ≤ Cα * γα ^ k * (k.factorial : ℝ) :=
            le_trans
              (abs_le_supNormI (hα.contDiffOn.continuousOn_iteratedDerivWithin (by simp) hs) hx)
              (supNormI_iteratedDerivWithin_le_of_analytic hCα.le hγα.le hα k)
          have hwm : |iteratedDerivWithin (n + 2 - k) w s x| ≤
              C₁ * B * γ ^ (n + 2 - k) * ((n + 2 - k).factorial : ℝ) :=
            le_trans (abs_le_supNormI (hw.continuousOn_iteratedDerivWithin (by simp) hs) hx)
              (ih (n + 2 - k) (by omega))
          have hchoose : ((n + 1).choose k : ℝ) * (k.factorial : ℝ) *
              ((n + 2 - k).factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
            have hfac_step : ((n + 2 - k).factorial : ℝ) =
                ((n + 2 - k : ℕ) : ℝ) * ((n + 1 - k).factorial : ℝ) := by
              rw [show n + 2 - k = (n + 1 - k) + 1 by omega, Nat.factorial_succ]; push_cast; ring
            have hle_n2 : ((n + 2 - k : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
              exact_mod_cast (show n + 2 - k ≤ n + 2 by omega)
            have hc_real : ((n + 1).choose k : ℝ) * (k.factorial : ℝ) *
                ((n + 1 - k).factorial : ℝ) = ((n + 1).factorial : ℝ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk2
            calc ((n + 1).choose k : ℝ) * (k.factorial : ℝ) * ((n + 2 - k).factorial : ℝ)
                = (((n + 1).choose k : ℝ) * (k.factorial : ℝ) *
                    ((n + 1 - k).factorial : ℝ)) * ((n + 2 - k : ℕ) : ℝ) := by rw [hfac_step]; ring
              _ = ((n + 1).factorial : ℝ) * ((n + 2 - k : ℕ) : ℝ) := by rw [hc_real]
              _ ≤ ((n + 1).factorial : ℝ) * ((n + 2 : ℕ) : ℝ) := by gcongr
              _ = ((n + 2).factorial : ℝ) := by rw [Nat.factorial_succ (n + 1)]; push_cast; ring
          have hγ_split : γα ^ k * γ ^ (n + 2 - k) = (γα / γ) ^ k * γ ^ (n + 2) := by
            have hpow : γ ^ (n + 2) = γ ^ k * γ ^ (n + 2 - k) := by rw [← pow_add]; congr 1; omega
            rw [div_pow, hpow]; field_simp [hγ_pos.ne']
          calc ((n + 1).choose k : ℝ) * |iteratedDerivWithin k α s x| *
                  |iteratedDerivWithin (n + 2 - k) w s x|
              ≤ ((n + 1).choose k : ℝ) * (Cα * γα ^ k * (k.factorial : ℝ)) *
                  (C₁ * B * γ ^ (n + 2 - k) * ((n + 2 - k).factorial : ℝ)) := by gcongr
            _ = Cα * (γα ^ k * γ ^ (n + 2 - k)) * (C₁ * B) *
                  (((n + 1).choose k : ℝ) * (k.factorial : ℝ) * ((n + 2 - k).factorial : ℝ)) := by
                  ring
            _ ≤ Cα * ((γα / γ) ^ k * γ ^ (n + 2)) * (C₁ * B) * ((n + 2).factorial : ℝ) := by
                  rw [hγ_split]; gcongr
            _ = (Cα * (γα / γ) ^ k) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by ring
      _ = (Cα * ∑ k ∈ Finset.Icc 1 (n + 1), (γα / γ) ^ k) *
            (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
          rw [← Finset.sum_mul, Finset.mul_sum]
      _ ≤ (2 * Cα * γα / γ) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
          have hsum_geom : ∑ k ∈ Finset.Icc 1 (n + 1), (γα / γ) ^ k ≤ 2 * (γα / γ) := by
            rw [← Finset.Ico_add_one_right_eq_Icc]
            have hshift : ∑ k ∈ Finset.Ico 1 (n + 1 + 1), (γα / γ) ^ k =
                (γα / γ) * ∑ k ∈ Finset.range (n + 1), (γα / γ) ^ k := by
              rw [Finset.mul_sum, Finset.range_eq_Ico]
              refine Finset.sum_bij (fun k _ ↦ k - 1)
                (fun k hk ↦ Finset.mem_Ico.mpr
                  ⟨Nat.zero_le _, by have := (Finset.mem_Ico.mp hk).2; omega⟩)
                (fun a ha b hb h ↦ by
                  have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
                (fun b hb ↦ ⟨b + 1, Finset.mem_Ico.mpr
                  ⟨by omega, by have := (Finset.mem_Ico.mp hb).2; omega⟩, by omega⟩)
                fun k hk ↦ by
                  conv_lhs => rw [← Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1, pow_succ']
            rw [hshift]
            have hhalf_le : γα / γ ≤ 1 / 2 := (div_le_div_iff₀ hγ_pos zero_lt_two).mpr (by linarith)
            have hle_half : ∑ k ∈ Finset.range (n + 1), (γα / γ) ^ k ≤
                ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ k :=
              Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (by positivity) hhalf_le k
            nlinarith [sum_half_pow_le_two (n + 1), show 0 ≤ γα / γ by positivity]
          have hmul : Cα * ∑ k ∈ Finset.Icc 1 (n + 1), (γα / γ) ^ k ≤ 2 * Cα * γα / γ :=
            (mul_le_mul_of_nonneg_left hsum_geom hCα.le).trans_eq (by ring)
          exact mul_le_mul_of_nonneg_right hmul (by positivity)
  have hsum2 : |∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * iteratedDerivWithin k β s x * iteratedDerivWithin (n - k) w s x| ≤
      (2 * Cβ / γ) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
    calc |∑ k ∈ Finset.range (n + 1), _|
        ≤ ∑ k ∈ Finset.range (n + 1),
            |(n.choose k : ℝ) * iteratedDerivWithin k β s x *
              iteratedDerivWithin (n - k) w s x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            (Cβ / γ * ((1 : ℝ) / 2) ^ k) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hβk : |iteratedDerivWithin k β s x| ≤ Cβ * γβ ^ k * (k.factorial : ℝ) :=
            le_trans
              (abs_le_supNormI (hβ.contDiffOn.continuousOn_iteratedDerivWithin (by simp) hs) hx)
              (supNormI_iteratedDerivWithin_le_of_analytic hCβ.le hγβ.le hβ k)
          have hwm : |iteratedDerivWithin (n - k) w s x| ≤
              C₁ * B * γ ^ (n - k) * ((n - k).factorial : ℝ) :=
            le_trans (abs_le_supNormI (hw.continuousOn_iteratedDerivWithin (by simp) hs) hx)
              (ih (n - k) (by omega))
          have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≤
              ((n + 2).factorial : ℝ) := by
            have hc : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
                (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
            rw [hc]; exact_mod_cast Nat.factorial_le (by omega)
          have hhalf_le : γβ / γ ≤ 1 / 2 := (div_le_div_iff₀ hγ_pos zero_lt_two).mpr (by linarith)
          have hγ_split : γβ ^ k * γ ^ (n - k) ≤
              (1 / γ) * ((1 : ℝ) / 2) ^ k * γ ^ (n + 2) := by
            have hpow : γ ^ (n + 2) = γ ^ k * γ ^ 2 * γ ^ (n - k) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have h1 : γβ ^ k ≤ ((1 : ℝ) / 2) ^ k * γ ^ k := by
              have := pow_le_pow_left₀ (by positivity) hhalf_le k
              rw [div_pow, div_le_iff₀ (pow_pos hγ_pos k)] at this; exact this
            have h_inv : γ ^ k * γ ^ (n - k) ≤ (1 / γ) * γ ^ (n + 2) := by
              rw [hpow]
              calc γ ^ k * γ ^ (n - k) = 1 * (γ ^ k * γ ^ (n - k)) := (one_mul _).symm
                _ ≤ (γ ^ 2 / γ) * (γ ^ k * γ ^ (n - k)) :=
                    mul_le_mul_of_nonneg_right h1g (by positivity)
                _ = (1 / γ) * (γ ^ k * γ ^ 2 * γ ^ (n - k)) := by ring
            calc γβ ^ k * γ ^ (n - k) ≤ (((1 : ℝ) / 2) ^ k * γ ^ k) * γ ^ (n - k) := by gcongr
              _ = ((1 : ℝ) / 2) ^ k * (γ ^ k * γ ^ (n - k)) := by ring
              _ ≤ ((1 : ℝ) / 2) ^ k * ((1 / γ) * γ ^ (n + 2)) := by gcongr
              _ = (1 / γ) * ((1 : ℝ) / 2) ^ k * γ ^ (n + 2) := by ring
          calc (n.choose k : ℝ) * |iteratedDerivWithin k β s x| *
                  |iteratedDerivWithin (n - k) w s x|
              ≤ (n.choose k : ℝ) * (Cβ * γβ ^ k * (k.factorial : ℝ)) *
                  (C₁ * B * γ ^ (n - k) * ((n - k).factorial : ℝ)) := by gcongr
            _ = Cβ * (γβ ^ k * γ ^ (n - k)) * (C₁ * B) *
                  ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by ring
            _ ≤ Cβ * ((1 / γ) * ((1 : ℝ) / 2) ^ k * γ ^ (n + 2)) * (C₁ * B) *
                  ((n + 2).factorial : ℝ) := by gcongr
            _ = (Cβ / γ * ((1 : ℝ) / 2) ^ k) *
                  (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by ring
      _ = (Cβ / γ * ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ k) *
            (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
          rw [← Finset.sum_mul, Finset.mul_sum]
      _ ≤ (2 * Cβ / γ) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
          have hmul : Cβ / γ * ∑ k ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ k ≤ 2 * Cβ / γ :=
            (mul_le_mul_of_nonneg_left (sum_half_pow_le_two (n + 1)) (by positivity)).trans_eq
              (by ring)
          exact mul_le_mul_of_nonneg_right hmul (by positivity)
  have hg_term : |iteratedDerivWithin n g s x| ≤
      ((1 / C₁) / γ) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
    have hgn := le_trans
      (abs_le_supNormI (hg.contDiffOn.continuousOn_iteratedDerivWithin (by simp) hs) hx)
      (supNormI_iteratedDerivWithin_le_of_analytic hCg.le hγg.le hg n)
    have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hγn : γg ^ n ≤ (1 / γ) * γ ^ (n + 2) := by
      calc γg ^ n ≤ γ ^ n := pow_le_pow_left₀ hγg.le hγg_le n
        _ = γ ^ n * 1 := (mul_one _).symm
        _ ≤ γ ^ n * (γ ^ 2 / γ) := mul_le_mul_of_nonneg_left h1g (pow_nonneg hγ_pos.le n)
        _ = (1 / γ) * γ ^ (n + 2) := by rw [pow_add]; ring
    calc |iteratedDerivWithin n g s x| ≤ Cg * γg ^ n * (n.factorial : ℝ) := hgn
      _ ≤ B * ((1 / γ) * γ ^ (n + 2)) * ((n + 2).factorial : ℝ) := by gcongr
      _ = ((1 / C₁) / γ) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
          field_simp [hC₁.ne', hγ_pos.ne']
  have h_prod_bound : |α x * iteratedDerivWithin (n + 2) w s x| ≤
      ((2 * Cα * γα + 2 * Cβ + 1 / C₁) / γ) *
        (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by
    set S₁ := ∑ k ∈ Finset.Icc 1 (n + 1),
      ((n + 1).choose k : ℝ) * iteratedDerivWithin k α s x * iteratedDerivWithin (n + 2 - k) w s x
    set S₂ := ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * iteratedDerivWithin k β s x * iteratedDerivWithin (n - k) w s x
    set G := iteratedDerivWithin n g s x
    have htri : |α x * iteratedDerivWithin (n + 2) w s x| ≤ |S₁| + |S₂| + |G| := by
      rw [h_solve]
      calc |-S₁ + S₂ - G| ≤ |-S₁ + S₂| + |G| := abs_sub _ _
        _ ≤ (|-S₁| + |S₂|) + |G| := add_le_add (abs_add_le _ _) le_rfl
        _ = |S₁| + |S₂| + |G| := by rw [abs_neg]
    linarith [show ((2 * Cα * γα + 2 * Cβ + 1 / C₁) / γ) *
        (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) =
        (2 * Cα * γα / γ) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) +
        (2 * Cβ / γ) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) +
        ((1 / C₁) / γ) * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) by ring]
  have hαx_pos : 0 < α x := lt_of_lt_of_le hαmin (hα_lb x hx)
  rw [abs_mul, abs_of_pos hαx_pos] at h_prod_bound
  have hstep_le : (2 * Cα * γα + 2 * Cβ + 1 / C₁) / (αmin * γ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc 2 * Cα * γα + 2 * Cβ + 1 / C₁
        = αmin * ((2 * Cα * γα + 2 * Cβ + 1 / C₁) / αmin) := by field_simp [hαmin.ne']
      _ ≤ αmin * γ := mul_le_mul_of_nonneg_left hγ_step hαmin.le
  calc |iteratedDerivWithin (n + 2) w s x|
      = (α x * |iteratedDerivWithin (n + 2) w s x|) / α x := by field_simp [hαx_pos.ne']
    _ ≤ (((2 * Cα * γα + 2 * Cβ + 1 / C₁) / γ) *
          (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ))) / αmin :=
        div_le_div₀ (by positivity) h_prod_bound hαmin (hα_lb x hx)
    _ = ((2 * Cα * γα + 2 * Cβ + 1 / C₁) / (αmin * γ)) *
          (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) := by ring
    _ ≤ 1 * (C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hstep_le (by positivity)
    _ = C₁ * B * γ ^ (n + 2) * ((n + 2).factorial : ℝ) := one_mul _

/-- Uniform Proposition 1 (`\label{prop:aux}`): constants $C, \gamma$ depending only on $\alpha,
$\beta, \gamma_g$, independent of the right-hand side $g$, its scale $C_g > 0$, boundary values
$g^-, g^+$, and solution $w$. -/
theorem prop_aux_uniform {α β : ℝ → ℝ} {Cα γα Cβ γβ γg αmin : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ) (hγg : 0 < γg)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x) :
    ∃ C γ : ℝ, 0 < C ∧ 1 ≤ γ ∧
      ∀ (g : ℝ → ℝ) (Cg gm gp : ℝ) (w : ℝ → ℝ),
        0 < Cg →
        IsAnalyticBoundOnI g Cg γg →
        ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
        (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) →
        w 0 = gm → w 1 = gp →
        ∀ n : ℕ,
          supNormI (iteratedDeriv n w) ≤ C * (Cg + |gm| + |gp|) * γ ^ n * (n.factorial : ℝ) := by
  let C₀ : ℝ := (1 + Cα + Cβ) / αmin + 1
  let C₁ : ℝ := max C₀ ((Cα + Cβ * C₀ + 1) / αmin)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 < C₁ := lt_of_lt_of_le hC₀ (le_max_left _ _)
  let γ : ℝ :=
    max 1 (max (2 * γα) (max (2 * γβ) (max γg ((2 * Cα * γα + 2 * Cβ + 1 / C₁) / αmin))))
  have hγ1 : 1 ≤ γ := le_max_left _ _
  have hγα_le : 2 * γα ≤ γ := (le_max_left _ _).trans (le_max_right _ _)
  have hγβ_le : 2 * γβ ≤ γ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hγg_le : γg ≤ γ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hγ_step : (2 * Cα * γα + 2 * Cβ + 1 / C₁) / αmin ≤ γ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨C₁, γ, hC₁, hγ1, fun g Cg gm gp w hCg hg hw hode hw0 hw1 n ↦ ?_⟩
  let s := Icc (0 : ℝ) 1
  let B : ℝ := Cg + |gm| + |gp|
  have hB : 0 < B := by dsimp [B]; positivity
  have hCg_B : Cg ≤ B := by dsimp [B]; linarith [abs_nonneg gm, abs_nonneg gp]
  have h01 := prop_aux_zero_one_bound hCα hγα hCβ hγβ hCg hγg hα hβ hg hαmin hα_lb hβ_lb
    hw hode hw0 hw1
  have hode_Icc := sturmLiouville_ode_Icc hα.contDiffOn hβ.contDiffOn hg.contDiffOn hw hode
  refine le_trans (supNormI_iteratedDeriv_le_within hw n) ?_
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simpa using h01.1
    · calc supNormI (iteratedDerivWithin 1 w s) ≤ C₁ * B * 1 := h01.2
        _ = C₁ * B * 1 ^ 1 * ((1 : ℕ).factorial : ℝ) := by ring
        _ ≤ C₁ * B * γ ^ 1 * ((1 : ℕ).factorial : ℝ) := by gcongr
    · exact prop_aux_step hCα hγα hCβ hγβ hCg hγg hC₁ hB hα hβ hg hαmin hα_lb hw hode_Icc
        hCg_B hγ1 hγα_le hγβ_le hγg_le hγ_step k ih

/-- Proposition 1 (`\label{prop:aux}`): uniform real-analytic derivative estimates for any smooth
solution $w$ of the second-order Sturm-Liouville BVP $-(\alpha w')' + \beta w = g$ on $(0, 1)$
with $w(0) = g^-, w(1) = g^+$, with constants $C, \gamma$ independent of $C_g, g^-, g^+, w$. -/
theorem prop_aux {α β g : ℝ → ℝ} {Cα γα Cβ γβ Cg γg αmin : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hCg : 0 < Cg) (hγg : 0 < γg)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hg : IsAnalyticBoundOnI g Cg γg)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x) :
    ∃ C γ : ℝ, 0 < C ∧ 1 ≤ γ ∧
      ∀ (gm gp : ℝ) (w : ℝ → ℝ),
        ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
        (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) →
        w 0 = gm → w 1 = gp →
        ∀ n : ℕ,
          supNormI (iteratedDeriv n w) ≤ C * (Cg + |gm| + |gp|) * γ ^ n * (n.factorial : ℝ) := by
  obtain ⟨C, γ, hC, hγ, hbound⟩ :=
    prop_aux_uniform hCα hγα hCβ hγβ hγg hα hβ hαmin hα_lb hβ_lb
  exact ⟨C, γ, hC, hγ, fun gm gp w hw hode hw0 hw1 n ↦ hbound g Cg gm gp w hCg hg hw hode hw0 hw1 n⟩

end

end Papers.arxiv_2311_06849
