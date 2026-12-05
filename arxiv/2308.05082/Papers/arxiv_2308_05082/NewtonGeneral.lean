module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Quadratic Convergence of Newton's Method on Convex Domains

This module establishes the abstract normed-space Newton convergence theory underlying Section 3
(`GaugeFreedom.tex`) and Appendix C (`Appendix.tex` `\label{sec:ProofConvergence7Stencil}`) on
canonical `newtonStep` and `newtonIter`: the Hahn–Banach second-order Taylor
remainder bound, single-step quadratic bound, full inductive quadratic convergence with closed-ball
containment, and a sharpness counterexample showing that the first iterate can escape a thin convex
neighborhood without ball containment.

## Main declarations

* `Papers.arxiv_2308_05082.newton_taylor_remainder_bound`: sharp second-order remainder bound
  with constant `θ / 2`.
* `Papers.arxiv_2308_05082.newton_step_quadratic_bound`: single-step quadratic error estimate
  for `newtonStep`.
* `Papers.arxiv_2308_05082.newton_quadratic_convergence`,
  `Papers.arxiv_2308_05082.newton_quadratic_convergence_of_pos`: inductive quadratic
  convergence of `newtonIter` under `Metric.closedBall u^* ‖u₀ - u^*‖ ⊆ O`.
* `Papers.arxiv_2308_05082.exists_thin_convex_nbhd_newton_escapes`: sharpness counterexample
  for the ball-containment condition.

## Source correspondence

* `GaugeFreedom.tex` and
  `Appendix.tex`.

## Formalization Notes

* `prop:SolveDELNewton` and `prop:SolveDELNewtonU` require `Metric.closedBall u^* ‖u₀ - u^*‖ ⊆ O`
  so iterates stay inside the convex neighborhood `O`; see
  `exists_thin_convex_nbhd_newton_escapes`.
-/


@[expose] public section

open Filter Metric PaperLib.Optimization Set Topology

namespace Papers.arxiv_2308_05082

section GeneralNewton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Sharp second-order Taylor remainder bound on a convex set `O`: if `f` is Fréchet differentiable
on `O` and `fderiv ℝ f` is `θ`-Lipschitz on `O`, then for all `u, uStar ∈ O`,
`‖fderiv ℝ f u (u - uStar) - (f u - f uStar)‖ ≤ (θ / 2) * ‖u - uStar‖ ^ 2`. -/
theorem newton_taylor_remainder_bound
    {f : E → F} {O : Set E} {θ : NNReal} {u uStar : E}
    (hO : Convex ℝ O) (hu : u ∈ O) (huStar : uStar ∈ O)
    (hf : ∀ x ∈ O, DifferentiableAt ℝ f x)
    (hp : LipschitzOnWith θ (fderiv ℝ f) O) :
    ‖fderiv ℝ f u (u - uStar) - (f u - f uStar)‖ ≤ ((θ : ℝ) / 2) * ‖u - uStar‖ ^ 2 := by
  let p : E → (E →L[ℝ] F) := fderiv ℝ f
  set y : F := p u (u - uStar) - (f u - f uStar)
  obtain ⟨φ, hφ_norm, hφ_eval⟩ := exists_dual_vector'' ℝ y
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, u + t • (uStar - u) ∈ O := by
    intro t ht
    have hcomb : u + t • (uStar - u) = (1 - t) • u + t • uStar := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hcomb]
    exact hO hu huStar (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let γ : ℝ → E := fun t ↦ u + t • (uStar - u)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (uStar - u) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s • (uStar - u)) ((1 : ℝ) • (uStar - u)) t :=
      (hasDerivAt_id t).smul_const (uStar - u)
    simpa [γ, one_smul] using h1.const_add u
  let g : ℝ → ℝ := fun t ↦ φ (f (γ t) - f u - t • p u (uStar - u))
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (φ ((p (γ t) - p u) (uStar - u))) t := by
    intro t ht
    have hfγ : HasDerivAt (fun s ↦ f (γ s)) (p (γ t) (uStar - u)) t :=
      ((hf (γ t) (hseg t ht)).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
    have hsub : HasDerivAt (fun s ↦ f (γ s) - f u) (p (γ t) (uStar - u)) t :=
      hfγ.sub_const (f u)
    have hlin : HasDerivAt (fun s : ℝ ↦ s • p u (uStar - u)) ((1 : ℝ) • p u (uStar - u)) t :=
      (hasDerivAt_id t).smul_const (p u (uStar - u))
    have hinner : HasDerivAt (fun s ↦ f (γ s) - f u - s • p u (uStar - u))
        ((p (γ t) - p u) (uStar - u)) t := by
      convert hsub.sub hlin using 1
      simp only [one_smul, sub_apply]
    exact φ.hasFDerivAt.comp_hasDerivAt t hinner
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1,
      |φ ((p (γ t) - p u) (uStar - u))| ≤ (θ : ℝ) * t * ‖u - uStar‖ ^ 2 := by
    intro t ht
    have hlip : ‖p (γ t) - p u‖ ≤ (θ : ℝ) * ‖γ t - u‖ := by
      simpa [dist_eq_norm, p] using hp.dist_le_mul (γ t) (hseg t ht) u hu
    have hγsub : ‖γ t - u‖ = t * ‖u - uStar‖ := by
      have : γ t - u = t • (uStar - u) := by simp [γ]
      rw [this, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev]
    have h1 : |φ ((p (γ t) - p u) (uStar - u))| ≤ ‖φ‖ * ‖(p (γ t) - p u) (uStar - u)‖ := by
      simpa [Real.norm_eq_abs] using φ.le_opNorm ((p (γ t) - p u) (uStar - u))
    have h2 : ‖(p (γ t) - p u) (uStar - u)‖ ≤ ‖p (γ t) - p u‖ * ‖uStar - u‖ :=
      (p (γ t) - p u).le_opNorm (uStar - u)
    calc |φ ((p (γ t) - p u) (uStar - u))|
        ≤ ‖φ‖ * ‖(p (γ t) - p u) (uStar - u)‖ := h1
      _ ≤ 1 * ‖(p (γ t) - p u) (uStar - u)‖ := by gcongr
      _ = ‖(p (γ t) - p u) (uStar - u)‖ := one_mul _
      _ ≤ ‖p (γ t) - p u‖ * ‖uStar - u‖ := h2
      _ ≤ ((θ : ℝ) * ‖γ t - u‖) * ‖uStar - u‖ := by gcongr
      _ = (θ : ℝ) * t * ‖u - uStar‖ ^ 2 := by
        rw [hγsub, norm_sub_rev]
        ring
  let h : ℝ → ℝ := fun t ↦ ((θ : ℝ) / 2) * ‖u - uStar‖ ^ 2 * t ^ 2
  have hh_deriv : ∀ t : ℝ, HasDerivAt h ((θ : ℝ) * t * ‖u - uStar‖ ^ 2) t := by
    intro t
    have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    have hm : HasDerivAt h (((θ : ℝ) / 2) * ‖u - uStar‖ ^ 2 * (2 * t ^ (2 - 1))) t :=
      hp2.const_mul (((θ : ℝ) / 2) * ‖u - uStar‖ ^ 2)
    convert hm using 1
    ring
  have hmono : MonotoneOn (fun t ↦ h t - g t) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · intro t ht
      exact ((hh_deriv t).continuousAt.sub (hg_deriv t ht).continuousAt).continuousWithinAt
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      exact ((hh_deriv t).sub (hg_deriv t ht')).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have hderiv : HasDerivAt (fun s ↦ h s - g s)
          ((θ : ℝ) * t * ‖u - uStar‖ ^ 2 - φ ((p (γ t) - p u) (uStar - u))) t :=
        (hh_deriv t).sub (hg_deriv t ht')
      rw [hderiv.deriv]
      have hb := (abs_le.mp (hg_bound t ht')).2
      linarith
  have h01 : h 0 - g 0 ≤ h 1 - g 1 :=
    hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hg0 : g 0 = 0 := by simp [g, γ]
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : h 1 = ((θ : ℝ) / 2) * ‖u - uStar‖ ^ 2 := by simp [h]
  have hg1 : g 1 = φ y := by
    have hγ1 : γ 1 = uStar := by simp [γ]
    have hy : f uStar - f u - (1 : ℝ) • p u (uStar - u) = y := by
      simp only [y, one_smul]
      rw [show uStar - u = -(u - uStar) by abel, map_neg]
      abel
    rw [show g 1 = φ (f (γ 1) - f u - (1 : ℝ) • p u (uStar - u)) from rfl, hγ1, hy]
  rw [hh0, hg0, hh1, hg1] at h01
  have hφ_real : φ y = ‖y‖ := by simpa using hφ_eval
  rw [← hφ_real]
  linarith

/-- Single-step quadratic bound for Newton's method: if `f uStar = 0`, `f` is Fréchet
differentiable on a convex set `O` with invertible derivative at `u`, `fderiv ℝ f` is `θ`-Lipschitz
on `O`, `x ↦ (fderiv ℝ f x).inverse` is `θbar`-Lipschitz on `O`, and
`θbar * ‖u - uStar‖ ≤ ‖(fderiv ℝ f uStar).inverse‖`, then
`‖newtonStep f u - uStar‖ ≤ ‖(fderiv ℝ f uStar).inverse‖ * θ * ‖u - uStar‖ ^ 2`. -/
theorem newton_step_quadratic_bound
    {f : E → F} {O : Set E} {θ θbar : NNReal} {u uStar : E}
    (hO : Convex ℝ O) (hu : u ∈ O) (huStar : uStar ∈ O)
    (hf0 : f uStar = 0)
    (hf : ∀ x ∈ O, DifferentiableAt ℝ f x)
    (hinv : (fderiv ℝ f u).IsInvertible)
    (hp : LipschitzOnWith θ (fderiv ℝ f) O)
    (hpinv : LipschitzOnWith θbar (fun x ↦ (fderiv ℝ f x).inverse) O)
    (hstep : (θbar : ℝ) * ‖u - uStar‖ ≤ ‖(fderiv ℝ f uStar).inverse‖) :
    ‖newtonStep f u - uStar‖ ≤
      ‖(fderiv ℝ f uStar).inverse‖ * (θ : ℝ) * ‖u - uStar‖ ^ 2 := by
  set ρStar : ℝ := ‖(fderiv ℝ f uStar).inverse‖
  have hinv_bound : ‖(fderiv ℝ f u).inverse‖ ≤ 2 * ρStar := by
    have hlip : ‖(fderiv ℝ f u).inverse - (fderiv ℝ f uStar).inverse‖ ≤
        (θbar : ℝ) * ‖u - uStar‖ := by
      simpa [dist_eq_norm] using hpinv.dist_le_mul u hu uStar huStar
    calc ‖(fderiv ℝ f u).inverse‖
        = ‖((fderiv ℝ f u).inverse - (fderiv ℝ f uStar).inverse) +
            (fderiv ℝ f uStar).inverse‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖(fderiv ℝ f u).inverse - (fderiv ℝ f uStar).inverse‖ +
            ‖(fderiv ℝ f uStar).inverse‖ := norm_add_le _ _
      _ ≤ (θbar : ℝ) * ‖u - uStar‖ + ρStar := by gcongr
      _ ≤ ρStar + ρStar := by linarith
      _ = 2 * ρStar := by ring
  have hid : (fderiv ℝ f u).inverse (fderiv ℝ f u (u - uStar)) = u - uStar :=
    hinv.inverse_apply_eq.mpr rfl
  have hrew : newtonStep f u - uStar =
      (fderiv ℝ f u).inverse (fderiv ℝ f u (u - uStar) - (f u - f uStar)) := by
    rw [newtonStep_def, hf0, sub_zero, map_sub, hid]
    abel
  have hrem := newton_taylor_remainder_bound hO hu huStar hf hp
  have hρ_nonneg : 0 ≤ ρStar := norm_nonneg _
  calc ‖newtonStep f u - uStar‖
      = ‖(fderiv ℝ f u).inverse (fderiv ℝ f u (u - uStar) - (f u - f uStar))‖ := by rw [hrew]
    _ ≤ ‖(fderiv ℝ f u).inverse‖ * ‖fderiv ℝ f u (u - uStar) - (f u - f uStar)‖ :=
      (fderiv ℝ f u).inverse.le_opNorm _
    _ ≤ (2 * ρStar) * (((θ : ℝ) / 2) * ‖u - uStar‖ ^ 2) :=
      mul_le_mul hinv_bound hrem (norm_nonneg _) (by positivity)
    _ = ρStar * (θ : ℝ) * ‖u - uStar‖ ^ 2 := by ring

/-- Full inductive quadratic convergence of Newton's method (`newtonIter`) on a convex set
`O` containing the closed ball `Metric.closedBall uStar ‖u₀ - uStar‖`. Under the multiplicative
step conditions `θbar * ‖u₀ - uStar‖ ≤ ρ^*` and `2 * θ * ρ^* * ‖u₀ - uStar‖ ≤ 1`, every iterate
remains in `Metric.closedBall uStar ‖u₀ - uStar‖ ⊆ O`, shrinks by at least a factor `1 / 2` at
each step, satisfies the quadratic estimate
`‖u^{(n+1)} - u^*‖ ≤ ρ^* * θ * ‖u^{(n)} - u^*‖^2`, and converges to `u^*`. -/
theorem newton_quadratic_convergence
    {f : E → F} {O : Set E} {θ θbar : NNReal} {u₀ uStar : E}
    (hO : Convex ℝ O)
    (hball : closedBall uStar ‖u₀ - uStar‖ ⊆ O)
    (hf0 : f uStar = 0)
    (hf : ∀ x ∈ O, DifferentiableAt ℝ f x)
    (hinv : ∀ x ∈ O, (fderiv ℝ f x).IsInvertible)
    (hp : LipschitzOnWith θ (fderiv ℝ f) O)
    (hpinv : LipschitzOnWith θbar (fun x ↦ (fderiv ℝ f x).inverse) O)
    (hcond1 : (θbar : ℝ) * ‖u₀ - uStar‖ ≤ ‖(fderiv ℝ f uStar).inverse‖)
    (hcond2 : 2 * (θ : ℝ) * ‖(fderiv ℝ f uStar).inverse‖ * ‖u₀ - uStar‖ ≤ 1) :
    (∀ n, newtonIter f u₀ n ∈ O ∧
      ‖newtonIter f u₀ n - uStar‖ ≤ (1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖ ∧
      ‖newtonIter f u₀ (n + 1) - uStar‖ ≤
        ‖(fderiv ℝ f uStar).inverse‖ * (θ : ℝ) * ‖newtonIter f u₀ n - uStar‖ ^ 2) ∧
    Tendsto (newtonIter f u₀) atTop (𝓝 uStar) := by
  set ρStar : ℝ := ‖(fderiv ℝ f uStar).inverse‖
  have huStar : uStar ∈ O := hball (mem_closedBall_self (norm_nonneg _))
  have hmain : ∀ n,
      newtonIter f u₀ n ∈ O ∧
      ‖newtonIter f u₀ n - uStar‖ ≤ (1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖ := by
    intro n
    induction n with
    | zero =>
      refine ⟨hball ?_, by simp⟩
      simp [mem_closedBall, dist_eq_norm]
    | succ k ih =>
      obtain ⟨hkO, hk_le⟩ := ih
      have hhalf_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hk_le0 : ‖newtonIter f u₀ k - uStar‖ ≤ ‖u₀ - uStar‖ := by
        calc ‖newtonIter f u₀ k - uStar‖
            ≤ (1 / 2 : ℝ) ^ k * ‖u₀ - uStar‖ := hk_le
          _ ≤ 1 * ‖u₀ - uStar‖ := by gcongr
          _ = ‖u₀ - uStar‖ := one_mul _
      have hstep_k : (θbar : ℝ) * ‖newtonIter f u₀ k - uStar‖ ≤ ρStar := by
        calc (θbar : ℝ) * ‖newtonIter f u₀ k - uStar‖
            ≤ (θbar : ℝ) * ‖u₀ - uStar‖ := by gcongr
          _ ≤ ρStar := hcond1
      have hq := newton_step_quadratic_bound hO hkO huStar hf0 hf (hinv _ hkO) hp hpinv hstep_k
      have hmul_le : ρStar * (θ : ℝ) * ‖newtonIter f u₀ k - uStar‖ ≤ 1 / 2 := by
        have h1 : 2 * (θ : ℝ) * ρStar * ‖newtonIter f u₀ k - uStar‖ ≤ 1 := by
          calc 2 * (θ : ℝ) * ρStar * ‖newtonIter f u₀ k - uStar‖
              ≤ 2 * (θ : ℝ) * ρStar * ‖u₀ - uStar‖ := by
                have hnonneg : 0 ≤ 2 * (θ : ℝ) * ρStar := by positivity
                exact mul_le_mul_of_nonneg_left hk_le0 hnonneg
            _ ≤ 1 := hcond2
        linarith
      have hnext_le : ‖newtonIter f u₀ (k + 1) - uStar‖ ≤
          (1 / 2 : ℝ) * ‖newtonIter f u₀ k - uStar‖ := by
        calc ‖newtonIter f u₀ (k + 1) - uStar‖
            ≤ ρStar * (θ : ℝ) * ‖newtonIter f u₀ k - uStar‖ ^ 2 := by
              simpa [newtonIter_succ] using hq
          _ = (ρStar * (θ : ℝ) * ‖newtonIter f u₀ k - uStar‖) *
                ‖newtonIter f u₀ k - uStar‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖newtonIter f u₀ k - uStar‖ := by gcongr
      have hnext_pow : ‖newtonIter f u₀ (k + 1) - uStar‖ ≤
          (1 / 2 : ℝ) ^ (k + 1) * ‖u₀ - uStar‖ := by
        calc ‖newtonIter f u₀ (k + 1) - uStar‖
            ≤ (1 / 2 : ℝ) * ‖newtonIter f u₀ k - uStar‖ := hnext_le
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖u₀ - uStar‖) := by gcongr
          _ = (1 / 2 : ℝ) ^ (k + 1) * ‖u₀ - uStar‖ := by rw [pow_succ']; ring
      have hnextO : newtonIter f u₀ (k + 1) ∈ O := by
        apply hball
        rw [mem_closedBall, dist_eq_norm]
        calc ‖newtonIter f u₀ (k + 1) - uStar‖
            ≤ (1 / 2 : ℝ) ^ (k + 1) * ‖u₀ - uStar‖ := hnext_pow
          _ ≤ 1 * ‖u₀ - uStar‖ := by
            have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            gcongr
          _ = ‖u₀ - uStar‖ := one_mul _
      exact ⟨hnextO, hnext_pow⟩
  have hquad : ∀ n,
      newtonIter f u₀ n ∈ O ∧
      ‖newtonIter f u₀ n - uStar‖ ≤ (1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖ ∧
      ‖newtonIter f u₀ (n + 1) - uStar‖ ≤
        ρStar * (θ : ℝ) * ‖newtonIter f u₀ n - uStar‖ ^ 2 := by
    intro n
    obtain ⟨hnO, hn_le⟩ := hmain n
    have hhalf_le : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hn_le0 : ‖newtonIter f u₀ n - uStar‖ ≤ ‖u₀ - uStar‖ := by
      calc ‖newtonIter f u₀ n - uStar‖
          ≤ (1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖ := hn_le
        _ ≤ 1 * ‖u₀ - uStar‖ := by gcongr
        _ = ‖u₀ - uStar‖ := one_mul _
    have hstep_n : (θbar : ℝ) * ‖newtonIter f u₀ n - uStar‖ ≤ ρStar := by
      calc (θbar : ℝ) * ‖newtonIter f u₀ n - uStar‖
          ≤ (θbar : ℝ) * ‖u₀ - uStar‖ := by gcongr
        _ ≤ ρStar := hcond1
    exact ⟨hnO, hn_le, by
      simpa [newtonIter_succ] using
        newton_step_quadratic_bound hO hnO huStar hf0 hf (hinv _ hnO) hp hpinv hstep_n⟩
  refine ⟨hquad, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖) atTop (𝓝 (0 * ‖u₀ - uStar‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at hzero
  exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hmain n).2) hzero

/-- Paper-form corollary of `newton_quadratic_convergence` when `θ > 0`, `θbar > 0`, and
`‖(fderiv ℝ f uStar).inverse‖ > 0`, using the explicit radius bound
`‖u₀ - uStar‖ ≤ min (ρ^* / θbar) (1 / (2 * θ * ρ^*))`. -/
theorem newton_quadratic_convergence_of_pos
    {f : E → F} {O : Set E} {θ θbar : NNReal} {u₀ uStar : E}
    (hO : Convex ℝ O)
    (hball : closedBall uStar ‖u₀ - uStar‖ ⊆ O)
    (hf0 : f uStar = 0)
    (hf : ∀ x ∈ O, DifferentiableAt ℝ f x)
    (hinv : ∀ x ∈ O, (fderiv ℝ f x).IsInvertible)
    (hp : LipschitzOnWith θ (fderiv ℝ f) O)
    (hpinv : LipschitzOnWith θbar (fun x ↦ (fderiv ℝ f x).inverse) O)
    (hθ : 0 < (θ : ℝ)) (hθbar : 0 < (θbar : ℝ)) (hρ : 0 < ‖(fderiv ℝ f uStar).inverse‖)
    (hradius : ‖u₀ - uStar‖ ≤
      min (‖(fderiv ℝ f uStar).inverse‖ / (θbar : ℝ))
        (1 / (2 * (θ : ℝ) * ‖(fderiv ℝ f uStar).inverse‖))) :
    (∀ n, newtonIter f u₀ n ∈ O ∧
      ‖newtonIter f u₀ n - uStar‖ ≤ (1 / 2 : ℝ) ^ n * ‖u₀ - uStar‖ ∧
      ‖newtonIter f u₀ (n + 1) - uStar‖ ≤
        ‖(fderiv ℝ f uStar).inverse‖ * (θ : ℝ) * ‖newtonIter f u₀ n - uStar‖ ^ 2) ∧
    Tendsto (newtonIter f u₀) atTop (𝓝 uStar) := by
  have h1 : (θbar : ℝ) * ‖u₀ - uStar‖ ≤ ‖(fderiv ℝ f uStar).inverse‖ := by
    have := (le_min_iff.mp hradius).1
    rwa [le_div_iff₀ hθbar, mul_comm] at this
  have h2 : 2 * (θ : ℝ) * ‖(fderiv ℝ f uStar).inverse‖ * ‖u₀ - uStar‖ ≤ 1 := by
    have hpos : 0 < 2 * (θ : ℝ) * ‖(fderiv ℝ f uStar).inverse‖ := by positivity
    have := (le_min_iff.mp hradius).2
    rwa [le_div_iff₀ hpos, mul_comm] at this
  exact newton_quadratic_convergence hO hball hf0 hf hinv hp hpinv h1 h2

end GeneralNewton

section ThinConvexCounterexample

/-- Sharpness counterexample for the ball-containment hypothesis in `\label{prop:SolveDELNewton}`
and `\label{prop:SolveDELNewtonU}`: there exist an open convex neighborhood `O ⊆ ℝ × ℝ` of
`uStar = (0, 0)`, a smooth map `f : ℝ × ℝ → ℝ × ℝ` with `f (0, 0) = (0, 0)` and globally
invertible derivative `fderiv ℝ f` on `O` (with Lipschitz constants `θ = 2` for `fderiv ℝ f` and
`θbar = 2` for `z ↦ (fderiv ℝ f z).inverse` and `ρ^* = 1`), and an initial point `u₀ ∈ O`
satisfying `‖u₀ - uStar‖ ≤ min (ρ^* / θbar) (1 / (2 * θ * ρ^*))`, such that the first Newton
iterate `newtonStep f u₀` lies outside `O`.

Concretely, `f (x, y) = (x, y + x ^ 2)` on the thin open rectangle
`O = (-1/2, 1/2) × (-1/1000, 1/1000)` at `u₀ = (1/8, 0)` gives
`newtonStep f u₀ = (0, 1/64) ∉ O`. -/
theorem exists_thin_convex_nbhd_newton_escapes :
    ∃ (O : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ)
      (θ θbar : NNReal) (u₀ : ℝ × ℝ),
      IsOpen O ∧ Convex ℝ O ∧ ((0 : ℝ), (0 : ℝ)) ∈ O ∧ u₀ ∈ O ∧
      f (0, 0) = (0, 0) ∧
      (∀ z ∈ O, DifferentiableAt ℝ f z) ∧
      (∀ z ∈ O, (fderiv ℝ f z).IsInvertible) ∧
      LipschitzOnWith θ (fderiv ℝ f) O ∧
      LipschitzOnWith θbar (fun z ↦ (fderiv ℝ f z).inverse) O ∧
      0 < (θ : ℝ) ∧ 0 < (θbar : ℝ) ∧ 0 < ‖(fderiv ℝ f (0, 0)).inverse‖ ∧
      ‖u₀ - ((0 : ℝ), (0 : ℝ))‖ ≤
        min (‖(fderiv ℝ f (0, 0)).inverse‖ / (θbar : ℝ))
            (1 / (2 * (θ : ℝ) * ‖(fderiv ℝ f (0, 0)).inverse‖)) ∧
      newtonStep f u₀ ∉ O := by
  let O : Set (ℝ × ℝ) := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 1000 : ℝ) (1 / 1000)
  let f : ℝ × ℝ → ℝ × ℝ := fun z ↦ (z.1, z.2 + z.1 ^ 2)
  let p : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun z ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ) + (2 * z.1) • (ContinuousLinearMap.fst ℝ ℝ ℝ))
  let q : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun z ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ) - (2 * z.1) • (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hp_apply : ∀ z v : ℝ × ℝ, p z v = (v.1, v.2 + 2 * z.1 * v.1) := by
    intro z v
    simp [p, mul_assoc]
  have hq_apply : ∀ z v : ℝ × ℝ, q z v = (v.1, v.2 - 2 * z.1 * v.1) := by
    intro z v
    simp [q, mul_assoc]
  have hpq : ∀ z, (p z).comp (q z) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    intro z
    apply ContinuousLinearMap.ext
    intro v
    ext <;> simp [hp_apply, hq_apply]
  have hqp : ∀ z, (q z).comp (p z) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    intro z
    apply ContinuousLinearMap.ext
    intro v
    ext <;> simp [hp_apply, hq_apply]
  have hpinv_eq : ∀ z, (p z).inverse = q z := fun z ↦
    ContinuousLinearMap.inverse_eq (hpq z) (hqp z)
  have hp_inv : ∀ z, (p z).IsInvertible := fun z ↦
    ContinuousLinearMap.IsInvertible.of_inverse (hpq z) (hqp z)
  have hnorm_p0_inv : ‖(p (0, 0)).inverse‖ = 1 := by
    rw [hpinv_eq]
    have hq0 : q (0, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      apply ContinuousLinearMap.ext
      intro v
      ext <;> simp [hq_apply]
    rw [hq0, ContinuousLinearMap.norm_id]
  have hf_deriv : ∀ z : ℝ × ℝ, HasFDerivAt f (p z) z := by
    intro z
    have h1 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      hasFDerivAt_snd
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z.1) z.1 := by
      simpa using hasDerivAt_pow 2 z.1
    have h3 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1 ^ 2)
        ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      hsq.comp_hasFDerivAt z h1
    exact h1.prodMk (h2.add h3)
  have hf_fderiv : fderiv ℝ f = p := funext fun z ↦ (hf_deriv z).fderiv
  have hlip_p : LipschitzOnWith (2 : NNReal) (fderiv ℝ f) O := by
    rw [hf_fderiv]
    refine LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hdiff : (p z₁ - p z₂) v = (0, 2 * (z₁.1 - z₂.1) * v.1) := by
      ext
      · simp [hp_apply]
      · simp [hp_apply]; ring
    rw [hdiff, Prod.norm_def]
    have h0 : ‖(0 : ℝ)‖ ≤ ‖2 * (z₁.1 - z₂.1) * v.1‖ := by
      rw [norm_zero]
      exact norm_nonneg _
    rw [max_eq_right h0, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hz1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
    have hv1 : |v.1| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le v
    calc (2 : ℝ) * |z₁.1 - z₂.1| * |v.1|
        ≤ 2 * ‖z₁ - z₂‖ * ‖v‖ := by gcongr
      _ = ((2 : NNReal) : ℝ) * ‖z₁ - z₂‖ * ‖v‖ := by norm_num
  have hlip_q : LipschitzOnWith (2 : NNReal) (fun z ↦ (fderiv ℝ f z).inverse) O := by
    rw [hf_fderiv]
    refine LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
    rw [hpinv_eq, hpinv_eq, dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hdiff : (q z₁ - q z₂) v = (0, -(2 * (z₁.1 - z₂.1) * v.1)) := by
      ext
      · simp [hq_apply]
      · simp [hq_apply]; ring
    rw [hdiff, Prod.norm_def, norm_neg]
    have h0 : ‖(0 : ℝ)‖ ≤ ‖2 * (z₁.1 - z₂.1) * v.1‖ := by
      rw [norm_zero]
      exact norm_nonneg _
    rw [max_eq_right h0, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hz1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
    have hv1 : |v.1| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le v
    calc (2 : ℝ) * |z₁.1 - z₂.1| * |v.1|
        ≤ 2 * ‖z₁ - z₂‖ * ‖v‖ := by gcongr
      _ = ((2 : NNReal) : ℝ) * ‖z₁ - z₂‖ * ‖v‖ := by norm_num
  refine ⟨O, f, 2, 2, (1 / 8, 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlip_p, hlip_q,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact isOpen_Ioo.prod isOpen_Ioo
  · exact (convex_Ioo _ _).prod (convex_Ioo _ _)
  · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · simp [f]
  · intro z _
    exact (hf_deriv z).differentiableAt
  · intro z _
    rw [hf_fderiv]
    exact hp_inv z
  · rw [hf_fderiv, hnorm_p0_inv]
    norm_num
  · rw [hf_fderiv, hnorm_p0_inv]
    have hsub : ((1 / 8 : ℝ), (0 : ℝ)) - ((0 : ℝ), (0 : ℝ)) = ((1 / 8 : ℝ), (0 : ℝ)) := by
      ext <;> norm_num
    rw [hsub, Prod.norm_def]
    norm_num
  · have hstep : newtonStep f (1 / 8, 0) = (0, 1 / 64) := by
      rw [newtonStep_def, hf_fderiv, hpinv_eq, hq_apply]
      ext
      · simp [f]
      · simp [f]; norm_num
    rw [hstep]
    rintro ⟨_, _, hy⟩
    norm_num at hy

end ThinConvexCounterexample

end Papers.arxiv_2308_05082
