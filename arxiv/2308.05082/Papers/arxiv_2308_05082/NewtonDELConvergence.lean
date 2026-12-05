module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.NewtonGeneral

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Newton Convergence for Variational Discrete Euler–Lagrange Equations

This module specializes the general Banach-normed quadratic convergence theorem from
`Papers.arxiv_2308_05082.NewtonGeneral` (`newtonStep`, `newtonIter`) to the
3-point stencil discrete Euler–Lagrange equation and the
two-time-step spatial DEL equation, and supplies the
thin-convex-neighborhood escape counterexample directly for 3-point DEL residuals
(`exists_del3pt_thin_convex_nbhd_newton_escapes`).

## Main declarations

- `Papers.arxiv_2308_05082.prop_solveDELNewton`,
  `Papers.arxiv_2308_05082.prop_solveDELNewton_of_pos`: local quadratic convergence of Newton's
  method (`newtonIter`) for the 3-point stencil DEL residual.
- `Papers.arxiv_2308_05082.prop_solveDELNewtonU`,
  `Papers.arxiv_2308_05082.prop_solveDELNewtonU_of_pos`: local quadratic convergence of Newton's
  method (`newtonIter`) for the coupled spatial slice DEL residual.
- `Papers.arxiv_2308_05082.exists_del3pt_thin_convex_nbhd_newton_escapes`: 3-point DEL escape
  counterexample on a thin convex neighborhood omitting ball containment.

## Source correspondence

- `GaugeFreedom.tex`: Section 3, `\label{prop:SolveDELNewton}` (lines 12–29) and
  `\label{prop:SolveDELNewtonU}` (lines 45–63).
- `Appendix.tex`: Appendix C, `\label{sec:ProofConvergence7Stencil}` (lines 194–259).

## Formalization Notes

- Missing ball-containment hypothesis `Metric.closedBall u^* ‖u₀ - u^*‖ ⊆ O` in
  `prop:SolveDELNewton` and `prop:SolveDELNewtonU`, refuted by
  `exists_del3pt_thin_convex_nbhd_newton_escapes`.
-/

@[expose] public section

open Filter Metric PaperLib.Optimization Set Topology

namespace Papers.arxiv_2308_05082

section VariationalDELNewton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Proposition (`\label{prop:SolveDELNewton}`, Section 3 and Appendix C): local quadratic
convergence of Newton iterations (`newtonIter`) for solving the 3-point discrete
Euler–Lagrange equation
`D₁ L_d(u_ij, u, u_{i,j+1}) + D₂ L_d(u_{i-1,j}, u_ij, u_{i-1,j+1}) +
D₃ L_d(u_{i,j-1}, u_{i+1,j-1}, u_ij) = 0` for the unknown forward value `u = u^{i+1}_j` in any
real normed space `E` (with dual space `StrongDual ℝ E` carrying the induced operator norm).

The derivative of the 3-point DEL residual with respect to `u` is
`p(u) = fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u`, matching
`p(u) = ∂² L_d / (∂ u^i_j ∂ u)(u^i_j, u, u^i_{j+1})` in `GaugeFreedom.tex` line 14. -/
theorem prop_solveDELNewton
    {L_d : E → E → E → ℝ}
    {u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E}
    {O : Set E} {θ θbar : NNReal} {u₀ : E}
    (hO : Convex ℝ O)
    (hball : closedBall u_ip1_j ‖u₀ - u_ip1_j‖ ⊆ O)
    (hdel :
      fderiv ℝ (fun w ↦ L_d w u_ip1_j u_i_jp1) u_ij +
      fderiv ℝ (fun w ↦ L_d u_im1_j w u_im1_jp1) u_ij +
      fderiv ℝ (fun w ↦ L_d u_i_jm1 u_ip1_jm1 w) u_ij = 0)
    (hdiff : ∀ u ∈ O,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u)
    (hinv : ∀ u ∈ O,
      (fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u).IsInvertible)
    (hp : LipschitzOnWith θ
      (fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij)) O)
    (hpinv : LipschitzOnWith θbar
      (fun u ↦ (fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u).inverse) O)
    (hcond1 : (θbar : ℝ) * ‖u₀ - u_ip1_j‖ ≤
      ‖(fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u_ip1_j).inverse‖)
    (hcond2 : 2 * (θ : ℝ) *
      ‖(fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u_ip1_j).inverse‖ *
      ‖u₀ - u_ip1_j‖ ≤ 1) :
    let p : E → (E →L[ℝ] StrongDual ℝ E) :=
      fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij)
    let f : E → StrongDual ℝ E := fun u ↦
      fderiv ℝ (fun w ↦ L_d w u u_i_jp1) u_ij +
      fderiv ℝ (fun w ↦ L_d u_im1_j w u_im1_jp1) u_ij +
      fderiv ℝ (fun w ↦ L_d u_i_jm1 u_ip1_jm1 w) u_ij
    (∀ n, newtonIter f u₀ n ∈ O ∧
      ‖newtonIter f u₀ n - u_ip1_j‖ ≤ (1 / 2 : ℝ) ^ n * ‖u₀ - u_ip1_j‖ ∧
      ‖newtonIter f u₀ (n + 1) - u_ip1_j‖ ≤
        ‖(p u_ip1_j).inverse‖ * (θ : ℝ) * ‖newtonIter f u₀ n - u_ip1_j‖ ^ 2) ∧
    Tendsto (newtonIter f u₀) atTop (𝓝 u_ip1_j) := by
  intro p f
  have hf_has : ∀ u ∈ O, HasFDerivAt f (p u) u := fun u hu ↦
    (((hdiff u hu).hasFDerivAt).add_const _).add_const _
  have hf_diff : ∀ u ∈ O, DifferentiableAt ℝ f u := fun u hu ↦ (hf_has u hu).differentiableAt
  have hf_eqOn : Set.EqOn (fderiv ℝ f) p O := fun u hu ↦ (hf_has u hu).fderiv
  have huStar : u_ip1_j ∈ O := hball (mem_closedBall_self (norm_nonneg _))
  have hf_inv : ∀ u ∈ O, (fderiv ℝ f u).IsInvertible := fun u hu ↦ by
    rw [hf_eqOn hu]; exact hinv u hu
  have hf_lip : LipschitzOnWith θ (fderiv ℝ f) O :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [hf_eqOn hx, hf_eqOn hy]; exact hp.dist_le_mul x hx y hy
  have hfinv_lip : LipschitzOnWith θbar (fun u ↦ (fderiv ℝ f u).inverse) O :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [hf_eqOn hx, hf_eqOn hy]; exact hpinv.dist_le_mul x hx y hy
  have hc1 : (θbar : ℝ) * ‖u₀ - u_ip1_j‖ ≤ ‖(fderiv ℝ f u_ip1_j).inverse‖ := by
    rw [hf_eqOn huStar]; exact hcond1
  have hc2 : 2 * (θ : ℝ) * ‖(fderiv ℝ f u_ip1_j).inverse‖ * ‖u₀ - u_ip1_j‖ ≤ 1 := by
    rw [hf_eqOn huStar]; exact hcond2
  have hres := newton_quadratic_convergence hO hball hdel hf_diff hf_inv hf_lip hfinv_lip hc1 hc2
  rwa [hf_eqOn huStar] at hres

/-- Explicit-radius form of `prop_solveDELNewton` when
`θ > 0`, `θbar > 0`, and `ρ^* = ‖(p u^{i+1}_j).inverse‖ > 0`. -/
theorem prop_solveDELNewton_of_pos
    {L_d : E → E → E → ℝ}
    {u_ij u_ip1_j u_i_jp1 u_im1_j u_im1_jp1 u_i_jm1 u_ip1_jm1 : E}
    {O : Set E} {θ θbar : NNReal} {u₀ : E}
    (hO : Convex ℝ O)
    (hball : closedBall u_ip1_j ‖u₀ - u_ip1_j‖ ⊆ O)
    (hdel :
      fderiv ℝ (fun w ↦ L_d w u_ip1_j u_i_jp1) u_ij +
      fderiv ℝ (fun w ↦ L_d u_im1_j w u_im1_jp1) u_ij +
      fderiv ℝ (fun w ↦ L_d u_i_jm1 u_ip1_jm1 w) u_ij = 0)
    (hdiff : ∀ u ∈ O,
      DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u)
    (hinv : ∀ u ∈ O,
      (fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u).IsInvertible)
    (hp : LipschitzOnWith θ
      (fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij)) O)
    (hpinv : LipschitzOnWith θbar
      (fun u ↦ (fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u).inverse) O)
    (hθ : 0 < (θ : ℝ)) (hθbar : 0 < (θbar : ℝ))
    (hρ : 0 < ‖(fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u_ip1_j).inverse‖)
    (hradius : ‖u₀ - u_ip1_j‖ ≤
      min (‖(fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u_ip1_j).inverse‖ /
            (θbar : ℝ))
        (1 / (2 * (θ : ℝ) *
          ‖(fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u_ip1_j).inverse‖))) :
    let p : E → (E →L[ℝ] StrongDual ℝ E) :=
      fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij)
    let f : E → StrongDual ℝ E := fun u ↦
      fderiv ℝ (fun w ↦ L_d w u u_i_jp1) u_ij +
      fderiv ℝ (fun w ↦ L_d u_im1_j w u_im1_jp1) u_ij +
      fderiv ℝ (fun w ↦ L_d u_i_jm1 u_ip1_jm1 w) u_ij
    (∀ n, newtonIter f u₀ n ∈ O ∧
      ‖newtonIter f u₀ n - u_ip1_j‖ ≤ (1 / 2 : ℝ) ^ n * ‖u₀ - u_ip1_j‖ ∧
      ‖newtonIter f u₀ (n + 1) - u_ip1_j‖ ≤
        ‖(p u_ip1_j).inverse‖ * (θ : ℝ) * ‖newtonIter f u₀ n - u_ip1_j‖ ^ 2) ∧
    Tendsto (newtonIter f u₀) atTop (𝓝 u_ip1_j) := by
  have h1 : (θbar : ℝ) * ‖u₀ - u_ip1_j‖ ≤
      ‖(fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u_ip1_j).inverse‖ := by
    have := (le_min_iff.mp hradius).1
    rwa [le_div_iff₀ hθbar, mul_comm] at this
  have h2 : 2 * (θ : ℝ) *
      ‖(fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u_ip1_j).inverse‖ *
      ‖u₀ - u_ip1_j‖ ≤ 1 := by
    have hpos : 0 < 2 * (θ : ℝ) *
        ‖(fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v u_i_jp1) u_ij) u_ip1_j).inverse‖ := by
      positivity
    have := (le_min_iff.mp hradius).2
    rwa [le_div_iff₀ hpos, mul_comm] at this
  exact prop_solveDELNewton hO hball hdel hdiff hinv hp hpinv h1 h2

/-- Proposition (`\label{prop:SolveDELNewtonU}`, Section 3): local quadratic convergence of
Newton iterations (`newtonIter`) for solving the coupled spatial discrete Euler–Lagrange
system `D₂ L_dx_dt(U^{i-1}, U^i) + D₁ L_dx_dt(U^i, U) = 0` for the entire next time-slice
`U = U^{i+1}` in any real normed space `E` (such as `(ℝ^d)^{N₁ - 1}` with any norm), where
`p(U) = fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U` (`GaugeFreedom.tex` line 48). -/
theorem prop_solveDELNewtonU
    {L_dx_dt : E → E → ℝ}
    {U_im1 U_i U_ip1 : E}
    {O : Set E} {θ θbar : NNReal} {U₀ : E}
    (hO : Convex ℝ O)
    (hball : closedBall U_ip1 ‖U₀ - U_ip1‖ ⊆ O)
    (hdel :
      fderiv ℝ (fun W ↦ L_dx_dt U_im1 W) U_i +
      fderiv ℝ (fun W ↦ L_dx_dt W U_ip1) U_i = 0)
    (hdiff : ∀ U ∈ O,
      DifferentiableAt ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U)
    (hinv : ∀ U ∈ O,
      (fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U).IsInvertible)
    (hp : LipschitzOnWith θ
      (fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i)) O)
    (hpinv : LipschitzOnWith θbar
      (fun U ↦ (fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U).inverse) O)
    (hcond1 : (θbar : ℝ) * ‖U₀ - U_ip1‖ ≤
      ‖(fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U_ip1).inverse‖)
    (hcond2 : 2 * (θ : ℝ) *
      ‖(fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U_ip1).inverse‖ *
      ‖U₀ - U_ip1‖ ≤ 1) :
    let p : E → (E →L[ℝ] StrongDual ℝ E) :=
      fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i)
    let f : E → StrongDual ℝ E := fun U ↦
      fderiv ℝ (fun W ↦ L_dx_dt U_im1 W) U_i +
      fderiv ℝ (fun W ↦ L_dx_dt W U) U_i
    (∀ n, newtonIter f U₀ n ∈ O ∧
      ‖newtonIter f U₀ n - U_ip1‖ ≤ (1 / 2 : ℝ) ^ n * ‖U₀ - U_ip1‖ ∧
      ‖newtonIter f U₀ (n + 1) - U_ip1‖ ≤
        ‖(p U_ip1).inverse‖ * (θ : ℝ) * ‖newtonIter f U₀ n - U_ip1‖ ^ 2) ∧
    Tendsto (newtonIter f U₀) atTop (𝓝 U_ip1) := by
  intro p f
  have hf_has : ∀ U ∈ O, HasFDerivAt f (p U) U := fun U hU ↦
    ((hdiff U hU).hasFDerivAt).const_add _
  have hf_diff : ∀ U ∈ O, DifferentiableAt ℝ f U := fun U hU ↦ (hf_has U hU).differentiableAt
  have hf_eqOn : Set.EqOn (fderiv ℝ f) p O := fun U hU ↦ (hf_has U hU).fderiv
  have huStar : U_ip1 ∈ O := hball (mem_closedBall_self (norm_nonneg _))
  have hf_inv : ∀ U ∈ O, (fderiv ℝ f U).IsInvertible := fun U hU ↦ by
    rw [hf_eqOn hU]; exact hinv U hU
  have hf_lip : LipschitzOnWith θ (fderiv ℝ f) O :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [hf_eqOn hx, hf_eqOn hy]; exact hp.dist_le_mul x hx y hy
  have hfinv_lip : LipschitzOnWith θbar (fun U ↦ (fderiv ℝ f U).inverse) O :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [hf_eqOn hx, hf_eqOn hy]; exact hpinv.dist_le_mul x hx y hy
  have hc1 : (θbar : ℝ) * ‖U₀ - U_ip1‖ ≤ ‖(fderiv ℝ f U_ip1).inverse‖ := by
    rw [hf_eqOn huStar]; exact hcond1
  have hc2 : 2 * (θ : ℝ) * ‖(fderiv ℝ f U_ip1).inverse‖ * ‖U₀ - U_ip1‖ ≤ 1 := by
    rw [hf_eqOn huStar]; exact hcond2
  have hres := newton_quadratic_convergence hO hball hdel hf_diff hf_inv hf_lip hfinv_lip hc1 hc2
  rwa [hf_eqOn huStar] at hres

/-- Explicit-radius form of `prop_solveDELNewtonU` when
`θ > 0`, `θbar > 0`, and `ρ^* = ‖(p U^{i+1}).inverse‖ > 0`. -/
theorem prop_solveDELNewtonU_of_pos
    {L_dx_dt : E → E → ℝ}
    {U_im1 U_i U_ip1 : E}
    {O : Set E} {θ θbar : NNReal} {U₀ : E}
    (hO : Convex ℝ O)
    (hball : closedBall U_ip1 ‖U₀ - U_ip1‖ ⊆ O)
    (hdel :
      fderiv ℝ (fun W ↦ L_dx_dt U_im1 W) U_i +
      fderiv ℝ (fun W ↦ L_dx_dt W U_ip1) U_i = 0)
    (hdiff : ∀ U ∈ O,
      DifferentiableAt ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U)
    (hinv : ∀ U ∈ O,
      (fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U).IsInvertible)
    (hp : LipschitzOnWith θ
      (fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i)) O)
    (hpinv : LipschitzOnWith θbar
      (fun U ↦ (fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U).inverse) O)
    (hθ : 0 < (θ : ℝ)) (hθbar : 0 < (θbar : ℝ))
    (hρ : 0 < ‖(fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U_ip1).inverse‖)
    (hradius : ‖U₀ - U_ip1‖ ≤
      min (‖(fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U_ip1).inverse‖ /
            (θbar : ℝ))
        (1 / (2 * (θ : ℝ) *
          ‖(fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U_ip1).inverse‖))) :
    let p : E → (E →L[ℝ] StrongDual ℝ E) :=
      fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i)
    let f : E → StrongDual ℝ E := fun U ↦
      fderiv ℝ (fun W ↦ L_dx_dt U_im1 W) U_i +
      fderiv ℝ (fun W ↦ L_dx_dt W U) U_i
    (∀ n, newtonIter f U₀ n ∈ O ∧
      ‖newtonIter f U₀ n - U_ip1‖ ≤ (1 / 2 : ℝ) ^ n * ‖U₀ - U_ip1‖ ∧
      ‖newtonIter f U₀ (n + 1) - U_ip1‖ ≤
        ‖(p U_ip1).inverse‖ * (θ : ℝ) * ‖newtonIter f U₀ n - U_ip1‖ ^ 2) ∧
    Tendsto (newtonIter f U₀) atTop (𝓝 U_ip1) := by
  have h1 : (θbar : ℝ) * ‖U₀ - U_ip1‖ ≤
      ‖(fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U_ip1).inverse‖ := by
    have := (le_min_iff.mp hradius).1
    rwa [le_div_iff₀ hθbar, mul_comm] at this
  have h2 : 2 * (θ : ℝ) *
      ‖(fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U_ip1).inverse‖ *
      ‖U₀ - U_ip1‖ ≤ 1 := by
    have hpos : 0 < 2 * (θ : ℝ) *
        ‖(fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) U_i) U_ip1).inverse‖ := by
      positivity
    have := (le_min_iff.mp hradius).2
    rwa [le_div_iff₀ hpos, mul_comm] at this
  exact prop_solveDELNewtonU hO hball hdel hdiff hinv hp hpinv h1 h2

end VariationalDELNewton

section ThinDELCounterexample

/-- Genuine 3-point discrete Euler–Lagrange witness for the thin-convex-neighborhood escape:
for the smooth 3-point discrete Lagrangian `L_d(a, b, c) = a.1 * b.1 + a.2 * (b.2 + b.1 ^ 2)` on
`ℝ × ℝ` (with neighboring stencil values at `0`), the DEL residual `f` satisfies every local
hypothesis of `prop_solveDELNewton_of_pos` on the convex open set
`O = (-1/2, 1/2) × (-1/1000, 1/1000)` with `u₀ = (1/8, 0) ∈ O` and
`‖u₀ - u^*‖ ≤ min (ρ^* / θbar) (1 / (2 * θ * ρ^*))`, yet the first Newton iterate
`newtonStep f u₀` escapes `O`. -/
theorem exists_del3pt_thin_convex_nbhd_newton_escapes :
    let L_d : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun a b _ ↦ a.1 * b.1 + a.2 * (b.2 + b.1 ^ 2)
    let O : Set (ℝ × ℝ) := Ioo (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioo (-1 / 1000 : ℝ) (1 / 1000)
    let f : (ℝ × ℝ) → StrongDual ℝ (ℝ × ℝ) := fun u ↦
      fderiv ℝ (fun w ↦ L_d w u 0) 0 +
      fderiv ℝ (fun w ↦ L_d 0 w 0) 0 +
      fderiv ℝ (fun w ↦ L_d 0 0 w) 0
    let p : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ)) :=
      fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v 0) 0)
    ∃ (θ θbar : NNReal) (u₀ : ℝ × ℝ),
      IsOpen O ∧ Convex ℝ O ∧ ((0 : ℝ), (0 : ℝ)) ∈ O ∧ u₀ ∈ O ∧
      f (0, 0) = 0 ∧
      (∀ z ∈ O, DifferentiableAt ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v 0) 0) z) ∧
      (∀ z ∈ O, (p z).IsInvertible) ∧
      LipschitzOnWith θ p O ∧
      LipschitzOnWith θbar (fun z ↦ (p z).inverse) O ∧
      0 < (θ : ℝ) ∧ 0 < (θbar : ℝ) ∧ 0 < ‖(p (0, 0)).inverse‖ ∧
      ‖u₀ - ((0 : ℝ), (0 : ℝ))‖ ≤
        min (‖(p (0, 0)).inverse‖ / (θbar : ℝ))
            (1 / (2 * (θ : ℝ) * ‖(p (0, 0)).inverse‖)) ∧
      newtonStep f u₀ ∉ O := by
  intro L_d O f p
  let p₀ : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ)) := fun z ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ + (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let q : (ℝ × ℝ) → (StrongDual ℝ (ℝ × ℝ) →L[ℝ] ℝ × ℝ) := fun z ↦
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).prod
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) -
        (2 * z.1) • (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))))
  have hp_apply : ∀ z v w : ℝ × ℝ, p₀ z v w = v.1 * w.1 + (v.2 + 2 * z.1 * v.1) * w.2 := by
    intro z v w
    simp [p₀, smul_eq_mul]
  have hq_apply : ∀ (z : ℝ × ℝ) (φ : StrongDual ℝ (ℝ × ℝ)),
      q z φ = (φ (1, 0), φ (0, 1) - 2 * z.1 * φ (1, 0)) := fun _ _ ↦ rfl
  have hpq : ∀ z, (p₀ z).comp (q z) = ContinuousLinearMap.id ℝ (StrongDual ℝ (ℝ × ℝ)) := by
    intro z
    apply ContinuousLinearMap.ext; intro φ
    apply ContinuousLinearMap.ext; intro w
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hφw : φ w = w.1 * φ (1, 0) + w.2 * φ (0, 1) := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hp_apply, hq_apply]
    rw [hφw]; ring
  have hqp : ∀ z, (q z).comp (p₀ z) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    intro z
    apply ContinuousLinearMap.ext; intro v
    ext <;> simp [ContinuousLinearMap.comp_apply, hp_apply, hq_apply]
  have hpinv_eq : ∀ z, (p₀ z).inverse = q z := fun z ↦
    ContinuousLinearMap.inverse_eq (hpq z) (hqp z)
  have hp_inv : ∀ z, (p₀ z).IsInvertible := fun z ↦
    ContinuousLinearMap.IsInvertible.of_inverse (hpq z) (hqp z)
  have hnorm_p0_inv : ‖(p₀ (0, 0)).inverse‖ = 1 := by
    rw [hpinv_eq]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
      rw [one_mul, hq_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have ha : |φ (1, 0)| ≤ ‖φ‖ := by
        simpa [Real.norm_eq_abs, h10] using φ.le_opNorm ((1 : ℝ), (0 : ℝ))
      have hb : |φ (0, 1) - 2 * (0 : ℝ) * φ (1, 0)| ≤ ‖φ‖ := by
        simpa [Real.norm_eq_abs, h01] using φ.le_opNorm ((0 : ℝ), (1 : ℝ))
      exact max_le ha hb
    · let φ₀ : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ
      have hφ₀_norm : ‖φ₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simpa [φ₀, one_mul] using norm_fst_le w
      have hq_ge := (q (0, 0)).le_opNorm φ₀
      have hq_val : ‖q (0, 0) φ₀‖ = 1 := by
        rw [hq_apply]; simp [φ₀, Prod.norm_def]
      rw [hq_val] at hq_ge
      nlinarith [norm_nonneg (q (0, 0))]
  have hD1 : ∀ u : ℝ × ℝ,
      fderiv ℝ (fun w ↦ L_d w u 0) 0 =
        u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (u.2 + u.1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    intro u
    let L₀ : (ℝ × ℝ) →L[ℝ] ℝ :=
      u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (u.2 + u.1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hfun : (fun w ↦ L_d w u 0) = L₀ := by
      ext w
      simp [L_d, L₀, smul_eq_mul]; ring
    rw [hfun]
    exact L₀.hasFDerivAt.fderiv
  have hD2 : fderiv ℝ (fun w ↦ L_d 0 w 0) 0 = 0 := by
    have hconst : (fun w ↦ L_d 0 w 0) = fun _ ↦ (0 : ℝ) := by
      ext w; simp [L_d]
    rw [hconst]
    exact (hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)).fderiv
  have hD3 : fderiv ℝ (fun w ↦ L_d 0 0 w) 0 = 0 := by
    have hconst : (fun w ↦ L_d 0 0 w) = fun _ ↦ (0 : ℝ) := by
      ext w; simp [L_d]
    rw [hconst]
    exact (hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)).fderiv
  have hp_deriv : ∀ z : ℝ × ℝ,
      HasFDerivAt (fun v ↦ fderiv ℝ (fun w ↦ L_d w v 0) 0) (p₀ z) z := by
    intro z
    have hfun : (fun v ↦ fderiv ℝ (fun w ↦ L_d w v 0) 0) =
        fun v ↦ v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (v.2 + v.1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := funext hD1
    rw [hfun]
    have h1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
      hasFDerivAt_snd
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z.1) z.1 := by
      simpa using hasDerivAt_pow 2 z.1
    have h3 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.2 + v.1 ^ 2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ + (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      h2.add (hsq.comp_hasFDerivAt z h1)
    have hsm1 : HasFDerivAt (fun v : ℝ × ℝ ↦ v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
      h1.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hsm2 : HasFDerivAt (fun v : ℝ × ℝ ↦ (v.2 + v.1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ + (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
      h3.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact hsm1.add hsm2
  have hp_eq : p = p₀ := funext fun z ↦ (hp_deriv z).fderiv
  have hf_fderiv : fderiv ℝ f = p₀ :=
    funext fun z ↦ (((hp_deriv z).add_const _).add_const _).fderiv
  have hlip_p : LipschitzOnWith (2 : NNReal) p O := by
    rw [hp_eq]
    refine LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hdiff : (p₀ z₁ - p₀ z₂) v w = 2 * (z₁.1 - z₂.1) * v.1 * w.2 := by
      simp [hp_apply]; ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hz1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
    have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
    have hw2 : |w.2| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_snd_le w
    calc (2 : ℝ) * |z₁.1 - z₂.1| * |v.1| * |w.2|
        ≤ 2 * ‖z₁ - z₂‖ * ‖v‖ * ‖w‖ := by gcongr
      _ = ((2 : NNReal) : ℝ) * ‖z₁ - z₂‖ * ‖v‖ * ‖w‖ := by norm_num
  have hlip_q : LipschitzOnWith (2 : NNReal) (fun z ↦ (p z).inverse) O := by
    rw [hp_eq]
    refine LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
    rw [hpinv_eq, hpinv_eq, dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
    have hdiff : (q z₁ - q z₂) φ = (0, -(2 * (z₁.1 - z₂.1) * φ (1, 0))) := by
      ext <;> simp [hq_apply]; ring
    rw [hdiff, Prod.norm_def, norm_zero, norm_neg,
      max_eq_right (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hz1 : |z₁.1 - z₂.1| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (z₁ - z₂)
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have hφ10 : |φ (1, 0)| ≤ ‖φ‖ := by
      simpa [Real.norm_eq_abs, h10] using φ.le_opNorm ((1 : ℝ), (0 : ℝ))
    calc (2 : ℝ) * |z₁.1 - z₂.1| * |φ (1, 0)|
        ≤ 2 * ‖z₁ - z₂‖ * ‖φ‖ := by gcongr
      _ = ((2 : NNReal) : ℝ) * ‖z₁ - z₂‖ * ‖φ‖ := by norm_num
  refine ⟨2, 2, (1 / 8, 0), isOpen_Ioo.prod isOpen_Ioo,
    (convex_Ioo _ _).prod (convex_Ioo _ _),
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_,
    fun z _ ↦ (hp_deriv z).differentiableAt,
    fun z _ ↦ by rw [hp_eq]; exact hp_inv z, hlip_p, hlip_q,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · simp [f, hD1, hD2, hD3]
  · rw [hp_eq, hnorm_p0_inv]; norm_num
  · rw [hp_eq, hnorm_p0_inv]
    have hsub : ((1 / 8 : ℝ), (0 : ℝ)) - ((0 : ℝ), (0 : ℝ)) = ((1 / 8 : ℝ), (0 : ℝ)) := by
      ext <;> norm_num
    rw [hsub, Prod.norm_def]
    norm_num
  · have hf0 : f (1 / 8, 0) =
        (1 / 8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / 64 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      simp only [f, hD2, hD3, add_zero, hD1]
      norm_num
    have hq_step : q (1 / 8, 0) (f (1 / 8, 0)) = (1 / 8, -1 / 64) := by
      rw [hq_apply, hf0]
      ext <;> simp; norm_num
    have hstep : newtonStep f (1 / 8, 0) = (0, 1 / 64) := by
      rw [newtonStep_def, hf_fderiv, hpinv_eq, hq_step]
      ext <;> norm_num
    rw [hstep]
    rintro ⟨_, _, hy⟩
    norm_num at hy

end ThinDELCounterexample

end Papers.arxiv_2308_05082
