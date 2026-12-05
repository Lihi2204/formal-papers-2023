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
public import Papers.arxiv_2308_05082.NewtonDELConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Nonlinear DEL Newton Convergence Witnesses

This module constructs the non-degenerate intended-domain inhabitation witnesses for the two
discrete Euler–Lagrange Newton convergence theorems (`\label{prop:SolveDELNewton}` and
`\label{prop:SolveDELNewtonU}`) from `Papers.arxiv_2308_05082.NewtonDELConvergence` on canonical
`newtonIter`.

## Main declarations

- `Papers.arxiv_2308_05082.concrete_nonlinear_3pt_newton_converges`: non-degenerate nonlinear
  3-point discrete Lagrangian witness (`L_d(a, b, c) = a * (b + b^2 / 2) - (c - a)^2 / 2`) with
  strictly positive `θ = 1`, `θbar = 2`, `ρ^* = 1`, proving quadratic convergence from `u₀ = 1/4`.
- `Papers.arxiv_2308_05082.concrete_nonlinear_coupled_newtonU_converges`: non-degenerate
  coupled two-component spatial discrete Lagrangian witness on `ℝ × ℝ` verifying joint quadratic
  convergence for `prop_solveDELNewtonU_of_pos` from `U₀ = (1/4, 1/4)`.

## Source correspondence

- `GaugeFreedom.tex`: Section 3 (`\label{prop:SolveDELNewton}` and `\label{prop:SolveDELNewtonU}`).
- `Appendix.tex`: Appendix C.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric PaperLib.Optimization Set Topology

namespace Papers.arxiv_2308_05082

section NonlinearWitness

/-- Non-degenerate intended-domain witness for `prop_solveDELNewton_of_pos`: for the genuinely
nonlinear 3-point discrete Lagrangian `L_d(a, b, c) = a * (b + b ^ 2 / 2) - (c - a) ^ 2 / 2` on
`ℝ`, the mixed derivative `p(u) = (1 + u)` has non-constant inverse `(1 + u)⁻¹` on
`O = [-1/4, 1/4]` with `θ = 1`, `θbar = 2`, and `ρ^* = 1` at the exact DEL solution
`u_ip1_j = 0` (for zero neighboring values), and Newton iterations (`newtonIter`) starting
from `u₀ = 1/4` converge quadratically to `0`. -/
theorem concrete_nonlinear_3pt_newton_converges :
    let L_d : ℝ → ℝ → ℝ → ℝ := fun a b c ↦ a * (b + b ^ 2 / 2) - (c - a) ^ 2 / 2
    let f : ℝ → StrongDual ℝ ℝ := fun u ↦
      fderiv ℝ (fun w ↦ L_d w u 0) 0 +
      fderiv ℝ (fun w ↦ L_d 0 w 0) 0 +
      fderiv ℝ (fun w ↦ L_d 0 0 w) 0
    let p : ℝ → (ℝ →L[ℝ] StrongDual ℝ ℝ) :=
      fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ L_d w v 0) 0)
    (∀ n, newtonIter f (1 / 4) n ∈ Icc (-1 / 4 : ℝ) (1 / 4) ∧
      ‖newtonIter f (1 / 4) n - 0‖ ≤ (1 / 2 : ℝ) ^ n * ‖(1 / 4 : ℝ) - 0‖ ∧
      ‖newtonIter f (1 / 4) (n + 1) - 0‖ ≤
        ‖(p 0).inverse‖ * (1 : ℝ) * ‖newtonIter f (1 / 4) n - 0‖ ^ 2) ∧
    Tendsto (newtonIter f (1 / 4)) atTop (𝓝 0) := by
  intro L_d f p
  let e : ℝ →L[ℝ] StrongDual ℝ ℝ :=
    ContinuousLinearMap.smulRight (1 : StrongDual ℝ ℝ) (1 : StrongDual ℝ ℝ)
  let eInv : StrongDual ℝ ℝ →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have he_apply : ∀ x y : ℝ, (e x) y = x * y := by
    intro x y
    simp [e, smul_eq_mul]
  have he_comp : e.comp eInv = ContinuousLinearMap.id ℝ (StrongDual ℝ ℝ) := by
    apply ContinuousLinearMap.ext; intro φ
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, he_apply]
    change φ 1 * x = φ x
    have hmul : x • (1 : ℝ) = x := by simp
    calc φ 1 * x = x * φ 1 := mul_comm _ _
      _ = x • φ 1 := (smul_eq_mul x (φ 1)).symm
      _ = φ (x • (1 : ℝ)) := (map_smul φ x (1 : ℝ)).symm
      _ = φ x := by rw [hmul]
  have heInv_comp : eInv.comp e = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro x
    simp [e, eInv]
  have he_norm : ‖e‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
      rw [he_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    · have h1 := e.le_opNorm (1 : ℝ)
      have h2 := (e (1 : ℝ)).le_opNorm (1 : ℝ)
      rw [he_apply] at h2
      norm_num at h1 h2
      linarith
  have heInv_norm : ‖eInv‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
      simpa [eInv] using φ.le_opNorm (1 : ℝ)
    · have h1 := eInv.le_opNorm (1 : StrongDual ℝ ℝ)
      have h1norm : ‖(1 : StrongDual ℝ ℝ)‖ = 1 := ContinuousLinearMap.norm_id
      rw [h1norm] at h1
      simpa [eInv] using h1
  let p₀ : ℝ → (ℝ →L[ℝ] StrongDual ℝ ℝ) := fun u ↦ (1 + u) • e
  let O : Set ℝ := Icc (-1 / 4 : ℝ) (1 / 4)
  have h1u_pos : ∀ u ∈ O, (3 / 4 : ℝ) ≤ 1 + u := by
    intro u hu
    linarith [hu.1]
  have hp_inv_eq : ∀ u ∈ O, (p₀ u).inverse = (1 + u)⁻¹ • eInv := by
    intro u hu
    have hne : 1 + u ≠ 0 := by linarith [h1u_pos u hu]
    refine ContinuousLinearMap.inverse_eq ?_ ?_
    · apply ContinuousLinearMap.ext; intro φ
      have hcomp := congrArg (fun T : StrongDual ℝ ℝ →L[ℝ] StrongDual ℝ ℝ ↦ T φ) he_comp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
      simp only [p₀, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, hcomp]
    · apply ContinuousLinearMap.ext; intro x
      have hcomp := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T x) heInv_comp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
      simp only [p₀, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, hcomp]
  have hp_inv : ∀ u ∈ O, (p₀ u).IsInvertible := by
    intro u hu
    have hne : 1 + u ≠ 0 := by linarith [h1u_pos u hu]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := (1 + u)⁻¹ • eInv) ?_ ?_
    · apply ContinuousLinearMap.ext; intro φ
      have hcomp := congrArg (fun T : StrongDual ℝ ℝ →L[ℝ] StrongDual ℝ ℝ ↦ T φ) he_comp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
      simp only [p₀, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_smul, inv_mul_cancel₀ hne, one_smul, hcomp]
    · apply ContinuousLinearMap.ext; intro x
      have hcomp := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T x) heInv_comp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hcomp
      simp only [p₀, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, hcomp]
  have hD1 : ∀ v : ℝ, fderiv ℝ (fun w ↦ L_d w v 0) 0 = (v + v ^ 2 / 2) • (1 : StrongDual ℝ ℝ) := by
    intro v
    have hd : HasDerivAt (fun w : ℝ ↦ L_d w v 0) (v + v ^ 2 / 2) 0 := by
      have h1 : HasDerivAt (fun w : ℝ ↦ w * (v + v ^ 2 / 2)) (1 * (v + v ^ 2 / 2)) 0 :=
        (hasDerivAt_id 0).mul_const (v + v ^ 2 / 2)
      have h2 : HasDerivAt (fun w : ℝ ↦ ((0 : ℝ) - w) ^ 2 / 2) 0 0 := by
        have ha : HasDerivAt (fun w : ℝ ↦ (0 : ℝ) - w) (0 - 1) 0 :=
          (hasDerivAt_const (0 : ℝ) (0 : ℝ)).sub (hasDerivAt_id 0)
        have hb : HasDerivAt (fun w : ℝ ↦ ((0 : ℝ) - w) ^ 2)
            ((2 : ℕ) * ((0 : ℝ) - 0) ^ (2 - 1) * (0 - 1)) 0 :=
          (hasDerivAt_pow 2 ((0 : ℝ) - 0)).comp 0 ha
        convert hb.div_const (2 : ℝ) using 1
        norm_num
      have hsub : HasDerivAt (fun w : ℝ ↦ w * (v + v ^ 2 / 2) - ((0 : ℝ) - w) ^ 2 / 2)
          (1 * (v + v ^ 2 / 2) - 0) 0 := h1.sub h2
      convert hsub using 1
      ring
    apply ContinuousLinearMap.ext; intro x
    have hf := congrArg (fun L : StrongDual ℝ ℝ ↦ L x) hd.hasFDerivAt.fderiv
    simpa [smul_eq_mul, mul_comm] using hf
  have hD2 : fderiv ℝ (fun w ↦ L_d 0 w 0) 0 = 0 := by
    have hd : HasDerivAt (fun w : ℝ ↦ L_d 0 w 0) 0 0 := by
      have hconst : (fun w : ℝ ↦ L_d 0 w 0) = fun _ ↦ (0 : ℝ) := by
        ext w; simp [L_d]
      rw [hconst]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    rw [hd.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext; intro x
    simp
  have hD3 : fderiv ℝ (fun w : ℝ ↦ L_d 0 0 w) 0 = 0 := by
    have hd : HasDerivAt (fun w : ℝ ↦ L_d 0 0 w) 0 0 := by
      have h1 : HasDerivAt (fun w : ℝ ↦ (w - 0) ^ 2 / 2) 0 0 := by
        have hsub : (fun w : ℝ ↦ (w - 0) ^ 2 / 2) = fun w ↦ w ^ 2 / 2 := by
          ext w; simp
        rw [hsub]
        convert (hasDerivAt_pow 2 (0 : ℝ)).div_const (2 : ℝ) using 1
        norm_num
      have hneg : HasDerivAt (fun w : ℝ ↦ 0 * (0 + 0 ^ 2 / 2) - (w - 0) ^ 2 / 2) (0 - 0) 0 :=
        (hasDerivAt_const (0 : ℝ) (0 * (0 + 0 ^ 2 / 2))).sub h1
      convert hneg using 1
      norm_num
    rw [hd.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext; intro x
    simp
  have hdel :
      fderiv ℝ (fun w ↦ L_d w 0 0) 0 +
      fderiv ℝ (fun w ↦ L_d 0 w 0) 0 +
      fderiv ℝ (fun w ↦ L_d 0 0 w) 0 = 0 := by
    rw [hD1, hD2, hD3]
    simp
  have hp_deriv : ∀ u : ℝ,
      HasFDerivAt (fun v ↦ fderiv ℝ (fun w ↦ L_d w v 0) 0) (p₀ u) u := by
    intro u
    have hfun : (fun v ↦ fderiv ℝ (fun w ↦ L_d w v 0) 0) =
        fun v ↦ (v + v ^ 2 / 2) • (1 : StrongDual ℝ ℝ) := by
      funext v
      exact hD1 v
    rw [hfun]
    have hscalar : HasDerivAt (fun v : ℝ ↦ v + v ^ 2 / 2) (1 + u) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ v) 1 u := hasDerivAt_id u
      have h2 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) ((2 : ℕ) * u ^ (2 - 1) / 2) u :=
        (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      have hadd := h1.add h2
      convert hadd using 1
      ring
    have hcomp := hscalar.smul_const (1 : StrongDual ℝ ℝ)
    convert hcomp.hasFDerivAt using 1
    apply ContinuousLinearMap.ext; intro x
    apply ContinuousLinearMap.ext; intro y
    simp only [p₀, ContinuousLinearMap.toSpanSingleton_apply, smul_apply,
      one_apply_eq_self, he_apply, smul_eq_mul]
    ring
  have hp_eq : p = p₀ := funext fun u ↦ (hp_deriv u).fderiv
  have hlip_p : LipschitzOnWith (1 : NNReal) p O := by
    rw [hp_eq]
    refine LipschitzOnWith.of_dist_le_mul fun u₁ _ u₂ _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : p₀ u₁ - p₀ u₂ = (u₁ - u₂) • e := by
      simp only [p₀]
      rw [← sub_smul]
      congr 1
      ring
    rw [hdiff, norm_smul, he_norm, mul_one]
    simp
  have hlip_pinv : LipschitzOnWith (2 : NNReal) (fun u ↦ (p u).inverse) O := by
    rw [hp_eq]
    refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
    rw [hp_inv_eq u₁ hu₁, hp_inv_eq u₂ hu₂, dist_eq_norm, dist_eq_norm, ← sub_smul,
      norm_smul, heInv_norm, mul_one]
    have hpos1 : (3 / 4 : ℝ) ≤ 1 + u₁ := h1u_pos u₁ hu₁
    have hpos2 : (3 / 4 : ℝ) ≤ 1 + u₂ := h1u_pos u₂ hu₂
    have hne1 : 1 + u₁ ≠ 0 := by linarith
    have hne2 : 1 + u₂ ≠ 0 := by linarith
    have hsub : (1 + u₁)⁻¹ - (1 + u₂)⁻¹ = (u₂ - u₁) / ((1 + u₁) * (1 + u₂)) := by
      field_simp [hne1, hne2]
      ring
    rw [hsub, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + u₁) * (1 + u₂)),
      abs_sub_comm]
    have hprod : (9 / 16 : ℝ) ≤ (1 + u₁) * (1 + u₂) := by nlinarith
    have hdiv : |u₁ - u₂| / ((1 + u₁) * (1 + u₂)) ≤ |u₁ - u₂| / (9 / 16 : ℝ) := by
      gcongr
    have hconst : |u₁ - u₂| / (9 / 16 : ℝ) ≤ (2 : ℝ) * |u₁ - u₂| := by
      have : 0 ≤ |u₁ - u₂| := abs_nonneg _
      linarith
    simpa [Real.norm_eq_abs] using hdiv.trans hconst
  have hρ_eq : ‖(p 0).inverse‖ = 1 := by
    have h0O : (0 : ℝ) ∈ O := ⟨by norm_num, by norm_num⟩
    rw [hp_eq, hp_inv_eq 0 h0O]
    simp [heInv_norm]
  have hball : closedBall (0 : ℝ) ‖(1 / 4 : ℝ) - 0‖ ⊆ O := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm, sub_zero, sub_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hx
    have hle := abs_le.mp hx
    exact ⟨by linarith [hle.1], hle.2⟩
  exact prop_solveDELNewton_of_pos
    (L_d := L_d)
    (u_ij := 0) (u_ip1_j := 0) (u_i_jp1 := 0)
    (u_im1_j := 0) (u_im1_jp1 := 0) (u_i_jm1 := 0) (u_ip1_jm1 := 0)
    (O := O) (θ := 1) (θbar := 2) (u₀ := 1 / 4)
    (convex_Icc _ _) hball hdel
    (fun u _ ↦ (hp_deriv u).differentiableAt)
    (fun u hu ↦ by change (p u).IsInvertible; rw [hp_eq]; exact hp_inv u hu)
    hlip_p hlip_pinv
    (by norm_num) (by norm_num)
    (by change 0 < ‖(p 0).inverse‖; rw [hρ_eq]; norm_num)
    (by change ‖(1 / 4 : ℝ) - 0‖ ≤
          min (‖(p 0).inverse‖ / ((2 : NNReal) : ℝ))
            (1 / (2 * ((1 : NNReal) : ℝ) * ‖(p 0).inverse‖))
        rw [hρ_eq]; norm_num)

/-- Non-degenerate coupled two-component witness for `prop_solveDELNewtonU_of_pos`: for
`L_dx_dt(W, V) = W.1 * (V.1 + V.1 ^ 2 / 2) + W.2 * (2 * V.2 + V.1)` on `E = ℝ × ℝ`, the
cross-coupled mixed derivative `p(U)` has non-constant inverse on
`O = [-1/4, 1/4] × [-1/4, 1/4]` with `θ = 1`, `θbar = 2`, `ρ^* = 1` at `U^{i+1} = 0`,
and Newton iterations (`newtonIter`) starting from `U₀ = (1/4, 1/4)` converge
quadratically to `(0, 0)`. -/
theorem concrete_nonlinear_coupled_newtonU_converges :
    let L_dx_dt : (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
      fun W V ↦ W.1 * (V.1 + V.1 ^ 2 / 2) + W.2 * (2 * V.2 + V.1)
    let f : (ℝ × ℝ) → StrongDual ℝ (ℝ × ℝ) := fun U ↦
      fderiv ℝ (fun W ↦ L_dx_dt 0 W) 0 +
      fderiv ℝ (fun W ↦ L_dx_dt W U) 0
    let p : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ)) :=
      fderiv ℝ (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) 0)
    (∀ n,
      newtonIter f (1 / 4, 1 / 4) n ∈
        Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (-1 / 4 : ℝ) (1 / 4) ∧
      ‖newtonIter f (1 / 4, 1 / 4) n - (0, 0)‖ ≤
        (1 / 2 : ℝ) ^ n * ‖((1 / 4 : ℝ), (1 / 4 : ℝ)) - (0, 0)‖ ∧
      ‖newtonIter f (1 / 4, 1 / 4) (n + 1) - (0, 0)‖ ≤
        ‖(p (0, 0)).inverse‖ * (1 : ℝ) * ‖newtonIter f (1 / 4, 1 / 4) n - (0, 0)‖ ^ 2) ∧
    Tendsto (newtonIter f (1 / 4, 1 / 4)) atTop (𝓝 (0, 0)) := by
  intro L_dx_dt f p
  let p₀ : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ)) := fun U ↦
    ((1 + U.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let O : Set (ℝ × ℝ) := Icc (-1 / 4 : ℝ) (1 / 4) ×ˢ Icc (-1 / 4 : ℝ) (1 / 4)
  have h1u_pos : ∀ U ∈ O, (3 / 4 : ℝ) ≤ 1 + U.1 := fun U hU ↦ by linarith [hU.1.1]
  let q : (ℝ × ℝ) → (StrongDual ℝ (ℝ × ℝ) →L[ℝ] ℝ × ℝ) := fun U ↦
    ((1 + U.1)⁻¹ • ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).prod
      ((1 / 2 : ℝ) • (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) -
        (1 + U.1)⁻¹ • ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))))
  have hp_apply : ∀ U v w : ℝ × ℝ,
      p₀ U v w = (1 + U.1) * v.1 * w.1 + (2 * v.2 + v.1) * w.2 := by
    intro U v w
    simp [p₀, smul_eq_mul]
  have hq_apply : ∀ (U : ℝ × ℝ) (φ : StrongDual ℝ (ℝ × ℝ)),
      q U φ = ((1 + U.1)⁻¹ * φ (1, 0), (1 / 2 : ℝ) * (φ (0, 1) - (1 + U.1)⁻¹ * φ (1, 0))) :=
    fun _ _ ↦ rfl
  have hpq : ∀ U ∈ O, (p₀ U).comp (q U) = ContinuousLinearMap.id ℝ (StrongDual ℝ (ℝ × ℝ)) := by
    intro U hU
    have hne : 1 + U.1 ≠ 0 := by linarith [h1u_pos U hU]
    apply ContinuousLinearMap.ext; intro φ
    apply ContinuousLinearMap.ext; intro w
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hφw : φ w = w.1 * φ (1, 0) + w.2 * φ (0, 1) := by
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hp_apply, hq_apply]
    rw [hφw]
    field_simp [hne]
    ring
  have hqp : ∀ U ∈ O, (q U).comp (p₀ U) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    intro U hU
    have hne : 1 + U.1 ≠ 0 := by linarith [h1u_pos U hU]
    apply ContinuousLinearMap.ext; intro v
    ext
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hp_apply, hq_apply]
      field_simp [hne]; ring
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hp_apply, hq_apply]
      field_simp [hne]; ring
  have hpinv_eq : ∀ U ∈ O, (p₀ U).inverse = q U := fun U hU ↦
    ContinuousLinearMap.inverse_eq (hpq U hU) (hqp U hU)
  have hp_inv : ∀ U ∈ O, (p₀ U).IsInvertible := fun U hU ↦
    ContinuousLinearMap.IsInvertible.of_inverse (hpq U hU) (hqp U hU)
  have h0O : ((0 : ℝ), (0 : ℝ)) ∈ O :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hnorm_p0_inv : ‖(p₀ (0, 0)).inverse‖ = 1 := by
    rw [hpinv_eq (0, 0) h0O]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
      rw [one_mul, hq_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have ha : |φ (1, 0)| ≤ ‖φ‖ := by
        simpa [Real.norm_eq_abs, h10] using φ.le_opNorm ((1 : ℝ), (0 : ℝ))
      have hb : |φ (0, 1)| ≤ ‖φ‖ := by
        simpa [Real.norm_eq_abs, h01] using φ.le_opNorm ((0 : ℝ), (1 : ℝ))
      refine max_le (by simpa using ha) ?_
      have htri : |φ (0, 1) - (1 + (0 : ℝ))⁻¹ * φ (1, 0)| ≤ |φ (0, 1)| + |φ (1, 0)| := by
        simpa using abs_sub (φ (0, 1)) (φ (1, 0))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    · let φ₀ : StrongDual ℝ (ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ
      have hφ₀_norm : ‖φ₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        simpa [φ₀, one_mul] using norm_fst_le w
      have hq_ge := (q (0, 0)).le_opNorm φ₀
      have hq_val : ‖q (0, 0) φ₀‖ = 1 := by
        rw [hq_apply]; simp [φ₀, Prod.norm_def]; norm_num
      rw [hq_val] at hq_ge
      nlinarith [norm_nonneg (q (0, 0))]
  have hD0 : fderiv ℝ (fun W ↦ L_dx_dt 0 W) 0 = 0 := by
    have hconst : (fun W ↦ L_dx_dt 0 W) = fun _ ↦ (0 : ℝ) := by
      ext W; simp [L_dx_dt]
    rw [hconst]
    exact (hasFDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)).fderiv
  have hD1 : ∀ V : ℝ × ℝ,
      fderiv ℝ (fun W ↦ L_dx_dt W V) 0 =
        (V.1 + V.1 ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * V.2 + V.1) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    intro V
    let L₀ : (ℝ × ℝ) →L[ℝ] ℝ :=
      (V.1 + V.1 ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * V.2 + V.1) • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hfun : (fun W ↦ L_dx_dt W V) = L₀ := by
      ext W
      simp [L_dx_dt, L₀, smul_eq_mul]; ring
    rw [hfun]
    exact L₀.hasFDerivAt.fderiv
  have hdel :
      fderiv ℝ (fun W ↦ L_dx_dt 0 W) 0 +
      fderiv ℝ (fun W ↦ L_dx_dt W (0, 0)) 0 = 0 := by
    simp [hD0, hD1]
  have hp_deriv : ∀ U : ℝ × ℝ,
      HasFDerivAt (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) 0) (p₀ U) U := by
    intro U
    have hfun : (fun V ↦ fderiv ℝ (fun W ↦ L_dx_dt W V) 0) =
        fun V ↦ (V.1 + V.1 ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * V.2 + V.1) • ContinuousLinearMap.snd ℝ ℝ ℝ := funext hD1
    rw [hfun]
    have h1 : HasFDerivAt (fun V : ℝ × ℝ ↦ V.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) U :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun V : ℝ × ℝ ↦ V.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
      hasFDerivAt_snd
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) U.1 U.1 := by
      simpa using (hasDerivAt_pow 2 U.1).div_const 2
    have hcomp1 : HasFDerivAt (fun V : ℝ × ℝ ↦ V.1 + V.1 ^ 2 / 2)
        ((1 + U.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) U := by
      have hadd := h1.add (hsq.comp_hasFDerivAt U h1)
      rw [add_smul, one_smul]
      exact hadd
    have hcomp2 : HasFDerivAt (fun V : ℝ × ℝ ↦ 2 * V.2 + V.1)
        ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ) U := by
      simpa using (h2.const_mul (2 : ℝ)).fun_add h1
    have hsm1 := hcomp1.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hsm2 := hcomp2.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact hsm1.add hsm2
  have hp_eq : p = p₀ := funext fun U ↦ (hp_deriv U).fderiv
  have hlip_p : LipschitzOnWith (1 : NNReal) p O := by
    rw [hp_eq]
    refine LipschitzOnWith.of_dist_le_mul fun U₁ _ U₂ _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    have hdiff : (p₀ U₁ - p₀ U₂) v w = (U₁.1 - U₂.1) * v.1 * w.1 := by
      simp [hp_apply]; ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_mul]
    have hU1 : |U₁.1 - U₂.1| ≤ ‖U₁ - U₂‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (U₁ - U₂)
    have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
    have hw1 : |w.1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_fst_le w
    calc |U₁.1 - U₂.1| * |v.1| * |w.1|
        ≤ ‖U₁ - U₂‖ * ‖v‖ * ‖w‖ := by gcongr
      _ = ((1 : NNReal) : ℝ) * ‖U₁ - U₂‖ * ‖v‖ * ‖w‖ := by norm_num
  have hlip_q : LipschitzOnWith (2 : NNReal) (fun U ↦ (p U).inverse) O := by
    rw [hp_eq]
    refine LipschitzOnWith.of_dist_le_mul fun U₁ hU₁ U₂ hU₂ ↦ ?_
    rw [hpinv_eq U₁ hU₁, hpinv_eq U₂ hU₂, dist_eq_norm, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
    have hpos1 : (3 / 4 : ℝ) ≤ 1 + U₁.1 := h1u_pos U₁ hU₁
    have hpos2 : (3 / 4 : ℝ) ≤ 1 + U₂.1 := h1u_pos U₂ hU₂
    have hne1 : 1 + U₁.1 ≠ 0 := by linarith
    have hne2 : 1 + U₂.1 ≠ 0 := by linarith
    have hdiff : (q U₁ - q U₂) φ =
        (((1 + U₁.1)⁻¹ - (1 + U₂.1)⁻¹) * φ (1, 0),
          -(1 / 2 : ℝ) * ((1 + U₁.1)⁻¹ - (1 + U₂.1)⁻¹) * φ (1, 0)) := by
      ext <;> simp [hq_apply] <;> ring
    rw [hdiff, Prod.norm_def]
    have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have hφ10 : |φ (1, 0)| ≤ ‖φ‖ := by
      simpa [Real.norm_eq_abs, h10] using φ.le_opNorm ((1 : ℝ), (0 : ℝ))
    have hsub : (1 + U₁.1)⁻¹ - (1 + U₂.1)⁻¹ =
        (U₂.1 - U₁.1) / ((1 + U₁.1) * (1 + U₂.1)) := by
      field_simp [hne1, hne2]; ring
    have hinv_le : |(1 + U₁.1)⁻¹ - (1 + U₂.1)⁻¹| ≤ 2 * |U₁.1 - U₂.1| := by
      rw [hsub, abs_div, abs_of_pos (by positivity : 0 < (1 + U₁.1) * (1 + U₂.1)), abs_sub_comm]
      have hprod : (9 / 16 : ℝ) ≤ (1 + U₁.1) * (1 + U₂.1) := by nlinarith
      have hdiv : |U₁.1 - U₂.1| / ((1 + U₁.1) * (1 + U₂.1)) ≤ |U₁.1 - U₂.1| / (9 / 16 : ℝ) := by
        gcongr
      have hle2 : |U₁.1 - U₂.1| / (9 / 16 : ℝ) ≤ 2 * |U₁.1 - U₂.1| := by
        have := abs_nonneg (U₁.1 - U₂.1); linarith
      exact hdiv.trans hle2
    have hU1 : |U₁.1 - U₂.1| ≤ ‖U₁ - U₂‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (U₁ - U₂)
    have hfst : ‖((1 + U₁.1)⁻¹ - (1 + U₂.1)⁻¹) * φ (1, 0)‖ ≤ 2 * ‖U₁ - U₂‖ * ‖φ‖ := by
      rw [Real.norm_eq_abs, abs_mul]
      calc |(1 + U₁.1)⁻¹ - (1 + U₂.1)⁻¹| * |φ (1, 0)|
          ≤ (2 * |U₁.1 - U₂.1|) * ‖φ‖ := by gcongr
        _ ≤ 2 * ‖U₁ - U₂‖ * ‖φ‖ := by gcongr
    have hsnd : ‖-(1 / 2 : ℝ) * ((1 + U₁.1)⁻¹ - (1 + U₂.1)⁻¹) * φ (1, 0)‖ ≤
        2 * ‖U₁ - U₂‖ * ‖φ‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |(1 + U₁.1)⁻¹ - (1 + U₂.1)⁻¹| * |φ (1, 0)|
          ≤ (1 / 2 : ℝ) * (2 * |U₁.1 - U₂.1|) * ‖φ‖ := by gcongr
        _ ≤ 1 * ‖U₁ - U₂‖ * ‖φ‖ := by
          have := norm_nonneg φ
          nlinarith [hU1]
        _ ≤ 2 * ‖U₁ - U₂‖ * ‖φ‖ := by
          have := norm_nonneg φ
          have := norm_nonneg (U₁ - U₂)
          nlinarith
    simpa using max_le hfst hsnd
  have hball : closedBall ((0 : ℝ), (0 : ℝ)) ‖((1 / 4 : ℝ), (1 / 4 : ℝ)) - (0, 0)‖ ⊆ O := by
    intro x hx
    have hnorm14 : ‖((1 / 4 : ℝ), (1 / 4 : ℝ)) - (0, 0)‖ = 1 / 4 := by
      simp [Prod.norm_def]
    rw [mem_closedBall, dist_eq_norm, show x - ((0 : ℝ), (0 : ℝ)) = x from sub_zero x,
      hnorm14, Prod.norm_def] at hx
    have hx1 := abs_le.mp (le_of_max_le_left hx)
    have hx2 := abs_le.mp (le_of_max_le_right hx)
    exact ⟨⟨by linarith [hx1.1], hx1.2⟩, ⟨by linarith [hx2.1], hx2.2⟩⟩
  have h0eq : (0 : ℝ × ℝ) = (0, 0) := rfl
  exact prop_solveDELNewtonU_of_pos
    (L_dx_dt := L_dx_dt) (U_im1 := 0) (U_i := 0) (U_ip1 := 0)
    (O := O) (θ := 1) (θbar := 2) (U₀ := (1 / 4, 1 / 4))
    ((convex_Icc _ _).prod (convex_Icc _ _)) hball hdel
    (fun U _ ↦ (hp_deriv U).differentiableAt)
    (fun U hU ↦ by change (p U).IsInvertible; rw [hp_eq]; exact hp_inv U hU)
    hlip_p hlip_q
    (by norm_num) (by norm_num)
    (by change 0 < ‖(p (0 : ℝ × ℝ)).inverse‖; rw [h0eq, hp_eq, hnorm_p0_inv]; norm_num)
    (by
      change ‖((1 / 4 : ℝ), (1 / 4 : ℝ)) - (0 : ℝ × ℝ)‖ ≤
        min (‖(p (0 : ℝ × ℝ)).inverse‖ / ((2 : NNReal) : ℝ))
          (1 / (2 * ((1 : NNReal) : ℝ) * ‖(p (0 : ℝ × ℝ)).inverse‖))
      rw [h0eq, hp_eq, hnorm_p0_inv]
      have hnorm14 : ‖((1 / 4 : ℝ), (1 / 4 : ℝ)) - (0, 0)‖ = 1 / 4 := by
        simp [Prod.norm_def]
      rw [hnorm14]; norm_num)

end NonlinearWitness

end Papers.arxiv_2308_05082
