module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. W. Collins, C. L. Hall, S. J. Hogan,
   "The rocking can: a reduced equation of motion and a matched asymptotic solution",
   arXiv:2302.08335v1, https://arxiv.org/abs/2302.08335v1, DOI: https://doi.org/10.1137/23m1551031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Papers.arxiv_2302_08335.FrobeniusSeries
public import TauCeti.Analysis.Complex.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Hypergeometric Solution, Initial-Condition Extraction, and Source Notes

Formalizes the exact Gauss hypergeometric (`₂F₁`) basis solutions to the Section 4.1 Frobenius ODE
(`eq01:hyper_geom`), the Section 4.2 initial-condition extraction of `B_0` and `B_{-2}`
(`eq01:psi_diff_phi_small_phi`, `eq01:simultaneous`, `eq01:A_sol`, `eq01:B_sol`), the Appendix C
angular-momentum correspondence (`app:bzero_and_btwo`), and a counterexample on
`RockingCan.benchmarkCan` to the sign typo in Batista's parameter `\rho` printed in
`main.tex` line 504.

## Main declarations

* `Papers.arxiv_2302_08335.RockingCan.batistaRhoPrinted`, `batistaRhoTrue`, `hyperGeomSol₁`,
  `hyperGeomSol₂`, `hyperGeomSol₁_frobODEℂ_eq_zero`, `hyperGeomSol₂_frobODEℂ_eq_zero`, and
  `printed_hyperGeomSol₁_ne_zero_benchmark`.
* `Papers.arxiv_2302_08335.RockingCan.psiDerivSmallPhi`, `psiDerivSmallPhi_isBigO`,
  `frobWronskian`, `B0Exact`, `Bm2Exact`, `simultaneous_solve_iff`, `B0Approx`, `Bm2Approx`,
  `B0Exact_sub_B0Approx_isBigO`, `Bm2Exact_sub_Bm2Approx_isBigO`, and
  `B0Approx_sub_angMomB_isBigO`.

## Source correspondence

*  (`main.tex`, lines 499–504).
* , , ,
   (`main.tex`, lines 628–657).
*  (`appendix.tex`, lines 52–62).

## Formalization Notes

* `printed_hyperGeomSol₁_ne_zero_benchmark`: `main.tex` line 504 prints
  `\rho = (9 + 4\gamma + 4 i \beta)/16` instead of `\rho = (9 - 4\gamma - 4 i \beta)/16`; on
  `RockingCan.benchmarkCan` at `\phi = \pi / 2`, the printed formula gives a nonzero ODE residual.
-/

public section
noncomputable section

open scoped Asymptotics ComplexConjugate Topology

namespace Papers.arxiv_2302_08335

section BatistaHypergeometric

private lemma sin_gt_half_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Set.Ioo (Real.pi / 6) (5 * Real.pi / 6)) :
    (1 / 2 : ℝ) < Real.sin φ := by
  rcases le_total φ (Real.pi / 2) with hle | hge
  · rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, hφ.1], hle⟩ hφ.1
  · rw [← Real.sin_pi_sub φ, ← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos, hφ.2], by linarith⟩ (by linarith [hφ.2])

private lemma hasDerivAt_ofReal_cot {φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (Real.cot u : ℂ)) (-(1 + (Real.cot φ : ℂ) ^ 2)) φ := by
  have hc : HasDerivAt (fun u ↦ Real.cos u / Real.sin u)
      ((-Real.sin φ * Real.sin φ - Real.cos φ * Real.cos φ) / Real.sin φ ^ 2) φ :=
    (Real.hasDerivAt_cos φ).div (Real.hasDerivAt_sin φ) hsin
  have hdc : HasDerivAt Real.cot (-(1 / Real.sin φ ^ 2)) φ := by
    convert hc using 1; · ext u; exact Real.cot_eq_cos_div_sin u
    · have := Real.sin_sq_add_cos_sq φ; field_simp [hsin]; linarith
  convert hdc.ofReal_comp using 1
  have h1 : Real.cot φ ^ 2 + 1 = 1 / Real.sin φ ^ 2 := by
    rw [Real.cot_eq_cos_div_sin]; have := Real.sin_sq_add_cos_sq φ; field_simp [hsin]; linarith
  exact_mod_cast show -(1 + Real.cot φ ^ 2) = -(1 / Real.sin φ ^ 2) by rw [add_comm 1 _, h1]

private lemma norm_batistaZ_lt_one {φ : ℝ} (hφ : φ ∈ Set.Ioo (Real.pi / 6) (5 * Real.pi / 6)) :
    ‖(1 / 2 : ℂ) - Complex.I / 2 * (Real.cot φ : ℂ)‖ < 1 := by
  have hs := sin_gt_half_of_mem_Ioo hφ
  have hs0 : Real.sin φ ≠ 0 := (by linarith : 0 < Real.sin φ).ne'
  have hsq : ‖(1 / 2 : ℂ) - Complex.I / 2 * (Real.cot φ : ℂ)‖ ^ 2 < 1 := by
    rw [show (1 / 2 : ℂ) - Complex.I / 2 * (Real.cot φ : ℂ) =
      ((1 / 2 : ℝ) : ℂ) + ((-Real.cot φ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one, zero_add]
    have hcot : Real.cot φ ^ 2 + 1 = (Real.sin φ ^ 2)⁻¹ := by
      rw [Real.cot_eq_cos_div_sin]; have := Real.sin_sq_add_cos_sq φ; field_simp [hs0]; linarith
    have hs4 : (1 / 4 : ℝ) < Real.sin φ ^ 2 := by nlinarith
    have hinv : (Real.sin φ ^ 2)⁻¹ < 4 := by
      rw [inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos (by linarith))]; linarith
    nlinarith
  nlinarith [norm_nonneg ((1 / 2 : ℂ) - Complex.I / 2 * (Real.cot φ : ℂ))]

private lemma cot_pm_I_mem_slitPlane (φ : ℝ) (s : ℝ) (hs : s ≠ 0) :
    (Real.cot φ : ℂ) + (s : ℂ) * Complex.I ∈ Complex.slitPlane ∧
      (Real.cot φ : ℂ) + (s : ℂ) * Complex.I ≠ 0 := by
  have him : ((Real.cot φ : ℂ) + (s : ℂ) * Complex.I).im = s := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  refine ⟨?_, fun h ↦ hs ?_⟩
  · rw [Complex.slitPlane_eq_union]; right
    change ((Real.cot φ : ℂ) + (s : ℂ) * Complex.I).im ≠ 0; rwa [him]
  · have h' := congrArg Complex.im h; rwa [him, Complex.zero_im] at h'

private lemma batista_param_ne_neg_nat {s : ℂ} (hs : s.im ≠ 0) (n : ℕ) :
    (1 - 2 * s) + (n : ℂ) ≠ 0 ∧ (1 + 2 * s) + (n : ℂ) ≠ 0 := by
  constructor <;> intro h <;> have him := congrArg Complex.im h <;> simp at him <;>
    exact hs (by linarith)

private lemma batista_ode_residual (can : RockingCan) (α δ a b c : ℂ)
    (hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0)
    (hrel : a = δ - 1 / 2 + α ∧ b = δ + 3 / 2 + α ∧ c = 1 + 2 * α)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo (Real.pi / 6) (5 * Real.pi / 6)) :
    let ψ : ℝ → ℂ := fun u ↦ (Real.sin u : ℂ) ^ (-(3 / 2 : ℂ)) *
      ((Real.cot u : ℂ) + Complex.I) ^ α * ((Real.cot u : ℂ) - Complex.I) ^ δ *
      ordinaryHypergeometric a b c ((1 / 2 : ℂ) - Complex.I / 2 * (Real.cot u : ℂ))
    can.frobODEℂ (ψ φ) (deriv ψ φ) (deriv (deriv ψ) φ) φ =
      ψ φ * ((-2 + 2 * Complex.I * (Real.cot φ : ℂ)) *
          (δ ^ 2 - (((9 - 4 * can.gamma : ℝ) : ℂ) / 16 - (can.beta / 4 : ℝ) * Complex.I)) +
        (-2 - 2 * Complex.I * (Real.cot φ : ℂ)) *
          (α ^ 2 - (((9 - 4 * can.gamma : ℝ) : ℂ) / 16 + (can.beta / 4 : ℝ) * Complex.I))) := by
  intro ψ
  let zf : ℝ → ℂ := fun u ↦ (1 / 2 : ℂ) - Complex.I / 2 * (Real.cot u : ℂ)
  let Pf : ℝ → ℂ := fun u ↦ (Real.sin u : ℂ) ^ (-(3 / 2 : ℂ)) *
    ((Real.cot u : ℂ) + Complex.I) ^ α * ((Real.cot u : ℂ) - Complex.I) ^ δ
  let Ff : ℝ → ℂ := fun u ↦ ordinaryHypergeometric a b c (zf u)
  let Lf : ℝ → ℂ := fun u ↦ (-(3 / 2 : ℂ) - α - δ) * (Real.cot u : ℂ) + Complex.I * (α - δ)
  let zpf : ℝ → ℂ := fun u ↦ (Complex.I / 2) * (1 + (Real.cot u : ℂ) ^ 2)
  let dFf : ℝ → ℂ := fun u ↦ deriv (ordinaryHypergeometric a b c) (zf u)
  let ddFf : ℝ → ℂ := fun u ↦ deriv (deriv (ordinaryHypergeometric a b c)) (zf u)
  have hcpow_sub : ∀ {z p : ℂ}, z ≠ 0 → z ^ (p - 1) * z = z ^ p := fun {z p} hz0 ↦ by
    calc z ^ (p - 1) * z = z ^ (p - 1) * z ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = z ^ (p - 1 + 1) := (Complex.cpow_add (p - 1) 1 hz0).symm
      _ = z ^ p := by rw [sub_add_cancel]
  have hU_deriv : ∀ u ∈ Set.Ioo (Real.pi / 6) (5 * Real.pi / 6),
      HasDerivAt zf (zpf u) u ∧ HasDerivAt Pf (Pf u * Lf u) u ∧
      HasDerivAt Ff (dFf u * zpf u) u ∧ HasDerivAt dFf (ddFf u * zpf u) u ∧
      HasDerivAt Lf ((-(3 / 2 : ℂ) - α - δ) * (-(1 + (Real.cot u : ℂ) ^ 2))) u ∧
      HasDerivAt zpf (-(Complex.I * (Real.cot u : ℂ) * (1 + (Real.cot u : ℂ) ^ 2))) u := by
    intro u hu
    have hsu_pos : 0 < Real.sin u := by linarith [sin_gt_half_of_mem_Ioo hu]
    have hsu : Real.sin u ≠ 0 := hsu_pos.ne'
    have hcot := hasDerivAt_ofReal_cot hsu
    have hz : HasDerivAt zf (zpf u) u := by
      convert (hasDerivAt_const u (1 / 2 : ℂ)).fun_sub (hcot.const_mul (Complex.I / 2)) using 1
      dsimp only [zpf]; ring
    have hsinC : HasDerivAt (fun v : ℝ ↦ (Real.sin v : ℂ)) (Real.cos u : ℂ) u :=
      (Real.hasDerivAt_sin u).ofReal_comp
    have hsin_slit : (Real.sin u : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.slitPlane_eq_union]; left
      change 0 < ((Real.sin u : ℂ)).re; rwa [Complex.ofReal_re]
    have hpI := cot_pm_I_mem_slitPlane u 1 one_ne_zero
    rw [Complex.ofReal_one, one_mul] at hpI
    obtain ⟨hpI_slit, hpI0⟩ := hpI
    have hmI := cot_pm_I_mem_slitPlane u (-1) (by norm_num)
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hmI
    obtain ⟨hmI_slit, hmI0⟩ := hmI
    have hsin0 : (Real.sin u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsu
    have hP1 :=
      ((Complex.hasStrictDerivAt_cpow_const (c := -(3 / 2 : ℂ)) hsin_slit).hasDerivAt).comp u
        hsinC
    have hP2 := ((Complex.hasStrictDerivAt_cpow_const (c := α) hpI_slit).hasDerivAt).comp u
      (hcot.add_const Complex.I)
    have hP3 := ((Complex.hasStrictDerivAt_cpow_const (c := δ) hmI_slit).hasDerivAt).comp u
      (hcot.sub_const Complex.I)
    have hcos : (Real.cos u : ℂ) = (Real.cot u : ℂ) * (Real.sin u : ℂ) := by
      rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, div_mul_cancel₀ _ hsin0]
    have h1t2 : 1 + (Real.cot u : ℂ) ^ 2 =
        ((Real.cot u : ℂ) + Complex.I) * ((Real.cot u : ℂ) - Complex.I) := by
      ring_nf; rw [Complex.I_sq]; ring
    have hP : HasDerivAt Pf (Pf u * Lf u) u := by
      convert (hP1.fun_mul hP2).fun_mul hP3 using 1
      · ext i; rfl
      · rw [hcos, h1t2]
        have h1 : (Real.sin u : ℂ) ^ (-(3 / 2 : ℂ) - 1) * (Real.sin u : ℂ) =
            (Real.sin u : ℂ) ^ (-(3 / 2 : ℂ)) := hcpow_sub hsin0
        have h2 : ((Real.cot u : ℂ) + Complex.I) ^ (α - 1) * ((Real.cot u : ℂ) + Complex.I) =
            ((Real.cot u : ℂ) + Complex.I) ^ α := hcpow_sub hpI0
        have h3 : ((Real.cot u : ℂ) - Complex.I) ^ (δ - 1) * ((Real.cot u : ℂ) - Complex.I) =
            ((Real.cot u : ℂ) - Complex.I) ^ δ := hcpow_sub hmI0
        dsimp only [Function.comp_def, Pf, Lf]
        linear_combination ((3 / 2 : ℂ) * (Real.cot u : ℂ) *
            ((Real.cot u : ℂ) + Complex.I) ^ α * ((Real.cot u : ℂ) - Complex.I) ^ δ) * h1 +
          (α * ((Real.cot u : ℂ) - Complex.I) * (Real.sin u : ℂ) ^ (-(3 / 2 : ℂ)) *
            ((Real.cot u : ℂ) - Complex.I) ^ δ) * h2 +
          (δ * ((Real.cot u : ℂ) + Complex.I) * (Real.sin u : ℂ) ^ (-(3 / 2 : ℂ)) *
            ((Real.cot u : ℂ) + Complex.I) ^ α) * h3
    have hzu : ‖zf u‖ < 1 := norm_batistaZ_lt_one hu
    have hf' := hasDerivAt_ordinaryHypergeometric a b hc hzu
    have hF : HasDerivAt Ff (dFf u * zpf u) u := by
      simpa only [Function.comp_def, dFf, hf'.deriv] using hf'.comp u hz
    have hdF : HasDerivAt dFf (ddFf u * zpf u) u := by
      have hc1 : ∀ n : ℕ, (c + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
        simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (n + 1)
      have h1 := (hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hzu).const_mul (a * b / c)
      have hnhd : deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 (zf u)]
          fun w ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w :=
        Filter.mem_of_superset
          ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).mem_nhds
            (by simpa [Metric.mem_ball, dist_zero_right] using hzu))
          fun w hw ↦ deriv_ordinaryHypergeometric a b hc
            (by simpa [Metric.mem_ball, dist_zero_right] using hw)
      have hd := h1.congr_of_eventuallyEq hnhd
      have hdu : HasDerivAt (deriv (ordinaryHypergeometric a b c)) (ddFf u) (zf u) := by
        simpa only [ddFf, ← hd.deriv] using hd
      exact hdu.comp u hz
    have hL : HasDerivAt Lf ((-(3 / 2 : ℂ) - α - δ) * (-(1 + (Real.cot u : ℂ) ^ 2))) u := by
      convert (hcot.const_mul (-(3 / 2 : ℂ) - α - δ)).add_const (Complex.I * (α - δ)) using 1
    have hzp : HasDerivAt zpf (-(Complex.I * (Real.cot u : ℂ) * (1 + (Real.cot u : ℂ) ^ 2))) u := by
      have hsq : HasDerivAt (fun v : ℝ ↦ (Real.cot v : ℂ) ^ 2)
          (2 * (Real.cot u : ℂ) * -(1 + (Real.cot u : ℂ) ^ 2)) u := by
        convert hcot.pow 2 using 1; simp only [Nat.add_one_sub_one, pow_one]; ring
      convert ((hasDerivAt_const u (1 : ℂ)).fun_add hsq).const_mul (Complex.I / 2) using 1; ring
    exact ⟨hz, hP, hF, hdF, hL, hzp⟩
  have hψ1_ev : ∀ᶠ u in 𝓝 φ, deriv ψ u = Pf u * (Lf u * Ff u + zpf u * dFf u) := by
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hφ) fun u hu ↦ ?_
    obtain ⟨_, hP, hF, _, _, _⟩ := hU_deriv u hu
    change deriv (fun v ↦ Pf v * Ff v) u = _; rw [(hP.fun_mul hF).deriv]; ring
  obtain ⟨_, hP, hF, hdF, hL, hzp⟩ := hU_deriv φ hφ
  have hψ2 := (hP.fun_mul ((hL.fun_mul hF).fun_add (hzp.fun_mul hdF))).congr_of_eventuallyEq
    hψ1_ev
  have hgauss : zf φ * (1 - zf φ) * ddFf φ + (c - (a + b + 1) * zf φ) * dFf φ - a * b * Ff φ =
      0 :=
    ordinaryHypergeometric_ode a b hc (norm_batistaZ_lt_one hφ)
  have hzp2 : zpf φ * (ddFf φ * zpf φ) =
      -(1 + (Real.cot φ : ℂ) ^ 2) * (zf φ * (1 - zf φ) * ddFf φ) := by
    dsimp only [zpf, zf]
    linear_combination (1 + (Real.cot φ : ℂ) ^ 2) * ddFf φ / 4 * Complex.I_sq
  have hI2 : Complex.I ^ 2 + 1 = 0 := by rw [Complex.I_sq]; norm_num
  rw [can.frobODEℂ_def, hψ1_ev.self_of_nhds, hψ2.deriv]
  change (Pf φ * Lf φ * (Lf φ * Ff φ + zpf φ * dFf φ) +
      Pf φ * ((-(3 / 2 : ℂ) - α - δ) * -(1 + (Real.cot φ : ℂ) ^ 2) * Ff φ +
        Lf φ * (dFf φ * zpf φ) +
        (-(Complex.I * (Real.cot φ : ℂ) * (1 + (Real.cot φ : ℂ) ^ 2)) * dFf φ +
          zpf φ * (ddFf φ * zpf φ)))) +
      3 * (Real.cot φ : ℂ) * (Pf φ * (Lf φ * Ff φ + zpf φ * dFf φ)) -
      ((can.gamma : ℂ) + (can.beta : ℂ) * (Real.cot φ : ℂ)) * (Pf φ * Ff φ) = _
  rw [hzp2]
  change _ = Pf φ * Ff φ * _
  rcases hrel with ⟨rfl, rfl, rfl⟩; dsimp only [Lf, zpf, zf]
  rw [show ((9 - 4 * can.gamma : ℝ) : ℂ) = 9 - 4 * (can.gamma : ℂ) from by push_cast; rfl,
    show ((can.beta / 4 : ℝ) : ℂ) = (can.beta : ℂ) / 4 from by push_cast; rfl]
  linear_combination -(1 + (Real.cot φ : ℂ) ^ 2) * Pf φ * hgauss +
    (Pf φ * (Ff φ * α ^ 2 - 2 * Ff φ * α * δ - Ff φ * (can.beta : ℂ) * (Real.cot φ : ℂ) +
      Ff φ * δ ^ 2 + α * dFf φ * (Real.cot φ : ℂ) ^ 2 + α * dFf φ -
      δ * dFf φ * (Real.cot φ : ℂ) ^ 2 - δ * dFf φ)) * hI2

end BatistaHypergeometric

namespace RockingCan

section HypergeometricSolutions

variable (can : RockingCan)
/-- Printed Batista parameter $\rho_{\mathrm{printed}} = (9 + 4\gamma + 4 i \beta) / 16$ from
`main.tex` line 504. -/
def batistaRhoPrinted : ℂ := ((9 + 4 * can.gamma : ℝ) : ℂ) / 16 + (can.beta / 4 : ℝ) * Complex.I
theorem batistaRhoPrinted_def :
    can.batistaRhoPrinted = ((9 + 4 * can.gamma : ℝ) : ℂ) / 16 + (can.beta / 4 : ℝ) * Complex.I :=
  by rfl
/-- True Batista parameter $\rho = (9 - 4\gamma - 4 i \beta) / 16$ satisfying the Frobenius ODE
(4.2). -/
def batistaRhoTrue : ℂ := ((9 - 4 * can.gamma : ℝ) : ℂ) / 16 - (can.beta / 4 : ℝ) * Complex.I
theorem batistaRhoTrue_def :
    can.batistaRhoTrue = ((9 - 4 * can.gamma : ℝ) : ℂ) / 16 - (can.beta / 4 : ℝ) * Complex.I :=
  by rfl
/-- First hypergeometric basis solution $\psi_1(\phi; \rho)$ in (4.3). -/
def hyperGeomSol₁ (ρ : ℂ) (φ : ℝ) : ℂ :=
  let s := Complex.sqrt ρ; let sb := conj s
  (Real.sin φ : ℂ) ^ (-(3 / 2 : ℂ)) * ((Real.cot φ : ℂ) + Complex.I) ^ (-sb) *
    ((Real.cot φ : ℂ) - Complex.I) ^ s *
    ordinaryHypergeometric (s - 1 / 2 - sb) (s + 3 / 2 - sb) (1 - 2 * sb)
      ((1 / 2 : ℂ) - Complex.I / 2 * (Real.cot φ : ℂ))
theorem hyperGeomSol₁_def (ρ : ℂ) (φ : ℝ) : hyperGeomSol₁ ρ φ =
    let s := Complex.sqrt ρ; let sb := conj s
    (Real.sin φ : ℂ) ^ (-(3 / 2 : ℂ)) * ((Real.cot φ : ℂ) + Complex.I) ^ (-sb) *
      ((Real.cot φ : ℂ) - Complex.I) ^ s *
      ordinaryHypergeometric (s - 1 / 2 - sb) (s + 3 / 2 - sb) (1 - 2 * sb)
        ((1 / 2 : ℂ) - Complex.I / 2 * (Real.cot φ : ℂ)) := by rfl
/-- Second hypergeometric basis solution $\psi_2(\phi; \rho)$ in (4.3). -/
def hyperGeomSol₂ (ρ : ℂ) (φ : ℝ) : ℂ :=
  let s := Complex.sqrt ρ; let sb := conj s
  (Real.sin φ : ℂ) ^ (-(3 / 2 : ℂ)) * ((Real.cot φ : ℂ) + Complex.I) ^ sb *
    ((Real.cot φ : ℂ) - Complex.I) ^ s *
    ordinaryHypergeometric (s + 3 / 2 + sb) (s - 1 / 2 + sb) (1 + 2 * sb)
      ((1 / 2 : ℂ) - Complex.I / 2 * (Real.cot φ : ℂ))
theorem hyperGeomSol₂_def (ρ : ℂ) (φ : ℝ) : hyperGeomSol₂ ρ φ =
    let s := Complex.sqrt ρ; let sb := conj s
    (Real.sin φ : ℂ) ^ (-(3 / 2 : ℂ)) * ((Real.cot φ : ℂ) + Complex.I) ^ sb *
      ((Real.cot φ : ℂ) - Complex.I) ^ s *
      ordinaryHypergeometric (s + 3 / 2 + sb) (s - 1 / 2 + sb) (1 + 2 * sb)
        ((1 / 2 : ℂ) - Complex.I / 2 * (Real.cot φ : ℂ)) := by rfl

private lemma sqrt_im_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    (Complex.sqrt z).im ≠ 0 := by
  intro him; have him2 := congrArg Complex.im (Complex.sq_sqrt z)
  rw [sq, Complex.mul_im, him] at him2; simp at him2; exact hz him2.symm

private lemma batista_rhoTrue_sq :
    (conj (Complex.sqrt can.batistaRhoTrue)).im ≠ 0 ∧
      Complex.sqrt can.batistaRhoTrue ^ 2 =
        ((9 - 4 * can.gamma : ℝ) : ℂ) / 16 - (can.beta / 4 : ℝ) * Complex.I ∧
      (conj (Complex.sqrt can.batistaRhoTrue)) ^ 2 =
        ((9 - 4 * can.gamma : ℝ) : ℂ) / 16 + (can.beta / 4 : ℝ) * Complex.I := by
  have him : can.batistaRhoTrue.im ≠ 0 := by rw [batistaRhoTrue_def]; simp; linarith [can.beta_pos]
  refine ⟨by simp [sqrt_im_ne_zero_of_im_ne_zero him], ?_, ?_⟩
  · rw [Complex.sq_sqrt, batistaRhoTrue_def]
  · rw [← map_pow, Complex.sq_sqrt, batistaRhoTrue_def]
    simp only [map_sub, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
      show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num]
    ring

/-- Exact hypergeometric solution 1 (`batistaRhoTrue`) solves `frobODEℂ = 0` on
$(\pi / 6, 5\pi / 6)$. -/
theorem hyperGeomSol₁_frobODEℂ_eq_zero {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (Real.pi / 6) (5 * Real.pi / 6)) :
    can.frobODEℂ (hyperGeomSol₁ can.batistaRhoTrue φ)
      (deriv (hyperGeomSol₁ can.batistaRhoTrue) φ)
      (deriv (deriv (hyperGeomSol₁ can.batistaRhoTrue)) φ) φ = 0 := by
  obtain ⟨hsb_im, hsq1, hsq2⟩ := can.batista_rhoTrue_sq
  let s := Complex.sqrt can.batistaRhoTrue; let sb := conj s
  have hbridge := batista_ode_residual can (-sb) s (s - 1 / 2 - sb) (s + 3 / 2 - sb)
    (1 - 2 * sb) (fun n ↦ (batista_param_ne_neg_nat hsb_im n).1)
    ⟨by ring, by ring, by ring⟩ hφ
  rw [show hyperGeomSol₁ can.batistaRhoTrue = _ from funext (hyperGeomSol₁_def _), hbridge, hsq1,
    neg_sq, hsq2]
  ring

/-- Exact hypergeometric solution 2 (`batistaRhoTrue`) solves `frobODEℂ = 0` on
$(\pi / 6, 5\pi / 6)$. -/
theorem hyperGeomSol₂_frobODEℂ_eq_zero {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (Real.pi / 6) (5 * Real.pi / 6)) :
    can.frobODEℂ (hyperGeomSol₂ can.batistaRhoTrue φ)
      (deriv (hyperGeomSol₂ can.batistaRhoTrue) φ)
      (deriv (deriv (hyperGeomSol₂ can.batistaRhoTrue)) φ) φ = 0 := by
  obtain ⟨hsb_im, hsq1, hsq2⟩ := can.batista_rhoTrue_sq
  let s := Complex.sqrt can.batistaRhoTrue; let sb := conj s
  have hbridge := batista_ode_residual can sb s (s - 1 / 2 + sb) (s + 3 / 2 + sb)
    (1 + 2 * sb) (fun n ↦ (batista_param_ne_neg_nat hsb_im n).2)
    ⟨by ring, by ring, by ring⟩ hφ
  have hfun : hyperGeomSol₂ can.batistaRhoTrue = fun u ↦ (Real.sin u : ℂ) ^ (-(3 / 2 : ℂ)) *
      ((Real.cot u : ℂ) + Complex.I) ^ sb * ((Real.cot u : ℂ) - Complex.I) ^ s *
      ordinaryHypergeometric (s - 1 / 2 + sb) (s + 3 / 2 + sb) (1 + 2 * sb)
        ((1 / 2 : ℂ) - Complex.I / 2 * (Real.cot u : ℂ)) := by
    ext u; rw [hyperGeomSol₂_def, ordinaryHypergeometric_symm]
  rw [hfun, hbridge, hsq1, hsq2]; ring

private def listProdErr : List ℝ → ℝ
  | [] => 0
  | m :: ms => ms.prod + m * listProdErr ms

private lemma norm_list_prod_le :
    ∀ {l : List ℂ} {M : List ℝ}, List.Forall₂ (fun x m ↦ ‖x‖ ≤ m) l M →
      ‖l.prod‖ ≤ M.prod ∧ 0 ≤ M.prod
  | [], [], .nil => ⟨by simp, by simp⟩
  | x :: _, m :: _, .cons hx hrest => by
    obtain ⟨h1, h2⟩ := norm_list_prod_le hrest
    rw [List.prod_cons, List.prod_cons, norm_mul]
    exact ⟨mul_le_mul hx h1 (norm_nonneg _) (le_trans (norm_nonneg _) hx),
      mul_nonneg (le_trans (norm_nonneg _) hx) h2⟩

private lemma norm_list_prod_sub_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ {l₁ l₂ : List ℂ} {M : List ℝ}, List.Forall₂ (fun x m ↦ ‖x‖ ≤ m) l₁ M →
      List.Forall₂ (fun y m ↦ ‖y‖ ≤ m) l₂ M → List.Forall₂ (fun x y ↦ ‖x - y‖ ≤ δ) l₁ l₂ →
      ‖l₁.prod - l₂.prod‖ ≤ δ * listProdErr M
  | [], [], [], .nil, .nil, .nil => by simp [listProdErr]
  | x :: xs, y :: ys, m :: ms, .cons hx hxsM, .cons hy hysM, .cons hxy hrest => by
    have ih := norm_list_prod_sub_le hδ hxsM hysM hrest
    obtain ⟨hxs_le, _⟩ := norm_list_prod_le hxsM
    have hde : (x :: xs).prod - (y :: ys).prod = (x - y) * xs.prod + y * (xs.prod - ys.prod) := by
      simp only [List.prod_cons]; ring
    calc ‖(x :: xs).prod - (y :: ys).prod‖
        ≤ ‖(x - y) * xs.prod‖ + ‖y * (xs.prod - ys.prod)‖ := by
          rw [hde]; exact norm_add_le _ _
      _ = ‖x - y‖ * ‖xs.prod‖ + ‖y‖ * ‖xs.prod - ys.prod‖ := by rw [norm_mul, norm_mul]
      _ ≤ δ * ms.prod + m * (δ * listProdErr ms) :=
          add_le_add (mul_le_mul hxy hxs_le (norm_nonneg _) hδ)
            (mul_le_mul hy ih (norm_nonneg _) (le_trans (norm_nonneg _) hy))
      _ = δ * listProdErr (m :: ms) := by simp only [listProdErr]; ring

private lemma norm_real_add_small_im_le {r y : ℝ} (hr : 1 / 2 ≤ |r|) (hy : |y| ≤ 1 / 10) :
    ‖(r : ℂ) + (y : ℂ) * Complex.I‖ ≤ |r| + 1 / 100 := by
  have hsq : ‖(r : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ (|r| + 1 / 100) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero,
      Complex.add_im, Complex.mul_im, mul_one, zero_add]
    have hya := abs_le.mp hy; have hy2 : y ^ 2 ≤ 1 / 100 := by nlinarith
    nlinarith [sq_abs r]
  nlinarith [norm_nonneg ((r : ℂ) + (y : ℂ) * Complex.I)]

private lemma benchmark_s_close :
    let s := Complex.sqrt RockingCan.benchmarkCan.batistaRhoPrinted
    ‖s - (⟨53 / 50, 1 / 25⟩ : ℂ)‖ ≤ 1 / 240 := by
  intro s; let can := RockingCan.benchmarkCan; let s₀ : ℂ := ⟨53 / 50, 1 / 25⟩
  have hdiff_sq : ‖s ^ 2 - s₀ ^ 2‖ < 1 / 120 := by
    rw [Complex.sq_sqrt]
    have hre : (can.batistaRhoPrinted - s₀ ^ 2).re =
        (9 + 4 * can.gamma) / 16 - ((53 / 50 : ℝ) ^ 2 - (1 / 25 : ℝ) ^ 2) := by
      simp [batistaRhoPrinted_def, s₀, sq, Complex.mul_re]
    have him : (can.batistaRhoPrinted - s₀ ^ 2).im =
        can.beta / 4 - 2 * (53 / 50 : ℝ) * (1 / 25 : ℝ) := by
      simp [batistaRhoPrinted_def, s₀, sq, Complex.mul_im]; ring
    have hbd : |(can.batistaRhoPrinted - s₀ ^ 2).re| + |(can.batistaRhoPrinted - s₀ ^ 2).im| <
        1 / 120 := by
      rw [hre, him]; dsimp only [can]
      rw [gamma_def, beta_def, k_def, aP_def, a_def, c_def, h_def]; simp; norm_num
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt hbd
  have hs_re : 1 ≤ s.re := by
    have hsq_re : 1 < (s ^ 2).re := by
      rw [Complex.sq_sqrt, batistaRhoPrinted_def]; simp; linarith [can.two_lt_gamma]
    have hsq_s : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    nlinarith [Complex.sqrt_re_nonneg can.batistaRhoPrinted, sq_nonneg s.im]
  have hsum : 2 ≤ ‖s + s₀‖ :=
    (show (2 : ℝ) ≤ (s + s₀).re by simp only [Complex.add_re, s₀]; linarith).trans
      (Complex.re_le_norm _)
  have hmul : ‖s - s₀‖ * ‖s + s₀‖ = ‖s ^ 2 - s₀ ^ 2‖ := by
    rw [← norm_mul, show (s - s₀) * (s + s₀) = s ^ 2 - s₀ ^ 2 by ring]
  nlinarith [norm_nonneg (s - s₀)]

private def benchL (a b c : ℂ) : ℕ → List ℂ
  | 0 => [c, c + 1, c + 2, c + 3, c + 4, c + 5]
  | 1 => [a, b, c + 1, c + 2, c + 3, c + 4, c + 5]
  | 2 => [a, b, a + 1, b + 1, c + 2, c + 3, c + 4, c + 5]
  | 3 => [a, b, a + 1, b + 1, a + 2, b + 2, c + 3, c + 4, c + 5]
  | 4 => [a, b, a + 1, b + 1, a + 2, b + 2, a + 3, b + 3, c + 4, c + 5]
  | _ => [a, b, a + 1, b + 1, a + 2, b + 2, a + 3, b + 3, a + 4, b + 4, c + 5]

private def benchMa : ℕ → ℝ
  | 0 => 3 / 5
  | 1 => 3 / 5
  | j => (j : ℝ) - 2 / 5

private def benchMb (j : ℕ) : ℝ := (j : ℝ) + 8 / 5

private def benchMc : ℕ → ℝ
  | 0 => 13 / 10
  | 1 => 3 / 10
  | j => (j : ℝ) - 1

private def benchM : ℕ → List ℝ
  | 0 => [benchMc 0, benchMc 1, benchMc 2, benchMc 3, benchMc 4, benchMc 5]
  | 1 => [benchMa 0, benchMb 0, benchMc 1, benchMc 2, benchMc 3, benchMc 4, benchMc 5]
  | 2 => [benchMa 0, benchMb 0, benchMa 1, benchMb 1, benchMc 2, benchMc 3, benchMc 4, benchMc 5]
  | 3 => [benchMa 0, benchMb 0, benchMa 1, benchMb 1, benchMa 2, benchMb 2,
      benchMc 3, benchMc 4, benchMc 5]
  | 4 => [benchMa 0, benchMb 0, benchMa 1, benchMb 1, benchMa 2, benchMb 2,
      benchMa 3, benchMb 3, benchMc 4, benchMc 5]
  | _ => [benchMa 0, benchMb 0, benchMa 1, benchMb 1, benchMa 2, benchMb 2,
      benchMa 3, benchMb 3, benchMa 4, benchMb 4, benchMc 5]

private lemma bench_P6_0_im :
    let a₀ : ℂ := ⟨-1 / 2, 2 / 25⟩; let b₀ : ℂ := ⟨3 / 2, 2 / 25⟩
    let c₀ : ℂ := ⟨-28 / 25, 2 / 25⟩
    (46080 * (benchL a₀ b₀ c₀ 0).prod + 23040 * (benchL a₀ b₀ c₀ 1).prod +
      5760 * (benchL a₀ b₀ c₀ 2).prod + 960 * (benchL a₀ b₀ c₀ 3).prod +
      120 * (benchL a₀ b₀ c₀ 4).prod + 12 * (benchL a₀ b₀ c₀ 5).prod).im < -172786 := by
  simp only [benchL, List.prod_cons, List.prod_nil, mul_one, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  norm_num

private lemma bench_tail_bound {a b c : ℂ} (hc_ne : ∀ n : ℕ, c + (n : ℂ) ≠ 0)
    (ha_bd : ∀ n : ℕ, 6 ≤ n → ‖a + (n : ℂ)‖ ≤ (n : ℝ) - 2 / 5)
    (hb_bd : ∀ n : ℕ, 6 ≤ n → ‖b + (n : ℂ)‖ ≤ (n : ℝ) + 8 / 5)
    (hc_bd : ∀ n : ℕ, 6 ≤ n → (n : ℝ) - 6 / 5 ≤ ‖c + (n : ℂ)‖)
    (hsum : HasSum (fun n ↦ ordinaryHypergeometricCoefficient a b c n * (1 / 2 : ℂ) ^ n) 0) :
    let term : ℕ → ℂ := fun n ↦ ordinaryHypergeometricCoefficient a b c n * (1 / 2 : ℂ) ^ n
    ‖∑' m : ℕ, term (m + 6)‖ ≤ 3 * ‖term 6‖ := by
  intro term
  have hstep : ∀ n : ℕ, 6 ≤ n → ‖term (n + 1)‖ ≤ (2 / 3 : ℝ) * ‖term n‖ := fun n hn ↦ by
    have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hratio : ‖(a + (n : ℂ)) * (b + (n : ℂ)) / ((c + (n : ℂ)) * (n + 1 : ℂ) * 2)‖ ≤
        2 / 3 := by
      have hcb := hc_bd n hn; have hcn_pos : 0 < ‖c + (n : ℂ)‖ := by linarith
      rw [norm_div, norm_mul, norm_mul, norm_mul, show ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 by
          simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1),
        show ‖(2 : ℂ)‖ = 2 by norm_num,
        div_le_iff₀ (mul_pos (mul_pos hcn_pos (by positivity)) (by norm_num))]
      have hmul := mul_le_mul (ha_bd n hn) (hb_bd n hn) (norm_nonneg _) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hcb (show 0 ≤ ((n : ℝ) + 1) * 2 by linarith)]
    have hc_eval_ne : ∀ m : ℕ, Polynomial.eval c (ascPochhammer ℂ m) ≠ 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_ne_zero ih (hc_ne k)
    have hcoeff : term (n + 1) =
        term n * ((a + (n : ℂ)) * (b + (n : ℂ)) / ((c + (n : ℂ)) * (n + 1 : ℂ) * 2)) := by
      dsimp only [term, ordinaryHypergeometricCoefficient]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
      have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hf, hn1, hc_ne n, hc_eval_ne n]
    rw [hcoeff, norm_mul]
    exact (mul_le_mul_of_nonneg_left hratio (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hgeom : ∀ m : ℕ, ‖term (m + 6)‖ ≤ ‖term 6‖ * (2 / 3 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [Nat.succ_add, pow_succ']; nlinarith [hstep (k + 6) (Nat.le_add_left 6 k)]
  have hst := (summable_nat_add_iff 6).mpr hsum.summable
  have hsr : Summable (fun m : ℕ ↦ ‖term 6‖ * (2 / 3 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ‖∑' m : ℕ, term (m + 6)‖ ≤ ∑' m : ℕ, ‖term (m + 6)‖ := norm_tsum_le_tsum_norm hst.norm
    _ ≤ ∑' m : ℕ, ‖term 6‖ * (2 / 3 : ℝ) ^ m := Summable.tsum_le_tsum hgeom hst.norm hsr
    _ = ‖term 6‖ * (1 - 2 / 3 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 3 * ‖term 6‖ := by norm_num; ring

private lemma bench_D6_eq {a b c : ℂ} (hc_ne : ∀ n : ℕ, c + (n : ℂ) ≠ 0) :
    let term : ℕ → ℂ := fun n ↦ ordinaryHypergeometricCoefficient a b c n * (1 / 2 : ℂ) ^ n
    let D₆ : ℂ := 46080 * (c * (c + 1) * (c + 2) * (c + 3) * (c + 4) * (c + 5))
    D₆ * ∑ k ∈ Finset.range 6, term k = 46080 * (benchL a b c 0).prod +
        23040 * (benchL a b c 1).prod + 5760 * (benchL a b c 2).prod +
        960 * (benchL a b c 3).prod + 120 * (benchL a b c 4).prod +
        12 * (benchL a b c 5).prod ∧
      D₆ * term 6 = a * b * (a + 1) * (b + 1) * (a + 2) * (b + 2) * (a + 3) * (b + 3) *
        (a + 4) * (b + 4) * (a + 5) * (b + 5) := by
  intro term D₆
  have hp : ∀ x : ℂ, Polynomial.eval x (ascPochhammer ℂ 0) = 1 ∧
      Polynomial.eval x (ascPochhammer ℂ 1) = x ∧
      Polynomial.eval x (ascPochhammer ℂ 2) = x * (x + 1) ∧
      Polynomial.eval x (ascPochhammer ℂ 3) = x * (x + 1) * (x + 2) ∧
      Polynomial.eval x (ascPochhammer ℂ 4) = x * (x + 1) * (x + 2) * (x + 3) ∧
      Polynomial.eval x (ascPochhammer ℂ 5) = x * (x + 1) * (x + 2) * (x + 3) * (x + 4) ∧
      Polynomial.eval x (ascPochhammer ℂ 6) =
        x * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) := fun x ↦ by
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, one_mul]
    norm_num
  have hpa := hp a; have hpb := hp b; have hpc := hp c
  have hc0 : c ≠ 0 := by simpa using hc_ne 0
  have hc1 : c + 1 ≠ 0 := by simpa using hc_ne 1
  have hc2 : c + 2 ≠ 0 := by simpa using hc_ne 2
  have hc3 : c + 3 ≠ 0 := by simpa using hc_ne 3
  have hc4 : c + 4 ≠ 0 := by simpa using hc_ne 4
  have hc5 : c + 5 ≠ 0 := by simpa using hc_ne 5
  have hstep : ∀ (f halfPow M : ℂ) {Pa Pb Qc Rc : ℂ}, Qc ≠ 0 →
      46080 * (f⁻¹ * halfPow) = M →
      (46080 * (Qc * Rc)) * ((f⁻¹ * Pa * Pb * Qc⁻¹) * halfPow) = M * (Pa * Pb * Rc) := by
    intro f halfPow M Pa Pb Qc Rc hQc hM
    rw [show (46080 * (Qc * Rc)) * ((f⁻¹ * Pa * Pb * Qc⁻¹) * halfPow) =
        ((46080 * (f⁻¹ * halfPow)) * (Pa * Pb * Rc)) * (Qc * Qc⁻¹) by ring,
      hM, mul_inv_cancel₀ hQc, mul_one]
  have hc01 := mul_ne_zero hc0 hc1; have hc02 := mul_ne_zero hc01 hc2
  have hc03 := mul_ne_zero hc02 hc3; have hc04 := mul_ne_zero hc03 hc4
  have hc05 := mul_ne_zero hc04 hc5
  have hD1 : D₆ = 46080 * (c * ((c + 1) * (c + 2) * (c + 3) * (c + 4) * (c + 5))) := by
    dsimp only [D₆]; ac_rfl
  have hD2 : D₆ = 46080 * ((c * (c + 1)) * ((c + 2) * (c + 3) * (c + 4) * (c + 5))) := by
    dsimp only [D₆]; ac_rfl
  have hD3 : D₆ = 46080 * ((c * (c + 1) * (c + 2)) * ((c + 3) * (c + 4) * (c + 5))) := by
    dsimp only [D₆]; ac_rfl
  have hD4 : D₆ = 46080 * ((c * (c + 1) * (c + 2) * (c + 3)) * ((c + 4) * (c + 5))) := by
    dsimp only [D₆]; ac_rfl
  have hD5 : D₆ = 46080 * ((c * (c + 1) * (c + 2) * (c + 3) * (c + 4)) * (c + 5)) := rfl
  have hD6 : D₆ = 46080 * ((c * (c + 1) * (c + 2) * (c + 3) * (c + 4) * (c + 5)) * 1) := by
    dsimp only [D₆]; rw [mul_one]
  have hf1 : ((1 : ℕ).factorial : ℂ) = 1 := by norm_num
  have hf2 : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num
  have hf3 : ((3 : ℕ).factorial : ℂ) = 6 := by norm_num [Nat.factorial]
  have hf4 : ((4 : ℕ).factorial : ℂ) = 24 := by norm_num [Nat.factorial]
  have hf5 : ((5 : ℕ).factorial : ℂ) = 120 := by norm_num [Nat.factorial]
  have hf6 : ((6 : ℕ).factorial : ℂ) = 720 := by norm_num [Nat.factorial]
  have ht0 : D₆ * term 0 = 46080 * (benchL a b c 0).prod := by
    dsimp only [D₆, benchL, term, ordinaryHypergeometricCoefficient, List.prod_cons, List.prod_nil]
    rw [hpa.1, hpb.1, hpc.1]; norm_num; ac_rfl
  have ht1 : D₆ * term 1 = 23040 * (benchL a b c 1).prod := by
    dsimp only [term, ordinaryHypergeometricCoefficient]
    rw [hD1, hpa.2.1, hpb.2.1, hpc.2.1, hf1, hstep 1 ((1 / 2 : ℂ) ^ 1) 23040 hc0 (by norm_num)]
    simp only [benchL, List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  have ht2 : D₆ * term 2 = 5760 * (benchL a b c 2).prod := by
    dsimp only [term, ordinaryHypergeometricCoefficient]
    rw [hD2, hpa.2.2.1, hpb.2.2.1, hpc.2.2.1, hf2,
      hstep 2 ((1 / 2 : ℂ) ^ 2) 5760 hc01 (by norm_num)]
    simp only [benchL, List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  have ht3 : D₆ * term 3 = 960 * (benchL a b c 3).prod := by
    dsimp only [term, ordinaryHypergeometricCoefficient]
    rw [hD3, hpa.2.2.2.1, hpb.2.2.2.1, hpc.2.2.2.1, hf3,
      hstep 6 ((1 / 2 : ℂ) ^ 3) 960 hc02 (by norm_num)]
    simp only [benchL, List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  have ht4 : D₆ * term 4 = 120 * (benchL a b c 4).prod := by
    dsimp only [term, ordinaryHypergeometricCoefficient]
    rw [hD4, hpa.2.2.2.2.1, hpb.2.2.2.2.1, hpc.2.2.2.2.1, hf4,
      hstep 24 ((1 / 2 : ℂ) ^ 4) 120 hc03 (by norm_num)]
    simp only [benchL, List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  have ht5 : D₆ * term 5 = 12 * (benchL a b c 5).prod := by
    dsimp only [term, ordinaryHypergeometricCoefficient]
    rw [hD5, hpa.2.2.2.2.2.1, hpb.2.2.2.2.2.1, hpc.2.2.2.2.2.1, hf5,
      hstep 120 ((1 / 2 : ℂ) ^ 5) 12 hc04 (by norm_num)]
    simp only [benchL, List.prod_cons, List.prod_nil, mul_one]; ac_rfl
  refine ⟨?_, ?_⟩
  · rw [show ∑ k ∈ Finset.range 6, term k =
        term 0 + term 1 + term 2 + term 3 + term 4 + term 5 by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add],
      mul_add, mul_add, mul_add, mul_add, mul_add, ht0, ht1, ht2, ht3, ht4, ht5]
  · dsimp only [term, ordinaryHypergeometricCoefficient]
    rw [hD6, hpa.2.2.2.2.2.2, hpb.2.2.2.2.2.2, hpc.2.2.2.2.2.2, hf6,
      hstep 720 ((1 / 2 : ℂ) ^ 6) 1 hc05 (by norm_num)]
    simp only [one_mul, mul_one]; ac_rfl

private lemma bench_a_bound (r : ℝ) (hr_im : |r| ≤ 1 / 10) (j : ℕ) :
    ‖(((j : ℝ) - 1 / 2 : ℝ) : ℂ) + (r : ℂ) * Complex.I‖ ≤ |(j : ℝ) - 1 / 2| + 1 / 100 := by
  have hr : 1 / 2 ≤ |(j : ℝ) - 1 / 2| := by
    cases j with
    | zero => norm_num
    | succ k =>
      have hk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
      rw [abs_of_nonneg hk]; push_cast; linarith
  exact norm_real_add_small_im_le hr hr_im

private lemma bench_b_bound (r : ℝ) (hr_im : |r| ≤ 1 / 10) (j : ℕ) :
    ‖(((j : ℝ) + 3 / 2 : ℝ) : ℂ) + (r : ℂ) * Complex.I‖ ≤ (j : ℝ) + 151 / 100 := by
  have hr : 1 / 2 ≤ |(j : ℝ) + 3 / 2| := by rw [abs_of_nonneg (by positivity)]; linarith
  convert norm_real_add_small_im_le hr hr_im using 1
  rw [abs_of_nonneg (by positivity)]; ring

private lemma bench_P6_s_lb {a b c : ℂ} (ha_close : ‖a - ⟨-1 / 2, 2 / 25⟩‖ ≤ 1 / 120)
    (hb_close : ‖b - ⟨3 / 2, 2 / 25⟩‖ ≤ 1 / 120) (hc_close : ‖c - ⟨-28 / 25, 2 / 25⟩‖ ≤ 1 / 120)
    (ha_j : ∀ j : ℕ, ‖a + (j : ℂ)‖ ≤ |(j : ℝ) - 1 / 2| + 1 / 100)
    (hb_j : ∀ j : ℕ, ‖b + (j : ℂ)‖ ≤ (j : ℝ) + 151 / 100) :
    104786 < ‖46080 * (benchL a b c 0).prod + 23040 * (benchL a b c 1).prod +
      5760 * (benchL a b c 2).prod + 960 * (benchL a b c 3).prod +
      120 * (benchL a b c 4).prod + 12 * (benchL a b c 5).prod‖ := by
  let a₀ : ℂ := ⟨-1 / 2, 2 / 25⟩; let b₀ : ℂ := ⟨3 / 2, 2 / 25⟩
  let c₀ : ℂ := ⟨-28 / 25, 2 / 25⟩; let δ : ℝ := 1 / 120
  have hMa : ∀ j : ℕ, ‖a + (j : ℂ)‖ ≤ benchMa j ∧ ‖a₀ + (j : ℂ)‖ ≤ benchMa j := fun j ↦ by
    have ha' := ha_j j
    have ha0_j : ‖a₀ + (j : ℂ)‖ ≤ |(j : ℝ) - 1 / 2| + 1 / 100 := by
      have heq : a₀ + (j : ℂ) =
          (((j : ℝ) - 1 / 2 : ℝ) : ℂ) + ((2 / 25 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [a₀]; ring
      rw [heq]; exact bench_a_bound (2 / 25) (by norm_num) j
    rcases j with _ | _ | j'
    · simp only [benchMa, Nat.cast_zero, zero_sub, abs_neg] at *
      norm_num at ha' ha0_j ⊢; exact ⟨by linarith, by linarith⟩
    · simp only [benchMa] at *; norm_num at ha' ha0_j ⊢; exact ⟨by linarith, by linarith⟩
    · have hj : (0 : ℝ) ≤ (j' + 2 : ℕ) - 1 / 2 := by push_cast; linarith
      simp only [benchMa] at *; rw [abs_of_nonneg hj] at ha' ha0_j; constructor <;> linarith
  have hMb : ∀ j : ℕ, ‖b + (j : ℂ)‖ ≤ benchMb j ∧ ‖b₀ + (j : ℂ)‖ ≤ benchMb j := fun j ↦ by
    have hb0_j : ‖b₀ + (j : ℂ)‖ ≤ (j : ℝ) + 151 / 100 := by
      have heq : b₀ + (j : ℂ) =
          (((j : ℝ) + 3 / 2 : ℝ) : ℂ) + ((2 / 25 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [b₀]; ring
      rw [heq]; exact bench_b_bound (2 / 25) (by norm_num) j
    dsimp only [benchMb]; constructor <;> linarith [hb_j j]
  have hMc : ∀ j : ℕ, ‖c + (j : ℂ)‖ ≤ benchMc j ∧ ‖c₀ + (j : ℂ)‖ ≤ benchMc j := fun j ↦ by
    have h0 : ‖c₀ + (j : ℂ)‖ ≤ |(j : ℝ) - 28 / 25| + 2 / 25 := by
      have hre : (c₀ + (j : ℂ)).re = (j : ℝ) - 28 / 25 := by simp [c₀]; ring
      have him : (c₀ + (j : ℂ)).im = 2 / 25 := by simp [c₀]
      have hbd := Complex.norm_le_abs_re_add_abs_im (c₀ + (j : ℂ))
      rw [hre, him, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 25)] at hbd; exact hbd
    have h1 : ‖c + (j : ℂ)‖ ≤ ‖c₀ + (j : ℂ)‖ + δ := by
      rw [show c + (j : ℂ) = (c₀ + (j : ℂ)) + (c - c₀) by ring]
      exact (norm_add_le _ _).trans (add_le_add_right (show ‖c - c₀‖ ≤ δ from hc_close) _)
    rcases j with _ | _ | j'
    · simp only [benchMc, Nat.cast_zero, zero_sub] at *
      norm_num [δ] at h0 h1 ⊢; exact ⟨by linarith, by linarith⟩
    · simp only [benchMc] at *; norm_num [δ] at h0 h1 ⊢; exact ⟨by linarith, by linarith⟩
    · have hj : (0 : ℝ) ≤ ((j' + 2 : ℕ) : ℝ) - 28 / 25 := by push_cast; linarith
      simp only [benchMc] at *; rw [abs_of_nonneg hj] at h0; dsimp only [δ] at h1
      constructor <;> linarith
  have hL_bd : ∀ (x : ℂ) (M : ℕ → ℝ), (∀ j : ℕ, ‖x + (j : ℂ)‖ ≤ M j) →
      (‖x‖ ≤ M 0) ∧ (‖x + 1‖ ≤ M 1) ∧
        (∀ (n : ℕ) [n.AtLeastTwo], ‖x + (OfNat.ofNat n : ℂ)‖ ≤ M n) := fun x M hx ↦
    ⟨by simpa using hx 0, by simpa using hx 1,
      fun n _ ↦ by rw [← Nat.cast_ofNat (R := ℂ) (n := n)]; exact hx n⟩
  have hS_bd : ∀ (z z₀ : ℂ), ‖z - z₀‖ ≤ δ →
      (‖z - z₀‖ ≤ δ) ∧ (‖z + 1 - (z₀ + 1)‖ ≤ δ) ∧
        (∀ (n : ℕ) [n.AtLeastTwo],
          ‖z + (OfNat.ofNat n : ℂ) - (z₀ + (OfNat.ofNat n : ℂ))‖ ≤ δ) := fun z z₀ hz ↦
    ⟨hz, by simpa [add_sub_add_right_eq_sub] using hz,
      fun n _ ↦ by simpa [add_sub_add_right_eq_sub] using hz⟩
  have haL := hL_bd a benchMa (fun j ↦ (hMa j).1)
  have ha0L := hL_bd a₀ benchMa (fun j ↦ (hMa j).2)
  have hbL := hL_bd b benchMb (fun j ↦ (hMb j).1)
  have hb0L := hL_bd b₀ benchMb (fun j ↦ (hMb j).2)
  have hcL := hL_bd c benchMc (fun j ↦ (hMc j).1)
  have hc0L := hL_bd c₀ benchMc (fun j ↦ (hMc j).2)
  have haS := hS_bd a a₀ ha_close; have hbS := hS_bd b b₀ hb_close; have hcS := hS_bd c c₀ hc_close
  have hdiff_m : ∀ m : ℕ, ‖(benchL a b c m).prod - (benchL a₀ b₀ c₀ m).prod‖ ≤
      δ * listProdErr (benchM m) := fun m ↦ by
    refine norm_list_prod_sub_le (by norm_num [δ]) ?_ ?_ ?_
    · rcases m with _ | _ | _ | _ | _ | _ <;>
        simp only [benchL, benchM, List.forall₂_cons, List.forall₂_nil_left_iff,
          haL.1, haL.2.1, haL.2.2, hbL.1, hbL.2.1, hbL.2.2, hcL.1, hcL.2.1, hcL.2.2, and_self]
    · rcases m with _ | _ | _ | _ | _ | _ <;>
        simp only [benchL, benchM, List.forall₂_cons, List.forall₂_nil_left_iff,
          ha0L.1, ha0L.2.1, ha0L.2.2, hb0L.1, hb0L.2.1, hb0L.2.2, hc0L.1, hc0L.2.1, hc0L.2.2,
          and_self]
    · rcases m with _ | _ | _ | _ | _ | _ <;>
        simp only [benchL, List.forall₂_cons, List.forall₂_nil_left_iff,
          haS.1, haS.2.1, haS.2.2, hbS.1, hbS.2.1, hbS.2.2, hcS.1, hcS.2.1, hcS.2.2, and_self]
  let P₆_s := 46080 * (benchL a b c 0).prod + 23040 * (benchL a b c 1).prod +
    5760 * (benchL a b c 2).prod + 960 * (benchL a b c 3).prod +
    120 * (benchL a b c 4).prod + 12 * (benchL a b c 5).prod
  let P₆_0 := 46080 * (benchL a₀ b₀ c₀ 0).prod + 23040 * (benchL a₀ b₀ c₀ 1).prod +
    5760 * (benchL a₀ b₀ c₀ 2).prod + 960 * (benchL a₀ b₀ c₀ 3).prod +
    120 * (benchL a₀ b₀ c₀ 4).prod + 12 * (benchL a₀ b₀ c₀ 5).prod
  have hP0_im : P₆_0.im < -172786 := bench_P6_0_im
  have hP_diff : ‖P₆_s - P₆_0‖ ≤ 68000 := by
    have hsum_eq : P₆_s - P₆_0 =
        46080 * ((benchL a b c 0).prod - (benchL a₀ b₀ c₀ 0).prod) +
        23040 * ((benchL a b c 1).prod - (benchL a₀ b₀ c₀ 1).prod) +
        5760 * ((benchL a b c 2).prod - (benchL a₀ b₀ c₀ 2).prod) +
        960 * ((benchL a b c 3).prod - (benchL a₀ b₀ c₀ 3).prod) +
        120 * ((benchL a b c 4).prod - (benchL a₀ b₀ c₀ 4).prod) +
        12 * ((benchL a b c 5).prod - (benchL a₀ b₀ c₀ 5).prod) := by
      dsimp only [P₆_s, P₆_0]; ring
    have htri : ‖P₆_s - P₆_0‖ ≤
        46080 * ‖(benchL a b c 0).prod - (benchL a₀ b₀ c₀ 0).prod‖ +
        23040 * ‖(benchL a b c 1).prod - (benchL a₀ b₀ c₀ 1).prod‖ +
        5760 * ‖(benchL a b c 2).prod - (benchL a₀ b₀ c₀ 2).prod‖ +
        960 * ‖(benchL a b c 3).prod - (benchL a₀ b₀ c₀ 3).prod‖ +
        120 * ‖(benchL a b c 4).prod - (benchL a₀ b₀ c₀ 4).prod‖ +
        12 * ‖(benchL a b c 5).prod - (benchL a₀ b₀ c₀ 5).prod‖ := by
      rw [hsum_eq]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)) ?_) <;>
        rw [norm_mul] <;> norm_num
    have h0 := hdiff_m 0; have h1 := hdiff_m 1; have h2 := hdiff_m 2
    have h3 := hdiff_m 3; have h4 := hdiff_m 4; have h5 := hdiff_m 5
    simp only [benchM, benchMa, benchMb, benchMc, listProdErr, List.prod_cons, List.prod_nil,
      mul_one, δ, Nat.cast_ofNat] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5; linarith
  have him := (Complex.abs_im_le_norm (P₆_s - P₆_0)).trans hP_diff
  have him_s : P₆_s.im < -104786 := by
    have := (abs_le.mp him).2; simp only [Complex.sub_im] at this; linarith
  have habs : 104786 < |P₆_s.im| := by rw [abs_of_neg (by linarith)]; linarith
  exact habs.trans_le (Complex.abs_im_le_norm P₆_s)

private lemma bench_T6_ub {a b : ℂ}
    (ha_j : ∀ j : ℕ, ‖a + (j : ℂ)‖ ≤ |(j : ℝ) - 1 / 2| + 1 / 100)
    (hb_j : ∀ j : ℕ, ‖b + (j : ℂ)‖ ≤ (j : ℝ) + 151 / 100) :
    3 * ‖a * b * (a + 1) * (b + 1) * (a + 2) * (b + 2) * (a + 3) * (b + 3) *
      (a + 4) * (b + 4) * (a + 5) * (b + 5)‖ < 101000 := by
  have hab : ∀ j : ℕ, ‖a + (j : ℂ)‖ * ‖b + (j : ℂ)‖ ≤
      (|(j : ℝ) - 1 / 2| + 1 / 100) * ((j : ℝ) + 151 / 100) := fun j ↦
    mul_le_mul (ha_j j) (hb_j j) (norm_nonneg _) (by positivity)
  rw [show ‖a * b * (a + 1) * (b + 1) * (a + 2) * (b + 2) * (a + 3) * (b + 3) *
      (a + 4) * (b + 4) * (a + 5) * (b + 5)‖ =
      ((‖a‖ * ‖b‖) * (‖a + 1‖ * ‖b + 1‖)) * ((‖a + 2‖ * ‖b + 2‖) * (‖a + 3‖ * ‖b + 3‖)) *
      ((‖a + 4‖ * ‖b + 4‖) * (‖a + 5‖ * ‖b + 5‖)) by simp only [norm_mul]; ring]
  have h0 := hab 0; have h1 := hab 1; have h2 := hab 2
  have h3 := hab 3; have h4 := hab 4; have h5 := hab 5
  simp only [Nat.cast_zero, zero_sub, zero_add, Nat.cast_ofNat] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  have h01 := mul_le_mul h0 h1 (by positivity) (by norm_num)
  have h23 := mul_le_mul h2 h3 (by positivity) (by norm_num)
  have h45 := mul_le_mul h4 h5 (by positivity) (by norm_num)
  have h03 := mul_le_mul h01 h23 (by positivity) (by norm_num)
  have h05 := mul_le_mul h03 h45 (by positivity) (by norm_num)
  linarith

private lemma hyperGeom_half_ne_zero_near_s0 (s : ℂ)
    (hs_close : ‖s - (⟨53 / 50, 1 / 25⟩ : ℂ)‖ ≤ 1 / 240) :
    let sb := conj s
    ordinaryHypergeometric (s - 1 / 2 - sb) (s + 3 / 2 - sb) (1 - 2 * sb) (1 / 2 : ℂ) ≠ 0 := by
  intro sb h0
  let s₀ : ℂ := ⟨53 / 50, 1 / 25⟩
  have hs_re : |s.re - 53 / 50| ≤ 1 / 240 := (Complex.abs_re_le_norm _).trans hs_close
  have hs_im : |s.im - 1 / 25| ≤ 1 / 240 := (Complex.abs_im_le_norm _).trans hs_close
  let a := s - 1 / 2 - sb; let b := s + 3 / 2 - sb; let c := 1 - 2 * sb
  let a₀ : ℂ := ⟨-1 / 2, 2 / 25⟩; let b₀ : ℂ := ⟨3 / 2, 2 / 25⟩; let c₀ : ℂ := ⟨-28 / 25, 2 / 25⟩
  have ha0 : a₀ = s₀ - 1 / 2 - conj s₀ := by apply Complex.ext <;> simp [s₀, a₀] <;> norm_num
  have hb0 : b₀ = s₀ + 3 / 2 - conj s₀ := by apply Complex.ext <;> simp [s₀, b₀]; norm_num
  have hc0' : c₀ = 1 - 2 * conj s₀ := by apply Complex.ext <;> simp [s₀, c₀] <;> norm_num
  have ha_close : ‖a - a₀‖ ≤ 1 / 120 := by
    rw [ha0, show a - (s₀ - 1 / 2 - conj s₀) = (s - s₀) - conj (s - s₀) by
      dsimp only [a, sb]; simp; ring]
    exact (norm_sub_le _ _).trans (by rw [Complex.norm_conj]; linarith)
  have hb_close : ‖b - b₀‖ ≤ 1 / 120 := by
    rw [hb0, show b - (s₀ + 3 / 2 - conj s₀) = (s - s₀) - conj (s - s₀) by
      dsimp only [b, sb]; simp; ring]
    exact (norm_sub_le _ _).trans (by rw [Complex.norm_conj]; linarith)
  have hc_close : ‖c - c₀‖ ≤ 1 / 120 := by
    rw [hc0', show c - (1 - 2 * conj s₀) = -2 * conj (s - s₀) by
      dsimp only [c, sb]; simp; ring, norm_mul, Complex.norm_conj]
    have h2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [h2]; linarith
  have hcim : c.im ≠ 0 := by
    have : c.im = 2 * s.im := by dsimp only [c, sb]; simp [Complex.conj_im]
    rcases abs_le.mp hs_im with ⟨hlo, _⟩; linarith
  have hc_ne : ∀ n : ℕ, c + (n : ℂ) ≠ 0 := fun n h ↦ by
    have := congrArg Complex.im h; simp [hcim] at this
  have hs_im_le : |2 * s.im| ≤ 1 / 10 := by
    rcases abs_le.mp hs_im with ⟨_, _⟩; rw [abs_le]; constructor <;> linarith
  have hs_re_le : 2 * s.re ≤ 11 / 5 := by rcases abs_le.mp hs_re with ⟨_, _⟩; linarith
  have ha_j : ∀ j : ℕ, ‖a + (j : ℂ)‖ ≤ |(j : ℝ) - 1 / 2| + 1 / 100 := fun j ↦ by
    have heq : a + (j : ℂ) = (((j : ℝ) - 1 / 2 : ℝ) : ℂ) + ((2 * s.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [a, sb, Complex.conj_re, Complex.conj_im] <;> ring
    rw [heq]; exact bench_a_bound (2 * s.im) hs_im_le j
  have hb_j : ∀ j : ℕ, ‖b + (j : ℂ)‖ ≤ (j : ℝ) + 151 / 100 := fun j ↦ by
    have heq : b + (j : ℂ) = (((j : ℝ) + 3 / 2 : ℝ) : ℂ) + ((2 * s.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [b, sb, Complex.conj_re, Complex.conj_im] <;> ring
    rw [heq]; exact bench_b_bound (2 * s.im) hs_im_le j
  have ha_bd : ∀ n : ℕ, 6 ≤ n → ‖a + (n : ℂ)‖ ≤ (n : ℝ) - 2 / 5 := fun n hn ↦ by
    have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 := ha_j n
    rw [abs_of_nonneg (by linarith)] at h1; linarith
  have hb_bd : ∀ n : ℕ, 6 ≤ n → ‖b + (n : ℂ)‖ ≤ (n : ℝ) + 8 / 5 := fun n _ ↦ by
    linarith [hb_j n]
  have hc_bd : ∀ n : ℕ, 6 ≤ n → (n : ℝ) - 6 / 5 ≤ ‖c + (n : ℂ)‖ := fun n _ ↦ by
    have hre : (n : ℝ) - 6 / 5 ≤ (c + (n : ℂ)).re := by
      dsimp only [c, sb]; simp [Complex.conj_re]; linarith
    exact hre.trans (Complex.re_le_norm _)
  let term : ℕ → ℂ := fun n ↦ ordinaryHypergeometricCoefficient a b c n * (1 / 2 : ℂ) ^ n
  have hsum : HasSum term 0 := by rw [← h0]; exact hasSum_ordinaryHypergeometric a b c (by norm_num)
  have htail := bench_tail_bound hc_ne ha_bd hb_bd hc_bd hsum
  have hsplit : ∑ k ∈ Finset.range 6, term k = -(∑' m : ℕ, term (m + 6)) := by
    have := hsum.summable.sum_add_tsum_nat_add 6
    rw [hsum.tsum_eq] at this; exact eq_neg_of_add_eq_zero_left this
  obtain ⟨hP6_s_eq, hD6_t6⟩ := bench_D6_eq hc_ne
  let D₆ : ℂ := 46080 * (c * (c + 1) * (c + 2) * (c + 3) * (c + 4) * (c + 5))
  have hPs_lb := bench_P6_s_lb ha_close hb_close hc_close ha_j hb_j
  have hT6_ub : 3 * ‖D₆ * term 6‖ < 101000 := by rw [hD6_t6]; exact bench_T6_ub ha_j hb_j
  have hcontra : ‖D₆ * ∑ k ∈ Finset.range 6, term k‖ ≤ 3 * ‖D₆ * term 6‖ := by
    calc ‖D₆ * ∑ k ∈ Finset.range 6, term k‖
        = ‖D₆ * -(∑' m : ℕ, term (m + 6))‖ := by rw [hsplit]
      _ = ‖D₆‖ * ‖∑' m : ℕ, term (m + 6)‖ := by rw [norm_mul, norm_neg]
      _ ≤ ‖D₆‖ * (3 * ‖term 6‖) := mul_le_mul_of_nonneg_left htail (norm_nonneg D₆)
      _ = 3 * ‖D₆ * term 6‖ := by rw [mul_left_comm, ← norm_mul]
  rw [hP6_s_eq] at hcontra; linarith

private lemma printed_hyperGeom_half_ne_zero_benchmark :
    let can := RockingCan.benchmarkCan
    let s := Complex.sqrt can.batistaRhoPrinted; let sb := conj s
    ordinaryHypergeometric (s - 1 / 2 - sb) (s + 3 / 2 - sb) (1 - 2 * sb) (1 / 2 : ℂ) ≠ 0 :=
  hyperGeom_half_ne_zero_near_s0 _ benchmark_s_close

/-- On `RockingCan.benchmarkCan` at $\phi = \pi / 2$, the printed formula for $\psi_1$ with
`batistaRhoPrinted` (`main.tex` line 504) produces a nonzero residual in `frobODEℂ`. -/
theorem printed_hyperGeomSol₁_ne_zero_benchmark :
    let can := RockingCan.benchmarkCan; let φ := Real.pi / 2
    can.frobODEℂ (hyperGeomSol₁ can.batistaRhoPrinted φ)
      (deriv (hyperGeomSol₁ can.batistaRhoPrinted) φ)
      (deriv (deriv (hyperGeomSol₁ can.batistaRhoPrinted)) φ) φ ≠ 0 := by
  intro can φ
  let s := Complex.sqrt can.batistaRhoPrinted; let sb := conj s
  have him : can.batistaRhoPrinted.im ≠ 0 := by
    rw [batistaRhoPrinted_def]; simp; linarith [can.beta_pos]
  have hsb_im : sb.im ≠ 0 := by
    have hsim := sqrt_im_ne_zero_of_im_ne_zero him
    dsimp only [sb]; simpa [Complex.conj_im] using hsim
  have hres := batista_ode_residual can (-sb) s (s - 1 / 2 - sb) (s + 3 / 2 - sb) (1 - 2 * sb)
    (fun n ↦ (batista_param_ne_neg_nat hsb_im n).1) ⟨by ring, by ring, by ring⟩
    (show φ ∈ Set.Ioo (Real.pi / 6) (5 * Real.pi / 6) by
      dsimp only [φ]; constructor <;> linarith [Real.pi_pos])
  rw [show hyperGeomSol₁ can.batistaRhoPrinted = _ from funext (hyperGeomSol₁_def _), hres]
  dsimp only
  rw [show Real.cot φ = 0 by rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div],
    show Real.sin φ = 1 from Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, zero_sub, mul_zero, add_zero,
    sub_zero, Complex.one_cpow, one_mul]
  have hIp : Complex.I ^ (-sb) ≠ 0 :=
    (Complex.cpow_ne_zero_iff (x := Complex.I) (y := -sb)).mpr (Or.inl Complex.I_ne_zero)
  have hIm : (-Complex.I) ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff (x := -Complex.I) (y := s)).mpr
      (Or.inl (neg_ne_zero.mpr Complex.I_ne_zero))
  have hs2 : s ^ 2 = ((9 + 4 * can.gamma : ℝ) : ℂ) / 16 + (can.beta / 4 : ℝ) * Complex.I := by
    rw [Complex.sq_sqrt, batistaRhoPrinted_def]
  have hsb2 : (-sb) ^ 2 = ((9 + 4 * can.gamma : ℝ) : ℂ) / 16 - (can.beta / 4 : ℝ) * Complex.I := by
    dsimp only [sb]; rw [neg_sq, ← map_pow, Complex.sq_sqrt, batistaRhoPrinted_def]
    simp only [map_add, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
      show (16 : ℂ) = ((16 : ℝ) : ℂ) by norm_num]; ring
  have hfac : (-2 : ℂ) * (s ^ 2 - (((9 - 4 * can.gamma : ℝ) : ℂ) / 16 -
      (can.beta / 4 : ℝ) * Complex.I)) + (-2 : ℂ) * ((-sb) ^ 2 -
      (((9 - 4 * can.gamma : ℝ) : ℂ) / 16 + (can.beta / 4 : ℝ) * Complex.I)) ≠ 0 := by
    rw [hs2, hsb2, show (-2 : ℂ) * ((((9 + 4 * can.gamma : ℝ) : ℂ) / 16 +
        (can.beta / 4 : ℝ) * Complex.I) - (((9 - 4 * can.gamma : ℝ) : ℂ) / 16 -
        (can.beta / 4 : ℝ) * Complex.I)) + (-2 : ℂ) * ((((9 + 4 * can.gamma : ℝ) : ℂ) / 16 -
        (can.beta / 4 : ℝ) * Complex.I) - (((9 - 4 * can.gamma : ℝ) : ℂ) / 16 +
        (can.beta / 4 : ℝ) * Complex.I)) = -2 * (can.gamma : ℂ) by push_cast; ring]
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr can.gamma_pos.ne')
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hIp hIm) printed_hyperGeom_half_ne_zero_benchmark)
    hfac

end HypergeometricSolutions

section InitialConditionExtraction

variable (can : RockingCan)
/-- Small-angle approximation $\Psi'_{t=0}$ in (4.15). -/
def psiDerivSmallPhi (Ψ₀ Θ₀ φ : ℝ) : ℝ :=
  (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀) / φ - can.h * can.k * Ψ₀ +
    (can.k * can.cP * (Θ₀ - 2 * Ψ₀) + 4 * Ψ₀) / 6 * φ
theorem psiDerivSmallPhi_def (Ψ₀ Θ₀ φ : ℝ) : can.psiDerivSmallPhi Ψ₀ Θ₀ φ =
    (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀) / φ - can.h * can.k * Ψ₀ +
      (can.k * can.cP * (Θ₀ - 2 * Ψ₀) + 4 * Ψ₀) / 6 * φ := by rfl
/-- Frobenius Wronskian $W(\phi) = \Psi_0(\phi)\Psi_{-2}'(\phi) - \Psi_0'(\phi)\Psi_{-2}(\phi)$. -/
def frobWronskian (φ : ℝ) : ℝ :=
  can.psi0Trunc φ * deriv can.psiM2Trunc φ - deriv can.psi0Trunc φ * can.psiM2Trunc φ
theorem frobWronskian_def (φ : ℝ) : can.frobWronskian φ =
    can.psi0Trunc φ * deriv can.psiM2Trunc φ - deriv can.psi0Trunc φ * can.psiM2Trunc φ := by rfl
/-- Exact solution $B_0$ of the simultaneous initial-condition linear system (4.16). -/
def B0Exact (Ψ₀ dΨ₀ φ : ℝ) : ℝ :=
  (Ψ₀ * deriv can.psiM2Trunc φ - dΨ₀ * can.psiM2Trunc φ) / can.frobWronskian φ
theorem B0Exact_def (Ψ₀ dΨ₀ φ : ℝ) : can.B0Exact Ψ₀ dΨ₀ φ =
    (Ψ₀ * deriv can.psiM2Trunc φ - dΨ₀ * can.psiM2Trunc φ) / can.frobWronskian φ := by rfl
/-- Exact solution $B_{-2}$ of the simultaneous initial-condition linear system (4.16). -/
def Bm2Exact (Ψ₀ dΨ₀ φ : ℝ) : ℝ :=
  (can.psi0Trunc φ * dΨ₀ - deriv can.psi0Trunc φ * Ψ₀) / can.frobWronskian φ
theorem Bm2Exact_def (Ψ₀ dΨ₀ φ : ℝ) : can.Bm2Exact Ψ₀ dΨ₀ φ =
    (can.psi0Trunc φ * dΨ₀ - deriv can.psi0Trunc φ * Ψ₀) / can.frobWronskian φ := by rfl
/-- Asymptotic expansion `B0Approx` in (4.17). -/
def B0Approx (Ψ₀ Θ₀ φ : ℝ) : ℝ :=
  (can.k * can.cP / 2) * (Θ₀ + Ψ₀) - (can.h * can.k ^ 2 * can.cP / 2) * (Θ₀ + Ψ₀) * φ -
    ((can.h ^ 2 * can.k ^ 2 - can.k) / 4) * (can.k * can.cP * (Θ₀ + Ψ₀) - 2 * Ψ₀) *
      φ ^ 2 * Real.log φ +
    ((-can.k * can.cP * (5 * Ψ₀ + 2 * Θ₀) +
      (4 - 3 * can.k + 9 * can.h ^ 2 * can.k ^ 2) * Ψ₀) / 12) * φ ^ 2
theorem B0Approx_def (Ψ₀ Θ₀ φ : ℝ) : can.B0Approx Ψ₀ Θ₀ φ =
    (can.k * can.cP / 2) * (Θ₀ + Ψ₀) - (can.h * can.k ^ 2 * can.cP / 2) * (Θ₀ + Ψ₀) * φ -
      ((can.h ^ 2 * can.k ^ 2 - can.k) / 4) * (can.k * can.cP * (Θ₀ + Ψ₀) - 2 * Ψ₀) *
        φ ^ 2 * Real.log φ +
      ((-can.k * can.cP * (5 * Ψ₀ + 2 * Θ₀) +
        (4 - 3 * can.k + 9 * can.h ^ 2 * can.k ^ 2) * Ψ₀) / 12) * φ ^ 2 := by rfl
/-- Leading-order asymptotic expansion `Bm2Approx` in (4.18). -/
def Bm2Approx (Ψ₀ Θ₀ φ : ℝ) : ℝ := (-(can.k * can.cP / 2) * (Θ₀ + Ψ₀) + Ψ₀) * φ ^ 2
theorem Bm2Approx_def (Ψ₀ Θ₀ φ : ℝ) :
    can.Bm2Approx Ψ₀ Θ₀ φ = (-(can.k * can.cP / 2) * (Θ₀ + Ψ₀) + Ψ₀) * φ ^ 2 := by rfl
/-- Cramer solution of the $2 \times 2$ linear system (4.16) whenever `frobWronskian can φ ≠ 0`. -/
theorem simultaneous_solve_iff {Ψ₀ dΨ₀ B₀ Bm₂ φ : ℝ} (hW : can.frobWronskian φ ≠ 0) :
    (Ψ₀ = B₀ * can.psi0Trunc φ + Bm₂ * can.psiM2Trunc φ ∧
        dΨ₀ = B₀ * deriv can.psi0Trunc φ + Bm₂ * deriv can.psiM2Trunc φ) ↔
      (B₀ = can.B0Exact Ψ₀ dΨ₀ φ ∧ Bm₂ = can.Bm2Exact Ψ₀ dΨ₀ φ) := by
  rw [B0Exact_def, Bm2Exact_def]; rw [frobWronskian_def] at hW ⊢
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> symm <;> rw [div_eq_iff hW]
    · linear_combination deriv can.psiM2Trunc φ * h1 - can.psiM2Trunc φ * h2
    · linear_combination can.psi0Trunc φ * h2 - deriv can.psi0Trunc φ * h1
  · rintro ⟨hB0, hBm2⟩; rw [eq_div_iff hW] at hB0 hBm2
    constructor <;> apply mul_left_cancel₀ hW
    · linear_combination -can.psi0Trunc φ * hB0 - can.psiM2Trunc φ * hBm2
    · linear_combination -deriv can.psi0Trunc φ * hB0 - deriv can.psiM2Trunc φ * hBm2

private lemma isBigO_inv_sin_nhdsGT :
    (fun φ : ℝ ↦ (Real.sin φ)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (6 / 5) (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
    fun φ hφ ↦ ?_)
  have h3 : φ ^ 3 ≤ φ := by
    simpa using pow_le_pow_of_le_one hφ.1.le hφ.2.le (show 1 ≤ 3 by norm_num)
  have hs : (5 / 6 : ℝ) * φ ≤ Real.sin φ := by linarith [Real.sin_ge_sub_cube hφ.1.le]
  have hs0 : 0 < Real.sin φ := by nlinarith [hφ.1]
  change |(Real.sin φ)⁻¹| ≤ (6 / 5) * |φ⁻¹|
  rw [abs_of_pos (inv_pos.mpr hs0), abs_of_pos (inv_pos.mpr hφ.1)]
  have hinv := inv_anti₀ (mul_pos (by norm_num) hφ.1) hs
  rw [mul_inv, show ((5 / 6 : ℝ)⁻¹) = 6 / 5 by norm_num] at hinv; exact hinv

/-- Small-angle expansion (4.15) of $\Psi'(\phi)$ from (4.1a) to $O(\phi^3)$ as $\phi \to 0^+$. -/
theorem psiDerivSmallPhi_isBigO (Ψ₀ Θ₀ : ℝ) :
    (fun φ ↦ can.closedPsiRHS Ψ₀ Θ₀ φ / Real.sin φ - can.psiDerivSmallPhi Ψ₀ Θ₀ φ) =O[𝓝[>]
      (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
  let c₀ := can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀
  let c₂ := (can.k * can.cP * (Θ₀ - 2 * Ψ₀) + 4 * Ψ₀) / 6
  let dNoHK := fun φ : ℝ ↦ c₀ / φ + c₂ * φ
  have h_ev : (fun φ ↦ can.closedPsiRHS Ψ₀ Θ₀ φ / Real.sin φ - can.psiDerivSmallPhi Ψ₀ Θ₀ φ)
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun φ ↦ ((can.k * can.cP - 2) * Ψ₀ * (Real.cos φ - (1 - φ ^ 2 / 2)) -
        dNoHK φ * (Real.sin φ - (φ - φ ^ 3 / 6)) -
        ((2 * Ψ₀ * can.k * can.cP - 4 * Ψ₀ - Θ₀ * can.k * can.cP) / 36) * φ ^ 4) *
        (Real.sin φ)⁻¹) := by
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun φ hφ ↦ ?_
    have h3 : φ ^ 3 ≤ φ := by
      simpa using pow_le_pow_of_le_one hφ.1.le hφ.2.le (show 1 ≤ 3 by norm_num)
    have hs : (0 : ℝ) < Real.sin φ := by linarith [Real.sin_ge_sub_cube hφ.1.le, hφ.1]
    change can.closedPsiRHS Ψ₀ Θ₀ φ / Real.sin φ - can.psiDerivSmallPhi Ψ₀ Θ₀ φ = _
    rw [closedPsiRHS_def, psiDerivSmallPhi_def]
    dsimp only [dNoHK, c₀, c₂]; field_simp [hs.ne', hφ.1.ne']; ring
  refine Asymptotics.IsBigO.congr' ?_ h_ev.symm (Filter.EventuallyEq.refl _ _)
  have hcos : (fun φ : ℝ ↦ Real.cos φ - (1 - φ ^ 2 / 2)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 4) :=
    Asymptotics.IsBigO.of_bound (1 / 24) (Filter.Eventually.of_forall fun φ ↦ by
      change |Real.cos φ - (1 - φ ^ 2 / 2)| ≤ 1 / 24 * |φ ^ 4|
      rw [abs_of_nonneg (a := φ ^ 4)
          (by rw [show φ ^ 4 = (φ ^ 2) ^ 2 by ring]; exact sq_nonneg _),
        show (1 / 24 : ℝ) * φ ^ 4 = φ ^ 4 / 24 by ring]
      exact abs_cos_sub_one_add_sq_div_two_le φ)
  have hsin : (fun φ : ℝ ↦ Real.sin φ - (φ - φ ^ 3 / 6)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 5) :=
    Asymptotics.IsBigO.of_bound (1 / 120) (Filter.Eventually.of_forall fun φ ↦ by
      change |Real.sin φ - (φ - φ ^ 3 / 6)| ≤ 1 / 120 * |φ ^ 5|
      rw [abs_pow, show (1 / 120 : ℝ) * |φ| ^ 5 = |φ| ^ 5 / 120 by ring]
      exact abs_sin_sub_id_add_cube_div_six_le φ)
  have hdno : dNoHK =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ⁻¹) := by
    have hphi : (fun φ : ℝ ↦ φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ⁻¹) := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
        fun φ hφ ↦ ?_)
      change |φ| ≤ 1 * |φ⁻¹|; rw [one_mul, abs_of_pos hφ.1, abs_of_pos (inv_pos.mpr hφ.1)]
      exact hφ.2.le.trans (one_le_inv_iff₀.mpr ⟨hφ.1, hφ.2.le⟩)
    exact ((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ⁻¹) (𝓝[>] (0 : ℝ))).const_mul_left c₀).add
      (hphi.const_mul_left c₂)
  have h2 : (fun φ ↦ dNoHK φ * (Real.sin φ - (φ - φ ^ 3 / 6))) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ ^ 4) := by
    refine Asymptotics.IsBigO.congr' (hdno.mul hsin) (Filter.EventuallyEq.refl _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with φ hφ
    have hφ0 : φ ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hφ); field_simp [hφ0]
  have hnum : (fun φ ↦ (can.k * can.cP - 2) * Ψ₀ * (Real.cos φ - (1 - φ ^ 2 / 2)) -
      dNoHK φ * (Real.sin φ - (φ - φ ^ 3 / 6)) -
      ((2 * Ψ₀ * can.k * can.cP - 4 * Ψ₀ - Θ₀ * can.k * can.cP) / 36) * φ ^ 4) =O[𝓝[>]
      (0 : ℝ)] (fun φ ↦ φ ^ 4) :=
    ((hcos.const_mul_left ((can.k * can.cP - 2) * Ψ₀)).sub h2).sub
      ((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 4) (𝓝[>] (0 : ℝ))).const_mul_left
        ((2 * Ψ₀ * can.k * can.cP - 4 * Ψ₀ - Θ₀ * can.k * can.cP) / 36))
  refine Asymptotics.IsBigO.congr' (hnum.mul isBigO_inv_sin_nhdsGT)
    (Filter.EventuallyEq.refl _ _) ?_
  filter_upwards [self_mem_nhdsWithin] with φ hφ
  have hφ0 : φ ≠ 0 := ne_of_gt (Set.mem_Ioi.mp hφ); change φ ^ 4 * φ⁻¹ = φ ^ 3; field_simp [hφ0]

private lemma isBigO_psi0Trunc : can.psi0Trunc =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  have heq : can.psi0Trunc = (fun φ ↦ 1 + (can.beta / 3) * φ +
      ((can.beta ^ 2 + 3 * can.gamma) / 24) * φ ^ 2 +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 360) * φ ^ 3 + 0 * φ ^ 4) := by
    ext φ; rw [psi0Trunc_def]; ring
  rw [heq]; exact isBigO_poly4_one_nhdsGT _ _ _ _ _

private lemma isBigO_poly2_one_nhdsGT (a₀ a₁ a₂ : ℝ) :
    (fun φ : ℝ ↦ a₀ + a₁ * φ + a₂ * φ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  simpa only [zero_mul, add_zero] using isBigO_poly4_one_nhdsGT a₀ a₁ a₂ 0 0

private lemma isBigO_psi0Trunc_sub_one :
    (fun φ ↦ can.psi0Trunc φ - 1) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
  have heq : (fun φ ↦ can.psi0Trunc φ - 1) = (fun φ ↦ (can.beta / 3 +
      ((can.beta ^ 2 + 3 * can.gamma) / 24) * φ +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 360) * φ ^ 2) * φ) := by
    ext φ; rw [psi0Trunc_def]; ring
  rw [heq]
  have hq := isBigO_poly2_one_nhdsGT (can.beta / 3) ((can.beta ^ 2 + 3 * can.gamma) / 24)
    (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 360)
  simpa only [one_mul] using hq.mul (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ) _)

private lemma isBigO_phi_mul_deriv_psi0Trunc :
    (fun φ ↦ φ * deriv can.psi0Trunc φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
  have heq : (fun φ ↦ φ * deriv can.psi0Trunc φ) = (fun φ ↦ (can.beta / 3 +
      ((can.beta ^ 2 + 3 * can.gamma) / 12) * φ +
      (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * φ ^ 2) * φ) := by
    ext φ; rw [(can.hasDerivAt_psi0Trunc φ).1.deriv]; ring
  rw [heq]
  have hq := isBigO_poly2_one_nhdsGT (can.beta / 3) ((can.beta ^ 2 + 3 * can.gamma) / 12)
    (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120)
  simpa only [one_mul] using hq.mul (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ) _)

private lemma wronskian_mul_pow3_asymptotics :
    (fun φ ↦ can.frobWronskian φ * φ ^ 3 - (-2 - φ ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
  let R := can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9
  let p0_2 := fun φ : ℝ ↦ 1 + (can.beta / 3) * φ + ((can.beta ^ 2 + 3 * can.gamma) / 24) * φ ^ 2
  let dp0_2 := fun φ : ℝ ↦ (can.beta / 3) * φ + ((can.beta ^ 2 + 3 * can.gamma) / 12) * φ ^ 2
  let c3 := can.beta * (can.beta ^ 2 + 11 * can.gamma) / 360
  have h_ev : (fun φ ↦ can.frobWronskian φ * φ ^ 3 - (-2 - φ ^ 2)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun φ ↦ can.psiM2LogCoeff * (can.psi0Trunc φ - 1) * (can.psi0Trunc φ + 1) * φ ^ 2 +
        can.psi0Trunc φ * (-R * φ ^ 3) - (φ * deriv can.psi0Trunc φ) * (-R * φ ^ 3) +
        (c3 * φ ^ 3) * (-2 + can.beta * φ) - (3 * c3 * φ ^ 3) * (1 - can.beta * φ) +
        ((can.beta ^ 3 + 3 * can.beta * can.gamma) / 8) * φ ^ 3) := by
    refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ)
    have h0 := can.hasDerivAt_psi0Trunc φ; have hm := can.hasDerivAt_psiM2Trunc hφ0
    change can.frobWronskian φ * φ ^ 3 - (-2 - φ ^ 2) = _
    rw [frobWronskian_def, h0.1.deriv, hm.1.deriv, psiM2Trunc_def]
    have hW_eq : (can.psi0Trunc φ * (can.psiM2LogCoeff *
          ((can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * φ +
            (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * φ ^ 2) * Real.log φ +
            can.psi0Trunc φ * φ⁻¹) + (-2 * (φ ^ 3)⁻¹ + can.beta * (φ ^ 2)⁻¹ -
            can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9)) -
        (can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * φ +
          (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * φ ^ 2) *
          (can.psiM2LogCoeff * can.psi0Trunc φ * Real.log φ + (φ ^ 2)⁻¹ -
            can.beta * φ⁻¹ - can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9 * φ)) *
        φ ^ 3 =
        can.psiM2LogCoeff * can.psi0Trunc φ ^ 2 * φ ^ 2 +
          can.psi0Trunc φ * (-2 + can.beta * φ - R * φ ^ 3) -
          (φ * (can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * φ +
            (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * φ ^ 2)) *
            (1 - can.beta * φ - R * φ ^ 3) := by dsimp only [R]; field_simp [hφ0]; ring
    rw [hW_eq]
    have hp0 : can.psi0Trunc φ = p0_2 φ + c3 * φ ^ 3 := by rw [psi0Trunc_def]
    have hdp0 : φ * (can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * φ +
        (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * φ ^ 2) = dp0_2 φ + 3 * c3 * φ ^ 3 := by
      dsimp only [dp0_2, c3]; ring
    have hdp0' : φ * deriv can.psi0Trunc φ =
        φ * (can.beta / 3 + ((can.beta ^ 2 + 3 * can.gamma) / 12) * φ +
          (can.beta * (can.beta ^ 2 + 11 * can.gamma) / 120) * φ ^ 2) := by
      rw [h0.1.deriv]
    have hquad : can.psiM2LogCoeff * φ ^ 2 + p0_2 φ * (-2 + can.beta * φ) -
        dp0_2 φ * (1 - can.beta * φ) - (-2 - φ ^ 2) =
        ((can.beta ^ 3 + 3 * can.beta * can.gamma) / 8) * φ ^ 3 := by
      rw [psiM2LogCoeff_def]; dsimp only [p0_2, dp0_2]; ring
    dsimp only; rw [hdp0', hp0, hdp0]; dsimp only [p0_2, dp0_2] at hquad ⊢
    linear_combination hquad
  refine Asymptotics.IsBigO.congr' ?_ h_ev.symm (Filter.EventuallyEq.refl _ _)
  have hdp0_O1 : (fun φ ↦ φ * deriv can.psi0Trunc φ) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    can.isBigO_phi_mul_deriv_psi0Trunc.trans
      (by simpa only [pow_zero, pow_one] using isBigO_pow_nhdsGT (m := 1) (n := 0) (Nat.zero_le 1))
  have hp1_1 := can.isBigO_psi0Trunc.add (Asymptotics.isBigO_const_one ℝ 1 _)
  have ht1 : (fun φ ↦ can.psiM2LogCoeff * (can.psi0Trunc φ - 1) * (can.psi0Trunc φ + 1) * φ ^ 2)
      =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
    have hmul := (((can.isBigO_psi0Trunc_sub_one.const_mul_left can.psiM2LogCoeff).mul hp1_1).mul
      (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 2) _))
    exact hmul.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have ht2 : (fun φ ↦ can.psi0Trunc φ * (-R * φ ^ 3)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
    simpa only [one_mul] using
      can.isBigO_psi0Trunc.mul
        ((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) (𝓝[>] (0 : ℝ))).const_mul_left (-R))
  have ht3 : (fun φ ↦ (φ * deriv can.psi0Trunc φ) * (-R * φ ^ 3)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ ^ 3) := by
    simpa only [one_mul] using
      hdp0_O1.mul
        ((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) (𝓝[>] (0 : ℝ))).const_mul_left (-R))
  have hlin : (fun φ : ℝ ↦ -2 + can.beta * φ) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    isBigO_poly2_one_nhdsGT (-2) can.beta 0 |>.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
      (Filter.EventuallyEq.refl _ _)
  have hlin2 : (fun φ : ℝ ↦ 1 - can.beta * φ) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    isBigO_poly2_one_nhdsGT 1 (-can.beta) 0 |>.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
      (Filter.EventuallyEq.refl _ _)
  have ht4 : (fun φ ↦ (c3 * φ ^ 3) * (-2 + can.beta * φ)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ ^ 3) := by
    simpa only [mul_one] using
      ((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) (𝓝[>] (0 : ℝ))).const_mul_left c3).mul hlin
  have ht5 : (fun φ ↦ (3 * c3 * φ ^ 3) * (1 - can.beta * φ)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ ^ 3) := by
    simpa only [mul_one] using
      ((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) (𝓝[>] (0 : ℝ))).const_mul_left
        (3 * c3)).mul hlin2
  have ht6 : (fun φ : ℝ ↦ ((can.beta ^ 3 + 3 * can.beta * can.gamma) / 8) * φ ^ 3)
      =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) :=
    (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) (𝓝[>] (0 : ℝ))).const_mul_left
      ((can.beta ^ 3 + 3 * can.beta * can.gamma) / 8)
  exact ((((ht1.add ht2).sub ht3).add ht4).sub ht5).add ht6

private lemma isBigO_W3_add2 :
    (fun φ ↦ can.frobWronskian φ * φ ^ 3 + 2) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 2) := by
  have heq : (fun φ ↦ can.frobWronskian φ * φ ^ 3 + 2) =
      (fun φ ↦ (can.frobWronskian φ * φ ^ 3 - (-2 - φ ^ 2)) - φ ^ 2) := by ext φ; ring
  rw [heq]
  exact (can.wronskian_mul_pow3_asymptotics.trans (isBigO_pow_nhdsGT (by norm_num))).sub
    (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 2) _)

private lemma wronskian_inv_asymptotics :
    (∀ᶠ φ in 𝓝[>] (0 : ℝ), can.frobWronskian φ * φ ^ 3 ≠ 0) ∧
      (fun φ ↦ (can.frobWronskian φ * φ ^ 3)⁻¹) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
  have hlim : Filter.Tendsto (fun φ ↦ can.frobWronskian φ * φ ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 (-2)) := by
    have h0 : Filter.Tendsto (fun φ ↦ can.frobWronskian φ * φ ^ 3 + 2) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      can.isBigO_W3_add2.trans_tendsto (by
        simpa using
          ((continuous_pow 2 : Continuous (fun φ : ℝ ↦ φ ^ 2)).tendsto 0).mono_left
            nhdsWithin_le_nhds)
    have hsub := h0.sub (tendsto_const_nhds (x := (2 : ℝ)))
    simpa only [add_sub_cancel_right, zero_sub] using hsub
  have hne : ∀ᶠ φ in 𝓝[>] (0 : ℝ), can.frobWronskian φ * φ ^ 3 ≠ 0 :=
    hlim.eventually (isOpen_ne.mem_nhds (by norm_num))
  have hinv : Filter.Tendsto (fun φ ↦ (can.frobWronskian φ * φ ^ 3)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 ((-2 : ℝ)⁻¹)) :=
    hlim.inv₀ (by norm_num)
  exact ⟨hne, hinv.isBigO_one ℝ⟩

private lemma one_isBigO_log_nhdsGT : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] (0 : ℝ)] Real.log := by
  refine Asymptotics.IsBigO.of_bound 1
    (Filter.mem_of_superset (Ioo_mem_nhdsGT (Real.exp_pos (-1))) fun φ hφ ↦ ?_)
  have hl : Real.log φ ≤ -1 := (Real.log_le_log hφ.1 hφ.2.le).trans_eq (Real.log_exp (-1))
  change |(1 : ℝ)| ≤ 1 * |Real.log φ|; rw [abs_one, one_mul, abs_of_neg (by linarith)]; linarith

/-- Leading-order asymptotic expansion (4.18) of $B_{-2}$ as $\phi_0 \to 0^+$. -/
theorem Bm2Exact_sub_Bm2Approx_isBigO (Ψ₀ Θ₀ : ℝ) :
    (fun φ ↦ can.Bm2Exact Ψ₀ (can.closedPsiRHS Ψ₀ Θ₀ φ / Real.sin φ) φ -
      can.Bm2Approx Ψ₀ Θ₀ φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
  let W3 := fun φ : ℝ ↦ can.frobWronskian φ * φ ^ 3
  let dEx := fun φ : ℝ ↦ can.closedPsiRHS Ψ₀ Θ₀ φ / Real.sin φ
  let dSm := fun φ : ℝ ↦ can.psiDerivSmallPhi Ψ₀ Θ₀ φ
  let num3 := fun φ : ℝ ↦ φ ^ 3 * can.psi0Trunc φ * (dEx φ - dSm φ) +
    φ ^ 2 * (can.psi0Trunc φ * (φ * dSm φ) - (φ * deriv can.psi0Trunc φ) * Ψ₀ -
      (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀)) -
    can.Bm2Approx Ψ₀ Θ₀ φ * (W3 φ + 2)
  have h_ev : (fun φ ↦ can.Bm2Exact Ψ₀ (dEx φ) φ - can.Bm2Approx Ψ₀ Θ₀ φ) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun φ ↦ num3 φ * (W3 φ)⁻¹) := by
    refine Filter.mem_of_superset (Filter.inter_mem can.wronskian_inv_asymptotics.1
      self_mem_nhdsWithin) fun φ ⟨hW3, hφ⟩ ↦ ?_
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ)
    have hW0 : can.frobWronskian φ ≠ 0 := fun h ↦ hW3 (by simp [h])
    change can.Bm2Exact Ψ₀ (dEx φ) φ - can.Bm2Approx Ψ₀ Θ₀ φ = num3 φ * (W3 φ)⁻¹
    dsimp only [num3, W3]
    rw [Bm2Exact_def, Bm2Approx_def]; field_simp [hW0, hφ0]; ring
  refine Asymptotics.IsBigO.congr' ?_ h_ev.symm (Filter.EventuallyEq.refl _ _)
  have ht1 : (fun φ ↦ φ ^ 3 * can.psi0Trunc φ * (dEx φ - dSm φ)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ ^ 3) := by
    have h := ((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) _).mul can.isBigO_psi0Trunc).mul
      (can.psiDerivSmallPhi_isBigO Ψ₀ Θ₀)
    refine h.trans ?_
    simpa only [mul_one] using isBigO_pow_nhdsGT (m := 6) (n := 3) (by norm_num) |>.congr'
      (Filter.Eventually.of_forall fun φ ↦ by ring) (Filter.EventuallyEq.refl _ _)
  have hds_ev : (fun φ ↦ φ * dSm φ) =ᶠ[𝓝[>] (0 : ℝ)] (fun φ ↦ (can.k * can.cP * (Ψ₀ + Θ₀) -
      2 * Ψ₀) - can.h * can.k * Ψ₀ * φ +
      ((can.k * can.cP * (Θ₀ - 2 * Ψ₀) + 4 * Ψ₀) / 6) * φ ^ 2) := by
    refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ); change φ * dSm φ = _; dsimp only [dSm]
    rw [psiDerivSmallPhi_def]; field_simp [hφ0]
  have hds_O1 : (fun φ ↦ φ * dSm φ) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
    have hp := isBigO_poly2_one_nhdsGT (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀)
      (-can.h * can.k * Ψ₀) ((can.k * can.cP * (Θ₀ - 2 * Ψ₀) + 4 * Ψ₀) / 6)
    have h1 : (fun φ : ℝ ↦ (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀) -
        can.h * can.k * Ψ₀ * φ +
        ((can.k * can.cP * (Θ₀ - 2 * Ψ₀) + 4 * Ψ₀) / 6) * φ ^ 2)
        =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
      hp.congr' (Filter.Eventually.of_forall fun _ ↦ by ring) (Filter.EventuallyEq.refl _ _)
    exact h1.congr' hds_ev.symm (Filter.EventuallyEq.refl _ _)
  have hds_sub : (fun φ ↦ φ * dSm φ - (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀)) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ) := by
    have hev : (fun φ ↦ φ * dSm φ - (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun φ ↦ (-can.h * can.k * Ψ₀ +
          ((can.k * can.cP * (Θ₀ - 2 * Ψ₀) + 4 * Ψ₀) / 6) * φ) * φ) :=
      hds_ev.mono fun φ h ↦ by dsimp only at h ⊢; rw [h]; ring
    refine Asymptotics.IsBigO.congr' ?_ hev.symm (Filter.EventuallyEq.refl _ _)
    have hq := isBigO_poly2_one_nhdsGT (-can.h * can.k * Ψ₀)
      ((can.k * can.cP * (Θ₀ - 2 * Ψ₀) + 4 * Ψ₀) / 6) 0
    simpa only [one_mul, zero_mul, add_zero] using
      hq.mul (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ) _)
  have hmid : (fun φ ↦ can.psi0Trunc φ * (φ * dSm φ) - (φ * deriv can.psi0Trunc φ) * Ψ₀ -
      (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
    have heq : (fun φ ↦ can.psi0Trunc φ * (φ * dSm φ) - (φ * deriv can.psi0Trunc φ) * Ψ₀ -
        (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀)) =
        (fun φ ↦ (can.psi0Trunc φ - 1) * (φ * dSm φ) +
          (φ * dSm φ - (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀)) -
          (φ * deriv can.psi0Trunc φ) * Ψ₀) := by ext φ; ring
    rw [heq]
    have h1 : (fun φ ↦ (can.psi0Trunc φ - 1) * (φ * dSm φ)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
      simpa only [mul_one] using can.isBigO_psi0Trunc_sub_one.mul hds_O1
    have h2 : (fun φ ↦ (φ * deriv can.psi0Trunc φ) * Ψ₀) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) :=
      (can.isBigO_phi_mul_deriv_psi0Trunc.const_mul_left Ψ₀).congr'
        (Filter.Eventually.of_forall fun _ ↦ by ring) (Filter.EventuallyEq.refl _ _)
    exact (h1.add hds_sub).sub h2
  have ht2 : (fun φ ↦ φ ^ 2 * (can.psi0Trunc φ * (φ * dSm φ) - (φ * deriv can.psi0Trunc φ) * Ψ₀ -
      (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀))) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
    have h := (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 2) _).mul hmid
    exact h.congr' (Filter.EventuallyEq.refl _ _) (Filter.Eventually.of_forall fun φ ↦ by ring)
  have ht3 : (fun φ ↦ can.Bm2Approx Ψ₀ Θ₀ φ * (W3 φ + 2)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
    have hBm : can.Bm2Approx Ψ₀ Θ₀ =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 2) := by
      have heq : can.Bm2Approx Ψ₀ Θ₀ =
          (fun φ ↦ (-(can.k * can.cP / 2) * (Θ₀ + Ψ₀) + Ψ₀) * φ ^ 2) :=
        funext fun φ ↦ can.Bm2Approx_def Ψ₀ Θ₀ φ
      rw [heq]; exact (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 2) _).const_mul_left _
    exact (hBm.mul can.isBigO_W3_add2).trans (isBigO_pow_nhdsGT (m := 4) (n := 3) (by norm_num)
      |>.congr' (Filter.Eventually.of_forall fun φ ↦ by ring) (Filter.EventuallyEq.refl _ _))
  have hnum3 : num3 =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := (ht1.add ht2).sub ht3
  simpa only [mul_one] using hnum3.mul can.wronskian_inv_asymptotics.2

/-- Asymptotic expansion (4.17) of $B_0$ to $O(\phi_0^3 \log\phi_0)$ as $\phi_0 \to 0^+$. -/
theorem B0Exact_sub_B0Approx_isBigO (Ψ₀ Θ₀ : ℝ) :
    (fun φ ↦ can.B0Exact Ψ₀ (can.closedPsiRHS Ψ₀ Θ₀ φ / Real.sin φ) φ -
      can.B0Approx Ψ₀ Θ₀ φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3 * Real.log φ) := by
  let W3 := fun φ : ℝ ↦ can.frobWronskian φ * φ ^ 3
  let dEx := fun φ : ℝ ↦ can.closedPsiRHS Ψ₀ Θ₀ φ / Real.sin φ
  let dSm := fun φ : ℝ ↦ can.psiDerivSmallPhi Ψ₀ Θ₀ φ
  let R := can.beta * (-2 * can.beta ^ 2 + 5 * can.gamma - 6) / 9
  let B0_alg := fun φ : ℝ ↦ (can.k * can.cP / 2) * (Θ₀ + Ψ₀) -
    (can.h * can.k ^ 2 * can.cP / 2) * (Θ₀ + Ψ₀) * φ +
    ((-can.k * can.cP * (5 * Ψ₀ + 2 * Θ₀) +
      (4 - 3 * can.k + 9 * can.h ^ 2 * can.k ^ 2) * Ψ₀) / 12) * φ ^ 2
  let B0_log := fun φ : ℝ ↦ -((can.h ^ 2 * can.k ^ 2 - can.k) / 4) *
    (can.k * can.cP * (Θ₀ + Ψ₀) - 2 * Ψ₀) * φ ^ 2
  let Bm2_n3 := fun φ : ℝ ↦ φ ^ 3 * (can.psi0Trunc φ * dSm φ - deriv can.psi0Trunc φ * Ψ₀)
  let A_s := fun φ : ℝ ↦ (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀) - can.h * can.k * Ψ₀ * φ +
    ((can.k * can.cP * (Θ₀ - 2 * Ψ₀) + 4 * Ψ₀) / 6) * φ ^ 2
  let num3 := fun φ : ℝ ↦ -(φ ^ 3 * can.psiM2Trunc φ) * (dEx φ - dSm φ) +
    (-can.psiM2LogCoeff * (Bm2_n3 φ + 2 * can.Bm2Approx Ψ₀ Θ₀ φ) - B0_log φ * (W3 φ + 2)) *
      Real.log φ +
    (can.psiM2LogCoeff * φ ^ 2 * Ψ₀ * (can.psi0Trunc φ - 1) - Ψ₀ * R * φ ^ 3 +
      A_s φ * R * φ ^ 3 - B0_alg φ * (W3 φ - (-2 - φ ^ 2)) +
      (can.psiM2LogCoeff * φ ^ 2 * Ψ₀ + Ψ₀ * (-2 + can.beta * φ) -
        A_s φ * (1 - can.beta * φ) - B0_alg φ * (-2 - φ ^ 2)))
  have h_ev : (fun φ ↦ can.B0Exact Ψ₀ (dEx φ) φ - can.B0Approx Ψ₀ Θ₀ φ) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun φ ↦ num3 φ * (W3 φ)⁻¹) := by
    refine Filter.mem_of_superset (Filter.inter_mem can.wronskian_inv_asymptotics.1
      self_mem_nhdsWithin) fun φ ⟨hW3, hφ⟩ ↦ ?_
    have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ)
    have hW0 : can.frobWronskian φ ≠ 0 := fun h ↦ hW3 (by simp [h])
    have h0 := can.hasDerivAt_psi0Trunc φ; have hm := can.hasDerivAt_psiM2Trunc hφ0
    have hB0_eq : can.B0Approx Ψ₀ Θ₀ φ = B0_alg φ + B0_log φ * Real.log φ := by
      rw [B0Approx_def]; dsimp only [B0_alg, B0_log]; ring
    have hlog_cancel : -can.psiM2LogCoeff * (2 * can.Bm2Approx Ψ₀ Θ₀ φ) - B0_log φ * 2 = 0 := by
      rw [psiM2LogCoeff_def, Bm2Approx_def, beta_def, gamma_def]
      dsimp only [B0_log]; ring
    have hAs : φ * dSm φ = A_s φ := by
      dsimp only [dSm, A_s]; rw [psiDerivSmallPhi_def]; field_simp [hφ0]
    change can.B0Exact Ψ₀ (dEx φ) φ - can.B0Approx Ψ₀ Θ₀ φ = num3 φ * (W3 φ)⁻¹
    rw [B0Exact_def, hB0_eq]
    have hnum_split : num3 φ = φ ^ 3 * (Ψ₀ * deriv can.psiM2Trunc φ - dEx φ * can.psiM2Trunc φ) -
        (B0_alg φ + B0_log φ * Real.log φ) * W3 φ := by
      dsimp only [num3, Bm2_n3, W3]
      have hsub : φ ^ 3 * (Ψ₀ * deriv can.psiM2Trunc φ - dSm φ * can.psiM2Trunc φ) =
          (-can.psiM2LogCoeff * (φ ^ 3 * (can.psi0Trunc φ * dSm φ -
            deriv can.psi0Trunc φ * Ψ₀))) * Real.log φ +
          (can.psiM2LogCoeff * φ ^ 2 * Ψ₀ * can.psi0Trunc φ +
            Ψ₀ * (-2 + can.beta * φ - R * φ ^ 3) - A_s φ * (1 - can.beta * φ - R * φ ^ 3)) := by
        rw [hm.1.deriv, h0.1.deriv, psiM2Trunc_def, ← hAs]; dsimp only [R]; field_simp [hφ0]; ring
      linear_combination -hsub + Real.log φ * hlog_cancel
    rw [hnum_split]; dsimp only [W3]; field_simp [hW0, hφ0]
  refine Asymptotics.IsBigO.congr' ?_ h_ev.symm (Filter.EventuallyEq.refl _ _)
  have hpow3 : (fun φ : ℝ ↦ φ ^ 3) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3 * Real.log φ) := by
    simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) _).mul one_isBigO_log_nhdsGT
  have hpsiM2_3 : (fun φ ↦ φ ^ 3 * can.psiM2Trunc φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
    have hev : (fun φ ↦ φ ^ 3 * can.psiM2Trunc φ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun φ ↦ can.psiM2LogCoeff * can.psi0Trunc φ * (φ ^ 3 * Real.log φ) +
          (1 - can.beta * φ - R * φ ^ 3) * φ) := by
      refine Filter.mem_of_superset self_mem_nhdsWithin fun φ hφ ↦ ?_
      have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ); change φ ^ 3 * can.psiM2Trunc φ = _
      rw [psiM2Trunc_def]; dsimp only [R]; field_simp [hφ0]; ring
    refine Asymptotics.IsBigO.congr' ?_ hev.symm (Filter.EventuallyEq.refl _ _)
    have hlog3 : (fun φ : ℝ ↦ φ ^ 3 * Real.log φ) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
      have h := (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ) (𝓝[>] (0 : ℝ))).mul
        (isBigO_pow_mul_log_one_nhdsGT (n := 2) (by norm_num))
      exact h.congr' (Filter.Eventually.of_forall fun φ ↦ by ring)
        (Filter.Eventually.of_forall fun φ ↦ by dsimp only; rw [mul_one])
    have ht_a : (fun φ ↦ can.psiM2LogCoeff * can.psi0Trunc φ * (φ ^ 3 * Real.log φ))
        =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
      simpa only [one_mul] using
        (can.isBigO_psi0Trunc.const_mul_left can.psiM2LogCoeff).mul hlog3
    have ht_b : (fun φ : ℝ ↦ (1 - can.beta * φ - R * φ ^ 3) * φ)
        =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
      have hb0 : (fun φ : ℝ ↦ 1 - can.beta * φ - R * φ ^ 3)
          =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
        (isBigO_poly4_one_nhdsGT 1 (-can.beta) 0 (-R) 0).congr'
          (Filter.Eventually.of_forall fun _ ↦ by ring) (Filter.EventuallyEq.refl _ _)
      simpa only [one_mul] using
        hb0.mul (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ) (𝓝[>] (0 : ℝ)))
    exact ht_a.add ht_b
  have ht1 := ((hpsiM2_3.neg_left.mul (can.psiDerivSmallPhi_isBigO Ψ₀ Θ₀)).trans
    (isBigO_pow_nhdsGT (m := 4) (n := 3) (by norm_num) |>.congr'
      (Filter.Eventually.of_forall fun φ ↦ by ring) (Filter.EventuallyEq.refl _ _))).trans hpow3
  have hBm2_diff : (fun φ ↦ Bm2_n3 φ + 2 * can.Bm2Approx Ψ₀ Θ₀ φ) =O[𝓝[>] (0 : ℝ)]
      (fun φ ↦ φ ^ 3) := by
    have h1 : (fun φ ↦ Bm2_n3 φ + 2 * can.Bm2Approx Ψ₀ Θ₀ φ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun φ ↦ W3 φ * (can.Bm2Exact Ψ₀ (dEx φ) φ - can.Bm2Approx Ψ₀ Θ₀ φ) +
          can.Bm2Approx Ψ₀ Θ₀ φ * (W3 φ + 2) - φ ^ 3 * can.psi0Trunc φ * (dEx φ - dSm φ)) := by
      refine Filter.mem_of_superset (Filter.inter_mem can.wronskian_inv_asymptotics.1
        self_mem_nhdsWithin) fun φ ⟨hW3, hφ⟩ ↦ ?_
      have hφ0 := ne_of_gt (Set.mem_Ioi.mp hφ)
      have hW0 : can.frobWronskian φ ≠ 0 := fun h ↦ hW3 (by simp [h])
      change Bm2_n3 φ + 2 * can.Bm2Approx Ψ₀ Θ₀ φ = _
      dsimp only [Bm2_n3, W3]; rw [Bm2Exact_def]; field_simp [hW0, hφ0]; ring
    refine Asymptotics.IsBigO.congr' ?_ h1.symm (Filter.EventuallyEq.refl _ _)
    have hW3_O1 : W3 =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
      have heq : W3 = (fun φ ↦ (W3 φ - (-2 - φ ^ 2)) + (-2 - φ ^ 2)) := by ext φ; ring
      have hsub : (fun φ : ℝ ↦ -2 - φ ^ 2) =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
        (isBigO_poly2_one_nhdsGT (-2) 0 (-1)).congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
          (Filter.EventuallyEq.refl _ _)
      rw [heq]
      exact (can.wronskian_mul_pow3_asymptotics.trans
        (by simpa only [pow_zero] using isBigO_pow_nhdsGT (m := 3) (n := 0) (Nat.zero_le 3))).add
        hsub
    have hBm : can.Bm2Approx Ψ₀ Θ₀ =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 2) := by
      have heq : can.Bm2Approx Ψ₀ Θ₀ =
          (fun φ ↦ (-(can.k * can.cP / 2) * (Θ₀ + Ψ₀) + Ψ₀) * φ ^ 2) :=
        funext fun φ ↦ can.Bm2Approx_def Ψ₀ Θ₀ φ
      rw [heq]; exact (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 2) _).const_mul_left _
    have h1a : (fun φ ↦ W3 φ * (can.Bm2Exact Ψ₀ (dEx φ) φ - can.Bm2Approx Ψ₀ Θ₀ φ))
        =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
      simpa only [one_mul] using hW3_O1.mul (can.Bm2Exact_sub_Bm2Approx_isBigO Ψ₀ Θ₀)
    have h1b : (fun φ ↦ can.Bm2Approx Ψ₀ Θ₀ φ * (W3 φ + 2))
        =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) :=
      (hBm.mul can.isBigO_W3_add2).trans (isBigO_pow_nhdsGT (m := 4) (n := 3)
        (by norm_num) |>.congr' (Filter.Eventually.of_forall fun φ ↦ by ring)
        (Filter.EventuallyEq.refl _ _))
    have h1c := ((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) (𝓝[>] (0 : ℝ))).mul
      can.isBigO_psi0Trunc).mul (can.psiDerivSmallPhi_isBigO Ψ₀ Θ₀)
    have h1c' : (fun φ ↦ φ ^ 3 * can.psi0Trunc φ * (dEx φ - dSm φ))
        =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
      simpa only [mul_one] using h1c.trans (isBigO_pow_nhdsGT (m := 6) (n := 3) (by norm_num)
        |>.congr' (Filter.Eventually.of_forall fun φ ↦ by ring) (Filter.EventuallyEq.refl _ _))
    exact (h1a.add h1b).sub h1c'
  have hBlog_W : (fun φ ↦ B0_log φ * (W3 φ + 2)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
    have hBl : B0_log =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 2) := by
      have heq : B0_log = (fun φ ↦ (-((can.h ^ 2 * can.k ^ 2 - can.k) / 4) *
          (can.k * can.cP * (Θ₀ + Ψ₀) - 2 * Ψ₀)) * φ ^ 2) := by ext φ; dsimp only [B0_log]
      rw [heq]; exact (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 2) _).const_mul_left _
    exact (hBl.mul can.isBigO_W3_add2).trans (isBigO_pow_nhdsGT (m := 4) (n := 3) (by norm_num)
      |>.congr' (Filter.Eventually.of_forall fun φ ↦ by ring) (Filter.EventuallyEq.refl _ _))
  have ht2 := ((hBm2_diff.const_mul_left (-can.psiM2LogCoeff)).sub hBlog_W).mul
    (Asymptotics.isBigO_refl Real.log (𝓝[>] (0 : ℝ)))
  have hBalg_O1 : B0_alg =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    (isBigO_poly2_one_nhdsGT ((can.k * can.cP / 2) * (Θ₀ + Ψ₀))
      (-(can.h * can.k ^ 2 * can.cP / 2) * (Θ₀ + Ψ₀))
      ((-can.k * can.cP * (5 * Ψ₀ + 2 * Θ₀) +
        (4 - 3 * can.k + 9 * can.h ^ 2 * can.k ^ 2) * Ψ₀) / 12)).congr'
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [B0_alg]; ring)
      (Filter.EventuallyEq.refl _ _)
  have hAs_O1 : A_s =O[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    (isBigO_poly2_one_nhdsGT (can.k * can.cP * (Ψ₀ + Θ₀) - 2 * Ψ₀) (-can.h * can.k * Ψ₀)
      ((can.k * can.cP * (Θ₀ - 2 * Ψ₀) + 4 * Ψ₀) / 6)).congr'
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [A_s]; ring)
      (Filter.EventuallyEq.refl _ _)
  have hquad_O3 : (fun φ ↦ can.psiM2LogCoeff * φ ^ 2 * Ψ₀ + Ψ₀ * (-2 + can.beta * φ) -
      A_s φ * (1 - can.beta * φ) - B0_alg φ * (-2 - φ ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
    let c₃ := (-5 * Ψ₀ * can.cP * can.k + 4 * Ψ₀ - 2 * Θ₀ * can.cP * can.k) * can.h * can.k / 6
    let c₄ := (-5 * Ψ₀ * can.cP * can.k + 9 * Ψ₀ * can.h ^ 2 * can.k ^ 2 - 3 * Ψ₀ * can.k +
      4 * Ψ₀ - 2 * Θ₀ * can.cP * can.k) / 12
    have heq : (fun φ ↦ can.psiM2LogCoeff * φ ^ 2 * Ψ₀ + Ψ₀ * (-2 + can.beta * φ) -
        A_s φ * (1 - can.beta * φ) - B0_alg φ * (-2 - φ ^ 2)) =
        (fun φ ↦ (c₃ + c₄ * φ) * φ ^ 3) := by
      ext φ; rw [psiM2LogCoeff_def, gamma_def, beta_def]
      dsimp only [A_s, B0_alg, c₃, c₄]; ring
    rw [heq]
    simpa only [one_mul] using
      (isBigO_poly2_one_nhdsGT c₃ c₄ 0 |>.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
        (Filter.EventuallyEq.refl _ _)).mul
        (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) (𝓝[>] (0 : ℝ)))
  have ht3_a : (fun φ ↦ can.psiM2LogCoeff * φ ^ 2 * Ψ₀ * (can.psi0Trunc φ - 1)) =O[𝓝[>]
      (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
    have h := (((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 2) _).const_mul_left
      (can.psiM2LogCoeff * Ψ₀)).mul can.isBigO_psi0Trunc_sub_one)
    exact h.congr' (Filter.Eventually.of_forall fun φ ↦ by ring)
      (Filter.Eventually.of_forall fun φ ↦ by ring)
  have ht3_b : (fun φ : ℝ ↦ Ψ₀ * R * φ ^ 3) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) :=
    (Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) (𝓝[>] (0 : ℝ))).const_mul_left (Ψ₀ * R)
  have ht3_c : (fun φ ↦ A_s φ * R * φ ^ 3) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
    simpa only [one_mul, mul_assoc] using
      hAs_O1.mul ((Asymptotics.isBigO_refl (fun φ : ℝ ↦ φ ^ 3) (𝓝[>] (0 : ℝ))).const_mul_left R)
  have ht3_d : (fun φ ↦ B0_alg φ * (W3 φ - (-2 - φ ^ 2)))
      =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3) := by
    simpa only [one_mul] using hBalg_O1.mul can.wronskian_mul_pow3_asymptotics
  have ht3 := ((((ht3_a.sub ht3_b).add ht3_c).sub ht3_d).add hquad_O3).trans hpow3
  have hnum3 : num3 =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ ^ 3 * Real.log φ) := (ht1.add ht2).add ht3
  simpa only [mul_one] using hnum3.mul can.wronskian_inv_asymptotics.2

/-- Appendix C correspondence (`app:bzero_and_btwo`): $B_0 - \frac{k c_p}{2 c} H_z^{\mathcal{B}} =
O(\phi)$ as $\phi \to 0$. -/
theorem B0Approx_sub_angMomB_isBigO (Ψ₀ Θ₀ : ℝ) :
    (fun φ ↦ can.B0Approx Ψ₀ Θ₀ φ - (can.k * can.cP / (2 * can.c)) * can.angMomB Ψ₀ Θ₀ φ)
      =O[𝓝 (0 : ℝ)] (fun φ ↦ φ) := by
  let c₁ := -(can.h * can.k ^ 2 * can.cP / 2) * (Θ₀ + Ψ₀)
  let cL := -((can.h ^ 2 * can.k ^ 2 - can.k) / 4) * (can.k * can.cP * (Θ₀ + Ψ₀) - 2 * Ψ₀)
  let c₂ := (-can.k * can.cP * (5 * Ψ₀ + 2 * Θ₀) +
    (4 - 3 * can.k + 9 * can.h ^ 2 * can.k ^ 2) * Ψ₀) / 12
  have hc0 : can.c ≠ 0 := can.c_pos.ne'
  have heq : (fun φ ↦ can.B0Approx Ψ₀ Θ₀ φ - (can.k * can.cP / (2 * can.c)) *
        can.angMomB Ψ₀ Θ₀ φ) =
      (fun φ ↦ c₁ * φ + cL * (φ * (φ * Real.log φ)) + c₂ * (φ * φ) +
        (-(can.k * can.cP / 2 * Ψ₀)) * (Real.cos φ - 1)) := by
    ext φ; rw [B0Approx_def, angMomB_def]; dsimp only [c₁, cL, c₂]; field_simp [hc0]; ring
  rw [heq]
  have hid : (fun φ : ℝ ↦ φ) =O[𝓝 (0 : ℝ)] (fun φ ↦ φ) := Asymptotics.isBigO_refl _ _
  have hid0 : (fun φ : ℝ ↦ φ) =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) :=
    (continuous_id.tendsto 0).isBigO_one ℝ
  have hlog : (fun φ : ℝ ↦ φ * (φ * Real.log φ)) =O[𝓝 (0 : ℝ)] (fun φ ↦ φ) := by
    simpa only [mul_one] using hid.mul ((Real.continuous_mul_log.tendsto (0 : ℝ)).isBigO_one ℝ)
  have hsq : (fun φ : ℝ ↦ φ * φ) =O[𝓝 (0 : ℝ)] (fun φ ↦ φ) := by
    simpa only [mul_one] using hid.mul hid0
  have hcos : (fun φ : ℝ ↦ Real.cos φ - 1) =O[𝓝 (0 : ℝ)] (fun φ ↦ φ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ)
      zero_lt_one) fun φ hφ ↦ ?_)
    have hφ1 : |φ| ≤ 1 := by
      have := Metric.mem_ball.mp hφ; rw [Real.dist_eq, sub_zero] at this; exact this.le
    have h1 := abs_cos_sub_one_add_sq_div_two_le φ
    have h2 : |Real.cos φ - 1| ≤ φ ^ 4 / 24 + φ ^ 2 / 2 := by
      have : Real.cos φ - 1 = (Real.cos φ - (1 - φ ^ 2 / 2)) - φ ^ 2 / 2 := by ring
      rw [this]
      exact (abs_sub _ _).trans (add_le_add h1 (by rw [abs_of_nonneg (by positivity)]))
    have h4 : φ ^ 4 ≤ φ ^ 2 := by
      have h21 : φ ^ 2 ≤ 1 := by nlinarith [abs_nonneg φ, sq_abs φ]
      nlinarith [sq_nonneg φ]
    have h3 : φ ^ 2 ≤ |φ| := by
      calc φ ^ 2 = |φ| * |φ| := by rw [← sq, sq_abs]
        _ ≤ 1 * |φ| := mul_le_mul_of_nonneg_right hφ1 (abs_nonneg φ)
        _ = |φ| := one_mul _
    change |Real.cos φ - 1| ≤ 1 * |φ|; linarith [abs_nonneg φ]
  exact (((hid.const_mul_left c₁).add (hlog.const_mul_left cL)).add (hsq.const_mul_left c₂)).add
    (hcos.const_mul_left _)

end InitialConditionExtraction

end RockingCan

end Papers.arxiv_2302_08335
