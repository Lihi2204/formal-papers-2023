module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.LpSolvabilityConstOne

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Sharp $L^p$ Solvability ($1 \le p < 2$) and Operator–PV Bridge for `exactSol2` (Section 2.2)

This module formalizes explicit $L^p(a, b)$ solvability for $f \equiv 1$ when $1 \le p < 2$ and
the operator–principal-value bridge for `exactSol2` from Section 2.2 (, line 232)
of Martin Costabel's *Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. `const_one_sol_memLp_lt_two`: explicit $L^p(a, b)$ solution for $f \equiv 1$ on $(-1, 1)$ when
   $1 \le p < 2$ (lying outside $L^2(a, b)$).
2. `lens_sol_memLp_lt_two`: explicit $L^p(a, b)$ solution for $f \equiv 1$ across the open $L^p$
   spectral lens $1 - 1/p < \mathrm{Re}\,\alpha < 1/p$ when $1 \le p < 2$.
3. `finiteHilbertOp_exactSol2_ae_eq`: $L^2(a, b)$ operator agreement
   `finiteHilbertOp a b (exactSol2 a b γ) =ᵐ exactHilbertSol2 a b γ` for
   $-1/2 < \mathrm{Re}\,\gamma < 1/2$ ($\mathrm{Re}\,\gamma \ne 0$).

## Main declarations

- `Papers.arxiv_2303_13693.const_one_sol_memLp_lt_two`,
  `Papers.arxiv_2303_13693.lens_sol_memLp_lt_two`,
  `Papers.arxiv_2303_13693.finiteHilbertOp_exactSol2_ae_eq`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.2
  (, line 232): $L^p$ solvability for $1 \le p < 2$.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

private lemma I_mul_cot_pi_half_sub_log {r : ℝ} (hr1 : -1 < r) (hr2 : r < 1) :
    let γ : ℝ := Real.log ((1 - r) / (1 + r)) / (2 * Real.pi)
    let α : ℂ := (1 / 2 : ℂ) - Complex.I * (γ : ℂ)
    Complex.I * Complex.cot (Real.pi * α) = (r : ℂ) := by
  intro γ α
  have hα0 : 0 < α.re := by simp [α]
  have hα1 : α.re < 1 := by simp [α]; norm_num
  have hsin := sin_pi_mul_ne_zero_of_re_Ioo hα0 hα1
  have h1mr : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have hpos : 0 < (1 - r) / (1 + r) := div_pos h1mr h1pr
  have hexp_γ : Complex.exp (2 * Real.pi * Complex.I * α) = (((r - 1) / (1 + r) : ℝ) : ℂ) := by
    have hsplit : 2 * Real.pi * Complex.I * α =
        ((Real.log ((1 - r) / (1 + r)) : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
      dsimp [α, γ]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
      linear_combination -(Real.log ((1 - r) / (1 + r)) : ℂ) * Complex.I_sq
    rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hpos]
    push_cast; ring
  have hcayley := neg_I_mul_cot_cayley hsin
  rw [hexp_γ] at hcayley
  set μ : ℂ := -Complex.I * Complex.cot (Real.pi * α)
  have hμ1 : μ ≠ 1 := (mem_circleArc_of_eq_neg_I_mul_cot hsin).1
  have h1prC : (1 + (r : ℂ)) ≠ 0 := by exact_mod_cast h1pr.ne'
  have hr1C : (-r : ℂ) - 1 ≠ 0 := by exact_mod_cast (show -r - 1 ≠ 0 by linarith)
  have heq_neg : (μ + 1) / (μ - 1) = ((-r : ℂ) + 1) / ((-r : ℂ) - 1) := by
    rw [hcayley]
    push_cast; field_simp [h1prC, hr1C]; ring
  rw [div_eq_div_iff (sub_ne_zero.mpr hμ1) hr1C] at heq_neg
  have hdiff : 2 * (μ - (-r : ℂ)) = 0 := by linear_combination -heq_neg
  have hneg : μ = -r := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left two_ne_zero)
  linear_combination -hneg

/-- Explicit $L^p(a, b)$ solvability for $f \equiv 1$ on the spectral cut $(-1, 1)$ when
$1 \le p < 2$ (Section 2.2, line 232): `u = (1/2) • exactSol2 a b (1/2 - i γ)` solves
`r • u - A_Ω u = 1` everywhere on `(a, b)`, belongs to $L^p(a, b)$, and lies outside $L^2(a, b)$. -/
theorem const_one_sol_memLp_lt_two {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp2 : p < 2) {r : ℝ} (hr1 : -1 < r) (hr2 : r < 1) :
    let γ : ℝ := Real.log ((1 - r) / (1 + r)) / (2 * Real.pi)
    let α : ℂ := (1 / 2 : ℂ) - Complex.I * (γ : ℂ)
    let u : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * exactSol2 a b α x
    MemLp u p (volume.restrict (Ioo a b)) ∧
      ¬ MemLp u 2 (volume.restrict (Ioo a b)) ∧
      ∀ x ∈ Ioo a b, (r : ℂ) * u x - finiteHilbertApply a b u x = 1 := by
  intro γ α u
  have hp_top : p ≠ ∞ := (lt_of_lt_of_le hp2 le_top).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp_top
  have hp_lt2 : p.toReal < 2 := by
    rw [← ENNReal.toReal_ofNat (n := 2)]
    exact (ENNReal.toReal_lt_toReal hp_top (by norm_num)).mpr hp2
  have hα_re : α.re = 1 / 2 := by simp [α]
  have hsin := sin_pi_mul_ne_zero_of_re_Ioo (by linarith : 0 < α.re) (by linarith : α.re < 1)
  have hmem_ex : MemLp (exactSol2 a b α) p (volume.restrict (Ioo a b)) :=
    memLp_exactSol2_of_re_Ioo hab hp1 hp_top
      (by
        rw [hα_re]
        have : -1 / p.toReal < 0 := div_neg_of_neg_of_pos (by norm_num) hp_pos
        linarith)
      (by rw [hα_re]; exact one_div_lt_one_div_of_lt hp_pos hp_lt2)
  have hmem : MemLp u p (volume.restrict (Ioo a b)) := hmem_ex.const_smul (1 / 2 : ℂ)
  have hnot2 : ¬ MemLp u 2 (volume.restrict (Ioo a b)) := by
    intro hu2
    have h2 : MemLp (exactSol2 a b α) 2 (volume.restrict (Ioo a b)) := by
      refine (hu2.const_smul (2 : ℂ)).ae_eq (.of_forall fun x ↦ ?_)
      simp only [u, Pi.smul_apply, smul_eq_mul]; ring
    rw [memLp_exactSol2_iff hab (by norm_num) (by norm_num) hsin] at h2
    simp only [ENNReal.toReal_ofNat, hα_re] at h2
    linarith [h2.2]
  refine ⟨hmem, hnot2, fun x hx ↦ ?_⟩
  have hsmul : finiteHilbertApply a b u x =
      (1 / 2 : ℂ) * finiteHilbertApply a b (exactSol2 a b α) x :=
    finiteHilbertApply_smul (1 / 2 : ℂ)
      (tendsto_cauchyPV_exactSol2_of_re_pos hx (by linarith) (by linarith))
  have hcot := I_mul_cot_pi_half_sub_log hr1 hr2
  have hrhs := exactRhs2_eq_two_of_eq_I_mul_cot (a := a) (b := b) hsin hcot.symm x
  have hsie := exactSol2_satisfies_sie (r : ℂ) hx (by linarith : -1 < α.re) (by linarith : α.re < 1)
  rw [hsmul]
  dsimp only [u]
  linear_combination (1 / 2 : ℂ) * hsie + (1 / 2 : ℂ) * hrhs

/-- Explicit $L^p(a, b)$ solvability for $f \equiv 1$ across the entire open $L^p$ spectral lens
$1 - \frac{1}{p} < \mathrm{Re}\,\alpha < \frac{1}{p}$ when $1 \le p < 2$. -/
theorem lens_sol_memLp_lt_two {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp2 : p < 2) {α : ℂ} (hlo : 1 - 1 / p.toReal < α.re) (hhi : α.re < 1 / p.toReal)
    {lam : ℂ} (hlam : lam = -Complex.I * Complex.cot (Real.pi * α)) :
    let u : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * exactSol2 a b (1 - α) x
    MemLp u p (volume.restrict (Ioo a b)) ∧
      ∀ x ∈ Ioo a b, lam * u x - finiteHilbertApply a b u x = 1 := by
  intro u
  have hp_top : p ≠ ∞ := (lt_of_lt_of_le hp2 le_top).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (by positivity) hp_top
  set β : ℂ := 1 - α
  have hβ_re : β.re = 1 - α.re := by simp [β]
  have hlo' : 1 - 1 / p.toReal < β.re := by linarith
  have hhi' : β.re < 1 / p.toReal := by linarith
  obtain ⟨hβ0, hβ1⟩ := re_strip_mem_unitIoo hp1 hp2 hlo' hhi'
  have hsin : Complex.sin (Real.pi * β) ≠ 0 := sin_pi_mul_ne_zero_of_re_Ioo hβ0 hβ1
  have hmem_ex : MemLp (exactSol2 a b β) p (volume.restrict (Ioo a b)) :=
    memLp_exactSol2_of_re_Ioo hab hp1 hp_top
      (by have : -1 / p.toReal < 0 := div_neg_of_neg_of_pos (by norm_num) hp_pos; linarith) hhi'
  have hmem : MemLp u p (volume.restrict (Ioo a b)) := hmem_ex.const_smul (1 / 2 : ℂ)
  refine ⟨hmem, fun x hx ↦ ?_⟩
  have hsmul : finiteHilbertApply a b u x =
      (1 / 2 : ℂ) * finiteHilbertApply a b (exactSol2 a b β) x :=
    finiteHilbertApply_smul (1 / 2 : ℂ) (tendsto_cauchyPV_exactSol2_of_re_pos hx hβ0 hβ1)
  have hlam' : lam = Complex.I * Complex.cot (Real.pi * β) := by
    have hcot : Complex.cot (Real.pi * α) = -Complex.cot (Real.pi * β) := by
      have harg : (Real.pi : ℂ) * α = Real.pi - Real.pi * β := by simp only [β]; ring
      rw [harg, Complex.cot_eq_cos_div_sin, Complex.cos_pi_sub, Complex.sin_pi_sub,
        Complex.cot_eq_cos_div_sin, neg_div]
    rw [hlam, hcot]; ring
  have hrhs := exactRhs2_eq_two_of_eq_I_mul_cot (a := a) (b := b) hsin hlam' x
  have hsie := exactSol2_satisfies_sie lam hx (by linarith : -1 < β.re) hβ1
  rw [hsmul]
  dsimp only [u]
  linear_combination (1 / 2 : ℂ) * hsie + (1 / 2 : ℂ) * hrhs

private lemma tendsto_cauchyPV_exactSol2_of_re_neg {a b x : ℝ} (hx : x ∈ Ioo a b) {α : ℂ}
    (h0 : -1 < α.re) (h1 : α.re < 0) :
    Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), exactSol2 a b α y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, exactSol2 a b α y / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (Complex.I * Real.pi * exactHilbertSol2 a b α x)) := by
  set x' : ℝ := a + b - x
  have hx' : x' ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hneg0 : 0 < (-α).re := by simp; linarith
  have hneg1 : (-α).re < 1 := by simp; linarith
  have hsym_sol : ∀ {y : ℝ}, y ∈ Ioo a b →
      exactSol2 a b α y = -exactSol2 a b (-α) (a + b - y) := by
    intro y hy
    have hpos1 : 0 < (y - a) / (b - y) := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
    have hpow : (((y - a) / (b - y) : ℝ) : ℂ) ^ α =
        ((((a + b - y) - a) / (b - (a + b - y)) : ℝ) : ℂ) ^ (-α) := by
      have hinv : (a + b - y - a) / (b - (a + b - y)) = ((y - a) / (b - y))⁻¹ := by
        rw [show a + b - y - a = b - y by ring, show b - (a + b - y) = y - a by ring, inv_div]
      have harg : (((y - a) / (b - y) : ℝ) : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hpos1.le]; exact Real.pi_ne_zero.symm
      rw [hinv, Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv]
    simp only [exactSol2_def, hpow, mul_neg, Complex.sin_neg]; ring
  have hcongr : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      (∫ y in a..(x - ε), exactSol2 a b α y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, exactSol2 a b α y / ((y : ℂ) - x)) =
      (∫ t in a..(x' - ε), exactSol2 a b (-α) t / ((t : ℂ) - x')) +
        (∫ t in (x' + ε)..b, exactSol2 a b (-α) t / ((t : ℂ) - x')) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))] with ε hε
    have hε1 : ε < x - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε2 : ε < b - x := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hL : ∫ y in a..(x - ε), exactSol2 a b α y / ((y : ℂ) - x) =
        ∫ t in (x' + ε)..b, exactSol2 a b (-α) t / ((t : ℂ) - x') := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ exactSol2 a b (-α) t / ((t : ℂ) - x')) (a + b) (a := a) (b := x - ε)
      rw [show a + b - (x - ε) = x' + ε by dsimp [x']; ring, show a + b - a = b by ring] at hsub
      rw [← hsub, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [hsym_sol ⟨hy.1, by linarith [hy.2, hε.1, hx.2]⟩,
        show ((a + b - y : ℝ) : ℂ) - (x' : ℂ) = -((y : ℂ) - x) by
          dsimp [x']; push_cast; ring, neg_div, div_neg]
    have hR : ∫ y in (x + ε)..b, exactSol2 a b α y / ((y : ℂ) - x) =
        ∫ t in a..(x' - ε), exactSol2 a b (-α) t / ((t : ℂ) - x') := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ exactSol2 a b (-α) t / ((t : ℂ) - x')) (a + b) (a := x + ε) (b := b)
      rw [show a + b - b = a by ring, show a + b - (x + ε) = x' - ε by dsimp [x']; ring] at hsub
      rw [← hsub, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      rw [hsym_sol ⟨by linarith [hy.1, hε.1, hx.1], hy.2⟩,
        show ((a + b - y : ℝ) : ℂ) - (x' : ℂ) = -((y : ℂ) - x) by
          dsimp [x']; push_cast; ring, neg_div, div_neg]
    rw [hL, hR, add_comm]
  have hlim := (tendsto_cauchyPV_exactSol2_of_re_pos hx' hneg0 hneg1).congr'
    (Filter.EventuallyEq.symm hcongr)
  have hhil_eq : exactHilbertSol2 a b (-α) x' = exactHilbertSol2 a b α x := by
    have hpos : 0 < (x - a) / (b - x) := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hinv : (x' - a) / (b - x') = ((x - a) / (b - x))⁻¹ := by
      rw [show x' - a = b - x by dsimp [x']; ring, show b - x' = x - a by dsimp [x']; ring,
        inv_div]
    have harg : (((x - a) / (b - x) : ℝ) : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hpos.le]; exact Real.pi_ne_zero.symm
    have hpow : (((x' - a) / (b - x') : ℝ) : ℂ) ^ (-α) = (((x - a) / (b - x) : ℝ) : ℂ) ^ α := by
      rw [hinv, Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv]
    simp only [exactHilbertSol2_def, hpow, mul_neg, Complex.cos_neg]
  rwa [hhil_eq] at hlim

private lemma hasDerivAt_exactSol2_pow' {a b y : ℝ} (hy : y ∈ Ioo a b) (γ : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (((t - a) / (b - t) : ℝ) : ℂ) ^ γ)
      (γ * (((b - a : ℝ) : ℂ) / ((y - a : ℝ) * (b - y : ℝ))) *
        (((y - a) / (b - y) : ℝ) : ℂ) ^ γ) y := by
  have hya : 0 < y - a := sub_pos.mpr hy.1
  have hby : 0 < b - y := sub_pos.mpr hy.2
  have hpos : 0 < (y - a) / (b - y) := div_pos hya hby
  have hL : HasDerivAt (fun t : ℝ ↦ Real.log ((t - a) / (b - t)))
      ((b - a) / ((y - a) * (b - y))) y := by
    have hd_q : HasDerivAt (fun t : ℝ ↦ (t - a) / (b - t))
        ((1 * (b - y) - (y - a) * (-1)) / (b - y) ^ 2) y :=
      ((hasDerivAt_id' y).sub_const a).div ((hasDerivAt_id' y).const_sub b) hby.ne'
    convert hd_q.log hpos.ne' using 1
    field_simp [hya.ne', hby.ne']; ring
  have hd_exp := (hL.ofReal_comp.const_mul γ).cexp
  have hcongr : ∀ᶠ t in 𝓝 y,
      Complex.exp (γ * (Real.log ((t - a) / (b - t)) : ℂ)) =
        (((t - a) / (b - t) : ℝ) : ℂ) ^ γ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with t ht
    have ht_pos : 0 < (t - a) / (b - t) := div_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
      ← Complex.ofReal_log ht_pos.le, mul_comm]
  refine (hd_exp.congr_of_eventuallyEq (Filter.EventuallyEq.symm hcongr)).congr_deriv ?_
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, mul_comm γ]
  push_cast; ring

private lemma exactSol2_compact_bound_and_deriv {a b u₀ v₀ : ℝ} (hau : a < u₀) (huv : u₀ ≤ v₀)
    (hvb : v₀ < b) (γ : ℂ) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧ ∀ t ∈ Icc u₀ v₀,
      ‖exactSol2 a b γ t‖ ≤ M ∧
        DifferentiableAt ℝ (exactSol2 a b γ) t ∧ ‖deriv (exactSol2 a b γ) t‖ ≤ D := by
  have hab : a < b := hau.trans (huv.trans_lt hvb)
  have hua : 0 < u₀ - a := sub_pos.mpr hau
  have hbv : 0 < b - v₀ := sub_pos.mpr hvb
  have hba : 0 < b - a := sub_pos.mpr hab
  set q_min : ℝ := (u₀ - a) / (b - a)
  set q_max : ℝ := (b - a) / (b - v₀)
  have hq_min : 0 < q_min := div_pos hua hba
  have hq_max : 0 < q_max := div_pos hba hbv
  set c_fac : ℝ := ‖-2 * Complex.I * Complex.sin (Real.pi * γ)‖
  set P_max : ℝ := max (q_min ^ γ.re) (q_max ^ γ.re)
  set M : ℝ := c_fac * P_max
  set D : ℝ := c_fac * (‖γ‖ * ((b - a) / ((u₀ - a) * (b - v₀))) * P_max)
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _)
    (le_trans (Real.rpow_pos_of_pos hq_min _).le (le_max_left _ _))
  refine ⟨M, D, hM, by positivity, fun t ht ↦ ?_⟩
  have ht_oo : t ∈ Ioo a b := ⟨hau.trans_le ht.1, ht.2.trans_lt hvb⟩
  have hta : 0 < t - a := sub_pos.mpr ht_oo.1
  have hbt : 0 < b - t := sub_pos.mpr ht_oo.2
  have hpos : 0 < (t - a) / (b - t) := div_pos hta hbt
  have hq_lo : q_min ≤ (t - a) / (b - t) :=
    div_le_div₀ hta.le (by linarith [ht.1]) hbt (by linarith [ht_oo.1])
  have hq_hi : (t - a) / (b - t) ≤ q_max :=
    div_le_div₀ hba.le (by linarith [ht_oo.1]) hbv (by linarith [ht.2])
  have hpow_le : ‖(((t - a) / (b - t) : ℝ) : ℂ) ^ γ‖ ≤ P_max := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    rcases le_total 0 γ.re with hγ | hγ
    · exact (Real.rpow_le_rpow hpos.le hq_hi hγ).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hq_min hq_lo hγ).trans (le_max_left _ _)
  have hnorm_t : ‖exactSol2 a b γ t‖ ≤ M := by
    rw [exactSol2_def, norm_mul]
    exact mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
  have hd : HasDerivAt (exactSol2 a b γ)
      ((-2 * Complex.I * Complex.sin (Real.pi * γ)) *
        (γ * (((b - a : ℝ) : ℂ) / ((t - a : ℝ) * (b - t : ℝ))) *
          (((t - a) / (b - t) : ℝ) : ℂ) ^ γ)) t :=
    (hasDerivAt_exactSol2_pow' ht_oo γ).const_mul (-2 * Complex.I * Complex.sin (Real.pi * γ))
  refine ⟨hnorm_t, hd.differentiableAt, ?_⟩
  rw [hd.deriv, norm_mul (-2 * Complex.I * Complex.sin (Real.pi * γ)), norm_mul (γ * _),
    norm_mul γ]
  have hfrac_norm : ‖((b - a : ℝ) : ℂ) / ((t - a : ℝ) * (b - t : ℝ))‖ =
      (b - a) / ((t - a) * (b - t)) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hba.le, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg (mul_pos hta hbt).le]
  have hfrac_le : (b - a) / ((t - a) * (b - t)) ≤ (b - a) / ((u₀ - a) * (b - v₀)) :=
    div_le_div_of_nonneg_left hba.le (mul_pos hua hbv)
      (mul_le_mul (by linarith [ht.1]) (by linarith [ht.2]) hbv.le hta.le)
  rw [hfrac_norm]
  dsimp only [D]
  gcongr

private lemma abs_max_sub_max_le' (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
  rw [abs_le]; simp only [max_def]
  constructor <;> split_ifs <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_min_sub_min_le' (d u v : ℝ) : |min d u - min d v| ≤ |u - v| := by
  rw [abs_le]; simp only [min_def]
  constructor <;> split_ifs <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_min_sub_min_le_of_le' {a1 a2 b1 b2 d : ℝ}
    (h1 : |a1 - b1| ≤ d) (h2 : |a2 - b2| ≤ d) : |min a1 a2 - min b1 b2| ≤ d := by
  rw [abs_le] at h1 h2 ⊢; simp only [min_def]
  constructor <;> split_ifs <;> linarith

/-- Bridge identity between the $L^2$ operator `finiteHilbertOp a b` and the pointwise formula
`exactHilbertSol2 a b γ` for $-1/2 < \mathrm{Re}\,\gamma < 1/2$ ($\mathrm{Re}\,\gamma \ne 0$). -/
theorem finiteHilbertOp_exactSol2_ae_eq {a b : ℝ} (hab : a < b) {γ : ℂ}
    (h0 : -1 / 2 < γ.re) (h1 : γ.re < 1 / 2) (hne0 : γ.re ≠ 0) :
    let hu : MemLp (exactSol2 a b γ) 2 (volume.restrict (Ioo a b)) :=
      memLp_exactSol2_of_re_Ioo hab (by norm_num) (by norm_num)
        (by rw [ENNReal.toReal_ofNat]; exact h0) (by rw [ENNReal.toReal_ofNat]; exact h1)
    (finiteHilbertOp a b (hu.toLp (exactSol2 a b γ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      exactHilbertSol2 a b γ := by
  intro hu
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let uLp : L2Interval a b := hu.toLp (exactSol2 a b γ)
  have hu_l1 : IntegrableOn (exactSol2 a b γ) (Ioo a b) volume := hu.integrable one_le_two
  have hhil_int : IntegrableOn (exactHilbertSol2 a b γ) (Ioo a b) volume := by
    have hsin : Complex.sin (Real.pi * γ) ≠ 0 := by
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · have h := sin_pi_mul_ne_zero_of_re_Ioo (by simp; linarith) (by simp; linarith)
          (α := -γ)
        simpa [mul_neg, Complex.sin_neg] using h
      · exact sin_pi_mul_ne_zero_of_re_Ioo hpos (by linarith)
    have hcoeff : (-2 * Complex.I * Complex.sin (Real.pi * γ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsin
    set sc : ℂ := (2 * Complex.cos (Real.pi * γ)) / (-2 * Complex.I * Complex.sin (Real.pi * γ))
    have heq : EqOn (exactHilbertSol2 a b γ) (fun x ↦ sc * exactSol2 a b γ x - 2) (Ioo a b) := by
      intro x _
      dsimp only
      rw [exactHilbertSol2_def, exactSol2_def]
      dsimp only [sc]; field_simp [hcoeff]
    have hsub_int : IntegrableOn (fun x ↦ sc * exactSol2 a b γ x - (2 : ℂ)) (Ioo a b) volume :=
      (hu_l1.const_mul sc).sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    exact hsub_int.congr_fun (fun x hx ↦ (heq hx).symm) measurableSet_Ioo
  have hdiff_int : IntegrableOn
      (fun x : ℝ ↦ (finiteHilbertOp a b uLp : ℝ → ℂ) x - exactHilbertSol2 a b γ x)
      (Ioo a b) volume :=
    ((Lp.memLp (finiteHilbertOp a b uLp)).integrable one_le_two).sub hhil_int
  suffices hzero : (fun x : ℝ ↦ (finiteHilbertOp a b uLp : ℝ → ℂ) x - exactHilbertSol2 a b γ x)
      =ᵐ[volume.restrict (Ioo a b)] 0 by
    filter_upwards [hzero] with x hx; exact sub_eq_zero.mp hx
  refine ae_eq_zero_restrict_Ioo_of_integral_Ioo_eq_zero hab hdiff_int fun c d hac hcd hdb ↦ ?_
  have hsub_cd : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac.le hdb.le
  have hfin_int : IntegrableOn (finiteHilbertOp a b uLp : ℝ → ℂ) (Ioo a b) volume :=
    (Lp.memLp (finiteHilbertOp a b uLp)).integrable one_le_two
  rw [integral_sub (hfin_int.mono_set hsub_cd) (hhil_int.mono_set hsub_cd), sub_eq_zero]
  set δ₀ : ℝ := min (c - a) (b - d) / 4
  have hδ₀ : 0 < δ₀ := div_pos (lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)) (by norm_num)
  have hδ₀_ca : 4 * δ₀ ≤ c - a := by dsimp only [δ₀]; linarith [min_le_left (c - a) (b - d)]
  have hδ₀_bd : 4 * δ₀ ≤ b - d := by dsimp only [δ₀]; linarith [min_le_right (c - a) (b - d)]
  let δ : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 1)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_le : ∀ n : ℕ, δ n ≤ δ₀ := fun n ↦
    div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [δ, div_eq_mul_inv] using
      (tendsto_const_nhds (x := δ₀)).mul (tendsto_inv_atTop_zero.comp hlim)
  let φ : ℕ → ℝ → ℝ := fun n x ↦
    max 0 (min 1 (min ((x - (a + δ n)) / δ n) (((b - δ n) - x) / δ n)))
  let ρ : ℕ → ℝ → ℝ := fun n x ↦ max (a + δ n / 2) (min (b - δ n / 2) x)
  let ψ : ℕ → ℝ → ℂ := fun n x ↦ (φ n x : ℂ) * exactSol2 a b γ (ρ n x)
  have hφ_bounds : ∀ n x, 0 ≤ φ n x ∧ φ n x ≤ 1 := fun n x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφ_zero_out : ∀ n x, x ∉ Ioo (a + δ n) (b - δ n) → φ n x = 0 := fun n x hx ↦ by
    dsimp [φ]
    rw [max_eq_left]
    refine (min_le_right _ _).trans ?_
    rcases not_and_or.mp hx with hle | hge
    · refine (min_le_left _ _).trans ?_
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hle]) (hδ_pos n).le
    · refine (min_le_right _ _).trans ?_
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hge]) (hδ_pos n).le
  have hφ_one_in : ∀ n x, x ∈ Icc (a + 2 * δ n) (b - 2 * δ n) → φ n x = 1 := fun n x hx ↦ by
    have h1 : 1 ≤ (x - (a + δ n)) / δ n := (one_le_div (hδ_pos n)).mpr (by linarith [hx.1])
    have h2 : 1 ≤ ((b - δ n) - x) / δ n := (one_le_div (hδ_pos n)).mpr (by linarith [hx.2])
    dsimp [φ]
    rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
  have hρ_mem : ∀ n x, ρ n x ∈ Icc (a + δ n / 2) (b - δ n / 2) := fun n x ↦ by
    have huv : a + δ n / 2 ≤ b - δ n / 2 := by have := hδ_le n; linarith
    exact ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩
  have hρ_eq : ∀ n x, x ∈ Icc (a + δ n / 2) (b - δ n / 2) → ρ n x = x := fun n x hx ↦ by
    dsimp [ρ]; rw [min_eq_right hx.2, max_eq_right hx.1]
  have hψ_eq : ∀ n x, x ∈ Ioo a b → ψ n x = (φ n x : ℂ) * exactSol2 a b γ x := fun n x _ ↦ by
    by_cases hmem : x ∈ Ioo (a + δ n) (b - δ n)
    · dsimp [ψ]; rw [hρ_eq n x ⟨by linarith [hmem.1, hδ_pos n], by linarith [hmem.2, hδ_pos n]⟩]
    · simp [ψ, hφ_zero_out n x hmem]
  have hψ_holder : ∀ n : ℕ, ∃ K : ℝ≥0, HolderOnWith K 1 (ψ n) (Icc a b) := fun n ↦ by
    have hau : a < a + δ n / 2 := by linarith [hδ_pos n]
    have hvb : b - δ n / 2 < b := by linarith [hδ_pos n]
    have huv : a + δ n / 2 ≤ b - δ n / 2 := by have := hδ_le n; linarith
    obtain ⟨M_n, D_n, hM_n, hD_n, hbd⟩ := exactSol2_compact_bound_and_deriv hau huv hvb γ
    have hφ_lip : ∀ x y : ℝ, |φ n x - φ n y| ≤ (δ n)⁻¹ * |x - y| := fun x y ↦ by
      have h1 : |min ((x - (a + δ n)) / δ n) (((b - δ n) - x) / δ n) -
          min ((y - (a + δ n)) / δ n) (((b - δ n) - y) / δ n)| ≤ (δ n)⁻¹ * |x - y| := by
        have hL : |(x - (a + δ n)) / δ n - (y - (a + δ n)) / δ n| ≤ (δ n)⁻¹ * |x - y| := by
          rw [← sub_div, show x - (a + δ n) - (y - (a + δ n)) = x - y by ring, abs_div,
            abs_of_pos (hδ_pos n), div_eq_inv_mul]
        have hR : |((b - δ n) - x) / δ n - ((b - δ n) - y) / δ n| ≤ (δ n)⁻¹ * |x - y| := by
          rw [← sub_div, show b - δ n - x - (b - δ n - y) = -(x - y) by ring, abs_div,
            abs_neg, abs_of_pos (hδ_pos n), div_eq_inv_mul]
        exact abs_min_sub_min_le_of_le' hL hR
      exact (abs_max_sub_max_le' 0 _ _).trans ((abs_min_sub_min_le' 1 _ _).trans h1)
    have hρ_lip : ∀ x y : ℝ, |ρ n x - ρ n y| ≤ |x - y| := fun x y ↦
      (abs_max_sub_max_le' _ _ _).trans (abs_min_sub_min_le' _ _ _)
    have hex_lip : ∀ x y : ℝ, ‖exactSol2 a b γ (ρ n x) - exactSol2 a b γ (ρ n y)‖ ≤
        D_n * |x - y| := fun x y ↦ by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht ↦ (hbd t ht).2.1)
        (fun t ht ↦ (hbd t ht).2.2) (convex_Icc _ _) (hρ_mem n y) (hρ_mem n x)
      rw [Real.norm_eq_abs] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left (hρ_lip x y) hD_n)
    set K_r : ℝ := (δ n)⁻¹ * M_n + D_n
    have hK_r : 0 ≤ K_r := by positivity
    refine ⟨⟨K_r, hK_r⟩,
      LipschitzOnWith.holderOnWith (LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_)⟩
    rw [Complex.dist_eq, Real.dist_eq]
    have hsplit : ψ n x - ψ n y = ((φ n x - φ n y : ℝ) : ℂ) * exactSol2 a b γ (ρ n y) +
        (φ n x : ℂ) * (exactSol2 a b γ (ρ n x) - exactSol2 a b γ (ρ n y)) := by
      dsimp [ψ]; push_cast; ring
    rw [hsplit]
    calc ‖_ + _‖ ≤ ‖((φ n x - φ n y : ℝ) : ℂ)‖ * ‖exactSol2 a b γ (ρ n y)‖ +
            ‖(φ n x : ℂ)‖ * ‖exactSol2 a b γ (ρ n x) - exactSol2 a b γ (ρ n y)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ((δ n)⁻¹ * |x - y|) * M_n + 1 * (D_n * |x - y|) := by
          rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
            Real.norm_of_nonneg (hφ_bounds n x).1]
          exact add_le_add
            (mul_le_mul (hφ_lip x y) (hbd _ (hρ_mem n y)).1 (norm_nonneg _) (by positivity))
            (mul_le_mul (hφ_bounds n x).2 (hex_lip x y) (norm_nonneg _) zero_le_one)
      _ = K_r * |x - y| := by dsimp [K_r]; ring
  have hψ_mem : ∀ n : ℕ, MemLp (ψ n) 2 (volume.restrict (Ioo a b)) := fun n ↦ by
    obtain ⟨K, hK⟩ := hψ_holder n
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hK.continuousOn zero_lt_one)
    refine MemLp.of_bound
      (((hK.continuousOn zero_lt_one).mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo)
      C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hC x (Ioo_subset_Icc_self hx)
  let ψLp : ℕ → L2Interval a b := fun n ↦ (hψ_mem n).toLp (ψ n)
  let χ : L2Interval a b := indicatorConstLp 2 (s := Ioo c d) measurableSet_Ioo
    ((Measure.restrict_apply_le _ _).trans_lt measure_Ioo_lt_top).ne (1 : ℂ)
  have hχ_ae : (χ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] (Ioo c d).indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  let err : ℕ → ℝ → ℂ := fun n y ↦ ψ n y - exactSol2 a b γ y
  have herr_bd : ∀ n y, y ∈ Ioo a b → ‖err n y‖ ≤ ‖exactSol2 a b γ y‖ := fun n y hy ↦ by
    dsimp [err]
    rw [hψ_eq n y hy, show (φ n y : ℂ) * exactSol2 a b γ y - exactSol2 a b γ y =
      ((φ n y - 1 : ℝ) : ℂ) * exactSol2 a b γ y by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [(hφ_bounds n y).2]),
      neg_sub]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hφ_bounds n y).1])
  have hψ_tend_l2 : Tendsto ψLp atTop (𝓝 uLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun n : ℕ ↦ ∫ x in Ioo a b, ‖err n x‖ ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _x in Ioo a b, (0 : ℝ) by simp]
      have hu2_int : IntegrableOn (fun x : ℝ ↦ ‖exactSol2 a b γ x‖ ^ 2) (Ioo a b) volume :=
        (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_exactSol2 γ)).mp hu
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖exactSol2 a b γ x‖ ^ 2)
        (fun n ↦ (((hψ_mem n).aestronglyMeasurable.sub hu.aestronglyMeasurable).norm).pow 2)
        hu2_int (fun n ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (herr_bd n x hx) 2
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hmin_pos : 0 < min (x - a) (b - x) / 2 :=
          half_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
        have hev : ∀ᶠ n : ℕ in atTop, ‖err n x‖ ^ 2 = 0 := by
          filter_upwards [hδ_tend.eventually (gt_mem_nhds hmin_pos)] with n hn
          have h1 : a + 2 * δ n ≤ x := by
            have := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
            linarith
          have h2 : x ≤ b - 2 * δ n := by
            have := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
            linarith
          dsimp [err]
          rw [hψ_eq n x hx, hφ_one_in n x ⟨h1, h2⟩, Complex.ofReal_one, one_mul, sub_self,
            norm_zero, zero_pow two_ne_zero]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hnorm_sq : ∀ n : ℕ, ‖ψLp n - uLp‖ ^ 2 = ∫ x in Ioo a b, ‖err n x‖ ^ 2 := fun n ↦ by
      have hsq : ⟪ψLp n - uLp, ψLp n - uLp⟫_ℂ = ((‖ψLp n - uLp‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hsq2 : ⟪ψLp n - uLp, ψLp n - uLp⟫_ℂ =
          ((∫ x in Ioo a b, ‖err n x‖ ^ 2 : ℝ) : ℂ) := by
        rw [MeasureTheory.L2.inner_def]
        trans ∫ x in Ioo a b, ((‖err n x‖ ^ 2 : ℝ) : ℂ)
        · refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (ψLp n) uLp, (hψ_mem n).coeFn_toLp, hu.coeFn_toLp]
            with x h1 h2 h3
          rw [inner_self_eq_norm_sq_to_K, h1, Pi.sub_apply, h2, h3]
          norm_cast
        · exact integral_ofReal
      exact Complex.ofReal_injective (hsq.symm.trans hsq2)
    have hsqrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (∫ x in Ioo a b, ‖err n x‖ ^ 2))
        atTop (𝓝 0) := by
      have hcomp : Tendsto (fun n : ℕ ↦ Real.sqrt (∫ x in Ioo a b, ‖err n x‖ ^ 2))
          atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend).congr fun _ ↦ rfl
      simpa only [Real.sqrt_zero] using hcomp
    refine hsqrt_tend.congr fun n ↦ ?_
    rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]
  have hL_tend : Tendsto (fun n : ℕ ↦ ⟪χ, finiteHilbertOp a b (ψLp n)⟫_ℂ) atTop
      (𝓝 (∫ x in Ioo c d, (finiteHilbertOp a b uLp : ℝ → ℂ) x)) := by
    have htar : ⟪χ, finiteHilbertOp a b uLp⟫_ℂ =
        ∫ x in Ioo c d, (finiteHilbertOp a b uLp : ℝ → ℂ) x := by
      rw [MeasureTheory.L2.inner_def]
      have hind : (∫ x in Ioo a b, ⟪(χ : ℝ → ℂ) x, (finiteHilbertOp a b uLp : ℝ → ℂ) x⟫_ℂ) =
          ∫ x in Ioo a b, (Ioo c d).indicator (finiteHilbertOp a b uLp : ℝ → ℂ) x := by
        refine integral_congr_ae ?_
        filter_upwards [hχ_ae] with x hcx
        rw [RCLike.inner_apply', starRingEnd_apply, hcx]
        by_cases hmem : x ∈ Ioo c d <;> simp [hmem]
      rw [hind, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub_cd]
    rw [← htar]
    exact (continuous_inner.comp (continuous_const.prodMk (finiteHilbertOp a b).continuous)
      ).continuousAt.tendsto.comp hψ_tend_l2
  have hinner_n : ∀ n : ℕ, ⟪χ, finiteHilbertOp a b (ψLp n)⟫_ℂ =
      ∫ x in Ioo c d, finiteHilbertApply a b (ψ n) x := fun n ↦ by
    obtain ⟨K, hK⟩ := hψ_holder n
    have hbridge := finiteHilbertOp_ae_eq_finiteHilbertApply hab zero_lt_one le_rfl hK (hψ_mem n)
    rw [MeasureTheory.L2.inner_def]
    have hind : (∫ x in Ioo a b, ⟪(χ : ℝ → ℂ) x, (finiteHilbertOp a b (ψLp n) : ℝ → ℂ) x⟫_ℂ) =
        ∫ x in Ioo a b, (Ioo c d).indicator (finiteHilbertApply a b (ψ n)) x := by
      refine integral_congr_ae ?_
      filter_upwards [hχ_ae, hbridge] with x hcx hbx
      rw [RCLike.inner_apply', starRingEnd_apply, hcx, hbx]
      by_cases hmem : x ∈ Ioo c d <;> simp [hmem]
    rw [hind, setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub_cd]
  have herr_zero : ∀ n y, y ∈ Ioo (c - δ₀) (d + δ₀) → err n y = 0 := fun n y hy ↦ by
    have hy_ab : y ∈ Ioo a b := ⟨by linarith [hy.1, hδ₀_ca], by linarith [hy.2, hδ₀_bd]⟩
    have h1 : a + 2 * δ n ≤ y := by linarith [hy.1, hδ₀_ca, hδ_le n]
    have h2 : y ≤ b - 2 * δ n := by linarith [hy.2, hδ₀_bd, hδ_le n]
    dsimp [err]
    rw [hψ_eq n y hy_ab, hφ_one_in n y ⟨h1, h2⟩, Complex.ofReal_one, one_mul, sub_self]
  have hpv_ex : ∀ x ∈ Ioo a b,
      Tendsto (fun ε : ℝ ↦
        (∫ y in a..(x - ε), exactSol2 a b γ y / ((y : ℂ) - x)) +
          (∫ y in (x + ε)..b, exactSol2 a b γ y / ((y : ℂ) - x)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (Complex.I * Real.pi * exactHilbertSol2 a b γ x)) := by
    intro x hx
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · exact tendsto_cauchyPV_exactSol2_of_re_neg hx (by linarith) hneg
    · exact tendsto_cauchyPV_exactSol2_of_re_pos hx hpos (by linarith)
  have herr_pv : ∀ n x, x ∈ Ioo c d →
      ‖finiteHilbertApply a b (ψ n) x - exactHilbertSol2 a b γ x‖ ≤
        (Real.pi * δ₀)⁻¹ * ∫ y in Ioo a b, ‖err n y‖ := by
    intro n x hx
    have hx_ab : x ∈ Ioo a b := hsub_cd hx
    let g : ℝ → ℂ := fun y ↦
      if y ∈ Ioo (c - δ₀) (d + δ₀) then 0 else err n y / ((y : ℂ) - x)
    have hg_int : IntegrableOn g (Ioo a b) volume := by
      have hmeas_inv : AEStronglyMeasurable (fun y : ℝ ↦ ((y : ℂ) - x)⁻¹)
          (volume.restrict (Ioo a b)) :=
        (Complex.continuous_ofReal.measurable.sub measurable_const |>.inv).aestronglyMeasurable
      have hmeas_q : AEStronglyMeasurable (fun y : ℝ ↦ err n y / ((y : ℂ) - x))
          (volume.restrict (Ioo a b)) := by
        simp_rw [div_eq_mul_inv]
        exact ((hψ_mem n).aestronglyMeasurable.sub hu_l1.aestronglyMeasurable).mul hmeas_inv
      have hmeas_e : AEStronglyMeasurable g (volume.restrict (Ioo a b)) := by
        refine (hmeas_q.indicator
          (measurableSet_Ioo (a := c - δ₀) (b := d + δ₀)).compl).congr (.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Ioo (c - δ₀) (d + δ₀)
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]; dsimp [g]; split_ifs; rfl
        · rw [Set.indicator_of_mem (Set.mem_compl hy)]; dsimp [g]; split_ifs; rfl
      refine (hu_l1.norm.const_mul δ₀⁻¹).mono' hmeas_e ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      dsimp only [g]
      split_ifs with hyin
      · simp only [norm_zero]; positivity
      · have hge : δ₀ ≤ |y - x| := by
          rcases not_and_or.mp hyin with h1 | h2
          · exact le_trans (by linarith [not_lt.mp h1, hx.1]) (neg_le_abs _)
          · exact le_trans (by linarith [not_lt.mp h2, hx.2]) (le_abs_self _)
        have hnorm_yx : ‖(y : ℂ) - x‖ = |y - x| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [norm_div, hnorm_yx, div_eq_inv_mul]
        exact mul_le_mul (inv_anti₀ hδ₀ hge) (herr_bd n y hy) (norm_nonneg _) (by positivity)
    have hev_split : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
        (∫ y in a..(x - ε), ψ n y / ((y : ℂ) - x)) +
          (∫ y in (x + ε)..b, ψ n y / ((y : ℂ) - x)) =
        ((∫ y in a..(x - ε), exactSol2 a b γ y / ((y : ℂ) - x)) +
          (∫ y in (x + ε)..b, exactSol2 a b γ y / ((y : ℂ) - x))) +
          ∫ y in Ioo a b, g y := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
      have hxL : a < x - ε := by linarith [hx.1, hε.2, hδ₀_ca]
      have hxR : x + ε < b := by linarith [hx.2, hε.2, hδ₀_bd]
      obtain ⟨K, hK⟩ := hψ_holder n
      have hcψ : ContinuousOn (ψ n) (Icc a b) := hK.continuousOn zero_lt_one
      have hψL_ii : IntervalIntegrable (fun y ↦ ψ n y / ((y : ℂ) - x)) volume a (x - ε) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hxL.le]
        exact (hcψ.mono (Icc_subset_Icc_right (by linarith [hx.2, hε.1]))).div
          (Complex.continuous_ofReal.sub continuous_const).continuousOn
          fun y hy ↦ sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.2, hε.1]))
      have hψR_ii : IntervalIntegrable (fun y ↦ ψ n y / ((y : ℂ) - x)) volume (x + ε) b := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hxR.le]
        exact (hcψ.mono (Icc_subset_Icc_left (by linarith [hx.1, hε.1]))).div
          (Complex.continuous_ofReal.sub continuous_const).continuousOn
          fun y hy ↦ sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith [hy.1, hε.1]))
      obtain ⟨hexL_ii, hexR_ii⟩ :=
        intervalIntegrable_div_sub_of_integrableOn hu_l1 hx_ab hε.1
          (by linarith [hx.1, hε.2, hδ₀_ca]) (by linarith [hx.2, hε.2, hδ₀_bd])
      have hsubL : (∫ y in a..(x - ε), ψ n y / ((y : ℂ) - x)) -
          (∫ y in a..(x - ε), exactSol2 a b γ y / ((y : ℂ) - x)) =
          ∫ y in Ioo a (x - ε), g y := by
        rw [← intervalIntegral.integral_sub hψL_ii hexL_ii,
          intervalIntegral.integral_of_le hxL.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
        dsimp [err, g]
        split_ifs with hyin
        · have h0' := herr_zero n y hyin; dsimp [err] at h0'; rw [← sub_div, h0', zero_div]
        · ring
      have hsubR : (∫ y in (x + ε)..b, ψ n y / ((y : ℂ) - x)) -
          (∫ y in (x + ε)..b, exactSol2 a b γ y / ((y : ℂ) - x)) =
          ∫ y in Ioo (x + ε) b, g y := by
        rw [← intervalIntegral.integral_sub hψR_ii hexR_ii,
          intervalIntegral.integral_of_le hxR.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
        dsimp [err, g]
        split_ifs with hyin
        · have h0' := herr_zero n y hyin; dsimp [err] at h0'; rw [← sub_div, h0', zero_div]
        · ring
      have hsum_g : (∫ y in Ioo a (x - ε), g y) + (∫ y in Ioo (x + ε) b, g y) =
          ∫ y in Ioo a b, g y := by
        have hsub1 : Ioo a (x - ε) ⊆ Ioo a b := Ioo_subset_Ioo_right (by linarith [hx.2, hε.1])
        have hsub2 : Ioo (x + ε) b ⊆ Ioo a b := Ioo_subset_Ioo_left (by linarith [hx.1, hε.1])
        have hint1 : IntegrableOn g (Ioo a (x - ε)) volume := hg_int.mono_set hsub1
        have hint2 : IntegrableOn g (Ioo (x + ε) b) volume := hg_int.mono_set hsub2
        rw [show Ioo a (x - ε) = Ioo a b ∩ Ioo a (x - ε) from
            (inter_eq_self_of_subset_right hsub1).symm,
          ← setIntegral_indicator measurableSet_Ioo (s := Ioo a b) (t := Ioo a (x - ε)),
          show Ioo (x + ε) b = Ioo a b ∩ Ioo (x + ε) b from
            (inter_eq_self_of_subset_right hsub2).symm,
          ← setIntegral_indicator measurableSet_Ioo (s := Ioo a b) (t := Ioo (x + ε) b),
          ← integral_add (hint1.integrable_indicator measurableSet_Ioo |>.mono_measure
            Measure.restrict_le_self)
            (hint2.integrable_indicator measurableSet_Ioo |>.mono_measure
            Measure.restrict_le_self)]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        rcases lt_trichotomy y (x - ε) with hy1 | rfl | hy1
        · rw [indicator_of_mem (s := Ioo a (x - ε)) ⟨hy.1, hy1⟩,
            indicator_of_notMem (s := Ioo (x + ε) b) (fun h ↦ by linarith [h.1, hε.1]), add_zero]
        · have hmid : x - ε ∈ Ioo (c - δ₀) (d + δ₀) :=
            ⟨by linarith [hx.1, hε.2], by linarith [hx.2, hε.1, hδ₀]⟩
          have hg0 : g (x - ε) = 0 := by
            dsimp [g]; rw [ite_eq_left_iff]; exact fun h ↦ absurd hmid h
          rw [indicator_of_notMem (s := Ioo a (x - ε)) (fun h ↦ lt_irrefl _ h.2),
            indicator_of_notMem (s := Ioo (x + ε) b) (fun h ↦ by linarith [h.1, hε.1]),
            add_zero, hg0]
        · by_cases hy2 : x + ε < y
          · rw [indicator_of_notMem (s := Ioo a (x - ε)) (fun h ↦ by linarith [h.2]),
              indicator_of_mem (s := Ioo (x + ε) b) ⟨hy2, hy.2⟩, zero_add]
          · have hmid : y ∈ Ioo (c - δ₀) (d + δ₀) :=
              ⟨by linarith [hx.1, hε.2, hy1], by linarith [hx.2, hε.2, not_lt.mp hy2]⟩
            have hg0 : g y = 0 := by
              dsimp [g]; rw [ite_eq_left_iff]; exact fun h ↦ absurd hmid h
            rw [indicator_of_notMem (s := Ioo a (x - ε)) (fun h ↦ by linarith [h.2]),
              indicator_of_notMem (s := Ioo (x + ε) b) (fun h ↦ hy2 h.1), add_zero, hg0]
      linear_combination hsubL + hsubR + hsum_g
    have hpv_ψ := (hpv_ex x hx_ab).add (tendsto_const_nhds (x := ∫ y in Ioo a b, g y))
    have hpv_ψ' : cauchyPV a b (ψ n) x =
        Complex.I * Real.pi * exactHilbertSol2 a b γ x + ∫ y in Ioo a b, g y :=
      (hpv_ψ.congr' (hev_split.mono fun _ h ↦ h.symm)).limUnder_eq
    have hdiff_eq : finiteHilbertApply a b (ψ n) x - exactHilbertSol2 a b γ x =
        (1 / (Complex.I * Real.pi)) * ∫ y in Ioo a b, g y := by
      rw [finiteHilbertApply_def, hpv_ψ']
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [Complex.I_ne_zero, hpi]
      ring
    rw [hdiff_eq, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_mul, one_div]
    have herr_int : IntegrableOn (fun y ↦ ‖err n y‖) (Ioo a b) volume := by
      refine hu_l1.norm.mono'
        (((hψ_mem n).aestronglyMeasurable.sub hu_l1.aestronglyMeasurable).norm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact herr_bd n y hy
    have hcalc : ‖∫ y in Ioo a b, g y‖ ≤ δ₀⁻¹ * ∫ y in Ioo a b, ‖err n y‖ := by
      calc ‖∫ y in Ioo a b, g y‖ ≤ ∫ y in Ioo a b, ‖g y‖ := norm_integral_le_integral_norm g
        _ ≤ ∫ y in Ioo a b, δ₀⁻¹ * ‖err n y‖ := by
            refine setIntegral_mono_on hg_int.norm (herr_int.const_mul δ₀⁻¹)
              measurableSet_Ioo fun y _ ↦ ?_
            dsimp only [g]
            split_ifs with hyin
            · rw [norm_zero]; exact mul_nonneg (inv_nonneg.mpr hδ₀.le) (norm_nonneg _)
            · have hge : δ₀ ≤ |y - x| := by
                rcases not_and_or.mp hyin with h1 | h2
                · exact le_trans (by linarith [not_lt.mp h1, hx.1]) (neg_le_abs _)
                · exact le_trans (by linarith [not_lt.mp h2, hx.2]) (le_abs_self _)
              have hnorm_yx : ‖(y : ℂ) - x‖ = |y - x| := by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              rw [norm_div, hnorm_yx, div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ₀ hge) (norm_nonneg _)
        _ = δ₀⁻¹ * ∫ y in Ioo a b, ‖err n y‖ := integral_const_mul _ _
    calc Real.pi⁻¹ * ‖∫ y in Ioo a b, g y‖
        ≤ Real.pi⁻¹ * (δ₀⁻¹ * ∫ y in Ioo a b, ‖err n y‖) :=
          mul_le_mul_of_nonneg_left hcalc (inv_nonneg.mpr Real.pi_pos.le)
      _ = (Real.pi * δ₀)⁻¹ * ∫ y in Ioo a b, ‖err n y‖ := by
          rw [mul_inv_rev, mul_comm δ₀⁻¹ Real.pi⁻¹, mul_assoc]
  have herr_l1_tend : Tendsto (fun n : ℕ ↦ ∫ y in Ioo a b, ‖err n y‖) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _y in Ioo a b, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖exactSol2 a b γ y‖)
      (fun n ↦ ((hψ_mem n).aestronglyMeasurable.sub hu_l1.aestronglyMeasurable).norm)
      hu_l1.norm (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact herr_bd n y hy
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hmin_pos : 0 < min (y - a) (b - y) / 2 :=
        half_pos (lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
      have hev : ∀ᶠ n : ℕ in atTop, ‖err n y‖ = 0 := by
        filter_upwards [hδ_tend.eventually (gt_mem_nhds hmin_pos)] with n hn
        have h1 : a + 2 * δ n ≤ y := by
          have := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
          linarith
        have h2 : y ≤ b - 2 * δ n := by
          have := lt_of_lt_of_le hn (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
          linarith
        dsimp [err]
        rw [hψ_eq n y hy, hφ_one_in n y ⟨h1, h2⟩, Complex.ofReal_one, one_mul, sub_self, norm_zero]
      exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)
  have hR_tend : Tendsto (fun n : ℕ ↦ ⟪χ, finiteHilbertOp a b (ψLp n)⟫_ℂ) atTop
      (𝓝 (∫ x in Ioo c d, exactHilbertSol2 a b γ x)) := by
    simp_rw [hinner_n]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_cd_tend : Tendsto (fun n : ℕ ↦
        (Real.pi * δ₀)⁻¹ * (∫ y in Ioo a b, ‖err n y‖) * (d - c)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul herr_l1_tend).mul tendsto_const_nhds)
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hdiff_cd_tend
    obtain ⟨K, hK⟩ := hψ_holder n
    have hbridge := finiteHilbertOp_ae_eq_finiteHilbertApply hab zero_lt_one le_rfl hK (hψ_mem n)
    have hpsi_int : IntegrableOn (finiteHilbertApply a b (ψ n)) (Ioo c d) volume := by
      have h_ab : IntegrableOn (finiteHilbertOp a b (ψLp n) : ℝ → ℂ) (Ioo a b) volume :=
        (Lp.memLp (finiteHilbertOp a b (ψLp n))).integrable one_le_two
      refine (h_ab.mono_set hsub_cd).congr ?_
      exact ae_mono (Measure.restrict_mono hsub_cd le_rfl) hbridge
    rw [← integral_sub hpsi_int (hhil_int.mono_set hsub_cd)]
    have hbd_cd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (f := fun x ↦ finiteHilbertApply a b (ψ n) x - exactHilbertSol2 a b γ x)
      (s := Ioo c d) (C := (Real.pi * δ₀)⁻¹ * ∫ y in Ioo a b, ‖err n y‖)
      (measure_Ioo_lt_top (μ := volume)) (fun x hx ↦ herr_pv n x hx)
    rwa [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hcd).le] at hbd_cd
  exact tendsto_nhds_unique hL_tend hR_tend


end Papers.arxiv_2303_13693
