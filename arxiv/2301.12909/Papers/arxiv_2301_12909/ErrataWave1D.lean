module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sana, Bankim C. Mandal,
   "Dirichlet-Neumann Waveform Relaxation Algorithm for Time Fractional Diffusion Equation in
   Heterogeneous Media", arXiv:2301.12909, https://arxiv.org/abs/2301.12909. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.StretchedExpLaplace
public import PaperLib.Analysis.SpecialFunctions.HyperbolicRatioKernels
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSubordination
public import Papers.arxiv_2301_12909.Convergence1DWave
public import Papers.arxiv_2301_12909.Errata

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for `lemma_1` and 1D Diffusion-Wave Convergence

Formalizes concrete counterexamples on canonical `SymParams` and `realLaplace` carriers for
mathematical statement discrepancies 3--4 in `arXiv:2301.12909v1`, proved under standard Lean
axioms (`erratum1`--`erratum2` live in `Errata`; `erratum5` lives in `ErrataSub2D`).

## Main declarations

* `erratum3_lemma1_counterexamples`: refutes `l = min_i l_i` across `lemma_1` (i)--(v), the
  omission of `3 ≤ n` in `(iii)` and `(iv)`, and the printed `2 * Λ` rate in `lemma_1 (ii)` via
  a steepest-descent lower bound on `stableSubDensity (3 / 2) 100`.
* `erratum4_wave_convergence_counterexamples`: refutes `h = min_j h_j / 2`, the `-2 * B` rate in
  `\bar{d}_{i,i-1}`, and the printed `2 * (m - i + 1) * h` exponent numerator in `d_{i,m+1}` on
  genuine 5-subdomain `SymParams 2` configurations.

## Source correspondence

* `Proof_DNWR.tex`:
  - `Proof_DNWR.tex:256-297`: `erratum3_lemma1_counterexamples`.
  - `Proof_DNWR.tex:399,403,448,454,461`: `erratum4_wave_convergence_counterexamples`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2301_12909

/-! ### Shared Analytic and Trigonometric Helpers -/

private lemma gamma_le_one_of_mem_Icc {x : ℝ} (hx₁ : 1 ≤ x) (hx₂ : x ≤ 2) :
    Real.Gamma x ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (by linarith : 0 ≤ 2 - x) (by linarith : 0 ≤ x - 1)
    (by ring)
  have h2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_mul]
  rw [Real.Gamma_one, h2] at hconv
  simpa only [smul_eq_mul, show (2 - x) * 1 + (x - 1) * 2 = x by ring,
    show (2 - x) * 1 + (x - 1) * 1 = 1 by ring] using hconv

private lemma pow_two_le_exp_nat (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ zero_le_two h2 n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

private lemma fracLambda_three_quarters : fracLambda (3 / 4) = 27 / 256 := by
  rw [fracLambda_def, show (3 / 4 : ℝ) / (1 - 3 / 4) = 3 by norm_num]; norm_num

private lemma fracLambda_three_quarters_rpow_ge :
    (1 / 2 : ℝ) ≤ (fracLambda (3 / 4)) ^ (1 - (3 / 4 : ℝ)) := by
  rw [fracLambda_three_quarters, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]
  have h12 : (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) 4, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact h12 ▸ Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)

private lemma apply_nonneg_of_deriv_Ici {g g' : ℝ → ℝ}
    (hc : ContinuousOn g (Ici 0)) (hd : ∀ x, 0 < x → HasDerivAt g (g' x) x)
    (hnn : ∀ x, 0 < x → 0 ≤ g' x) (hg0 : g 0 = 0) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ g u := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0) hc
    (fun x hx ↦ by rw [interior_Ici] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd x hx).deriv]; exact hnn x hx)
  linarith [hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu]

private lemma apply_nonneg_of_deriv_Icc {g g' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hc : ContinuousOn g (Icc 0 b)) (hd : ∀ x ∈ Ioo 0 b, HasDerivAt g (g' x) x)
    (hnn : ∀ x ∈ Ioo 0 b, 0 ≤ g' x) (hg0 : g 0 = 0) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ b) :
    0 ≤ g u := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hc
    (fun x hx ↦ by rw [interior_Icc] at hx; exact (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd x hx).deriv]; exact hnn x hx)
  linarith [hm ⟨le_rfl, hb⟩ ⟨hu₀, hu₁⟩ hu₀]

private lemma rpow_neg_one_eighth_ge_one_sub {t : ℝ} (ht : 0 ≤ t) :
    1 - t / 8 ≤ (1 + t) ^ (-(1 / 8 : ℝ)) := by
  have h0 : 0 ≤ (1 + t) ^ (-(1 / 8 : ℝ)) - (1 - t / 8) := by
    refine apply_nonneg_of_deriv_Ici
      (g' := fun x ↦ -(1 / 8 : ℝ) * (1 + x) ^ (-(1 / 8 : ℝ) - 1) + 1 / 8)
      (((continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦
        Or.inl (by dsimp; linarith [mem_Ici.mp hx])).sub
        (continuousOn_const.sub (continuousOn_id.div_const 8)))
      (fun x hx ↦ (((((hasDerivAt_id' x).const_add 1).rpow_const (p := -(1 / 8 : ℝ))
          (Or.inl (by linarith))).sub
        (((hasDerivAt_id' x).div_const 8).const_sub (1 : ℝ))).congr_deriv (by norm_num)))
      (fun x hx ↦ ?_) (by simp) ht
    linarith [Real.rpow_le_one_of_one_le_of_nonpos (by linarith : (1 : ℝ) ≤ 1 + x)
      (by norm_num : -(1 / 8 : ℝ) - 1 ≤ 0)]
  linarith

private lemma arctan_ge_nine_tenths_of_le {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1 / 200) :
    (9 / 10 : ℝ) * u ≤ Real.arctan u := by
  have h0 : 0 ≤ Real.arctan u - (9 / 10 : ℝ) * u := by
    refine apply_nonneg_of_deriv_Icc (b := 1 / 200) (by norm_num)
      (g' := fun x ↦ (1 + x ^ 2)⁻¹ - 9 / 10)
      (Real.continuous_arctan.sub (continuous_const.mul continuous_id)).continuousOn
      (fun x _ ↦ (Real.hasDerivAt_arctan' x).sub
        (((hasDerivAt_id' x).const_mul (9 / 10 : ℝ)).congr_deriv (mul_one _)))
      (fun x hx ↦ ?_) (by simp) hu₀ hu₁
    have hx2 : 1 + x ^ 2 ≤ 10 / 9 := by nlinarith [hx.1, hx.2]
    have hinv : (9 / 10 : ℝ) ≤ (1 + x ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith
    linarith
  linarith

private lemma summable_abs_ssd_geom {α l₁ l₂ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (σ τ : ℝ) (hσ : |σ| ≤ 1) :
    Summable fun n : ℕ ↦ σ ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) τ := by
  have hcos : 0 < Real.cos (Real.pi * (2 * α / 2) / 2) := by
    rw [show Real.pi * (2 * α / 2) / 2 = α * π / 2 by ring]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let C₀ : ℝ := Real.Gamma ((2 * α) / 2)⁻¹ /
    (Real.pi * (2 * α / 2) * (Real.cos (Real.pi * (2 * α / 2) / 2)) ^ (1 / α))
  let C : ℝ := C₀ * l₂ ^ (-1 / α)
  let u : ℕ → ℝ := fun n ↦ if n = 0 then C₀ * l₁ ^ (-1 / α) else C * ((n : ℝ) ^ (1 / α))⁻¹
  have hu_sum : Summable u := (summable_nat_add_iff 1).mp ((summable_nat_add_iff 1).mpr
    ((Real.summable_nat_rpow_inv.mpr (one_lt_one_div hα₀ hα₁)).mul_left C) |>.congr
      fun _ ↦ by simp [u])
  refine hu_sum.of_norm_bounded fun n ↦ ?_
  have hln : 0 < l₁ + (n : ℝ) * l₂ := by positivity
  have hsd := stableSubDensity_le (by linarith) (by linarith : 2 * α < 2) hln τ
  rw [stableSubScale_of_pos (by linarith) (by linarith : 2 * α < 2) hln,
    show (2 : ℝ) / (2 * α) = 1 / α by field_simp [hα₀.ne'], Real.mul_rpow hln.le hcos.le] at hsd
  have hsd_le : stableSubDensity (2 * α) (l₁ + n * l₂) τ ≤ C₀ * (l₁ + n * l₂) ^ (-1 / α) := by
    refine hsd.trans_eq ?_; dsimp only [C₀]
    rw [show (-1 / α : ℝ) = -(1 / α) by ring, Real.rpow_neg hln.le]; field_simp
  have hnorm : ‖σ ^ n * stableSubDensity (2 * α) (l₁ + n * l₂) τ‖ ≤
      stableSubDensity (2 * α) (l₁ + n * l₂) τ := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (stableSubDensity_nonneg _ _ _)]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg _ _ _) (pow_le_one₀ (abs_nonneg _) hσ)
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [u] using hnorm.trans hsd_le
  · have hn_pos : (0 : ℝ) < (n : ℝ) * l₂ := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hl₂
    have hpow_le := Real.rpow_le_rpow_of_nonpos hn_pos (show (n : ℝ) * l₂ ≤ l₁ + n * l₂ by linarith)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hα₀.le : -1 / α ≤ 0)
    have hpow_eq : ((n : ℝ) * l₂) ^ (-1 / α) = l₂ ^ (-1 / α) * ((n : ℝ) ^ (1 / α))⁻¹ := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) hl₂.le, show -1 / α = -(1 / α) by ring,
        Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hl₂.le, mul_comm]
    have hC₀_nn : 0 ≤ C₀ := by
      have := Real.Gamma_pos_of_pos (inv_pos.mpr (by linarith : 0 < 2 * α / 2))
      dsimp only [C₀]; positivity
    simpa [u, hn, C, hpow_eq, mul_assoc] using
      (hnorm.trans hsd_le).trans (mul_le_mul_of_nonneg_left hpow_le hC₀_nn)

private lemma integrableOn_exp_neg_mul_Ioc {f : ℝ → ℝ} {T : ℝ}
    (hf : IntegrableOn f (Ioc 0 T) volume) :
    IntegrableOn (fun τ ↦ Real.exp (-τ) * f τ) (Ioc 0 T) volume := by
  refine hf.norm.mono'
    ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hτ.1]))

/-! ### Steepest-Descent Lower Bound on `stableSubDensity (3 / 2) 100` -/

private lemma one_add_mul_I_cpow (p u : ℝ) :
    ((1 : ℂ) + (u : ℂ) * I) ^ (p : ℂ) =
      (((1 + u ^ 2) ^ (p / 2) : ℝ) : ℂ) *
        ((Real.cos (p * Real.arctan u) : ℂ) + (Real.sin (p * Real.arctan u) : ℂ) * I) := by
  let z : ℂ := (1 : ℂ) + (u : ℂ) * I
  have hz_re : 0 < z.re := by simp [z]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have hnorm : ‖z‖ = Real.sqrt (1 + u ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
  have harg : z.arg = Real.arctan u := (Real.arctan_eq_of_tan_eq (by simp [z, Complex.tan_arg])
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re)))).symm
  have hlog : Complex.log z = ((1 / 2 * Real.log (1 + u ^ 2) : ℝ) : ℂ) +
      ((Real.arctan u : ℝ) : ℂ) * I := by
    rw [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im, hnorm,
      Real.sqrt_eq_rpow, Real.log_rpow (by positivity), harg]
  rw [Complex.cpow_def_of_ne_zero hz0, hlog, add_mul, Complex.exp_add,
    show ((1 / 2 * Real.log (1 + u ^ 2) : ℝ) : ℂ) * (p : ℂ) =
      ((Real.log (1 + u ^ 2) * (p / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (by positivity : 0 < 1 + u ^ 2),
    show (((Real.arctan u : ℝ) : ℂ) * I) * (p : ℂ) =
      ((p * Real.arctan u : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma posReal_mul_one_add_mul_I_cpow {a p u : ℝ} (ha : 0 < a) :
    ((a : ℂ) + ((a * u : ℝ) : ℂ) * I) ^ (p : ℂ) =
      ((a ^ p : ℝ) : ℂ) * ((1 : ℂ) + (u : ℂ) * I) ^ (p : ℂ) := by
  let z : ℂ := (1 : ℂ) + (u : ℂ) * I
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hz_re : 0 < z.re := by simp [z]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have hp := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re))
  have hsum : (a : ℂ).arg + z.arg ∈ Ioc (-π) π := by
    rw [Complex.arg_ofReal_of_nonneg ha.le, zero_add]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [show (a : ℂ) + ((a * u : ℝ) : ℂ) * I = (a : ℂ) * z by dsimp only [z]; push_cast; ring,
    Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hz0), Complex.log_mul ha_ne hz0 hsum,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero ha_ne,
    ← Complex.cpow_def_of_ne_zero hz0, ← Complex.ofReal_cpow ha.le]

private def sdPhaseP (u : ℝ) : ℝ :=
  (1 + u ^ 2) ^ (3 / 8 : ℝ) * Real.cos ((3 / 4 : ℝ) * Real.arctan u)

private def sdPhaseQ (u : ℝ) : ℝ :=
  (1 + u ^ 2) ^ (3 / 8 : ℝ) * Real.sin ((3 / 4 : ℝ) * Real.arctan u)

private lemma sdPhaseP_eq_re (u : ℝ) :
    (((1 : ℂ) + (u : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ)).re = sdPhaseP u := by
  rw [one_add_mul_I_cpow (3 / 4) u, show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num]
  simp only [sdPhaseP, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma sdPhaseQ_eq_im (u : ℝ) :
    (((1 : ℂ) + (u : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ)).im = sdPhaseQ u := by
  rw [one_add_mul_I_cpow (3 / 4) u, show (3 / 4 : ℝ) / 2 = 3 / 8 by norm_num]
  simp only [sdPhaseQ, Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma sdPhaseP_neg (u : ℝ) : sdPhaseP (-u) = sdPhaseP u := by
  simp [sdPhaseP, Real.arctan_neg, Real.cos_neg]

private lemma sdPhaseQ_neg (u : ℝ) : sdPhaseQ (-u) = -sdPhaseQ u := by
  simp [sdPhaseQ, Real.arctan_neg, Real.sin_neg]

private lemma hasDerivAt_sdPhasePQ (u : ℝ) :
    HasDerivAt sdPhaseP
      ((3 / 4 : ℝ) * (1 + u ^ 2) ^ (-(1 / 8 : ℝ)) * Real.sin ((1 / 4 : ℝ) * Real.arctan u)) u ∧
    HasDerivAt sdPhaseQ
      ((3 / 4 : ℝ) * (1 + u ^ 2) ^ (-(1 / 8 : ℝ)) * Real.cos ((1 / 4 : ℝ) * Real.arctan u)) u := by
  have hv_pos : 0 < 1 + u ^ 2 := by positivity
  have hrpow : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ (3 / 8 : ℝ))
      ((3 / 8 : ℝ) * (1 + u ^ 2) ^ ((3 / 8 : ℝ) - 1) * (2 * u)) u :=
    (((hasDerivAt_pow 2 u).const_add 1).rpow_const (p := (3 / 8 : ℝ))
      (Or.inl hv_pos.ne')).congr_deriv (by simp [Nat.cast_ofNat]; norm_num; ring)
  have harc : HasDerivAt (fun x : ℝ ↦ (3 / 4 : ℝ) * Real.arctan x)
      ((3 / 4 : ℝ) * (1 + u ^ 2)⁻¹) u :=
    (Real.hasDerivAt_arctan' u).const_mul (3 / 4 : ℝ)
  have hS_ne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hpow_a : (1 + u ^ 2) ^ ((3 / 8 : ℝ) - 1) =
      (1 + u ^ 2) ^ (-(1 / 8 : ℝ)) * (Real.sqrt (1 + u ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hv_pos.le, ← Real.rpow_add hv_pos]
    congr 1; norm_num
  have hpow_c : (1 + u ^ 2) ^ (3 / 8 : ℝ) =
      (1 + u ^ 2) ^ (-(1 / 8 : ℝ)) * Real.sqrt (1 + u ^ 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv_pos]; congr 1; norm_num
  have hinv : (1 + u ^ 2)⁻¹ = (Real.sqrt (1 + u ^ 2))⁻¹ * (Real.sqrt (1 + u ^ 2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hv_pos.le]
  have hang : (1 / 4 : ℝ) * Real.arctan u = Real.arctan u - (3 / 4 : ℝ) * Real.arctan u := by ring
  refine ⟨(hrpow.mul harc.cos).congr_deriv ?_, (hrpow.mul harc.sin).congr_deriv ?_⟩
  · rw [hpow_a, hpow_c, hinv, hang, Real.sin_sub, Real.sin_arctan u, Real.cos_arctan u]
    field_simp [hS_ne]; ring
  · rw [hpow_a, hpow_c, hinv, hang, Real.cos_sub, Real.sin_arctan u, Real.cos_arctan u]
    field_simp [hS_ne]; ring

private lemma sdPhaseP_mono : MonotoneOn sdPhaseP (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sdPhasePQ x).1.continuousAt).continuousOn
    (fun x _ ↦ (hasDerivAt_sdPhasePQ x).1.differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := interior_subset hx
  rw [(hasDerivAt_sdPhasePQ x).1.deriv]
  refine mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr hx0))
      ((mul_le_of_le_one_left (Real.arctan_nonneg.mpr hx0) (by norm_num)).trans
        ((Real.arctan_lt_pi_div_two x).le.trans (by linarith [Real.pi_pos]))))

private lemma sdPhaseP_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ sdPhaseP u - 1 ∧ sdPhaseP u - 1 ≤ (3 / 32 : ℝ) * u ^ 2 := by
  have hP0 : sdPhaseP 0 = 1 := by simp [sdPhaseP]
  have hP_cont : Continuous sdPhaseP :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sdPhasePQ x).1.continuousAt
  refine ⟨by linarith [sdPhaseP_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu, hP0], ?_⟩
  have hle : 0 ≤ (3 / 32 : ℝ) * u ^ 2 - (sdPhaseP u - 1) := by
    refine apply_nonneg_of_deriv_Ici
      (g' := fun x ↦ (3 / 16 : ℝ) * x -
        (3 / 4 : ℝ) * (1 + x ^ 2) ^ (-(1 / 8 : ℝ)) * Real.sin ((1 / 4 : ℝ) * Real.arctan x))
      ((continuous_const.mul (continuous_pow 2)).sub (hP_cont.sub continuous_const)).continuousOn
      (fun x _ ↦ (((hasDerivAt_pow 2 x).const_mul (3 / 32 : ℝ)).sub
        ((hasDerivAt_sdPhasePQ x).1.sub_const 1)).congr_deriv (by simp [Nat.cast_ofNat]; ring))
      (fun x hx ↦ ?_) (by simp [sdPhaseP]) hu
    have hsin_le : Real.sin ((1 / 4 : ℝ) * Real.arctan x) ≤ (1 / 4 : ℝ) * x :=
      (Real.sin_le (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr hx.le))).trans
        (mul_le_mul_of_nonneg_left (Real.arctan_le_self hx.le) (by norm_num))
    have hsin_nn : 0 ≤ Real.sin ((1 / 4 : ℝ) * Real.arctan x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr hx.le))
        ((mul_le_of_le_one_left (Real.arctan_nonneg.mpr hx.le) (by norm_num)).trans
          ((Real.arctan_lt_pi_div_two x).le.trans (by linarith [Real.pi_pos])))
    linarith [mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith : 1 ≤ 1 + x ^ 2)
      (by norm_num : -(1 / 8 : ℝ) ≤ 0)) hsin_le hsin_nn zero_le_one]
  linarith

private lemma sdPhaseP_one_div_200_ge : (1 / 1280000 : ℝ) ≤ sdPhaseP (1 / 200) - 1 := by
  have hP_cont : Continuous sdPhaseP :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sdPhasePQ x).1.continuousAt
  have h0 : 0 ≤ (sdPhaseP (1 / 200) - 1) - (1 / 32 : ℝ) * (1 / 200 : ℝ) ^ 2 := by
    refine apply_nonneg_of_deriv_Icc (b := 1 / 200) (by norm_num)
      (g' := fun x ↦ (3 / 4 : ℝ) * (1 + x ^ 2) ^ (-(1 / 8 : ℝ)) *
        Real.sin ((1 / 4 : ℝ) * Real.arctan x) - (1 / 16 : ℝ) * x)
      (((hP_cont.sub continuous_const).sub
        (continuous_const.mul (continuous_pow 2))).continuousOn)
      (fun x _ ↦ (((hasDerivAt_sdPhasePQ x).1.sub_const 1).sub
        ((hasDerivAt_pow 2 x).const_mul (1 / 32 : ℝ))).congr_deriv (by simp [Nat.cast_ofNat]; ring))
      (fun x hx ↦ ?_) (by simp [sdPhaseP]) (by norm_num) le_rfl
    have h1x : 1 + x ^ 2 ≤ (10 / 9 : ℝ) ^ 8 := by
      have : 1 + x ^ 2 ≤ 2 := by nlinarith [hx.1, hx.2]
      linarith [show (2 : ℝ) ≤ (10 / 9 : ℝ) ^ 8 by norm_num]
    have hpow_ge : (9 / 10 : ℝ) ≤ (1 + x ^ 2) ^ (-(1 / 8 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) h1x (by norm_num : -(1 / 8 : ℝ) ≤ 0)
      rw [← Real.rpow_natCast (10 / 9 : ℝ) 8, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num),
        show (8 : ℝ) * -(1 / 8 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_div] at h1
      exact h1
    have hsin_ge : (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ((9 / 10 : ℝ) * x)) ≤
        Real.sin ((1 / 4 : ℝ) * Real.arctan x) := by
      have h2pi : (1 / 2 : ℝ) ≤ 2 / π := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
      refine (mul_le_mul h2pi
        (mul_le_mul_of_nonneg_left (arctan_ge_nine_tenths_of_le hx.1.le hx.2.le) (by norm_num))
        (by nlinarith [hx.1]) (by positivity)).trans (Real.mul_le_sin
          (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr hx.1.le))
          ((mul_le_of_le_one_left (Real.arctan_nonneg.mpr hx.1.le) (by norm_num)).trans
            (Real.arctan_lt_pi_div_two x).le))
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge (by norm_num : (0 : ℝ) ≤ 3 / 4))
      hsin_ge (by nlinarith [hx.1])
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (Real.rpow_nonneg (by positivity : 0 ≤ 1 + x ^ 2) (-(1 / 8 : ℝ))))
    linarith [hx.1, hprod]
  linarith

private lemma sdPhaseP_ge_of_sixteen_le {u : ℝ} (hu : 16 ≤ u) :
    (1 / 8 : ℝ) * u ^ (3 / 4 : ℝ) ≤ sdPhaseP u - 1 := by
  have hu0 : 0 ≤ u := by linarith
  have harc_ge : π / 4 ≤ Real.arctan u := Real.arctan_one ▸ Real.arctan_mono (by linarith)
  have harc_lt : Real.arctan u < π / 2 := Real.arctan_lt_pi_div_two u
  have hcos_ge : (1 / 4 : ℝ) ≤ Real.cos ((3 / 4 : ℝ) * Real.arctan u) := by
    have hcos_anti : Real.cos (3 * π / 8) ≤ Real.cos ((3 / 4 : ℝ) * Real.arctan u) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith)
    rw [show (3 * π / 8 : ℝ) = π / 2 - π / 8 by ring, Real.cos_pi_div_two_sub] at hcos_anti
    have h1 := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ π / 8) (by linarith [Real.pi_pos])
    have h2 : (2 / π) * (π / 8) = 1 / 4 := by field_simp [Real.pi_ne_zero]; norm_num
    linarith
  have hpow_ge : u ^ (3 / 4 : ℝ) ≤ (1 + u ^ 2) ^ (3 / 8 : ℝ) := by
    have hsq : u ^ (3 / 4 : ℝ) = (u ^ 2) ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_natCast u 2, Nat.cast_ofNat, ← Real.rpow_mul hu0]; norm_num
    exact hsq ▸ Real.rpow_le_rpow (sq_nonneg u) (by linarith) (by norm_num)
  have hPu : (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) ≤ sdPhaseP u := by
    dsimp only [sdPhaseP]
    exact (by ring : (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) = u ^ (3 / 4 : ℝ) * (1 / 4 : ℝ)) ▸
      mul_le_mul hpow_ge hcos_ge (by norm_num) (Real.rpow_nonneg (by positivity) _)
  have hu34 : (8 : ℝ) ≤ u ^ (3 / 4 : ℝ) := by
    have h8 : (8 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (2 : ℝ) 4, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h8 ▸ Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  linarith

private lemma sdPhaseR_bounds {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    0 ≤ u - (4 / 3 : ℝ) * sdPhaseQ u ∧ u - (4 / 3 : ℝ) * sdPhaseQ u ≤ (5 / 96 : ℝ) * u ^ 3 := by
  let R : ℝ → ℝ := fun x ↦ x - (4 / 3 : ℝ) * sdPhaseQ x
  have hQ_cont : Continuous sdPhaseQ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sdPhasePQ x).2.continuousAt
  have hR_deriv : ∀ x : ℝ, HasDerivAt R
      (1 - (1 + x ^ 2) ^ (-(1 / 8 : ℝ)) * Real.cos ((1 / 4 : ℝ) * Real.arctan x)) x := fun x ↦
    ((hasDerivAt_id' x).sub ((hasDerivAt_sdPhasePQ x).2.const_mul (4 / 3 : ℝ))).congr_deriv
      (by ring)
  have hge : 0 ≤ R u := by
    refine apply_nonneg_of_deriv_Icc zero_le_one
      (continuous_id.sub (continuous_const.mul hQ_cont)).continuousOn
      (fun x _ ↦ hR_deriv x) (fun x _ ↦ ?_) (by simp [sdPhaseQ]) hu₀ hu₁
    have hpow_le : (1 + x ^ 2) ^ (-(1 / 8 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
    rcases le_or_gt 0 (Real.cos ((1 / 4 : ℝ) * Real.arctan x)) with hc | hc
    · linarith [mul_le_mul hpow_le (Real.cos_le_one _) hc zero_le_one]
    · linarith [mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + x ^ 2) (-(1 / 8 : ℝ))) hc.le]
  have hle : 0 ≤ (5 / 96 : ℝ) * u ^ 3 - R u := by
    refine apply_nonneg_of_deriv_Icc zero_le_one
      (g' := fun x ↦ (5 / 32 : ℝ) * x ^ 2 -
        (1 - (1 + x ^ 2) ^ (-(1 / 8 : ℝ)) * Real.cos ((1 / 4 : ℝ) * Real.arctan x)))
      ((continuous_const.mul (continuous_pow 3)).sub
        (continuous_id.sub (continuous_const.mul hQ_cont))).continuousOn
      (fun x _ ↦ (((hasDerivAt_pow 3 x).const_mul (5 / 96 : ℝ)).sub (hR_deriv x)).congr_deriv
        (by simp [Nat.cast_ofNat]; ring))
      (fun x hx ↦ ?_) (by simp [sdPhaseQ]) hu₀ hu₁
    have habs : ((1 / 4 : ℝ) * Real.arctan x) ^ 2 ≤ ((1 / 4 : ℝ) * x) ^ 2 := by
      rw [← sq_abs ((1 / 4 : ℝ) * Real.arctan x), abs_mul, abs_of_pos (by norm_num),
        abs_of_nonneg (Real.arctan_nonneg.mpr hx.1.le)]
      exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr hx.1.le))
        (mul_le_mul_of_nonneg_left (Real.arctan_le_self hx.1.le) (by norm_num)) 2
    have hcos_ge : 1 - x ^ 2 / 32 ≤ Real.cos ((1 / 4 : ℝ) * Real.arctan x) := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 4 : ℝ) * Real.arctan x)]
    have hx_le1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hprod := mul_le_mul (rpow_neg_one_eighth_ge_one_sub (sq_nonneg x)) hcos_ge (by linarith)
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + x ^ 2) (-(1 / 8 : ℝ)))
    nlinarith [sq_nonneg x]
  dsimp only [R] at hge hle
  exact ⟨hge, by linarith⟩

private lemma stableSubDensity_three_halves_lower_bound :
    (1 / 320000 : ℝ) * Real.exp (-(fracLambda (3 / 4) * (100 : ℝ) ^ (1 / (1 - (3 / 4 : ℝ))))) ≤
      ∫ τ in Ioc (0 : ℝ) 1, stableSubDensity (3 / 2) 100 τ := by
  let a : ℝ := (75 : ℝ) ^ 4; let d₀ : ℝ := (4 / 3 : ℝ) * a; let E : ℝ := (1 / 3 : ℝ) * a
  have ha_val : a = 31640625 := by norm_num [a]
  have ha_pos : 0 < a := by norm_num [a]
  have hd₀_val : d₀ = 42187500 := by norm_num [d₀, a]
  have hd₀_eq : (100 : ℝ) * a ^ (3 / 4 : ℝ) = d₀ := by
    have ha34 : a ^ (3 / 4 : ℝ) = 75 ^ 3 := by
      dsimp only [a]; rw [← Real.rpow_natCast 75 4, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [ha34]; norm_num [d₀, a]
  have hE_eq : fracLambda (3 / 4) * (100 : ℝ) ^ (1 / (1 - (3 / 4 : ℝ))) = E := by
    rw [fracLambda_three_quarters, show (1 : ℝ) / (1 - 3 / 4) = 4 by norm_num]; norm_num [E, a]
  rw [hE_eq]
  have hrepr : ∀ τ ∈ Ioc (1 - 1 / (2 * a)) 1,
      (1 / 160000 : ℝ) * a * Real.exp (-E) ≤ stableSubDensity (3 / 2) 100 τ := by
    intro τ hτ
    have hbr := verticalLineIntegral_exp_sub_mul_cpow (α := 3 / 4) (l := 100) (t := τ) (a := a)
      (by norm_num) (by norm_num) (by norm_num) ha_pos
    rw [show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num, verticalLineIntegral_def] at hbr
    have hv_int := verticalIntegrable_exp_sub_mul_cpow (α := 3 / 4) (l := 100) (t := τ) (a := a)
      (by norm_num) (by norm_num) (by norm_num) ha_pos
    have hre_br := congrArg Complex.re hbr
    have hre_pull : ((1 / (2 * (π : ℂ))) * ∫ y : ℝ, Complex.exp (((a : ℂ) + (y : ℂ) * I) *
        (τ : ℂ) - ((100 : ℝ) : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ))).re =
        (1 / (2 * π)) * ∫ y : ℝ, (Complex.exp (((a : ℂ) + (y : ℂ) * I) * (τ : ℂ) -
          ((100 : ℝ) : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ))).re := by
      rw [show (1 / (2 * (π : ℂ))) = (((1 / (2 * π) : ℝ) : ℂ)) by push_cast; rfl,
        Complex.re_ofReal_mul]
      congr 1; simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hv_int).symm
    rw [hre_pull, Complex.ofReal_re] at hre_br
    let G : ℝ → ℝ := fun u ↦ Real.exp (-d₀ * (sdPhaseP u - 1)) *
      Real.cos (a * (τ * u - (4 / 3 : ℝ) * sdPhaseQ u))
    have hcov_fn : ∀ u : ℝ,
        (Complex.exp (((a : ℂ) + ((a * u : ℝ) : ℂ) * I) * (τ : ℂ) -
          ((100 : ℝ) : ℂ) * ((a : ℂ) + ((a * u : ℝ) : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ))).re =
          Real.exp (-E) * Real.exp (-a * (1 - τ)) * G u := fun u ↦ by
      rw [posReal_mul_one_add_mul_I_cpow (p := 3 / 4) ha_pos, Complex.exp_re]
      have harg_re : (((a : ℂ) + ((a * u : ℝ) : ℂ) * I) * (τ : ℂ) -
          ((100 : ℝ) : ℂ) * (((a ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
            ((1 : ℂ) + (u : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ))).re =
          -E - a * (1 - τ) - d₀ * (sdPhaseP u - 1) := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
          mul_one, add_zero, Complex.add_im, zero_add]
        rw [sdPhaseP_eq_re, ← mul_assoc, hd₀_eq]; dsimp only [E, d₀]; ring
      have harg_im : (((a : ℂ) + ((a * u : ℝ) : ℂ) * I) * (τ : ℂ) -
          ((100 : ℝ) : ℂ) * (((a ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
            ((1 : ℂ) + (u : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ))).im =
          a * (τ * u - (4 / 3 : ℝ) * sdPhaseQ u) := by
        simp only [Complex.sub_im, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
          zero_mul, add_zero, zero_add, mul_one]
        rw [sdPhaseQ_eq_im, ← mul_assoc, hd₀_eq]; dsimp only [d₀]; ring
      rw [harg_re, harg_im, show -E - a * (1 - τ) - d₀ * (sdPhaseP u - 1) =
        (-E + -a * (1 - τ)) + -d₀ * (sdPhaseP u - 1) by ring, Real.exp_add, Real.exp_add]
      dsimp only [G]; ring
    have hcov_int : (∫ y : ℝ, (Complex.exp (((a : ℂ) + (y : ℂ) * I) * (τ : ℂ) -
        ((100 : ℝ) : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ))).re) =
        a * (Real.exp (-E) * Real.exp (-a * (1 - τ))) * ∫ u : ℝ, G u := by
      have hleft := Measure.integral_comp_mul_left (fun y : ℝ ↦
        (Complex.exp (((a : ℂ) + (y : ℂ) * I) * (τ : ℂ) -
          ((100 : ℝ) : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ))).re) a
      rw [abs_of_pos (inv_pos.mpr ha_pos), smul_eq_mul] at hleft
      have heq1 : (∫ u : ℝ, (Complex.exp (((a : ℂ) + ((a * u : ℝ) : ℂ) * I) * (τ : ℂ) -
          ((100 : ℝ) : ℂ) * ((a : ℂ) + ((a * u : ℝ) : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ))).re) =
          Real.exp (-E) * Real.exp (-a * (1 - τ)) * ∫ u : ℝ, G u :=
        (integral_congr_ae (ae_of_all _ hcov_fn)).trans (integral_const_mul _ _)
      rw [heq1] at hleft
      calc (∫ y : ℝ, _) = a * (a⁻¹ * ∫ y : ℝ, _) := by field_simp [ha_pos.ne']
        _ = _ := by rw [← hleft]; ring
    have hG_even : ∀ u : ℝ, G (-u) = G u := fun u ↦ by
      dsimp only [G]
      rw [sdPhaseP_neg, sdPhaseQ_neg, show τ * -u - 4 / 3 * -sdPhaseQ u =
        -(τ * u - 4 / 3 * sdPhaseQ u) by ring, mul_neg, Real.cos_neg]
    have hG_int : Integrable G volume := by
      have hy_re : Integrable (fun y : ℝ ↦ (Complex.exp (((a : ℂ) + (y : ℂ) * I) * (τ : ℂ) -
          ((100 : ℝ) : ℂ) * ((a : ℂ) + (y : ℂ) * I) ^ ((3 / 4 : ℝ) : ℂ))).re) volume :=
        Complex.reCLM.integrable_comp hv_int
      refine ((hy_re.comp_mul_left' ha_pos.ne').const_mul
        ((Real.exp (-E) * Real.exp (-a * (1 - τ)))⁻¹)).congr (ae_of_all _ fun u ↦ ?_)
      dsimp only [Function.comp_def]
      rw [hcov_fn u, inv_mul_cancel_left₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne']
    have hG_half : ∫ u : ℝ, G u = 2 * ∫ u in Ioi (0 : ℝ), G u := by
      have hsplit : ∫ u : ℝ, G u = (∫ u in Iio (0 : ℝ), G u) + ∫ u in Ici (0 : ℝ), G u :=
        (integral_add_compl measurableSet_Iio hG_int).symm.trans (by rw [compl_Iio])
      have hIio : ∫ u in Iio (0 : ℝ), G u = ∫ u in Ioi (0 : ℝ), G u := by
        have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding G (Iio 0)
        rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by ext x; simp] at h1
        exact h1.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hG_even u)
      have hIci : ∫ u in Ici (0 : ℝ), G u = ∫ u in Ioi (0 : ℝ), G u :=
        setIntegral_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ)) (μ := volume)).symm
      linarith
    have hG_split : ∫ u in Ioi (0 : ℝ), G u =
        ((∫ u in Ioc (0 : ℝ) (1 / 4000), G u) + (∫ u in Ioc (1 / 4000 : ℝ) (1 / 200), G u)) +
        ((∫ u in Ioc (1 / 200 : ℝ) 16, G u) + (∫ u in Ioi (16 : ℝ), G u)) := by
      have hi := fun c d ↦ hG_int.integrableOn (s := Ioc c d)
      rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 16),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hi 0 16) hG_int.integrableOn,
        ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 200) (by norm_num : (1 / 200 : ℝ) ≤ 16),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi 0 (1 / 200))
          (hi (1 / 200) 16),
        ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 4000)
          (by norm_num : (1 / 4000 : ℝ) ≤ 1 / 200),
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi 0 (1 / 4000))
          (hi (1 / 4000) (1 / 200))]
      ring
    have hτa : a * (1 - τ) ≤ 1 / 2 := by
      have h2 := mul_lt_mul_of_pos_left (by linarith [hτ.1] : 1 - τ < 1 / (2 * a)) ha_pos
      rw [show a * (1 / (2 * a)) = 1 / 2 by field_simp [ha_pos.ne']] at h2; exact h2.le
    have h_cos_mid : ∀ u ∈ Ioc (0 : ℝ) (1 / 200), (1 / 2 : ℝ) ≤
        Real.cos (a * (τ * u - (4 / 3 : ℝ) * sdPhaseQ u)) := fun u hu ↦ by
      have hR := sdPhaseR_bounds hu.1.le (hu.2.trans (by norm_num))
      have habs : |a * (τ * u - (4 / 3 : ℝ) * sdPhaseQ u)| ≤ 1 / 2 := by
        rw [show a * (τ * u - (4 / 3 : ℝ) * sdPhaseQ u) =
          a * (u - (4 / 3 : ℝ) * sdPhaseQ u) - a * (1 - τ) * u by ring]
        have h1 : |a * (u - (4 / 3 : ℝ) * sdPhaseQ u)| ≤ a * ((5 / 96 : ℝ) * u ^ 3) := by
          rw [abs_of_nonneg (mul_nonneg ha_pos.le hR.1)]
          exact mul_le_mul_of_nonneg_left hR.2 ha_pos.le
        have hu3 : u ^ 3 ≤ (1 / 200 : ℝ) ^ 3 := pow_le_pow_left₀ hu.1.le hu.2 3
        have h3 : |a * (1 - τ) * u| ≤ 1 / 200 := by
          rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha_pos.le (sub_nonneg.mpr hτ.2)) hu.1.le)]
          exact (mul_le_mul hτa hu.2 hu.1.le (by norm_num)).trans (by norm_num)
        linarith [abs_sub (a * (u - (4 / 3 : ℝ) * sdPhaseQ u)) (a * (1 - τ) * u)]
      have hsq : (a * (τ * u - (4 / 3 : ℝ) * sdPhaseQ u)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      linarith [Real.one_sub_sq_div_two_le_cos (x := a * (τ * u - (4 / 3 : ℝ) * sdPhaseQ u))]
    have hW1 : (3 / 32000 : ℝ) ≤ ∫ u in Ioc (0 : ℝ) (1 / 4000), G u := by
      have hpt : ∀ u ∈ Ioc (0 : ℝ) (1 / 4000), (3 / 8 : ℝ) ≤ G u := fun u hu ↦ by
        have hbd : d₀ * (sdPhaseP u - 1) ≤ 1 / 4 := by
          nlinarith [(sdPhaseP_bounds hu.1.le).2, pow_le_pow_left₀ hu.1.le hu.2 2, hd₀_val]
        have hexp : (3 / 4 : ℝ) ≤ Real.exp (-d₀ * (sdPhaseP u - 1)) := by
          rw [neg_mul]
          exact (by linarith : (3 / 4 : ℝ) ≤ -(d₀ * (sdPhaseP u - 1)) + 1).trans
            (Real.add_one_le_exp _)
        have hcos := h_cos_mid u ⟨hu.1, hu.2.trans (by norm_num)⟩
        dsimp only [G]; nlinarith
      have hc := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hG_int.integrableOn) measurableSet_Ioc hpt
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hc; linarith
    have hW2 : 0 ≤ ∫ u in Ioc (1 / 4000 : ℝ) (1 / 200), G u :=
      setIntegral_nonneg measurableSet_Ioc fun u hu ↦
        mul_nonneg (Real.exp_pos _).le (by linarith [h_cos_mid u ⟨by linarith [hu.1], hu.2⟩])
    have hW3 : -(1 / 100000 : ℝ) ≤ ∫ u in Ioc (1 / 200 : ℝ) 16, G u := by
      have hpt : ∀ u ∈ Ioc (1 / 200 : ℝ) 16, ‖G u‖ ≤ Real.exp (-32) := fun u hu ↦ by
        rw [Real.norm_eq_abs]; dsimp only [G]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hP_ge : (1 / 1280000 : ℝ) ≤ sdPhaseP u - 1 := sdPhaseP_one_div_200_ge.trans (by
          linarith [sdPhaseP_mono (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 200))
            (mem_Ici.mpr (by linarith [hu.1] : 0 ≤ u)) hu.1.le])
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
          (Real.exp_le_exp.mpr (by nlinarith [hd₀_val]))
      have hnorm_le := norm_setIntegral_le_of_norm_le_const
        (μ := volume) (hs := measure_Ioc_lt_top) hpt
      rw [Real.norm_eq_abs, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num)] at hnorm_le
      have hinv : Real.exp (-32) ≤ 1 / 1600000 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) ((by norm_num : (1600000 : ℝ) ≤ 2 ^ 32).trans
          (by simpa using pow_two_le_exp_nat 32))
      linarith [(neg_le_abs _).trans hnorm_le]
    have hW4 : -(1 / 100000 : ℝ) ≤ ∫ u in Ioi (16 : ℝ), G u := by
      have hpt : ∀ u ∈ Ioi (16 : ℝ), |G u| ≤ (24 / 10 ^ 24 : ℝ) * u ^ (-3 : ℝ) := fun u hu ↦ by
        have hu16 : 16 ≤ u := (mem_Ioi.mp hu).le; have hu0 : 0 < u := by linarith
        dsimp only [G]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hP_ge := sdPhaseP_ge_of_sixteen_le hu16
        let x : ℝ := 1000000 * u ^ (3 / 4 : ℝ)
        have hx4_le : x ^ 4 / 24 ≤ Real.exp x := by
          simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x (by positivity) 4
        have hx4_eq : x ^ 4 = (10 ^ 24 : ℝ) * u ^ 3 := by
          dsimp only [x]
          rw [mul_pow, ← Real.rpow_natCast (u ^ _), Nat.cast_ofNat,
            ← Real.rpow_mul hu0.le]
          norm_num
        have h1 : Real.exp (-d₀ * (sdPhaseP u - 1)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr
          (by dsimp only [x]; nlinarith [hd₀_val, Real.rpow_nonneg hu0.le (3 / 4 : ℝ)])
        have h2 : Real.exp (-x) ≤ 24 / x ^ 4 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]; linarith
        have h3 : (24 : ℝ) / x ^ 4 = (24 / 10 ^ 24 : ℝ) * u ^ (-3 : ℝ) := by
          rw [hx4_eq, Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast]; field_simp [hu0.ne']
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans
          (h1.trans (h2.trans_eq h3))
      have habs_int :
          |∫ u in Ioi (16 : ℝ), G u| ≤ ∫ u in Ioi (16 : ℝ), (24 / 10 ^ 24 : ℝ) * u ^ (-3 : ℝ) := by
        have h1 : |∫ u in Ioi (16 : ℝ), G u| ≤ ∫ u in Ioi (16 : ℝ), |G u| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Ioi 16)) G
        exact h1.trans (setIntegral_mono_on hG_int.integrableOn.norm
          ((integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _)
          measurableSet_Ioi hpt)
      have hval : ∫ u in Ioi (16 : ℝ), (24 / 10 ^ 24 : ℝ) * u ^ (-3 : ℝ) =
          (24 / 10 ^ 24 : ℝ) * (1 / 512) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]; norm_num
      rw [hval] at habs_int; linarith [(neg_le_abs _).trans habs_int]
    have hG_Ioi : (1 / 20000 : ℝ) ≤ ∫ u in Ioi (0 : ℝ), G u := by linarith
    have h_exp_tau : (1 / 2 : ℝ) ≤ Real.exp (-a * (1 - τ)) := by
      rw [neg_mul]
      exact (by linarith : (1 / 2 : ℝ) ≤ -(a * (1 - τ)) + 1).trans (Real.add_one_le_exp _)
    have h_pi : (1 / 4 : ℝ) ≤ 1 / π := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
    rw [← hre_br, hcov_int, hG_half, show (1 / (2 * π)) * (a * (Real.exp (-E) *
        Real.exp (-a * (1 - τ))) * (2 * ∫ u in Ioi (0 : ℝ), G u)) =
        (1 / π) * a * Real.exp (-E) * Real.exp (-a * (1 - τ)) * ∫ u in Ioi (0 : ℝ), G u by
      field_simp [Real.pi_ne_zero]]
    calc (1 / 160000 : ℝ) * a * Real.exp (-E)
        = (1 / 4 : ℝ) * a * Real.exp (-E) * (1 / 2) * (1 / 20000) := by ring
      _ ≤ (1 / π) * a * Real.exp (-E) * Real.exp (-a * (1 - τ)) * ∫ u in Ioi (0 : ℝ), G u := by
          gcongr
  have hsub : Ioc (1 - 1 / (2 * a)) 1 ⊆ Ioc 0 1 := fun τ hτ' ↦
    ⟨by have : 1 / (2 * a) < 1 := by rw [div_lt_one (by positivity)]; linarith [ha_val]
        linarith [hτ'.1], hτ'.2⟩
  have hmono_set : ∫ τ in Ioc (1 - 1 / (2 * a)) 1, stableSubDensity (3 / 2) 100 τ ≤
      ∫ τ in Ioc 0 1, stableSubDensity (3 / 2) 100 τ :=
    setIntegral_mono_set ((integrableOn_stableSubDensity (3 / 2) 100).mono_set Ioc_subset_Ioi_self)
      (ae_of_all _ fun _ ↦ stableSubDensity_nonneg _ _ _) hsub.eventuallySubset
  have hconst_le := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((integrableOn_stableSubDensity (3 / 2) 100).mono_set (hsub.trans Ioc_subset_Ioi_self))
    measurableSet_Ioc hrepr
  rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
    show (1 : ℝ) - (1 - 1 / (2 * a)) = 1 / (2 * a) by ring,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    show (1 / (2 * a)) * ((1 / 160000 : ℝ) * a * Real.exp (-E)) =
      (1 / 320000 : ℝ) * Real.exp (-E) by field_simp [ha_pos.ne']; ring] at hconst_le
  exact hconst_le.trans hmono_set

/-! ### 1. Discrepancies in `lemma_1` (`Proof_DNWR.tex:256-297`) -/

private lemma tendsto_exp_neg_mul_rpow_zero {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Tendsto (fun s : ℝ ↦ Real.exp (-c * s ^ α)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) (tendsto_rpow_atTop hα))

private lemma exp_neg_self_mul {c y : ℝ} :
    Real.exp (-(c * y)) = Real.exp (-2 * c * y) * Real.exp (c * y) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma sinh_mul_eq_exp_mul {c y : ℝ} :
    Real.sinh (c * y) = Real.exp (c * y) * (1 - Real.exp (-2 * c * y)) / 2 := by
  rw [Real.sinh_eq, exp_neg_self_mul (c := c) (y := y)]; ring

private lemma cosh_mul_eq_exp_mul {c y : ℝ} :
    Real.cosh (c * y) = Real.exp (c * y) * (1 + Real.exp (-2 * c * y)) / 2 := by
  rw [Real.cosh_eq, exp_neg_self_mul (c := c) (y := y)]; ring

private lemma tendsto_exp_div_cosh_same {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ ↦ Real.exp (2 * s ^ α) / Real.cosh (s ^ α)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hα))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  set y := s ^ α
  have hden : Real.cosh y ≤ Real.exp y := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith [Real.rpow_nonneg hs.le α] : -y ≤ y)]
  calc Real.exp y = Real.exp (2 * y) / Real.exp y := by
        rw [show (2 : ℝ) * y = y + y by ring, Real.exp_add]; field_simp [(Real.exp_pos y).ne']
    _ ≤ Real.exp (2 * y) / Real.cosh y :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.cosh_pos y) hden

private lemma tendsto_exp_div_cosh_double {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ ↦ Real.exp (2 * s ^ α) / Real.cosh (2 * s ^ α)) atTop (𝓝 2) := by
  have hlim : Tendsto (fun s : ℝ ↦ (2 : ℝ) / (1 + Real.exp (-4 * s ^ α)))
      atTop (𝓝 (2 / (1 + 0))) :=
    (tendsto_const_nhds.div
      (tendsto_const_nhds.add (tendsto_exp_neg_mul_rpow_zero (by norm_num) hα))
      (by norm_num)).congr fun _ ↦ rfl
  rw [add_zero, div_one] at hlim
  refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun s _ ↦ ?_)
  dsimp only; set y := s ^ α
  have h2 := Real.exp_ne_zero (2 * y); have hden : 1 + Real.exp (-4 * y) ≠ 0 := by positivity
  rw [cosh_mul_eq_exp_mul (c := 2), show (-2 : ℝ) * 2 * y = -4 * y by ring]
  field_simp [h2, hden]

private lemma tendsto_exp_div_cosh_sq {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s : ℝ ↦ Real.exp (2 * s ^ α) / (Real.cosh (s ^ α)) ^ 2) atTop (𝓝 4) := by
  have hlim : Tendsto (fun s : ℝ ↦ (4 : ℝ) / (1 + Real.exp (-2 * s ^ α)) ^ 2)
      atTop (𝓝 (4 / (1 + 0) ^ 2)) :=
    (tendsto_const_nhds.div
      ((tendsto_const_nhds.add (tendsto_exp_neg_mul_rpow_zero (by norm_num) hα)).pow 2)
      (by norm_num)).congr fun _ ↦ rfl
  rw [add_zero, one_pow, div_one] at hlim
  refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun s _ ↦ ?_)
  dsimp only; set y := s ^ α
  have hey := Real.exp_ne_zero y; have hden : 1 + Real.exp (-2 * y) ≠ 0 := by positivity
  have hexp2 : Real.exp (2 * y) = (Real.exp y) ^ 2 := by rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  rw [← one_mul y, cosh_mul_eq_exp_mul (c := 1), one_mul,
    show (-2 : ℝ) * 1 * y = -2 * y by ring, hexp2]
  field_simp [hey, hden]; norm_num

private lemma lemma_1_iiKernel_450_1000_lower_bound :
    2 * (1 + fracLT (3 / 4) 1 / (2 * 1000)) *
      Real.exp (-2 * fracLambda (3 / 4) *
        ((1000 - 2 * 450) / (1 : ℝ) ^ (3 / 4 : ℝ)) ^ (1 / (1 - (3 / 4 : ℝ)))) <
      ∫ τ in Ioc (0 : ℝ) 1, |lemma_1_iiKernel (3 / 4) 450 1000 τ| := by
  let E : ℝ := fracLambda (3 / 4) * (100 : ℝ) ^ (1 / (1 - (3 / 4 : ℝ)))
  have hE_eq : fracLambda (3 / 4) *
      ((1000 - 2 * 450) / (1 : ℝ) ^ (3 / 4 : ℝ)) ^ (1 / (1 - (3 / 4 : ℝ))) = E := by
    rw [Real.one_rpow, div_one, show (1000 : ℝ) - 2 * 450 = 100 by norm_num]
  rw [mul_assoc (-2 : ℝ) (fracLambda (3 / 4)) _, hE_eq]
  have hE_val : E = 10546875 := by
    dsimp only [E]
    rw [fracLambda_three_quarters, show (1 : ℝ) / (1 - 3 / 4) = 4 by norm_num]; norm_num
  have hLT_le : fracLT (3 / 4) 1 ≤ 2 := by
    rw [fracLT_def, Real.one_rpow, one_mul,
      div_le_iff₀ (Real.rpow_pos_of_pos (fracLambda_pos (by norm_num) (by norm_num)) _)]
    have hgam := gamma_le_one_of_mem_Icc (x := 2 - 3 / 4) (by norm_num) (by norm_num)
    linarith [fracLambda_three_quarters_rpow_ge]
  have hrhs_le : 2 * (1 + fracLT (3 / 4) 1 / (2 * 1000)) * Real.exp (-2 * E) ≤
      4 * Real.exp (-2 * E) := by
    have := fracLT_nonneg (α := 3 / 4) (t := 1) (by norm_num) (by norm_num) zero_le_one
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hsplit : ∀ τ : ℝ, lemma_1_iiKernel (3 / 4) 450 1000 τ =
      2 * stableSubDensity (3 / 2) 100 τ -
        2 * stretchedExpGeomKernel (3 / 4) 2100 2000 (-1) τ := fun τ ↦ by
    rw [lemma_1_iiKernel_def, stretchedExpGeomKernel_def, stretchedExpGeomKernel_def]
    have hsum := summable_abs_ssd_geom (α := 3 / 4) (l₁ := 100) (l₂ := 2000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (-1) τ (by norm_num)
    rw [show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num] at hsum
    rw [show (1000 : ℝ) - 2 * 450 = 100 by norm_num,
      show (2 : ℝ) * 1000 = 2000 by norm_num, show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num,
      hsum.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, pow_succ, mul_assoc]
    have hts : (∑' k : ℕ, (-1 : ℝ) ^ k * (-1 * stableSubDensity (3 / 2)
          (100 + ((k + 1 : ℕ) : ℝ) * 2000) τ)) =
        -∑' k : ℕ, (-1 : ℝ) ^ k * stableSubDensity (3 / 2) (2100 + (k : ℝ) * 2000) τ := by
      rw [← tsum_neg]; refine tsum_congr fun k ↦ ?_
      rw [show 100 + ((k + 1 : ℕ) : ℝ) * 2000 = 2100 + (k : ℝ) * 2000 by push_cast; ring]; ring
    rw [hts]; ring
  have htail_bd : ∫ τ in Ioc (0 : ℝ) 1,
      |2 * stretchedExpGeomKernel (3 / 4) 2100 2000 (-1) τ| ≤ 4 * Real.exp (-2 * E) := by
    have h1 := (estimate_1_signed (α := 3 / 4) (l₁ := 2100) (l₂ := 2000) (σ := -1) (t := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos).2.2.2
    rw [Real.one_rpow, div_one] at h1
    have hLT_nn := fracLT_nonneg (α := 3 / 4) (t := 1) (by norm_num) (by norm_num) zero_le_one
    have hpre : 1 + fracLT (3 / 4) 1 / 2000 ≤ 2 := by linarith
    have hexp_tail : Real.exp (-fracLambda (3 / 4) * (2100 : ℝ) ^ (1 / (1 - (3 / 4 : ℝ)))) ≤
        Real.exp (-2 * E) := Real.exp_le_exp.mpr (by
      rw [fracLambda_three_quarters, show (1 : ℝ) / (1 - 3 / 4) = 4 by norm_num, hE_val]; norm_num)
    have hmul_abs : (fun τ : ℝ ↦ |2 * stretchedExpGeomKernel (3 / 4) 2100 2000 (-1) τ|) =
        fun τ : ℝ ↦ 2 * |stretchedExpGeomKernel (3 / 4) 2100 2000 (-1) τ| :=
      funext fun τ ↦ by rw [abs_mul, abs_of_pos two_pos]
    rw [hmul_abs, integral_const_mul]
    have h2 := h1.trans (mul_le_mul hpre hexp_tail (Real.exp_pos _).le (by norm_num))
    linarith
  have hi_ssd : IntegrableOn (fun τ : ℝ ↦ 2 * stableSubDensity (3 / 2) 100 τ) (Ioc 0 1) volume :=
    ((integrableOn_stableSubDensity (3 / 2) 100).mono_set Ioc_subset_Ioi_self).const_mul 2
  have hi_tail : IntegrableOn (fun τ : ℝ ↦
      2 * stretchedExpGeomKernel (3 / 4) 2100 2000 (-1) τ) (Ioc 0 1) volume :=
    (integrableOn_stretchedExpGeomKernel_Ioc (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).const_mul 2
  have hi_ker : IntegrableOn (fun τ : ℝ ↦ |lemma_1_iiKernel (3 / 4) 450 1000 τ|)
      (Ioc 0 1) volume :=
    ((hi_ssd.sub hi_tail).congr_fun (fun τ _ ↦ (hsplit τ).symm) measurableSet_Ioc).abs
  have hmono_int : 2 * (∫ τ in Ioc (0 : ℝ) 1, stableSubDensity (3 / 2) 100 τ) -
      (∫ τ in Ioc (0 : ℝ) 1, |2 * stretchedExpGeomKernel (3 / 4) 2100 2000 (-1) τ|) ≤
      ∫ τ in Ioc (0 : ℝ) 1, |lemma_1_iiKernel (3 / 4) 450 1000 τ| := by
    rw [← integral_const_mul, ← integral_sub hi_ssd hi_tail.abs]
    refine setIntegral_mono_on (hi_ssd.sub hi_tail.abs) hi_ker measurableSet_Ioc fun τ _ ↦ ?_
    rw [hsplit τ]
    have h2 := abs_sub_abs_le_abs_sub (2 * stableSubDensity (3 / 2) 100 τ)
      (2 * stretchedExpGeomKernel (3 / 4) 2100 2000 (-1) τ)
    rw [abs_of_nonneg (mul_nonneg zero_le_two (stableSubDensity_nonneg _ _ _))] at h2
    linarith
  have h_ssd_lb : (1 / 320000 : ℝ) * Real.exp (-E) ≤
      ∫ τ in Ioc (0 : ℝ) 1, stableSubDensity (3 / 2) 100 τ :=
    stableSubDensity_three_halves_lower_bound
  have h_gap : 8 * Real.exp (-2 * E) < (2 / 320000 : ℝ) * Real.exp (-E) := by
    have hexp_E : (1280000 : ℝ) < Real.exp E :=
      ((by norm_num : (1280000 : ℝ) < 2 ^ 21).trans_le
        (by simpa using pow_two_le_exp_nat 21)).trans_le
        (Real.exp_le_exp.mpr (by rw [hE_val]; norm_num))
    have hmul := mul_lt_mul_of_pos_right hexp_E (Real.exp_pos (-2 * E))
    rw [← Real.exp_add, show E + -2 * E = -E by ring] at hmul; linarith
  linarith

/-- Counterexamples for `lemma_1` (`Proof_DNWR.tex:256-297`) at `α = 3 / 4`:
1. **`l = min_i l_i` failure**: across `(i)`--`(v)`, choosing `l = min_i l_i` yields nonzero limits
   or `+∞` divergence as `s → +∞`, so no `L^1(0, ∞)` inverse Laplace kernel exists.
2. **Omission of `3 ≤ n` in `(iii)` and `(iv)`**: at `n = 2`, `l₀ = l₁ = 1`, and `l = 1 / 4`, both
   Laplace symbols diverge to `+∞` even though `0 < 2 * l < min(l₀, l₁)`.
3. **Printed `2 * Λ` vs true `Λ` in `lemma_1 (ii)`**: at `t = 1`, `l₁ = 1000`, `l = 450`, the
   actual `L^1(0, 1)` norm of `lemma_1_iiKernel` strictly exceeds the printed `exp(-2 Λ ...)`
   bound. -/
theorem erratum3_lemma1_counterexamples :
    let α : ℝ := 3 / 4
    -- (i) l = min_i l_i fails across (i)-(v): no L^1(0, ∞) inverse Laplace kernel
    (Tendsto (fun s : ℝ ↦ Real.exp (2 * 1 * s ^ α) / Real.cosh (1 * s ^ α)) atTop atTop ∧
      ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
        ∀ s > 0, realLaplace K s = Real.exp (2 * 1 * s ^ α) / Real.cosh (1 * s ^ α)) ∧
    (Tendsto (fun s : ℝ ↦ Real.exp (2 * 1 * s ^ α) / Real.cosh (2 * s ^ α)) atTop (𝓝 2) ∧
      ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
        ∀ s > 0, realLaplace K s = Real.exp (2 * 1 * s ^ α) / Real.cosh (2 * s ^ α)) ∧
    (Tendsto (fun s : ℝ ↦ Real.exp (2 * 1 * s ^ α) * Real.cosh ((1 - 1) * s ^ α) /
        (Real.cosh (1 * s ^ α) * Real.cosh (1 * s ^ α))) atTop (𝓝 4) ∧
      ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
        ∀ s > 0, realLaplace K s = Real.exp (2 * 1 * s ^ α) * Real.cosh ((1 - 1) * s ^ α) /
          (Real.cosh (1 * s ^ α) * Real.cosh (1 * s ^ α))) ∧
    (let lVec : Fin 3 → ℝ := ![1, 2, 1]
     Tendsto (fun s : ℝ ↦ Real.exp (2 * 1 * s ^ α) * Real.sinh (lVec 0 * s ^ α) *
        Real.sinh (lVec 2 * s ^ α) / (∏ k : Fin 3, Real.cosh (lVec k * s ^ α)))
        atTop (𝓝 2) ∧
      ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
        ∀ s > 0, realLaplace K s = Real.exp (2 * 1 * s ^ α) * Real.sinh (lVec 0 * s ^ α) *
          Real.sinh (lVec 2 * s ^ α) / (∏ k : Fin 3, Real.cosh (lVec k * s ^ α))) ∧
    (let lVec : Fin 3 → ℝ := ![1, 1, 1]
     Tendsto (fun s : ℝ ↦ Real.exp (2 * 1 * s ^ α) * Real.sinh (lVec 0 * s ^ α) *
        Real.sinh (lVec 2 * s ^ α) / (∏ k : Fin 3, Real.cosh (lVec k * s ^ α)))
        atTop atTop ∧
      ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
        ∀ s > 0, realLaplace K s = Real.exp (2 * 1 * s ^ α) * Real.sinh (lVec 0 * s ^ α) *
          Real.sinh (lVec 2 * s ^ α) / (∏ k : Fin 3, Real.cosh (lVec k * s ^ α))) ∧
    (let lVec : Fin 3 → ℝ := ![1, 2, 1]
     Tendsto (fun s : ℝ ↦ Real.exp (2 * 1 * s ^ α) * Real.sinh (lVec 0 * s ^ α) *
        Real.cosh (lVec 2 * s ^ α) /
        ((∏ k : Fin 2, Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
          Real.sinh (lVec 2 * s ^ α))) atTop (𝓝 2) ∧
      ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
        ∀ s > 0, realLaplace K s = Real.exp (2 * 1 * s ^ α) * Real.sinh (lVec 0 * s ^ α) *
          Real.cosh (lVec 2 * s ^ α) /
          ((∏ k : Fin 2, Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
            Real.sinh (lVec 2 * s ^ α))) ∧
    (let lVec : Fin 3 → ℝ := ![1, 1, 1]
     Tendsto (fun s : ℝ ↦ Real.exp (2 * 1 * s ^ α) * Real.sinh (lVec 0 * s ^ α) *
        Real.cosh (lVec 2 * s ^ α) /
        ((∏ k : Fin 2, Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
          Real.sinh (lVec 2 * s ^ α))) atTop atTop ∧
      ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
        ∀ s > 0, realLaplace K s = Real.exp (2 * 1 * s ^ α) * Real.sinh (lVec 0 * s ^ α) *
          Real.cosh (lVec 2 * s ^ α) /
          ((∏ k : Fin 2, Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
            Real.sinh (lVec 2 * s ^ α))) ∧
    (let lVec : Fin 3 → ℝ := ![1, 1, 1]
     Tendsto (fun s : ℝ ↦ Real.exp (2 * 1 * s ^ α) * Real.sinh (lVec 0 * s ^ α) /
        ((∏ k : Fin 2, Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
          Real.sinh (lVec 2 * s ^ α))) atTop (𝓝 4) ∧
      ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
        ∀ s > 0, realLaplace K s = Real.exp (2 * 1 * s ^ α) * Real.sinh (lVec 0 * s ^ α) /
          ((∏ k : Fin 2, Real.cosh (lVec ⟨k.1, by omega⟩ * s ^ α)) *
            Real.sinh (lVec 2 * s ^ α))) ∧
    -- (ii) Omission of 3 ≤ n in (iii) and (iv) at n = 2, l₀ = l₁ = 1, l = 1 / 4
    (Tendsto (fun s : ℝ ↦ Real.exp (2 * (1 / 4) * s ^ α) * Real.sinh (1 * s ^ α) *
        Real.sinh (1 * s ^ α) / (Real.cosh (1 * s ^ α) * Real.cosh (1 * s ^ α)))
        atTop atTop ∧
      ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
        ∀ s > 0, realLaplace K s = Real.exp (2 * (1 / 4) * s ^ α) * Real.sinh (1 * s ^ α) *
          Real.sinh (1 * s ^ α) / (Real.cosh (1 * s ^ α) * Real.cosh (1 * s ^ α))) ∧
    (Tendsto (fun s : ℝ ↦ Real.exp (2 * (1 / 4) * s ^ α) * Real.sinh (1 * s ^ α) *
        Real.cosh (1 * s ^ α) / (Real.cosh (1 * s ^ α) * Real.sinh (1 * s ^ α)))
        atTop atTop ∧
      ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
        ∀ s > 0, realLaplace K s = Real.exp (2 * (1 / 4) * s ^ α) * Real.sinh (1 * s ^ α) *
          Real.cosh (1 * s ^ α) / (Real.cosh (1 * s ^ α) * Real.sinh (1 * s ^ α))) ∧
    -- (iii) Printed 2 * Λ vs true Λ in lemma_1 (ii) at α = 3/4, t = 1, l₁ = 1000, l = 450
    2 * (1 + fracLT α 1 / (2 * 1000)) *
      Real.exp (-2 * fracLambda α *
        ((1000 - 2 * 450) / (1 : ℝ) ^ α) ^ (1 / (1 - α))) <
      ∫ τ in Ioc 0 1, |lemma_1_iiKernel α 450 1000 τ| := by
  dsimp only
  have hα : (0 : ℝ) < 3 / 4 := by norm_num
  have h_ii_1 : Tendsto (fun s : ℝ ↦
      Real.exp (2 * 1 * s ^ (3 / 4 : ℝ)) / Real.cosh (1 * s ^ (3 / 4 : ℝ))) atTop atTop := by
    simpa [one_mul] using tendsto_exp_div_cosh_same hα
  have h_ii_2 : Tendsto (fun s : ℝ ↦
      Real.exp (2 * 1 * s ^ (3 / 4 : ℝ)) / Real.cosh (2 * s ^ (3 / 4 : ℝ))) atTop (𝓝 2) := by
    simpa [one_mul] using tendsto_exp_div_cosh_double hα
  have h_i : Tendsto (fun s : ℝ ↦
      Real.exp (2 * 1 * s ^ (3 / 4 : ℝ)) * Real.cosh ((1 - 1) * s ^ (3 / 4 : ℝ)) /
        (Real.cosh (1 * s ^ (3 / 4 : ℝ)) * Real.cosh (1 * s ^ (3 / 4 : ℝ)))) atTop (𝓝 4) :=
    (tendsto_exp_div_cosh_sq hα).congr fun s ↦ by simp [sq]
  have h_iii_121 : Tendsto (fun s : ℝ ↦
      Real.exp (2 * 1 * s ^ (3 / 4 : ℝ)) *
        Real.sinh ((![1, 2, 1] : Fin 3 → ℝ) 0 * s ^ (3 / 4 : ℝ)) *
        Real.sinh ((![1, 2, 1] : Fin 3 → ℝ) 2 * s ^ (3 / 4 : ℝ)) /
        (∏ k : Fin 3, Real.cosh ((![1, 2, 1] : Fin 3 → ℝ) k * s ^ (3 / 4 : ℝ)))) atTop (𝓝 2) := by
    have hu2 := tendsto_exp_neg_mul_rpow_zero (by norm_num : (0 : ℝ) < 2) hα
    have hu4 := tendsto_exp_neg_mul_rpow_zero (by norm_num : (0 : ℝ) < 4) hα
    have hq : Tendsto (fun s : ℝ ↦ 2 * (1 - Real.exp (-2 * s ^ (3 / 4 : ℝ))) ^ 2 /
        ((1 + Real.exp (-2 * s ^ (3 / 4 : ℝ))) ^ 2 *
          (1 + Real.exp (-4 * s ^ (3 / 4 : ℝ))))) atTop (𝓝 2) := by
      have h : Tendsto (fun s : ℝ ↦ 2 * (1 - Real.exp (-2 * s ^ (3 / 4 : ℝ))) ^ 2 /
          ((1 + Real.exp (-2 * s ^ (3 / 4 : ℝ))) ^ 2 *
            (1 + Real.exp (-4 * s ^ (3 / 4 : ℝ)))))
          atTop (𝓝 (2 * (1 - 0) ^ 2 / ((1 + 0) ^ 2 * (1 + 0)))) :=
        ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub hu2).pow 2)).div
          (((tendsto_const_nhds.add hu2).pow 2).mul (tendsto_const_nhds.add hu4))
          (by norm_num)).congr fun _ ↦ rfl
      simpa using h
    refine hq.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun s _ ↦ ?_)
    dsimp only; set y := s ^ (3 / 4 : ℝ)
    have hv0 : (![1, 2, 1] : Fin 3 → ℝ) 0 = 1 := rfl
    have hv1 : (![1, 2, 1] : Fin 3 → ℝ) 1 = 2 := rfl
    have hv2 : (![1, 2, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    have he2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by
      rw [show (2 : ℝ) * y = y + y by ring, Real.exp_add]
    have hey := Real.exp_ne_zero y
    have hd1 : 1 + Real.exp (-2 * y) ≠ 0 := by positivity
    have hd2 : 1 + Real.exp (-4 * y) ≠ 0 := by positivity
    rw [Fin.prod_univ_three, hv0, hv1, hv2, mul_one, sinh_mul_eq_exp_mul (c := 1),
      cosh_mul_eq_exp_mul (c := 1), cosh_mul_eq_exp_mul (c := 2)]
    simp only [one_mul, show (-2 : ℝ) * 1 * y = -2 * y by ring,
      show (-2 : ℝ) * 2 * y = -4 * y by ring]
    rw [he2]; field_simp [hey, hd1, hd2]
  have h_iii_111 : Tendsto (fun s : ℝ ↦
      Real.exp (2 * 1 * s ^ (3 / 4 : ℝ)) *
        Real.sinh ((![1, 1, 1] : Fin 3 → ℝ) 0 * s ^ (3 / 4 : ℝ)) *
        Real.sinh ((![1, 1, 1] : Fin 3 → ℝ) 2 * s ^ (3 / 4 : ℝ)) /
        (∏ k : Fin 3, Real.cosh ((![1, 1, 1] : Fin 3 → ℝ) k * s ^ (3 / 4 : ℝ)))) atTop atTop := by
    have hdom : Tendsto (fun s : ℝ ↦ (1 / 8 : ℝ) * Real.exp (s ^ (3 / 4 : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hα))
    refine tendsto_atTop_mono' atTop ?_ hdom
    have hev : ∀ᶠ s : ℝ in atTop, Real.exp (-2 * s ^ (3 / 4 : ℝ)) ≤ 1 / 2 :=
      (tendsto_exp_neg_mul_rpow_zero (by norm_num : (0 : ℝ) < 2) hα).eventually
        (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with s _ hle
    set y := s ^ (3 / 4 : ℝ)
    have hv0 : (![1, 1, 1] : Fin 3 → ℝ) 0 = 1 := rfl
    have hv1 : (![1, 1, 1] : Fin 3 → ℝ) 1 = 1 := rfl
    have hv2 : (![1, 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    have heq : Real.exp (2 * 1 * y) *
        Real.sinh ((![1, 1, 1] : Fin 3 → ℝ) 0 * y) *
        Real.sinh ((![1, 1, 1] : Fin 3 → ℝ) 2 * y) /
        (∏ k : Fin 3, Real.cosh ((![1, 1, 1] : Fin 3 → ℝ) k * y)) =
        2 * Real.exp y * (1 - Real.exp (-2 * y)) ^ 2 / (1 + Real.exp (-2 * y)) ^ 3 := by
      have he2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by
        rw [show (2 : ℝ) * y = y + y by ring, Real.exp_add]
      have hey := Real.exp_ne_zero y; have hd1 : 1 + Real.exp (-2 * y) ≠ 0 := by positivity
      rw [Fin.prod_univ_three, hv0, hv1, hv2, mul_one,
        sinh_mul_eq_exp_mul (c := 1), cosh_mul_eq_exp_mul (c := 1)]
      simp only [one_mul, show (-2 : ℝ) * 1 * y = -2 * y by ring]
      rw [he2]; field_simp [hey, hd1]
    rw [heq]
    have hnum : (1 / 4 : ℝ) ≤ (1 - Real.exp (-2 * y)) ^ 2 := by nlinarith
    have hden : (1 + Real.exp (-2 * y)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc (1 / 8 : ℝ) * Real.exp y ≤ 2 * Real.exp y * (1 / 4) / (3 / 2) ^ 3 := by
          rw [show 2 * Real.exp y * (1 / 4) / (3 / 2) ^ 3 = (4 / 27 : ℝ) * Real.exp y by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos y).le
      _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
          (by positivity) hden
  have h_iv_121 : Tendsto (fun s : ℝ ↦
      Real.exp (2 * 1 * s ^ (3 / 4 : ℝ)) *
        Real.sinh ((![1, 2, 1] : Fin 3 → ℝ) 0 * s ^ (3 / 4 : ℝ)) *
        Real.cosh ((![1, 2, 1] : Fin 3 → ℝ) 2 * s ^ (3 / 4 : ℝ)) /
        ((∏ k : Fin 2, Real.cosh ((![1, 2, 1] : Fin 3 → ℝ) ⟨k.1, by omega⟩ * s ^ (3 / 4 : ℝ))) *
          Real.sinh ((![1, 2, 1] : Fin 3 → ℝ) 2 * s ^ (3 / 4 : ℝ)))) atTop (𝓝 2) := by
    refine (tendsto_exp_div_cosh_double hα).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun s hs ↦ ?_)
    set y := s ^ (3 / 4 : ℝ)
    have hs_ne : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr (Real.rpow_pos_of_pos hs _)).ne'
    have hc_ne : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
    change _ = Real.exp (2 * 1 * y) * Real.sinh (1 * y) * Real.cosh (1 * y) /
      (Real.cosh (1 * y) * Real.cosh (2 * y) * Real.sinh (1 * y))
    rw [one_mul, mul_one]; field_simp [hs_ne, hc_ne]
  have h_iv_111 : Tendsto (fun s : ℝ ↦
      Real.exp (2 * 1 * s ^ (3 / 4 : ℝ)) *
        Real.sinh ((![1, 1, 1] : Fin 3 → ℝ) 0 * s ^ (3 / 4 : ℝ)) *
        Real.cosh ((![1, 1, 1] : Fin 3 → ℝ) 2 * s ^ (3 / 4 : ℝ)) /
        ((∏ k : Fin 2, Real.cosh ((![1, 1, 1] : Fin 3 → ℝ) ⟨k.1, by omega⟩ * s ^ (3 / 4 : ℝ))) *
          Real.sinh ((![1, 1, 1] : Fin 3 → ℝ) 2 * s ^ (3 / 4 : ℝ)))) atTop atTop := by
    refine (tendsto_exp_div_cosh_same hα).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun s hs ↦ ?_)
    set y := s ^ (3 / 4 : ℝ)
    have hs_ne : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr (Real.rpow_pos_of_pos hs _)).ne'
    have hc_ne : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
    change _ = Real.exp (2 * 1 * y) * Real.sinh (1 * y) * Real.cosh (1 * y) /
      (Real.cosh (1 * y) * Real.cosh (1 * y) * Real.sinh (1 * y))
    rw [one_mul, mul_one]; field_simp [hs_ne, hc_ne]
  have h_v : Tendsto (fun s : ℝ ↦
      Real.exp (2 * 1 * s ^ (3 / 4 : ℝ)) *
        Real.sinh ((![1, 1, 1] : Fin 3 → ℝ) 0 * s ^ (3 / 4 : ℝ)) /
        ((∏ k : Fin 2, Real.cosh ((![1, 1, 1] : Fin 3 → ℝ) ⟨k.1, by omega⟩ * s ^ (3 / 4 : ℝ))) *
          Real.sinh ((![1, 1, 1] : Fin 3 → ℝ) 2 * s ^ (3 / 4 : ℝ)))) atTop (𝓝 4) := by
    refine (tendsto_exp_div_cosh_sq hα).congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun s hs ↦ ?_)
    set y := s ^ (3 / 4 : ℝ)
    have hs_ne : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr (Real.rpow_pos_of_pos hs _)).ne'
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
    change _ = Real.exp (2 * 1 * y) * Real.sinh (1 * y) /
      (Real.cosh (1 * y) * Real.cosh (1 * y) * Real.sinh (1 * y))
    rw [one_mul, mul_one]; field_simp [hs_ne]
  have h_n2_iii : Tendsto (fun s : ℝ ↦
      Real.exp (2 * (1 / 4) * s ^ (3 / 4 : ℝ)) * Real.sinh (1 * s ^ (3 / 4 : ℝ)) *
        Real.sinh (1 * s ^ (3 / 4 : ℝ)) /
        (Real.cosh (1 * s ^ (3 / 4 : ℝ)) * Real.cosh (1 * s ^ (3 / 4 : ℝ)))) atTop atTop := by
    have hdom : Tendsto (fun s : ℝ ↦ (1 / 4 : ℝ) * Real.exp ((1 / 2) * s ^ (3 / 4 : ℝ)))
        atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (by norm_num) (tendsto_rpow_atTop hα)))
    refine tendsto_atTop_mono' atTop ?_ hdom
    have hev : ∀ᶠ s : ℝ in atTop, Real.exp (-2 * s ^ (3 / 4 : ℝ)) ≤ 1 / 3 :=
      (tendsto_exp_neg_mul_rpow_zero (by norm_num : (0 : ℝ) < 2) hα).eventually
        (Iic_mem_nhds (by norm_num))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev] with s _ hle
    set y := s ^ (3 / 4 : ℝ)
    have heq : Real.exp (2 * (1 / 4) * y) * Real.sinh (1 * y) * Real.sinh (1 * y) /
        (Real.cosh (1 * y) * Real.cosh (1 * y)) =
        Real.exp ((1 / 2) * y) *
          ((1 - Real.exp (-2 * y)) / (1 + Real.exp (-2 * y))) ^ 2 := by
      have hey := Real.exp_ne_zero y; have hd1 : 1 + Real.exp (-2 * y) ≠ 0 := by positivity
      rw [sinh_mul_eq_exp_mul (c := 1), cosh_mul_eq_exp_mul (c := 1), one_mul,
        show (-2 : ℝ) * 1 * y = -2 * y by ring,
        show (2 : ℝ) * (1 / 4) * y = (1 / 2) * y by ring]
      field_simp [hey, hd1]
    rw [heq]
    have hq : (1 / 2 : ℝ) ≤ (1 - Real.exp (-2 * y)) / (1 + Real.exp (-2 * y)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hsq : (1 / 4 : ℝ) ≤ ((1 - Real.exp (-2 * y)) / (1 + Real.exp (-2 * y))) ^ 2 := by
      nlinarith
    nlinarith [Real.exp_pos ((1 / 2) * y)]
  have h_n2_iv : Tendsto (fun s : ℝ ↦
      Real.exp (2 * (1 / 4) * s ^ (3 / 4 : ℝ)) * Real.sinh (1 * s ^ (3 / 4 : ℝ)) *
        Real.cosh (1 * s ^ (3 / 4 : ℝ)) /
        (Real.cosh (1 * s ^ (3 / 4 : ℝ)) * Real.sinh (1 * s ^ (3 / 4 : ℝ)))) atTop atTop := by
    have hdom : Tendsto (fun s : ℝ ↦ Real.exp ((1 / 2) * s ^ (3 / 4 : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by norm_num) (tendsto_rpow_atTop hα))
    refine hdom.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun s hs ↦ ?_)
    dsimp only; set y := s ^ (3 / 4 : ℝ)
    have hs_ne : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr (Real.rpow_pos_of_pos hs _)).ne'
    have hc_ne : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    rw [one_mul, show (2 : ℝ) * (1 / 4) * y = (1 / 2) * y by ring]
    field_simp [hs_ne, hc_ne]
  refine ⟨⟨h_ii_1, not_exists_integrableOn_realLaplace_of_atTop h_ii_1⟩,
    ⟨h_ii_2, not_exists_integrableOn_realLaplace_of_tendsto_ne_zero (by norm_num) h_ii_2⟩,
    ⟨h_i, not_exists_integrableOn_realLaplace_of_tendsto_ne_zero (by norm_num) h_i⟩,
    ⟨h_iii_121, not_exists_integrableOn_realLaplace_of_tendsto_ne_zero (by norm_num) h_iii_121⟩,
    ⟨h_iii_111, not_exists_integrableOn_realLaplace_of_atTop h_iii_111⟩,
    ⟨h_iv_121, not_exists_integrableOn_realLaplace_of_tendsto_ne_zero (by norm_num) h_iv_121⟩,
    ⟨h_iv_111, not_exists_integrableOn_realLaplace_of_atTop h_iv_111⟩,
    ⟨h_v, not_exists_integrableOn_realLaplace_of_tendsto_ne_zero (by norm_num) h_v⟩,
    ⟨h_n2_iii, not_exists_integrableOn_realLaplace_of_atTop h_n2_iii⟩,
    ⟨h_n2_iv, not_exists_integrableOn_realLaplace_of_atTop h_n2_iv⟩,
    lemma_1_iiKernel_450_1000_lower_bound⟩

/-! ### 2. 1D Diffusion-Wave Convergence Discrepancies (`Proof_DNWR.tex:399-461`) -/

/-- Uniform 5-subdomain `SymParams 2` witness where the printed half-minimum shift
`h_lit = (min_j h_j) / 2` fails to yield an `L^1(0, ∞)` shifted `(1, 0)` kernel. -/
lemma symParams2_uniform_rhoHatOpt_1_0_failure {ν : ℝ} (hν : 0 < ν) :
    ∃ p : SymParams 2,
      p.a = ![1, 1, 1, 1, 1] ∧
      p.κ = ![1, 1, 1, 1, 1] ∧
      (∀ j : Fin 5, p.h j = 1) ∧
      (let h_lit : ℝ := (Finset.univ.inf' Finset.univ_nonempty p.h) / 2
       h_lit = 1 / 2 ∧
       p.θStar 1 = 1 / 2 ∧
       Tendsto (fun s : ℝ ↦ Real.exp (2 * h_lit * s ^ ν) *
         (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 1 0).re) atTop (𝓝 (2 * p.θStar 1)) ∧
       2 * p.θStar 1 ≠ 0 ∧
       ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
         ∀ s > 0, realLaplace K s =
           Real.exp (2 * h_lit * s ^ ν) * (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 1 0).re) := by
  let p : SymParams 2 :=
    { hmL := by decide, hmR := by decide, a := ![1, 1, 1, 1, 1], κ := ![1, 1, 1, 1, 1],
      ha_pos := fun j ↦ by fin_cases j <;> norm_num,
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num,
      x := ![0, 1, 2, 3, 4, 5], hx_step := fun j ↦ by fin_cases j <;> norm_num }
  have hp_h : ∀ j : Fin 5, p.h j = 1 := fun j ↦ by fin_cases j <;> simp [p, split_h_eq]
  have hh_lit : (Finset.univ.inf' Finset.univ_nonempty p.h) / 2 = 1 / 2 := by
    rw [fin_inf'_eq_of_forall p.h 0 1 (by simp [hp_h 0]) (fun j ↦ by simp [hp_h j])]
  have hθ1 : p.θStar 1 = 1 / 2 := by
    have hk2 : p.κ ⟨(1 : Fin 4).1 + 1, by omega⟩ = 1 := rfl
    have hk1 : p.κ ⟨(1 : Fin 4).1, by omega⟩ = 1 := rfl
    rw [split_θStar_eq, ite_eq_left (by decide : (1 : Fin 4).1 < 2), hk2, hk1, div_one,
      Real.sqrt_one]; norm_num
  have htend : Tendsto (fun s : ℝ ↦
      Real.exp (2 * ((Finset.univ.inf' Finset.univ_nonempty p.h) / 2) * s ^ ν) *
        (p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 1 0).re) atTop (𝓝 (2 * p.θStar 1)) := by
    rw [hh_lit, hθ1, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    have hlim : Tendsto (fun s : ℝ ↦ (1 : ℝ) / (1 + Real.exp (-2 * s ^ ν)))
        atTop (𝓝 (1 / (1 + 0))) :=
      (tendsto_const_nhds.div
        (tendsto_const_nhds.add (tendsto_exp_neg_mul_rpow_zero (by norm_num) hν))
        (by norm_num)).congr fun _ ↦ rfl
    rw [add_zero, div_one] at hlim
    refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun s hs ↦ ?_)
    dsimp only
    have hpow : (s : ℂ) ^ (ν : ℂ) = ((s ^ ν : ℝ) : ℂ) := (Complex.ofReal_cpow hs.le ν).symm
    have h10 : p.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 1 0 =
        ((1 / (2 * Real.cosh (s ^ ν)) : ℝ) : ℂ) := by
      rw [show (1 : Fin 4) = SplitParams.ifaceL 2 2 1 from rfl, p.ρHatOpt_left_apply]
      dsimp only
      rw [ite_eq_right (by decide : ¬((0 : Fin 4).1 = (1 : Fin 2).1)),
        ite_eq_left (by decide : (1 : Fin 2).1 = (0 : Fin 4).1 + 1),
        show SplitParams.ifaceL 2 2 1 = (1 : Fin 4) from rfl, hθ1, split_γ_eq, hp_h, hpow]
      simp only [Complex.ofReal_one, one_mul, ← Complex.ofReal_cosh]; push_cast; ring
    rw [h10, Complex.ofReal_re, one_mul]
    set y := s ^ ν; rw [Real.cosh_eq]
    have he : Real.exp (-y) = Real.exp (-2 * y) * Real.exp y := by
      simpa [one_mul] using exp_neg_self_mul (c := 1) (y := y)
    have hey := (Real.exp_pos y).ne'; have hden : 1 + Real.exp (-2 * y) ≠ 0 := by positivity
    rw [he]; field_simp [hey, hden]
  refine ⟨p, rfl, rfl, hp_h, hh_lit, hθ1, htend, by rw [hθ1]; norm_num,
    not_exists_integrableOn_realLaplace_of_tendsto_ne_zero (by rw [hθ1]; norm_num) htend⟩

private lemma p3_waveEntryBound_eq (p₃ : SymParams 2)
    (hp₃_h : ∀ j : Fin 5, p₃.h j = (![1, 3 / 5, 3 / 5, 1, 1] : Fin 5 → ℝ) j)
    (hp₃_κ : p₃.κ 2 / p₃.κ 0 = 1) (hp₃_θ0 : p₃.θStar 0 = 1 / 2) :
    p₃.waveEntryBound (3 / 4) (1 / 10) (1 / 4) 0 2 =
      4 * ((1 + fracLT (3 / 4) (1 / 10) / (2 * 1)) *
        (1 + fracLT (3 / 4) (1 / 10) / (2 * (3 / 5))) *
        (1 + fracLT (3 / 4) (1 / 10) / (2 * (3 / 5)))) *
        Real.exp (-3 * fracLambda (3 / 4) *
          ((7 / 10 : ℝ) / (3 * (1 / 10 : ℝ) ^ (3 / 4 : ℝ))) ^ (1 / (1 - (3 / 4 : ℝ)))) := by
  have h0lt : (0 : Fin 4).1 < 2 := by decide
  rw [SplitParams.waveEntryBound_def, dite_eq_left h0lt,
    show (⟨(0 : Fin 4).1, h0lt⟩ : Fin 2) = 0 from rfl,
    SplitParams.waveEntryBoundLeft_of_eq_mid p₃ (3 / 4) (1 / 10) (1 / 4) 0 (j := 2) rfl,
    show SplitParams.ifaceL 2 2 0 = (0 : Fin 4) from rfl,
    show (⟨(0 : Fin 2).1, _⟩ : Fin 5) = 0 from rfl,
    show SplitParams.subMid 2 2 = (2 : Fin 5) from rfl, hp₃_θ0, hp₃_κ, Real.sqrt_one, mul_one]
  dsimp only [Fin.val_zero]
  rw [Fin.prod_univ_three, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, add_zero]
  simp_rw [hp₃_h]
  have h0 : (![1, 3 / 5, 3 / 5, 1, 1] : Fin 5 → ℝ) ⟨0, by omega⟩ = 1 := rfl
  have h1 : (![1, 3 / 5, 3 / 5, 1, 1] : Fin 5 → ℝ) ⟨1, by omega⟩ = 3 / 5 := rfl
  have h2 : (![1, 3 / 5, 3 / 5, 1, 1] : Fin 5 → ℝ) ⟨2, by omega⟩ = 3 / 5 := rfl
  rw [h0, h1, h2, show (2 + 1 - 0 : ℕ) = 3 from rfl]; push_cast; ring_nf

private lemma p3_waveEntryBound_lit_lt (p₃ : SymParams 2)
    (hp₃_κ : p₃.κ 2 / p₃.κ 0 = 1) (hp₃_θ0 : p₃.θStar 0 = 1 / 2)
    (hp₃_bd_eq : p₃.waveEntryBound (3 / 4) (1 / 10) (1 / 4) 0 2 =
      4 * ((1 + fracLT (3 / 4) (1 / 10) / (2 * 1)) *
        (1 + fracLT (3 / 4) (1 / 10) / (2 * (3 / 5))) *
        (1 + fracLT (3 / 4) (1 / 10) / (2 * (3 / 5)))) *
        Real.exp (-3 * fracLambda (3 / 4) *
          ((7 / 10 : ℝ) / (3 * (1 / 10 : ℝ) ^ (3 / 4 : ℝ))) ^ (1 / (1 - (3 / 4 : ℝ))))) :
    (2 : ℝ) ^ 3 * p₃.θStar 0 * Real.sqrt (p₃.κ 2 / p₃.κ 0) *
        (1 + fracLT (3 / 4) (1 / 10) / (4 * (1 / 4))) ^ 3 *
        Real.exp (-3 * fracLambda (3 / 4) *
          ((2 * ((2 - 1 + 1 : ℕ) : ℝ) * (1 / 4)) / (3 * (1 / 10 : ℝ) ^ (3 / 4 : ℝ))) ^
            (1 / (1 - (3 / 4 : ℝ)))) <
      p₃.waveEntryBound (3 / 4) (1 / 10) (1 / 4) 0 2 := by
  have hLT_small : fracLT (3 / 4) (1 / 10) ≤ 2 / 5 := by
    rw [fracLT_def]
    have hgam := gamma_le_one_of_mem_Icc (x := 2 - 3 / 4) (by norm_num) (by norm_num)
    have h10 : (1 / 10 : ℝ) ^ (3 / 4 : ℝ) ≤ 1 / 5 := by
      calc (1 / 10 : ℝ) ^ (3 / 4 : ℝ)
          = ((1 / 10 : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast (1 / 10 : ℝ) 3, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ ((1 / 5 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
        _ = 1 / 5 := by
            rw [← Real.rpow_natCast (1 / 5 : ℝ) 4, Nat.cast_ofNat, ← Real.rpow_mul (by norm_num)]
            norm_num
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (fracLambda_pos (by norm_num) (by norm_num)) _)]
    calc (1 / 10 : ℝ) ^ (3 / 4 : ℝ) * Real.Gamma (2 - 3 / 4)
        ≤ (1 / 5 : ℝ) * 1 := mul_le_mul h10 hgam (Real.Gamma_pos_of_pos (by norm_num)).le
          (by norm_num)
      _ ≤ (2 / 5 : ℝ) * (fracLambda (3 / 4)) ^ (1 - (3 / 4 : ℝ)) := by
          linarith [fracLambda_three_quarters_rpow_ge]
  have hLT_nn : 0 ≤ fracLT (3 / 4) (1 / 10) :=
    fracLT_nonneg (by norm_num) (by norm_num) (by norm_num)
  rw [hp₃_θ0, hp₃_κ, Real.sqrt_one, mul_one, hp₃_bd_eq]
  have hpow_T : ((1 / 10 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) = (1 / 1000 : ℝ) := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hE_lit : -3 * fracLambda (3 / 4) *
      ((2 * ((2 - 1 + 1 : ℕ) : ℝ) * (1 / 4)) / (3 * (1 / 10 : ℝ) ^ (3 / 4 : ℝ))) ^
        (1 / (1 - (3 / 4 : ℝ))) = -(125 / 32 : ℝ) := by
    rw [show (1 : ℝ) / (1 - 3 / 4) = 4 by norm_num,
      show (2 : ℝ) * ((2 - 1 + 1 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
      Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _), hpow_T,
      fracLambda_three_quarters]; norm_num
  have hE_bar : -3 * fracLambda (3 / 4) *
      ((7 / 10 : ℝ) / (3 * (1 / 10 : ℝ) ^ (3 / 4 : ℝ))) ^ (1 / (1 - (3 / 4 : ℝ))) =
      -(2401 / 2560 : ℝ) := by
    rw [show (1 : ℝ) / (1 - 3 / 4) = 4 by norm_num, Real.div_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _), hpow_T,
      fracLambda_three_quarters]; norm_num
  rw [hE_lit, hE_bar]
  have hpre_lit :
      (2 : ℝ) ^ 3 * (1 / 2) * (1 + fracLT (3 / 4) (1 / 10) / (4 * (1 / 4))) ^ 3 ≤ 12 := by
    have h3 : (1 + fracLT (3 / 4) (1 / 10) / (4 * (1 / 4))) ^ 3 ≤ (7 / 5 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    linarith
  have hpre_bar : (4 : ℝ) ≤ 4 * ((1 + fracLT (3 / 4) (1 / 10) / (2 * 1)) *
      (1 + fracLT (3 / 4) (1 / 10) / (2 * (3 / 5))) *
      (1 + fracLT (3 / 4) (1 / 10) / (2 * (3 / 5)))) := by
    have ha : 1 ≤ 1 + fracLT (3 / 4) (1 / 10) / (2 * 1) := by
      linarith [div_nonneg hLT_nn (by norm_num : (0 : ℝ) ≤ 2 * 1)]
    have hb : 1 ≤ 1 + fracLT (3 / 4) (1 / 10) / (2 * (3 / 5)) := by
      linarith [div_nonneg hLT_nn (by norm_num : (0 : ℝ) ≤ 2 * (3 / 5))]
    have habb := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hb
    linarith
  have hexp_gap : 3 * Real.exp (-(125 / 32 : ℝ)) < Real.exp (-(2401 / 2560 : ℝ)) := by
    have hexp2 : (3 : ℝ) < Real.exp (-(2401 / 2560 : ℝ) - -(125 / 32 : ℝ)) :=
      ((by norm_num : (3 : ℝ) < 2 ^ 2).trans_le (by simpa using pow_two_le_exp_nat 2)).trans_le
        (Real.exp_le_exp.mpr (by norm_num))
    have hmul := mul_lt_mul_of_pos_right hexp2 (Real.exp_pos (-(125 / 32 : ℝ)))
    rwa [← Real.exp_add, sub_add_cancel] at hmul
  calc (2 : ℝ) ^ 3 * (1 / 2) * (1 + fracLT (3 / 4) (1 / 10) / (4 * (1 / 4))) ^ 3 *
        Real.exp (-(125 / 32 : ℝ))
      ≤ 12 * Real.exp (-(125 / 32 : ℝ)) := mul_le_mul_of_nonneg_right hpre_lit (Real.exp_pos _).le
    _ < 4 * Real.exp (-(2401 / 2560 : ℝ)) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hpre_bar (Real.exp_pos _).le

/-- Counterexamples for the 1D diffusion-wave convergence theorem (`Proof_DNWR.tex:399-461`)
on genuine 5-subdomain `SymParams 2` configurations at `ν = 3 / 4`:
1. **`h = min_j h_j / 2`**: on homogeneous `a = ![1, 1, 1, 1, 1], κ = ![1, 1, 1, 1, 1]`, the
   shifted subdiagonal symbol `exp(2 h_lit s^ν) (ρ̂_{1,0}(s^ν)).re` tends to `2 θ^*_1 = 1 ≠ 0`,
   so no `L^1(0, ∞)` inverse Laplace kernel exists.
2. **Printed `-2 * B` vs `-B` in `\bar{d}_{1, 0}`**: on both `a = ![900, 1000, 900, 900, 900]`
   (at `h_lit = min_j h_j / 2 = 450`) and `a = ![901, 1000, 901, 901, 901]` (at `h = 450` in the
   repaired `∀ r, 2 * h < p.h r` regime), the `L^1(0, 1)` norm of `ρOptShiftKernel (3/4) 450 1 0`
   strictly exceeds the printed `\bar{d}_{1, 0}` formula with `-2 * B`.
3. **Printed `2 * (m - i + 1) * h` vs `2 * (m - i) * h` in `d_{0, 2}`**: on
   `a = ![10, 6, 6, 10, 10], κ = ![100, 100, 100, 100, 100]`, `h = 1 / 4`, and `T = 1 / 10`, the
   middle sum `h_1 + h_2 - 2 h = 7 / 10` is strictly smaller than `2 * (2 - 1 + 1) * h = 1`, and
   the printed `d_{0, 2}^{lit}` is strictly smaller than `waveEntryBound (3/4) (1/10) (1/4) 0 2`
   (and `waveEntryUpper (3/4) (1/10) (1/4) 0 2`). -/
theorem erratum4_wave_convergence_counterexamples :
    let ν : ℝ := 3 / 4
    -- (i) h = min_j h_j / 2 gives nonzero limit and no L^1(0, ∞) kernel
    (∃ p₁ : SymParams 2,
      p₁.a = ![1, 1, 1, 1, 1] ∧
      p₁.κ = ![1, 1, 1, 1, 1] ∧
      (let h_lit : ℝ := (Finset.univ.inf' Finset.univ_nonempty p₁.h) / 2
       h_lit = 1 / 2 ∧
       Tendsto (fun s : ℝ ↦ Real.exp (2 * h_lit * s ^ ν) *
         (p₁.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 1 0).re) atTop (𝓝 (2 * p₁.θStar 1)) ∧
       2 * p₁.θStar 1 ≠ 0 ∧
       ¬ ∃ K : ℝ → ℝ, IntegrableOn K (Ioi 0) volume ∧
         ∀ s > 0, realLaplace K s =
           Real.exp (2 * h_lit * s ^ ν) * (p₁.ρHatOpt ((s : ℂ) ^ (ν : ℂ)) 1 0).re)) ∧
    -- (ii) -2 * B vs -B in \bar{d}_{1, 0} at both h_lit and repaired 2 * h < min_j h_j
    (∃ p₂ p₂' : SymParams 2,
      p₂.a = ![900, 1000, 900, 900, 900] ∧
      p₂.κ = ![1, 1, 1, 1, 1] ∧
      p₂'.a = ![901, 1000, 901, 901, 901] ∧
      p₂'.κ = ![1, 1, 1, 1, 1] ∧
      (∀ r : Fin 5, 2 * (450 : ℝ) < p₂'.h r) ∧
      (let h_lit : ℝ := (Finset.univ.inf' Finset.univ_nonempty p₂.h) / 2
       let B := fracLambda ν
       let LT := fracLT ν 1
       let β := 1 / (1 - ν)
       h_lit = 450 ∧
       p₂.θStar 1 * (2 * (1 + LT / (2 * p₂.h 1)) *
         Real.exp (-2 * B * ((p₂.h 1 - 2 * h_lit) / (1 : ℝ) ^ ν) ^ β)) <
         ∫ τ in Ioc 0 1, |p₂.ρOptShiftKernel ν h_lit 1 0 τ| ∧
       p₂'.θStar 1 * (2 * (1 + LT / (2 * p₂'.h 1)) *
         Real.exp (-2 * B * ((p₂'.h 1 - 2 * (450 : ℝ)) / (1 : ℝ) ^ ν) ^ β)) <
         ∫ τ in Ioc 0 1, |p₂'.ρOptShiftKernel ν 450 1 0 τ|)) ∧
    -- (iii) Printed 2*(m - i + 1)*h vs 2*(m - i)*h in d_{0, 2} at T = 1 / 10, h = 1 / 4
    (∃ p₃ : SymParams 2,
      p₃.a = ![10, 6, 6, 10, 10] ∧
      p₃.κ = ![100, 100, 100, 100, 100] ∧
      (let h : ℝ := 1 / 4
       let T : ℝ := 1 / 10
       let B := fracLambda ν
       let LT := fracLT ν T
       let β := 1 / (1 - ν)
       (∀ r : Fin 5, 2 * h < p₃.h r) ∧
       p₃.h 1 + p₃.h 2 - 2 * h < 2 * ((2 - 1 + 1 : ℕ) : ℝ) * h ∧
       (2 : ℝ) ^ 3 * p₃.θStar 0 * Real.sqrt (p₃.κ 2 / p₃.κ 0) *
           (1 + LT / (4 * h)) ^ 3 *
           Real.exp (-3 * B * ((2 * ((2 - 1 + 1 : ℕ) : ℝ) * h) / (3 * T ^ ν)) ^ β) <
         p₃.waveEntryBound ν T h 0 2 ∧
       p₃.waveEntryBound ν T h 0 2 ≤ p₃.waveEntryUpper ν T h 0 2)) := by
  dsimp only
  obtain ⟨p₁, hp₁_a, hp₁_κ, _, hh_lit1, _, htend1, hne1, hno1⟩ :=
    symParams2_uniform_rhoHatOpt_1_0_failure (by norm_num : (0 : ℝ) < 3 / 4)
  let p₂ : SymParams 2 :=
    { hmL := by decide, hmR := by decide, a := ![900, 1000, 900, 900, 900],
      κ := ![1, 1, 1, 1, 1], ha_pos := fun j ↦ by fin_cases j <;> norm_num,
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num,
      x := ![0, 900, 1900, 2800, 3700, 4600], hx_step := fun j ↦ by fin_cases j <;> norm_num }
  let p₂' : SymParams 2 :=
    { hmL := by decide, hmR := by decide, a := ![901, 1000, 901, 901, 901],
      κ := ![1, 1, 1, 1, 1], ha_pos := fun j ↦ by fin_cases j <;> norm_num,
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num,
      x := ![0, 901, 1901, 2802, 3703, 4604], hx_step := fun j ↦ by fin_cases j <;> norm_num }
  have hp₂_h : ∀ j : Fin 5, p₂.h j = (![900, 1000, 900, 900, 900] : Fin 5 → ℝ) j := fun j ↦ by
    fin_cases j <;> simp [p₂, split_h_eq]
  have hp₂'_h : ∀ j : Fin 5, p₂'.h j = (![901, 1000, 901, 901, 901] : Fin 5 → ℝ) j := fun j ↦ by
    fin_cases j <;> simp [p₂', split_h_eq]
  have hh_lit2 : (Finset.univ.inf' Finset.univ_nonempty p₂.h) / 2 = 450 := by
    rw [fin_inf'_eq_of_forall p₂.h 0 900 (by simp [hp₂_h 0])
      (fun j ↦ by fin_cases j <;> simp [hp₂_h]; norm_num)]; norm_num
  have hp₂_θ1 : p₂.θStar 1 = 1 / 2 := by
    have hk2 : p₂.κ ⟨(1 : Fin 4).1 + 1, by omega⟩ = 1 := rfl
    have hk1 : p₂.κ ⟨(1 : Fin 4).1, by omega⟩ = 1 := rfl
    rw [split_θStar_eq, ite_eq_left (by decide : (1 : Fin 4).1 < 2), hk2, hk1, div_one,
      Real.sqrt_one]; norm_num
  have hp₂'_θ1 : p₂'.θStar 1 = 1 / 2 := by
    have hk2 : p₂'.κ ⟨(1 : Fin 4).1 + 1, by omega⟩ = 1 := rfl
    have hk1 : p₂'.κ ⟨(1 : Fin 4).1, by omega⟩ = 1 := rfl
    rw [split_θStar_eq, ite_eq_left (by decide : (1 : Fin 4).1 < 2), hk2, hk1, div_one,
      Real.sqrt_one]; norm_num
  have hidx1 : (⟨(1 : Fin 2).1, by omega⟩ : Fin 5) = 1 := rfl
  have hp₂_h1 : p₂.h 1 = 1000 := by rw [hp₂_h 1]; rfl
  have hp₂'_h1 : p₂'.h 1 = 1000 := by rw [hp₂'_h 1]; rfl
  have hp₂_ker : ∀ τ, p₂.ρOptShiftKernel (3 / 4) 450 1 0 τ =
      (1 / 2) * lemma_1_iiKernel (3 / 4) 450 1000 τ := fun τ ↦ by
    rw [show (1 : Fin 4) = SplitParams.ifaceL 2 2 1 from rfl, p₂.ρOptShiftKernel_left_apply]
    dsimp only
    rw [ite_eq_right (by decide : ¬((0 : Fin 4).1 = (1 : Fin 2).1)),
      ite_eq_left (by decide : (1 : Fin 2).1 = (0 : Fin 4).1 + 1),
      show SplitParams.ifaceL 2 2 1 = (1 : Fin 4) from rfl, hp₂_θ1, hidx1, hp₂_h1]
  have hp₂'_ker : ∀ τ, p₂'.ρOptShiftKernel (3 / 4) 450 1 0 τ =
      (1 / 2) * lemma_1_iiKernel (3 / 4) 450 1000 τ := fun τ ↦ by
    rw [show (1 : Fin 4) = SplitParams.ifaceL 2 2 1 from rfl, p₂'.ρOptShiftKernel_left_apply]
    dsimp only
    rw [ite_eq_right (by decide : ¬((0 : Fin 4).1 = (1 : Fin 2).1)),
      ite_eq_left (by decide : (1 : Fin 2).1 = (0 : Fin 4).1 + 1),
      show SplitParams.ifaceL 2 2 1 = (1 : Fin 4) from rfl, hp₂'_θ1, hidx1, hp₂'_h1]
  have h_ii_half :
      (1 / 2 : ℝ) * (2 * (1 + fracLT (3 / 4) 1 / (2 * 1000)) *
        Real.exp (-2 * fracLambda (3 / 4) *
          ((1000 - 2 * 450) / (1 : ℝ) ^ (3 / 4 : ℝ)) ^ (1 / (1 - (3 / 4 : ℝ))))) <
      ∫ τ in Ioc 0 1, |(1 / 2 : ℝ) * lemma_1_iiKernel (3 / 4) 450 1000 τ| := by
    have hscale : (fun τ : ℝ ↦ |(1 / 2 : ℝ) * lemma_1_iiKernel (3 / 4) 450 1000 τ|) =
        fun τ : ℝ ↦ (1 / 2 : ℝ) * |lemma_1_iiKernel (3 / 4) 450 1000 τ| := by
      ext τ; rw [abs_mul, abs_of_pos (by norm_num)]
    rw [hscale, integral_const_mul]
    exact mul_lt_mul_of_pos_left lemma_1_iiKernel_450_1000_lower_bound (by norm_num)
  let p₃ : SymParams 2 :=
    { hmL := by decide, hmR := by decide, a := ![10, 6, 6, 10, 10],
      κ := ![100, 100, 100, 100, 100], ha_pos := fun j ↦ by fin_cases j <;> norm_num,
      hκ_pos := fun j ↦ by fin_cases j <;> norm_num,
      x := ![0, 10, 16, 22, 32, 42], hx_step := fun j ↦ by fin_cases j <;> norm_num }
  have hp₃_h : ∀ j : Fin 5, p₃.h j = (![1, 3 / 5, 3 / 5, 1, 1] : Fin 5 → ℝ) j := fun j ↦ by
    fin_cases j <;> simp [p₃, split_h_eq, show (100 : ℝ) = 10 ^ 2 by norm_num] <;> norm_num
  have hp₃_hh : ∀ r : Fin 5, 2 * (1 / 4 : ℝ) < p₃.h r := fun r ↦ by
    fin_cases r <;> rw [hp₃_h] <;> norm_num
  have hp₃_κ : p₃.κ 2 / p₃.κ 0 = 1 := by simp [p₃]
  have hp₃_θ0 : p₃.θStar 0 = 1 / 2 := by
    have hk1 : p₃.κ ⟨(0 : Fin 4).1 + 1, by omega⟩ = 100 := rfl
    have hk0 : p₃.κ ⟨(0 : Fin 4).1, by omega⟩ = 100 := rfl
    rw [split_θStar_eq, ite_eq_left (by decide : (0 : Fin 4).1 < 2), hk1, hk0,
      div_self (by norm_num : (100 : ℝ) ≠ 0), Real.sqrt_one]; norm_num
  have hp₃_bd_eq := p3_waveEntryBound_eq p₃ hp₃_h hp₃_κ hp₃_θ0
  have hp₃_lt := p3_waveEntryBound_lit_lt p₃ hp₃_κ hp₃_θ0 hp₃_bd_eq
  refine ⟨⟨p₁, hp₁_a, hp₁_κ, hh_lit1, htend1, hne1, hno1⟩,
    ⟨p₂, p₂', rfl, rfl, rfl, rfl, fun r ↦ by fin_cases r <;> rw [hp₂'_h] <;> norm_num,
      hh_lit2, ?_, ?_⟩,
    ⟨p₃, rfl, rfl, hp₃_hh, ?_, hp₃_lt,
      p₃.waveEntryBound_le_upper (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hp₃_hh 0 2⟩⟩
  · rw [hh_lit2, hp₂_θ1, hp₂_h1]; simpa only [hp₂_ker] using h_ii_half
  · rw [hp₂'_θ1, hp₂'_h1]; simpa only [hp₂'_ker] using h_ii_half
  · rw [hp₃_h 1, hp₃_h 2]; norm_num


end Papers.arxiv_2301_12909
