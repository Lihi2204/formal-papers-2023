module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection

/-!
# Large-Argument Asymptotics of the Modified Bessel Function `I_ν`

Formalization of the Kummer representation and uniform two-term large-argument asymptotic
expansion `I_ν(x) = (2πx)^{-1/2} e^x (1 - (4ν^2 - 1)/(8x) + O(x^{-2}))` for all `ν > -1`,
used in the short-time propagator analysis (`\eqref{Kshort}`) of Georg Junker, *"On the Path
Integral Formulation of Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`), under standard
Lean axioms.

## Main declarations

* `besselI_eq_rpow_mul_exp_neg_mul_kummerM_re`: exact Kummer representation for `-1/2 < ν`.
* `exists_abs_besselI_sub_two_term_le`: uniform two-term large-argument bound on `[1, ∞)` for
  all `ν > -1`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval Nat Real

namespace Papers.arxiv_2312_12895

private lemma gamma_duplication_two_mul_add_one (ν : ℝ) :
    Real.Gamma (2 * ν + 1) * (2 : ℝ) ^ (-2 * ν) =
      Real.Gamma (ν + 1 / 2) * Real.Gamma (ν + 1) / Real.sqrt Real.pi := by
  have hdup := Real.Gamma_mul_Gamma_add_half (ν + 1 / 2)
  rw [show ν + 1 / 2 + 1 / 2 = ν + 1 by ring, show 2 * (ν + 1 / 2) = 2 * ν + 1 by ring,
    show 1 - (2 * ν + 1) = -2 * ν by ring] at hdup
  exact (eq_div_iff (Real.sqrt_pos.mpr Real.pi_pos).ne').mpr hdup.symm

/-- Exact Kummer representation of `Real.besselI` for `-1 / 2 < ν` and `0 < x`:
`I_ν(x) = (x / 2)^ν / Γ(ν + 1) * exp(-x) * ₁F₁(ν + 1/2; 2ν + 1; 2x)`. -/
theorem besselI_eq_rpow_mul_exp_neg_mul_kummerM_re {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    Real.besselI ν x =
      (x / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp (-x) *
        (Complex.kummerM ((ν + 1 / 2 : ℝ) : ℂ) ((2 * ν + 1 : ℝ) : ℂ) ((2 * x : ℝ) : ℂ)).re := by
  have ha : 0 < ν + 1 / 2 := by linarith
  have hk := Complex.kummerM_eq_euler_integral ha (by linarith : ν + 1 / 2 < 2 * ν + 1)
    ((2 * x : ℝ) : ℂ)
  have hcongr_C : ∫ t in (0 : ℝ)..1,
        Complex.exp (((2 * x : ℝ) : ℂ) * t) * (t : ℂ) ^ (((ν + 1 / 2 : ℝ) : ℂ) - 1) *
          (1 - (t : ℂ)) ^ (((2 * ν + 1 - (ν + 1 / 2) : ℝ) : ℂ) - 1) =
      ((∫ t in (0 : ℝ)..1, Real.exp (2 * x * t) * t ^ (ν - 1 / 2) * (1 - t) ^ (ν - 1 / 2) : ℝ) :
        ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        Complex.exp (((2 * x : ℝ) : ℂ) * t) * (t : ℂ) ^ (((ν + 1 / 2 : ℝ) : ℂ) - 1) *
          (1 - (t : ℂ)) ^ (((2 * ν + 1 - (ν + 1 / 2) : ℝ) : ℂ) - 1) =
        ((Real.exp (2 * x * t) * t ^ (ν - 1 / 2) *
          (1 - t) ^ (ν - 1 / 2) : ℝ) : ℂ) := fun t ht ↦ by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp,
        show ((ν + 1 / 2 : ℝ) : ℂ) - 1 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht.1.le,
        show ((2 * ν + 1 - (ν + 1 / 2) : ℝ) : ℂ) - 1 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le), ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hpt]; exact integral_ofReal
  have hk_re : (Complex.kummerM ((ν + 1 / 2 : ℝ) : ℂ) ((2 * ν + 1 : ℝ) : ℂ)
        ((2 * x : ℝ) : ℂ)).re =
      Real.Gamma (2 * ν + 1) / (Real.Gamma (ν + 1 / 2) * Real.Gamma (ν + 1 / 2)) *
        ∫ t in (0 : ℝ)..1, Real.exp (2 * x * t) * t ^ (ν - 1 / 2) * (1 - t) ^ (ν - 1 / 2) := by
    rw [hk, hcongr_C, show (2 * ν + 1 - (ν + 1 / 2) : ℝ) = ν + 1 / 2 by ring,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (-1 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ Real.exp (2 * x * t) * t ^ (ν - 1 / 2) * (1 - t) ^ (ν - 1 / 2))
    (by norm_num : -(1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
  rw [show -(1 / 2 : ℝ) * (-1 : ℝ) + 1 / 2 = 1 by norm_num,
    show -(1 / 2 : ℝ) * (1 : ℝ) + 1 / 2 = 0 by norm_num,
    intervalIntegral.integral_symm 0 1, smul_eq_mul] at hcomp
  have hsub : ∫ t in (0 : ℝ)..1, Real.exp (2 * x * t) * t ^ (ν - 1 / 2) * (1 - t) ^ (ν - 1 / 2) =
      (2 : ℝ) ^ (-2 * ν) * Real.exp x *
        ∫ s in (-1 : ℝ)..1, Real.exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
    rw [show ∫ t in (0 : ℝ)..1, Real.exp (2 * x * t) * t ^ (ν - 1 / 2) * (1 - t) ^ (ν - 1 / 2) =
          (1 / 2 : ℝ) * ∫ s in (-1 : ℝ)..1, Real.exp (2 * x * (-(1 / 2) * s + 1 / 2)) *
            (-(1 / 2) * s + 1 / 2) ^ (ν - 1 / 2) *
            (1 - (-(1 / 2) * s + 1 / 2)) ^ (ν - 1 / 2) by linarith,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have h4 : (4 : ℝ) ^ (-(ν - 1 / 2)) = 2 * (2 : ℝ) ^ (-2 * ν) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        show (2 : ℝ) * -(ν - 1 / 2) = 1 + -2 * ν by ring, Real.rpow_add two_pos, Real.rpow_one]
    rw [show -(1 / 2 : ℝ) * s + 1 / 2 = (1 - s) / 2 by ring,
      show 1 - (1 - s) / 2 = (1 + s) / 2 by ring, mul_assoc (Real.exp _),
      ← Real.mul_rpow (by linarith [hs.2]) (by linarith [hs.1]),
      show (1 - s) / 2 * ((1 + s) / 2) = (1 - s ^ 2) / 4 by ring,
      Real.div_rpow (by nlinarith [hs.1, hs.2]) (by norm_num : (0 : ℝ) ≤ 4),
      div_eq_mul_inv ((1 - s ^ 2) ^ (ν - 1 / 2)),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), h4,
      show 2 * x * ((1 - s) / 2) = x + (-x * s) by ring, Real.exp_add]; ring
  have hG1 : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hG2 : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp_inv : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.besselI_eq_poisson_integral hν hx, hk_re, hsub]
  calc (x / 2) ^ ν / (Real.Gamma (ν + 1 / 2) * Real.sqrt Real.pi) *
        ∫ s in (-1 : ℝ)..1, Real.exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)
      = (x / 2) ^ ν * (Real.exp (-x) * Real.exp x) *
          ((Real.Gamma (ν + 1 / 2) * Real.Gamma (ν + 1) / Real.sqrt Real.pi) /
            (Real.Gamma (ν + 1) * Real.Gamma (ν + 1 / 2) * Real.Gamma (ν + 1 / 2))) *
          ∫ s in (-1 : ℝ)..1, Real.exp (-x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
        rw [hexp_inv]; field_simp [hG1, hG2, hpi]
    _ = _ := by rw [← gamma_duplication_two_mul_add_one ν]; ring

private lemma exists_abs_besselI_sub_two_term_le_of_gt {ν : ℝ} (hν : -1 / 2 < ν) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |Real.besselI ν x - (2 * Real.pi * x) ^ (-(1 / 2 : ℝ)) * Real.exp x *
          (1 - (4 * ν ^ 2 - 1) / (8 * x))| ≤
        C * x ^ (-(5 / 2 : ℝ)) * Real.exp x := by
  let a : ℝ := ν + 1 / 2; let b : ℝ := 2 * ν + 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hO := (Complex.kummerM_ofReal_asymptotic_isBigO ha hab).comp_tendsto
    (tendsto_id.const_mul_atTop zero_lt_two)
  obtain ⟨C₀, hbound⟩ := hO.bound
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hbound
  let X : ℝ := max 1 X₀
  let L : ℝ → ℝ := fun x ↦ (2 * Real.pi * x) ^ (-(1 / 2 : ℝ)) * Real.exp x
  let T : ℝ → ℝ := fun x ↦ L x * (1 - (4 * ν ^ 2 - 1) / (8 * x))
  have htail : ∀ x : ℝ, X ≤ x →
      |Real.besselI ν x - T x| ≤ ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (|C₀| / 4)) *
        x ^ (-(5 / 2 : ℝ)) * Real.exp x := by
    intro x hxX
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left 1 X₀).trans hxX)
    have hbd := hX₀ x ((le_max_right 1 X₀).trans hxX)
    dsimp only [Function.comp_apply, id_eq] at hbd
    let S : ℝ := (Real.Gamma b / Real.Gamma a) * Real.exp (2 * x) * (2 * x) ^ (a - b)
    have hS_pos : 0 < S := by
      have := Real.Gamma_pos_of_pos ha; have := Real.Gamma_pos_of_pos hb_pos; positivity
    have hre_sub : |(Complex.kummerM (a : ℂ) (b : ℂ) ((2 * x : ℝ) : ℂ)).re / S -
          (1 - (4 * ν ^ 2 - 1) / (8 * x))| ≤ |C₀| / 4 * x ^ (-2 : ℝ) := by
      have hlin : (1 : ℝ) + (b - a) * (1 - a) / (2 * x) = 1 - (4 * ν ^ 2 - 1) / (8 * x) := by
        dsimp [a, b]; ring
      have hre_eq : (Complex.kummerM (a : ℂ) (b : ℂ) ((2 * x : ℝ) : ℂ)).re / S -
            (1 + (b - a) * (1 - a) / (2 * x)) = (Complex.kummerM (a : ℂ) (b : ℂ)
            ((2 * x : ℝ) : ℂ) / (S : ℂ) - (1 + (((b - a) * (1 - a) / (2 * x) : ℝ) : ℂ))).re := by
        rw [Complex.sub_re, Complex.div_ofReal_re, Complex.add_re, Complex.one_re,
          Complex.ofReal_re]
      rw [← hlin, hre_eq]
      calc _ ≤ ‖Complex.kummerM (a : ℂ) (b : ℂ) ((2 * x : ℝ) : ℂ) / (S : ℂ) -
              (1 + (((b - a) * (1 - a) / (2 * x) : ℝ) : ℂ))‖ := Complex.abs_re_le_norm _
        _ ≤ C₀ * ‖((((2 * x) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)‖ := hbd
        _ ≤ |C₀| * ((2 * x) ^ 2 : ℝ)⁻¹ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
        _ = |C₀| / 4 * x ^ (-2 : ℝ) := by
            rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.rpow_neg hx.le, Real.rpow_ofNat]
            ring
    have hP_eq : (x / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp (-x) * S = L x := by
      have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
      have hG1 : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h2p : (2 : ℝ) ^ (-2 * ν) * (2 : ℝ) ^ (2 * ν) = 1 := by
        rw [← Real.rpow_add two_pos, show -2 * ν + 2 * ν = 0 by ring, Real.rpow_zero]
      have hG_rat : Real.Gamma b / Real.Gamma a =
          (2 : ℝ) ^ (2 * ν) * Real.Gamma (ν + 1) / Real.sqrt Real.pi := by
        have hdup := gamma_duplication_two_mul_add_one ν
        change Real.Gamma b * (2 : ℝ) ^ (-2 * ν) =
          Real.Gamma a * Real.Gamma (ν + 1) / Real.sqrt Real.pi at hdup
        rw [div_eq_iff hGa]
        calc Real.Gamma b = (Real.Gamma b * (2 : ℝ) ^ (-2 * ν)) * (2 : ℝ) ^ (2 * ν) := by
                rw [mul_assoc, h2p, mul_one]
          _ = (Real.Gamma a * Real.Gamma (ν + 1) / Real.sqrt Real.pi) * (2 : ℝ) ^ (2 * ν) := by
                rw [hdup]
          _ = (2 : ℝ) ^ (2 * ν) * Real.Gamma (ν + 1) / Real.sqrt Real.pi * Real.Gamma a := by
                ring
      have hpow_x : (x / 2) ^ ν * (2 * x) ^ (a - b) * (2 : ℝ) ^ (2 * ν) =
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
        rw [show a - b = -(ν + 1 / 2) by dsimp [a, b]; ring,
          Real.div_rpow hx.le zero_le_two, Real.mul_rpow zero_le_two hx.le,
          Real.rpow_neg two_pos.le, Real.rpow_neg hx.le, Real.rpow_add two_pos, Real.rpow_add hx]
        have h2ν : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
        have hxν : x ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        have h2_2ν : (2 : ℝ) ^ (2 * ν) = (2 : ℝ) ^ ν * (2 : ℝ) ^ ν := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have h2h : (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        have hxh : x ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        rw [h2_2ν, Real.rpow_neg two_pos.le, Real.rpow_neg hx.le]
        field_simp [h2ν, hxν, h2h, hxh]
      have hexp_mul : Real.exp (-x) * Real.exp (2 * x) = Real.exp x := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp [S, L]
      rw [hG_rat, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hx.le,
        Real.mul_rpow zero_le_two Real.pi_pos.le]
      calc (x / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp (-x) *
            ((2 ^ (2 * ν) * Real.Gamma (ν + 1) / Real.sqrt Real.pi) * Real.exp (2 * x) *
              (2 * x) ^ (a - b))
          = ((x / 2) ^ ν * (2 * x) ^ (a - b) * (2 : ℝ) ^ (2 * ν)) *
              (Real.exp (-x) * Real.exp (2 * x)) * (Real.sqrt Real.pi)⁻¹ := by
            field_simp [hG1, hpi]
        _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) * Real.exp x * (Real.sqrt Real.pi)⁻¹ := by
            rw [hpow_x, hexp_mul]
        _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.pi ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) *
              Real.exp x := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg Real.pi_pos.le]; ring
    have hI_eq : Real.besselI ν x = L x *
        ((Complex.kummerM (a : ℂ) (b : ℂ) ((2 * x : ℝ) : ℂ)).re / S) := by
      dsimp only [a, b]
      rw [besselI_eq_rpow_mul_exp_neg_mul_kummerM_re hν hx, ← hP_eq]; field_simp [hS_pos.ne']
    have hx_52 : x ^ (-(1 / 2 : ℝ)) * x ^ (-2 : ℝ) = x ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_add hx]; congr 1; norm_num
    rw [hI_eq]
    calc |L x * ((Complex.kummerM (a : ℂ) (b : ℂ) ((2 * x : ℝ) : ℂ)).re / S) - T x|
        = L x * |(Complex.kummerM (a : ℂ) (b : ℂ) ((2 * x : ℝ) : ℂ)).re / S -
            (1 - (4 * ν ^ 2 - 1) / (8 * x))| := by
          dsimp [T]; rw [← mul_sub, abs_mul, abs_of_pos (by dsimp [L]; positivity)]
      _ ≤ L x * (|C₀| / 4 * x ^ (-2 : ℝ)) := by gcongr
      _ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (|C₀| / 4) * x ^ (-(5 / 2 : ℝ)) * Real.exp x := by
          dsimp [L]; rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hx.le, ← hx_52]
          ring
  have hB_cont : ContinuousOn (fun x : ℝ ↦ Real.besselI ν x) (Set.Icc 1 X) := fun x hx ↦
    ((Real.continuousAt_besselI (Or.inl (by linarith [hx.1] : x ≠ 0))).comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hL_cont : ContinuousOn L (Set.Icc 1 X) := fun x hx ↦
    (((Real.continuousAt_rpow_const (2 * Real.pi * x) (-(1 / 2 : ℝ))
      (Or.inl (by have : 1 ≤ x := hx.1; positivity))).comp
        (continuous_const.mul continuous_id).continuousAt).mul
      Real.continuous_exp.continuousAt).continuousWithinAt
  have hT_cont : ContinuousOn T (Set.Icc 1 X) :=
    hL_cont.mul (continuousOn_const.sub
      (continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
        fun x hx ↦ by dsimp; have : 1 ≤ x := hx.1; positivity))
  have hpow_cont : ContinuousOn (fun x : ℝ ↦ x ^ (-(5 / 2 : ℝ))) (Set.Icc 1 X) := fun x hx ↦
    (Real.continuousAt_rpow_const x (-(5 / 2 : ℝ))
      (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hden_cont : ContinuousOn (fun x : ℝ ↦ x ^ (-(5 / 2 : ℝ)) * Real.exp x) (Set.Icc 1 X) :=
    hpow_cont.mul Real.continuous_exp.continuousOn
  have hcomp_cont : ContinuousOn
      (fun x : ℝ ↦ |Real.besselI ν x - T x| / (x ^ (-(5 / 2 : ℝ)) * Real.exp x)) (Set.Icc 1 X) :=
    (hB_cont.sub hT_cont).abs.div hden_cont
      fun x hx ↦ (mul_pos (Real.rpow_pos_of_pos (by linarith [hx.1]) _) (Real.exp_pos _)).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp_cont
  let C : ℝ := max 1 (max ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (|C₀| / 4)) M)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx1 ↦ ?_⟩
  rcases le_or_gt X x with hX | hX
  · exact (htail x hX).trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hden_pos : 0 < x ^ (-(5 / 2 : ℝ)) * Real.exp x := by positivity
    have hM' := hM x ⟨hx1, hX.le⟩
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hden_pos.le), div_le_iff₀ hden_pos] at hM'
    calc |Real.besselI ν x - T x| ≤ M * (x ^ (-(5 / 2 : ℝ)) * Real.exp x) := hM'
      _ ≤ C * (x ^ (-(5 / 2 : ℝ)) * Real.exp x) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hden_pos.le
      _ = C * x ^ (-(5 / 2 : ℝ)) * Real.exp x := by ring

/-- **Two-term large-argument asymptotic of `Real.besselI` for all `ν > -1`**:
`I_ν(x) = (2πx)^{-1/2} e^x (1 - (4ν^2 - 1)/(8x) + O(x^{-2}))` uniformly on `[1, ∞)`. -/
theorem exists_abs_besselI_sub_two_term_le {ν : ℝ} (hν : -1 < ν) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |Real.besselI ν x - (2 * Real.pi * x) ^ (-(1 / 2 : ℝ)) * Real.exp x *
          (1 - (4 * ν ^ 2 - 1) / (8 * x))| ≤
        C * x ^ (-(5 / 2 : ℝ)) * Real.exp x := by
  rcases lt_trichotomy ν (-1 / 2) with hlt | rfl | hgt
  · obtain ⟨C₁, hC₁, hbd₁⟩ := Real.exists_abs_besselI_sub_leading_le_large (ν + 1)
    obtain ⟨C₂, hC₂, hbd₂⟩ :=
      exists_abs_besselI_sub_two_term_le_of_gt (by linarith : -1 / 2 < ν + 2)
    refine ⟨2 * |ν + 1| * C₁ + C₂, by positivity, fun x hx1 ↦ ?_⟩
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hrec := Real.besselI_sub_besselI (ν + 1) hx.ne'
    rw [show ν + 1 - 1 = ν by ring, show ν + 1 + 1 = ν + 2 by ring] at hrec
    let L : ℝ := (2 * Real.pi * x) ^ (-(1 / 2 : ℝ)) * Real.exp x
    have hsplit : Real.besselI ν x - L * (1 - (4 * ν ^ 2 - 1) / (8 * x)) =
        2 * (ν + 1) / x * (Real.besselI (ν + 1) x - L) +
          (Real.besselI (ν + 2) x - L * (1 - (4 * (ν + 2) ^ 2 - 1) / (8 * x))) := by
      have hI : Real.besselI ν x =
          2 * (ν + 1) / x * Real.besselI (ν + 1) x + Real.besselI (ν + 2) x := by linarith
      rw [hI]; field_simp [hx.ne']; ring
    have hx_52 : x⁻¹ * x ^ (-(3 / 2 : ℝ)) = x ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; congr 1; norm_num
    rw [hsplit]
    calc _ ≤ (2 * |ν + 1| * x⁻¹) * |Real.besselI (ν + 1) x - L| +
            |Real.besselI (ν + 2) x - L * (1 - (4 * (ν + 2) ^ 2 - 1) / (8 * x))| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [abs_mul, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hx, div_eq_mul_inv]
      _ ≤ (2 * |ν + 1| * x⁻¹) * (C₁ * x ^ (-(3 / 2 : ℝ)) * Real.exp x) +
            C₂ * x ^ (-(5 / 2 : ℝ)) * Real.exp x := by
          gcongr
          · exact hbd₁ x hx1
          · exact hbd₂ x hx1
      _ = (2 * |ν + 1| * C₁ + C₂) * x ^ (-(5 / 2 : ℝ)) * Real.exp x := by
          rw [show (2 * |ν + 1| * x⁻¹) * (C₁ * x ^ (-(3 / 2 : ℝ)) * Real.exp x) =
              2 * |ν + 1| * C₁ * (x⁻¹ * x ^ (-(3 / 2 : ℝ))) * Real.exp x by ring, hx_52]; ring
  · refine ⟨(2 * Real.pi) ^ (-(1 / 2 : ℝ)), by positivity, fun x hx1 ↦ ?_⟩
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hlead : Real.besselI (-1 / 2) x =
        (2 * Real.pi * x) ^ (-(1 / 2 : ℝ)) * Real.exp x * (1 + Real.exp (-2 * x)) := by
      have hs : (Real.sqrt (2 * Real.pi * x))⁻¹ = (2 * Real.pi * x) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]
      have he : (Real.exp (-x))⁻¹ = Real.exp x := by rw [Real.exp_neg, inv_inv]
      calc Real.besselI (-1 / 2) x = (Real.sqrt (2 * Real.pi * x))⁻¹ * (Real.exp (-x))⁻¹ *
              (Real.sqrt (2 * Real.pi * x) * Real.exp (-x) * Real.besselI (-1 / 2) x) := by
            field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * x)).ne',
              (Real.exp_pos (-x)).ne']
        _ = _ := by rw [Real.sqrt_mul_exp_neg_mul_besselI_neg_one_half hx, hs, he]
    have hexp_le : Real.exp (-2 * x) ≤ x ^ (-2 : ℝ) := by
      have h2x2 : x ^ 2 ≤ Real.exp (2 * x) := by
        calc x ^ 2 ≤ (2 * x) ^ 2 / (2 : ℕ)! := by norm_num; nlinarith [sq_nonneg x]
          _ ≤ Real.exp (2 * x) := Real.pow_div_factorial_le_exp (2 * x) (by positivity) 2
      rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, Real.rpow_neg hx.le, Real.rpow_ofNat]
      exact inv_anti₀ (by positivity) h2x2
    rw [hlead, show 4 * (-1 / 2 : ℝ) ^ 2 - 1 = 0 by norm_num, zero_div, sub_zero, mul_one,
      show (2 * Real.pi * x) ^ (-(1 / 2 : ℝ)) * Real.exp x * (1 + Real.exp (-2 * x)) -
        (2 * Real.pi * x) ^ (-(1 / 2 : ℝ)) * Real.exp x =
        (2 * Real.pi * x) ^ (-(1 / 2 : ℝ)) * Real.exp x * Real.exp (-2 * x) by ring,
      abs_of_pos (by positivity)]
    calc _ ≤ (2 * Real.pi * x) ^ (-(1 / 2 : ℝ)) * Real.exp x * x ^ (-2 : ℝ) := by gcongr
      _ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (x ^ (-(1 / 2 : ℝ)) * x ^ (-2 : ℝ)) * Real.exp x := by
          rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hx.le]; ring
      _ = (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * x ^ (-(5 / 2 : ℝ)) * Real.exp x := by
          rw [← Real.rpow_add hx, show -(1 / 2 : ℝ) + -2 = -(5 / 2 : ℝ) by norm_num]
  · exact exists_abs_besselI_sub_two_term_le_of_gt hgt

end Papers.arxiv_2312_12895

end
