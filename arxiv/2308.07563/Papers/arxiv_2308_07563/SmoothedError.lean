module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07563.KernelDecay
public import Papers.arxiv_2308_07563.OneDimError

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Accelerated Kernel-Smoothed Convergence and Second-Order Arithmetic Averaging

This module proves the $O((\varepsilon/\eta)^{\min\{p+1, q+3\}})$ smoothed convergence theorem
for averaging kernels $K \in \mathbb{K}^{-p, q}([1, 2])$, the
$O((\varepsilon/\eta)^2)$ arithmetic-averaging theorem (`\label{thm:second_order}` and its
centered-interval corollary), the general $d$-dimensional smoothed cell-estimator and quadrature
formulas, and a concrete
periodic non-vacuity witness instantiating all hypotheses simultaneously.

## Main declarations

* `Papers.arxiv_2308_07563.smoothed_harmonic_avg_error_bound`: accelerated resonance decay
  $|S^\varepsilon(\eta) - \overline{a}| \le C \varphi(\overline{a} B \varepsilon/\eta)
  (\varepsilon/\eta)^{\min\{p+1, q+3\}}$.
* `Papers.arxiv_2308_07563.arithmetic_harmonic_avg_second_order_bound`: second-order decay
  $\left|\frac{1}{\eta}\int_\eta^{2\eta} (\rho^\varepsilon(x) - \overline{a})\,dx\right| \le
  C \varphi(\overline{a} B \varepsilon/\eta) (\varepsilon/\eta)^2$.
* `Papers.arxiv_2308_07563.centered_harmonic_avg_second_order_bound`: centered
  $[-\eta/2, \eta/2]$ second-order decay without any parity assumption on $a$.
* `Papers.arxiv_2308_07563.generalCellTensorEntry`,
  `Papers.arxiv_2308_07563.smoothedTensorEntry`,
  `Papers.arxiv_2308_07563.quadratureSmoothedTensorEntry`: $d$-dimensional cell estimator,
  smoothed average, and quadrature approximation.
* `Papers.arxiv_2308_07563.oneDimError_nonvacuity_witness`: concrete joint non-vacuity witness
  $a(s) = (2 + \cos(2\pi s))^{-1}$ and $K \in \mathbb{K}^{-p, q}([1, 2])$.

## Source correspondence

* `one_d_error.tex`,
  `\label{eq:1d_err_estimate}` (`arXiv:2308.07563v1`): `smoothed_harmonic_avg_error_bound`.
* `one_d_error.tex`, `\label{eq:simple_avg_result}` and
  `second_order_decay_proof.tex` lines 1--53 (`arXiv:2308.07563v1`):
  `arithmetic_harmonic_avg_second_order_bound`, `centered_harmonic_avg_second_order_bound`.
* `algorithm_description.tex`,
  `\label{eq:final_quad}` (`arXiv:2308.07563v1`): `generalCellTensorEntry`, `smoothedTensorEntry`,
  `quadratureSmoothedTensorEntry`, `smoothedTensorEntry_const`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_07563

open MeasureTheory Set Function Filter intervalIntegral
open scoped Topology

/-- Accelerated cell-resonance error decay (`one_d_error.tex`): for nonnegative integers $p, q$,
$K \in \mathbb{K}^{-p, q}([1, 2])$, and continuous $1$-periodic coercive $a$, there exists a
constant $C \ge 0$ (depending only on $p, q, K, \overline{a}, B$, independent of $\varepsilon$ and
$\eta$) such that whenever $\varepsilon > 0$, $\eta > 0$, and
$$\overline{a} B \left(1 + \frac{1}{p + 1}\right)^{q + 1} < \frac{\eta}{\varepsilon},$$
one has
$$\left|S^\varepsilon(\eta) - \overline{a}\right| \le
C \, \varphi\!\left(\overline{a} B \frac{\varepsilon}{\eta}\right)
\left(\frac{\varepsilon}{\eta}\right)^{\min\{p + 1, q + 3\}}.$$ -/
theorem smoothed_harmonic_avg_error_bound {p q : ℕ} {K a : ℝ → ℝ} {lam Lam : ℝ}
    (hK : IsAveragingKernel p q K) (ha : IsOneDimConductivity a lam Lam) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε η : ℝ}, 0 < ε → 0 < η →
        trueHarmonicAvg a * invFluctuationNorm a *
          (1 + 1 / ((p : ℝ) + 1)) ^ (q + 1) < η / ε →
        |smoothedHarmonicAvg K a ε η - trueHarmonicAvg a| ≤
          C * resonanceGeomFactor (trueHarmonicAvg a * invFluctuationNorm a * (ε / η)) *
            (ε / η) ^ min (p + 1) (q + 3) := by
  obtain ⟨C₁, hC₁, hdecay⟩ := averaging_kernel_decay_estimate_pos hK
  let abar := trueHarmonicAvg a
  let B := invFluctuationNorm a
  let MK := supNormIcc 1 2 K
  have habar : 0 < abar := trueHarmonicAvg_pos ha
  have hB0 : 0 ≤ B := invFluctuationNorm_nonneg ha
  have hMK0 : 0 ≤ MK := supNormIcc_nonneg one_lt_two.le hK.continuousOn
  let base_p : ℝ := 1 + 1 / ((p : ℝ) + 1)
  have hbase_gt1 : 1 < base_p := by
    dsimp only [base_p]
    have hp1 : 0 < (p : ℝ) + 1 := by positivity
    linarith [one_div_pos.mpr hp1]
  have hpow_gt1 : 1 < base_p ^ (q + 1) := one_lt_pow₀ hbase_gt1 (Nat.succ_ne_zero q)
  let α₀ : ℝ := (base_p ^ (q + 1))⁻¹
  have hα₀_pos : 0 < α₀ := inv_pos.mpr (zero_lt_one.trans hpow_gt1)
  have hα₀_lt1 : α₀ < 1 := inv_lt_one_of_one_lt₀ hpow_gt1
  have hpoly_summable : Summable (fun k : ℕ ↦ ((p + 1 + k : ℕ) : ℝ) ^ (q + 1) * α₀ ^ k) := by
    have hfull : Summable (fun n : ℕ ↦ ‖(n : ℝ) ^ (q + 1) * α₀ ^ n‖) :=
      summable_norm_pow_mul_geometric_of_norm_lt_one (q + 1)
        (by rw [Real.norm_eq_abs, abs_of_pos hα₀_pos]; exact hα₀_lt1)
    have hshift := (summable_nat_add_iff (p + 1)).mpr hfull
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦
        (α₀ ^ (p + 1))⁻¹ * ‖((k + (p + 1) : ℕ) : ℝ) ^ (q + 1) * α₀ ^ (k + (p + 1))‖)
      (hshift.mul_left _) (fun k ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), Nat.add_comm k (p + 1)]
    have hcanc : (α₀ ^ (p + 1))⁻¹ * (((p + 1 + k : ℕ) : ℝ) ^ (q + 1) * α₀ ^ (p + 1 + k)) =
        ((p + 1 + k : ℕ) : ℝ) ^ (q + 1) * α₀ ^ k := by
      rw [pow_add α₀ (p + 1) k]
      field_simp [hα₀_pos.ne']
    exact hcanc.symm.le
  let S_poly : ℝ := ∑' k : ℕ, ((p + 1 + k : ℕ) : ℝ) ^ (q + 1) * α₀ ^ k
  have hSpoly0 : 0 ≤ S_poly := tsum_nonneg (fun _ ↦ by positivity)
  let R_scale : ℝ := if B = 0 then 1 else max 1 ((abar * B)⁻¹)
  have hR_ge1 : 1 ≤ R_scale := by
    dsimp only [R_scale]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  let m₀ : ℕ := min (p + 1) (q + 3)
  let C_p1 : ℝ := C₁ * abar ^ 2 * B * (p : ℝ) ^ (q + 2) * R_scale ^ (q + 3 - m₀)
  let C_p2 : ℝ := C₁ * abar * S_poly * (abar * B) ^ (p + 1) * R_scale ^ (p + q + 3 - m₀)
  let C_p3 : ℝ := MK * abar * (abar * B) ^ (p + 1) * R_scale ^ (p + 1 - m₀)
  let C_tot : ℝ := C_p1 + C_p2 + C_p3
  have hCtot0 : 0 ≤ C_tot := by
    have hR0 : 0 ≤ R_scale := zero_le_one.trans hR_ge1
    dsimp only [C_tot, C_p1, C_p2, C_p3]
    positivity
  refine ⟨C_tot, hCtot0, ?_⟩
  intro ε η hε hη hcond
  let α := abar * B * (ε / η)
  have hα0 : 0 ≤ α := by positivity
  have hcond_simple : abar * B < η / ε := by
    calc abar * B = abar * B * 1 := (mul_one _).symm
      _ ≤ abar * B * base_p ^ (q + 1) :=
          mul_le_mul_of_nonneg_left hpow_gt1.le (mul_nonneg habar.le hB0)
      _ < η / ε := hcond
  have hα_lt_α₀ : α < α₀ := by
    have hmul : α * base_p ^ (q + 1) < 1 := by
      calc α * base_p ^ (q + 1)
          = (abar * B * base_p ^ (q + 1)) * (ε / η) := by dsimp only [α]; ring
        _ < (η / ε) * (ε / η) := mul_lt_mul_of_pos_right hcond (div_pos hε hη)
        _ = 1 := by field_simp [hε.ne', hη.ne']
    have hpow_pos : 0 < base_p ^ (q + 1) := zero_lt_one.trans hpow_gt1
    calc α = (α * base_p ^ (q + 1)) * (base_p ^ (q + 1))⁻¹ := by field_simp [hpow_pos.ne']
      _ < 1 * (base_p ^ (q + 1))⁻¹ := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hpow_pos)
      _ = α₀ := one_mul _
  have hα_lt1 : α < 1 := hα_lt_α₀.trans hα₀_lt1
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  have hφ_ge1 : 1 ≤ resonanceGeomFactor α := by
    rw [resonanceGeomFactor_apply]
    exact (one_le_inv₀ h1α_pos).mpr (by linarith)
  have hφ_pos : 0 < resonanceGeomFactor α := zero_lt_one.trans_le hφ_ge1
  rcases eq_or_lt_of_le hB0 with hB_zero | hB_pos
  · have hq0 : ∀ u : ℝ, invFluctuationPrimitive a u = 0 := by
      intro u
      have hle : |invFluctuationPrimitive a u| ≤ abar * B :=
        abs_invFluctuationPrimitive_le ha u
      rw [← hB_zero, mul_zero] at hle
      exact abs_nonpos_iff.mp hle
    have hser := weighted_harmonic_avg_series hK.continuousOn hK.integral_eq_one ha hε hcond_simple
    rw [← smoothedHarmonicAvg_def] at hser
    have hzero_terms : (fun k : ℕ ↦
        ∫ x in η..(2 * η), rescaledKernel K η x *
          (trueHarmonicAvg a * (-(ε / x) * invFluctuationPrimitive a (x / ε)) ^ (k + 1))) =
        fun _ ↦ 0 := by
      ext k
      simp [hq0]
    rw [hzero_terms] at hser
    have hdiff0 : smoothedHarmonicAvg K a ε η - trueHarmonicAvg a = 0 :=
      hser.unique hasSum_zero
    rw [hdiff0, abs_zero]
    positivity
  · have hratio_le_R : ε / η ≤ R_scale := by
      have hp_ab : 0 < abar * B := mul_pos habar hB_pos
      have hlt : ε / η < (abar * B)⁻¹ := by
        have h1 : (abar * B) * (ε / η) < 1 := hα_lt1
        calc ε / η = ((abar * B) * (ε / η)) * (abar * B)⁻¹ := by field_simp [hp_ab.ne']
          _ < 1 * (abar * B)⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hp_ab)
          _ = (abar * B)⁻¹ := one_mul _
      have hb_ne : B ≠ 0 := hB_pos.ne'
      dsimp only [R_scale]
      simp only [hb_ne, ↓reduceIte]
      exact hlt.le.trans (le_max_right _ _)
    have hpow_m₀ : ∀ m : ℕ, m₀ ≤ m →
        (ε / η) ^ m ≤ R_scale ^ (m - m₀) * (ε / η) ^ m₀ := by
      intro m hm
      have hsplit_m : m = (m - m₀) + m₀ := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [hsplit_m, pow_add]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (div_nonneg hε.le hη.le) hratio_le_R (m - m₀)
    have hser := weighted_harmonic_avg_series hK.continuousOn hK.integral_eq_one ha hε hcond_simple
    rw [← smoothedHarmonicAvg_def] at hser
    let g_fluc : ℝ → ℝ := fun s ↦ (a s)⁻¹ - unitPeriodMean (fun t ↦ (a t)⁻¹)
    have hg_cont : Continuous g_fluc := ha.continuous_inv.sub continuous_const
    have hg_per : Periodic g_fluc 1 := fun s ↦ by simp [g_fluc, ha.periodic s]
    have hg_mean : unitPeriodMean g_fluc = 0 := by
      rw [unitPeriodMean_def]
      simp only [g_fluc]
      rw [intervalIntegral.integral_sub (ha.continuous_inv.intervalIntegrable 0 1)
        intervalIntegrable_const]
      simp [unitPeriodMean_def]
    let G : ℕ → ℝ → ℝ := fun r u ↦ (∫ s in (0 : ℝ)..u, g_fluc s) ^ r
    have hG_cont : ∀ r : ℕ, Continuous (G r) := fun r ↦
      (intervalIntegral.continuous_primitive (fun c d ↦ hg_cont.intervalIntegrable c d) 0).pow r
    have hG_per : ∀ r : ℕ, Periodic (G r) 1 := by
      intro r u
      have hpG := periodic_primitive_of_unitPeriodMean_zero hg_cont hg_per hg_mean u
      dsimp only at hpG
      dsimp only [G]
      rw [hpG]
    have hG_sup : ∀ r : ℕ, supNormR (G r) ≤ B ^ r := by
      intro r
      refine supNormR_le_of_forall_abs_le (fun u ↦ ?_)
      dsimp only [G, B]
      rw [abs_pow, invFluctuationNorm_def]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_integral_zero_to_le_supNormR hg_cont hg_per hg_mean u) r
    let maj : ℕ → ℝ := fun k ↦
      if k + 1 ≤ p then
        C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1)
      else
        C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1) +
          MK * abar * α ^ (k + 1)
    have hterm_le_maj : ∀ k : ℕ,
        ‖∫ x in η..(2 * η), rescaledKernel K η x *
          (trueHarmonicAvg a * (-(ε / x) * invFluctuationPrimitive a (x / ε)) ^ (k + 1))‖ ≤
          maj k := by
      intro k
      set r := k + 1
      have hr1 : 1 ≤ r := Nat.succ_pos k
      have heq_ups : (∫ x in η..(2 * η), rescaledKernel K η x *
          (trueHarmonicAvg a * (-(ε / x) * invFluctuationPrimitive a (x / ε)) ^ r)) =
          (-1 : ℝ) ^ r * abar ^ (r + 1) * ε ^ r * upsilonIntegral K (G r) ε r η := by
        rw [upsilonIntegral_def, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
        rw [uIcc_of_le (by linarith)] at hx
        have hx_ne : x ≠ 0 := (hη.trans_le hx.1).ne'
        dsimp only [G, g_fluc]
        rw [invFluctuationPrimitive_def]
        change rescaledKernel K η x *
            (abar * (-(ε / x) * (abar * ∫ s in (0 : ℝ)..(x / ε), g_fluc s)) ^ r) =
          (-1 : ℝ) ^ r * abar ^ (r + 1) * ε ^ r *
            (rescaledKernel K η x * (x ^ r)⁻¹ * (∫ s in (0 : ℝ)..(x / ε), g_fluc s) ^ r)
        have hpow_z : (-(ε / x) * (abar * ∫ s in (0 : ℝ)..(x / ε), g_fluc s)) ^ r =
            (-1 : ℝ) ^ r * ε ^ r * (x ^ r)⁻¹ * abar ^ r *
              (∫ s in (0 : ℝ)..(x / ε), g_fluc s) ^ r := by
          calc (-(ε / x) * (abar * ∫ s in (0 : ℝ)..(x / ε), g_fluc s)) ^ r
              = ((-1 : ℝ) * ε * x⁻¹ * abar * ∫ s in (0 : ℝ)..(x / ε), g_fluc s) ^ r := by
                congr 1; rw [div_eq_mul_inv]; ring
            _ = (-1 : ℝ) ^ r * ε ^ r * (x ^ r)⁻¹ * abar ^ r *
                  (∫ s in (0 : ℝ)..(x / ε), g_fluc s) ^ r := by
                simp only [mul_pow, inv_pow]
        rw [hpow_z, pow_succ abar r]
        ring
      rw [Real.norm_eq_abs, heq_ups, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_pos (pow_pos habar (r + 1)), abs_of_pos (pow_pos hε r)]
      have hd := hdecay hε hη hr1 (hG_cont r) (hG_per r)
      have hα_r : abar ^ (r + 1) * ε ^ r * (B ^ r * (η ^ r)⁻¹) = abar * α ^ r := by
        dsimp only [α]
        rw [pow_succ abar r, mul_pow, div_pow, div_eq_mul_inv]
        ring
      dsimp only [maj]
      change abar ^ (r + 1) * ε ^ r * |upsilonIntegral K (G r) ε r η| ≤ _
      split_ifs at hd ⊢ with hrp
      · calc abar ^ (r + 1) * ε ^ r * |upsilonIntegral K (G r) ε r η|
            ≤ abar ^ (r + 1) * ε ^ r *
                (C₁ * supNormR (G r) * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) * (η ^ r)⁻¹) :=
              mul_le_mul_of_nonneg_left hd (by positivity)
          _ ≤ abar ^ (r + 1) * ε ^ r *
                (C₁ * B ^ r * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) * (η ^ r)⁻¹) := by
              gcongr
              exact hG_sup r
          _ = C₁ * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) *
                (abar ^ (r + 1) * ε ^ r * (B ^ r * (η ^ r)⁻¹)) := by ring
          _ = C₁ * abar * (ε / η) ^ (q + 2) * (r : ℝ) ^ (q + 1) * α ^ r := by
              rw [hα_r]; ring
      · have hmean_le : |unitPeriodMean (G r)| ≤ B ^ r :=
          (abs_unitPeriodMean_le_supNormR (hG_cont r) (hG_per r)).trans (hG_sup r)
        calc abar ^ (r + 1) * ε ^ r * |upsilonIntegral K (G r) ε r η|
            ≤ abar ^ (r + 1) * ε ^ r *
                (C₁ * supNormR (G r) * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) * (η ^ r)⁻¹ +
                  |unitPeriodMean (G r)| * MK * (η ^ r)⁻¹) :=
              mul_le_mul_of_nonneg_left hd (by positivity)
          _ ≤ abar ^ (r + 1) * ε ^ r *
                (C₁ * B ^ r * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) * (η ^ r)⁻¹ +
                  B ^ r * MK * (η ^ r)⁻¹) := by
              gcongr
              exact hG_sup r
          _ = C₁ * (r : ℝ) ^ (q + 1) * (ε / η) ^ (q + 2) *
                (abar ^ (r + 1) * ε ^ r * (B ^ r * (η ^ r)⁻¹)) +
                MK * (abar ^ (r + 1) * ε ^ r * (B ^ r * (η ^ r)⁻¹)) := by ring
          _ = C₁ * abar * (ε / η) ^ (q + 2) * (r : ℝ) ^ (q + 1) * α ^ r +
                MK * abar * α ^ r := by
              rw [hα_r]; ring
    let maj1 : ℕ → ℝ := fun k ↦
      if k < p then
        C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1)
      else 0
    let maj2 : ℕ → ℝ := fun k ↦
      if k < p then 0
      else C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1)
    let maj3 : ℕ → ℝ := fun k ↦
      if k < p then 0 else MK * abar * α ^ (k + 1)
    have hmaj_eq : maj = fun k ↦ maj1 k + maj2 k + maj3 k := by
      ext k
      dsimp only [maj, maj1, maj2, maj3]
      by_cases hkp : k < p
      · have hle : k + 1 ≤ p := hkp
        simp [hkp, hle]
      · have hnle : ¬ (k + 1 ≤ p) := by omega
        simp [hkp, hnle]
    have hsum1_val : ∑ k ∈ Finset.range p, maj1 k =
        ∑ k ∈ Finset.range p,
          C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1) := by
      refine Finset.sum_congr rfl (fun k hk ↦ ?_)
      rw [Finset.mem_range] at hk
      simp [maj1, hk]
    have hsum1' : HasSum maj1 (∑ k ∈ Finset.range p,
        C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1)) := by
      rw [← hsum1_val]
      exact hasSum_sum_of_ne_finset_zero (fun k hk ↦ by
        rw [Finset.mem_range] at hk; simp [maj1, hk])
    have hbound1 : (∑ k ∈ Finset.range p,
          C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1)) ≤
        C_p1 * resonanceGeomFactor α * (ε / η) ^ m₀ := by
      have hterm_b1 : ∀ k ∈ Finset.range p,
          C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1) ≤
            C₁ * abar ^ 2 * B * (p : ℝ) ^ (q + 1) * (ε / η) ^ (q + 3) := by
        intro k hk
        have hkp : k + 1 ≤ p := Finset.mem_range.mp hk
        have hk_pow : ((k + 1 : ℕ) : ℝ) ^ (q + 1) ≤ (p : ℝ) ^ (q + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hkp) (q + 1)
        have hα_pow : α ^ (k + 1) ≤ α := by
          rw [pow_succ' α k]
          calc α * α ^ k ≤ α * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ hα0 hα_lt1.le) hα0
            _ = α := mul_one α
        calc C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1)
            ≤ C₁ * abar * (ε / η) ^ (q + 2) * (p : ℝ) ^ (q + 1) * α := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hk_pow (by positivity))
                hα_pow (by positivity) (by positivity)
          _ = C₁ * abar ^ 2 * B * (p : ℝ) ^ (q + 1) * (ε / η) ^ (q + 3) := by
              dsimp only [α]; rw [pow_succ (ε / η) (q + 2)]; ring
      have hsum_le1 : (∑ k ∈ Finset.range p,
            C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1)) ≤
          C₁ * abar ^ 2 * B * (p : ℝ) ^ (q + 2) * (ε / η) ^ (q + 3) := by
        calc (∑ k ∈ Finset.range p,
              C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1))
            ≤ ∑ _ ∈ Finset.range p,
                (C₁ * abar ^ 2 * B * (p : ℝ) ^ (q + 1) * (ε / η) ^ (q + 3)) :=
              Finset.sum_le_sum hterm_b1
          _ = C₁ * abar ^ 2 * B * (p : ℝ) ^ (q + 2) * (ε / η) ^ (q + 3) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ (p : ℝ) (q + 1)]
              ring
      have hm_le : m₀ ≤ q + 3 := min_le_right _ _
      calc (∑ k ∈ Finset.range p,
            C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1))
          ≤ C₁ * abar ^ 2 * B * (p : ℝ) ^ (q + 2) *
              (R_scale ^ (q + 3 - m₀) * (ε / η) ^ m₀) :=
            hsum_le1.trans (mul_le_mul_of_nonneg_left (hpow_m₀ (q + 3) hm_le) (by positivity))
        _ = C_p1 * 1 * (ε / η) ^ m₀ := by dsimp only [C_p1]; ring
        _ ≤ C_p1 * resonanceGeomFactor α * (ε / η) ^ m₀ := by
            have hCp1_0 : 0 ≤ C_p1 := by
              have hR0 : 0 ≤ R_scale := zero_le_one.trans hR_ge1
              dsimp only [C_p1]; positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_ge1 hCp1_0)
              (by positivity)
    have hmaj2_shift : Summable maj2 ∧
        ∑' k : ℕ, maj2 k ≤ C_p2 * resonanceGeomFactor α * (ε / η) ^ m₀ := by
      have hshift_eq : ∀ j : ℕ, maj2 (j + p) =
          C₁ * abar * (ε / η) ^ (q + 2) * α ^ (p + 1) *
            (((p + 1 + j : ℕ) : ℝ) ^ (q + 1) * α ^ j) := by
        intro j
        have hnp : ¬ (j + p < p) := by omega
        dsimp only [maj2]
        simp only [hnp, ↓reduceIte]
        have h1 : j + p + 1 = p + 1 + j := by omega
        rw [h1, pow_add α (p + 1) j]
        ring
      have hdom : ∀ j : ℕ, ‖C₁ * abar * (ε / η) ^ (q + 2) * α ^ (p + 1) *
          (((p + 1 + j : ℕ) : ℝ) ^ (q + 1) * α ^ j)‖ ≤
          C₁ * abar * (ε / η) ^ (q + 2) * α ^ (p + 1) *
            (((p + 1 + j : ℕ) : ℝ) ^ (q + 1) * α₀ ^ j) := by
        intro j
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα0 hα_lt_α₀.le j) (by positivity)
      have hsh_sum : Summable (fun j : ℕ ↦ maj2 (j + p)) := by
        refine Summable.of_norm_bounded
          (hpoly_summable.mul_left (C₁ * abar * (ε / η) ^ (q + 2) * α ^ (p + 1))) (fun j ↦ ?_)
        rw [hshift_eq j]
        exact hdom j
      have hmaj2_sum : Summable maj2 := (summable_nat_add_iff p).mp hsh_sum
      refine ⟨hmaj2_sum, ?_⟩
      have hzero_init : ∑ k ∈ Finset.range p, maj2 k = 0 := by
        refine Finset.sum_eq_zero (fun k hk ↦ ?_)
        rw [Finset.mem_range] at hk
        simp [maj2, hk]
      have htsum_sh := (hmaj2_sum.sum_add_tsum_nat_add p).symm
      rw [hzero_init, zero_add] at htsum_sh
      have hle_tsum : ∑' j : ℕ, maj2 (j + p) ≤
          C₁ * abar * (ε / η) ^ (q + 2) * α ^ (p + 1) * S_poly := by
        have h1 := tsum_of_norm_bounded (f := fun j : ℕ ↦ maj2 (j + p))
          ((hpoly_summable.hasSum).mul_left (C₁ * abar * (ε / η) ^ (q + 2) * α ^ (p + 1)))
          (fun j ↦ by rw [hshift_eq j]; exact hdom j)
        rw [Real.norm_eq_abs] at h1
        exact (le_abs_self _).trans h1
      rw [htsum_sh]
      have hid_pow : C₁ * abar * (ε / η) ^ (q + 2) * α ^ (p + 1) * S_poly =
          C₁ * abar * S_poly * (abar * B) ^ (p + 1) * (ε / η) ^ (p + q + 3) := by
        dsimp only [α]
        rw [mul_pow (abar * B) (ε / η) (p + 1)]
        have hpq : (ε / η) ^ (q + 2) * (ε / η) ^ (p + 1) = (ε / η) ^ (p + q + 3) := by
          rw [← pow_add]
          congr 1; omega
        calc C₁ * abar * (ε / η) ^ (q + 2) * ((abar * B) ^ (p + 1) * (ε / η) ^ (p + 1)) * S_poly
            = C₁ * abar * S_poly * (abar * B) ^ (p + 1) *
                ((ε / η) ^ (q + 2) * (ε / η) ^ (p + 1)) := by ring
          _ = C₁ * abar * S_poly * (abar * B) ^ (p + 1) * (ε / η) ^ (p + q + 3) := by rw [hpq]
      rw [hid_pow] at hle_tsum
      have hm_le : m₀ ≤ p + q + 3 := (min_le_left _ _).trans (by omega)
      have hCp2_0 : 0 ≤ C_p2 := by
        have hR0 : 0 ≤ R_scale := zero_le_one.trans hR_ge1
        dsimp only [C_p2]; positivity
      calc ∑' j : ℕ, maj2 (j + p)
          ≤ C₁ * abar * S_poly * (abar * B) ^ (p + 1) *
              (R_scale ^ (p + q + 3 - m₀) * (ε / η) ^ m₀) :=
            hle_tsum.trans (mul_le_mul_of_nonneg_left (hpow_m₀ (p + q + 3) hm_le) (by positivity))
        _ = C_p2 * 1 * (ε / η) ^ m₀ := by dsimp only [C_p2]; ring
        _ ≤ C_p2 * resonanceGeomFactor α * (ε / η) ^ m₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_ge1 hCp2_0) (by positivity)
    have hmaj3_shift : Summable maj3 ∧
        ∑' k : ℕ, maj3 k ≤ C_p3 * resonanceGeomFactor α * (ε / η) ^ m₀ := by
      have hshift_eq : ∀ j : ℕ, maj3 (j + p) = MK * abar * α ^ (p + 1) * α ^ j := by
        intro j
        have hnp : ¬ (j + p < p) := by omega
        dsimp only [maj3]
        simp only [hnp, ↓reduceIte]
        have h1 : j + p + 1 = (p + 1) + j := by omega
        rw [h1, pow_add α (p + 1) j]
        ring
      have hsh_hasSum : HasSum (fun j : ℕ ↦ maj3 (j + p))
          (MK * abar * α ^ (p + 1) * (1 - α)⁻¹) := by
        have hg := (hasSum_geometric_of_lt_one hα0 hα_lt1).mul_left (MK * abar * α ^ (p + 1))
        simpa [hshift_eq] using hg
      have hmaj3_sum : Summable maj3 := (summable_nat_add_iff p).mp hsh_hasSum.summable
      refine ⟨hmaj3_sum, ?_⟩
      have hzero_init : ∑ k ∈ Finset.range p, maj3 k = 0 := by
        refine Finset.sum_eq_zero (fun k hk ↦ ?_)
        rw [Finset.mem_range] at hk
        simp [maj3, hk]
      have htsum_sh := (hmaj3_sum.sum_add_tsum_nat_add p).symm
      rw [hzero_init, zero_add, hsh_hasSum.tsum_eq] at htsum_sh
      rw [htsum_sh]
      have hid_pow : MK * abar * α ^ (p + 1) * (1 - α)⁻¹ =
          MK * abar * (abar * B) ^ (p + 1) * resonanceGeomFactor α * (ε / η) ^ (p + 1) := by
        rw [resonanceGeomFactor_apply]
        dsimp only [α]
        rw [mul_pow]
        ring
      rw [hid_pow]
      have hm_le : m₀ ≤ p + 1 := min_le_left _ _
      calc MK * abar * (abar * B) ^ (p + 1) * resonanceGeomFactor α * (ε / η) ^ (p + 1)
          ≤ MK * abar * (abar * B) ^ (p + 1) * resonanceGeomFactor α *
              (R_scale ^ (p + 1 - m₀) * (ε / η) ^ m₀) :=
            mul_le_mul_of_nonneg_left (hpow_m₀ (p + 1) hm_le) (by positivity)
        _ = C_p3 * resonanceGeomFactor α * (ε / η) ^ m₀ := by dsimp only [C_p3]; ring
    have hmaj_hasSum : HasSum maj
        ((∑ k ∈ Finset.range p,
            C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1)) +
          (∑' k : ℕ, maj2 k) + ∑' k : ℕ, maj3 k) := by
      rw [hmaj_eq]
      exact (hsum1'.add hmaj2_shift.1.hasSum).add hmaj3_shift.1.hasSum
    have hnorm_tot := hser.norm_le_of_bounded hmaj_hasSum hterm_le_maj
    rw [Real.norm_eq_abs] at hnorm_tot
    calc |smoothedHarmonicAvg K a ε η - trueHarmonicAvg a|
        ≤ (∑ k ∈ Finset.range p,
              C₁ * abar * (ε / η) ^ (q + 2) * ((k + 1 : ℕ) : ℝ) ^ (q + 1) * α ^ (k + 1)) +
            (∑' k : ℕ, maj2 k) + ∑' k : ℕ, maj3 k := hnorm_tot
      _ ≤ C_p1 * resonanceGeomFactor α * (ε / η) ^ m₀ +
            C_p2 * resonanceGeomFactor α * (ε / η) ^ m₀ +
            C_p3 * resonanceGeomFactor α * (ε / η) ^ m₀ :=
          add_le_add (add_le_add hbound1 hmaj2_shift.2) hmaj3_shift.2
      _ = C_tot * resonanceGeomFactor α * (ε / η) ^ m₀ := by dsimp only [C_tot]; ring

/-! ### Second-order decay for simple arithmetic averaging -/

/-- Second-order arithmetic averaging error bound (`one_d_error.tex`;
`second_order_decay_proof.tex`, lines 1--53): for any continuous
$1$-periodic coercive even conductivity $a$ ($a(-s) = a(s)$, Section 3.1 standing parity
assumption `one_d_error.tex:33`), there exists an explicit constant $C \ge 0$ depending only on
$\overline{a}$ and $B$ ($C = 2 \overline{a}^2 B + \overline{a}^3 B^2$) such that whenever
$\varepsilon > 0$ and $\eta / \varepsilon > \overline{a} B$,
$$\left|\frac{1}{\eta} \int_\eta^{2\eta} (\rho^\varepsilon(x) - \overline{a})\,dx\right| \le
C \, \varphi\!\left(\overline{a} B \frac{\varepsilon}{\eta}\right)
\left(\frac{\varepsilon}{\eta}\right)^2.$$ -/
theorem arithmetic_harmonic_avg_second_order_bound {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) (heven : ∀ s : ℝ, a (-s) = a s) :
    let C := 2 * trueHarmonicAvg a ^ 2 * invFluctuationNorm a +
      trueHarmonicAvg a ^ 3 * invFluctuationNorm a ^ 2
    0 ≤ C ∧
      ∀ {ε η : ℝ}, 0 < ε → trueHarmonicAvg a * invFluctuationNorm a < η / ε →
        |(1 / η) * ∫ x in η..(2 * η), (incorrectHarmonicAvg a ε x - trueHarmonicAvg a)| ≤
          C * resonanceGeomFactor (trueHarmonicAvg a * invFluctuationNorm a * (ε / η)) *
            (ε / η) ^ 2 := by
  intro C
  let abar := trueHarmonicAvg a
  let B := invFluctuationNorm a
  have habar : 0 < abar := trueHarmonicAvg_pos ha
  have hB0 : 0 ≤ B := invFluctuationNorm_nonneg ha
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨hC0, ?_⟩
  intro ε η hε hcond
  have hηε_pos : 0 < η / ε := (mul_nonneg habar.le hB0).trans_lt hcond
  have hη : 0 < η := by
    have h := mul_pos hηε_pos hε
    rwa [div_mul_cancel₀ η hε.ne'] at h
  let α := abar * B * (ε / η)
  have hα0 : 0 ≤ α := by positivity
  have hα_lt1 : α < 1 := by
    dsimp only [α]
    calc abar * B * (ε / η) < (η / ε) * (ε / η) := mul_lt_mul_of_pos_right hcond (div_pos hε hη)
      _ = 1 := by field_simp [hε.ne', hη.ne']
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  have hφ_ge1 : 1 ≤ resonanceGeomFactor α := by
    rw [resonanceGeomFactor_apply]
    exact (one_le_inv₀ h1α_pos).mpr (by linarith)
  have h1_mass : ∫ _ in (1 : ℝ)..2, (1 : ℝ) = 1 := by norm_num
  have hser := weighted_harmonic_avg_series continuousOn_const h1_mass ha hε hcond
  have hlhs_eq : (∫ x in η..(2 * η), rescaledKernel (fun _ ↦ (1 : ℝ)) η x *
        incorrectHarmonicAvg a ε x) - trueHarmonicAvg a =
      (1 / η) * ∫ x in η..(2 * η), (incorrectHarmonicAvg a ε x - trueHarmonicAvg a) := by
    have hrho_cont : ContinuousOn (incorrectHarmonicAvg a ε) (uIcc η (2 * η)) := by
      have hfn : incorrectHarmonicAvg a ε =
          fun x ↦ ((ε / x) * ∫ s in (0 : ℝ)..(x / ε), (a s)⁻¹)⁻¹ :=
        funext (incorrectHarmonicAvg_def a ε)
      rw [hfn, uIcc_of_le (by linarith)]
      refine ContinuousOn.inv₀ ?_ ?_
      · have hdiv_c : ContinuousOn (fun x ↦ ε / x) (Icc η (2 * η)) :=
          continuousOn_const.div continuousOn_id (s := Icc η (2 * η))
            (fun x hx ↦ (hη.trans_le hx.1).ne')
        exact hdiv_c.mul (((intervalIntegral.continuous_primitive
          (fun c d ↦ ha.continuous_inv.intervalIntegrable c d) 0).comp
          (continuous_id.div_const ε)).continuousOn)
      · intro x hx h0
        have hx_pos : 0 < x := hη.trans_le hx.1
        have hpos_rho : 0 < incorrectHarmonicAvg a ε x := by
          rw [incorrectHarmonicAvg_eq_inv_one_sub ha hx_pos hε]
          exact mul_pos habar (inv_pos.mpr (by
            have hz_le : |-(ε / x) * invFluctuationPrimitive a (x / ε)| ≤ α := by
              rw [neg_mul, abs_neg, abs_mul, abs_of_pos (div_pos hε hx_pos)]
              calc (ε / x) * |invFluctuationPrimitive a (x / ε)|
                  ≤ (ε / η) * (abar * B) :=
                    mul_le_mul (div_le_div_of_nonneg_left hε.le hη hx.1)
                      (abs_invFluctuationPrimitive_le ha (x / ε)) (abs_nonneg _)
                      (div_nonneg hε.le hη.le)
                _ = α := by dsimp only [α]; ring
            linarith [le_abs_self (-(ε / x) * invFluctuationPrimitive a (x / ε)), hz_le]))
        rw [incorrectHarmonicAvg_def, h0, inv_zero] at hpos_rho
        exact lt_irrefl 0 hpos_rho
    simp only [rescaledKernel_apply, mul_one]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hrho_cont.intervalIntegrable intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hη.ne']
    ring
  rw [hlhs_eq] at hser
  let term : ℕ → ℝ := fun k ↦
    ∫ x in η..(2 * η), rescaledKernel (fun _ ↦ (1 : ℝ)) η x *
      (trueHarmonicAvg a * (-(ε / x) * invFluctuationPrimitive a (x / ε)) ^ (k + 1))
  change HasSum term
    ((1 / η) * ∫ x in η..(2 * η), (incorrectHarmonicAvg a ε x - trueHarmonicAvg a)) at hser
  -- Step 1: bound `|term 0|` using oddness of `q`.
  let q_fn := invFluctuationPrimitive a
  have hq_cont : Continuous q_fn := continuous_invFluctuationPrimitive ha
  have hq_per : Periodic q_fn 1 := periodic_invFluctuationPrimitive ha
  have hq_odd : ∀ u : ℝ, q_fn (-u) = -q_fn u := by
    intro u
    dsimp only [q_fn]
    rw [invFluctuationPrimitive_def, invFluctuationPrimitive_def]
    have hg_even : ∀ s : ℝ,
        (a (-s))⁻¹ - unitPeriodMean (fun t ↦ (a t)⁻¹) =
          (a s)⁻¹ - unitPeriodMean (fun t ↦ (a t)⁻¹) := by
      intro s; rw [heven s]
    rw [odd_primitive_of_even hg_even u, mul_neg]
  have hq_mean0 : unitPeriodMean q_fn = 0 :=
    unitPeriodMean_eq_zero_of_periodic_odd hq_cont hq_per hq_odd
  let Q := zeroMeanPrimitive q_fn 1
  have hQ_cont : Continuous Q := continuous_zeroMeanPrimitive hq_cont 1
  have hQ_per : Periodic Q 1 := periodic_zeroMeanPrimitive_one hq_cont hq_per hq_mean0
  have hQ_deriv : ∀ u : ℝ, HasDerivAt Q (q_fn u) u := fun u ↦
    (hasDerivAt_zeroMeanPrimitive_succ hq_cont 0 u).congr_deriv
      (congrFun (zeroMeanPrimitive_zero q_fn) u)
  have hQ_sup : ∀ u : ℝ, |Q u| ≤ abar * B := by
    intro u
    have h1 := abs_le_supNormR_of_periodic hQ_cont hQ_per u
    have h2 := supNormR_zeroMeanPrimitive_one_le hq_cont hq_per hq_mean0
    have h3 : supNormR q_fn ≤ abar * B :=
      supNormR_le_of_forall_abs_le (abs_invFluctuationPrimitive_le ha)
    exact h1.trans (h2.trans h3)
  let δ := η / ε
  have hδ0 : 0 < δ := hηε_pos
  have hterm0_bound : |term 0| ≤ 2 * abar ^ 2 * B * (ε / η) ^ 2 := by
    have ht0_eq : term 0 = -(abar / δ) * ∫ u in δ..(2 * δ), u⁻¹ * q_fn u := by
      dsimp only [term]
      simp only [rescaledKernel_apply, mul_one, zero_add, pow_one]
      have hsub := intervalIntegral.integral_comp_div (a := η) (b := 2 * η)
        (fun u ↦ (1 / η) * (abar * (-(u⁻¹) * q_fn u))) hε.ne'
      have hd1 : η / ε = δ := rfl
      have hd2 : 2 * η / ε = 2 * δ := by dsimp only [δ]; ring
      rw [hd1, hd2, smul_eq_mul] at hsub
      have hcongr : (∫ x in η..(2 * η), (1 / η) * (abar * (-(ε / x) * q_fn (x / ε)))) =
          ∫ x in η..(2 * η), (1 / η) * (abar * (-((x / ε)⁻¹) * q_fn (x / ε))) := by
        refine intervalIntegral.integral_congr (fun x _ ↦ ?_)
        rw [inv_div]
      rw [hcongr, hsub, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.integral_congr (fun u _ ↦ ?_))
      dsimp only [δ, abar]
      field_simp [hη.ne', hε.ne']
    have hibp : (∫ u in δ..(2 * δ), u⁻¹ * q_fn u) =
        (2 * δ)⁻¹ * Q (2 * δ) - δ⁻¹ * Q δ + ∫ u in δ..(2 * δ), (u ^ 2)⁻¹ * Q u := by
      have hu_cont : ContinuousOn (fun u : ℝ ↦ u⁻¹) (uIcc δ (2 * δ)) := by
        rw [uIcc_of_le (by linarith)]
        exact (continuousOn_id' (Icc δ (2 * δ))).inv₀ (fun u hu ↦ (hδ0.trans_le hu.1).ne')
      have hu_d : ∀ u ∈ Ioo (min δ (2 * δ)) (max δ (2 * δ)),
          HasDerivAt (fun t : ℝ ↦ t⁻¹) (-((u ^ 2)⁻¹)) u := by
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        intro u hu
        exact hasDerivAt_inv (hδ0.trans hu.1).ne'
      have hv_d : ∀ u ∈ Ioo (min δ (2 * δ)) (max δ (2 * δ)), HasDerivAt Q (q_fn u) u :=
        fun u _ ↦ hQ_deriv u
      have hu'_cont : ContinuousOn (fun u : ℝ ↦ -((u ^ 2)⁻¹)) (uIcc δ (2 * δ)) := by
        rw [uIcc_of_le (by linarith)]
        exact (((continuousOn_id' (Icc δ (2 * δ))).pow 2).inv₀
          (fun u hu ↦ pow_ne_zero 2 (hδ0.trans_le hu.1).ne')).neg
      have hst := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        hu_cont hQ_cont.continuousOn hu_d hv_d
        hu'_cont.intervalIntegrable (hq_cont.intervalIntegrable δ (2 * δ))
      have hneg_pull : (∫ x in δ..(2 * δ), -((x ^ 2)⁻¹) * Q x) =
          -∫ x in δ..(2 * δ), (x ^ 2)⁻¹ * Q x := by
        have heq : (fun x ↦ -((x ^ 2)⁻¹) * Q x) = fun x ↦ -((x ^ 2)⁻¹ * Q x) := by ext x; ring
        rw [heq, intervalIntegral.integral_neg]
      rw [hneg_pull, sub_neg_eq_add] at hst
      exact hst
    have hint_inv_sq : ∫ u in δ..(2 * δ), (u ^ 2)⁻¹ = (2 * δ)⁻¹ := by
      have hd : ∀ u ∈ uIcc δ (2 * δ), HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) ((u ^ 2)⁻¹) u := by
        rw [uIcc_of_le (by linarith)]
        intro u hu
        exact ((hasDerivAt_inv (hδ0.trans_le hu.1).ne').neg).congr_deriv (neg_neg _)
      have hc : ContinuousOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (uIcc δ (2 * δ)) := by
        rw [uIcc_of_le (by linarith)]
        exact ((continuousOn_id' (Icc δ (2 * δ))).pow 2).inv₀
          (fun u hu ↦ pow_ne_zero 2 (hδ0.trans_le hu.1).ne')
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
      field_simp [hδ0.ne']
      ring
    have hint_Q_bound : |∫ u in δ..(2 * δ), (u ^ 2)⁻¹ * Q u| ≤ (2 * δ)⁻¹ * (abar * B) := by
      have hnonneg_g : ∀ u ∈ Ioc δ (2 * δ), 0 ≤ (u ^ 2)⁻¹ * (abar * B) :=
        fun u _ ↦ by positivity
      have hdom_Q : ∀ᵐ u ∂volume, u ∈ Ioc δ (2 * δ) →
          ‖(u ^ 2)⁻¹ * Q u‖ ≤ (u ^ 2)⁻¹ * (abar * B) := by
        refine Eventually.of_forall (fun u hu ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos (hδ0.trans hu.1) 2))]
        exact mul_le_mul_of_nonneg_left (hQ_sup u) (by positivity)
      have hint_g : IntervalIntegrable (fun u : ℝ ↦ (u ^ 2)⁻¹ * (abar * B)) volume δ (2 * δ) := by
        have hc : ContinuousOn (fun u : ℝ ↦ (u ^ 2)⁻¹ * (abar * B)) (uIcc δ (2 * δ)) := by
          rw [uIcc_of_le (by linarith)]
          exact (((continuousOn_id' (Icc δ (2 * δ))).pow 2).inv₀
            (fun u hu ↦ pow_ne_zero 2 (hδ0.trans_le hu.1).ne')).mul continuousOn_const
        exact hc.intervalIntegrable
      have hle := intervalIntegral.norm_integral_le_of_norm_le (by linarith) hdom_Q hint_g
      rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, hint_inv_sq] at hle
      exact hle
    have hbnd_end : |(2 * δ)⁻¹ * Q (2 * δ) - δ⁻¹ * Q δ| ≤ (3 / 2 : ℝ) * δ⁻¹ * (abar * B) := by
      have h1 : |(2 * δ)⁻¹ * Q (2 * δ)| ≤ (2 * δ)⁻¹ * (abar * B) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
        exact mul_le_mul_of_nonneg_left (hQ_sup (2 * δ)) (by positivity)
      have h2 : |δ⁻¹ * Q δ| ≤ δ⁻¹ * (abar * B) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hδ0)]
        exact mul_le_mul_of_nonneg_left (hQ_sup δ) (by positivity)
      have h3 : (2 * δ)⁻¹ * (abar * B) + δ⁻¹ * (abar * B) =
          (3 / 2 : ℝ) * δ⁻¹ * (abar * B) := by
        field_simp [hδ0.ne']; ring
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq h3)
    have htot_u : |∫ u in δ..(2 * δ), u⁻¹ * q_fn u| ≤ 2 * δ⁻¹ * (abar * B) := by
      rw [hibp]
      have h4 : (3 / 2 : ℝ) * δ⁻¹ * (abar * B) + (2 * δ)⁻¹ * (abar * B) =
          2 * δ⁻¹ * (abar * B) := by
        field_simp [hδ0.ne']; ring
      exact (abs_add_le _ _).trans ((add_le_add hbnd_end hint_Q_bound).trans_eq h4)
    rw [ht0_eq, abs_mul, abs_neg, abs_of_pos (div_pos habar hδ0)]
    calc (abar / δ) * |∫ u in δ..(2 * δ), u⁻¹ * q_fn u|
        ≤ (abar / δ) * (2 * δ⁻¹ * (abar * B)) :=
          mul_le_mul_of_nonneg_left htot_u (div_nonneg habar.le hδ0.le)
      _ = 2 * abar ^ 2 * B * (ε / η) ^ 2 := by
          dsimp only [δ]
          field_simp [hη.ne', hε.ne']
  -- Step 2: bound `∑' j, term (j + 1)` using geometric series from `k = 2`.
  have htail_term : ∀ j : ℕ, ‖term (j + 1)‖ ≤ abar * α ^ (j + 2) := by
    intro j
    have hb : ∀ x ∈ uIoc η (2 * η),
        ‖rescaledKernel (fun _ ↦ (1 : ℝ)) η x *
          (trueHarmonicAvg a * (-(ε / x) * invFluctuationPrimitive a (x / ε)) ^ (j + 2))‖ ≤
          (1 / η) * abar * α ^ (j + 2) := by
      rw [uIoc_of_le (by linarith)]
      intro x hx
      have hx_pos : 0 < x := hη.trans hx.1
      rw [rescaledKernel_apply, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (one_div_pos.mpr hη), abs_of_pos habar, abs_pow, neg_mul, abs_neg, abs_mul,
        abs_of_pos (div_pos hε hx_pos)]
      have hz_le : (ε / x) * |invFluctuationPrimitive a (x / ε)| ≤ α := by
        calc (ε / x) * |invFluctuationPrimitive a (x / ε)|
            ≤ (ε / η) * (abar * B) :=
              mul_le_mul (div_le_div_of_nonneg_left hε.le hη hx.1.le)
                (abs_invFluctuationPrimitive_le ha (x / ε)) (abs_nonneg _)
                (div_nonneg hε.le hη.le)
          _ = α := by dsimp only [α]; ring
      calc (1 / η) * (abar * ((ε / x) * |invFluctuationPrimitive a (x / ε)|) ^ (j + 2))
          ≤ (1 / η) * (abar * α ^ (j + 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hz_le (j + 2)) habar.le)
              (one_div_nonneg.mpr hη.le)
        _ = (1 / η) * abar * α ^ (j + 2) := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb
    have hlen : |2 * η - η| = η := by
      have hs : 2 * η - η = η := by ring
      rw [hs, abs_of_pos hη]
    rw [hlen] at hle
    calc ‖term (j + 1)‖ ≤ (1 / η) * abar * α ^ (j + 2) * η := hle
      _ = abar * α ^ (j + 2) := by field_simp [hη.ne']
  have htail_hasSum : HasSum (fun j : ℕ ↦ term (j + 1))
      (((1 / η) * ∫ x in η..(2 * η), (incorrectHarmonicAvg a ε x - trueHarmonicAvg a)) -
        term 0) := by
    have hsh := (hasSum_nat_add_iff' 1).mpr hser
    simpa [Finset.sum_range_one] using hsh
  have hgeom_tail : HasSum (fun j : ℕ ↦ abar * α ^ 2 * α ^ j)
      (abar * α ^ 2 * (1 - α)⁻¹) :=
    (hasSum_geometric_of_lt_one hα0 hα_lt1).mul_left (abar * α ^ 2)
  have htail_bound : |((1 / η) * ∫ x in η..(2 * η),
        (incorrectHarmonicAvg a ε x - trueHarmonicAvg a)) - term 0| ≤
      abar ^ 3 * B ^ 2 * resonanceGeomFactor α * (ε / η) ^ 2 := by
    have hn := htail_hasSum.norm_le_of_bounded hgeom_tail (fun j ↦ by
      exact (htail_term j).trans_eq (by rw [pow_add α j 2]; ring))
    rw [Real.norm_eq_abs] at hn
    exact hn.trans_eq (by rw [resonanceGeomFactor_apply]; dsimp only [α]; ring)
  calc |(1 / η) * ∫ x in η..(2 * η), (incorrectHarmonicAvg a ε x - trueHarmonicAvg a)|
      = |term 0 + (((1 / η) * ∫ x in η..(2 * η),
          (incorrectHarmonicAvg a ε x - trueHarmonicAvg a)) - term 0)| := by congr 1; ring
    _ ≤ |term 0| + |((1 / η) * ∫ x in η..(2 * η),
          (incorrectHarmonicAvg a ε x - trueHarmonicAvg a)) - term 0| := abs_add_le _ _
    _ ≤ 2 * abar ^ 2 * B * (ε / η) ^ 2 +
          abar ^ 3 * B ^ 2 * resonanceGeomFactor α * (ε / η) ^ 2 :=
        add_le_add hterm0_bound htail_bound
    _ ≤ 2 * abar ^ 2 * B * resonanceGeomFactor α * (ε / η) ^ 2 +
          abar ^ 3 * B ^ 2 * resonanceGeomFactor α * (ε / η) ^ 2 := by
        refine add_le_add ?_ le_rfl
        exact mul_le_mul_of_nonneg_right
          (by calc 2 * abar ^ 2 * B = 2 * abar ^ 2 * B * 1 := (mul_one _).symm
                _ ≤ 2 * abar ^ 2 * B * resonanceGeomFactor α :=
                  mul_le_mul_of_nonneg_left hφ_ge1 (by positivity))
          (by positivity)
    _ = C * resonanceGeomFactor α * (ε / η) ^ 2 := by dsimp only [C, abar, B]; ring

/-- Centered-interval second-order decay without any parity assumption on $a$: combining
`centeredHarmonicAvg_eq_even_incorrectHarmonicAvg` (`\eqref{eq:incorrect_1d_har_full}`) with
`arithmetic_harmonic_avg_second_order_bound` yields $O((\varepsilon/\eta)^2)$ decay for all
continuous $1$-periodic coercive $a$. -/
theorem centered_harmonic_avg_second_order_bound {a : ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsOneDimConductivity a lam Lam) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ε η : ℝ}, 0 < ε → 2 * trueHarmonicAvg a * invFluctuationNorm a < η / ε →
        |(1 / η) * ∫ x in η..(2 * η), (centeredHarmonicAvg a ε x - trueHarmonicAvg a)| ≤
          C * resonanceGeomFactor (2 * trueHarmonicAvg a * invFluctuationNorm a * (ε / η)) *
            (ε / η) ^ 2 := by
  let a_ev := evenHarmonicSymmetrization a
  have hsym := centeredHarmonicAvg_eq_even_incorrectHarmonicAvg ha one_pos one_pos
  rcases hsym with ⟨ha_ev, hev, htrue_eq, _⟩
  have hBev_le : invFluctuationNorm a_ev ≤ invFluctuationNorm a := by
    rw [invFluctuationNorm_def]
    refine supNormR_le_of_forall_abs_le (fun s ↦ ?_)
    have hmean_eq : unitPeriodMean (fun t ↦ (a_ev t)⁻¹) = unitPeriodMean (fun t ↦ (a t)⁻¹) := by
      have hpos1 := trueHarmonicAvg_pos ha_ev
      have hpos2 := trueHarmonicAvg_pos ha
      rw [trueHarmonicAvg_def, trueHarmonicAvg_def] at htrue_eq
      exact inv_injective htrue_eq
    have haev_inv : (a_ev s)⁻¹ = (1 / 2 : ℝ) * ((a s)⁻¹ + (a (-s))⁻¹) := by
      dsimp only [a_ev]
      rw [evenHarmonicSymmetrization_def, inv_inv]
    rw [hmean_eq, haev_inv]
    let g := fun t ↦ (a t)⁻¹ - unitPeriodMean (fun u ↦ (a u)⁻¹)
    have hg_cont : Continuous g := ha.continuous_inv.sub continuous_const
    have hg_per : Periodic g 1 := fun t ↦ by simp [g, ha.periodic t]
    have hs1 : |g s| ≤ invFluctuationNorm a := by
      rw [invFluctuationNorm_def]
      exact abs_le_supNormR_of_periodic hg_cont hg_per s
    have hs2 : |g (-s)| ≤ invFluctuationNorm a := by
      rw [invFluctuationNorm_def]
      exact abs_le_supNormR_of_periodic hg_cont hg_per (-s)
    have hid : (1 / 2 : ℝ) * ((a s)⁻¹ + (a (-s))⁻¹) - unitPeriodMean (fun t ↦ (a t)⁻¹) =
        (1 / 2 : ℝ) * g s + (1 / 2 : ℝ) * g (-s) := by dsimp only [g]; ring
    rw [hid]
    calc |(1 / 2 : ℝ) * g s + (1 / 2 : ℝ) * g (-s)|
        ≤ |(1 / 2 : ℝ) * g s| + |(1 / 2 : ℝ) * g (-s)| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * |g s| + (1 / 2 : ℝ) * |g (-s)| := by
          rw [abs_mul, abs_mul]; norm_num
      _ ≤ invFluctuationNorm a := by linarith
  rcases arithmetic_harmonic_avg_second_order_bound ha_ev hev with ⟨hC0, hbound_ev⟩
  let C_ev := 2 * trueHarmonicAvg a_ev ^ 2 * invFluctuationNorm a_ev +
    trueHarmonicAvg a_ev ^ 3 * invFluctuationNorm a_ev ^ 2
  refine ⟨4 * C_ev, mul_nonneg (by norm_num) hC0, ?_⟩
  intro ε η hε hcond
  have habar : 0 < trueHarmonicAvg a := trueHarmonicAvg_pos ha
  have hB0 : 0 ≤ invFluctuationNorm a := invFluctuationNorm_nonneg ha
  have hηε_pos : 0 < η / ε :=
    (by positivity : 0 ≤ 2 * trueHarmonicAvg a * invFluctuationNorm a).trans_lt hcond
  have hη : 0 < η := by
    have h := mul_pos hηε_pos hε
    rwa [div_mul_cancel₀ η hε.ne'] at h
  have hη2 : 0 < η / 2 := half_pos hη
  have hcond_ev : trueHarmonicAvg a_ev * invFluctuationNorm a_ev < (η / 2) / ε := by
    rw [htrue_eq]
    calc trueHarmonicAvg a * invFluctuationNorm a_ev
        ≤ trueHarmonicAvg a * invFluctuationNorm a :=
          mul_le_mul_of_nonneg_left hBev_le habar.le
      _ < (η / 2) / ε := by linarith [show η / ε = 2 * ((η / 2) / ε) by ring]
  have hcov : (1 / η) * (∫ x in η..(2 * η), (centeredHarmonicAvg a ε x - trueHarmonicAvg a)) =
      (1 / (η / 2)) * ∫ y in (η / 2)..(2 * (η / 2)),
        (incorrectHarmonicAvg a_ev ε y - trueHarmonicAvg a_ev) := by
    have hsub := intervalIntegral.integral_comp_div (a := η) (b := 2 * η)
      (fun y ↦ incorrectHarmonicAvg a_ev ε y - trueHarmonicAvg a_ev) two_ne_zero
    have h2 : 2 * η / 2 = 2 * (η / 2) := by ring
    rw [h2, smul_eq_mul] at hsub
    have hcongr : (∫ x in η..(2 * η), (centeredHarmonicAvg a ε x - trueHarmonicAvg a)) =
        ∫ x in η..(2 * η), (incorrectHarmonicAvg a_ev ε (x / 2) - trueHarmonicAvg a_ev) := by
      refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
      rw [uIcc_of_le (by linarith)] at hx
      have hx_pos : 0 < x := hη.trans_le hx.1
      have hs := (centeredHarmonicAvg_eq_even_incorrectHarmonicAvg ha hε hx_pos).2.2.2
      rw [hs, htrue_eq]
    rw [hcongr, hsub]
    field_simp [hη.ne']
  rw [hcov]
  have hb := hbound_ev hε hcond_ev
  have hφ_le : resonanceGeomFactor (trueHarmonicAvg a_ev * invFluctuationNorm a_ev *
        (ε / (η / 2))) ≤
      resonanceGeomFactor (2 * trueHarmonicAvg a * invFluctuationNorm a * (ε / η)) := by
    rw [resonanceGeomFactor_apply, resonanceGeomFactor_apply, htrue_eq]
    have hθ2_lt : 2 * trueHarmonicAvg a * invFluctuationNorm a * (ε / η) < 1 := by
      calc 2 * trueHarmonicAvg a * invFluctuationNorm a * (ε / η)
          < (η / ε) * (ε / η) := mul_lt_mul_of_pos_right hcond (div_pos hε hη)
        _ = 1 := by field_simp [hε.ne', hη.ne']
    refine inv_anti₀ (sub_pos.mpr hθ2_lt) ?_
    have hle_θ : trueHarmonicAvg a * invFluctuationNorm a_ev * (ε / (η / 2)) ≤
        2 * trueHarmonicAvg a * invFluctuationNorm a * (ε / η) := by
      have hdiv2 : ε / (η / 2) = 2 * (ε / η) := by ring
      rw [hdiv2]
      calc trueHarmonicAvg a * invFluctuationNorm a_ev * (2 * (ε / η))
          = 2 * trueHarmonicAvg a * invFluctuationNorm a_ev * (ε / η) := by ring
        _ ≤ 2 * trueHarmonicAvg a * invFluctuationNorm a * (ε / η) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBev_le (by positivity)) (div_nonneg hε.le hη.le)
    linarith
  have heps2 : (ε / (η / 2)) ^ 2 = 4 * (ε / η) ^ 2 := by ring
  calc |(1 / (η / 2)) * ∫ y in (η / 2)..(2 * (η / 2)),
          (incorrectHarmonicAvg a_ev ε y - trueHarmonicAvg a_ev)|
      ≤ C_ev * resonanceGeomFactor (trueHarmonicAvg a_ev * invFluctuationNorm a_ev *
          (ε / (η / 2))) * (ε / (η / 2)) ^ 2 := hb
    _ ≤ C_ev * resonanceGeomFactor (2 * trueHarmonicAvg a * invFluctuationNorm a * (ε / η)) *
          (4 * (ε / η) ^ 2) := by
        rw [← heps2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφ_le hC0) (by positivity)
    _ = 4 * C_ev * resonanceGeomFactor (2 * trueHarmonicAvg a * invFluctuationNorm a * (ε / η)) *
          (ε / η) ^ 2 := by ring

/-! ### General $d$-dimensional cell estimator and quadrature (`algorithm_description.tex`) -/

/-- Cube cell domain $I_\eta = [-\eta/2, \eta/2]^d \subset \mathbb{R}^d$
(`algorithm_description.tex`, line 34). -/
noncomputable def cellCube (d : ℕ) (η : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc (-η / 2) (η / 2))

theorem cellCube_def (d : ℕ) (η : ℝ) :
    cellCube d η = Set.pi Set.univ (fun _ ↦ Set.Icc (-η / 2) (η / 2)) := by rfl

/-- General $d$-dimensional estimated homogenized tensor entry
$\rho_{ij}(\eta) := \frac{1}{\eta^d} \int_{I_\eta} \left(a_{ij}(x) + \sum_{k=1}^d a_{ik}(x)
\partial_{x_k}\chi_{\eta, j}(x)\right) dx$ (`algorithm_description.tex`). -/
noncomputable def generalCellTensorEntry {d : ℕ}
    (a : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (gradChi : ℝ → Fin d → (Fin d → ℝ) → Fin d → ℝ)
    (η : ℝ) (i j : Fin d) : ℝ :=
  (η ^ d)⁻¹ * ∫ x in cellCube d η,
    (a x i j + ∑ k : Fin d, a x i k * gradChi η j x k)

theorem generalCellTensorEntry_def {d : ℕ}
    (a : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (gradChi : ℝ → Fin d → (Fin d → ℝ) → Fin d → ℝ)
    (η : ℝ) (i j : Fin d) :
    generalCellTensorEntry a gradChi η i j =
      (η ^ d)⁻¹ * ∫ x in cellCube d η,
        (a x i j + ∑ k : Fin d, a x i k * gradChi η j x k) := by rfl

/-- Smoothed $d$-dimensional homogenized tensor estimate
$S_{ij}(\eta) := \int_\eta^{2\eta} K_\eta(t) \rho_{ij}(t)\,dt$ (`algorithm_description.tex`). -/
noncomputable def smoothedTensorEntry {d : ℕ} (K : ℝ → ℝ)
    (ρ : ℝ → Fin d → Fin d → ℝ) (η : ℝ) (i j : Fin d) : ℝ :=
  ∫ t in η..(2 * η), rescaledKernel K η t * ρ t i j

theorem smoothedTensorEntry_def {d : ℕ} (K : ℝ → ℝ)
    (ρ : ℝ → Fin d → Fin d → ℝ) (η : ℝ) (i j : Fin d) :
    smoothedTensorEntry K ρ η i j =
      ∫ t in η..(2 * η), rescaledKernel K η t * ρ t i j := by rfl

/-- Quadrature estimator $\sum_{m=1}^M \omega_m K_\eta(t_m) \rho_{ij}(t_m)$ for $S_{ij}(\eta)$
(`algorithm_description.tex`). -/
noncomputable def quadratureSmoothedTensorEntry {d M : ℕ} (K : ℝ → ℝ)
    (ρ : ℝ → Fin d → Fin d → ℝ) (η : ℝ) (ω nodes : Fin M → ℝ) (i j : Fin d) : ℝ :=
  ∑ m : Fin M, ω m * rescaledKernel K η (nodes m) * ρ (nodes m) i j

theorem quadratureSmoothedTensorEntry_def {d M : ℕ} (K : ℝ → ℝ)
    (ρ : ℝ → Fin d → Fin d → ℝ) (η : ℝ) (ω nodes : Fin M → ℝ) (i j : Fin d) :
    quadratureSmoothedTensorEntry K ρ η ω nodes i j =
      ∑ m : Fin M, ω m * rescaledKernel K η (nodes m) * ρ (nodes m) i j := by rfl

/-- Consistency of `smoothedTensorEntry` and `quadratureSmoothedTensorEntry` on constant tensors:
if $\rho_{ij}(t) \equiv \overline{a}_{ij}$ and $K \in \mathbb{K}^{-p, q}([1, 2])$, then
$S_{ij}(\eta) = \overline{a}_{ij}$, and any quadrature rule exact on $K_\eta$ recovers
$\overline{a}_{ij}$ identically. -/
theorem smoothedTensorEntry_const {d p q : ℕ} {K : ℝ → ℝ} (hK : IsAveragingKernel p q K)
    (abar : Fin d → Fin d → ℝ) {η : ℝ} (hη : 0 < η) (i j : Fin d) :
    smoothedTensorEntry K (fun _ ↦ abar) η i j = abar i j := by
  rw [smoothedTensorEntry_def, intervalIntegral.integral_mul_const]
  simp only [rescaledKernel_apply]
  have hsub := intervalIntegral.integral_comp_div (a := η) (b := 2 * η) K hη.ne'
  have h1 : η / η = 1 := div_self hη.ne'
  have h2 : 2 * η / η = 2 := mul_div_cancel_right₀ 2 hη.ne'
  rw [h1, h2, smul_eq_mul] at hsub
  rw [intervalIntegral.integral_const_mul, hsub, hK.integral_eq_one]
  field_simp [hη.ne']

/-! ### Concrete joint non-vacuity witness for Section 3.1 -/

/-- Explicit periodic non-constant conductivity $a(s) = (2 + \cos(2\pi s))^{-1}$ from the Section 4
numerical test family (`numerical_results1d.tex`), satisfying all
hypotheses of Lemma 3.1, Theorem 3.3, and Theorem 3.4 simultaneously with $B = 1 > 0$ and
$\overline{a} = 1 / 2$. -/
noncomputable def cosineReciprocalConductivity (s : ℝ) : ℝ :=
  (2 + Real.cos (2 * Real.pi * s))⁻¹

theorem cosineReciprocalConductivity_def (s : ℝ) :
    cosineReciprocalConductivity s = (2 + Real.cos (2 * Real.pi * s))⁻¹ := by rfl

/-- Joint non-vacuity witness instantiating `IsOneDimConductivity`, even parity, non-trivial
oscillation ($B = 1 > 0$), and `IsAveragingKernel p q K` simultaneously across Lemma 3.1,
Theorem 3.3, and Theorem 3.4. -/
theorem oneDimError_nonvacuity_witness (p q : ℕ) :
    ∃ (a K : ℝ → ℝ),
      IsOneDimConductivity a (1 / 4) 2 ∧
      (∀ s : ℝ, a (-s) = a s) ∧
      trueHarmonicAvg a = 1 / 2 ∧
      invFluctuationNorm a = 1 ∧
      IsAveragingKernel p q K := by
  obtain ⟨K, hK⟩ := averagingKernel_nonempty p q
  have hcos_cont : Continuous (fun s : ℝ ↦ Real.cos (2 * Real.pi * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcos_per : Periodic (fun s : ℝ ↦ Real.cos (2 * Real.pi * s)) 1 := by
    intro s
    dsimp only
    have h2pi : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
    rw [h2pi, Real.cos_add_two_pi]
  have hmean : unitPeriodMean (fun s ↦ (cosineReciprocalConductivity s)⁻¹) = 2 := by
    rw [unitPeriodMean_def]
    have hinv : (fun s ↦ (cosineReciprocalConductivity s)⁻¹) =
        fun s ↦ 2 + Real.cos (2 * Real.pi * s) := by
      ext s; rw [cosineReciprocalConductivity_def, inv_inv]
    rw [hinv, intervalIntegral.integral_add intervalIntegrable_const
      (hcos_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hcos_int : ∫ s in (0 : ℝ)..1, Real.cos (2 * Real.pi * s) = 0 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ (2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * t))
            (Real.cos (2 * Real.pi * s)) s := by
        intro s _
        have h1 : HasDerivAt (Real.sin ∘ fun t : ℝ ↦ 2 * Real.pi * t)
            (Real.cos (2 * Real.pi * s) * (2 * Real.pi * 1)) s :=
          HasDerivAt.comp s (Real.hasDerivAt_sin (2 * Real.pi * s))
            ((hasDerivAt_id s).const_mul (2 * Real.pi))
        refine (h1.const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
        field_simp [Real.pi_ne_zero]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcos_cont.intervalIntegrable 0 1)]
      simp [Real.sin_two_pi]
    rw [hcos_int, add_zero]
  refine ⟨cosineReciprocalConductivity, K, ?_, ?_, ?_, ?_, hK⟩
  · refine (isOneDimConductivity_def _ _ _).mpr ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · have hfn : cosineReciprocalConductivity = fun s ↦ (2 + Real.cos (2 * Real.pi * s))⁻¹ :=
        funext cosineReciprocalConductivity_def
      rw [hfn]
      refine (continuous_const.add hcos_cont).inv₀ (fun s h0 ↦ ?_)
      change 2 + Real.cos (2 * Real.pi * s) = 0 at h0
      linarith [Real.neg_one_le_cos (2 * Real.pi * s)]
    · intro s
      rw [cosineReciprocalConductivity_def, cosineReciprocalConductivity_def]
      congr 2
      exact hcos_per s
    · intro s
      rw [cosineReciprocalConductivity_def]
      have hc1 : -1 ≤ Real.cos (2 * Real.pi * s) := Real.neg_one_le_cos _
      have hc2 : Real.cos (2 * Real.pi * s) ≤ 1 := Real.cos_le_one _
      have hpos : 0 < 2 + Real.cos (2 * Real.pi * s) := by linarith
      constructor
      · have hlt : 2 + Real.cos (2 * Real.pi * s) < 4 := by linarith
        simpa using inv_strictAnti₀ hpos hlt
      · have hgt : (1 / 2 : ℝ) < 2 + Real.cos (2 * Real.pi * s) := by linarith
        simpa using inv_strictAnti₀ (by norm_num) hgt
  · intro s
    rw [cosineReciprocalConductivity_def, cosineReciprocalConductivity_def, mul_neg, Real.cos_neg]
  · rw [trueHarmonicAvg_def, hmean]
    norm_num
  · rw [invFluctuationNorm_def, hmean]
    have hfluc : (fun s ↦ (cosineReciprocalConductivity s)⁻¹ - 2) =
        fun s ↦ Real.cos (2 * Real.pi * s) := by
      ext s; rw [cosineReciprocalConductivity_def, inv_inv]; ring
    rw [hfluc]
    apply le_antisymm
    · exact supNormR_le_of_forall_abs_le (fun s ↦ Real.abs_cos_le_one _)
    · have h0 := abs_le_supNormR_of_periodic hcos_cont hcos_per 0
      simpa using h0

end Papers.arxiv_2308_07563
