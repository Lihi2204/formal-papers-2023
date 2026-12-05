module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Bórquez, Byron Droguett, "Casimir
   effect of a rough membrane in 2+1 Horava-Lifshitz theory", arXiv:2312.01997 (v1),
   https://arxiv.org/abs/2312.01997, DOI: https://doi.org/10.1140/epjc/s10052-024-12420-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01997.Defs
public import Mathlib.Analysis.Analytic.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Papers.arxiv_2312_01997.ZetaRegularization
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Finite-Temperature Matsubara Zeta Function and Thermal Casimir Effect

Formalization of Section 4 (Eqs. 4.5–4.9) of Bórquez and Droguett,
*Casimir effect of a rough membrane in 2+1 Hořava–Lifshitz theory*:
- Convergence and Mellin representation of `ζ_O(s)` (`summable_zetaOSeries`,
  `zetaOSeries_eq_mellin`).
- Matsubara Poisson resummation, entire regularity of the thermal integral series, and analytic
  continuation `zetaOCont` around `s = 0` (`zetaOSeries_eq_zetaOCont`,
  `differentiable_tsum_thermalIntegralTerm`, `analyticAt_zetaOCont_zero`).
- Basset–Macdonald evaluation at `s = 0` (`thermalIntegralTerm_zero`) and exact derivative
  `ζ_O'(0)` (`hasDerivAt_zetaOCont_zero`, `deriv_zetaOCont_zero`).
- Thermal Casimir energy `E_C(ξ)` via `-(1/2) ∂_ξ ζ_O'(0)` (`hasDerivAt_casimirEnergyThermal`,
  `neg_half_mul_deriv_zetaODerivZero`).
- Thermal positivity for all `z > 0` (including even `z = 2k`), temperature monotonicity, and
  attractiveness / temperature growth of the thermal Casimir force
  (`casimirEnergyThermalCorrection_pos`, `casimirEnergyThermal_even_pos`,
  `casimirEnergyThermal_strictAnti_xi`, `deriv_thermalBose_x_neg`,
  `deriv_xi_deriv_x_thermalBose_pos`, `neg_deriv_casimirEnergyThermalCorrection_neg`,
  `neg_deriv_casimirEnergyThermalCorrection_strictMono_xi`).
-/

noncomputable section
public section

namespace Papers.arxiv_2312_01997

open Filter MeasureTheory Set
open scoped Real Topology

/-! ## Private Summability, Integrability, and Bounds Helpers -/

private lemma epstein_ge_add {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (p : ℕ × ℕ) :
    r₁ + r₂ ≤ r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 := by
  have hsq : ∀ n : ℕ, (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := fun n ↦
    one_le_pow₀ (by norm_cast; omega)
  nlinarith [hsq p.1, hsq p.2]

private lemma summable_nat_add_one_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
  refine ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hσ)).congr fun n ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

private lemma summable_epstein_real {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 1 < σ) :
    Summable fun p : ℕ × ℕ ↦
      (a * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + b * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) := by
  have hs := summable_zetaPSeries (z := 1) (s := (σ : ℂ)) ha hb zero_lt_one (by simpa using hσ)
  refine hs.norm.congr fun p ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]; simp

private lemma summable_exp_neg_epstein_rpow {a b p c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hc : 0 < c) :
    Summable fun q : ℕ × ℕ ↦
      Real.exp (-c * (a * ((q.1 + 1 : ℕ) : ℝ) ^ 2 + b * ((q.2 + 1 : ℕ) : ℝ) ^ 2) ^ p) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / p)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun q ↦ ?_)
    ((summable_epstein_real ha hb ((div_lt_iff₀ hp).mp hN)).mul_left ((N.factorial : ℝ) / c ^ N))
  set S : ℝ := a * ((q.1 + 1 : ℕ) : ℝ) ^ 2 + b * ((q.2 + 1 : ℕ) : ℝ) ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  rw [show -c * S ^ p = -(c * S ^ p) by ring, Real.exp_neg]
  refine (inv_anti₀ (by positivity)
    (Real.pow_div_factorial_le_exp (c * S ^ p) (by positivity) N)).trans_eq ?_
  rw [inv_div, mul_pow, div_eq_mul_inv, mul_inv, ← Real.rpow_natCast (S ^ p),
    ← Real.rpow_mul hS.le, ← Real.rpow_neg hS.le, mul_comm p (N : ℝ)]; ring

private lemma summable_exp_neg_linear_nat {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ ↦ Real.exp (-c * ((k + 1 : ℕ) : ℝ)) := by
  refine ((summable_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).comp_injective
    Nat.succ_injective).congr fun k ↦ ?_
  dsimp; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma summable_exp_neg_quad_nat {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
    (summable_exp_neg_linear_nat hc)
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
  have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq (by linarith))

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2) := by
  refine Summable.of_nat_of_neg ?_ ?_ <;> rw [← summable_nat_add_iff 1]
  · exact (summable_exp_neg_quad_nat hc).congr fun n ↦ by push_cast; rfl
  · exact (summable_exp_neg_quad_nat hc).congr fun n ↦ by congr 1; push_cast; ring

private lemma tsum_int_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    (∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2)) =
      1 + 2 * ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have heven : Function.Even (fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := fun n ↦ by
    simp only [Int.cast_neg, neg_sq]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (summable_exp_neg_mul_int_sq hc)]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, nsmul_eq_mul, Nat.cast_ofNat]
  congr 2; exact tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2))

private lemma mul_exp_neg_le {c x : ℝ} (hc : 0 < c) : x * Real.exp (-c * x) ≤ 1 / c := by
  have h1 : c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
  rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  calc x = (1 / c) * (c * x) := by field_simp
    _ ≤ (1 / c) * Real.exp (c * x) := by gcongr

private lemma one_add_mul_exp_neg_le {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 ≤ x) :
    x * (1 + ξ * x) * Real.exp (-(ξ / 2) * x) ≤ 10 / ξ := by
  have h1 : (ξ / 2) * x ≤ Real.exp ((ξ / 2) * x) := by linarith [Real.add_one_le_exp ((ξ / 2) * x)]
  have h2 : ((ξ / 2) * x) ^ 2 / 2 ≤ Real.exp ((ξ / 2) * x) := by
    simpa using Real.pow_div_factorial_le_exp ((ξ / 2) * x) (by positivity) 2
  rw [neg_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  have hx1 : x ≤ (2 / ξ) * Real.exp ((ξ / 2) * x) :=
    (show x = (2 / ξ) * ((ξ / 2) * x) by field_simp).trans_le (by gcongr)
  have hx2 : x ^ 2 ≤ (8 / ξ ^ 2) * Real.exp ((ξ / 2) * x) :=
    (show x ^ 2 = (8 / ξ ^ 2) * (((ξ / 2) * x) ^ 2 / 2) by field_simp; ring).trans_le (by gcongr)
  calc x * (1 + ξ * x) = x + ξ * x ^ 2 := by ring
    _ ≤ (2 / ξ) * Real.exp ((ξ / 2) * x) + ξ * ((8 / ξ ^ 2) * Real.exp ((ξ / 2) * x)) := by gcongr
    _ = (10 / ξ) * Real.exp ((ξ / 2) * x) := by field_simp; ring

private lemma sqrt_four_pi : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
  rw [Real.sqrt_mul zero_le_four, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma sqrt_epstein_prod {l r₁ r₂ z : ℝ}
    (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (n m : ℕ) :
    Real.sqrt (l ^ (2 * (z - 1)) *
        (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) ^ z) =
      l ^ (z - 1) * (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2) := by
  set S : ℝ := r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hl.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hS.le, show (2 * (z - 1)) * (1 / 2) = z - 1 by ring,
    show z * (1 / 2) = z / 2 by ring]

private lemma integrable_tsum_of_summable_integral_norm {ι : Type*} [Countable ι]
    {μ : Measure ℝ} {F : ι → ℝ → ℂ} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) : Integrable (fun a ↦ ∑' i, F i a) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun i ↦ (hF_int i).1), ?_⟩
  have h1 : (∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ) ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
    lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
  have h2 : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ :=
    MeasureTheory.lintegral_tsum fun i ↦ (hF_int i).1.eNorm
  have hcoe : ∀ i : ι, ∫⁻ a, ‖F i a‖ₑ ∂μ = ‖∫ a, ‖F i a‖ ∂μ‖ₑ := fun i ↦ by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int i), Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact h1.trans_lt (h2 ▸ by
    simp_rw [hcoe]
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2
      (NNReal.summable_coe.1 hF_sum.abs)))

private lemma aestronglyMeasurable_cpow_mul_exp_neg_mul (w : ℂ) (B : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ w * Complex.exp (-((B : ℂ) * (t : ℂ))))
      (volume.restrict (Set.Ioi 0)) :=
  ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (continuousOn_of_forall_continuousAt
    fun t (ht : 0 < t) ↦ (Complex.continuousAt_ofReal_cpow_const t w (Or.inr ht.ne')).comp
      continuousAt_id) (by fun_prop)) measurableSet_Ioi

private lemma aestronglyMeasurable_cpow_mul_exp_add_div (w : ℂ) (A B : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ w * Complex.exp (-((A / t + B * t : ℝ) : ℂ)))
      (volume.restrict (Set.Ioi 0)) :=
  ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (continuousOn_of_forall_continuousAt
    fun t (ht : 0 < t) ↦ (Complex.continuousAt_ofReal_cpow_const t w (Or.inr ht.ne')).comp
      continuousAt_id) (ContinuousOn.cexp (ContinuousOn.neg
    (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.add
      (ContinuousOn.div continuousOn_const (by fun_prop) fun _ (ht : 0 < _) ↦ ht.ne')
      (by fun_prop)))))) measurableSet_Ioi

private lemma norm_cpow_mul_exp_Ioi {w : ℂ} {E t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (w - 1) * Complex.exp (-((E : ℂ) * (t : ℂ)))‖ =
      t ^ (w.re - 1) * Real.exp (-(E * t)) := by
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.one_re, Complex.norm_exp, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma mellin_cpow_mul_exp_neg_mul {w : ℂ} {E : ℝ} (hw : 0 < w.re) (hE : 0 < E) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * Complex.exp (-((E : ℂ) * (t : ℂ))) =
      Complex.Gamma w * (E : ℂ) ^ (-w) := by
  have hpow : (1 / (E : ℂ)) ^ w = (E : ℂ) ^ (-w) := by
    rw [one_div, ← Complex.ofReal_inv,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hE).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hE.ne'),
      ← Complex.ofReal_log (inv_pos.mpr hE).le, ← Complex.ofReal_log hE.le, Real.log_inv]
    congr 1; push_cast; ring
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hw hE, hpow, mul_comm]

private lemma basset_subst_exponent {A B c t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hc_eq : c = Real.sqrt (A / B)) :
    -(2 * Real.sqrt (A * B) / 2) * (c⁻¹ * t + (c⁻¹ * t)⁻¹) = -(A / t + B * t) := by
  subst hc_eq
  have h1 : Real.sqrt (A * B) * (Real.sqrt (A / B))⁻¹ = B := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (mul_nonneg hA.le hB.le), inv_div,
      show A * B * (B / A) = B ^ 2 by field_simp, Real.sqrt_sq hB.le]
  have h2 : Real.sqrt (A * B) * Real.sqrt (A / B) = A := by
    rw [← Real.sqrt_mul (mul_nonneg hA.le hB.le),
      show A * B * (A / B) = A ^ 2 by field_simp, Real.sqrt_sq hA.le]
  rw [show 2 * Real.sqrt (A * B) / 2 = Real.sqrt (A * B) by ring, mul_inv, inv_inv]
  linear_combination -t * h1 - t⁻¹ * h2

private lemma integrableOn_rpow_mul_exp_neg_add_mul {p A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-(A / t + B * t))) (Set.Ioi 0) := by
  let c : ℝ := Real.sqrt (A / B)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hA hB)
  have hsub := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ ↦ c ^ p * (u ^ (p + 1 - 1) * Real.exp (-(2 * Real.sqrt (A * B) / 2) * (u + u⁻¹))))
    0 (inv_pos.mpr hc)).mpr (by
      rw [mul_zero]
      exact (Real.integrableOn_bassetMacdonald (p + 1) (by positivity)).const_mul (c ^ p))
  refine hsub.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have hmul : (c⁻¹ * t) ^ (p + 1 - 1) = c ^ (-p) * t ^ p := by
    rw [add_sub_cancel_right, Real.mul_rpow (inv_pos.mpr hc).le ht.le,
      Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  have hpow : c ^ p * c ^ (-p) = 1 := by rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  dsimp only; rw [hmul, ← mul_assoc, ← mul_assoc, hpow, one_mul, basset_subst_exponent hA hB rfl]

private lemma sub_half_mul_pos_ne {z : ℝ} (hz : 0 < z) :
    ((0 : ℂ) - 1 / 2) * (z : ℂ) ≠ 0 ∧
      ((0 : ℂ) - 1 / 2) * (z : ℂ) ≠ 1 ∧ ((0 : ℂ) - 1 / 2) * (z : ℂ) ≠ 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hre := congrArg Complex.re h <;> simp at hre <;> linarith

/-! ## Section 1: Matsubara Spectral Zeta & Mellin Representation (Eqs. 4.5–4.6) -/

private lemma summable_matsubara_rpow_neg {ξ l r₁ r₂ z σ : ℝ}
    (_hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z)
    (hσ : 1 / 2 + 1 / z < σ) :
    Summable fun q : ℤ × ℕ × ℕ ↦ (matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2) ^ (-σ) := by
  have hσ_pos : 0 < σ := lt_trans (by positivity : 0 < 1 / 2 + 1 / z) hσ
  let t : ℝ := (1 / 2 + (σ - 1 / z)) / 2
  have ht1 : 1 / 2 < t := by dsimp [t]; linarith
  have ht2 : t < σ - 1 / z := by dsimp [t]; linarith
  have ht_lt_σ : t < σ := by linarith [(by positivity : 0 < 1 / z)]
  let θ : ℝ := t / σ
  have hθ0 : 0 < θ := div_pos (by linarith) hσ_pos
  have hθ1 : θ < 1 := (div_lt_one hσ_pos).mpr ht_lt_σ
  have h1mz : 1 < (1 - θ) * σ * z := by
    rw [show (1 - θ) * σ = σ - t by dsimp [θ]; field_simp]
    have h2 := mul_lt_mul_of_pos_right (show 1 / z < σ - t by linarith) hz
    linarith [one_div_mul_cancel hz.ne']
  let B0 : ℝ := l ^ (2 * (z - 1)) * (r₁ + r₂) ^ z
  let c : ℝ := min 1 (B0 / 2)
  have hc : 0 < c := lt_min one_pos (half_pos (by dsimp [B0]; positivity))
  have hk_dom : Summable fun k : ℕ ↦
      ((2 * Real.pi * ((k + 1 : ℕ) : ℝ) / ξ) ^ 2) ^ (-(θ * σ)) := by
    refine ((summable_nat_add_one_rpow_neg (by linarith : 1 < 2 * t)).mul_left
      ((2 * Real.pi / ξ) ^ (-2 * (θ * σ)))).congr fun k ↦ ?_
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpi : 0 < 2 * Real.pi / ξ := by positivity
    rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / ξ = (2 * Real.pi / ξ) * ((k + 1 : ℕ) : ℝ) by
        ring, mul_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (2 * Real.pi / ξ) 2, ← Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 2,
      Nat.cast_ofNat, ← Real.rpow_mul hpi.le, ← Real.rpow_mul hk.le,
      show (2 : ℝ) * -(θ * σ) = -2 * (θ * σ) by ring,
      show -(2 * t) = -2 * (θ * σ) by dsimp [θ]; field_simp]
  have hpos_k : Summable fun k : ℕ ↦
      (1 + (2 * Real.pi * ((k + 1 : ℕ) : ℝ) / ξ) ^ 2) ^ (-(θ * σ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦
      Real.rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left zero_le_one)
        (neg_nonpos.mpr (mul_nonneg hθ0.le hσ_pos.le))) hk_dom
  have hk_int : Summable fun k : ℤ ↦ (1 + (2 * Real.pi * (k : ℝ) / ξ) ^ 2) ^ (-(θ * σ)) := by
    refine Summable.of_nat_of_neg ?_ ?_ <;> rw [← summable_nat_add_iff 1]
    · exact hpos_k.congr fun n ↦ by push_cast; rfl
    · exact hpos_k.congr fun n ↦ by congr 1; push_cast; ring
  have hp_sum : Summable fun p : ℕ × ℕ ↦
      (l ^ (2 * (z - 1)) * (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
        r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ z) ^ (-((1 - θ) * σ)) := by
    refine ((summable_epstein_real hr₁ hr₂ h1mz).mul_left
      (l ^ (-2 * (z - 1) * ((1 - θ) * σ)))).congr fun p ↦ ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hl.le,
      ← Real.rpow_mul (by positivity),
      show 2 * (z - 1) * -((1 - θ) * σ) = -2 * (z - 1) * ((1 - θ) * σ) by ring,
      show z * -((1 - θ) * σ) = -((1 - θ) * σ * z) by ring]
  refine Summable.of_nonneg_of_le (fun q ↦ by rw [matsubaraEigenvalue_def]; positivity)
    (fun q ↦ ?_) ((hk_int.mul_of_nonneg hp_sum (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left (c ^ (-(θ * σ)) * 2 ^ ((1 - θ) * σ)))
  rw [matsubaraEigenvalue_def]
  set A : ℝ := (2 * Real.pi * (q.1 : ℝ) / ξ) ^ 2
  set B : ℝ := l ^ (2 * (z - 1)) *
    (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ z
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB0_le : B0 ≤ B := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (epstein_ge_add hr₁.le hr₂.le q.2) hz.le) (by positivity)
  have hca : c * (1 + A) ≤ A + B / 2 := by
    have hc1 : c ≤ 1 := min_le_left _ _
    have hc2 : c ≤ B0 / 2 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hc1 hA]
  let M : ℝ := max (c * (1 + A)) (B / 2)
  have hM : 0 < M := lt_max_of_lt_left (mul_pos hc (by positivity))
  have hmax : (c * (1 + A)) ^ θ * (B / 2) ^ (1 - θ) ≤ A + B :=
    ((mul_le_mul (Real.rpow_le_rpow (by positivity) (le_max_left _ _) hθ0.le)
      (Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith))
      (by positivity) (by positivity)).trans_eq
      (by rw [← Real.rpow_add hM, add_sub_cancel, Real.rpow_one])).trans
      (max_le (hca.trans (by linarith)) (by linarith))
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hmax (by linarith : -σ ≤ 0)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), Real.mul_rpow hc.le (by positivity),
    Real.div_rpow (by positivity) zero_le_two, show θ * -σ = -(θ * σ) by ring,
    show (1 - θ) * -σ = -((1 - θ) * σ) by ring, div_eq_mul_inv,
    Real.rpow_neg zero_le_two, inv_inv]; ring

/-- Convergence of the finite-temperature Matsubara spectral zeta series `ζ_O(s)` for
`Re(s) > 1/2 + 1/z`. -/
theorem summable_zetaOSeries {ξ l r₁ r₂ z : ℝ} {s : ℂ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z)
    (hs : 1 / 2 + 1 / z < s.re) :
    Summable fun q : ℤ × ℕ × ℕ ↦
      ((matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2 : ℝ) : ℂ) ^ (-s) := by
  refine Summable.of_norm ((summable_matsubara_rpow_neg hξ hl hr₁ hr₂ hz hs).congr fun q ↦ ?_)
  have hpos : 0 < matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2 := by
    rw [matsubaraEigenvalue_def]; positivity
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]

private lemma summable_exp_neg_matsubara {ξ l r₁ r₂ z t : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) (ht : 0 < t) :
    Summable fun q : ℤ × ℕ × ℕ ↦
      Real.exp (-t * matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / 2 + 1 / z)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun q ↦ ?_)
    ((summable_matsubara_rpow_neg hξ hl hr₁ hr₂ hz hN).mul_left ((N.factorial : ℝ) / t ^ N))
  set ω : ℝ := matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2
  have hω : 0 < ω := by dsimp [ω]; rw [matsubaraEigenvalue_def]; positivity
  rw [neg_mul, Real.exp_neg]
  refine (inv_anti₀ (by positivity)
    (Real.pow_div_factorial_le_exp (t * ω) (by positivity) N)).trans_eq ?_
  rw [inv_div, mul_pow, div_eq_mul_inv, mul_inv, ← Real.rpow_natCast ω, ← Real.rpow_neg hω.le]
  ring

/-- Mellin transform representation of `ζ_O(s)` for `Re(s) > 1/2 + 1/z` (Eq. 4.6). -/
theorem zetaOSeries_eq_mellin {ξ l r₁ r₂ z : ℝ} {s : ℂ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z)
    (hs : 1 / 2 + 1 / z < s.re) :
    zetaOSeries ξ l r₁ r₂ z s =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) *
            ((∑' q : ℤ × ℕ × ℕ,
              Real.exp (-t * matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2) : ℝ) : ℂ) := by
  have hs_pos : 0 < s.re := lt_trans (by positivity : 0 < 1 / 2 + 1 / z) hs
  let ω : ℤ × ℕ × ℕ → ℝ := fun q ↦ matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2
  have hω : ∀ q, 0 < ω q := fun q ↦ by dsimp [ω]; rw [matsubaraEigenvalue_def]; positivity
  let F : ℤ × ℕ × ℕ → ℝ → ℂ := fun q t ↦
    (t : ℂ) ^ (s - 1) * Complex.exp (-((ω q : ℂ) * (t : ℂ)))
  have hF_int : ∀ q, IntegrableOn (F q) (Set.Ioi 0) := fun q ↦
    (integrable_norm_iff (aestronglyMeasurable_cpow_mul_exp_neg_mul (s - 1) (ω q))).mp
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs_pos (hω q)).congr_fun
        (fun _ ht ↦ (norm_cpow_mul_exp_Ioi ht).symm) measurableSet_Ioi)
  have hF_norm_sum : Summable fun q ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F q t‖ := by
    refine ((summable_matsubara_rpow_neg hξ hl hr₁ hr₂ hz hs).mul_left
      (Real.Gamma s.re)).congr fun q ↦ ?_; symm
    rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ norm_cpow_mul_exp_Ioi ht,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs_pos (hω q), one_div,
      Real.inv_rpow (hω q).le, ← Real.rpow_neg (hω q).le, mul_comm]
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hLHS : ∑' q, ∫ t in Set.Ioi (0 : ℝ), F q t = Complex.Gamma s * ∑' q, (ω q : ℂ) ^ (-s) := by
    rw [tsum_congr fun q ↦ mellin_cpow_mul_exp_neg_mul hs_pos (hω q), tsum_mul_left]
  have hRHS : ∫ t in Set.Ioi (0 : ℝ), (∑' q, F q t) =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((∑' q, Real.exp (-t * ω q) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hexp_eq : ∀ q, F q t = (t : ℂ) ^ (s - 1) * ((Real.exp (-t * ω q) : ℝ) : ℂ) := fun q ↦ by
      simp only [F, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, mul_comm]
    rw [tsum_congr hexp_eq, tsum_mul_left, ← Complex.ofReal_tsum]
  rw [hLHS, hRHS] at hswap; rw [zetaOSeries_def]
  change (∑' q : ℤ × ℕ × ℕ, (ω q : ℂ) ^ (-s)) = _
  rw [← hswap, inv_mul_cancel_left₀ (Complex.Gamma_ne_zero_of_re_pos hs_pos)]

/-! ## Section 2: Matsubara Poisson Resummation & Analytic Continuation (Eq. 4.7) -/

private lemma thermalIntegralTerm_bound_aux {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) (s₀ : ℂ) :
    ∃ (ψ : ℝ → ℝ) (u : ℕ × ℕ × ℕ → ℝ),
      IntegrableOn ψ (Set.Ioi 0) ∧ (∀ t : ℝ, 0 < t → 0 ≤ ψ t) ∧ Summable u ∧
      (∀ q : ℕ × ℕ × ℕ, ∀ t : ℝ, 0 < t → ∀ s ∈ Metric.ball s₀ 1,
        ‖(t : ℂ) ^ (s - 3 / 2 : ℂ) *
          Complex.exp (-((ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + l ^ (2 * (z - 1)) *
            (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ z * t : ℝ) :
            ℂ))‖ ≤ u q * ψ t) ∧
      (∀ q : ℕ × ℕ × ℕ, ∀ t : ℝ, 0 < t → ∀ s ∈ Metric.ball s₀ 1,
        ‖(t : ℂ) ^ (s - 3 / 2 : ℂ) * (Real.log t : ℂ) *
          Complex.exp (-((ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + l ^ (2 * (z - 1)) *
            (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ z * t : ℝ) :
            ℂ))‖ ≤ u q * ψ t) := by
  let A0 : ℝ := ξ ^ 2 / 4
  let B0 : ℝ := l ^ (2 * (z - 1)) * (r₁ + r₂) ^ z
  have hA0 : 0 < A0 := by dsimp [A0]; positivity
  have hB0 : 0 < B0 := by dsimp [B0]; positivity
  let ψ : ℝ → ℝ := fun t ↦
    (t ^ (s₀.re - 7 / 2) + 2 * t ^ (s₀.re - 3 / 2) + t ^ (s₀.re + 1 / 2)) *
      Real.exp (-(A0 / 2 / t + (B0 / 2) * t))
  have hψ_int : IntegrableOn ψ (Set.Ioi 0) :=
    (((integrableOn_rpow_mul_exp_neg_add_mul (p := s₀.re - 7 / 2) (half_pos hA0)
      (half_pos hB0)).add ((integrableOn_rpow_mul_exp_neg_add_mul (p := s₀.re - 3 / 2)
      (half_pos hA0) (half_pos hB0)).const_mul 2)).add (integrableOn_rpow_mul_exp_neg_add_mul
      (p := s₀.re + 1 / 2) (half_pos hA0) (half_pos hB0))).congr_fun
      (fun t _ ↦ by dsimp [ψ]; ring) measurableSet_Ioi
  let c₁ : ℝ := (ξ / 4) * Real.sqrt B0
  let c₂ : ℝ := (ξ / 4) * l ^ (z - 1)
  let u : ℕ × ℕ × ℕ → ℝ := fun q ↦ Real.exp (-c₁ * ((q.1 + 1 : ℕ) : ℝ)) *
    Real.exp (-c₂ * (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2))
  have hu_sum : Summable u :=
    (summable_exp_neg_linear_nat (by dsimp [c₁]; positivity)).mul_of_nonneg
      (summable_exp_neg_epstein_rpow hr₁ hr₂ (half_pos hz) (by dsimp [c₂]; positivity))
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hexp_le : ∀ q : ℕ × ℕ × ℕ, ∀ t : ℝ, 0 < t →
      Real.exp (-(ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + l ^ (2 * (z - 1)) *
        (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ z * t)) ≤
        u q * Real.exp (-(A0 / 2 / t + (B0 / 2) * t)) := fun q t ht ↦ by
    set A : ℝ := ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / 4
    set B : ℝ := l ^ (2 * (z - 1)) *
      (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ z
    have hA_le : A0 ≤ A := by
      have hk : (1 : ℝ) ≤ ((q.1 + 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ (by norm_cast; omega)
      dsimp [A, A0]; nlinarith [sq_nonneg ξ]
    have hB_le : B0 ≤ B := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (epstein_ge_add hr₁.le hr₂.le q.2) hz.le) (by positivity)
    have hAM : Real.sqrt (A * B) ≤ A / (2 * t) + (B / 2) * t := by
      have hprod : Real.sqrt (A / (2 * t)) * Real.sqrt ((B / 2) * t) = Real.sqrt (A * B) / 2 := by
        rw [← Real.sqrt_mul (by positivity),
          show A / (2 * t) * ((B / 2) * t) = (A * B) / 4 by field_simp; ring,
          Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      linarith [sq_nonneg (Real.sqrt (A / (2 * t)) - Real.sqrt ((B / 2) * t)),
        Real.sq_sqrt (by positivity : 0 ≤ A / (2 * t)),
        Real.sq_sqrt (by positivity : 0 ≤ (B / 2) * t), hprod]
    have hc1eq : c₁ * ((q.1 + 1 : ℕ) : ℝ) = Real.sqrt (A * B0) / 2 := by
      have hsqrtA : Real.sqrt A = (ξ / 2) * ((q.1 + 1 : ℕ) : ℝ) := by
        dsimp [A]; rw [show ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / 4 =
          ((ξ / 2) * ((q.1 + 1 : ℕ) : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [Real.sqrt_mul (by positivity), hsqrtA]; dsimp [c₁]; ring
    have hc2eq : c₂ * (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 +
        r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2) = Real.sqrt (A0 * B) / 2 := by
      have hsqrtA0 : Real.sqrt A0 = ξ / 2 := by
        dsimp [A0]; rw [show ξ ^ 2 / 4 = (ξ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [Real.sqrt_mul hA0.le, hsqrtA0, sqrt_epstein_prod hl hr₁ hr₂ q.2.1 q.2.2]
      dsimp [c₂]; ring
    have hsplit : ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + B * t =
        (A / (2 * t) + (B / 2) * t) + ((A - A0) / (2 * t) + (B / 2 - B0 / 2) * t) +
          (A0 / 2 / t + (B0 / 2) * t) := by dsimp [A]; ring
    dsimp [u]; rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    simp only [neg_mul]
    linarith [hAM, hsplit, div_nonneg (sub_nonneg.mpr hA_le) (by positivity : 0 ≤ 2 * t),
      mul_nonneg (show 0 ≤ B / 2 - B0 / 2 by linarith) ht.le,
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hA_le (by positivity : 0 ≤ B)),
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB_le (by positivity : 0 ≤ A))]
  have hpow_tot : ∀ t : ℝ, 0 < t → ∀ s ∈ Metric.ball s₀ 1,
      t ^ (s.re - 3 / 2) * max 1 |Real.log t| ≤
        t ^ (s₀.re - 7 / 2) + 2 * t ^ (s₀.re - 3 / 2) + t ^ (s₀.re + 1 / 2) := fun t ht s hs ↦ by
    have hre : |s.re - s₀.re| < 1 := by
      simpa [Complex.sub_re] using (Complex.abs_re_le_norm (s - s₀)).trans_lt
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs)
    have hrpow : t ^ (s.re - 3 / 2) ≤ t ^ (s₀.re - 5 / 2) + t ^ (s₀.re - 1 / 2) := by
      rcases le_total t 1 with ht1 | ht1
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ht ht1
          (by linarith [(abs_lt.mp hre).1])) (Real.rpow_pos_of_pos ht _).le
      · exact le_add_of_nonneg_of_le (Real.rpow_pos_of_pos ht _).le
          (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [(abs_lt.mp hre).2]))
    have hlog : max 1 |Real.log t| ≤ t ^ (-1 : ℝ) + t ^ (1 : ℝ) := by
      rw [Real.rpow_neg_one, Real.rpow_one]
      refine max_le (by rcases le_total t 1 with ht1 | ht1 <;>
        [linarith [one_le_inv_iff₀.mpr ⟨ht, ht1⟩]; linarith [inv_pos.mpr ht]]) ?_
      rcases le_total t 1 with ht1 | ht1
      · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
        rw [Real.log_inv] at h1
        rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]; linarith [inv_pos.mpr ht]
      · rw [abs_of_nonneg (Real.log_nonneg ht1)]
        linarith [Real.log_le_self ht.le, inv_pos.mpr ht]
    refine (mul_le_mul hrpow hlog (by positivity) (by positivity)).trans_eq ?_
    simp only [add_mul, mul_add, ← Real.rpow_add ht,
      show s₀.re - 5 / 2 + -1 = s₀.re - 7 / 2 by ring,
      show s₀.re - 5 / 2 + 1 = s₀.re - 3 / 2 by ring,
      show s₀.re - 1 / 2 + -1 = s₀.re - 3 / 2 by ring,
      show s₀.re - 1 / 2 + 1 = s₀.re + 1 / 2 by ring]; ring
  refine ⟨ψ, u, hψ_int, fun t _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le, hu_sum, ?_, ?_⟩
    <;> intro q t ht s hs
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      show (3 / 2 : ℂ).re = 3 / 2 by simp, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    exact (mul_le_mul ((le_mul_of_one_le_right (Real.rpow_pos_of_pos ht _).le
      (le_max_left 1 _)).trans (hpow_tot t ht s hs)) (hexp_le q t ht) (Real.exp_pos _).le
      (by positivity)).trans_eq (mul_left_comm _ (u q) _)
  · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
      show (3 / 2 : ℂ).re = 3 / 2 by simp, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    exact (mul_le_mul ((mul_le_mul_of_nonneg_left (le_max_right 1 _)
      (Real.rpow_pos_of_pos ht _).le).trans (hpow_tot t ht s hs)) (hexp_le q t ht)
      (Real.exp_pos _).le (by positivity)).trans_eq (mul_left_comm _ (u q) _)

/-- Entire differentiability of the thermal integral sum
`s ↦ ∑' q : ℕ × ℕ × ℕ, thermalIntegralTerm ξ l r₁ r₂ z s q.1 q.2.1 q.2.2`. -/
theorem differentiable_tsum_thermalIntegralTerm {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    Differentiable ℂ fun s : ℂ ↦
      ∑' q : ℕ × ℕ × ℕ, thermalIntegralTerm ξ l r₁ r₂ z s q.1 q.2.1 q.2.2 := by
  intro s₀
  obtain ⟨ψ, u, hψ_int, _, hu_sum, hbd0, hbd1⟩ :=
    thermalIntegralTerm_bound_aux hξ hl hr₁ hr₂ hz s₀
  let M : ℝ := ∫ t in Set.Ioi (0 : ℝ), ψ t
  let A : ℕ → ℝ := fun k ↦ ξ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / 4
  let B : ℕ × ℕ → ℝ := fun p ↦
    l ^ (2 * (z - 1)) * (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ z
  let F : (ℕ × ℕ × ℕ) → ℂ → ℝ → ℂ := fun q s t ↦
    (t : ℂ) ^ (s - 3 / 2 : ℂ) * Complex.exp (-((A q.1 / t + B q.2 * t : ℝ) : ℂ))
  let F' : (ℕ × ℕ × ℕ) → ℂ → ℝ → ℂ := fun q s t ↦ F q s t * (Real.log t : ℂ)
  have harg : ∀ q : ℕ × ℕ × ℕ, ∀ t : ℝ, A q.1 / t + B q.2 * t =
      ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + l ^ (2 * (z - 1)) *
        (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ z * t :=
    fun q t ↦ by dsimp [A, B]; ring
  have hterm_eq : ∀ q s, thermalIntegralTerm ξ l r₁ r₂ z s q.1 q.2.1 q.2.2 =
      ∫ t in Set.Ioi (0 : ℝ), F q s t := fun q s ↦ by
    rw [thermalIntegralTerm_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [F]; rw [harg q t]
  have hbd0' : ∀ q t, 0 < t → ∀ s ∈ Metric.ball s₀ 1, ‖F q s t‖ ≤ u q * ψ t :=
    fun q t ht s hs ↦ by dsimp [F]; rw [harg q t]; exact hbd0 q t ht s hs
  have hbd1' : ∀ q t, 0 < t → ∀ s ∈ Metric.ball s₀ 1, ‖F' q s t‖ ≤ u q * ψ t :=
    fun q t ht s hs ↦ by
      dsimp [F', F]; rw [mul_right_comm, harg q t]; exact hbd1 q t ht s hs
  have hF_meas : ∀ q s, AEStronglyMeasurable (F q s) (volume.restrict (Set.Ioi 0)) := fun q s ↦
    aestronglyMeasurable_cpow_mul_exp_add_div (s - 3 / 2) (A q.1) (B q.2)
  have hF_int : ∀ q, ∀ s ∈ Metric.ball s₀ 1, IntegrableOn (F q s) (Set.Ioi 0) := fun q s hs ↦
    (hψ_int.const_mul (u q)).mono' (hF_meas q s) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hbd0' q t ht s hs)
  have hF'_meas : ∀ q s, AEStronglyMeasurable (F' q s) (volume.restrict (Set.Ioi 0)) :=
    fun q s ↦ (hF_meas q s).mul
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
  have hterm_deriv : ∀ q, ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun w : ℂ ↦ thermalIntegralTerm ξ l r₁ r₂ z w q.1 q.2.1 q.2.2)
        (∫ t in Set.Ioi (0 : ℝ), F' q s t) s := fun q s hs ↦ by
    rw [show (fun w : ℂ ↦ thermalIntegralTerm ξ l r₁ r₂ z w q.1 q.2.1 q.2.2) =
        fun w : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), F q w t from funext (hterm_eq q)]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds hs)
      (Eventually.of_forall (hF_meas q)) (hF_int q s hs) (hF'_meas q s) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw; exact hbd1' q t ht w hw)
      (hψ_int.const_mul (u q)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
        refine (((?_ : HasDerivAt (fun z' : ℂ ↦ (t : ℂ) ^ (z' - 3 / 2 : ℂ))
          ((t : ℂ) ^ (w - 3 / 2 : ℂ) * (Real.log t : ℂ)) w)).mul_const _).congr_deriv
          (by dsimp [F', F]; ring)
        rw [Complex.ofReal_log ht.le]
        simpa using ((hasDerivAt_id w).sub_const (3 / 2 : ℂ)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne')))).2
  have hg'_bound : ∀ q, ∀ s ∈ Metric.ball s₀ 1,
      ‖∫ t in Set.Ioi (0 : ℝ), F' q s t‖ ≤ u q * M := fun q s hs ↦
    (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      ((hψ_int.const_mul (u q)).mono' (hF'_meas q s).norm (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd1' q t ht s hs))
      (hψ_int.const_mul (u q)) measurableSet_Ioi fun t ht ↦ hbd1' q t ht s hs).trans_eq
      (integral_const_mul _ _))
  have hsum0 : Summable fun q : ℕ × ℕ × ℕ ↦
      thermalIntegralTerm ξ l r₁ r₂ z s₀ q.1 q.2.1 q.2.2 :=
    Summable.of_norm_bounded (hu_sum.mul_right M) fun q ↦ by
      rw [hterm_eq q s₀]
      exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (hF_int q s₀ (Metric.mem_ball_self one_pos)).norm (hψ_int.const_mul (u q))
        measurableSet_Ioi fun t ht ↦
          hbd0' q t ht s₀ (Metric.mem_ball_self one_pos)).trans_eq (integral_const_mul _ _))
  exact (hasDerivAt_tsum_of_isPreconnected (hu_sum.mul_right M) Metric.isOpen_ball
    (convex_ball s₀ 1).isPreconnected hterm_deriv hg'_bound
    (Metric.mem_ball_self one_pos) hsum0 (Metric.mem_ball_self one_pos)).differentiableAt

private lemma poisson_matsubara_heat {ξ l r₁ r₂ z t : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) (ht : 0 < t) :
    let E : ℕ × ℕ → ℝ := fun p ↦
      l ^ (2 * (z - 1)) * (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ z
    (∑' q : ℤ × ℕ × ℕ, Real.exp (-t * matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2)) =
      (ξ / (Real.sqrt (4 * Real.pi) * Real.sqrt t)) * (∑' p : ℕ × ℕ, Real.exp (-t * E p)) +
        (ξ / (Real.sqrt Real.pi * Real.sqrt t)) * ∑' q : ℕ × ℕ × ℕ,
          Real.exp (-(ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + E q.2 * t)) := by
  intro E
  have hfk : Summable fun k : ℤ ↦ Real.exp (-t * (2 * Real.pi * (k : ℝ) / ξ) ^ 2) :=
    (summable_exp_neg_mul_int_sq (by positivity : 0 < t * (2 * Real.pi / ξ) ^ 2)).congr
      fun k ↦ by congr 1; ring
  have hgp : Summable fun p : ℕ × ℕ ↦ Real.exp (-t * E p) := by
    simpa [E, neg_mul, mul_assoc] using
      summable_exp_neg_epstein_rpow hr₁ hr₂ hz (by positivity : 0 < t * l ^ (2 * (z - 1)))
  have hsum_k : Summable fun k : ℕ ↦ Real.exp (-(ξ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t))) :=
    (summable_exp_neg_quad_nat (by positivity : 0 < ξ ^ 2 / (4 * t))).congr
      fun k ↦ by congr 1; ring
  have hprod1 : (∑' q : ℤ × ℕ × ℕ,
        Real.exp (-t * matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2)) =
      (∑' k : ℤ, Real.exp (-t * (2 * Real.pi * (k : ℝ) / ξ) ^ 2)) *
        (∑' p : ℕ × ℕ, Real.exp (-t * E p)) := by
    rw [Summable.tsum_mul_tsum hfk hgp
      (hfk.mul_of_nonneg hgp (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le))]
    exact tsum_congr fun q ↦ by
      rw [matsubaraEigenvalue_def, ← Real.exp_add]; congr 1; dsimp [E]; ring
  have hps := Real.tsum_exp_neg_mul_int_sq (by positivity : 0 < 4 * Real.pi * t / ξ ^ 2)
  have hL : (∑' k : ℤ, Real.exp (-Real.pi * (4 * Real.pi * t / ξ ^ 2) * (k : ℝ) ^ 2)) =
      ∑' k : ℤ, Real.exp (-t * (2 * Real.pi * (k : ℝ) / ξ) ^ 2) :=
    tsum_congr fun k ↦ by congr 1; field_simp; ring
  have hR : (∑' k : ℤ, Real.exp (-Real.pi / (4 * Real.pi * t / ξ ^ 2) * (k : ℝ) ^ 2)) =
      1 + 2 * ∑' k : ℕ, Real.exp (-(ξ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t))) := by
    rw [show (∑' k : ℤ, Real.exp (-Real.pi / (4 * Real.pi * t / ξ ^ 2) * (k : ℝ) ^ 2)) =
        ∑' k : ℤ, Real.exp (-(ξ ^ 2 / (4 * t)) * (k : ℝ) ^ 2) from
      tsum_congr fun k ↦ by congr 1; field_simp,
      tsum_int_exp_neg_mul_sq (by positivity : 0 < ξ ^ 2 / (4 * t))]
    congr 2; exact tsum_congr fun k ↦ by congr 1; ring
  have hsqrt_a : (1 : ℝ) / (4 * Real.pi * t / ξ ^ 2) ^ (1 / 2 : ℝ) =
      ξ / (Real.sqrt (4 * Real.pi) * Real.sqrt t) := by
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div,
      Real.sqrt_div (sq_nonneg ξ), Real.sqrt_sq hξ.le, Real.sqrt_mul (by positivity)]
  have hprod2 : (∑' k : ℕ, Real.exp (-(ξ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t)))) *
        (∑' p : ℕ × ℕ, Real.exp (-t * E p)) =
      ∑' q : ℕ × ℕ × ℕ, Real.exp (-(ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + E q.2 * t)) := by
    rw [hsum_k.tsum_mul_tsum hgp
      (hsum_k.mul_of_nonneg hgp (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le))]
    exact tsum_congr fun q ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hL, hR, hsqrt_a] at hps
  rw [hprod1, hps, mul_add, mul_one, add_mul, mul_assoc (ξ / _), mul_assoc (2 : ℝ), hprod2]
  congr 1; rw [sqrt_four_pi]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr ht).ne']

/-- Analytic continuation of `ζ_O(s)` via Matsubara Poisson resummation: agreement of
`zetaOSeries` with `zetaOCont` for `Re(s) > 1/2 + 1/z` (Eq. 4.7). -/
theorem zetaOSeries_eq_zetaOCont {ξ l r₁ r₂ z : ℝ} {s : ℂ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z)
    (hs : 1 / 2 + 1 / z < s.re) :
    zetaOSeries ξ l r₁ r₂ z s = zetaOCont ξ l r₁ r₂ z s := by
  rw [zetaOSeries_eq_mellin hξ hl hr₁ hr₂ hz hs, zetaOCont_def]; congr 1
  let E : ℕ × ℕ → ℝ := fun p ↦
    l ^ (2 * (z - 1)) * (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ z
  have hE : ∀ p, 0 < E p := fun p ↦ by dsimp [E]; positivity
  have hs12_pos : 0 < (s - 1 / 2).re := by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    linarith [(by positivity : 0 < 1 / z)]
  have hsz_re : 1 < (s.re - 1 / 2) * z := by
    have h2 := mul_lt_mul_of_pos_right (show 1 / z < s.re - 1 / 2 by linarith) hz
    rwa [one_div_mul_cancel hz.ne'] at h2
  have hsz12 : 1 < ((s - 1 / 2) * (z : ℂ)).re := by simpa using hsz_re
  let G₁ : ℕ × ℕ → ℝ → ℂ := fun p t ↦
    (t : ℂ) ^ ((s - 1 / 2) - 1) * Complex.exp (-((E p : ℂ) * (t : ℂ)))
  have hG₁_int : ∀ p, IntegrableOn (G₁ p) (Set.Ioi 0) := fun p ↦
    (integrable_norm_iff (aestronglyMeasurable_cpow_mul_exp_neg_mul ((s - 1 / 2) - 1) (E p))).mp
      ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs12_pos (hE p)).congr_fun
        (fun _ ht ↦ (norm_cpow_mul_exp_Ioi ht).symm) measurableSet_Ioi)
  have hE_sum_real : Summable fun p ↦ (E p) ^ (-(s.re - 1 / 2)) := by
    refine ((summable_epstein_real hr₁ hr₂ hsz_re).mul_left
      (l ^ (-2 * (z - 1) * (s.re - 1 / 2)))).congr fun p ↦ ?_
    dsimp [E]; symm
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hl.le,
      ← Real.rpow_mul (by positivity),
      show 2 * (z - 1) * -(s.re - 1 / 2) = -2 * (z - 1) * (s.re - 1 / 2) by ring,
      show z * -(s.re - 1 / 2) = -((s.re - 1 / 2) * z) by ring]
  have hG₁_norm_sum : Summable fun p ↦ ∫ t in Set.Ioi (0 : ℝ), ‖G₁ p t‖ := by
    refine (hE_sum_real.mul_left (Real.Gamma (s.re - 1 / 2))).congr fun p ↦ ?_; symm
    rw [setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ norm_cpow_mul_exp_Ioi ht,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs12_pos (hE p), one_div,
      Real.inv_rpow (hE p).le, ← Real.rpow_neg (hE p).le, mul_comm,
      show (s - 1 / 2).re = s.re - 1 / 2 by simp]
  have hT1_val : ∫ t in Set.Ioi (0 : ℝ), (∑' p, G₁ p t) =
      Complex.Gamma (s - 1 / 2) * zetaPCont l r₁ r₂ z (s - 1 / 2) := by
    have hEp_eq : ∀ p, (E p : ℂ) ^ (-(s - 1 / 2)) =
        (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * (s - 1 / 2)) *
          ((r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^
            (-(s - 1 / 2) * (z : ℂ)) := fun p ↦ by
      dsimp [E]
      set S : ℝ := r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2
      have hS : 0 < S := by dsimp [S]; positivity
      have hE_pos : 0 < l ^ (2 * (z - 1)) * S ^ z := by positivity
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hE_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hS.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log hE_pos.le, ← Complex.ofReal_log hl.le,
        ← Complex.ofReal_log hS.le, Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hl, Real.log_rpow hS]
      congr 1; push_cast; ring
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hG₁_int hG₁_norm_sum,
      tsum_congr fun p ↦ mellin_cpow_mul_exp_neg_mul hs12_pos (hE p), tsum_mul_left,
      tsum_congr hEp_eq, tsum_mul_left, ← zetaPSeries_def,
      ← zetaPCont_eq_zetaPSeries hl hr₁ hr₂ hz hsz12]
  obtain ⟨ψ, u, hψ_int, _, hu_sum, hbd0, _⟩ := thermalIntegralTerm_bound_aux hξ hl hr₁ hr₂ hz s
  let G₂ : (ℕ × ℕ × ℕ) → ℝ → ℂ := fun q t ↦ (t : ℂ) ^ (s - 3 / 2 : ℂ) *
    Complex.exp (-((ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + E q.2 * t : ℝ) : ℂ))
  have hG₂_meas : ∀ q, AEStronglyMeasurable (G₂ q) (volume.restrict (Set.Ioi 0)) := fun q ↦
    (aestronglyMeasurable_cpow_mul_exp_add_div (s - 3 / 2)
      (ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / 4) (E q.2)).congr
      (Eventually.of_forall fun t ↦ by dsimp [G₂]; congr 2; push_cast; ring)
  have hG₂_int : ∀ q, IntegrableOn (G₂ q) (Set.Ioi 0) := fun q ↦
    (hψ_int.const_mul (u q)).mono' (hG₂_meas q) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hbd0 q t ht s (Metric.mem_ball_self one_pos))
  have hG₂_norm_sum : Summable fun q ↦ ∫ t in Set.Ioi (0 : ℝ), ‖G₂ q t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun q ↦
      (setIntegral_mono_on (hG₂_int q).norm (hψ_int.const_mul (u q)) measurableSet_Ioi
        fun t ht ↦ hbd0 q t ht s (Metric.mem_ball_self one_pos)).trans_eq
        (integral_const_mul _ _)) (hu_sum.mul_right (∫ t in Set.Ioi (0 : ℝ), ψ t))
  have hT2_val : ∫ t in Set.Ioi (0 : ℝ), (∑' q, G₂ q t) =
      ∑' q : ℕ × ℕ × ℕ, thermalIntegralTerm ξ l r₁ r₂ z s q.1 q.2.1 q.2.2 := by
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hG₂_int hG₂_norm_sum]
    exact tsum_congr fun q ↦ by rw [thermalIntegralTerm_def]
  have hcongr_tot : Set.EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) *
        ((∑' q : ℤ × ℕ × ℕ,
          Real.exp (-t * matsubaraEigenvalue ξ l r₁ r₂ z q.1 q.2.1 q.2.2) : ℝ) : ℂ))
      (fun t : ℝ ↦ ((ξ : ℂ) / Real.sqrt (4 * Real.pi)) * (∑' p, G₁ p t) +
        ((ξ : ℂ) / Real.sqrt Real.pi) * (∑' q, G₂ q t)) (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
    dsimp only
    have hsqrt_t : (t : ℂ) ^ (s - 1) / (Real.sqrt t : ℂ) = (t : ℂ) ^ (s - 3 / 2 : ℂ) := by
      have hsq : (Real.sqrt t : ℂ)⁻¹ = (t : ℂ) ^ (-1 / 2 : ℂ) := by
        rw [← Complex.ofReal_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le,
          Complex.ofReal_cpow ht.le]; norm_num
      rw [div_eq_mul_inv, hsq, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
      congr 1; ring
    have hG1_t : (∑' p, G₁ p t) =
        (t : ℂ) ^ (s - 3 / 2 : ℂ) * ((∑' p, Real.exp (-t * E p) : ℝ) : ℂ) := by
      rw [tsum_congr fun p ↦ show G₁ p t =
          (t : ℂ) ^ (s - 3 / 2 : ℂ) * ((Real.exp (-t * E p) : ℝ) : ℂ) by
        simp only [G₁, E, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
        congr 2 <;> ring, tsum_mul_left, ← Complex.ofReal_tsum]
    have hG2_t : (∑' q, G₂ q t) = (t : ℂ) ^ (s - 3 / 2 : ℂ) *
        ((∑' q : ℕ × ℕ × ℕ,
          Real.exp (-(ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + E q.2 * t)) : ℝ) : ℂ) := by
      rw [tsum_congr fun q : ℕ × ℕ × ℕ ↦ show G₂ q t = (t : ℂ) ^ (s - 3 / 2 : ℂ) *
          ((Real.exp (-(ξ ^ 2 * ((q.1 + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + E q.2 * t)) : ℝ) : ℂ) by
        simp only [G₂, Complex.ofReal_exp, Complex.ofReal_neg],
        tsum_mul_left, ← Complex.ofReal_tsum]
    rw [poisson_matsubara_heat hξ hl hr₁ hr₂ hz ht]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
    rw [hG1_t, hG2_t, ← hsqrt_t]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_tot,
    integral_add ((integrable_tsum_of_summable_integral_norm hG₁_int hG₁_norm_sum).const_mul _)
      ((integrable_tsum_of_summable_integral_norm hG₂_int hG₂_norm_sum).const_mul _),
    integral_const_mul, integral_const_mul, hT1_val, hT2_val]
  ring

/-- Analyticity of `zetaOCont` at `s = 0`. -/
theorem analyticAt_zetaOCont_zero {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    AnalyticAt ℂ (zetaOCont ξ l r₁ r₂ z) 0 := by
  rw [funext (zetaOCont_def ξ l r₁ r₂ z)]
  have hgam_half : AnalyticAt ℂ (fun s : ℂ ↦ Complex.Gamma (s - 1 / 2)) 0 := by
    have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.Gamma (s - 1 / 2))
        (Metric.ball (0 : ℂ) (1 / 4)) := fun s hs ↦ by
      have hre : |s.re| < 1 / 4 :=
        (Complex.abs_re_le_norm s).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hs)
      have hne : ∀ m : ℕ, s - 1 / 2 ≠ -(m : ℂ) := fun m hm ↦ by
        have h := congrArg Complex.re hm
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re,
          Complex.neg_re, Complex.natCast_re] at h
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · norm_num at h; linarith [(abs_lt.mp hre).2]
        · linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos, (abs_lt.mp hre).1]
      exact ((Complex.differentiableAt_Gamma _ hne).comp s
        ((differentiableAt_id).sub_const _)).differentiableWithinAt
    exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
  obtain ⟨h0, h1, h2⟩ := sub_half_mul_pos_ne hz
  have hzetaP : AnalyticAt ℂ (fun s : ℂ ↦ zetaPCont l r₁ r₂ z (s - 1 / 2)) 0 :=
    (analyticAt_zetaPCont hl hr₁ hr₂ hz h0 h1 h2).comp_of_eq
      (analyticAt_id.sub analyticAt_const) (by simp)
  exact (Complex.differentiable_one_div_Gamma.analyticAt 0).mul
    (((analyticAt_const.mul hgam_half).mul hzetaP).add (analyticAt_const.mul
      ((differentiable_tsum_thermalIntegralTerm hξ hl hr₁ hr₂ hz).analyticAt 0)))

/-! ## Section 3: Evaluation of `ζ_O'(0)` via Macdonald's `K_{1/2}` (Eq. 4.8) -/

/-- Exact evaluation of the `s = 0` thermal integral via the Basset–Macdonald integral
`K_{-1/2} = K_{1/2}` (`Real.besselK_eq_basset_integral`, `Real.besselK_one_half`). -/
theorem thermalIntegralTerm_zero {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(A / t + B * t)) =
      Real.sqrt (Real.pi / A) * Real.exp (-2 * Real.sqrt (A * B)) := by
  let c : ℝ := Real.sqrt (A / B)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hA hB)
  let x : ℝ := 2 * Real.sqrt (A * B)
  have hx : 0 < x := by dsimp [x]; positivity
  have hbass := Real.besselK_eq_basset_integral (-1 / 2) hx
  rw [show (-1 / 2 : ℝ) - 1 = -3 / 2 by ring, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.besselK_neg_left, Real.besselK_one_half hx] at hbass
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ (-3 / 2 : ℝ) * Real.exp (-(x / 2) * (u + u⁻¹))) 0 (inv_pos.mpr hc)
  rw [mul_zero, smul_eq_mul, inv_inv] at hsub
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
      (c⁻¹ * t) ^ (-3 / 2 : ℝ) * Real.exp (-(x / 2) * (c⁻¹ * t + (c⁻¹ * t)⁻¹))) =
      c ^ (3 / 2 : ℝ) * ∫ t in Set.Ioi (0 : ℝ),
        t ^ (-3 / 2 : ℝ) * Real.exp (-(A / t + B * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hpow : (c⁻¹ * t) ^ (-3 / 2 : ℝ) = c ^ (3 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) := by
      rw [Real.mul_rpow (inv_pos.mpr hc).le ht.le, Real.inv_rpow hc.le,
        ← Real.rpow_neg hc.le, show -(-3 / 2 : ℝ) = 3 / 2 by ring]
    rw [hpow, basset_subst_exponent hA hB rfl, mul_assoc]
  have h1 : c ^ (3 / 2 : ℝ) *
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(A / t + B * t)) =
      c * (2 * Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x)) := by
    rw [← hcongr, hsub, show ∫ u in Set.Ioi (0 : ℝ),
        u ^ (-3 / 2 : ℝ) * Real.exp (-(x / 2) * (u + u⁻¹)) =
        2 * Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x) by linarith [hbass]]
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(A / t + B * t)) =
      c ^ (-3 / 2 : ℝ) * c * (2 * Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x)) := by
    have h3 := congrArg (c ^ (-3 / 2 : ℝ) * ·) h1
    rw [← mul_assoc, ← Real.rpow_add hc, show (-3 / 2 : ℝ) + 3 / 2 = 0 by ring, Real.rpow_zero,
      one_mul] at h3
    exact h3.trans (by ring)
  have hpref : c ^ (-3 / 2 : ℝ) * c * (2 * Real.sqrt (Real.pi / (2 * x))) =
      Real.sqrt (Real.pi / A) := by
    rw [show c ^ (-3 / 2 : ℝ) * c = c ^ (-1 / 2 : ℝ) by
      conv_lhs => rhs; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc]; congr 1; norm_num]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      ← Real.rpow_natCast (c ^ (-1 / 2 : ℝ)) 2, Nat.cast_ofNat, ← Real.rpow_mul hc.le,
      show (-1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one]
    have hc_prod : c * Real.sqrt (A * B) = A := by
      rw [show c = Real.sqrt (A / B) by rfl, ← Real.sqrt_mul (div_nonneg hA.le hB.le),
        show A / B * (A * B) = A ^ 2 by field_simp, Real.sqrt_sq hA.le]
    dsimp [x]; calc c⁻¹ * (2 ^ 2 * (Real.pi / (2 * (2 * Real.sqrt (A * B)))))
        = Real.pi / (c * Real.sqrt (A * B)) := by field_simp
      _ = Real.pi / A := by rw [hc_prod]
  rw [hint_eq, ← mul_assoc, hpref]; congr 2; dsimp [x]; ring

/-- Closed-form evaluation of `thermalIntegralTerm` at `s = 0` for `0 < ξ, l, r₁, r₂, z`. -/
theorem thermalIntegralTerm_eval_zero {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (_hz : 0 < z) (k n m : ℕ) :
    thermalIntegralTerm ξ l r₁ r₂ z 0 k n m =
      (((2 * Real.sqrt Real.pi / (ξ * ((k + 1 : ℕ) : ℝ))) *
        Real.exp (-ξ * ((k + 1 : ℕ) : ℝ) * l ^ (z - 1) *
          (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)) : ℝ) : ℂ) := by
  rw [thermalIntegralTerm_def]
  let A : ℝ := ξ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / 4
  let B : ℝ := l ^ (2 * (z - 1)) * (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) ^ z
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  simp_rw [show ∀ t : ℝ, ξ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / (4 * t) + l ^ (2 * (z - 1)) *
      (r₁ * ((n + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((m + 1 : ℕ) : ℝ) ^ 2) ^ z * t = A / t + B * t by
    intro t; dsimp [A, B]; ring]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((0 : ℂ) - 3 / 2 : ℂ) *
        Complex.exp (-((A / t + B * t : ℝ) : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), t ^ (-3 / 2 : ℝ) * Real.exp (-(A / t + B * t)) : ℝ) : ℂ) := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
      integral_ofReal
    rw [zero_sub, show (-((3 : ℂ) / 2) : ℂ) = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul]; rfl
  rw [hcongr, thermalIntegralTerm_zero hA hB]
  have hpref : Real.sqrt (Real.pi / A) = 2 * Real.sqrt Real.pi / (ξ * ((k + 1 : ℕ) : ℝ)) := by
    dsimp [A]; rw [show Real.pi / (ξ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / 4) =
        Real.pi * (2 / (ξ * ((k + 1 : ℕ) : ℝ))) ^ 2 by ring,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)]; ring
  have hsqrtA : Real.sqrt A = ξ * ((k + 1 : ℕ) : ℝ) / 2 := by
    dsimp [A]; rw [show ξ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 / 4 =
      (ξ * ((k + 1 : ℕ) : ℝ) / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  congr 1; rw [hpref, Real.sqrt_mul hA.le, hsqrtA, sqrt_epstein_prod hl hr₁ hr₂ n m]
  congr 1; congr 1; ring

private lemma zetaPCont_neg_half_im_eq_zero {l r₁ r₂ z : ℝ}
    (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    (zetaPCont l r₁ r₂ z (-1 / 2)).im = 0 := by
  have hep_re : epsteinCompletedCont r₁ r₂ (-1 / 2 * (z : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), t ^ (-z / 2 - 1) * epsteinDualRemainder r₁ r₂ t : ℝ) : ℂ) := by
    rw [show (-1 / 2 : ℂ) * (z : ℂ) = ((-z / 2 : ℝ) : ℂ) by push_cast; ring,
      epsteinCompletedCont_eq_integral_remainder hr₁ hr₂ (by rw [Complex.ofReal_re]; linarith)]
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
      integral_ofReal
    rw [show ((-z / 2 : ℝ) : ℂ) - 1 = ((-z / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul]; rfl
  have hlpow : (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * (-1 / 2)) = ((l ^ (z - 1) : ℝ) : ℂ) := by
    rw [show (-2 * ((z : ℂ) - 1) * (-1 / 2)) = ((z - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow hl.le]
  have hgamC : (Complex.Gamma (-1 / 2 * (z : ℂ)))⁻¹ = (((Real.Gamma (-z / 2))⁻¹ : ℝ) : ℂ) := by
    rw [show (-1 / 2 : ℂ) * (z : ℂ) = ((-z / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.ofReal_inv]
  rw [zetaPCont_def, hlpow, hgamC, hep_re]; simp only [← Complex.ofReal_mul, Complex.ofReal_im]

/-- Exact evaluation of `ζ_O'(0)` for `0 < ξ, l, r₁, r₂, z` (Eq. 4.8). -/
theorem hasDerivAt_zetaOCont_zero {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    HasDerivAt (zetaOCont ξ l r₁ r₂ z) (zetaODerivZero ξ l r₁ r₂ z : ℂ) 0 := by
  let H : ℂ → ℂ := fun s ↦
    (ξ : ℂ) / Real.sqrt (4 * Real.pi) * Complex.Gamma (s - 1 / 2) *
        zetaPCont l r₁ r₂ z (s - 1 / 2) +
      (ξ : ℂ) / Real.sqrt Real.pi *
        ∑' q : ℕ × ℕ × ℕ, thermalIntegralTerm ξ l r₁ r₂ z s q.1 q.2.1 q.2.2
  have hgam_inv : HasDerivAt (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) 1 0 := by
    rw [funext Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
    refine ((hasDerivAt_id (0 : ℂ)).mul
      ((Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)) 0).hasDerivAt
      ).congr_deriv (by simp)
  have hH_diff : DifferentiableAt ℂ H 0 := by
    have hgam_half : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (s - 1 / 2)) 0 :=
      (Complex.differentiableAt_Gamma _ fun m hm ↦ by
        have h := congrArg Complex.re hm
        simp only [zero_sub, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
          Complex.natCast_re] at h
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · norm_num at h
        · linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos]).comp 0
        ((differentiableAt_id).sub_const _)
    obtain ⟨h0, h1, h2⟩ := sub_half_mul_pos_ne hz
    exact (((differentiableAt_const _).mul hgam_half).mul
      (((analyticAt_zetaPCont hl hr₁ hr₂ hz h0 h1 h2).differentiableAt).comp 0
        ((differentiableAt_id).sub_const _))).add ((differentiableAt_const _).mul
      (differentiable_tsum_thermalIntegralTerm hξ hl hr₁ hr₂ hz 0))
  have hprod :
      HasDerivAt (zetaOCont ξ l r₁ r₂ z) (1 * H 0 + (Complex.Gamma 0)⁻¹ * deriv H 0) 0 := by
    rw [funext (zetaOCont_def ξ l r₁ r₂ z)]
    exact hgam_inv.mul hH_diff.hasDerivAt
  refine hprod.congr_deriv ?_
  rw [Complex.Gamma_zero, inv_zero, zero_mul, add_zero, one_mul]
  have hgam_neg_half : Complex.Gamma (-1 / 2 : ℂ) = ((-2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h1 := Complex.Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq] at h1
    exact mul_left_cancel₀ (by norm_num : (-1 / 2 : ℂ) ≠ 0) (by rw [← h1]; push_cast; ring)
  have hzetaP_re : zetaPCont l r₁ r₂ z (-1 / 2) = ((zetaPCont l r₁ r₂ z (-1 / 2)).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (Complex.ext rfl (by
      rw [Complex.conj_im, zetaPCont_neg_half_im_eq_zero hl hr₁ hr₂ hz, neg_zero]))).symm
  have hterm_simp : ((ξ : ℂ) / Real.sqrt Real.pi) *
        ∑' q : ℕ × ℕ × ℕ, thermalIntegralTerm ξ l r₁ r₂ z 0 q.1 q.2.1 q.2.2 =
      ((2 * ∑' q : ℕ × ℕ × ℕ, (1 / ((q.1 + 1 : ℕ) : ℝ)) *
        Real.exp (-ξ * ((q.1 + 1 : ℕ) : ℝ) * l ^ (z - 1) *
          (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 +
            r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)) : ℝ) : ℂ) := by
    rw [tsum_congr fun q : ℕ × ℕ × ℕ ↦
        thermalIntegralTerm_eval_zero hξ hl hr₁ hr₂ hz q.1 q.2.1 q.2.2,
      ← Complex.ofReal_tsum, ← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1; rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun q ↦ by field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hξ.ne']
  have hfirst : (ξ : ℂ) / ((2 * Real.sqrt Real.pi : ℝ) : ℂ) *
      ((-2 * Real.sqrt Real.pi : ℝ) : ℂ) * ((zetaPCont l r₁ r₂ z (-1 / 2)).re : ℂ) =
      ((-ξ * (zetaPCont l r₁ r₂ z (-1 / 2)).re : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']
  dsimp only [H]
  rw [show (0 : ℂ) - 1 / 2 = -1 / 2 by ring, hgam_neg_half, hzetaP_re, sqrt_four_pi,
    hterm_simp, zetaODerivZero_def, hfirst, ← Complex.ofReal_add]

/-- Formula `deriv (zetaOCont ξ l r₁ r₂ z) 0 = zetaODerivZero ξ l r₁ r₂ z` (Eq. 4.8). -/
theorem deriv_zetaOCont_zero {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    deriv (zetaOCont ξ l r₁ r₂ z) 0 = (zetaODerivZero ξ l r₁ r₂ z : ℂ) :=
  (hasDerivAt_zetaOCont_zero hξ hl hr₁ hr₂ hz).deriv

/-! ## Section 4: Thermal Casimir Energy `E_C(ξ)` (Eq. 4.9) -/

private lemma bose_tsum_exp {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, Real.exp (-x * ((k + 1 : ℕ) : ℝ))) = 1 / (Real.exp x - 1) := by
  let r : ℝ := Real.exp (-x)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : (∑' k : ℕ, Real.exp (-x * ((k + 1 : ℕ) : ℝ))) = r / (1 - r) := by
    rw [show (fun k : ℕ ↦ Real.exp (-x * ((k + 1 : ℕ) : ℝ))) = fun k : ℕ ↦ r ^ (k + 1) from
      funext fun k ↦ by dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr1]; ring
  have h1 : Real.exp x * r = 1 := by dsimp [r]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hgeom, div_eq_div_iff (by linarith) (by linarith [Real.one_lt_exp_iff.mpr hx])]
  linear_combination h1

private lemma bose_denom_lower_bound {a b : ℝ} (hab : a ≤ b) :
    (1 - Real.exp (-a)) * Real.exp b ≤ Real.exp b - 1 := by
  have hle : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  have hexp_eq : Real.exp (-b) * Real.exp b = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos b]

/-- Differentiability and exact inverse-temperature derivative of `zetaODerivZero` (Eq. 4.9). -/
theorem hasDerivAt_zetaODerivZero {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    HasDerivAt (fun ξ' : ℝ ↦ zetaODerivZero ξ' l r₁ r₂ z)
      (-2 * casimirEnergyThermal ξ l r₁ r₂ z) ξ := by
  let ω : ℕ × ℕ → ℝ := fun p ↦
    l ^ (z - 1) * (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)
  have hω_pos : ∀ p, 0 < ω p := fun p ↦ by dsimp [ω]; positivity
  have hω_min : ∀ p, ω (0, 0) ≤ ω p := fun p ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity)
      (by simpa only [zero_add, Nat.cast_one, one_pow, mul_one] using
        epstein_ge_add hr₁.le hr₂.le p) (by positivity)) (by positivity)
  let g : (ℕ × ℕ × ℕ) → ℝ → ℝ := fun q η ↦
    (1 / ((q.1 + 1 : ℕ) : ℝ)) * Real.exp (-η * ((q.1 + 1 : ℕ) : ℝ) * ω q.2)
  let g' : (ℕ × ℕ × ℕ) → ℝ → ℝ := fun q η ↦ -ω q.2 * Real.exp (-η * ((q.1 + 1 : ℕ) : ℝ) * ω q.2)
  let c₁ : ℝ := (ξ / 4) * ω (0, 0)
  let c₂ : ℝ := (ξ / 8) * l ^ (z - 1)
  have hc₁ : 0 < c₁ := mul_pos (by positivity) (hω_pos (0, 0))
  have hu_k := summable_exp_neg_linear_nat hc₁
  have hu_nm :=
    summable_exp_neg_epstein_rpow hr₁ hr₂ (half_pos hz) (show 0 < c₂ by dsimp [c₂]; positivity)
  have hu_sum : Summable fun q : ℕ × ℕ × ℕ ↦ (8 / ξ) * Real.exp (-c₁ * ((q.1 + 1 : ℕ) : ℝ)) *
      Real.exp (-c₂ * (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^
        (z / 2)) :=
    (hu_k.mul_left (8 / ξ)).mul_of_nonneg hu_nm (fun _ ↦ by positivity)
      (fun _ ↦ (Real.exp_pos _).le)
  have hlin_bd : ∀ q : ℕ × ℕ × ℕ, ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      α * ω (0, 0) * ((q.1 + 1 : ℕ) : ℝ) + β * ω q.2 ≤
        (α + β) * ((q.1 + 1 : ℕ) : ℝ) * ω q.2 := fun q α β hα hβ ↦ by
    have hk1 : (1 : ℝ) ≤ ((q.1 + 1 : ℕ) : ℝ) := by norm_cast; omega
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hω_min q.2) hα)
      (by positivity : 0 ≤ ((q.1 + 1 : ℕ) : ℝ))
    nlinarith [mul_nonneg hβ (hω_pos q.2).le]
  have hg_deriv : ∀ q, ∀ η ∈ Set.Ioi (ξ / 2), HasDerivAt (g q) (g' q η) η := fun q η _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x * ((q.1 + 1 : ℕ) : ℝ) * ω q.2)
        (-((q.1 + 1 : ℕ) : ℝ) * ω q.2) η := by
      simpa using ((hasDerivAt_id η).neg.mul_const ((q.1 + 1 : ℕ) : ℝ)).mul_const (ω q.2)
    refine ((h1.exp).const_mul (1 / ((q.1 + 1 : ℕ) : ℝ))).congr_deriv ?_; dsimp [g']; field_simp
  have hg'_bound : ∀ q, ∀ η ∈ Set.Ioi (ξ / 2), ‖g' q η‖ ≤ (8 / ξ) *
      Real.exp (-c₁ * ((q.1 + 1 : ℕ) : ℝ)) * Real.exp (-c₂ *
        (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)) :=
    fun q η (hη : ξ / 2 < η) ↦ by
      dsimp only [g']; rw [Real.norm_eq_abs, neg_mul, abs_neg, abs_of_pos (by positivity)]
      have hlin : (ξ / 4) * ω (0, 0) * ((q.1 + 1 : ℕ) : ℝ) + (ξ / 4) * ω q.2 ≤
          η * ((q.1 + 1 : ℕ) : ℝ) * ω q.2 := by
        nlinarith [hlin_bd q (ξ / 4) (ξ / 4) (by positivity) (by positivity),
          mul_pos (by positivity : 0 < ((q.1 + 1 : ℕ) : ℝ)) (hω_pos q.2)]
      have hexp_split : Real.exp (-η * ((q.1 + 1 : ℕ) : ℝ) * ω q.2) ≤
          Real.exp (-c₁ * ((q.1 + 1 : ℕ) : ℝ)) * Real.exp (-(ξ / 8) * ω q.2) *
            Real.exp (-(ξ / 8) * ω q.2) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [c₁]; linarith)
      have hxe : ω q.2 * Real.exp (-(ξ / 8) * ω q.2) ≤ 8 / ξ := by
        simpa [one_div] using mul_exp_neg_le (x := ω q.2) (by positivity : 0 < ξ / 8)
      rw [show -c₂ * (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^
          (z / 2) = -(ξ / 8) * ω q.2 by dsimp [c₂, ω]; ring]
      calc ω q.2 * Real.exp (-η * ((q.1 + 1 : ℕ) : ℝ) * ω q.2)
          ≤ (ω q.2 * Real.exp (-(ξ / 8) * ω q.2)) *
              Real.exp (-c₁ * ((q.1 + 1 : ℕ) : ℝ)) * Real.exp (-(ξ / 8) * ω q.2) := by
            linarith [mul_le_mul_of_nonneg_left hexp_split (hω_pos q.2).le]
        _ ≤ (8 / ξ) * Real.exp (-c₁ * ((q.1 + 1 : ℕ) : ℝ)) * Real.exp (-(ξ / 8) * ω q.2) := by
            gcongr
  have hg_sum0 : Summable fun q ↦ g q ξ := by
    refine Summable.of_nonneg_of_le (fun q ↦ by dsimp [g]; positivity) (fun q ↦ ?_)
      (hu_k.mul_of_nonneg hu_nm (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le))
    have hdiv : 1 / ((q.1 + 1 : ℕ) : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
    have hlin : c₁ * ((q.1 + 1 : ℕ) : ℝ) + (ξ / 8) * ω q.2 ≤
        ξ * ((q.1 + 1 : ℕ) : ℝ) * ω q.2 := by
      dsimp [c₁]; nlinarith [hlin_bd q (ξ / 4) (ξ / 8) (by positivity) (by positivity),
        mul_pos (by positivity : 0 < ((q.1 + 1 : ℕ) : ℝ)) (hω_pos q.2)]
    dsimp [g]; rw [← Real.exp_add, show -c₂ * (r₁ * ((q.2.1 + 1 : ℕ) : ℝ) ^ 2 +
        r₂ * ((q.2.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2) = -(ξ / 8) * ω q.2 by dsimp [c₂, ω]; ring]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hdiv).trans (Real.exp_le_exp.mpr (by linarith))
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioi isPreconnected_Ioi
    hg_deriv hg'_bound (half_lt_self hξ) hg_sum0 (half_lt_self hξ)
  have hg'_sum : Summable fun q ↦ g' q ξ :=
    Summable.of_norm_bounded hu_sum fun q ↦ hg'_bound q ξ (half_lt_self hξ)
  have hsum_eval : ∑' q : ℕ × ℕ × ℕ, g' q ξ = -casimirEnergyThermalCorrection ξ l r₁ r₂ z := by
    let e : ℕ × (ℕ × ℕ) ≃ (ℕ × ℕ) × ℕ := Equiv.prodComm ℕ (ℕ × ℕ)
    have hcomp : Summable fun p : (ℕ × ℕ) × ℕ ↦ g' (e.symm p) ξ :=
      hg'_sum.comp_injective e.symm.injective
    rw [← e.symm.tsum_eq (fun q ↦ g' q ξ),
      hcomp.tsum_prod' (fun _ ↦ hcomp.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2)]
    have hinner : ∀ p : ℕ × ℕ, (∑' k : ℕ, g' (e.symm (p, k)) ξ) =
        -(ω p / (Real.exp (ξ * ω p) - 1)) := fun p ↦ by
      change (∑' k : ℕ, -ω p * Real.exp (-ξ * ((k + 1 : ℕ) : ℝ) * ω p)) = _
      rw [tsum_congr fun k ↦ show -ω p * Real.exp (-ξ * ((k + 1 : ℕ) : ℝ) * ω p) =
          -ω p * Real.exp (-(ξ * ω p) * ((k + 1 : ℕ) : ℝ)) by congr 2; ring,
        tsum_mul_left, bose_tsum_exp (mul_pos hξ (hω_pos p))]; ring
    simp_rw [hinner, tsum_neg, casimirEnergyThermalCorrection_def]
    congr 1; rw [← tsum_mul_left]
    exact tsum_congr fun p ↦ by dsimp [ω]; rw [mul_div_assoc', mul_assoc]
  rw [hsum_eval] at htsum_deriv
  rw [show (fun ξ' : ℝ ↦ zetaODerivZero ξ' l r₁ r₂ z) = fun ξ' : ℝ ↦
      -ξ' * (zetaPCont l r₁ r₂ z (-1 / 2)).re + 2 * ∑' q : ℕ × ℕ × ℕ, g q ξ' from
    funext fun ξ' ↦ by
      rw [zetaODerivZero_def]; congr 2
      exact tsum_congr fun q ↦ by dsimp [g, ω]; congr 1; congr 1; ring]
  have hlin : HasDerivAt (fun ξ' : ℝ ↦ -ξ' * (zetaPCont l r₁ r₂ z (-1 / 2)).re)
      (-(zetaPCont l r₁ r₂ z (-1 / 2)).re) ξ := by
    simpa using ((hasDerivAt_id ξ).neg.mul_const ((zetaPCont l r₁ r₂ z (-1 / 2)).re))
  refine (hlin.add (htsum_deriv.const_mul 2)).congr_deriv ?_
  rw [casimirEnergyThermal_def, casimirEnergyZeroT_def]; ring

/-- Thermal Casimir energy `E_C(ξ) = -(1/2) ∂_ξ ζ_O'(0)` (Eq. 4.9). -/
theorem hasDerivAt_casimirEnergyThermal {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    HasDerivAt (fun ξ' : ℝ ↦ -(1 / 2 : ℝ) * (deriv (zetaOCont ξ' l r₁ r₂ z) 0).re)
      (casimirEnergyThermal ξ l r₁ r₂ z) ξ := by
  have hev : (fun ξ' : ℝ ↦ -(1 / 2 : ℝ) * (deriv (zetaOCont ξ' l r₁ r₂ z) 0).re) =ᶠ[𝓝 ξ]
      fun ξ' : ℝ ↦ -(1 / 2 : ℝ) * zetaODerivZero ξ' l r₁ r₂ z := by
    filter_upwards [Ioi_mem_nhds hξ] with ξ' hξ'
    rw [deriv_zetaOCont_zero hξ' hl hr₁ hr₂ hz, Complex.ofReal_re]
  refine (((hasDerivAt_zetaODerivZero hξ hl hr₁ hr₂ hz).const_mul (-(1 / 2 : ℝ))).congr_deriv
    (by ring)).congr_of_eventuallyEq hev

/-- Derivative identity `-(1/2) ∂_ξ zetaODerivZero = casimirEnergyThermal` (Eq. 4.9). -/
theorem neg_half_mul_deriv_zetaODerivZero {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    -(1 / 2 : ℝ) * deriv (fun ξ' : ℝ ↦ zetaODerivZero ξ' l r₁ r₂ z) ξ =
      casimirEnergyThermal ξ l r₁ r₂ z := by
  rw [(hasDerivAt_zetaODerivZero hξ hl hr₁ hr₂ hz).deriv]; ring

/-! ## Section 5: Qualitative Thermal Properties (Positivity, Monotonicity, Attractiveness) -/

/-- Summability of the thermal Bose–Einstein Casimir correction series for
`0 < ξ, l, r₁, r₂, z`. -/
theorem summable_casimirEnergyThermalCorrection {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    Summable fun p : ℕ × ℕ ↦
      (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2) /
        (Real.exp (ξ * l ^ (z - 1) *
          (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)) - 1) := by
  let ω : ℕ × ℕ → ℝ := fun p ↦
    l ^ (z - 1) * (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)
  have hω_pos : ∀ p, 0 < ω p := fun p ↦ by dsimp [ω]; positivity
  have hω_min : ∀ p, ω (0, 0) ≤ ω p := fun p ↦ mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity)
      (by simpa only [zero_add, Nat.cast_one, one_pow, mul_one] using
        epstein_ge_add hr₁.le hr₂.le p) (by positivity)) (by positivity)
  let c0 : ℝ := 1 - Real.exp (-ξ * ω (0, 0))
  have hc0 : 0 < c0 := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hω_pos (0, 0)]))
  let C : ℝ := 2 / (ξ * l ^ (z - 1) * c0)
  refine Summable.of_nonneg_of_le (fun p ↦ div_nonneg (by positivity)
      (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr (by positivity)).le)) (fun p ↦ ?_)
    ((summable_exp_neg_epstein_rpow hr₁ hr₂ (half_pos hz)
      (by positivity : 0 < (ξ / 2) * l ^ (z - 1))).mul_left C)
  have hexp_ge : c0 * Real.exp (ξ * ω p) ≤ Real.exp (ξ * ω p) - 1 := by
    simpa [c0, neg_mul] using bose_denom_lower_bound (mul_le_mul_of_nonneg_left (hω_min p) hξ.le)
  have hxe : ω p * Real.exp (-(ξ / 2) * ω p) ≤ 2 / ξ := by
    simpa [one_div] using mul_exp_neg_le (x := ω p) (by positivity : 0 < ξ / 2)
  have hS : (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2) =
      ω p / l ^ (z - 1) := by dsimp [ω]; field_simp
  rw [show -((ξ / 2) * l ^ (z - 1)) * (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
      r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2) = -(ξ / 2) * ω p by dsimp [ω]; ring,
    show ξ * l ^ (z - 1) * (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 +
      r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2) = ξ * ω p by dsimp [ω]; ring, hS]
  calc ω p / l ^ (z - 1) / (Real.exp (ξ * ω p) - 1)
      ≤ ω p / l ^ (z - 1) / (c0 * Real.exp (ξ * ω p)) := by gcongr
    _ = (ω p * Real.exp (-(ξ / 2) * ω p)) / (l ^ (z - 1) * c0) * Real.exp (-(ξ / 2) * ω p) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, ← Real.exp_neg,
          show -(ξ * ω p) = -(ξ / 2) * ω p + -(ξ / 2) * ω p by ring, Real.exp_add]; ring
    _ ≤ (2 / ξ) / (l ^ (z - 1) * c0) * Real.exp (-(ξ / 2) * ω p) := by gcongr
    _ = C * Real.exp (-(ξ / 2) * ω p) := by dsimp [C]; ring

/-- Strict positivity of the thermal Casimir energy correction for all `0 < ξ, l, r₁, r₂, z`. -/
theorem casimirEnergyThermalCorrection_pos {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    0 < casimirEnergyThermalCorrection ξ l r₁ r₂ z := by
  rw [casimirEnergyThermalCorrection_def]
  refine mul_pos (Real.rpow_pos_of_pos hl _)
    ((summable_casimirEnergyThermalCorrection hξ hl hr₁ hr₂ hz).tsum_pos
      (fun _ ↦ div_nonneg (by positivity)
        (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr (by positivity)).le))
      (0, 0) (div_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))))

/-- For every positive even integer `z = 2k`, the zero-temperature Casimir energy vanishes while
the total finite-temperature Casimir energy `E_C(ξ)` is strictly positive (`main.tex:652, 681`).
-/
theorem casimirEnergyThermal_even_pos {ξ l r₁ r₂ : ℝ} {k : ℕ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hk : 1 ≤ k) :
    0 < casimirEnergyThermal ξ l r₁ r₂ (2 * (k : ℝ)) := by
  rw [casimirEnergyThermal_def, casimirEnergyZeroT_even_eq_zero hl hr₁ hr₂ hk, zero_add]
  exact casimirEnergyThermalCorrection_pos hξ hl hr₁ hr₂ (by positivity)

/-- Temperature monotonicity of the thermal Casimir energy: for `0 < ξ₁ < ξ₂` (i.e. `T₁ > T₂`),
`E_C(ξ₂) < E_C(ξ₁)`. -/
theorem casimirEnergyThermal_strictAnti_xi {ξ₁ ξ₂ l r₁ r₂ z : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ : ξ₁ < ξ₂) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    casimirEnergyThermal ξ₂ l r₁ r₂ z < casimirEnergyThermal ξ₁ l r₁ r₂ z := by
  have hξ₂ : 0 < ξ₂ := hξ₁.trans hξ
  rw [casimirEnergyThermal_def, casimirEnergyThermal_def, add_lt_add_iff_left,
    casimirEnergyThermalCorrection_def, casimirEnergyThermalCorrection_def]
  refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hl _)
  have hlt : ∀ S : ℝ, 0 < S → S / (Real.exp (ξ₂ * l ^ (z - 1) * S) - 1) <
      S / (Real.exp (ξ₁ * l ^ (z - 1) * S) - 1) := fun S hS ↦ by
    have he1 : 1 < Real.exp (ξ₁ * l ^ (z - 1) * S) := Real.one_lt_exp_iff.mpr (by positivity)
    have he2 : Real.exp (ξ₁ * l ^ (z - 1) * S) < Real.exp (ξ₂ * l ^ (z - 1) * S) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hξ (Real.rpow_pos_of_pos hl _)) hS)
    exact div_lt_div_of_pos_left hS (by linarith) (by linarith)
  exact (summable_casimirEnergyThermalCorrection hξ₂ hl hr₁ hr₂ hz).tsum_lt_tsum (i := (0, 0))
    (fun p ↦ (hlt _ (by positivity)).le) (hlt _ (by positivity))
    (summable_casimirEnergyThermalCorrection hξ₁ hl hr₁ hr₂ hz)

/-- Spatial derivative of the Bose–Einstein thermal kernel `g(ξ, x) = x / (exp(ξ x) - 1)` for
`0 < ξ, 0 < x`. -/
theorem hasDerivAt_thermalBose_x {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ y / (Real.exp (ξ * y) - 1))
      ((Real.exp (ξ * x) * (1 - ξ * x) - 1) / (Real.exp (ξ * x) - 1) ^ 2) x := by
  have hden : Real.exp (ξ * x) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hξ hx))).ne'
  have hden_d : HasDerivAt (fun y : ℝ ↦ Real.exp (ξ * y) - 1) (ξ * Real.exp (ξ * x)) x :=
    (((hasDerivAt_id x).const_mul ξ).exp.sub_const 1).congr_deriv (by simp [mul_comm])
  refine ((hasDerivAt_id x).div hden_d hden).congr_deriv ?_; simp only [id_eq]; ring

/-- Negativity `∂_x g(ξ, x) < 0` for `g(ξ, x) = x / (exp(ξ x) - 1)` when `0 < ξ, 0 < x`. -/
theorem deriv_thermalBose_x_neg {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    deriv (fun y : ℝ ↦ y / (Real.exp (ξ * y) - 1)) x < 0 := by
  rw [(hasDerivAt_thermalBose_x hξ hx).deriv]
  have hux : 0 < ξ * x := mul_pos hξ hx
  have hadd : 1 - ξ * x < Real.exp (-(ξ * x)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr hux.ne')
  have h1 : Real.exp (ξ * x) * (1 - ξ * x) < Real.exp (ξ * x) * Real.exp (-(ξ * x)) :=
    mul_lt_mul_of_pos_left hadd (Real.exp_pos _)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  exact div_neg_of_neg_of_pos (by linarith)
    (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hux)))

private lemma aux_bose_factor_pos {u : ℝ} (hu : 0 < u) :
    0 < (u - 2) * Real.exp u + (u + 2) := by
  let f : ℝ → ℝ := fun t ↦ (t - 2) * Real.exp t + (t + 2)
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ by
      rw [interior_Ici] at ht
      have hd : HasDerivAt f ((t - 1) * Real.exp t + 1) t :=
        ((((hasDerivAt_id t).sub_const 2).mul (Real.hasDerivAt_exp t)).add
          ((hasDerivAt_id t).add_const 2)).congr_deriv (by simp only [id_eq]; ring)
      have hadd : 1 - t < Real.exp (-t) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')
      have h1 := mul_lt_mul_of_pos_left hadd (Real.exp_pos t)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; rw [hd.deriv]; linarith
  exact (show f 0 = 0 by dsimp [f]; simp) ▸ hmono (Set.mem_Ici.mpr le_rfl) hu.le hu

/-- Inverse-temperature derivative `∂_ξ (∂_x g(ξ, x))` for `g(ξ, x) = x / (exp(ξ x) - 1)` when
`0 < ξ, 0 < x`. -/
theorem hasDerivAt_deriv_thermalBose_xi {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    HasDerivAt (fun η : ℝ ↦ deriv (fun y : ℝ ↦ y / (Real.exp (η * y) - 1)) x)
      (x * Real.exp (ξ * x) * ((ξ * x - 2) * Real.exp (ξ * x) + (ξ * x + 2)) /
        (Real.exp (ξ * x) - 1) ^ 3) ξ := by
  have hev : (fun η : ℝ ↦ deriv (fun y : ℝ ↦ y / (Real.exp (η * y) - 1)) x) =ᶠ[𝓝 ξ]
      fun η : ℝ ↦ (Real.exp (η * x) * (1 - η * x) - 1) / (Real.exp (η * x) - 1) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hξ] with η hη; exact (hasDerivAt_thermalBose_x hη hx).deriv
  have hexp_d : HasDerivAt (fun η : ℝ ↦ Real.exp (η * x)) (x * Real.exp (ξ * x)) ξ :=
    ((hasDerivAt_id ξ).mul_const x).exp.congr_deriv (by simp [mul_comm])
  have h1 : HasDerivAt (fun η : ℝ ↦ Real.exp (η * x) * (1 - η * x) - 1)
      (-x * (ξ * x) * Real.exp (ξ * x)) ξ :=
    ((hexp_d.mul (by simpa using ((hasDerivAt_id ξ).mul_const x).const_sub 1)).sub_const
      1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun η : ℝ ↦ (Real.exp (η * x) - 1) ^ 2)
      (2 * (Real.exp (ξ * x) - 1) * (x * Real.exp (ξ * x))) ξ :=
    ((hexp_d.sub_const 1).pow 2).congr_deriv (by ring)
  have hden : Real.exp (ξ * x) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hξ hx))).ne'
  refine ((h1.div h2 (pow_ne_zero 2 hden)).congr_deriv ?_).congr_of_eventuallyEq hev
  field_simp; ring

/-- Positivity `∂_ξ (∂_x g(ξ, x)) > 0` for `0 < ξ, 0 < x` (so `|∂_x g(ξ, x)|` strictly increases
with temperature `T = 1/ξ`). -/
theorem deriv_xi_deriv_x_thermalBose_pos {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 < x) :
    0 < deriv (fun η : ℝ ↦ deriv (fun y : ℝ ↦ y / (Real.exp (η * y) - 1)) x) ξ := by
  rw [(hasDerivAt_deriv_thermalBose_xi hξ hx).deriv]
  have hux : 0 < ξ * x := mul_pos hξ hx
  exact div_pos (mul_pos (mul_pos hx (Real.exp_pos _)) (aux_bose_factor_pos hux))
    (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hux)) 3)

private lemma thermalForce_term_bound {ξ l r₀ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₀ : 0 < r₀) (hr₂ : 0 < r₂) (hz : 0 < z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : ℕ × ℕ) (r : ℝ), r₀ ≤ r →
      ‖deriv (fun y : ℝ ↦ y / (Real.exp (ξ * y) - 1))
          (l ^ (z - 1) * (r * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^
            (z / 2)) *
        (l ^ (z - 1) * (z / 2) *
          (r * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2 - 1) *
          ((p.1 + 1 : ℕ) : ℝ) ^ 2)‖ ≤
        K * Real.exp (-((ξ / 2) * l ^ (z - 1)) *
          (r₀ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)) := by
  let ω₀ : ℝ := l ^ (z - 1) * (r₀ + r₂) ^ (z / 2)
  let c₀ : ℝ := 1 - Real.exp (-ξ * ω₀)
  let K : ℝ := (z / (2 * r₀)) * (10 / (c₀ ^ 2 * ξ))
  have hω₀ : 0 < ω₀ := by dsimp [ω₀]; positivity
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  refine ⟨K, by dsimp [K]; positivity, fun p r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr₀.trans_le hr
  set S : ℝ := r * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2
  set S₀ : ℝ := r₀ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2
  set ω : ℝ := l ^ (z - 1) * S ^ (z / 2)
  set dω : ℝ := l ^ (z - 1) * (z / 2) * S ^ (z / 2 - 1) * ((p.1 + 1 : ℕ) : ℝ) ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hS₀_le : S₀ ≤ S := by dsimp [S₀, S]; nlinarith [sq_nonneg ((p.1 + 1 : ℕ) : ℝ)]
  have hω₀_le : ω₀ ≤ ω := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    ((epstein_ge_add hr₀.le hr₂.le p).trans hS₀_le) (by positivity)) (by positivity)
  have hSp : ((p.1 + 1 : ℕ) : ℝ) ^ 2 ≤ (1 / r₀) * S := by
    calc ((p.1 + 1 : ℕ) : ℝ) ^ 2 = (1 / r₀) * (r₀ * ((p.1 + 1 : ℕ) : ℝ) ^ 2) := by field_simp
      _ ≤ (1 / r₀) * S := by
          dsimp [S]; gcongr; exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  have hdω_le : dω ≤ (z / (2 * r₀)) * ω := by
    have hpow : S ^ (z / 2 - 1) * S = S ^ (z / 2) := by
      conv_rhs => rw [show z / 2 = (z / 2 - 1) + 1 by ring, Real.rpow_add hS, Real.rpow_one]
    calc dω ≤ l ^ (z - 1) * (z / 2) * S ^ (z / 2 - 1) * ((1 / r₀) * S) := by dsimp [dω]; gcongr
      _ = (z / (2 * r₀)) * ω := by dsimp [ω]; linear_combination (z / (2 * r₀)) * l ^ (z - 1) * hpow
  have hdb_le : |deriv (fun y : ℝ ↦ y / (Real.exp (ξ * y) - 1)) ω| ≤
      ((1 + ξ * ω) / c₀ ^ 2) * Real.exp (-ξ * ω) := by
    rw [abs_of_neg (deriv_thermalBose_x_neg hξ hω),
      (hasDerivAt_thermalBose_x hξ hω).deriv, ← neg_div]
    have hexp_ge : c₀ * Real.exp (ξ * ω) ≤ Real.exp (ξ * ω) - 1 := by
      simpa [c₀, neg_mul] using bose_denom_lower_bound (mul_le_mul_of_nonneg_left hω₀_le hξ.le)
    have hden_ge : c₀ ^ 2 * Real.exp (ξ * ω) ^ 2 ≤ (Real.exp (ξ * ω) - 1) ^ 2 := by
      have h1 : 0 ≤ c₀ * Real.exp (ξ * ω) := mul_nonneg hc₀.le (Real.exp_pos _).le; nlinarith
    calc -(Real.exp (ξ * ω) * (1 - ξ * ω) - 1) / (Real.exp (ξ * ω) - 1) ^ 2
        ≤ ((1 + ξ * ω) * Real.exp (ξ * ω)) / (c₀ ^ 2 * Real.exp (ξ * ω) ^ 2) :=
          div_le_div₀ (by positivity)
            (by nlinarith [Real.one_le_exp (by positivity : 0 ≤ ξ * ω)]) (by positivity) hden_ge
      _ = ((1 + ξ * ω) / c₀ ^ 2) * Real.exp (-ξ * ω) := by
          rw [neg_mul, Real.exp_neg, sq]; field_simp
  have hexp_rem : Real.exp (-(ξ / 2) * ω) ≤
      Real.exp (-((ξ / 2) * l ^ (z - 1)) * S₀ ^ (z / 2)) := by
    have hω_lo : l ^ (z - 1) * S₀ ^ (z / 2) ≤ ω := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hS₀_le (by positivity)) (by positivity)
    rw [show -((ξ / 2) * l ^ (z - 1)) * S₀ ^ (z / 2) =
      -(ξ / 2) * (l ^ (z - 1) * S₀ ^ (z / 2)) by ring]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hdω_nn : 0 ≤ dω := by dsimp [dω]; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdω_nn]
  calc |deriv (fun y : ℝ ↦ y / (Real.exp (ξ * y) - 1)) ω| * dω
      ≤ (((1 + ξ * ω) / c₀ ^ 2) * Real.exp (-ξ * ω)) * ((z / (2 * r₀)) * ω) :=
        mul_le_mul hdb_le hdω_le hdω_nn (by positivity)
    _ = (z / (2 * r₀) / c₀ ^ 2) * (ω * (1 + ξ * ω) * Real.exp (-(ξ / 2) * ω)) *
          Real.exp (-(ξ / 2) * ω) := by
        rw [show Real.exp (-ξ * ω) = Real.exp (-(ξ / 2) * ω) * Real.exp (-(ξ / 2) * ω) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    _ ≤ (z / (2 * r₀) / c₀ ^ 2) * (10 / ξ) * Real.exp (-(ξ / 2) * ω) := by
        have hpoly := one_add_mul_exp_neg_le hξ hω.le; gcongr
    _ ≤ K * Real.exp (-((ξ / 2) * l ^ (z - 1)) * S₀ ^ (z / 2)) := by
        rw [show (z / (2 * r₀) / c₀ ^ 2) * (10 / ξ) = K by dsimp [K]; ring]
        exact mul_le_mul_of_nonneg_left hexp_rem (by dsimp [K]; positivity)

/-- Derivative of `r ↦ casimirEnergyThermalCorrection ξ l r r₂ z` with respect to `r` for
`0 < ξ, l, r, r₂, z`. -/
theorem hasDerivAt_casimirEnergyThermalCorrection_r₁ {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    HasDerivAt (fun r : ℝ ↦ casimirEnergyThermalCorrection ξ l r r₂ z)
      (∑' p : ℕ × ℕ,
        deriv (fun x : ℝ ↦ x / (Real.exp (ξ * x) - 1)) (l ^ (z - 1) *
          (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)) *
        (l ^ (z - 1) * (z / 2) *
          (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2 - 1) *
          ((p.1 + 1 : ℕ) : ℝ) ^ 2)) r₁ := by
  let S : (ℕ × ℕ) → ℝ → ℝ := fun p r ↦ r * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2
  let ω : (ℕ × ℕ) → ℝ → ℝ := fun p r ↦ l ^ (z - 1) * (S p r) ^ (z / 2)
  let bose : ℝ → ℝ := fun x ↦ x / (Real.exp (ξ * x) - 1)
  let f : (ℕ × ℕ) → ℝ → ℝ := fun p r ↦ bose (ω p r)
  let f' : (ℕ × ℕ) → ℝ → ℝ := fun p r ↦
    deriv bose (ω p r) * (l ^ (z - 1) * (z / 2) * (S p r) ^ (z / 2 - 1) * ((p.1 + 1 : ℕ) : ℝ) ^ 2)
  have hf_deriv : ∀ p, ∀ r ∈ Set.Ioo (r₁ / 2) (2 * r₁), HasDerivAt (f p) (f' p r) r := by
    intro p r hr
    have hr0 : 0 < r := lt_trans (half_pos hr₁) hr.1
    have hS : 0 < S p r := by dsimp [S]; positivity
    have hω : 0 < ω p r := mul_pos (Real.rpow_pos_of_pos hl _) (Real.rpow_pos_of_pos hS _)
    have hS_d : HasDerivAt (S p) (((p.1 + 1 : ℕ) : ℝ) ^ 2) r :=
      (((hasDerivAt_id r).mul_const (((p.1 + 1 : ℕ) : ℝ) ^ 2)).add_const
        (r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2)).congr_deriv (by simp)
    have hω_d : HasDerivAt (ω p)
        (l ^ (z - 1) * (z / 2) * (S p r) ^ (z / 2 - 1) * ((p.1 + 1 : ℕ) : ℝ) ^ 2) r :=
      ((hS_d.rpow_const (Or.inl hS.ne')).const_mul (l ^ (z - 1))).congr_deriv (by ring)
    exact ((hasDerivAt_thermalBose_x hξ hω).comp r hω_d).congr_deriv (by
      dsimp [f']; rw [(hasDerivAt_thermalBose_x hξ hω).deriv])
  obtain ⟨K, _, hbd⟩ := thermalForce_term_bound (r₀ := r₁ / 2) hξ hl (half_pos hr₁) hr₂ hz
  have hu_sum : Summable fun p ↦
      K * Real.exp (-((ξ / 2) * l ^ (z - 1)) * (S p (r₁ / 2)) ^ (z / 2)) :=
    (summable_exp_neg_epstein_rpow (half_pos hr₁) hr₂ (half_pos hz)
      (by positivity : 0 < (ξ / 2) * l ^ (z - 1))).mul_left K
  have hf_sum0 : Summable fun p ↦ f p r₁ :=
    ((summable_casimirEnergyThermalCorrection hξ hl hr₁ hr₂ hz).mul_left (l ^ (z - 1))).congr
      fun p ↦ by dsimp [f, bose, ω, S]; field_simp
  have hr1_mem : r₁ ∈ Set.Ioo (r₁ / 2) (2 * r₁) := ⟨by linarith, by linarith⟩
  have htsum_d := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hf_deriv (fun p r hr ↦ hbd p r hr.1.le) hr1_mem hf_sum0 hr1_mem
  rw [show (fun r : ℝ ↦ casimirEnergyThermalCorrection ξ l r r₂ z) = fun r : ℝ ↦ ∑' p, f p r from
    funext fun r ↦ by
      rw [casimirEnergyThermalCorrection_def, ← tsum_mul_left]
      exact tsum_congr fun p ↦ by dsimp [f, bose, ω, S]; rw [mul_div_assoc', mul_assoc]]
  exact htsum_d

private lemma thermalForce_summable {ξ l r₁ r₂ z : ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    Summable fun p : ℕ × ℕ ↦
      -(deriv (fun x : ℝ ↦ x / (Real.exp (ξ * x) - 1)) (l ^ (z - 1) *
          (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2)) *
        (l ^ (z - 1) * (z / 2) *
          (r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (z / 2 - 1) *
          ((p.1 + 1 : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨K, _, hbd⟩ := thermalForce_term_bound (r₀ := r₁) hξ hl hr₁ hr₂ hz
  refine Summable.of_norm_bounded ((summable_exp_neg_epstein_rpow hr₁ hr₂ (half_pos hz)
    (by positivity : 0 < (ξ / 2) * l ^ (z - 1))).mul_left K) fun p ↦ ?_
  rw [norm_neg]; exact hbd p r₁ le_rfl

/-- Attractiveness of the thermal Casimir force contribution `-∂_a E_C^{th}(ξ, a) < 0` for all
`z > 0` whenever `r₁(a) > 0` and `r₁'(a) < 0`. -/
theorem neg_deriv_casimirEnergyThermalCorrection_neg {ξ l r₂ z a dr₁ : ℝ} {r₁ : ℝ → ℝ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁ a) (hr₂ : 0 < r₂) (hz : 0 < z)
    (hdr₁ : HasDerivAt r₁ dr₁ a) (hdr₁_neg : dr₁ < 0) :
    -deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ l (r₁ a') r₂ z) a < 0 := by
  have hcomp := (hasDerivAt_casimirEnergyThermalCorrection_r₁ hξ hl hr₁ hr₂ hz).comp a hdr₁
  change HasDerivAt (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ l (r₁ a') r₂ z) _ a at hcomp
  rw [hcomp.deriv, ← neg_mul, ← tsum_neg]
  exact mul_neg_of_pos_of_neg ((thermalForce_summable hξ hl hr₁ hr₂ hz).tsum_pos
    (fun p ↦ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (deriv_thermalBose_x_neg hξ (by positivity)).le (by positivity)))
    (0, 0) (neg_pos.mpr (mul_neg_of_neg_of_pos
      (deriv_thermalBose_x_neg hξ (by positivity)) (by positivity)))) hdr₁_neg

/-- For every positive even integer `z = 2k`, the total finite-temperature Casimir force
`-∂_a E_C(ξ, a)` agrees with `-∂_a E_C^{th}(ξ, a)` and is strictly attractive. -/
theorem neg_deriv_casimirEnergyThermal_even_neg {ξ l r₂ a dr₁ : ℝ} {r₁ : ℝ → ℝ} {k : ℕ}
    (hξ : 0 < ξ) (hl : 0 < l) (hr₁ : 0 < r₁ a) (hr₂ : 0 < r₂) (hk : 1 ≤ k)
    (hdr₁ : HasDerivAt r₁ dr₁ a) (hdr₁_neg : dr₁ < 0) :
    -deriv (fun a' : ℝ ↦ casimirEnergyThermal ξ l (r₁ a') r₂ (2 * (k : ℝ))) a < 0 := by
  have hev : (fun a' : ℝ ↦ casimirEnergyThermal ξ l (r₁ a') r₂ (2 * (k : ℝ))) =ᶠ[𝓝 a]
      fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ l (r₁ a') r₂ (2 * (k : ℝ)) := by
    filter_upwards [hdr₁.continuousAt.eventually (Ioi_mem_nhds hr₁)] with a' ha'
    rw [casimirEnergyThermal_def, casimirEnergyZeroT_even_eq_zero hl ha' hr₂ hk, zero_add]
  rw [hev.deriv_eq]
  exact neg_deriv_casimirEnergyThermalCorrection_neg hξ hl hr₁ hr₂ (by positivity) hdr₁ hdr₁_neg

/-- Temperature monotonicity of the thermal Casimir force contribution: as temperature increases
(`0 < ξ₁ < ξ₂`), `-∂_a E_C^{th}(ξ₁, a) < -∂_a E_C^{th}(ξ₂, a) < 0`. -/
theorem neg_deriv_casimirEnergyThermalCorrection_strictMono_xi
    {ξ₁ ξ₂ l r₂ z a dr₁ : ℝ} {r₁ : ℝ → ℝ}
    (hξ₁ : 0 < ξ₁) (hξ : ξ₁ < ξ₂) (hl : 0 < l) (hr₁ : 0 < r₁ a) (hr₂ : 0 < r₂) (hz : 0 < z)
    (hdr₁ : HasDerivAt r₁ dr₁ a) (hdr₁_neg : dr₁ < 0) :
    -deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₁ l (r₁ a') r₂ z) a <
      -deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₂ l (r₁ a') r₂ z) a := by
  have hξ₂ : 0 < ξ₂ := hξ₁.trans hξ
  have h1 := (hasDerivAt_casimirEnergyThermalCorrection_r₁ hξ₁ hl hr₁ hr₂ hz).comp a hdr₁
  have h2 := (hasDerivAt_casimirEnergyThermalCorrection_r₁ hξ₂ hl hr₁ hr₂ hz).comp a hdr₁
  change HasDerivAt (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₁ l (r₁ a') r₂ z) _ a at h1
  change HasDerivAt (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₂ l (r₁ a') r₂ z) _ a at h2
  rw [h1.deriv, h2.deriv, ← neg_mul, ← neg_mul, ← tsum_neg, ← tsum_neg]
  refine mul_lt_mul_of_neg_right ?_ hdr₁_neg
  have hbose_mono : ∀ x : ℝ, 0 < x →
      deriv (fun y : ℝ ↦ y / (Real.exp (ξ₁ * y) - 1)) x <
        deriv (fun y : ℝ ↦ y / (Real.exp (ξ₂ * y) - 1)) x := fun x hx ↦
    (strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun η hη ↦ (hasDerivAt_deriv_thermalBose_xi hη hx).continuousAt.continuousWithinAt)
      (fun η hη ↦ by rw [interior_Ioi] at hη; exact deriv_xi_deriv_x_thermalBose_pos hη hx))
      hξ₁ hξ₂ hξ
  exact (thermalForce_summable hξ₂ hl hr₁ hr₂ hz).tsum_lt_tsum (i := (0, 0))
    (fun p ↦ neg_le_neg (mul_le_mul_of_nonneg_right (hbose_mono _ (by positivity)).le
      (by positivity)))
    (neg_lt_neg (mul_lt_mul_of_pos_right (hbose_mono _ (by positivity)) (by positivity)))
    (thermalForce_summable hξ₁ hl hr₁ hr₂ hz)

/-- Magnitude growth of the thermal Casimir force with temperature: for `0 < ξ₁ < ξ₂`,
`|-∂_a E_C^{th}(ξ₂, a)| < |-∂_a E_C^{th}(ξ₁, a)|`. -/
theorem abs_neg_deriv_casimirEnergyThermalCorrection_strictAnti_xi
    {ξ₁ ξ₂ l r₂ z a dr₁ : ℝ} {r₁ : ℝ → ℝ}
    (hξ₁ : 0 < ξ₁) (hξ : ξ₁ < ξ₂) (hl : 0 < l) (hr₁ : 0 < r₁ a) (hr₂ : 0 < r₂) (hz : 0 < z)
    (hdr₁ : HasDerivAt r₁ dr₁ a) (hdr₁_neg : dr₁ < 0) :
    |-deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₂ l (r₁ a') r₂ z) a| <
      |-deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₁ l (r₁ a') r₂ z) a| := by
  rw [abs_of_neg (neg_deriv_casimirEnergyThermalCorrection_neg hξ₁ hl hr₁ hr₂ hz hdr₁ hdr₁_neg),
    abs_of_neg (neg_deriv_casimirEnergyThermalCorrection_neg
      (hξ₁.trans hξ) hl hr₁ hr₂ hz hdr₁ hdr₁_neg)]
  linarith [neg_deriv_casimirEnergyThermalCorrection_strictMono_xi
    hξ₁ hξ hl hr₁ hr₂ hz hdr₁ hdr₁_neg]

/-- Instantiation to the perturbative roughness profile
`r₁(a) = π² (1/a² - 2 m₁/a³ + 3 m₂/a⁴)`: for small roughness (`r₁(a) > 0` and
`1/a³ - 3 m₁/a⁴ + 6 m₂/a⁵ > 0`), the thermal Casimir force contribution is strictly negative
(attractive) for all `z > 0` and strictly increases in magnitude as temperature increases. -/
theorem neg_deriv_casimirEnergyThermalCorrection_roughness_neg
    {ξ₁ ξ₂ l r₂ z a m₁ m₂ : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ : ξ₁ < ξ₂) (hl : 0 < l) (ha : 0 < a) (hr₂ : 0 < r₂) (hz : 0 < z)
    (hpos : 0 < 1 / a ^ 2 - 2 * m₁ / a ^ 3 + 3 * m₂ / a ^ 4)
    (hslope : 0 < 1 / a ^ 3 - 3 * m₁ / a ^ 4 + 6 * m₂ / a ^ 5) :
    (-deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₁ l
        (Real.pi ^ 2 * (1 / a' ^ 2 - 2 * m₁ / a' ^ 3 + 3 * m₂ / a' ^ 4)) r₂ z) a < 0) ∧
      (|-deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₂ l
          (Real.pi ^ 2 * (1 / a' ^ 2 - 2 * m₁ / a' ^ 3 + 3 * m₂ / a' ^ 4)) r₂ z) a| <
        |-deriv (fun a' : ℝ ↦ casimirEnergyThermalCorrection ξ₁ l
          (Real.pi ^ 2 * (1 / a' ^ 2 - 2 * m₁ / a' ^ 3 + 3 * m₂ / a' ^ 4)) r₂ z) a|) := by
  let r₁ : ℝ → ℝ := fun a' ↦ Real.pi ^ 2 * (1 / a' ^ 2 - 2 * m₁ / a' ^ 3 + 3 * m₂ / a' ^ 4)
  let dr₁ : ℝ := -2 * Real.pi ^ 2 * (1 / a ^ 3 - 3 * m₁ / a ^ 4 + 6 * m₂ / a ^ 5)
  have hr₁_pos : 0 < r₁ a := mul_pos (sq_pos_of_pos Real.pi_pos) hpos
  have hdr₁_neg : dr₁ < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) hslope
  have hdr₁ : HasDerivAt r₁ dr₁ a := by
    have hd_term : ∀ (c : ℝ) (k : ℕ), 0 < k →
        HasDerivAt (fun x : ℝ ↦ c / x ^ k) (-((k : ℝ) * c) / a ^ (k + 1)) a := fun c k hk ↦ by
      have h1 := (((hasDerivAt_id a).pow k).inv (pow_ne_zero k ha.ne')).const_mul c
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
        simp [div_eq_mul_inv])).congr_deriv ?_
      simp only [Pi.pow_apply, id_eq, mul_one]
      have hpow : (a ^ k) ^ 2 = a ^ (k - 1) * a ^ (k + 1) := by
        rw [← pow_add, show k - 1 + (k + 1) = k + k by omega, pow_add, sq]
      rw [hpow]; field_simp [ha.ne']
    refine (((((hd_term 1 2 (by omega)).sub (hd_term (2 * m₁) 3 (by omega))).add
      (hd_term (3 * m₂) 4 (by omega))).const_mul (Real.pi ^ 2)).congr_deriv ?_)
    dsimp [dr₁]; field_simp; ring
  exact ⟨neg_deriv_casimirEnergyThermalCorrection_neg hξ₁ hl hr₁_pos hr₂ hz hdr₁ hdr₁_neg,
    abs_neg_deriv_casimirEnergyThermalCorrection_strictAnti_xi
      hξ₁ hξ hl hr₁_pos hr₂ hz hdr₁ hdr₁_neg⟩

end Papers.arxiv_2312_01997
