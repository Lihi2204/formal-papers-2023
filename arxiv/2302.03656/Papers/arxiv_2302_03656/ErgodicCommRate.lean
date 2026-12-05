module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Revealing the Impact of SIC in NOMA-ISAC", arXiv:2302.03656 (v1),
   https://arxiv.org/abs/2302.03656. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_03656/README.md.
-/

public import Papers.arxiv_2302_03656.OutageDiversity
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# High-SNR Ergodic Communication Rate Asymptotics

Formalizes the Gamma logarithmic expectation, central complex Wishart log-determinant expectation,
and high-SNR ergodic communication sum-rate affine asymptotics under communications-centric SIC
(C-SIC) and sensing-centric SIC (S-SIC) in uplink NOMA-ISAC (Ouyang, Liu, Yang,
`arXiv:2302.03656v1`, Sections III-A2 Theorem 3, III-B2 Theorem 5, and Appendix B).

## Main declarations

* `digamma_nat_eq_neg_eulerMascheroni_add_sum`, `integral_log_gammaNat_eq_digamma`: digamma value
  at positive integers `ψ(n) = -γ + ∑_{a=1}^{n-1} a⁻¹` and logarithmic expectation of `Gamma(n, 1)`.
* `integral_logb_det_conjTranspose_mul_self_stdRayleigh`: expected log-determinant of a central
  complex Wishart matrix `𝔼[log₂ det(Hᴴ H)] = ∑_{k=1}^K (-γ + ∑_{a=1}^{M-k} a⁻¹) / ln 2`.
* `ergodicCommRateCSIC`, `ergodicCommRateSSIC`, `commHighSNRSlope`, `commPowerOffsetCSIC`,
  `commPowerOffsetSSIC`: ergodic communication sum-rates, common high-SNR slope `K`, and high-SNR
  power offsets under C-SIC and S-SIC.
* `tendsto_ergodicCommRateCSIC_sub_asymptotic`, `tendsto_ergodicCommRateSSIC_sub_asymptotic`:
  high-SNR affine asymptotics `R_c^c(p_c) - K (log₂ p_c - L_c^c) → 0` and
  `R_c^s(p_c) - K (log₂ p_c - L_c^s) → 0` as `p_c → ∞`.
* `unadjustedPaperCommPowerOffsetCSIC`, `unadjustedPaperCommPowerOffsetCSIC_counterexample`:
  parenthesization discrepancy in the printed high-SNR communication power offset formulas.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ComplexOrder ENNReal Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2302_03656

/-! ### 1. Gamma Log-Moment & Central Wishart Log-Determinant Expectation -/

/-- Digamma at a positive integer `n ≥ 1` equals `-γ + ∑_{a=1}^{n-1} a⁻¹`. -/
theorem digamma_nat_eq_neg_eulerMascheroni_add_sum {n : ℕ} (hn : 1 ≤ n) :
    Real.digamma n =
      -Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (n - 1), (a : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [add_comm 1 m, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_comm (m : ℝ) 1,
    Real.digamma_apply_add_nat (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) m,
    Real.digamma_one]
  congr 1
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast; ring

private theorem integrableOn_pow_mul_exp_neg_Ioi (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ m * Real.exp (-x)) (Set.Ioi 0) := by
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
    (by positivity : (0 : ℝ) < (m : ℝ) + 1) zero_lt_one
  have h1 := (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi
    (a := (m : ℝ) + 1) (r := 1) (by positivity) zero_lt_one (fun _ ↦ (1 : ℝ))).mp
    (integrable_const 1)
  refine IntegrableOn.congr_fun (h1.const_mul (m.factorial : ℝ)) (fun x _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, one_rpow, Real.Gamma_nat_eq_factorial, one_div, add_sub_cancel_right,
    Real.rpow_natCast, one_mul]
  field_simp [(Nat.factorial_pos m).ne']

private theorem integrableOn_log_mul_pow_mul_exp_neg_Ioi (m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.log x * (x ^ m * Real.exp (-x))) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (m + 1) * Real.exp (-x) +
      if m = 0 then |Real.log x| * Real.exp (-x) else x ^ (m - 1) * Real.exp (-x)) (Set.Ioi 0) := by
    refine (integrableOn_pow_mul_exp_neg_Ioi (m + 1)).add ?_
    split_ifs with hm0
    · subst hm0
      have hlog0 := (TauCeti.Probability.integrable_log_expMeasure zero_lt_one).norm
      rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one] at hlog0
      exact hlog0.congr_fun (fun x _ ↦ by simp [mul_comm]) measurableSet_Ioi
    · exact integrableOn_pow_mul_exp_neg_Ioi (m - 1)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (pow_pos hx m) (Real.exp_pos (-x)))]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [↓reduceIte, pow_zero, one_mul]
    exact le_add_of_nonneg_left (by positivity)
  · simp only [hm0, ↓reduceIte]
    have habs : |Real.log x| ≤ x + x⁻¹ := by
      rcases le_total 1 x with hx1 | hx1
      · rw [abs_of_nonneg (Real.log_nonneg hx1)]
        linarith [(Real.log_le_sub_one_of_pos hx).trans (by linarith), inv_nonneg.mpr hx.le]
      · rw [abs_of_nonpos (Real.log_nonpos hx.le hx1), ← Real.log_inv]
        linarith [(Real.log_le_sub_one_of_pos (inv_pos.mpr hx)).trans
          (by have := (one_le_inv₀ hx).mpr hx1; linarith), hx.le]
    have hpow_lo : x⁻¹ * x ^ m = x ^ (m - 1) := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hm0)
      rw [add_comm 1 m', Nat.add_sub_cancel, pow_succ', ← mul_assoc, inv_mul_cancel₀ hx.ne',
        one_mul]
    calc |Real.log x| * (x ^ m * Real.exp (-x)) ≤ (x + x⁻¹) * (x ^ m * Real.exp (-x)) := by gcongr
      _ = x ^ (m + 1) * Real.exp (-x) + x ^ (m - 1) * Real.exp (-x) := by
          rw [pow_succ', ← hpow_lo]; ring

/-- The logarithmic expectation of a unit-rate integer-shape Gamma distribution `Gamma(n, 1)`
equals `ψ(n)` for every `n ≥ 1`. -/
theorem integral_log_gammaNat_eq_digamma {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in Set.Ioi (0 : ℝ),
      Real.log x * (x ^ (n - 1) * Real.exp (-x) / ((n - 1).factorial : ℝ)) =
      Real.digamma n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [add_comm 1 m, Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [zero_add, Nat.cast_one, pow_zero, one_mul, Nat.factorial_zero, div_one]
    have h1 := TauCeti.Probability.integral_log_expMeasure zero_lt_one
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one, Real.log_one,
      sub_zero] at h1
    rw [Real.digamma_one]; simpa [mul_comm] using h1
  | succ k ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let f : ℝ → ℝ := fun x ↦ -Real.log x * (x ^ (k + 1) * Real.exp (-x))
    let f' : ℝ → ℝ := fun x ↦
      -(x ^ k * Real.exp (-x)) - ((k : ℝ) + 1) * (Real.log x * (x ^ k * Real.exp (-x))) +
        Real.log x * (x ^ (k + 1) * Real.exp (-x))
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x := by
      intro x (hx : 0 < x)
      have h1 : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-x⁻¹) x := (Real.hasDerivAt_log hx.ne').neg
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k : ℝ) + 1) * x ^ k) x := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) x
      have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      refine (h1.mul (h2.mul h3)).congr_deriv ?_
      have hpow : x⁻¹ * x ^ (k + 1) = x ^ k := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
      dsimp [f']; linear_combination -(Real.exp (-x)) * hpow
    have hlim_zero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ -(x ^ k * Real.exp (-x))) := by fun_prop
      have hmul := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).mul
        (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      dsimp [f]; rw [Real.rpow_one, pow_succ']; ring
    have hcont0 : ContinuousWithinAt f (Set.Ici 0) 0 := by
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_zero ε hε
      refine ⟨δ, hδ, fun {x} hx hdist ↦ ?_⟩
      rcases eq_or_lt_of_le (hx : 0 ≤ x) with rfl | hx_pos
      · simpa using hε
      · simpa [f] using hδ_lt hx_pos hdist
    have hlim_top : Tendsto f atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 2))
      filter_upwards [eventually_gt_atTop 1] with x (hx : 1 < x)
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hlog_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      have hnonneg : 0 ≤ Real.log x * (x ^ (k + 1) * Real.exp (-x)) :=
        mul_nonneg (Real.log_nonneg hx.le) (by positivity)
      rw [Real.norm_of_nonpos (by dsimp [f]; linarith)]
      calc -f x = Real.log x * (x ^ (k + 1) * Real.exp (-x)) := by dsimp [f]; ring
        _ ≤ x * (x ^ (k + 1) * Real.exp (-x)) := by gcongr
        _ = x ^ (k + 2) * Real.exp (-x) := by rw [pow_succ']; ring
    have hint_k := integrableOn_pow_mul_exp_neg_Ioi k
    have hint_lk := integrableOn_log_mul_pow_mul_exp_neg_Ioi k
    have hint_lk1 := integrableOn_log_mul_pow_mul_exp_neg_Ioi (k + 1)
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv
      ((hint_k.neg.sub (hint_lk.const_mul ((k : ℝ) + 1))).add hint_lk1) hlim_top
    simp only [f, Real.log_zero, neg_zero, zero_mul, sub_self] at hftc
    have hsplit : ∫ x in Set.Ioi (0 : ℝ), f' x =
        -(∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-x)) -
          ((k : ℝ) + 1) * (∫ x in Set.Ioi (0 : ℝ), Real.log x * (x ^ k * Real.exp (-x))) +
          ∫ x in Set.Ioi (0 : ℝ), Real.log x * (x ^ (k + 1) * Real.exp (-x)) := by
      have hint_neg : IntegrableOn (fun x ↦ -(x ^ k * Real.exp (-x))) (Set.Ioi 0) := hint_k.neg
      have hint_sub : IntegrableOn (fun x ↦ -(x ^ k * Real.exp (-x)) -
          ((k : ℝ) + 1) * (Real.log x * (x ^ k * Real.exp (-x)))) (Set.Ioi 0) :=
        hint_neg.sub (hint_lk.const_mul _)
      dsimp [f']
      rw [integral_add hint_sub hint_lk1, integral_sub hint_neg (hint_lk.const_mul _),
        integral_neg, integral_const_mul]
    have hgamma_mass : ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-x) = (k.factorial : ℝ) := by
      have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
        (by positivity : (0 : ℝ) < (k : ℝ) + 1) zero_lt_one
      have h1 := TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi
        (a := (k : ℝ) + 1) (r := 1) (by positivity) zero_lt_one (fun _ ↦ (1 : ℝ))
      rw [integral_const, probReal_univ, one_smul] at h1
      have h2 : ∫ x in Set.Ioi (0 : ℝ),
          (1 ^ ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1) * x ^ ((k : ℝ) + 1 - 1) *
            Real.exp (-(1 * x))) • (1 : ℝ) =
          (k.factorial : ℝ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-x) := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        simp only [smul_eq_mul, one_rpow, Real.Gamma_nat_eq_factorial, one_div,
          add_sub_cancel_right, Real.rpow_natCast, one_mul, mul_one, mul_assoc]
      rw [h2, eq_inv_mul_iff_mul_eq₀ (by positivity), mul_one] at h1
      exact h1.symm
    have ih_scaled :
        ∫ x in Set.Ioi (0 : ℝ), Real.log x * (x ^ k * Real.exp (-x)) =
          (k.factorial : ℝ) * Real.digamma ((k : ℝ) + 1) := by
      have h := congrArg ((k.factorial : ℝ) * ·) ih
      rw [← integral_const_mul] at h
      have heq_int : ∫ x in Set.Ioi (0 : ℝ), Real.log x * (x ^ k * Real.exp (-x)) =
          ∫ x in Set.Ioi (0 : ℝ),
            (k.factorial : ℝ) * (Real.log x * (x ^ k * Real.exp (-x) / (k.factorial : ℝ))) :=
        setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          field_simp [(Nat.factorial_pos k).ne']
      rw [heq_int, h, Nat.cast_add, Nat.cast_one]
    rw [hsplit, hgamma_mass, ih_scaled] at hftc
    have heq : ∫ x in Set.Ioi (0 : ℝ),
        Real.log x * (x ^ (k + 1) * Real.exp (-x) / ((k + 1).factorial : ℝ)) =
        ((k + 1).factorial : ℝ)⁻¹ *
          ∫ x in Set.Ioi (0 : ℝ), Real.log x * (x ^ (k + 1) * Real.exp (-x)) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    have hdig : Real.digamma ((k : ℝ) + 1 + 1) =
        Real.digamma ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) :=
      Real.digamma_apply_add_one (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [heq, show ∫ x in Set.Ioi (0 : ℝ), Real.log x * (x ^ (k + 1) * Real.exp (-x)) =
        (k.factorial : ℝ) + ((k : ℝ) + 1) * ((k.factorial : ℝ) * Real.digamma ((k : ℝ) + 1)) by
        linarith,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one,
      Nat.cast_add, Nat.cast_one, hdig]
    field_simp [(Nat.factorial_pos k).ne', hk_pos.ne']; ring

private theorem integral_logb_gammaNat_eq {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, Real.logb 2 x ∂ProbabilityTheory.gammaMeasure (n : ℝ) 1 =
      (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (n - 1), (a : ℝ)⁻¹) / Real.log 2 := by
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (by positivity) zero_lt_one]
  have hΓ : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 1 m, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have heq : ∫ x in Set.Ioi (0 : ℝ),
      (1 ^ (n : ℝ) / Real.Gamma (n : ℝ) * x ^ ((n : ℝ) - 1) * Real.exp (-(1 * x))) •
        Real.logb 2 x =
      (Real.log 2)⁻¹ * ∫ x in Set.Ioi (0 : ℝ),
        Real.log x * (x ^ (n - 1) * Real.exp (-x) / ((n - 1).factorial : ℝ)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hpow : x ^ ((n : ℝ) - 1) = x ^ (n - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
    simp only [smul_eq_mul, one_rpow, hΓ, hpow, one_mul, Real.logb]; ring
  rw [heq, integral_log_gammaNat_eq_digamma hn, digamma_nat_eq_neg_eulerMascheroni_add_sum hn,
    div_eq_inv_mul, mul_comm]

private theorem orthoProj_quadForm_hasLaw_gamma {M K : ℕ} (hKM : K < M)
    {H₀ : Matrix (Fin M) (Fin K) ℂ} (hH₀ : (H₀ᴴ * H₀).PosDef) :
    HasLaw (fun h : Fin M → ℂ ↦
      (star h ⬝ᵥ (((1 : Matrix (Fin M) (Fin M) ℂ) - H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ) *ᵥ h)).re)
      (ProbabilityTheory.gammaMeasure ((M - K : ℕ) : ℝ) 1)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) := by
  let P : Matrix (Fin M) (Fin M) ℂ :=
    (1 : Matrix (Fin M) (Fin M) ℂ) - H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ
  have hP_herm : P.IsHermitian := by
    dsimp [P]
    refine Matrix.isHermitian_one.sub ?_
    simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hH₀.inv.isHermitian.eq, Matrix.mul_assoc]
  have hP_idem : P * P = P := by
    have hmul_inv : (H₀ᴴ * H₀)⁻¹ * (H₀ᴴ * H₀) = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hH₀.isUnit)
    have hmiddle : (H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ) * (H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ) =
        H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ := by
      calc _ = H₀ * (((H₀ᴴ * H₀)⁻¹ * (H₀ᴴ * H₀)) * (H₀ᴴ * H₀)⁻¹) * H₀ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ := by rw [hmul_inv, Matrix.one_mul]
    dsimp [P]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hmiddle]
    abel
  have heig_bool (m : Fin M) : hP_herm.eigenvalues m = 0 ∨ hP_herm.eigenvalues m = 1 := by
    let v : Fin M → ℂ := ⇑(hP_herm.eigenvectorBasis m)
    have hv1 : P *ᵥ v = (hP_herm.eigenvalues m : ℂ) • v := hP_herm.mulVec_eigenvectorBasis m
    have hv2 : P *ᵥ (P *ᵥ v) = ((hP_herm.eigenvalues m : ℂ) * (hP_herm.eigenvalues m : ℂ)) • v := by
      rw [hv1, Matrix.mulVec_smul, hv1, smul_smul]
    rw [Matrix.mulVec_mulVec, hP_idem, hv1] at hv2
    have hv_ne : v ≠ 0 := by
      intro h0; have horth := hP_herm.eigenvectorBasis.orthonormal.1 m
      have : ‖hP_herm.eigenvectorBasis m‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp [v, h0]
      linarith
    have hcoeff : ((hP_herm.eigenvalues m : ℂ) * (hP_herm.eigenvalues m : ℂ) -
        (hP_herm.eigenvalues m : ℂ)) • v = 0 := by rw [sub_smul, hv2, sub_self]
    rcases smul_eq_zero.mp hcoeff with h0 | h0
    · have h0' : hP_herm.eigenvalues m * hP_herm.eigenvalues m - hP_herm.eigenvalues m = 0 := by
        exact_mod_cast h0
      rcases mul_eq_zero.mp (by linear_combination h0' :
          hP_herm.eigenvalues m * (hP_herm.eigenvalues m - 1) = 0) with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    · exact absurd h0 hv_ne
  have htr : P.trace.re = ((M - K : ℕ) : ℝ) := by
    have hmul_inv : (H₀ᴴ * H₀) * (H₀ᴴ * H₀)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hH₀.isUnit)
    have htr_sub : (H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ).trace = (K : ℂ) := by
      rw [Matrix.trace_mul_cycle, hmul_inv, Matrix.trace_one, Fintype.card_fin]
    dsimp [P]
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr_sub, Complex.sub_re,
      Complex.natCast_re, Complex.natCast_re, Nat.cast_sub hKM.le]
  let U : Matrix (Fin M) (Fin M) ℂ := (hP_herm.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  have hU_unit : Uᴴ * U = 1 := by
    have hu := hP_herm.eigenvectorUnitary.2
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hu; exact hu.1
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1
  have hU_meas : Measurable fun h : Fin M → ℂ ↦ Uᴴ *ᵥ h := by
    unfold Matrix.mulVec dotProduct; fun_prop
  have hU_law : HasLaw (fun h : Fin M → ℂ ↦ Uᴴ *ᵥ h) μ μ := by
    have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ)
      Matrix.PosSemidef.one Uᴴ 0
    simp only [Matrix.mulVec_zero, add_zero, Matrix.mul_one,
      Matrix.conjTranspose_conjTranspose] at haff
    rw [hU_unit] at haff; exact ⟨hU_meas.aemeasurable, haff⟩
  let S : Finset (Fin M) := Finset.univ.filter fun m ↦ hP_herm.eigenvalues m = 1
  have hS_card : (S.card : ℝ) = ((M - K : ℕ) : ℝ) := by
    have hsum : ∑ m : Fin M, hP_herm.eigenvalues m = (S.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ hP_herm.eigenvalues m = 1)]
      have h1 : ∑ m ∈ S, hP_herm.eigenvalues m = (S.card : ℝ) := by
        rw [Finset.sum_congr rfl fun m hm ↦ (Finset.mem_filter.mp hm).2, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      have h0 : ∑ m ∈ Finset.univ.filter (fun m ↦ ¬ hP_herm.eigenvalues m = 1),
          hP_herm.eigenvalues m = 0 :=
        Finset.sum_eq_zero fun m hm ↦ (heig_bool m).resolve_right (Finset.mem_filter.mp hm).2
      dsimp [S]; rw [h1, h0, add_zero]
    have htr' : P.trace.re = ∑ m : Fin M, hP_herm.eigenvalues m := by
      simpa using congrArg Complex.re hP_herm.trace_eq_sum_eigenvalues
    linarith
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos]
    exact Nat.cast_pos.mp (by rw [hS_card]; exact_mod_cast Nat.sub_pos_of_lt hKM)
  have hquad_S (h : Fin M → ℂ) : (star h ⬝ᵥ (P *ᵥ h)).re = ∑ m ∈ S, ‖(Uᴴ *ᵥ h) m‖ ^ 2 := by
    have hspec : P = U * Matrix.diagonal (Complex.ofReal ∘ hP_herm.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hP_herm.spectral_theorem
    have hcalc : star h ⬝ᵥ (P *ᵥ h) =
        star (Uᴴ *ᵥ h) ⬝ᵥ
          (Matrix.diagonal (Complex.ofReal ∘ hP_herm.eigenvalues) *ᵥ (Uᴴ *ᵥ h)) := by
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    have hquad_eq : (star h ⬝ᵥ (P *ᵥ h)).re =
        ∑ m : Fin M, hP_herm.eigenvalues m * ‖(Uᴴ *ᵥ h) m‖ ^ 2 := by
      rw [hcalc]
      simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_left_comm, Complex.re_ofReal_mul]
      simp only [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hquad_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun m ↦ hP_herm.eigenvalues m = 1)]
    have h1 : ∑ m ∈ S, hP_herm.eigenvalues m * ‖(Uᴴ *ᵥ h) m‖ ^ 2 = ∑ m ∈ S, ‖(Uᴴ *ᵥ h) m‖ ^ 2 :=
      Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2, one_mul]
    have h0 : ∑ m ∈ Finset.univ.filter (fun m ↦ ¬ hP_herm.eigenvalues m = 1),
        hP_herm.eigenvalues m * ‖(Uᴴ *ᵥ h) m‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [(heig_bool m).resolve_right (Finset.mem_filter.mp hm).2, zero_mul]
    dsimp [S]; rw [h1, h0, add_zero]
  have hind_w : iIndepFun (fun m : Fin M ↦ fun h : Fin M → ℂ ↦ ‖(Uᴴ *ᵥ h) m‖ ^ 2) μ := by
    let f : Fin M → (Fin M → ℂ) → ℝ := fun m z ↦ ‖z m‖ ^ 2
    have hf_meas (m : Fin M) : Measurable (f m) := by dsimp [f]; fun_prop
    have hind0 : Measure.map (fun z m ↦ f m z) μ = Measure.pi fun m ↦ Measure.map (f m) μ :=
      (iIndepFun_iff_map_fun_eq_pi_map fun m ↦ (hf_meas m).aemeasurable).mp
        (iIndepFun_norm_sq_stdProperComplexGaussian M)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun m ↦ ((hf_meas m).comp hU_meas).aemeasurable).mpr ?_
    change Measure.map (fun h m ↦ f m (Uᴴ *ᵥ h)) μ = Measure.pi fun m ↦ Measure.map (f m ∘ _) μ
    have hlhs : μ.map (fun h m ↦ f m (Uᴴ *ᵥ h)) = (μ.map fun h ↦ Uᴴ *ᵥ h).map (fun z m ↦ f m z) :=
      (Measure.map_map (measurable_pi_iff.mpr hf_meas) hU_meas).symm
    rw [hlhs, hU_law.map_eq, hind0]
    congr 1; funext m
    conv_lhs => rw [← hU_law.map_eq, Measure.map_map (hf_meas m) hU_meas]
  have hlaw_w (m : Fin M) :
      HasLaw (fun h : Fin M → ℂ ↦ ‖(Uᴴ *ᵥ h) m‖ ^ 2) (ProbabilityTheory.gammaMeasure 1 1) μ := by
    have hm1 := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin M → ℂ) Matrix.PosSemidef.one m
    have hm1' : Measure.map (fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2) μ =
        ProbabilityTheory.gammaMeasure 1 1 := by simpa [ProbabilityTheory.expMeasure] using hm1
    exact (HasLaw.mk (Continuous.measurable (by fun_prop)).aemeasurable hm1').fun_comp hU_law
  have hsum_law := hind_w.hasLaw_sum_gammaMeasure (s := S) (a := fun _ ↦ (1 : ℝ)) (r := 1)
    zero_lt_one hS_ne (fun _ _ ↦ zero_lt_one) (fun m _ ↦ hlaw_w m)
  rw [show ∑ _m ∈ S, (1 : ℝ) = ((M - K : ℕ) : ℝ) by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS_card]] at hsum_law
  simpa only [← hquad_S] using hsum_law

private theorem det_conjTranspose_mul_self_snoc {M K : ℕ} (H₀ : Matrix (Fin M) (Fin K) ℂ)
    (h : Fin M → ℂ) (hH₀ : (H₀ᴴ * H₀).PosDef) :
    let H : Matrix (Fin M) (Fin (K + 1)) ℂ := fun m ↦ Fin.snoc (fun k ↦ H₀ m k) (h m)
    (Hᴴ * H).det = (H₀ᴴ * H₀).det *
      (star h ⬝ᵥ (((1 : Matrix (Fin M) (Fin M) ℂ) - H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ) *ᵥ h)) := by
  intro H
  let e : Fin K ⊕ Fin 1 ≃ Fin (K + 1) := finSumFinEquiv
  let G := (Hᴴ * H).submatrix e e
  have he_inl (k : Fin K) : e (Sum.inl k) = k.castSucc := by
    ext; simp [e, finSumFinEquiv_apply_left]
  have he_inr : e (Sum.inr 0) = Fin.last K := by
    ext; simp [e, finSumFinEquiv_apply_right]
  have hH_inl (m : Fin M) (k : Fin K) : H m (e (Sum.inl k)) = H₀ m k := by
    rw [he_inl]; simp [H]
  have hH_inr (m : Fin M) : H m (e (Sum.inr 0)) = h m := by
    rw [he_inr]; simp [H]
  have hG11 : G.toBlocks₁₁ = H₀ᴴ * H₀ := by
    ext i j
    simp only [G, Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hH_inl]
  have hG12 : G.toBlocks₁₂ = Matrix.replicateCol (Fin 1) (H₀ᴴ *ᵥ h) := by
    ext i j; fin_cases j
    simp only [G, Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hH_inl, Matrix.replicateCol_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg _ (hH_inr m)
  have hG21 : G.toBlocks₂₁ = Matrix.replicateRow (Fin 1) (star h ᵥ* H₀) := by
    ext i j; fin_cases i
    simp only [G, Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hH_inl, Matrix.replicateRow_apply, Matrix.vecMul, dotProduct,
      Pi.star_apply]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (· * H₀ m j) (congrArg star (hH_inr m))
  have hG22 : G.toBlocks₂₂ = Matrix.of fun _ _ : Fin 1 ↦ star h ⬝ᵥ h := by
    ext i j; fin_cases i; fin_cases j
    simp only [G, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun m _ ↦
      congrArg₂ (· * ·) (congrArg star (hH_inr m)) (hH_inr m)
  let _ : Invertible (H₀ᴴ * H₀) := hH₀.isUnit.invertible
  have hG_blk : G = Matrix.fromBlocks (H₀ᴴ * H₀) G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂ := by
    rw [← hG11]; exact (Matrix.fromBlocks_toBlocks G).symm
  rw [← Matrix.det_submatrix_equiv_self e (Hᴴ * H)]; change G.det = _
  rw [hG_blk, Matrix.det_fromBlocks₁₁, hG12, hG21, hG22, Matrix.det_fin_one]
  congr 1; simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, Matrix.invOf_eq_nonsing_inv, Matrix.vecMul, Matrix.mulVec,
    dotProduct, Finset.mul_sum, Finset.sum_mul]

private lemma measurable_matrix_inv {n : ℕ} :
    Measurable fun A : Matrix (Fin n) (Fin n) ℂ ↦ A⁻¹ := by
  have heq : (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A⁻¹) = fun A ↦ A.det⁻¹ • A.adjugate := by
    ext A i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (Measurable.inv (Continuous.matrix_det continuous_id).measurable).smul
    (Continuous.matrix_adjugate continuous_id).measurable

private lemma measurableSet_posDef {n : ℕ} :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℂ | A.PosDef} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℂ | A.PosDef} =
      {A | A.PosSemidef} ∩ {A | A.det ≠ 0} := by
    ext A; exact ⟨fun h ↦ ⟨h.posSemidef, h.det_pos.ne'⟩, fun h ↦ h.1.posDef_iff_det_ne_zero.mpr h.2⟩
  have hdet_cont : Continuous fun A : Matrix (Fin n) (Fin n) ℂ ↦ A.det :=
    Continuous.matrix_det continuous_id
  rw [heq]; exact isClosed_setOfPred_posSemidef.measurableSet.inter
    (isOpen_ne.preimage hdet_cont).measurableSet

private theorem wishart_ae_posDef_and_integral_logb_det : ∀ {M K : ℕ}, K ≤ M →
    (∀ᵐ H ∂stdRayleighChannelMatrixMeasure M K, (Hᴴ * H).PosDef) ∧
    Integrable (fun H : Matrix (Fin M) (Fin K) ℂ ↦ Real.logb 2 ((Hᴴ * H).det.re))
      (stdRayleighChannelMatrixMeasure M K) ∧
    ∫ H, Real.logb 2 ((Hᴴ * H).det.re) ∂stdRayleighChannelMatrixMeasure M K =
      ∑ k : Fin K,
        (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)), (a : ℝ)⁻¹) /
          Real.log 2
  | M, 0, _ => by
    refine ⟨ae_of_all _ fun _ ↦ _root_.Matrix.PosDef.of_isEmpty _, ?_, ?_⟩ <;>
      simp [Matrix.det_isEmpty]
  | M, K + 1, hKM => by
    obtain ⟨ih_posDef, ih_int, ih_val⟩ := wishart_ae_posDef_and_integral_logb_det
      (M := M) (K := K) (by omega)
    let μ₀ := stdRayleighChannelMatrixMeasure M K
    let μ₁ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1
    have : IsProbabilityMeasure μ₀ := by
      dsimp [μ₀]; rw [stdRayleighChannelMatrixMeasure_def]; infer_instance
    let snocMat : Matrix (Fin M) (Fin K) ℂ × (Fin M → ℂ) → Matrix (Fin M) (Fin (K + 1)) ℂ :=
      fun p m ↦ Fin.snoc (fun k ↦ p.1 m k) (p.2 m)
    have hsnoc_meas : Measurable snocMat := Continuous.measurable (by unfold snocMat; fun_prop)
    have hmap_snoc : (μ₀.prod μ₁).map snocMat = stdRayleighChannelMatrixMeasure M (K + 1) := by
      let μcol : Fin (K + 1) → Measure (Fin M → ℂ) := fun _ ↦ μ₁
      let eSnoc := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Fin M → ℂ) (Fin.last K)
      let swapSnoc : (Fin K → Fin M → ℂ) × (Fin M → ℂ) → Fin (K + 1) → Fin M → ℂ :=
        fun p ↦ eSnoc.symm (p.2, p.1)
      have hsnoc_eq (cols : Fin K → Fin M → ℂ) (h : Fin M → ℂ) :
          eSnoc.symm (h, cols) = Fin.snoc cols h :=
        eSnoc.injective (by
          rw [eSnoc.apply_symm_apply]; ext <;> simp [eSnoc, MeasurableEquiv.piFinSuccAbove_apply])
      have hcomp :
          (snocMat ∘ Prod.map (colsToMatrix M K) id) = colsToMatrix M (K + 1) ∘ swapSnoc := by
        ext ⟨cols, h⟩ m k
        refine Fin.lastCases ?_ ?_ k
        · dsimp [Function.comp, snocMat, swapSnoc]
          simp [colsToMatrix_apply, hsnoc_eq]
        · intro i
          dsimp [Function.comp, snocMat, swapSnoc]
          simp [colsToMatrix_apply, hsnoc_eq]
      have hswap_meas : Measurable swapSnoc := eSnoc.symm.measurable.comp measurable_swap
      have hswap_mp : ((Measure.pi fun _ : Fin K ↦ μ₁).prod μ₁).map swapSnoc = Measure.pi μcol := by
        have hmp := (measurePreserving_piFinSuccAbove
          (α := fun _ : Fin (K + 1) ↦ Fin M → ℂ) μcol (Fin.last K)).symm.map_eq
        have hcomm : swapSnoc = eSnoc.symm ∘ Prod.swap := rfl
        rw [hcomm, ← Measure.map_map eSnoc.symm.measurable measurable_swap, Measure.prod_swap]
        exact hmp
      have hμ₀ : μ₀ = (Measure.pi fun _ : Fin K ↦ μ₁).map (colsToMatrix M K) := by
        dsimp [μ₀, μ₁]
        rw [stdRayleighChannelMatrixMeasure_def, rayleighChannelMatrixMeasure_def]
        simp only [Complex.ofReal_one, one_smul]
      have hprod_map : μ₀.prod μ₁ =
          ((Measure.pi fun _ : Fin K ↦ μ₁).prod μ₁).map (Prod.map (colsToMatrix M K) id) := by
        rw [hμ₀]
        conv_lhs => rhs; rw [← Measure.map_id (μ := μ₁)]
        rw [Measure.map_prod_map (Measure.pi fun _ : Fin K ↦ μ₁) μ₁
          (measurable_colsToMatrix M K) measurable_id]
      rw [hprod_map,
        Measure.map_map hsnoc_meas ((measurable_colsToMatrix M K).prodMap measurable_id),
        hcomp, ← Measure.map_map (measurable_colsToMatrix M (K + 1)) hswap_meas, hswap_mp,
        stdRayleighChannelMatrixMeasure_def, rayleighChannelMatrixMeasure_def]
      simp [μcol, μ₁]
    let q : Matrix (Fin M) (Fin K) ℂ → (Fin M → ℂ) → ℝ := fun H₀ h ↦
      (star h ⬝ᵥ (((1 : Matrix (Fin M) (Fin M) ℂ) - H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ) *ᵥ h)).re
    have hq_meas : Measurable (Function.uncurry q) := by
      have hq_eq : Function.uncurry q = fun p : Matrix (Fin M) (Fin K) ℂ × (Fin M → ℂ) ↦
          ∑ m : Fin M, ∑ m' : Fin M,
            (star (p.2 m) * (((1 : Matrix (Fin M) (Fin M) ℂ) - p.1 * (p.1ᴴ * p.1)⁻¹ * p.1ᴴ) m m' *
              p.2 m')).re := by
        ext ⟨H₀, h⟩
        simp only [Function.uncurry, q, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ rfl
      rw [hq_eq]
      refine Finset.measurable_sum _ fun m _ ↦ Finset.measurable_sum _ fun m' _ ↦
        Complex.measurable_re.comp (Measurable.mul
          (continuous_star.measurable.comp ((measurable_pi_apply m).comp measurable_snd))
          (Measurable.mul ?_ ((measurable_pi_apply m').comp measurable_snd)))
      have hm_inv (k₁ k₂ : Fin K) :
          Measurable fun H₀ : Matrix (Fin M) (Fin K) ℂ ↦ (H₀ᴴ * H₀)⁻¹ k₁ k₂ :=
        (measurable_pi_apply k₂).comp ((measurable_pi_apply k₁).comp
          (measurable_matrix_inv.comp (Continuous.measurable (by fun_prop))))
      have hm_entry : Measurable fun H₀ : Matrix (Fin M) (Fin K) ℂ ↦
          (H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ) m m' := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.measurable_sum _ fun k₂ _ ↦ Measurable.mul
          (Finset.measurable_sum _ fun k₁ _ ↦ Measurable.mul
            (Continuous.measurable (by fun_prop)) (hm_inv k₁ k₂))
          (Continuous.measurable (by fun_prop))
      exact (measurable_const.sub hm_entry).comp measurable_fst
    have hgram_meas : Measurable fun H₀ : Matrix (Fin M) (Fin K) ℂ ↦ H₀ᴴ * H₀ :=
      Continuous.measurable (by fun_prop)
    have hae_prod : ∀ᵐ p ∂(μ₀.prod μ₁), (p.1ᴴ * p.1).PosDef ∧ 0 < q p.1 p.2 := by
      have hset : MeasurableSet
          {p : Matrix (Fin M) (Fin K) ℂ × (Fin M → ℂ) | (p.1ᴴ * p.1).PosDef ∧ 0 < q p.1 p.2} :=
        (measurableSet_posDef.preimage (hgram_meas.comp measurable_fst)).inter
          (measurableSet_Ioi.preimage hq_meas)
      rw [Measure.ae_prod_iff_ae_ae hset]
      filter_upwards [ih_posDef] with H₀ hH₀
      have hq_pos : ∀ᵐ h ∂μ₁, 0 < q H₀ h :=
        ((orthoProj_quadForm_hasLaw_gamma (by omega : K < M) hH₀).ae_iff
          measurableSet_Ioi.mem).2 (TauCeti.Probability.ae_pos_gammaMeasure ((M - K : ℕ) : ℝ) 1)
      filter_upwards [hq_pos] with h hh; exact ⟨hH₀, hh⟩
    have hae_snoc : ∀ᵐ H ∂stdRayleighChannelMatrixMeasure M (K + 1), (Hᴴ * H).PosDef := by
      have hset1 : MeasurableSet {H : Matrix (Fin M) (Fin (K + 1)) ℂ | (Hᴴ * H).PosDef} :=
        measurableSet_posDef.preimage (Continuous.measurable (by fun_prop))
      rw [← hmap_snoc, ae_map_iff hsnoc_meas.aemeasurable hset1]
      filter_upwards [hae_prod] with ⟨H₀, h⟩ ⟨hH₀, hq_pos⟩
      have hdet := det_conjTranspose_mul_self_snoc H₀ h hH₀
      have hH₀_det := RCLike.pos_iff.mp hH₀.det_pos
      simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hH₀_det
      have hdet_re : ((snocMat (H₀, h))ᴴ * snocMat (H₀, h)).det.re =
          (H₀ᴴ * H₀).det.re * q H₀ h := by
        dsimp [snocMat, q] at hdet ⊢; rw [hdet, Complex.mul_re, hH₀_det.2, zero_mul, sub_zero]
      have hdet_ne : ((snocMat (H₀, h))ᴴ * snocMat (H₀, h)).det ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; rw [hdet_re, Complex.zero_re] at this
        linarith [mul_pos hH₀_det.1 hq_pos]
      exact (Matrix.posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mpr hdet_ne
    have hgamma_int_norm :
        Integrable (fun x : ℝ ↦ ‖Real.logb 2 x‖)
          (ProbabilityTheory.gammaMeasure ((M - K : ℕ) : ℝ) 1) := by
      have hn_pos : (0 : ℝ) < (M - K : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt (by omega)
      refine Integrable.norm ?_
      rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hn_pos zero_lt_one]
      have hΓ_MK : Real.Gamma ((M - K : ℕ) : ℝ) = ((M - K - 1).factorial : ℝ) := by
        obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le (Nat.sub_pos_of_lt (by omega) : 1 ≤ M - K)
        rw [hm_eq, add_comm 1 m, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
          Real.Gamma_nat_eq_factorial]
      refine (((integrableOn_log_mul_pow_mul_exp_neg_Ioi (M - K - 1)).div_const
        ((M - K - 1).factorial : ℝ)).const_mul (Real.log 2)⁻¹).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      have hpow : x ^ (((M - K : ℕ) : ℝ) - 1) = x ^ (M - K - 1) := by
        rw [← Real.rpow_natCast, Nat.cast_sub (Nat.sub_pos_of_lt (by omega)), Nat.cast_one]
      simp only [smul_eq_mul, one_rpow, hΓ_MK, hpow, one_mul, Real.logb]; ring
    have hmeas_logb2 : Measurable (Real.logb 2) := by
      unfold Real.logb; exact Real.measurable_log.div_const _
    have hmeas_logb_q : Measurable fun p : Matrix (Fin M) (Fin K) ℂ × (Fin M → ℂ) ↦
        Real.logb 2 (q p.1 p.2) := hmeas_logb2.comp hq_meas
    have hq_prod_int : Integrable (fun p : Matrix (Fin M) (Fin K) ℂ × (Fin M → ℂ) ↦
        Real.logb 2 (q p.1 p.2)) (μ₀.prod μ₁) := by
      rw [integrable_prod_iff hmeas_logb_q.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ih_posDef] with H₀ hH₀
        have hq_law := orthoProj_quadForm_hasLaw_gamma (by omega : K < M) hH₀
        have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ((M - K : ℕ) : ℝ) 1) := by
          rw [← hq_law.map_eq]; infer_instance
        dsimp [μ₁, q]
        change Integrable (Real.logb 2 ∘ fun y : Fin M → ℂ ↦ (star y ⬝ᵥ
          (((1 : Matrix (Fin M) (Fin M) ℂ) - H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ) *ᵥ y)).re) _
        rw [← integrable_map_measure hmeas_logb2.aestronglyMeasurable hq_law.aemeasurable,
          hq_law.map_eq]
        exact integrable_of_norm_sub_le hmeas_logb2.aestronglyMeasurable
          (integrable_const 0) hgamma_int_norm (ae_of_all _ fun x ↦ by simp)
      · have hae_norm : (fun H₀ : Matrix (Fin M) (Fin K) ℂ ↦
            ∫ h, ‖Real.logb 2 (q H₀ h)‖ ∂μ₁) =ᵐ[μ₀]
            fun _ ↦ ∫ x, ‖Real.logb 2 x‖ ∂ProbabilityTheory.gammaMeasure ((M - K : ℕ) : ℝ) 1 := by
          filter_upwards [ih_posDef] with H₀ hH₀
          have hq_law := orthoProj_quadForm_hasLaw_gamma (by omega : K < M) hH₀
          dsimp [μ₁, q]
          change ∫ h : Fin M → ℂ, (fun x : ℝ ↦ ‖Real.logb 2 x‖) ((star h ⬝ᵥ
            (((1 : Matrix (Fin M) (Fin M) ℂ) - H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ) *ᵥ h)).re) ∂_ = _
          rw [← integral_map hq_law.aemeasurable hmeas_logb2.norm.aestronglyMeasurable,
            hq_law.map_eq]
          simp only [Real.norm_eq_abs]
        exact (integrable_const _).congr hae_norm.symm
    have hsplit_ae :
        (fun p : Matrix (Fin M) (Fin K) ℂ × (Fin M → ℂ) ↦
          Real.logb 2 (((snocMat p)ᴴ * snocMat p).det.re)) =ᵐ[μ₀.prod μ₁]
        fun p ↦ Real.logb 2 ((p.1ᴴ * p.1).det.re) + Real.logb 2 (q p.1 p.2) := by
      filter_upwards [hae_prod] with ⟨H₀, h⟩ ⟨hH₀, hq_pos⟩
      have hdet := det_conjTranspose_mul_self_snoc H₀ h hH₀
      have hH₀_det := RCLike.pos_iff.mp hH₀.det_pos
      simp only [RCLike.re_to_complex, RCLike.im_to_complex] at hH₀_det
      have hdet_re : ((snocMat (H₀, h))ᴴ * snocMat (H₀, h)).det.re =
          (H₀ᴴ * H₀).det.re * q H₀ h := by
        dsimp [snocMat, q] at hdet ⊢; rw [hdet, Complex.mul_re, hH₀_det.2, zero_mul, sub_zero]
      rw [hdet_re, Real.logb_mul hH₀_det.1.ne' hq_pos.ne']
    have hint_prod := ((ih_int.comp_fst (ν := μ₁)).add hq_prod_int).congr hsplit_ae.symm
    have hmeas_logb_det : Measurable fun H : Matrix (Fin M) (Fin (K + 1)) ℂ ↦
        Real.logb 2 ((Hᴴ * H).det.re) :=
      (Real.measurable_log.comp
        (Complex.measurable_re.comp (Continuous.measurable (by fun_prop)))).div_const _
    have hint_snoc : Integrable
        (fun H : Matrix (Fin M) (Fin (K + 1)) ℂ ↦ Real.logb 2 ((Hᴴ * H).det.re))
        (stdRayleighChannelMatrixMeasure M (K + 1)) := by
      rw [← hmap_snoc, integrable_map_measure hmeas_logb_det.aestronglyMeasurable
        hsnoc_meas.aemeasurable]
      exact hint_prod
    have hval_snoc :
        ∫ H, Real.logb 2 ((Hᴴ * H).det.re) ∂stdRayleighChannelMatrixMeasure M (K + 1) =
          ∑ k : Fin (K + 1),
            (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)), (a : ℝ)⁻¹) /
              Real.log 2 := by
      have hfst_int :
          ∫ p : Matrix (Fin M) (Fin K) ℂ × (Fin M → ℂ),
            Real.logb 2 ((p.1ᴴ * p.1).det.re) ∂(μ₀.prod μ₁) =
          ∫ H, Real.logb 2 ((Hᴴ * H).det.re) ∂μ₀ := by
        rw [integral_fun_fst fun H : Matrix (Fin M) (Fin K) ℂ ↦ Real.logb 2 ((Hᴴ * H).det.re),
          probReal_univ, one_smul]
      rw [← hmap_snoc, integral_map hsnoc_meas.aemeasurable hmeas_logb_det.aestronglyMeasurable,
        integral_congr_ae hsplit_ae, integral_add (ih_int.comp_fst (ν := μ₁)) hq_prod_int,
        hfst_int]
      have hsecond : ∫ p : Matrix (Fin M) (Fin K) ℂ × (Fin M → ℂ),
          Real.logb 2 (q p.1 p.2) ∂(μ₀.prod μ₁) =
          (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (M - (K + 1)), (a : ℝ)⁻¹) /
            Real.log 2 := by
        rw [integral_prod _ hq_prod_int]
        have hae_int : (fun H₀ : Matrix (Fin M) (Fin K) ℂ ↦ ∫ h, Real.logb 2 (q H₀ h) ∂μ₁) =ᵐ[μ₀]
            fun _ ↦ (-Real.eulerMascheroniConstant +
              ∑ a ∈ Finset.Icc 1 (M - (K + 1)), (a : ℝ)⁻¹) / Real.log 2 := by
          filter_upwards [ih_posDef] with H₀ hH₀
          have hq_law := orthoProj_quadForm_hasLaw_gamma (by omega : K < M) hH₀
          dsimp [μ₁, q]
          change ∫ h : Fin M → ℂ, Real.logb 2 ((star h ⬝ᵥ
            (((1 : Matrix (Fin M) (Fin M) ℂ) - H₀ * (H₀ᴴ * H₀)⁻¹ * H₀ᴴ) *ᵥ h)).re) ∂_ = _
          rw [← integral_map hq_law.aemeasurable hmeas_logb2.aestronglyMeasurable,
            hq_law.map_eq,
            integral_logb_gammaNat_eq (Nat.sub_pos_of_lt (by omega : K < M)), Nat.sub_sub]
        rw [integral_congr_ae hae_int, integral_const, probReal_univ, one_smul]
      rw [hsecond, ih_val, Fin.sum_univ_castSucc]; simp
    exact ⟨hae_snoc, hint_snoc, hval_snoc⟩

/-- **Expected log-determinant of a central complex Wishart matrix**: for `K ≤ M` and
`H ∈ ℂ^{M × K}` with i.i.d. `CN(0, 1)` entries,
`𝔼[log₂ det(Hᴴ H)] = ∑_{k=1}^K (-γ + ∑_{a=1}^{M-k} a⁻¹) / ln 2`. -/
theorem integral_logb_det_conjTranspose_mul_self_stdRayleigh {M K : ℕ} (hKM : K ≤ M) :
    ∫ H, Real.logb 2 ((Hᴴ * H).det.re) ∂stdRayleighChannelMatrixMeasure M K =
      ∑ k : Fin K,
        (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)), (a : ℝ)⁻¹) /
          Real.log 2 :=
  (wishart_ae_posDef_and_integral_logb_det hKM).2.2

/-! ### 2. High-SNR Ergodic Communication Rate Asymptotics & Erratum Counterexample -/

/-- Ergodic communication sum-rate under communications-centric SIC (C-SIC). -/
def ergodicCommRateCSIC (M : ℕ) {K : ℕ} (α : Fin K → ℝ) (p_c : ℝ) : ℝ :=
  ∫ H, Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re)
    ∂rayleighChannelMatrixMeasure M α

/-- Definitional unfolding of `ergodicCommRateCSIC`. -/
theorem ergodicCommRateCSIC_def (M : ℕ) {K : ℕ} (α : Fin K → ℝ) (p_c : ℝ) :
    ergodicCommRateCSIC M α p_c =
      ∫ H, Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re)
        ∂rayleighChannelMatrixMeasure M α := (rfl)

/-- Ergodic communication sum-rate under sensing-centric SIC (S-SIC). -/
def ergodicCommRateSSIC (M : ℕ) {K L : ℕ} (α : Fin K → ℝ) (ϱ_sq : Fin L → ℝ) (p_c : ℝ) : ℝ :=
  ∫ H, ((1 / (L : ℝ)) * ∑ l : Fin L,
    Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) +
      ((p_c / ϱ_sq l : ℝ) : ℂ) • (H * Hᴴ)).det.re))
    ∂rayleighChannelMatrixMeasure M α

/-- Definitional unfolding of `ergodicCommRateSSIC`. -/
theorem ergodicCommRateSSIC_def (M : ℕ) {K L : ℕ} (α : Fin K → ℝ) (ϱ_sq : Fin L → ℝ) (p_c : ℝ) :
    ergodicCommRateSSIC M α ϱ_sq p_c =
      ∫ H, ((1 / (L : ℝ)) * ∑ l : Fin L,
        Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) +
          ((p_c / ϱ_sq l : ℝ) : ℂ) • (H * Hᴴ)).det.re))
        ∂rayleighChannelMatrixMeasure M α := (rfl)

/-- High-SNR slope `S_c^c = S_c^s = K` of the communication sum-rate. -/
def commHighSNRSlope (K : ℕ) : ℝ := K

/-- Definitional unfolding of `commHighSNRSlope`. -/
theorem commHighSNRSlope_def (K : ℕ) : commHighSNRSlope K = K := (rfl)

/-- High-SNR power offset `L_c^c` of the ergodic communication sum-rate under C-SIC. -/
def commPowerOffsetCSIC (M : ℕ) {K : ℕ} (α : Fin K → ℝ) : ℝ :=
  -(1 / (K : ℝ)) * ∑ k : Fin K,
    (Real.logb 2 (α k) +
      (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)), (a : ℝ)⁻¹) /
        Real.log 2)

/-- Definitional unfolding of `commPowerOffsetCSIC`. -/
theorem commPowerOffsetCSIC_def (M : ℕ) {K : ℕ} (α : Fin K → ℝ) :
    commPowerOffsetCSIC M α =
      -(1 / (K : ℝ)) * ∑ k : Fin K,
        (Real.logb 2 (α k) +
          (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)), (a : ℝ)⁻¹) /
            Real.log 2) := (rfl)

/-- High-SNR power offset `L_c^s` of the ergodic communication sum-rate under S-SIC. -/
def commPowerOffsetSSIC (M : ℕ) {K L : ℕ} (α : Fin K → ℝ) (ϱ_sq : Fin L → ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ l : Fin L, Real.logb 2 (ϱ_sq l) + commPowerOffsetCSIC M α

/-- Definitional unfolding of `commPowerOffsetSSIC`. -/
theorem commPowerOffsetSSIC_def (M : ℕ) {K L : ℕ} (α : Fin K → ℝ) (ϱ_sq : Fin L → ℝ) :
    commPowerOffsetSSIC M α ϱ_sq =
      (1 / (L : ℝ)) * ∑ l : Fin L, Real.logb 2 (ϱ_sq l) + commPowerOffsetCSIC M α := (rfl)

private theorem rayleigh_ae_posDef_and_integral_logb_det {M K : ℕ} (hKM : K ≤ M)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) :
    (∀ᵐ H ∂rayleighChannelMatrixMeasure M α, (Hᴴ * H).PosDef) ∧
    Integrable (fun H : Matrix (Fin M) (Fin K) ℂ ↦ Real.logb 2 ((Hᴴ * H).det.re))
      (rayleighChannelMatrixMeasure M α) ∧
    ∫ H, Real.logb 2 ((Hᴴ * H).det.re) ∂rayleighChannelMatrixMeasure M α =
      ∑ k : Fin K,
        (Real.logb 2 (α k) +
          (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)), (a : ℝ)⁻¹) /
            Real.log 2) := by
  have : IsProbabilityMeasure (stdRayleighChannelMatrixMeasure M K) := by
    rw [stdRayleighChannelMatrixMeasure_def]; infer_instance
  obtain ⟨hstd_pd, hstd_int, hstd_val⟩ := wishart_ae_posDef_and_integral_logb_det (M := M) hKM
  let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun k ↦ (Real.sqrt (α k) : ℂ)
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hα k)).ne'
  have hD_herm : D.IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [D, Matrix.conjTranspose_apply, h, eq_comm]
  have hdet_mul (H : Matrix (Fin M) (Fin K) ℂ) :
      ((H * D)ᴴ * (H * D)).det.re = (∏ k : Fin K, α k) * (Hᴴ * H).det.re := by
    have heq : ((H * D)ᴴ * (H * D)).det = (∏ k : Fin K, (α k : ℂ)) * (Hᴴ * H).det := by
      rw [Matrix.conjTranspose_mul, hD_herm.eq, ← Matrix.mul_assoc, Matrix.mul_assoc D,
        Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hprod : (∏ k : Fin K, (Real.sqrt (α k) : ℂ)) * (∏ k : Fin K, (Real.sqrt (α k) : ℂ)) =
          ∏ k : Fin K, (α k : ℂ) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hα k).le]
      calc (∏ k : Fin K, (Real.sqrt (α k) : ℂ)) * (Hᴴ * H).det *
            (∏ k : Fin K, (Real.sqrt (α k) : ℂ))
          = ((∏ k : Fin K, (Real.sqrt (α k) : ℂ)) * (∏ k : Fin K, (Real.sqrt (α k) : ℂ))) *
              (Hᴴ * H).det := by ring
        _ = (∏ k : Fin K, (α k : ℂ)) * (Hᴴ * H).det := by rw [hprod]
    rw [heq, ← Complex.ofReal_prod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hα_prod_pos : 0 < ∏ k : Fin K, α k := Finset.prod_pos fun k _ ↦ hα k
  have hmap := map_mul_diagonal_sqrt_stdRayleighChannelMatrixMeasure M fun k ↦ (hα k).le
  have hmulD_meas : Measurable fun H : Matrix (Fin M) (Fin K) ℂ ↦ H * D :=
    Continuous.measurable (by fun_prop)
  have hmeas_logb : Measurable fun H : Matrix (Fin M) (Fin K) ℂ ↦
      Real.logb 2 ((Hᴴ * H).det.re) :=
    (Real.measurable_log.comp
      (Complex.measurable_re.comp (Continuous.measurable (by fun_prop)))).div_const _
  have hae_pd : ∀ᵐ H ∂rayleighChannelMatrixMeasure M α, (Hᴴ * H).PosDef := by
    rw [← hmap]
    change ∀ᵐ H ∂(stdRayleighChannelMatrixMeasure M K).map (fun H ↦ H * D),
      Hᴴ * H ∈ {A | A.PosDef}
    rw [ae_map_iff hmulD_meas.aemeasurable
      (measurableSet_posDef.preimage (Continuous.measurable (by fun_prop)))]
    filter_upwards [hstd_pd] with H hH
    have heq : (H * D)ᴴ * (H * D) = star D * (Hᴴ * H) * D := by
      simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
    rw [heq]; exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hD_unit).mpr hH
  have hae_log : (fun H : Matrix (Fin M) (Fin K) ℂ ↦
      Real.logb 2 (((H * D)ᴴ * (H * D)).det.re)) =ᵐ[stdRayleighChannelMatrixMeasure M K]
      fun H ↦ (∑ k : Fin K, Real.logb 2 (α k)) + Real.logb 2 ((Hᴴ * H).det.re) := by
    filter_upwards [hstd_pd] with H hH
    have hH_re : 0 < (Hᴴ * H).det.re := by simpa using (RCLike.pos_iff.mp hH.det_pos).1
    rw [hdet_mul, Real.logb_mul hα_prod_pos.ne' hH_re.ne',
      Real.logb_prod _ _ fun k _ ↦ (hα k).ne']
  have hint : Integrable (fun H : Matrix (Fin M) (Fin K) ℂ ↦ Real.logb 2 ((Hᴴ * H).det.re))
      (rayleighChannelMatrixMeasure M α) := by
    rw [← hmap, integrable_map_measure hmeas_logb.aestronglyMeasurable hmulD_meas.aemeasurable]
    exact ((integrable_const _).add hstd_int).congr hae_log.symm
  have hval : ∫ H, Real.logb 2 ((Hᴴ * H).det.re) ∂rayleighChannelMatrixMeasure M α =
      ∑ k : Fin K,
        (Real.logb 2 (α k) +
          (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)), (a : ℝ)⁻¹) /
            Real.log 2) := by
    rw [← hmap, integral_map hmulD_meas.aemeasurable hmeas_logb.aestronglyMeasurable,
      integral_congr_ae hae_log, integral_add (integrable_const _) hstd_int, integral_const,
      probReal_univ, one_smul, hstd_val, Finset.sum_add_distrib]
  exact ⟨hae_pd, hint, hval⟩

private lemma integrable_finset_sum_real {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    simp [Finset.sum_insert ha]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [add_zero] at h1
    refine h1.congr fun x ↦ ?_
    simp [Finset.sum_insert ha]

private lemma integral_finset_sum_real {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    have hs_int := integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integrable_logb_det_one_add_smul_mul_conjTranspose {M K : ℕ}
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun H : Matrix (Fin M) (Fin K) ℂ ↦
      Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)).det.re))
      (rayleighChannelMatrixMeasure M α) := by
  have hnorm_sq_int (m : Fin M) (k : Fin K) :
      Integrable (fun H : Matrix (Fin M) (Fin K) ℂ ↦ ‖H m k‖ ^ 2)
        (rayleighChannelMatrixMeasure M α) := by
    have hm1 : Measurable fun H : Matrix (Fin M) (Fin K) ℂ ↦ ‖H m k‖ ^ 2 :=
      Continuous.measurable (by fun_prop)
    rw [rayleighChannelMatrixMeasure_def,
      integrable_map_measure hm1.aestronglyMeasurable (measurable_colsToMatrix M K).aemeasurable]
    have hcomp : ((fun H : Matrix (Fin M) (Fin K) ℂ ↦ ‖H m k‖ ^ 2) ∘ colsToMatrix M K) =
        (fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2) ∘ (fun cols : Fin K → Fin M → ℂ ↦ cols k) := by
      ext cols; simp [colsToMatrix_apply]
    have hm2 : Measurable fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2 := Continuous.measurable (by fun_prop)
    rw [hcomp,
      ← integrable_map_measure hm2.aestronglyMeasurable (measurable_pi_apply k).aemeasurable]
    have heval : (Measure.pi fun k : Fin K ↦ TauCeti.Probability.properComplexGaussianMeasure 0
        ((α k : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map (fun cols : Fin K → Fin M → ℂ ↦ cols k) =
        TauCeti.Probability.properComplexGaussianMeasure 0
          ((α k : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
      have hpm := Measure.pi_map_eval (fun k : Fin K ↦
        TauCeti.Probability.properComplexGaussianMeasure 0
          ((α k : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) k
      simpa using hpm
    rw [heval]
    have hC : ((α k : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
      simpa using posSemidef_ofReal_smul_mul_conjTranspose (hα k).le (1 : Matrix (Fin M) (Fin M) ℂ)
    have hlaw := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin M → ℂ) hC m
    simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.ofReal_re] at hlaw
    have hid_int : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure 1) := by
      rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi zero_lt_one]
      exact (integrableOn_pow_mul_exp_neg_Ioi 1).congr_fun
        (fun x _ ↦ by simp [pow_one, mul_comm]) measurableSet_Ioi
    have hmul_int : Integrable (id ∘ fun x : ℝ ↦ α k * x) (ProbabilityTheory.expMeasure 1) :=
      hid_int.const_mul (α k)
    rw [← integrable_map_measure (g := id) (f := fun x : ℝ ↦ α k * x)
      measurable_id.aestronglyMeasurable (measurable_const.mul measurable_id).aemeasurable,
      ← hlaw, integrable_map_measure (g := id) (f := fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2)
      measurable_id.aestronglyMeasurable hm2.aemeasurable] at hmul_int
    exact hmul_int
  have htot_int : Integrable (fun H : Matrix (Fin M) (Fin K) ℂ ↦
      ∑ m : Fin M, ∑ k : Fin K, ‖H m k‖ ^ 2) (rayleighChannelMatrixMeasure M α) :=
    integrable_finset_sum_real Finset.univ fun m _ ↦
      integrable_finset_sum_real Finset.univ fun k _ ↦ hnorm_sq_int m k
  have hmeas : Measurable fun H : Matrix (Fin M) (Fin K) ℂ ↦
      Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)).det.re) :=
    (Real.measurable_log.comp
      (Complex.measurable_re.comp (Continuous.measurable (by fun_prop)))).div_const _
  refine (htot_int.const_mul ((M : ℝ) * (Real.log 2)⁻¹ * p)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with H
  have hA := posDef_one_add_smul_mul_conjTranspose hp H
  have hdet_ge : 1 ≤ ((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)).det.re := by
    have hpsd : (((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)) -
        (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
      rw [add_sub_cancel_left]; exact posSemidef_ofReal_smul_mul_conjTranspose hp H
    simpa using posDef_det_re_le_det_re Matrix.PosDef.one hpsd
  have hdet_le : ((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)).det.re ≤
      (1 + p * ∑ m : Fin M, ∑ k : Fin K, ‖H m k‖ ^ 2) ^ M := by
    have hdiag (m : Fin M) :
        (((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)) m m).re ≤
          1 + p * ∑ m' : Fin M, ∑ k : Fin K, ‖H m' k‖ ^ 2 := by
      have hre : (((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)) m m).re =
          1 + p * ∑ k : Fin K, ‖H m k‖ ^ 2 := by
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
          Complex.add_re, Complex.one_re, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rw [hre]; gcongr
      exact Finset.single_le_sum (f := fun m' : Fin M ↦ ∑ k : Fin K, ‖H m' k‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
    have hdiag_nn (m : Fin M) :
        0 ≤ (((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)) m m).re := by
      simpa using (RCLike.nonneg_iff.mp hA.posSemidef.diag_nonneg).1
    have hprod_le :
        ∏ m : Fin M, (((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)) m m).re ≤
          ∏ _m : Fin M, (1 + p * ∑ m' : Fin M, ∑ k : Fin K, ‖H m' k‖ ^ 2) := by
      gcongr
      · exact fun m _ ↦ hdiag_nn m
      · exact hdiag m
    calc ((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)).det.re
        ≤ ∏ m : Fin M, (((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)) m m).re :=
          posDef_det_re_le_prod_diag hA
      _ ≤ ∏ _m : Fin M, (1 + p * ∑ m' : Fin M, ∑ k : Fin K, ‖H m' k‖ ^ 2) := hprod_le
      _ = (1 + p * ∑ m' : Fin M, ∑ k : Fin K, ‖H m' k‖ ^ 2) ^ M := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) hdet_ge)]
  have h1 : Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)).det.re) ≤
      (M : ℝ) * Real.logb 2 (1 + p * ∑ m : Fin M, ∑ k : Fin K, ‖H m k‖ ^ 2) := by
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) (zero_lt_one.trans_le hdet_ge) hdet_le
  have h2 : Real.logb 2 (1 + p * ∑ m : Fin M, ∑ k : Fin K, ‖H m k‖ ^ 2) ≤
      (Real.log 2)⁻¹ * (p * ∑ m : Fin M, ∑ k : Fin K, ‖H m k‖ ^ 2) := by
    rw [Real.logb, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))
    have hpos : 0 < 1 + p * ∑ m : Fin M, ∑ k : Fin K, ‖H m k‖ ^ 2 := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  nlinarith [show (0 : ℝ) ≤ M by positivity]

/-- **High-SNR ergodic communication sum-rate asymptotics under C-SIC**: for `1 ≤ K ≤ M` and
`α_k > 0`, `R_c^c(p_c) - K (log₂ p_c - L_c^c) → 0` as `p_c → ∞`. -/
theorem tendsto_ergodicCommRateCSIC_sub_asymptotic {M K : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) :
    Tendsto (fun p_c ↦
        ergodicCommRateCSIC M α p_c -
          commHighSNRSlope K * (Real.logb 2 p_c - commPowerOffsetCSIC M α))
      atTop (𝓝 0) := by
  have hK_pos : (0 : ℝ) < K := by positivity
  obtain ⟨hae_pd, hint_wishart, hval_wishart⟩ := rayleigh_ae_posDef_and_integral_logb_det hKM hα
  have hint_dom_base : Integrable (fun H : Matrix (Fin M) (Fin K) ℂ ↦
      Real.logb 2 (((1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det.re))
      (rayleighChannelMatrixMeasure M α) := by
    refine (integrable_logb_det_one_add_smul_mul_conjTranspose (M := M) hα zero_le_one).congr
      (ae_of_all _ fun H ↦ ?_)
    dsimp only; simp only [Complex.ofReal_one, one_smul]
    rw [Matrix.det_one_add_mul_comm H Hᴴ]
  let bound : Matrix (Fin M) (Fin K) ℂ → ℝ := fun H ↦
    Real.logb 2 (((1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det.re) -
      Real.logb 2 ((Hᴴ * H).det.re)
  let Δ : ℝ → Matrix (Fin M) (Fin K) ℂ → ℝ := fun p_c H ↦
    Real.logb 2 ((((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det.re) -
      Real.logb 2 ((Hᴴ * H).det.re)
  have hmeas_Δ (p_c : ℝ) : Measurable (Δ p_c) :=
    ((Real.measurable_log.comp (Complex.measurable_re.comp
      (Continuous.measurable (by fun_prop)))).div_const _).sub
      ((Real.measurable_log.comp (Complex.measurable_re.comp
        (Continuous.measurable (by fun_prop)))).div_const _)
  have hrew (p_c : ℝ) (hp : 1 ≤ p_c) :
      ergodicCommRateCSIC M α p_c -
        commHighSNRSlope K * (Real.logb 2 p_c - commPowerOffsetCSIC M α) =
        ∫ H, Δ p_c H ∂rayleighChannelMatrixMeasure M α := by
    have hp0 : 0 < p_c := zero_lt_one.trans_le hp
    have hae_eq : (fun H : Matrix (Fin M) (Fin K) ℂ ↦
        Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re)) =ᵐ[
          rayleighChannelMatrixMeasure M α]
        fun H ↦ Δ p_c H + ((K : ℝ) * Real.logb 2 p_c + Real.logb 2 ((Hᴴ * H).det.re)) := by
      filter_upwards [hae_pd] with H hH
      have hsylv : ((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det =
          ((1 : Matrix (Fin K) (Fin K) ℂ) + (p_c : ℂ) • (Hᴴ * H)).det := by
        simpa [Matrix.smul_mul, Matrix.mul_smul] using
          Matrix.det_one_add_mul_comm ((p_c : ℂ) • H) Hᴴ
      have hfac : ((1 : Matrix (Fin K) (Fin K) ℂ) + (p_c : ℂ) • (Hᴴ * H)).det =
          (p_c : ℂ) ^ K *
            (((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det := by
        have hmat : (1 : Matrix (Fin K) (Fin K) ℂ) + (p_c : ℂ) • (Hᴴ * H) =
            (p_c : ℂ) • (((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H) := by
          rw [smul_add, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hp0.ne',
            Complex.ofReal_one, one_smul]
        rw [hmat, Matrix.det_smul, Fintype.card_fin]
      have hdet_re : ((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re =
          p_c ^ K * (((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det.re := by
        rw [hsylv, hfac, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      have hshift_pos :
          0 < (((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det.re := by
        have hpsd : (((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H -
            Hᴴ * H).PosSemidef := by
          rw [add_sub_cancel_right]
          exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hp0.le))
        exact (RCLike.pos_iff.mp hH.det_pos).1.trans_le (posDef_det_re_le_det_re hH hpsd)
      rw [hdet_re, Real.logb_mul (pow_pos hp0 K).ne' hshift_pos.ne', Real.logb_pow]
      dsimp [Δ]; ring
    have hint_rhs : Integrable (fun H : Matrix (Fin M) (Fin K) ℂ ↦
        (K : ℝ) * Real.logb 2 p_c + Real.logb 2 ((Hᴴ * H).det.re))
        (rayleighChannelMatrixMeasure M α) :=
      (integrable_const ((K : ℝ) * Real.logb 2 p_c)).add hint_wishart
    have hint_Δ : Integrable (Δ p_c) (rayleighChannelMatrixMeasure M α) := by
      refine ((integrable_logb_det_one_add_smul_mul_conjTranspose hα hp0.le).sub hint_rhs).congr ?_
      filter_upwards [hae_eq] with H hH
      change Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re) -
        ((K : ℝ) * Real.logb 2 p_c + Real.logb 2 ((Hᴴ * H).det.re)) = Δ p_c H
      linarith
    rw [ergodicCommRateCSIC_def, integral_congr_ae hae_eq,
      MeasureTheory.integral_add hint_Δ hint_rhs,
      MeasureTheory.integral_add (integrable_const ((K : ℝ) * Real.logb 2 p_c)) hint_wishart,
      integral_const, probReal_univ, one_smul, hval_wishart, commHighSNRSlope_def,
      commPowerOffsetCSIC_def]
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    have hcancel : (K : ℝ) * (-(1 / (K : ℝ)) * ∑ k : Fin K,
        (Real.logb 2 (α k) +
          (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)), (a : ℝ)⁻¹) /
            Real.log 2)) =
        -(∑ k : Fin K, (Real.logb 2 (α k) +
          (-Real.eulerMascheroniConstant + ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)), (a : ℝ)⁻¹) /
            Real.log 2)) := by
      field_simp [hK_ne]; refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ ?_); ring
    linarith
  have hdct : Tendsto (fun p_c : ℝ ↦ ∫ H, Δ p_c H ∂rayleighChannelMatrixMeasure M α)
      atTop (𝓝 0) := by
    have h0_int : ∫ _H : Matrix (Fin M) (Fin K) ℂ, (0 : ℝ) ∂rayleighChannelMatrixMeasure M α = 0 :=
      by simp
    rw [← h0_int]
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun p_c ↦ (hmeas_Δ p_c).aestronglyMeasurable) ?_
      (hint_dom_base.sub hint_wishart) ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with p_c hp1
      have hp0 : 0 < p_c := zero_lt_one.trans_le hp1
      filter_upwards [hae_pd] with H hH
      have hH_re : 0 < (Hᴴ * H).det.re := (RCLike.pos_iff.mp hH.det_pos).1
      have hpsd1 : (((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H -
          Hᴴ * H).PosSemidef := by
        rw [add_sub_cancel_right]
        exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hp0.le))
      have hpsd2 : (((1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H) -
          (((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H)).PosSemidef := by
        have heq : ((1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H) -
            (((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H) =
            ((1 - p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) := by
          push_cast; rw [sub_smul, one_smul]; abel
        rw [heq]; exact Matrix.PosSemidef.one.smul
          (Complex.zero_le_real.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)))
      have hle1 := posDef_det_re_le_det_re hH hpsd1
      have hle2 := posDef_det_re_le_det_re
        (by
          have h := hH.add_posSemidef (Matrix.PosSemidef.one.smul
            (Complex.zero_le_real.mpr (inv_nonneg.mpr hp0.le)))
          rwa [add_comm] at h) hpsd2
      have hlog_ge : Real.logb 2 ((Hᴴ * H).det.re) ≤
          Real.logb 2 ((((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det.re) :=
        Real.logb_le_logb_of_le (by norm_num) hH_re hle1
      have hlog_le :
          Real.logb 2 ((((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det.re) ≤
          Real.logb 2 (((1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det.re) :=
        Real.logb_le_logb_of_le (by norm_num) (hH_re.trans_le hle1) hle2
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hlog_ge)]
      exact sub_le_sub_right hlog_le _
    · filter_upwards [hae_pd] with H hH
      have hH_re : 0 < (Hᴴ * H).det.re := by simpa using (RCLike.pos_iff.mp hH.det_pos).1
      have hinv_lim : Tendsto (fun p_c : ℝ ↦
          (((p_c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det.re)
          atTop (𝓝 ((Hᴴ * H).det.re)) := by
        have hcont : Continuous (fun c : ℝ ↦
            ((c : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ) + Hᴴ * H).det.re) := by fun_prop
        simpa only [Function.comp_def, Complex.ofReal_zero, zero_smul, zero_add] using
          (hcont.tendsto 0).comp tendsto_inv_atTop_zero
      have hlog_lim := (Real.continuousAt_logb (b := 2) hH_re.ne').tendsto.comp hinv_lim
      simpa [Δ] using hlog_lim.sub (tendsto_const_nhds (x := Real.logb 2 ((Hᴴ * H).det.re)))
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p_c hp1; exact (hrew p_c hp1).symm

/-- **High-SNR ergodic communication sum-rate asymptotics under S-SIC**: for `1 ≤ K ≤ M`,
`L ≥ 1`, `α_k > 0`, and `ϱ_l^2 > 0`, `R_c^s(p_c) - K (log₂ p_c - L_c^s) → 0` as `p_c → ∞`. -/
theorem tendsto_ergodicCommRateSSIC_sub_asymptotic {M K L : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M)
    (hL : 1 ≤ L) {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) {ϱ_sq : Fin L → ℝ} (hϱ : ∀ l, 0 < ϱ_sq l) :
    Tendsto (fun p_c ↦
        ergodicCommRateSSIC M α ϱ_sq p_c -
          commHighSNRSlope K * (Real.logb 2 p_c - commPowerOffsetSSIC M α ϱ_sq))
      atTop (𝓝 0) := by
  have hL_pos : (0 : ℝ) < L := by positivity
  have hsum_lim : Tendsto (fun p_c : ℝ ↦ (1 / (L : ℝ)) * ∑ l : Fin L,
      (ergodicCommRateCSIC M α (p_c / ϱ_sq l) -
        commHighSNRSlope K * (Real.logb 2 (p_c / ϱ_sq l) - commPowerOffsetCSIC M α)))
      atTop (𝓝 0) := by
    have h0 : (1 / (L : ℝ)) * (0 : ℝ) = 0 := by simp
    rw [← h0]; refine Tendsto.const_mul _ (tendsto_finset_sum_zero Finset.univ fun l _ ↦ ?_)
    exact (tendsto_ergodicCommRateCSIC_sub_asymptotic hK hKM hα).comp
      (Filter.tendsto_id.atTop_div_const (hϱ l))
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p_c hp0
  have hint_sum : ∫ H : Matrix (Fin M) (Fin K) ℂ,
      ∑ l : Fin L, Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) +
        ((p_c / ϱ_sq l : ℝ) : ℂ) • (H * Hᴴ)).det.re) ∂rayleighChannelMatrixMeasure M α =
      ∑ l : Fin L, ergodicCommRateCSIC M α (p_c / ϱ_sq l) :=
    integral_finset_sum_real Finset.univ fun l _ ↦
      integrable_logb_det_one_add_smul_mul_conjTranspose hα (div_pos hp0 (hϱ l)).le
  rw [ergodicCommRateSSIC_def, integral_const_mul, hint_sum]
  simp_rw [Real.logb_div hp0.ne' (hϱ _).ne', commHighSNRSlope_def, commPowerOffsetSSIC_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
  field_simp [hL_ne]; ring

/-- The unadjusted expression printed for `L_c^c` in `SIC_ISAC.tex`, where `-γ / ln 2` appears
inside the inner sum over `a ∈ {1, ..., M - k}` rather than outside it. -/
def unadjustedPaperCommPowerOffsetCSIC (M : ℕ) {K : ℕ} (α : Fin K → ℝ) : ℝ :=
  -(1 / (K : ℝ)) * ∑ k : Fin K,
    (Real.logb 2 (α k) +
      ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)), ((a : ℝ)⁻¹ - Real.eulerMascheroniConstant) / Real.log 2)

/-- Definitional unfolding of `unadjustedPaperCommPowerOffsetCSIC`. -/
theorem unadjustedPaperCommPowerOffsetCSIC_def (M : ℕ) {K : ℕ} (α : Fin K → ℝ) :
    unadjustedPaperCommPowerOffsetCSIC M α =
      -(1 / (K : ℝ)) * ∑ k : Fin K,
        (Real.logb 2 (α k) +
          ∑ a ∈ Finset.Icc 1 (M - (k.val + 1)),
            ((a : ℝ)⁻¹ - Real.eulerMascheroniConstant) / Real.log 2) := (rfl)

/-- **Counterexample to the unadjusted printed power offset**: for `M = 1`, `K = 1`, and `α₁ = 1`,
the printed expression evaluates to `0`, whereas the true high-SNR power offset is
`γ / ln 2 > 0`. -/
theorem unadjustedPaperCommPowerOffsetCSIC_counterexample :
    unadjustedPaperCommPowerOffsetCSIC 1 (fun _ : Fin 1 ↦ 1) = 0 ∧
    commPowerOffsetCSIC 1 (fun _ : Fin 1 ↦ 1) = Real.eulerMascheroniConstant / Real.log 2 ∧
    unadjustedPaperCommPowerOffsetCSIC 1 (fun _ : Fin 1 ↦ 1) ≠
      commPowerOffsetCSIC 1 (fun _ : Fin 1 ↦ 1) := by
  have h1 : unadjustedPaperCommPowerOffsetCSIC 1 (fun _ : Fin 1 ↦ 1) = 0 := by
    simp [unadjustedPaperCommPowerOffsetCSIC_def]
  have h2 : commPowerOffsetCSIC 1 (fun _ : Fin 1 ↦ 1) =
      Real.eulerMascheroniConstant / Real.log 2 := by
    simp [commPowerOffsetCSIC_def, neg_div]
  have hγ : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  exact (div_pos hγ (Real.log_pos (by norm_num))).ne

end Papers.arxiv_2302_03656
