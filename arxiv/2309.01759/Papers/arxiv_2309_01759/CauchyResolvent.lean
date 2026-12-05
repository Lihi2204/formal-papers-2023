module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yash Rastogi, "Extremal Growth of Multiple
   Toeplitz Operators and Applications to Numerical Stability of Approximation Schemes",
   arXiv:2309.01759, https://arxiv.org/abs/2309.01759v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01759.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Cauchy Integral, Integration by Parts, and Poisson Kernel Circle Estimates

This module establishes the analytical preliminaries used in the El-Fallah–Ransford finite-set
Kreiss-Ritt bound in Yash Rastogi, *Extremal Growth of Multiple Toeplitz Operators and
Applications to Numerical Stability of Approximation Schemes* (`arXiv:2309.01759v1`). All results
are proved under standard Lean axioms.

## Main declarations

* `one_add_inv_pow_mul_le_exp_div_two`: elementary calculus bound
  `(1 + n⁻¹)^n * ((n + 1) / (2n + 1)) ≤ e / 2` for `1 ≤ n`.
* `intervalIntegral_norm_circleMap_sub_rpow_neg_two`: Poisson kernel circle integral identity
  `∫_0^{2π} ‖r e^{iθ} - ζ‖^{-2} dθ = 2π / (r^2 - 1)` for `r > 1` and `‖ζ‖ = 1`.
* `circleIntegral_pow_smul_resolvent_eq`, `circleIntegral_pow_smul_resolvent_ibp`: Cauchy
  integral formula for `A^n` and integration by parts along circles `|z| = r > 1`.

## Source correspondence

* Section 1 (preliminaries to Corollary 1.3 of El-Fallah and Ransford):
  `one_add_inv_pow_mul_le_exp_div_two`, `intervalIntegral_norm_circleMap_sub_rpow_neg_two`,
  `circleIntegral_pow_smul_resolvent_eq`, `circleIntegral_pow_smul_resolvent_ibp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped ENNReal Real Interval

namespace Papers.arxiv_2309_01759

/-! ### Calculus and Poisson kernel circle integrals -/

section CalculusAndPoisson

private lemma log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  let g : ℝ → ℝ := fun x ↦ (x - x ^ 2 / 2 + x ^ 3 / 3) - Real.log (1 + x)
  let g' : ℝ → ℝ := fun x ↦ (1 - x + x ^ 2) - (1 + x)⁻¹
  have hderiv : ∀ x ∈ [[(0 : ℝ), t]], HasDerivAt g (g' x) x := by
    intro x hx
    have hx' : x ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ hx
    have h1x : 1 + x ≠ 0 := by linarith [hx'.1]
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log h1x
    have hpoly : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2 + y ^ 3 / 3)
        (1 - 2 * x / 2 + 3 * x ^ 2 / 3) x := by
      have h2 := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      have h3 := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
      convert ((hasDerivAt_id' x).fun_sub h2).fun_add h3 using 1
      norm_num
    convert hpoly.sub hlog using 1
    dsimp [g']
    rw [one_div]
    ring
  have hint : IntervalIntegrable g' volume 0 t := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx' : x ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ hx
    have h1x : 1 + x ≠ 0 := by linarith [hx'.1]
    exact ContinuousWithinAt.sub (by fun_prop)
      ((continuousAt_const.add continuousAt_id).inv₀ h1x).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..t, g' x := by
    refine intervalIntegral.integral_nonneg ht fun x hx ↦ ?_
    have hx₀ : 0 ≤ x := hx.1
    have h1x : 0 < 1 + x := by linarith
    dsimp [g']
    rw [sub_nonneg, ← one_div, div_le_iff₀ h1x]
    nlinarith [sq_nonneg x]
  have hg₀ : g 0 = 0 := by simp [g]
  have hgt : g t = (t - t ^ 2 / 2 + t ^ 3 / 3) - Real.log (1 + t) := rfl
  linarith

private lemma log_one_add_div_one_sub_le_cubic {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 3) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * t + t ^ 3 := by
  have h1t_pos : 0 < 1 - t := by linarith
  have h1pt_pos : 0 < 1 + t := by linarith
  rw [Real.log_div h1pt_pos.ne' h1t_pos.ne']
  let h : ℝ → ℝ := fun x ↦ (2 * x + x ^ 3) - (Real.log (1 + x) - Real.log (1 - x))
  let h' : ℝ → ℝ := fun x ↦ (2 + 3 * x ^ 2) - ((1 + x)⁻¹ + (1 - x)⁻¹)
  have hderiv : ∀ x ∈ [[(0 : ℝ), t]], HasDerivAt h (h' x) x := by
    intro x hx
    have hx' : x ∈ Set.Icc 0 t := Set.uIcc_of_le ht₀ ▸ hx
    have h1px : 1 + x ≠ 0 := by linarith [hx'.1]
    have h1mx : 1 - x ≠ 0 := by linarith [hx'.2]
    have hlog₁ : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log h1px
    have hlog₂ : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((0 - 1) / (1 - x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).log h1mx
    have hpoly : HasDerivAt (fun y : ℝ ↦ 2 * y + y ^ 3) (2 * 1 + 3 * x ^ 2) x :=
      ((hasDerivAt_id' x).const_mul 2).fun_add (hasDerivAt_pow 3 x)
    convert hpoly.sub (hlog₁.sub hlog₂) using 1
    dsimp [h']
    field_simp [h1px, h1mx]
    ring
  have hint : IntervalIntegrable h' volume 0 t := by
    refine ContinuousOn.intervalIntegrable fun x hx ↦ ?_
    have hx' : x ∈ Set.Icc 0 t := Set.uIcc_of_le ht₀ ▸ hx
    have h1px : 1 + x ≠ 0 := by linarith [hx'.1]
    have h1mx : 1 - x ≠ 0 := by linarith [hx'.2]
    have hc1 : ContinuousWithinAt (fun y : ℝ ↦ (1 + y)⁻¹) [[(0 : ℝ), t]] x :=
      ((continuousAt_const.add continuousAt_id).inv₀ h1px).continuousWithinAt
    have hc2 : ContinuousWithinAt (fun y : ℝ ↦ (1 - y)⁻¹) [[(0 : ℝ), t]] x :=
      ((continuousAt_const.sub continuousAt_id).inv₀ h1mx).continuousWithinAt
    exact ContinuousWithinAt.sub (by fun_prop) (hc1.add hc2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..t, h' x := by
    refine intervalIntegral.integral_nonneg ht₀ fun x hx ↦ ?_
    have hx₀ : 0 ≤ x := hx.1
    have hx₁ : x ≤ 1 / 3 := hx.2.trans ht₁
    have h1px : 0 < 1 + x := by linarith
    have h1mx : 0 < 1 - x := by linarith
    have hsq : 3 * x ^ 2 ≤ 1 := by nlinarith
    have hprod : 0 < (1 + x) * (1 - x) := mul_pos h1px h1mx
    dsimp [h']
    have hcomb : (1 + x)⁻¹ + (1 - x)⁻¹ = 2 / ((1 + x) * (1 - x)) := by
      field_simp [h1px.ne', h1mx.ne']
      ring
    rw [hcomb, sub_nonneg, div_le_iff₀ hprod]
    nlinarith [sq_nonneg x]
  have hh₀ : h 0 = 0 := by simp [h]
  have hht : h t = (2 * t + t ^ 3) - (Real.log (1 + t) - Real.log (1 - t)) := rfl
  linarith

/-- Elementary calculus bound used in the optimization of the circle radius `r = 1 + n⁻¹`. -/
theorem one_add_inv_pow_mul_le_exp_div_two {n : ℕ} (hn : 1 ≤ n) :
    (1 + (n : ℝ)⁻¹) ^ n * ((n + 1 : ℝ) / (2 * n + 1 : ℝ)) ≤ Real.exp 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  let t : ℝ := (2 * (n : ℝ) + 1)⁻¹
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
  have ht₀ : 0 ≤ t := inv_nonneg.mpr h2n1_pos.le
  have ht₁ : t ≤ 1 / 3 := by
    dsimp [t]
    rw [inv_le_comm₀ h2n1_pos (by norm_num)]
    linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have h1pt_pos : 0 < 1 + t := by linarith
  have hratio₁ : 1 + (n : ℝ)⁻¹ = (1 + t) / (1 - t) := by
    dsimp [t]
    field_simp [hn_pos.ne', h2n1_pos.ne']
    ring
  have hratio₂ : 2 * ((n + 1 : ℝ) / (2 * n + 1 : ℝ)) = 1 + t := by
    dsimp [t]
    field_simp [h2n1_pos.ne']
    ring
  have hlog_sum :
      (n : ℝ) * Real.log (1 + (n : ℝ)⁻¹) + Real.log (2 * ((n + 1 : ℝ) / (2 * n + 1 : ℝ))) ≤ 1 := by
    rw [hratio₁, hratio₂]
    have h1 := mul_le_mul_of_nonneg_left (log_one_add_div_one_sub_le_cubic ht₀ ht₁) hn_pos.le
    have h2 := log_one_add_le_cubic ht₀
    have hpoly_le : (n : ℝ) * (2 * t + t ^ 3) + (t - t ^ 2 / 2 + t ^ 3 / 3) ≤ 1 := by
      have hnt : (2 * (n : ℝ) + 1) * t = 1 := mul_inv_cancel₀ h2n1_pos.ne'
      have hbound : ((n : ℝ) + 1 / 3) * t ≤ 1 / 2 := by
        dsimp [t]
        rw [← div_eq_mul_inv, div_le_div_iff₀ h2n1_pos (by norm_num)]
        linarith
      have hident : (n : ℝ) * (2 * t + t ^ 3) + (t - t ^ 2 / 2 + t ^ 3 / 3) =
          (2 * (n : ℝ) + 1) * t - t ^ 2 * (1 / 2 - ((n : ℝ) + 1 / 3) * t) := by ring
      rw [hident, hnt]
      nlinarith [sq_nonneg t]
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_sum
  have h1n_pos : 0 < 1 + (n : ℝ)⁻¹ := by positivity
  have h2r_pos : 0 < 2 * ((n + 1 : ℝ) / (2 * n + 1 : ℝ)) := by positivity
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log h1n_pos, Real.exp_log h2r_pos] at hexp_le
  linarith

/-- The Poisson kernel circle integral for a pole `ζ` on the unit circle and radius `r > 1`. -/
theorem intervalIntegral_norm_circleMap_sub_rpow_neg_two {r : ℝ} (hr : 1 < r)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ (-2 : ℝ)) = 2 * Real.pi / (r ^ 2 - 1) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hζ_mem : ζ ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, hζ] using hr
  have hconst : DiffContOnCl ℂ (fun _ : ℂ ↦ (1 : ℂ)) (Metric.ball (0 : ℂ) r) :=
    (differentiableOn_const (1 : ℂ)).diffContOnCl
  have hpois := congr_arg Complex.re (hconst.circleAverage_poissonKernel_smul' hζ_mem)
  simp only [Real.circleAverage_def, circleMap, zero_add, sub_zero, mul_one,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] at hpois
  have hre_int :
      (((2 * (Real.pi : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (((‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ ^ 2 - ‖ζ‖ ^ 2) /
            ‖(r : ℂ) * Complex.exp (θ * Complex.I) - ζ‖ ^ 2 : ℝ) : ℂ))).re =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (r ^ 2 - 1) / ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ 2 := by
    have hcoeff : ((2 * (Real.pi : ℂ))⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoeff, Complex.re_ofReal_mul]
    simp_rw [← Complex.ofRealCLM_apply]
    rw [Complex.ofRealCLM.intervalIntegral_comp_comm]
    · congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [Complex.ofRealCLM_apply]
      have hnorm_z : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm_z, hζ, one_pow, mul_comm (θ : ℂ) Complex.I]
    · refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      refine Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ ?_
      have hne : (r : ℂ) * Complex.exp (θ * Complex.I) - ζ ≠ 0 := by
        intro heq
        have h1 := congr_arg norm (sub_eq_zero.mp heq)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀,
          Complex.norm_exp_ofReal_mul_I, mul_one, hζ] at h1
        linarith
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  rw [hre_int, Complex.one_re] at hpois
  have hrew :
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        (r ^ 2 - 1) / ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ 2) =
      (r ^ 2 - 1) *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ (-2 : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_eq_mul_inv]
  rw [hrew] at hpois
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hr2_ne : r ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [h2pi_ne, hr2_ne] at hpois ⊢
  linarith

end CalculusAndPoisson

/-! ### Cauchy integral formula and integration by parts for resolvents -/

section CauchyAndIBP

section NonComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma norm_op_pow_le (A : X →L[ℂ] X) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  cases k with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ k => exact norm_pow_le' A (Nat.succ_pos k)

/-- Every point outside the closed unit disk belongs to the resolvent set when
`σ(A) ⊆ closedBall 0 1`. -/
theorem mem_resolventSet_of_spectrum_subset_closedBall {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A ⊆ Metric.closedBall 0 1) {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ resolventSet ℂ A := by
  refine spectrum.notMem_iff.mp fun hmem ↦ ?_
  have hle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hspec hmem
  linarith

/-- On a nontrivial normed space, the resolvent is nonzero at every point of the resolvent set. -/
theorem resolvent_ne_zero_of_mem_resolventSet [Nontrivial X] {A : X →L[ℂ] X}
    {z : ℂ} (hz : z ∈ resolventSet ℂ A) :
    resolvent A z ≠ 0 := by
  have hu : IsUnit (resolvent A z) := by
    rw [spectrum.resolvent_eq hz]
    exact (hz.unit⁻¹ : (X →L[ℂ] X)ˣ).isUnit
  exact hu.ne_zero

end NonComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma resolvent_eq_tsum_of_norm_lt {A : X →L[ℂ] X} {z : ℂ} (hz : ‖A‖ < ‖z‖) :
    resolvent A z = ∑' k : ℕ, z⁻¹ ^ (k + 1) • A ^ k := by
  have hz₀ : z ≠ 0 := norm_pos_iff.mp ((norm_nonneg A).trans_lt hz)
  have hq : ‖z⁻¹‖ * ‖A‖ < 1 := by
    rw [norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hz₀)]
    simpa using hz
  have hsum₀ : Summable fun k : ℕ ↦ z⁻¹ ^ k • A ^ k := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (by positivity) hq) fun k ↦ ?_
    rw [norm_smul, norm_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (norm_op_pow_le A k) (pow_nonneg (norm_nonneg _) k)
  have hsum : Summable fun k : ℕ ↦ z⁻¹ ^ (k + 1) • A ^ k := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left ‖z⁻¹‖) fun k ↦ ?_
    rw [norm_smul, norm_pow, pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (norm_op_pow_le A k) (pow_nonneg (norm_nonneg _) k)
  set S : X →L[ℂ] X := ∑' k : ℕ, z⁻¹ ^ (k + 1) • A ^ k
  have hzS : z • S = ∑' k : ℕ, z⁻¹ ^ k • A ^ k := by
    rw [← (hsum.hasSum.const_smul z).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hz₀, one_mul]
  have hsplit : (∑' k : ℕ, z⁻¹ ^ k • A ^ k) = 1 + ∑' k : ℕ, z⁻¹ ^ (k + 1) • A ^ (k + 1) := by
    simpa only [pow_zero, one_smul] using hsum₀.tsum_eq_zero_add
  have hAS : A * S = ∑' k : ℕ, z⁻¹ ^ (k + 1) • A ^ (k + 1) := by
    rw [← (hsum.hasSum.mul_left A).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [mul_smul_comm, ← pow_succ']
  have hSA : S * A = ∑' k : ℕ, z⁻¹ ^ (k + 1) • A ^ (k + 1) := by
    rw [← (hsum.hasSum.mul_right A).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [smul_mul_assoc, ← pow_succ]
  have hmul₁ : (algebraMap ℂ (X →L[ℂ] X) z - A) * S = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc, one_mul, hzS, hsplit, hAS]
    abel
  have hmul₂ : S * (algebraMap ℂ (X →L[ℂ] X) z - A) = 1 := by
    rw [Algebra.algebraMap_eq_smul_one, mul_sub, mul_smul_comm, mul_one, hzS, hsplit, hSA]
    abel
  let u : (X →L[ℂ] X)ˣ := ⟨algebraMap ℂ (X →L[ℂ] X) z - A, S, hmul₁, hmul₂⟩
  change Ring.inverse (u : X →L[ℂ] X) = S
  rw [Ring.inverse_unit]
  rfl

/-- Cauchy integral representation of `A^n` on `|z| = r > 1` when `σ(A) ⊆ closedBall 0 1`. -/
theorem circleIntegral_pow_smul_resolvent_eq {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A ⊆ Metric.closedBall 0 1) (n : ℕ) {r : ℝ} (hr : 1 < r) :
    A ^ n = (2 * Real.pi * Complex.I)⁻¹ • ∮ z in C(0, r), z ^ n • resolvent A z := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  let R : ℝ := max (r + 1) (‖A‖ + 1)
  have hrR : r ≤ R := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hR₀ : 0 < R := hr₀.trans_le hrR
  have hAR : ‖A‖ < R := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  let f : ℂ → X →L[ℂ] X := fun z ↦ z ^ (n + 1) • resolvent A z
  have hdiff : DifferentiableOn ℂ f {z : ℂ | 1 < ‖z‖} := by
    intro z hz
    have hres : HasDerivAt (resolvent A) (-resolvent A z ^ 2) z :=
      spectrum.hasDerivAt_resolvent_const_left
        (mem_resolventSet_of_spectrum_subset_closedBall hspec hz)
    exact ((differentiableAt_id.pow (n + 1)).smul hres.differentiableAt).differentiableWithinAt
  have hann_sub : Metric.closedBall (0 : ℂ) R \ Metric.ball 0 r ⊆ {z : ℂ | 1 < ‖z‖} := by
    intro z hz
    have hzr : r ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
    exact hr.trans_le hzr
  have hint_ann :=
    Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      hr₀ hrR countable_empty (hdiff.continuousOn.mono hann_sub) fun z hz ↦ by
        have hzr : r < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1.2
        exact hdiff.differentiableAt
          ((isOpen_lt continuous_const continuous_norm).mem_nhds (hr.trans hzr))
  have hcongr_circle (ρ : ℝ) (hρ : 0 < ρ) :
      (∮ z in C(0, ρ), (z - 0)⁻¹ • f z) = ∮ z in C(0, ρ), z ^ n • resolvent A z := by
    refine circleIntegral.integral_congr hρ.le fun z hz ↦ ?_
    have hz₀ : z ≠ 0 := by
      intro h0
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz
      linarith
    dsimp [f]
    rw [sub_zero, smul_smul, pow_succ', ← mul_assoc, inv_mul_cancel₀ hz₀, one_mul]
  rw [hcongr_circle R hR₀, hcongr_circle r hr₀] at hint_ann
  let term : ℕ → ℂ → X →L[ℂ] X := fun k z ↦ (z ^ n * z⁻¹ ^ (k + 1)) • A ^ k
  have hq : ‖A‖ / R < 1 := (div_lt_one hR₀).mpr hAR
  have hsum_u : Summable fun k : ℕ ↦ R ^ n * R⁻¹ * (‖A‖ / R) ^ k :=
    (summable_geometric_of_lt_one (by positivity) hq).mul_left (R ^ n * R⁻¹)
  have hunif : TendstoUniformlyOn
      (fun s : Finset ℕ ↦ fun z ↦ ∑ k ∈ s, term k z)
      (fun z ↦ ∑' k : ℕ, term k z) atTop (Metric.sphere (0 : ℂ) R) := by
    refine tendstoUniformlyOn_tsum hsum_u fun k z hz ↦ ?_
    have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    dsimp [term]
    rw [norm_smul, norm_mul, norm_pow, norm_pow, norm_inv, hzR, pow_succ',
      div_eq_mul_inv (‖A‖) R, mul_comm (‖A‖) R⁻¹, mul_pow]
    have hcoeff : 0 ≤ R ^ n * R⁻¹ * R⁻¹ ^ k := by positivity
    calc R ^ n * (R⁻¹ * R⁻¹ ^ k) * ‖A ^ k‖
        = (R ^ n * R⁻¹ * R⁻¹ ^ k) * ‖A ^ k‖ := by ring
      _ ≤ (R ^ n * R⁻¹ * R⁻¹ ^ k) * ‖A‖ ^ k := mul_le_mul_of_nonneg_left (norm_op_pow_le A k) hcoeff
      _ = R ^ n * R⁻¹ * (R⁻¹ ^ k * ‖A‖ ^ k) := by ring
  have hcont_term : ∀ k : ℕ, ContinuousOn (term k) (Metric.sphere (0 : ℂ) R) := by
    intro k
    refine ContinuousOn.smul (f := fun z : ℂ ↦ z ^ n * z⁻¹ ^ (k + 1))
      (g := fun _ : ℂ ↦ A ^ k) ?_ continuousOn_const
    refine (continuousOn_id.pow n).mul ((continuousOn_id.inv₀ fun z hz ↦ ?_).pow (k + 1))
    dsimp only [id]
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz
    linarith
  have ht_int := hunif.tendsto_circleIntegral_of_continuousOn hR₀.le
    (Eventually.of_forall fun s ↦ continuousOn_finsetSum s fun k _ ↦ hcont_term k)
  have hlim_eq : (∮ z in C(0, R), ∑' k : ℕ, term k z) =
      ∮ z in C(0, R), z ^ n • resolvent A z := by
    refine circleIntegral.integral_congr hR₀.le fun z hz ↦ ?_
    have hzR : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [resolvent_eq_tsum_of_norm_lt (hzR.symm ▸ hAR)]
    have hsumm : Summable fun k : ℕ ↦ z⁻¹ ^ (k + 1) • A ^ k := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (by positivity) hq).mul_left R⁻¹) fun k ↦ ?_
      rw [norm_smul, norm_pow, norm_inv, hzR, pow_succ',
        div_eq_mul_inv (‖A‖) R, mul_comm (‖A‖) R⁻¹, mul_pow]
      have hcoeff : 0 ≤ R⁻¹ * R⁻¹ ^ k := by positivity
      calc R⁻¹ * R⁻¹ ^ k * ‖A ^ k‖
          = (R⁻¹ * R⁻¹ ^ k) * ‖A ^ k‖ := by ring
        _ ≤ (R⁻¹ * R⁻¹ ^ k) * ‖A‖ ^ k := mul_le_mul_of_nonneg_left (norm_op_pow_le A k) hcoeff
        _ = R⁻¹ * (R⁻¹ ^ k * ‖A‖ ^ k) := by ring
    rw [← (hsumm.hasSum.const_smul (z ^ n)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [smul_smul]
  have hhasSum_int : HasSum (fun k : ℕ ↦ ∮ z in C(0, R), term k z)
      (∮ z in C(0, R), z ^ n • resolvent A z) := by
    rw [← hlim_eq]
    exact ht_int.congr fun s ↦
      circleIntegral.integral_fun_sum fun k _ ↦ (hcont_term k).circleIntegrable hR₀.le
  have hterm_int : ∀ k : ℕ, (∮ z in C(0, R), term k z) =
      if k = n then (2 * Real.pi * Complex.I) • A ^ n else 0 := by
    intro k
    have hrew : (∮ z in C(0, R), term k z) =
        (∮ z in C(0, R), (z - 0) ^ ((n : ℤ) - (k : ℤ) - 1)) • A ^ k := by
      rw [← circleIntegral.integral_smul_const]
      refine circleIntegral.integral_congr hR₀.le fun z hz ↦ ?_
      have hz₀ : z ≠ 0 := by
        intro h0
        rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz
        linarith
      dsimp [term]
      congr 1
      rw [sub_zero, zpow_sub₀ hz₀, zpow_sub₀ hz₀, zpow_natCast, zpow_natCast, zpow_one,
        inv_pow, pow_succ, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [hrew]
    rcases eq_or_ne k n with rfl | hkn
    · have hexp : ((k : ℤ) - (k : ℤ) - 1) = -1 := by ring
      simp only [↓reduceIte, hexp, zpow_neg_one]
      rw [circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hR₀)]
    · have hne_neg1 : ((n : ℤ) - (k : ℤ) - 1) ≠ -1 := by omega
      have hzero_int : (∮ z in C(0, R), (z - 0) ^ ((n : ℤ) - (k : ℤ) - 1)) = 0 :=
        circleIntegral.integral_sub_zpow_of_ne hne_neg1 0 0 R
      simp only [hkn, ↓reduceIte, hzero_int, zero_smul]
  have hR_eq : (∮ z in C(0, R), z ^ n • resolvent A z) = (2 * Real.pi * Complex.I) • A ^ n := by
    rw [← hhasSum_int.tsum_eq]
    simp_rw [hterm_int]
    rw [tsum_eq_single n]
    · simp
    · intro k hk
      simp [hk]
  rw [← hint_ann, hR_eq, inv_smul_smul₀]
  simp [Complex.I_ne_zero]

/-- Derivative of `θ ↦ resolvent A (circleMap 0 r θ)` for `r > 1` and `σ(A) ⊆ closedBall 0 1`. -/
theorem hasDerivAt_circleMap_resolvent {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A ⊆ Metric.closedBall 0 1) {r : ℝ} (hr : 1 < r) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ resolvent A (circleMap 0 r t))
      ((circleMap 0 r θ * Complex.I) • (-resolvent A (circleMap 0 r θ) ^ 2)) θ := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hmem : circleMap 0 r θ ∈ resolventSet ℂ A :=
    mem_resolventSet_of_spectrum_subset_closedBall hspec (by simpa [abs_of_pos hr₀] using hr)
  exact (spectrum.hasDerivAt_resolvent_const_left hmem).scomp θ (hasDerivAt_circleMap 0 r θ)

private lemma hasDerivAt_circleMap_ibp_antideriv {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A ⊆ Metric.closedBall 0 1) (n : ℕ) {r : ℝ} (hr : 1 < r) (θ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ((n + 1 : ℂ)⁻¹ * circleMap 0 r t ^ (n + 1)) • resolvent A (circleMap 0 r t))
      (deriv (circleMap 0 r) θ • (circleMap 0 r θ ^ n • resolvent A (circleMap 0 r θ)) -
        ((n + 1 : ℂ)⁻¹) •
          (deriv (circleMap 0 r) θ •
            (circleMap 0 r θ ^ (n + 1) • (resolvent A (circleMap 0 r θ) ^ 2)))) θ := by
  have hn1_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hdγ := hasDerivAt_circleMap 0 r θ
  have hdpow : HasDerivAt (fun w : ℂ ↦ (n + 1 : ℂ)⁻¹ * w ^ (n + 1))
      ((n + 1 : ℂ)⁻¹ * ((n + 1 : ℂ) * circleMap 0 r θ ^ n)) (circleMap 0 r θ) := by
    simpa [Nat.add_sub_cancel] using
      (hasDerivAt_pow (n + 1) (circleMap 0 r θ)).const_mul ((n + 1 : ℂ)⁻¹)
  have hdscal : HasDerivAt (fun t : ℝ ↦ (n + 1 : ℂ)⁻¹ * circleMap 0 r t ^ (n + 1))
      (circleMap 0 r θ ^ n * (circleMap 0 r θ * Complex.I)) θ := by
    have hcomp : HasDerivAt ((fun w : ℂ ↦ (n + 1 : ℂ)⁻¹ * w ^ (n + 1)) ∘ circleMap 0 r)
        (((n + 1 : ℂ)⁻¹ * ((n + 1 : ℂ) * circleMap 0 r θ ^ n)) *
          (circleMap 0 r θ * Complex.I)) θ :=
      hdpow.comp θ hdγ
    have hring :
        ((n + 1 : ℂ)⁻¹ * ((n + 1 : ℂ) * circleMap 0 r θ ^ n)) * (circleMap 0 r θ * Complex.I) =
        circleMap 0 r θ ^ n * (circleMap 0 r θ * Complex.I) := by
      calc ((n + 1 : ℂ)⁻¹ * ((n + 1 : ℂ) * circleMap 0 r θ ^ n)) * (circleMap 0 r θ * Complex.I)
          = ((n + 1 : ℂ)⁻¹ * (n + 1 : ℂ)) *
              (circleMap 0 r θ ^ n * (circleMap 0 r θ * Complex.I)) := by ring
        _ = circleMap 0 r θ ^ n * (circleMap 0 r θ * Complex.I) := by
              rw [inv_mul_cancel₀ hn1_ne, one_mul]
    exact hring ▸ hcomp
  have hdres := hasDerivAt_circleMap_resolvent hspec hr θ
  have hderiv_eq :
      ((n + 1 : ℂ)⁻¹ * circleMap 0 r θ ^ (n + 1)) •
          ((circleMap 0 r θ * Complex.I) • (-resolvent A (circleMap 0 r θ) ^ 2)) +
        (circleMap 0 r θ ^ n * (circleMap 0 r θ * Complex.I)) • resolvent A (circleMap 0 r θ) =
      deriv (circleMap 0 r) θ • (circleMap 0 r θ ^ n • resolvent A (circleMap 0 r θ)) -
        ((n + 1 : ℂ)⁻¹) •
          (deriv (circleMap 0 r) θ •
            (circleMap 0 r θ ^ (n + 1) • (resolvent A (circleMap 0 r θ) ^ 2))) := by
    rw [deriv_circleMap, sub_eq_add_neg, add_comm]
    congr 1
    · rw [smul_smul, mul_comm (circleMap 0 r θ ^ n)]
    · simp only [smul_neg, ← neg_smul, smul_smul]
      congr 1
      ring
  exact hderiv_eq ▸ hdscal.fun_smul hdres

/-- Integration by parts along the circle `|z| = r > 1` for all `n : ℕ`. -/
theorem circleIntegral_pow_smul_resolvent_ibp {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A ⊆ Metric.closedBall 0 1) (n : ℕ) {r : ℝ} (hr : 1 < r) :
    (∮ z in C(0, r), z ^ n • resolvent A z) =
      ((n + 1 : ℂ))⁻¹ • ∮ z in C(0, r), z ^ (n + 1) • (resolvent A z ^ 2) := by
  have hres_cont : Continuous fun θ : ℝ ↦ resolvent A (circleMap 0 r θ) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      (hasDerivAt_circleMap_resolvent hspec hr θ).continuousAt
  have hint₁ : IntervalIntegrable
      (fun θ : ℝ ↦ deriv (circleMap 0 r) θ • (circleMap 0 r θ ^ n • resolvent A (circleMap 0 r θ)))
      volume 0 (2 * Real.pi) := by
    simp_rw [deriv_circleMap]
    exact (((continuous_circleMap 0 r).mul continuous_const).smul
      ((continuous_circleMap 0 r).pow n |>.smul hres_cont)).intervalIntegrable 0 (2 * Real.pi)
  have hint₂ : IntervalIntegrable
      (fun θ : ℝ ↦ ((n + 1 : ℂ)⁻¹) • (deriv (circleMap 0 r) θ •
        (circleMap 0 r θ ^ (n + 1) • (resolvent A (circleMap 0 r θ) ^ 2))))
      volume 0 (2 * Real.pi) := by
    simp_rw [deriv_circleMap]
    exact ((((continuous_circleMap 0 r).mul continuous_const).smul
      ((continuous_circleMap 0 r).pow (n + 1) |>.smul (hres_cont.pow 2))).const_smul
        ((n + 1 : ℂ)⁻¹)).intervalIntegrable 0 (2 * Real.pi)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ hasDerivAt_circleMap_ibp_antideriv hspec n hr θ) (hint₁.sub hint₂)
  have hper :
      ((n + 1 : ℂ)⁻¹ * circleMap 0 r (2 * Real.pi) ^ (n + 1)) •
          resolvent A (circleMap 0 r (2 * Real.pi)) -
        ((n + 1 : ℂ)⁻¹ * circleMap 0 r 0 ^ (n + 1)) •
          resolvent A (circleMap 0 r 0) = 0 := by
    have hγ_per : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
      simpa using periodic_circleMap 0 r 0
    rw [hγ_per, sub_self]
  rw [hper, intervalIntegral.integral_sub hint₁ hint₂, sub_eq_zero] at hftc
  have hF₂_int :
      (∫ θ in (0 : ℝ)..2 * Real.pi, ((n + 1 : ℂ)⁻¹) • (deriv (circleMap 0 r) θ •
        (circleMap 0 r θ ^ (n + 1) • (resolvent A (circleMap 0 r θ) ^ 2)))) =
      ((n + 1 : ℂ))⁻¹ • ∮ z in C(0, r), z ^ (n + 1) • (resolvent A z ^ 2) := by
    dsimp [circleIntegral]
    rw [intervalIntegral.integral_smul]
  exact hftc.trans hF₂_int

/-- Positive-power norm estimate `‖A^n‖ ≤ (e / 2) C^2 #E` for `n ≥ 1` via Cauchy integration by
parts and the Poisson kernel bound at radius `r = 1 + n⁻¹`. -/
theorem norm_pow_le_elFallahRansford_of_one_le {A : X →L[ℂ] X}
    (hspec : spectrum ℂ A ⊆ Metric.closedBall 0 1)
    {E : Finset ℂ} (hne : E.Nonempty) (hE : (E : Set ℂ) ⊆ Metric.sphere (0 : ℂ) 1)
    {C : ℝ} (hC : 0 < C)
    (hres : ∀ z : ℂ, 1 < ‖z‖ → ‖resolvent A z‖ ≤ C / Metric.infDist z (E : Set ℂ))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖A ^ n‖ ≤ (Real.exp 1 / 2) * C ^ 2 * (E.card : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  let r : ℝ := 1 + (n : ℝ)⁻¹
  have hr : 1 < r := by dsimp [r]; linarith [inv_pos.mpr hn_pos]
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hcauchy := circleIntegral_pow_smul_resolvent_eq hspec n hr
  rw [circleIntegral_pow_smul_resolvent_ibp hspec n hr] at hcauchy
  have hnorm_An : ‖A ^ n‖ ≤
      (2 * Real.pi)⁻¹ * ((n : ℝ) + 1)⁻¹ *
        ‖∮ z in C(0, r), z ^ (n + 1) • (resolvent A z ^ 2)‖ := by
    rw [hcauchy, norm_smul, norm_smul, norm_inv, norm_inv,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hcast : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
      have : ((n + 1 : ℂ)) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1_pos]
    rw [hcast, mul_assoc]
  have hres_cont : Continuous fun θ : ℝ ↦ resolvent A (circleMap 0 r θ) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      (hasDerivAt_circleMap_resolvent hspec hr θ).continuousAt
  have hcirc_le : ‖∮ z in C(0, r), z ^ (n + 1) • (resolvent A z ^ 2)‖ ≤
      r ^ (n + 2) * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖resolvent A (circleMap 0 r θ)‖ ^ 2 := by
    dsimp [circleIntegral]
    have hint_lhs : IntervalIntegrable
        (fun θ : ℝ ↦ ‖deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (n + 1) •
          (resolvent A (circleMap 0 r θ) ^ 2))‖) volume 0 (2 * Real.pi) := by
      simp_rw [deriv_circleMap]
      exact (Continuous.norm (((continuous_circleMap 0 r).mul continuous_const).smul
        ((continuous_circleMap 0 r).pow (n + 1) |>.smul (hres_cont.pow 2)))).intervalIntegrable
          0 (2 * Real.pi)
    calc ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (n + 1) •
            (resolvent A (circleMap 0 r θ) ^ 2))‖
        ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
            ‖deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (n + 1) •
              (resolvent A (circleMap 0 r θ) ^ 2))‖ :=
          intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
            r ^ (n + 2) * ‖resolvent A (circleMap 0 r θ)‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_lhs
            ((continuous_const.mul (hres_cont.norm.pow 2)).intervalIntegrable 0 (2 * Real.pi))
            fun θ _ ↦ ?_
          rw [deriv_circleMap, norm_smul, norm_smul, norm_mul, norm_I, mul_one,
            norm_circleMap_zero, abs_of_pos hr₀, norm_pow, norm_circleMap_zero, abs_of_pos hr₀,
            pow_add _ (n + 1) 1, pow_one]
          calc r * (r ^ (n + 1) * ‖resolvent A (circleMap 0 r θ) ^ 2‖)
              ≤ r * (r ^ (n + 1) * ‖resolvent A (circleMap 0 r θ)‖ ^ 2) := by
                gcongr
                exact norm_op_pow_le _ 2
            _ = r ^ (n + 1) * r * ‖resolvent A (circleMap 0 r θ)‖ ^ 2 := by ring
      _ = r ^ (n + 2) * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖resolvent A (circleMap 0 r θ)‖ ^ 2 :=
          intervalIntegral.integral_const_mul _ _
  have hpt_le : ∀ θ : ℝ, ‖resolvent A (circleMap 0 r θ)‖ ^ 2 ≤
      C ^ 2 * ∑ ζ ∈ E, ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ (-2 : ℝ) := by
    intro θ
    set z := circleMap 0 r θ
    have hzr : ‖z‖ = r := by simp [z, abs_of_pos hr₀]
    obtain ⟨ζ, hζE, hζ_dist⟩ :=
      (Finset.finite_toSet E).isCompact.exists_infDist_eq_dist hne z
    have hζ_norm : ‖ζ‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hE hζE
    have hdist_pos : 0 < ‖z - ζ‖ := by
      have h1 : ‖z‖ - ‖ζ‖ ≤ ‖z - ζ‖ := norm_sub_norm_le z ζ
      linarith
    have hres_z : ‖resolvent A z‖ ≤ C / ‖z - ζ‖ := by
      have h1 := hres z (hzr.symm ▸ hr)
      rwa [hζ_dist, dist_eq_norm] at h1
    have hsq : ‖resolvent A z‖ ^ 2 ≤ C ^ 2 * ‖z - ζ‖ ^ (-2 : ℝ) := by
      calc ‖resolvent A z‖ ^ 2 ≤ (C / ‖z - ζ‖) ^ 2 := by gcongr
        _ = C ^ 2 * ‖z - ζ‖ ^ (-2 : ℝ) := by
          rw [div_pow, Real.rpow_neg (norm_nonneg _), Real.rpow_two, div_eq_mul_inv]
    have hsum_le : ‖z - ζ‖ ^ (-2 : ℝ) ≤
        ∑ η ∈ E, ‖(r : ℂ) * Complex.exp (Complex.I * θ) - η‖ ^ (-2 : ℝ) := by
      have hz_eq : z = (r : ℂ) * Complex.exp (Complex.I * θ) := by
        simp [z, circleMap, mul_comm (θ : ℂ) Complex.I]
      rw [hz_eq]
      exact Finset.single_le_sum (fun η _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hζE
    exact hsq.trans (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg C))
  have hint_term : ∀ ζ ∈ E, IntervalIntegrable
      (fun θ : ℝ ↦ ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ (-2 : ℝ))
      volume 0 (2 * Real.pi) := by
    intro ζ hζE
    have hζ_norm : ‖ζ‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hE hζE
    refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
    refine Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl ?_
    have hne0 : (r : ℂ) * Complex.exp (Complex.I * θ) - ζ ≠ 0 := by
      intro heq
      have h1 := congr_arg norm (sub_eq_zero.mp heq)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, hζ_norm] at h1
      linarith
    exact norm_ne_zero_iff.mpr hne0
  have hint_le : (∫ θ in (0 : ℝ)..2 * Real.pi, ‖resolvent A (circleMap 0 r θ)‖ ^ 2) ≤
      C ^ 2 * ((E.card : ℝ) * (2 * Real.pi / (r ^ 2 - 1))) := by
    have hint_rhs : IntervalIntegrable
        (fun θ : ℝ ↦ C ^ 2 * ∑ ζ ∈ E, ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ (-2 : ℝ))
        volume 0 (2 * Real.pi) := by
      simp_rw [Finset.mul_sum]
      have hsum_eq :
          (∑ ζ ∈ E, fun θ : ℝ ↦ C ^ 2 * ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ (-2 : ℝ)) =
          fun θ : ℝ ↦ ∑ ζ ∈ E, C ^ 2 * ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ (-2 : ℝ) := by
        ext θ
        simp
      rw [← hsum_eq]
      exact IntervalIntegrable.sum E fun ζ hζ ↦ (hint_term ζ hζ).const_mul (C ^ 2)
    calc (∫ θ in (0 : ℝ)..2 * Real.pi, ‖resolvent A (circleMap 0 r θ)‖ ^ 2)
        ≤ ∫ θ in (0 : ℝ)..2 * Real.pi,
            C ^ 2 * ∑ ζ ∈ E, ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ (-2 : ℝ) :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le
            ((hres_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)) hint_rhs fun θ _ ↦ hpt_le θ
      _ = C ^ 2 * ∑ ζ ∈ E,
            (∫ θ in (0 : ℝ)..2 * Real.pi,
              ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ (-2 : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_term]
      _ = C ^ 2 * ((E.card : ℝ) * (2 * Real.pi / (r ^ 2 - 1))) := by
          congr 1
          have hcongr : ∑ ζ ∈ E,
              (∫ θ in (0 : ℝ)..2 * Real.pi,
                ‖(r : ℂ) * Complex.exp (Complex.I * θ) - ζ‖ ^ (-2 : ℝ)) =
              ∑ _ζ ∈ E, (2 * Real.pi / (r ^ 2 - 1)) := by
            refine Finset.sum_congr rfl fun ζ hζE ↦ ?_
            have hζ_norm : ‖ζ‖ = 1 := by
              simpa [Metric.mem_sphere, dist_zero_right] using hE hζE
            exact intervalIntegral_norm_circleMap_sub_rpow_neg_two hr hζ_norm
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hr2_pos : 0 < r ^ 2 - 1 := by nlinarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
  have hrad_id : r ^ (n + 2) / (((n : ℝ) + 1) * (r ^ 2 - 1)) =
      (1 + (n : ℝ)⁻¹) ^ n * ((n + 1 : ℝ) / (2 * n + 1 : ℝ)) := by
    have hr_eq : r = ((n : ℝ) + 1) / (n : ℝ) := by
      dsimp [r]; field_simp [hn_pos.ne']
    have hr2_eq : r ^ 2 - 1 = (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2 := by
      rw [hr_eq]; field_simp [hn_pos.ne']; ring
    rw [pow_add _ n 2, hr2_eq]
    calc r ^ n * r ^ 2 / (((n : ℝ) + 1) * ((2 * (n : ℝ) + 1) / (n : ℝ) ^ 2))
        = r ^ n * (((n : ℝ) + 1) / (n : ℝ)) ^ 2 /
            (((n : ℝ) + 1) * ((2 * (n : ℝ) + 1) / (n : ℝ) ^ 2)) := by rw [hr_eq]
      _ = (1 + (n : ℝ)⁻¹) ^ n * ((n + 1 : ℝ) / (2 * n + 1 : ℝ)) := by
          dsimp [r]
          field_simp [hn_pos.ne', hn1_pos.ne', h2n1_pos.ne']
  calc ‖A ^ n‖
      ≤ (2 * Real.pi)⁻¹ * ((n : ℝ) + 1)⁻¹ *
          (r ^ (n + 2) * (C ^ 2 * ((E.card : ℝ) * (2 * Real.pi / (r ^ 2 - 1))))) := by
        refine hnorm_An.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact hcirc_le.trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
    _ = C ^ 2 * (E.card : ℝ) * (r ^ (n + 2) / (((n : ℝ) + 1) * (r ^ 2 - 1))) := by
        field_simp [Real.two_pi_pos.ne', hn1_pos.ne', hr2_pos.ne']
    _ = C ^ 2 * (E.card : ℝ) *
          ((1 + (n : ℝ)⁻¹) ^ n * ((n + 1 : ℝ) / (2 * n + 1 : ℝ))) := by rw [hrad_id]
    _ ≤ C ^ 2 * (E.card : ℝ) * (Real.exp 1 / 2) :=
        mul_le_mul_of_nonneg_left (one_add_inv_pow_mul_le_exp_div_two hn) (by positivity)
    _ = (Real.exp 1 / 2) * C ^ 2 * (E.card : ℝ) := by ring

end CauchyAndIBP

end Papers.arxiv_2309_01759
