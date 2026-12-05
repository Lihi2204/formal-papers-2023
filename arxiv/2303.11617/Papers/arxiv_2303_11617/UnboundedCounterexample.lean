module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_11617.GlobalTangentBounds

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Unbounded Counterexample to Global Tangent Bounds (`arXiv:2303.11617`, §4.3)

Formalization of the `C^∞` strictly convex Gaussian-bump activation `gaussianBump ∈ \mathcal{A}^1`
with second derivative
`exp (-t ^ 2) + ∑' k, 2 ^ (-3 * (k + 1)) * exp (-(t - 2 ^ (k + 1)) ^ 2)`, demonstrating:
1. Global failure of uniform two-tangent bounds on unbounded compatible
   intervals for every exponent `p ∈ (0, ∞]` (`lem_bound_counterexample`,
   `not_exists_hasTangentBounds_gaussianBump`);
2. Equidistributed CPWL approximation rate obstruction: `Ω(n^{-4/3})` in
   `L^∞`, `Ω(n^{-5/4})` in `L^2`, and `Ω(n^{-(4q^2 - 1)/(3q^2)})` in `L^q` for `q ∈ (1, ∞)`
   (`prop_cpwl_equidist_lower_bound`).

## Main declarations

- `gaussianBumpTerm`, `gaussianSecondDeriv`, `gaussianDeriv`, `gaussianBump`: strictly convex `C^∞`
  dyadic Gaussian-bump activation in `\mathcal{A}^1` (`contDiff_gaussianBump`,
  `inAsymptoticClass_gaussianBump`, `compatiblePartition_gaussianBump`).
- `lem_bound_counterexample`, `not_exists_hasTangentBounds_gaussianBump`: refutation of uniform
  two-tangent `L^p` bounds across unbounded compatible subintervals for every `p > 0`.
- `IsEquidistributedNodes`, `prop_cpwl_equidist_lower_bound_top`,
  `prop_cpwl_equidist_lower_bound_finite`, `prop_cpwl_equidist_lower_bound`,
  `prop_cpwl_equidist_lower_bound_two`: equidistributed CPWL rate obstructions on `ℝ`.

## Source correspondence

- `src/4.cpwlisation.tex`: lines 55–89.
- `src/9.proofs.tex`: lines 14–112.

## Formalization Notes

Uniform two-tangent error bounds on unbounded compatible intervals and the
resulting `O(n^{-2})` equidistributed CPWL rate do not hold across the full
asymptotic class `\mathcal{A}^α`: `gaussianBump ∈ \mathcal{A}^1` has strictly positive second
derivative (`z = 2`, `κ = 1`) yet violates `HasTangentBounds` for every `p ∈ (0, ∞]` and forces
equidistributed `n`-node tangent CPWL approximations to decay no faster than `n^{-4/3}` in `L^∞`
and `n^{-(4q^2 - 1)/(3q^2)}` in `L^q` (`1 < q < ∞`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Gaussian-Bump Activation `gaussianBump ∈ \mathcal{A}^1` -/

section GaussianBumpActivation

/-- `k`-th dyadic Gaussian bump term `2 ^ (-3 * (k + 1)) * exp (-(t - 2 ^ (k + 1)) ^ 2)`. -/
def gaussianBumpTerm (k : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ (-3 * ((k : ℝ) + 1)) * Real.exp (-(t - (2 : ℝ) ^ (k + 1)) ^ 2)

theorem gaussianBumpTerm_def (k : ℕ) : gaussianBumpTerm k = fun t ↦
    (2 : ℝ) ^ (-3 * ((k : ℝ) + 1)) * Real.exp (-(t - (2 : ℝ) ^ (k + 1)) ^ 2) := rfl

@[simp, grind =] theorem gaussianBumpTerm_apply (k : ℕ) (t : ℝ) : gaussianBumpTerm k t =
    (2 : ℝ) ^ (-3 * ((k : ℝ) + 1)) * Real.exp (-(t - (2 : ℝ) ^ (k + 1)) ^ 2) := rfl

private lemma gaussianBumpTerm_coeff_eq (k : ℕ) :
    (2 : ℝ) ^ (-3 * ((k : ℝ) + 1)) = (1 / 8 : ℝ) ^ (k + 1) := by
  have h1 : (2 : ℝ) ^ (-3 * ((k : ℝ) + 1)) = ((2 : ℝ) ^ (-3 : ℝ)) ^ (k + 1) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-3 : ℝ)) (k + 1), ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have h2 : (2 : ℝ) ^ (-3 : ℝ) = (1 / 8 : ℝ) := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]; norm_num
  rw [h1, h2]

private lemma summable_geom_one_eighth_succ : Summable (fun k : ℕ ↦ (1 / 8 : ℝ) ^ (k + 1)) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective

private lemma tsum_geom_one_eighth_succ : (∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 1)) = (1 / 7 : ℝ) := by
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma gaussianBumpTerm_pos (k : ℕ) (t : ℝ) : 0 < gaussianBumpTerm k t := by
  rw [gaussianBumpTerm_apply]; positivity

lemma gaussianBumpTerm_le (k : ℕ) (t : ℝ) : gaussianBumpTerm k t ≤ (1 / 8 : ℝ) ^ (k + 1) := by
  rw [gaussianBumpTerm_apply, gaussianBumpTerm_coeff_eq]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

lemma summable_gaussianBumpTerm (t : ℝ) : Summable (fun k : ℕ ↦ gaussianBumpTerm k t) :=
  .of_nonneg_of_le (fun k ↦ (gaussianBumpTerm_pos k t).le) (fun k ↦ gaussianBumpTerm_le k t)
    summable_geom_one_eighth_succ

/-- Second derivative `exp (-t ^ 2) + ∑' k, gaussianBumpTerm k t` of the Gaussian-bump
activation. -/
def gaussianSecondDeriv (t : ℝ) : ℝ := Real.exp (-t ^ 2) + ∑' k : ℕ, gaussianBumpTerm k t

theorem gaussianSecondDeriv_def :
    gaussianSecondDeriv = fun t ↦ Real.exp (-t ^ 2) + ∑' k : ℕ, gaussianBumpTerm k t := rfl

@[simp, grind =] theorem gaussianSecondDeriv_apply (t : ℝ) :
    gaussianSecondDeriv t = Real.exp (-t ^ 2) + ∑' k : ℕ, gaussianBumpTerm k t := rfl

lemma gaussianSecondDeriv_pos (t : ℝ) : 0 < gaussianSecondDeriv t := by
  rw [gaussianSecondDeriv_apply]
  have hts : 0 ≤ ∑' k : ℕ, gaussianBumpTerm k t :=
    tsum_nonneg fun k ↦ (gaussianBumpTerm_pos k t).le
  linarith [Real.exp_pos (-t ^ 2)]

lemma gaussianSecondDeriv_le (t : ℝ) : gaussianSecondDeriv t ≤ 8 / 7 := by
  rw [gaussianSecondDeriv_apply]
  have h1 : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have h2 : ∑' k : ℕ, gaussianBumpTerm k t ≤ 1 / 7 :=
    (Summable.tsum_le_tsum (fun k ↦ gaussianBumpTerm_le k t) (summable_gaussianBumpTerm t)
      summable_geom_one_eighth_succ).trans_eq tsum_geom_one_eighth_succ
  linarith

private lemma abs_pow_mul_exp_neg_sq_le (n : ℕ) (x : ℝ) :
    |x| ^ n * Real.exp (-x ^ 2) ≤ max 1 (n.factorial : ℝ) := by
  rcases le_or_gt |x| 1 with hx | hx
  · exact (mul_le_mul (pow_le_one₀ (abs_nonneg x) hx)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
      (Real.exp_pos _).le zero_le_one).trans ((one_mul 1).le.trans (le_max_left _ _))
  · have hpow : |x| ^ n ≤ (x ^ 2) ^ n := by
      calc |x| ^ n ≤ (|x| ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg x)
            (le_self_pow₀ hx.le (by norm_num)) n
        _ = (x ^ 2) ^ n := by rw [sq_abs]
    have hdiv := Real.pow_div_factorial_le_exp (x := x ^ 2) (sq_nonneg x) n
    have hfac : (x ^ 2) ^ n * Real.exp (-x ^ 2) ≤ (n.factorial : ℝ) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      rw [div_le_iff₀ (by positivity)] at hdiv; linarith
    exact ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hfac).trans
      (le_max_right _ _)

private lemma exists_bound_iteratedDeriv_exp_neg_sq (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |iteratedDeriv m (fun s : ℝ ↦ Real.exp (-s ^ 2)) t| ≤ C := by
  have hpoly : ∃ p : Polynomial ℝ, ∀ t : ℝ,
      iteratedDeriv m (fun s : ℝ ↦ Real.exp (-s ^ 2)) t = p.eval t * Real.exp (-t ^ 2) := by
    induction m with
    | zero => exact ⟨1, fun t ↦ by simp⟩
    | succ m ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨Polynomial.derivative p - 2 * Polynomial.X * p, fun t ↦ ?_⟩
      rw [iteratedDeriv_succ, show iteratedDeriv m (fun s : ℝ ↦ Real.exp (-s ^ 2)) =
        fun s ↦ p.eval s * Real.exp (-s ^ 2) from funext hp]
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Real.exp (-t ^ 2) * (-2 * t)) t := by
        convert (hasDerivAt_pow 2 t).fun_neg.exp using 1; ring
      rw [((p.hasDerivAt t).fun_mul hd).deriv]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      ring
  obtain ⟨p, hp⟩ := hpoly
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * max 1 (i.factorial : ℝ),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (by positivity), fun t ↦ ?_⟩
  rw [hp t, abs_mul, abs_of_pos (Real.exp_pos _), Polynomial.eval_eq_sum_range]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
    (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul, abs_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_sq_le i t) (abs_nonneg _)

/-- `gaussianSecondDeriv` is `C^∞` on `ℝ`. -/
theorem contDiff_gaussianSecondDeriv : ContDiff ℝ (⊤ : ℕ∞) gaussianSecondDeriv := by
  rw [gaussianSecondDeriv_def]
  choose C _ hC using exists_bound_iteratedDeriv_exp_neg_sq
  have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ ∑' k : ℕ, gaussianBumpTerm k t) := by
    refine contDiff_tsum (v := fun m k ↦ C m * (1 / 8 : ℝ) ^ (k + 1))
      (fun k ↦ by rw [gaussianBumpTerm_def]; fun_prop)
      (fun m _ ↦ summable_geom_one_eighth_succ.mul_left _) fun m k t _ ↦ ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, gaussianBumpTerm_def]
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ Real.exp (-(s - (2 : ℝ) ^ (k + 1)) ^ 2)) := by
      fun_prop
    rw [iteratedDeriv_const_mul (n := m) (c := (2 : ℝ) ^ (-3 * ((k : ℝ) + 1))) (x := t)
        (hsm.contDiffAt.of_le (mod_cast le_top)),
      Real.norm_eq_abs, abs_mul, gaussianBumpTerm_coeff_eq,
      abs_of_pos (by positivity : 0 < (1 / 8 : ℝ) ^ (k + 1)),
      iteratedDeriv_comp_sub_const (n := m) (f := fun s : ℝ ↦ Real.exp (-s ^ 2))
        (s := (2 : ℝ) ^ (k + 1)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC m (t - (2 : ℝ) ^ (k + 1))) (by positivity)
  exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ Real.exp (-t ^ 2))).add hsum

/-- `gaussianSecondDeriv` is integrable on `ℝ`. -/
theorem integrable_gaussianSecondDeriv : Integrable gaussianSecondDeriv := by
  refine ⟨contDiff_gaussianSecondDeriv.continuous.aestronglyMeasurable, ?_⟩
  have hterm : ∀ k : ℕ, (∫⁻ t : ℝ, ‖gaussianBumpTerm k t‖ₑ ∂volume) =
      ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1) * √Real.pi) := fun k ↦ by
    have hmp := measurePreserving_sub_right (volume : Measure ℝ) ((2 : ℝ) ^ (k + 1))
    have hcomp : ∫⁻ t : ℝ, ‖Real.exp (-(t - (2 : ℝ) ^ (k + 1)) ^ 2)‖ₑ ∂volume =
        ENNReal.ofReal (√Real.pi) := by
      have h1 : (∫⁻ t : ℝ, ‖Real.exp (-(t - (2 : ℝ) ^ (k + 1)) ^ 2)‖ₑ ∂volume) =
          ∫⁻ u : ℝ, ‖Real.exp (-u ^ 2)‖ₑ ∂volume :=
        hmp.lintegral_comp_emb (Homeomorph.subRight ((2 : ℝ) ^ (k + 1))).measurableEmbedding
          (fun u : ℝ ↦ ‖Real.exp (-u ^ 2)‖ₑ)
      rw [h1, ← ofReal_integral_norm_eq_lintegral_eNorm
        ((integrable_exp_neg_mul_sq zero_lt_one).congr (Eventually.of_forall fun u ↦ by simp))]
      simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simpa using congrArg ENNReal.ofReal (integral_gaussian (1 : ℝ))
    have hrew : (fun t : ℝ ↦ ‖gaussianBumpTerm k t‖ₑ) = fun t ↦
        ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 1)) * ‖Real.exp (-(t - (2 : ℝ) ^ (k + 1)) ^ 2)‖ₑ := by
      ext t; simp only [gaussianBumpTerm_apply, gaussianBumpTerm_coeff_eq]
      rw [Real.eNorm_eq_ofReal (by positivity), Real.eNorm_eq_ofReal (Real.exp_pos _).le,
        ENNReal.ofReal_mul (by positivity)]
    rw [hrew, lintegral_const_mul _ (Continuous.measurable (by fun_prop)), hcomp,
      ← ENNReal.ofReal_mul (by positivity)]
  have hbase_int : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have hfun : (fun t : ℝ ↦ ‖gaussianSecondDeriv t‖ₑ) =
      fun t ↦ ‖Real.exp (-t ^ 2)‖ₑ + ∑' k : ℕ, ‖gaussianBumpTerm k t‖ₑ := by
    ext t
    rw [Real.eNorm_eq_ofReal (gaussianSecondDeriv_pos t).le, gaussianSecondDeriv_apply,
      ENNReal.ofReal_add (Real.exp_pos _).le (tsum_nonneg fun k ↦ (gaussianBumpTerm_pos k t).le),
      Real.eNorm_eq_ofReal (Real.exp_pos _).le, ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ (gaussianBumpTerm_pos k t).le) (summable_gaussianBumpTerm t)]
    congr 1; exact tsum_congr fun k ↦ (Real.eNorm_eq_ofReal (gaussianBumpTerm_pos k t).le).symm
  change (∫⁻ t : ℝ, ‖gaussianSecondDeriv t‖ₑ ∂volume) < ⊤
  rw [hfun, lintegral_add_left' (Continuous.measurable (by fun_prop)).aemeasurable,
    lintegral_tsum fun k ↦ (Continuous.measurable
      (by rw [gaussianBumpTerm_def]; fun_prop)).aemeasurable]
  simp_rw [hterm]
  refine ENNReal.add_lt_top.mpr ⟨hbase_int.hasFiniteIntegral, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
    (summable_geom_one_eighth_succ.mul_right _)]
  exact ENNReal.ofReal_lt_top

/-- First derivative `∫ s in 0..t, gaussianSecondDeriv s` of the Gaussian-bump activation. -/
def gaussianDeriv (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, gaussianSecondDeriv s
theorem gaussianDeriv_def : gaussianDeriv = fun t ↦ ∫ s in (0 : ℝ)..t, gaussianSecondDeriv s := rfl
lemma gaussianDeriv_apply (t : ℝ) :
    gaussianDeriv t = ∫ s in (0 : ℝ)..t, gaussianSecondDeriv s := rfl

/-- `gaussianDeriv` has derivative `gaussianSecondDeriv t` at every `t : ℝ`. -/
theorem hasDerivAt_gaussianDeriv (t : ℝ) : HasDerivAt gaussianDeriv (gaussianSecondDeriv t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_gaussianSecondDeriv.continuous.intervalIntegrable 0 t)
    (contDiff_gaussianSecondDeriv.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_gaussianSecondDeriv.continuous.continuousAt

@[simp, grind =] theorem deriv_gaussianDeriv (t : ℝ) :
    deriv gaussianDeriv t = gaussianSecondDeriv t := (hasDerivAt_gaussianDeriv t).deriv

/-- `gaussianDeriv` is `C^∞` on `ℝ`. -/
theorem contDiff_gaussianDeriv : ContDiff ℝ (⊤ : ℕ∞) gaussianDeriv :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_gaussianDeriv t).differentiableAt, by
    simpa [show deriv gaussianDeriv = gaussianSecondDeriv from funext deriv_gaussianDeriv] using
      contDiff_gaussianSecondDeriv⟩

/-- Strictly convex `C^∞` Gaussian-bump activation `∫ s in 0..t, gaussianDeriv s`. -/
def gaussianBump (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, gaussianDeriv s
theorem gaussianBump_def : gaussianBump = fun t ↦ ∫ s in (0 : ℝ)..t, gaussianDeriv s := rfl
lemma gaussianBump_apply (t : ℝ) : gaussianBump t = ∫ s in (0 : ℝ)..t, gaussianDeriv s := rfl

/-- `gaussianBump` has derivative `gaussianDeriv t` at every `t : ℝ`. -/
theorem hasDerivAt_gaussianBump (t : ℝ) : HasDerivAt gaussianBump (gaussianDeriv t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_gaussianDeriv.continuous.intervalIntegrable 0 t)
    (contDiff_gaussianDeriv.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_gaussianDeriv.continuous.continuousAt

@[simp, grind =] theorem deriv_gaussianBump (t : ℝ) : deriv gaussianBump t = gaussianDeriv t :=
  (hasDerivAt_gaussianBump t).deriv

@[simp, grind =] theorem secondDeriv_gaussianBump (t : ℝ) :
    deriv (deriv gaussianBump) t = gaussianSecondDeriv t := by
  rw [show deriv gaussianBump = gaussianDeriv from funext deriv_gaussianBump]
  exact deriv_gaussianDeriv t

/-- The second derivative of `gaussianBump` is strictly positive everywhere on `ℝ`. -/
theorem secondDeriv_gaussianBump_pos (t : ℝ) : 0 < deriv (deriv gaussianBump) t := by
  rw [secondDeriv_gaussianBump]; exact gaussianSecondDeriv_pos t

/-- `gaussianBump` is `C^∞` on `ℝ`. -/
theorem contDiff_gaussianBump : ContDiff ℝ (⊤ : ℕ∞) gaussianBump :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_gaussianBump t).differentiableAt, by
    simpa [show deriv gaussianBump = gaussianDeriv from funext deriv_gaussianBump] using
      contDiff_gaussianDeriv⟩

private lemma weighted_gaussianBumpTerm_sum_le (t : ℝ) :
    ∑' k : ℕ, |t| ^ 3 * gaussianBumpTerm k t ≤ 16 := by
  let c : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1)
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by dsimp [c]; positivity
  have hterm_sum : Summable (fun k : ℕ ↦ |t| ^ 3 * gaussianBumpTerm k t) :=
    (summable_gaussianBumpTerm t).mul_left _
  have htail_ex : ∃ k : ℕ, |t| ≤ c k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |t| (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))⟩
  classical
  let k₀ : ℕ := Nat.find htail_ex
  have hk₀_le : |t| ≤ c k₀ := Nat.find_spec htail_ex
  let b1 : ℕ → ℝ := fun k ↦ if c k ≤ |t| / 2 then 48 * (1 / 8 : ℝ) ^ (k + 1) else 0
  let b2 : ℕ → ℝ := fun k ↦ if |t| / 2 < c k ∧ c k < |t| then 8 else 0
  let b3 : ℕ → ℝ := fun k ↦ if k₀ ≤ k then (1 / 8 : ℝ) ^ (k - k₀) else 0
  have hb1_sum : Summable b1 := .of_nonneg_of_le (fun k ↦ by dsimp [b1]; split_ifs <;> positivity)
    (fun k ↦ by dsimp [b1]; split_ifs <;> [exact le_rfl; positivity])
    (summable_geom_one_eighth_succ.mul_left 48)
  have hb2_sub : ∀ j k : ℕ, (|t| / 2 < c j ∧ c j < |t|) → (|t| / 2 < c k ∧ c k < |t|) →
      j = k := by
    intro j k hj hk; by_contra hne; rcases lt_or_gt_of_ne hne with hjk | hkj
    · have : 2 * c j ≤ c k := by
        dsimp [c]; rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [hj.1, hk.2]
    · have : 2 * c k ≤ c j := by
        dsimp [c]; rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [hk.1, hj.2]
  have hb2_sum : Summable b2 := by
    by_cases h : ∃ k : ℕ, |t| / 2 < c k ∧ c k < |t|
    · obtain ⟨k₁, hk₁⟩ := h
      have hite : b2 = fun j ↦ if j = k₁ then 8 else 0 := funext fun j ↦ by
        dsimp [b2]; split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hb2_sub j k₁ h1 hk₁) h2
        · subst h2; exact absurd hk₁ h1
        · rfl
      rw [hite]; exact (hasSum_ite_eq k₁ (8 : ℝ)).summable
    · have h0 : b2 = 0 := funext fun k ↦ by
        dsimp [b2]; split_ifs with hk
        · exact absurd ⟨k, hk⟩ h
        · rfl
      rw [h0]; exact summable_zero
  have hb3_sum : Summable b3 := by
    rw [← summable_nat_add_iff k₀]
    exact (summable_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).congr
      fun m ↦ by simp [b3]
  have hpt : ∀ k : ℕ, |t| ^ 3 * gaussianBumpTerm k t ≤ b1 k + b2 k + b3 k := fun k ↦ by
    have h1_nn : 0 ≤ b1 k := by dsimp [b1]; split_ifs <;> positivity
    have h2_nn : 0 ≤ b2 k := by dsimp [b2]; split_ifs <;> positivity
    have h3_nn : 0 ≤ b3 k := by dsimp [b3]; split_ifs <;> positivity
    by_cases hle1 : c k ≤ |t| / 2
    · have hb1 : |t| ^ 3 * gaussianBumpTerm k t ≤ b1 k := by
        simp only [b1, hle1, ↓reduceIte, gaussianBumpTerm_apply, gaussianBumpTerm_coeff_eq]
        have hdist : |t| / 2 ≤ |t - c k| := by
          have := abs_sub_abs_le_abs_sub t (c k); rw [abs_of_pos (hc_pos k)] at this; linarith
        have hexp : Real.exp (-(t - c k) ^ 2) ≤ Real.exp (-(|t| / 2) ^ 2) :=
          Real.exp_le_exp.mpr (neg_le_neg (by
            simpa [sq_abs] using pow_le_pow_left₀ (by positivity) hdist 2))
        have hpoly6 : (|t| / 2) ^ 3 * Real.exp (-(|t| / 2) ^ 2) ≤ 6 := by
          simpa [Nat.factorial, abs_of_nonneg (by positivity : 0 ≤ |t| / 2)] using
            abs_pow_mul_exp_neg_sq_le 3 (|t| / 2)
        have hmul : |t| ^ 3 * ((1 / 8 : ℝ) ^ (k + 1) * Real.exp (-(t - c k) ^ 2)) ≤
            8 * ((|t| / 2) ^ 3 * Real.exp (-(|t| / 2) ^ 2)) * (1 / 8 : ℝ) ^ (k + 1) := by
          calc |t| ^ 3 * ((1 / 8 : ℝ) ^ (k + 1) * Real.exp (-(t - c k) ^ 2))
              ≤ |t| ^ 3 * ((1 / 8 : ℝ) ^ (k + 1) * Real.exp (-(|t| / 2) ^ 2)) := by gcongr
            _ = 8 * ((|t| / 2) ^ 3 * Real.exp (-(|t| / 2) ^ 2)) * (1 / 8 : ℝ) ^ (k + 1) := by ring
        exact hmul.trans (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 8) (k + 1)])
      linarith
    · by_cases hlt2 : c k < |t|
      · have hmid : |t| / 2 < c k ∧ c k < |t| := ⟨lt_of_not_ge hle1, hlt2⟩
        have hb2 : |t| ^ 3 * gaussianBumpTerm k t ≤ b2 k := by
          simp only [b2, hmid, and_self, ↓reduceIte, gaussianBumpTerm_apply,
            gaussianBumpTerm_coeff_eq]
          have hpow : |t| ^ 3 ≤ 8 * (c k) ^ 3 := by
            have := pow_le_pow_left₀ (abs_nonneg t) (by linarith [hmid.1] : |t| ≤ 2 * c k) 3
            linarith
          have hc_cube : (c k) ^ 3 * (1 / 8 : ℝ) ^ (k + 1) = 1 := by
            dsimp [c]; rw [← pow_mul, mul_comm (k + 1) 3, pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num,
              ← mul_pow]; norm_num
          calc |t| ^ 3 * ((1 / 8 : ℝ) ^ (k + 1) * Real.exp (-(t - c k) ^ 2))
              ≤ |t| ^ 3 * ((1 / 8 : ℝ) ^ (k + 1) * 1) := by
                gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
            _ ≤ (8 * (c k) ^ 3) * (1 / 8 : ℝ) ^ (k + 1) := by gcongr; rw [mul_one]
            _ = 8 := by rw [mul_assoc, hc_cube, mul_one]
        linarith
      · have hk_ge : k₀ ≤ k := by
          by_contra hlt_k; exact hlt2 (not_le.mp (Nat.find_min htail_ex (not_le.mp hlt_k)))
        have hb3 : |t| ^ 3 * gaussianBumpTerm k t ≤ b3 k := by
          simp only [b3, hk_ge, ↓reduceIte, gaussianBumpTerm_apply, gaussianBumpTerm_coeff_eq]
          have hpow : |t| ^ 3 ≤ (c k₀) ^ 3 := pow_le_pow_left₀ (abs_nonneg t) hk₀_le 3
          have hc_cube : (c k₀) ^ 3 * (1 / 8 : ℝ) ^ (k + 1) = (1 / 8 : ℝ) ^ (k - k₀) := by
            have h1 : (c k₀) ^ 3 = (8 : ℝ) ^ (k₀ + 1) := by
              dsimp [c]; rw [← pow_mul, mul_comm (k₀ + 1) 3, pow_mul]; norm_num
            calc (c k₀) ^ 3 * (1 / 8 : ℝ) ^ (k + 1)
                = (8 : ℝ) ^ (k₀ + 1) * ((1 / 8 : ℝ) ^ (k₀ + 1) * (1 / 8 : ℝ) ^ (k - k₀)) := by
                  rw [h1, ← pow_add, show k₀ + 1 + (k - k₀) = k + 1 by omega]
              _ = ((8 : ℝ) * (1 / 8)) ^ (k₀ + 1) * (1 / 8 : ℝ) ^ (k - k₀) := by
                  rw [← mul_assoc, ← mul_pow]
              _ = (1 / 8 : ℝ) ^ (k - k₀) := by norm_num
          calc |t| ^ 3 * ((1 / 8 : ℝ) ^ (k + 1) * Real.exp (-(t - c k) ^ 2))
              ≤ (c k₀) ^ 3 * ((1 / 8 : ℝ) ^ (k + 1) * 1) := by
                gcongr; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
            _ = (1 / 8 : ℝ) ^ (k - k₀) := by rw [mul_one, hc_cube]
        linarith
  have hsum1 : ∑' k : ℕ, b1 k ≤ 48 / 7 := by
    refine (hb1_sum.tsum_le_tsum (fun k ↦ by dsimp [b1]; split_ifs <;> [exact le_rfl; positivity])
      (summable_geom_one_eighth_succ.mul_left 48)).trans_eq ?_
    rw [tsum_mul_left, tsum_geom_one_eighth_succ]; ring
  have hsum2 : ∑' k : ℕ, b2 k ≤ 8 := by
    by_cases h : ∃ k : ℕ, |t| / 2 < c k ∧ c k < |t|
    · obtain ⟨k₁, hk₁⟩ := h
      have hite : b2 = fun j ↦ if j = k₁ then 8 else 0 := funext fun j ↦ by
        dsimp [b2]; split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hb2_sub j k₁ h1 hk₁) h2
        · subst h2; exact absurd hk₁ h1
        · rfl
      rw [hite, tsum_ite_eq]
    · have h0 : b2 = 0 := funext fun k ↦ by
        dsimp [b2]; split_ifs with hk
        · exact absurd ⟨k, hk⟩ h
        · rfl
      simp [h0]
  have hsum3 : ∑' k : ℕ, b3 k = 8 / 7 := by
    have hsplit := (hb3_sum.sum_add_tsum_nat_add k₀).symm
    have hzero : ∑ k ∈ Finset.range k₀, b3 k = 0 := Finset.sum_eq_zero fun k hk ↦ by
      simp [b3, not_le.mpr (Finset.mem_range.mp hk)]
    have htail : ∑' m : ℕ, b3 (m + k₀) = ∑' m : ℕ, (1 / 8 : ℝ) ^ m :=
      tsum_congr fun m ↦ by simp [b3]
    rw [hsplit, hzero, zero_add, htail, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have htot := hterm_sum.tsum_le_tsum hpt ((hb1_sum.add hb2_sum).add hb3_sum)
  have hadd1 := (hb1_sum.add hb2_sum).tsum_add hb3_sum
  have hadd2 := hb1_sum.tsum_add hb2_sum
  linarith

/-- `gaussianBump` belongs to the asymptotic activation class `InAsymptoticClass 1`. -/
theorem inAsymptoticClass_gaussianBump : InAsymptoticClass 1 gaussianBump where
  diff_one t := (hasDerivAt_gaussianBump t).differentiableAt
  diff_two t := by
    rw [show deriv gaussianBump = gaussianDeriv from funext deriv_gaussianBump]
    exact (hasDerivAt_gaussianDeriv t).differentiableAt
  bdd_secondDeriv := ⟨8 / 7, by
    rintro _ ⟨t, rfl⟩; dsimp only
    rw [secondDeriv_gaussianBump, abs_of_pos (gaussianSecondDeriv_pos t)]
    exact gaussianSecondDeriv_le t⟩
  bdd_weighted_secondDeriv := ⟨22, by
    rintro _ ⟨t, rfl⟩; dsimp only
    rw [secondDeriv_gaussianBump, abs_of_pos (gaussianSecondDeriv_pos t),
      show (2 + 1 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, gaussianSecondDeriv_apply,
      mul_add, ← tsum_mul_left]
    have h0 : |t| ^ 3 * Real.exp (-t ^ 2) ≤ 6 := by
      simpa [Nat.factorial] using abs_pow_mul_exp_neg_sq_le 3 t
    linarith [weighted_gaussianBumpTerm_sum_le t]⟩
  analytic_at_zeros t ht := False.elim ((secondDeriv_gaussianBump_pos t).ne' ht)

/-- Compatible partition `P(gaussianBump)`: `Z = {-∞, +∞}`, `z = 2`, `κ = 1`. -/
def compatiblePartition_gaussianBump : CompatiblePartition gaussianBump where
  numInterior := 0
  nodes := ![⊥, ⊤]
  strictMono_nodes := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bot_lt_top]
  nodes_zero := rfl
  nodes_last := rfl
  range_nodes := by
    have hzero : zeroSecondDerivSet gaussianBump = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x (hx : deriv (deriv gaussianBump) x = 0) ↦
        (secondDeriv_gaussianBump_pos x).ne' hx
    have hfront : zeroFrontier gaussianBump = ∅ := by
      change frontier (zeroSecondDerivSet gaussianBump) = ∅; rw [hzero, frontier_empty]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact bot_mem_extZeroSet _; exact top_mem_extZeroSet _]
    · intro z hz; cases z using EReal.rec with
      | bot => exact ⟨0, rfl⟩
      | top => exact ⟨1, rfl⟩
      | coe x =>
        have hx := (coe_mem_extZeroSet_iff gaussianBump x).mp hz
        rw [hfront] at hx; exact False.elim (Set.notMem_empty x hx)

/-- `compatiblePartition_gaussianBump` has exactly one nonlinear subinterval (`κ = 1`). -/
theorem nonLinearCount_compatiblePartition_gaussianBump :
    compatiblePartition_gaussianBump.nonLinearCount = 1 :=
  CompatiblePartition.nonLinearCount_eq_numIntervals _ fun i h ↦ by
    have hx : (0 : ℝ) ∈ compatiblePartition_gaussianBump.interval i := by
      fin_cases i; exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
    exact (secondDeriv_gaussianBump_pos 0).ne' (h 0 hx)

/-- `compatiblePartition_gaussianBump` has `z = 2` extended zero-frontier nodes (`{-∞, +∞}`). -/
theorem z_compatiblePartition_gaussianBump : compatiblePartition_gaussianBump.z = 2 := rfl

end GaussianBumpActivation

/-! ### Global Lemma 2 Counterexample on Unbounded Intervals -/

section GlobalLemmaTwoCounterexample

private lemma integral_gaussianSecondDeriv_near_pow (j : ℕ) :
    2 * (2 : ℝ) ^ (-3 * ((j : ℝ) + 1)) * Real.exp (-1) ≤
      ∫ s in ((2 : ℝ) ^ (j + 1) - 1)..((2 : ℝ) ^ (j + 1) + 1), gaussianSecondDeriv s := by
  let c : ℝ := (2 : ℝ) ^ (j + 1)
  change 2 * (2 : ℝ) ^ (-3 * ((j : ℝ) + 1)) * Real.exp (-1) ≤
    ∫ s in (c - 1)..(c + 1), gaussianSecondDeriv s
  have hpt : ∀ s ∈ Set.Icc (c - 1) (c + 1),
      (2 : ℝ) ^ (-3 * ((j : ℝ) + 1)) * Real.exp (-1) ≤ gaussianSecondDeriv s := fun s hs ↦ by
    obtain ⟨hs1, hs2⟩ := hs
    have habs : |s - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (s - c) ^ 2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (s - c)) habs 2
    have hterm_le : (2 : ℝ) ^ (-3 * ((j : ℝ) + 1)) * Real.exp (-1) ≤ gaussianBumpTerm j s := by
      rw [gaussianBumpTerm_apply]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have htsum_ge : gaussianBumpTerm j s ≤ ∑' m : ℕ, gaussianBumpTerm m s :=
      (summable_gaussianBumpTerm s).le_tsum j fun m _ ↦ (gaussianBumpTerm_pos m s).le
    rw [gaussianSecondDeriv_apply]; linarith [Real.exp_pos (-s ^ 2)]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : c - 1 ≤ c + 1)
    intervalIntegrable_const (contDiff_gaussianSecondDeriv.continuous.intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, show (c + 1) - (c - 1) = 2 by ring,
    ← mul_assoc] at hmono
  exact hmono

private lemma extTangent_le_and_slope_left {x : EReal} {a : ℝ} (hxa : x ≤ (a : EReal)) :
    extTangent gaussianBump x a ≤ gaussianBump a ∧ extSlope gaussianBump x ≤ gaussianDeriv a := by
  have hpos : ∀ t ∈ erealIoo ⊥ ⊤, 0 < deriv (deriv gaussianBump) t := fun t _ ↦
    secondDeriv_gaussianBump_pos t
  have hmax := twoTangentApprox_eq_max_of_pos zero_lt_one inAsymptoticClass_gaussianBump hpos
    bot_le (hxa.trans_lt (EReal.coe_lt_top a)) le_top a
  refine ⟨(le_max_left _ _).trans (hmax.symm ▸ twoTangentApprox_le_self_of_pos zero_lt_one
    inAsymptoticClass_gaussianBump hpos bot_le le_top ⟨hxa, (EReal.coe_lt_top a).le⟩), ?_⟩
  rcases eq_or_lt_of_le hxa with rfl | hlt
  · simp [extSlope_coe]
  · exact (extSlope_lt_extSlope_of_pos zero_lt_one inAsymptoticClass_gaussianBump hpos bot_le hlt
      le_top).le.trans_eq (by simp [extSlope_coe])

private lemma extTangent_le_and_slope_right {y : EReal} {d : ℝ} (hdy : (d : EReal) ≤ y) :
    extTangent gaussianBump y d ≤ gaussianBump d ∧ gaussianDeriv d ≤ extSlope gaussianBump y := by
  have hpos : ∀ t ∈ erealIoo ⊥ ⊤, 0 < deriv (deriv gaussianBump) t := fun t _ ↦
    secondDeriv_gaussianBump_pos t
  have hmax := twoTangentApprox_eq_max_of_pos zero_lt_one inAsymptoticClass_gaussianBump hpos
    bot_le ((EReal.bot_lt_coe d).trans_le hdy) le_top d
  refine ⟨(le_max_right _ _).trans (hmax.symm ▸ twoTangentApprox_le_self_of_pos zero_lt_one
    inAsymptoticClass_gaussianBump hpos bot_le le_top ⟨(EReal.bot_lt_coe d).le, hdy⟩), ?_⟩
  rcases eq_or_lt_of_le hdy with rfl | hlt
  · simp [extSlope_coe]
  · exact (by simp [extSlope_coe] : gaussianDeriv d = extSlope gaussianBump (d : EReal)).trans_le
      (extSlope_lt_extSlope_of_pos zero_lt_one inAsymptoticClass_gaussianBump hpos bot_le hlt
        le_top).le

private lemma gaussianBump_sub_extTangent_left_ge {x : EReal} {a₀ b₀ t M : ℝ}
    (hx : x ≤ (a₀ : EReal)) (hab : a₀ ≤ b₀) (hbt : b₀ ≤ t)
    (hdiff : M ≤ gaussianDeriv b₀ - gaussianDeriv a₀) :
    (t - b₀) * M ≤ |gaussianBump t - extTangent gaussianBump x t| := by
  obtain ⟨htan, hsl⟩ := extTangent_le_and_slope_left hx
  have hmono : StrictMono gaussianDeriv := strictMono_of_deriv_pos fun s ↦ by
    rw [deriv_gaussianDeriv]; exact gaussianSecondDeriv_pos s
  let g : ℝ → ℝ := fun u ↦ gaussianBump u - extTangent gaussianBump x u
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (gaussianDeriv s - extSlope gaussianBump x) s := fun s ↦
    (hasDerivAt_gaussianBump s).fun_sub (hasDerivAt_extTangent gaussianBump x s)
  have hint : ∀ u v : ℝ,
      IntervalIntegrable (fun s ↦ gaussianDeriv s - extSlope gaussianBump x) volume u v :=
    fun u v ↦ (contDiff_gaussianDeriv.continuous.sub continuous_const).intervalIntegrable u v
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) (hint a₀ b₀)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) (hint b₀ t)
  have hnn1 : 0 ≤ ∫ s in a₀..b₀, (gaussianDeriv s - extSlope gaussianBump x) :=
    intervalIntegral.integral_nonneg hab fun s hs ↦
      sub_nonneg.mpr (hsl.trans (hmono.monotone hs.1))
  have hnn2 : 0 ≤ ∫ s in b₀..t, (gaussianDeriv s - extSlope gaussianBump x) :=
    intervalIntegral.integral_nonneg hbt fun s hs ↦
      sub_nonneg.mpr (hsl.trans (hmono.monotone (hab.trans hs.1)))
  have hlow2 : (t - b₀) * M ≤ ∫ s in b₀..t, (gaussianDeriv s - extSlope gaussianBump x) := by
    have hc := intervalIntegral.integral_mono_on (f := fun _ ↦ M) hbt intervalIntegrable_const
      (hint b₀ t) fun s hs ↦ by
        have h1 := sub_le_sub (hmono.monotone hs.1) hsl; linarith
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hc
  have hnonneg : 0 ≤ gaussianBump t - extTangent gaussianBump x t := by
    dsimp [g] at hftc1 hftc2; linarith
  rw [abs_of_nonneg hnonneg]; dsimp [g] at hftc1 hftc2; linarith

private lemma gaussianBump_sub_extTangent_right_ge {y : EReal} {t c₀ d₀ M : ℝ}
    (hy : (d₀ : EReal) ≤ y) (htc : t ≤ c₀) (hcd : c₀ ≤ d₀)
    (hdiff : M ≤ gaussianDeriv d₀ - gaussianDeriv c₀) :
    (c₀ - t) * M ≤ |gaussianBump t - extTangent gaussianBump y t| := by
  obtain ⟨htan, hsl⟩ := extTangent_le_and_slope_right hy
  have hmono : StrictMono gaussianDeriv := strictMono_of_deriv_pos fun s ↦ by
    rw [deriv_gaussianDeriv]; exact gaussianSecondDeriv_pos s
  let g : ℝ → ℝ := fun u ↦ extTangent gaussianBump y u - gaussianBump u
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (extSlope gaussianBump y - gaussianDeriv s) s := fun s ↦
    (hasDerivAt_extTangent gaussianBump y s).fun_sub (hasDerivAt_gaussianBump s)
  have hint : ∀ u v : ℝ,
      IntervalIntegrable (fun s ↦ extSlope gaussianBump y - gaussianDeriv s) volume u v :=
    fun u v ↦ (continuous_const.sub contDiff_gaussianDeriv.continuous).intervalIntegrable u v
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) (hint t c₀)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) (hint c₀ d₀)
  have hnn1 : 0 ≤ ∫ s in t..c₀, (extSlope gaussianBump y - gaussianDeriv s) :=
    intervalIntegral.integral_nonneg htc fun s hs ↦
      sub_nonneg.mpr ((hmono.monotone (hs.2.trans hcd)).trans hsl)
  have hnn2 : 0 ≤ ∫ s in c₀..d₀, (extSlope gaussianBump y - gaussianDeriv s) :=
    intervalIntegral.integral_nonneg hcd fun s hs ↦
      sub_nonneg.mpr ((hmono.monotone hs.2).trans hsl)
  have hlow1 : (c₀ - t) * M ≤ ∫ s in t..c₀, (extSlope gaussianBump y - gaussianDeriv s) := by
    have hc := intervalIntegral.integral_mono_on (f := fun _ ↦ M) htc intervalIntegrable_const
      (hint t c₀) fun s hs ↦ by
        have h1 := sub_le_sub hsl (hmono.monotone hs.2); linarith
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hc
  have hnonneg : 0 ≤ gaussianBump t - extTangent gaussianBump y t := by
    dsimp [g] at hftc1 hftc2; linarith
  rw [abs_of_nonneg hnonneg]; dsimp [g] at hftc1 hftc2; linarith

private lemma gaussianBump_sub_twoTangentApprox_ge_subinterval {k : ℕ} (hk : 3 ≤ k)
    {x y : EReal} (hx : x ≤ (((2 : ℝ) ^ k - 1 : ℝ) : EReal))
    (hy : (((2 : ℝ) ^ (k + 1) + 1 : ℝ) : EReal) ≤ y) :
    ∃ a b : ℝ, (2 : ℝ) ^ k - 1 < a ∧ a < b ∧ b < (2 : ℝ) ^ (k + 1) + 1 ∧
      b - a = (2 : ℝ) ^ k / 8 ∧ Set.Ioo a b ⊆ erealIoo x y ∧
      ∀ t ∈ Set.Ioo a b,
        (Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ)) ≤
          |gaussianBump t - twoTangentApprox gaussianBump x y t| := by
  let P : ℝ := (2 : ℝ) ^ k
  have hP8 : 8 ≤ P := by
    dsimp [P]; exact (show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hk
  have h2k_sq : P * (2 : ℝ) ^ (-3 * (k : ℝ)) = (2 : ℝ) ^ (-2 * (k : ℝ)) := by
    dsimp [P]; rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num)]; congr 1; ring
  by_cases htc : (3 / 2 : ℝ) * P ≤ tangentCross gaussianBump x y
  · refine ⟨(11 / 8 : ℝ) * P, (3 / 2 : ℝ) * P, by linarith, by linarith, by
      dsimp [P]; rw [pow_succ']; linarith, by ring, fun t ht ↦ ⟨hx.trans_lt
        (EReal.coe_lt_coe_iff.mpr (by linarith [ht.1])),
        (EReal.coe_lt_coe_iff.mpr (by dsimp [P] at ht ⊢; rw [pow_succ']; linarith [ht.2])).trans_le
          hy⟩, fun t ht ↦ ?_⟩
    rw [twoTangentApprox_of_le (ht.2.le.trans htc)]
    have hdiff : 2 * (2 : ℝ) ^ (-3 * (k : ℝ)) * Real.exp (-1) ≤
        gaussianDeriv (P + 1) - gaussianDeriv (P - 1) := by
      have h1 := integral_gaussianSecondDeriv_near_pow (k - 1)
      have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
      rw [Nat.sub_add_cancel (by omega), show (-3 * (((k - 1 : ℕ) : ℝ) + 1)) = -3 * k by rw [hk1]]
        at h1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_gaussianDeriv s)
        (contDiff_gaussianSecondDeriv.continuous.intervalIntegrable (P - 1) (P + 1))
      simpa [P] using h1.trans_eq hftc
    have hge := gaussianBump_sub_extTangent_left_ge hx (by linarith : P - 1 ≤ P + 1)
      (by linarith [ht.1] : P + 1 ≤ t) hdiff
    have hlen : P / 4 ≤ t - (P + 1) := by linarith [ht.1]
    calc (Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ))
        ≤ (P / 4) * (2 * (2 : ℝ) ^ (-3 * (k : ℝ)) * Real.exp (-1)) := by
          rw [show (P / 4) * (2 * (2 : ℝ) ^ (-3 * (k : ℝ)) * Real.exp (-1)) =
            (Real.exp (-1) / 2) * (P * (2 : ℝ) ^ (-3 * (k : ℝ))) by ring, h2k_sq]
          gcongr; norm_num
      _ ≤ (t - (P + 1)) * (2 * (2 : ℝ) ^ (-3 * (k : ℝ)) * Real.exp (-1)) := by gcongr
      _ ≤ |gaussianBump t - extTangent gaussianBump x t| := hge
  · have hlt_tc : tangentCross gaussianBump x y < (3 / 2 : ℝ) * P := not_le.mp htc
    refine ⟨(3 / 2 : ℝ) * P, (13 / 8 : ℝ) * P, by linarith, by linarith, by
      dsimp [P]; rw [pow_succ']; linarith, by ring, fun t ht ↦ ⟨hx.trans_lt
        (EReal.coe_lt_coe_iff.mpr (by linarith [ht.1])),
        (EReal.coe_lt_coe_iff.mpr (by dsimp [P] at ht ⊢; rw [pow_succ']; linarith [ht.2])).trans_le
          hy⟩, fun t ht ↦ ?_⟩
    rw [twoTangentApprox_of_gt (hlt_tc.trans ht.1)]
    let c₀ : ℝ := (2 : ℝ) ^ (k + 1) - 1
    let d₀ : ℝ := (2 : ℝ) ^ (k + 1) + 1
    have hdiff : (1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * (k : ℝ)) * Real.exp (-1) ≤
        gaussianDeriv d₀ - gaussianDeriv c₀ := by
      have h1 := integral_gaussianSecondDeriv_near_pow k
      have hk1 : (2 : ℝ) ^ (-3 * ((k : ℝ) + 1)) = (1 / 8 : ℝ) * (2 : ℝ) ^ (-3 * (k : ℝ)) := by
        rw [mul_add, mul_one, Real.rpow_add (by norm_num),
          show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by norm_num]
        ring
      rw [hk1] at h1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_gaussianDeriv s)
        (contDiff_gaussianSecondDeriv.continuous.intervalIntegrable c₀ d₀)
      linarith
    have hge := gaussianBump_sub_extTangent_right_ge hy
      (by dsimp [c₀, P]; rw [pow_succ']; linarith [ht.2] : t ≤ c₀)
      (by dsimp [c₀, d₀]; linarith) hdiff
    have hlen : P / 4 ≤ c₀ - t := by dsimp [c₀, P]; rw [pow_succ']; linarith [ht.2]
    calc (Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ))
        ≤ (P / 4) * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * (k : ℝ)) * Real.exp (-1)) := by
          rw [show (P / 4) * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * (k : ℝ)) * Real.exp (-1)) =
            (Real.exp (-1) / 16) * (P * (2 : ℝ) ^ (-3 * (k : ℝ))) by ring, h2k_sq]
          gcongr; norm_num
      _ ≤ (c₀ - t) * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-3 * (k : ℝ)) * Real.exp (-1)) := by gcongr
      _ ≤ |gaussianBump t - extTangent gaussianBump y t| := hge

private lemma ennreal_rpow_tsum_le {ι : Type*} (a : ι → ℝ≥0∞) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) : (∑' i, a i) ^ r ≤ ∑' i, a i ^ r := by
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, a i) ^ r ≤ ∑ i ∈ s, a i ^ r := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp [ENNReal.zero_rpow_of_pos hr0]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add le_rfl ih)
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_nonneg hr0.le]
  exact iSup_le fun s ↦ (hfin s).trans (sum_le_tsum s)

private lemma lintegral_exp_neg_sq_sub_Ioi_le {r c : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2)
    {k : ℕ} (hk : 3 ≤ k) (hc : c ≤ (2 : ℝ) ^ (k - 1)) :
    (∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖Real.exp (-(t - c) ^ 2)‖ₑ ^ r ∂volume) ≤
      ENNReal.ofReal ((64 / r ^ 2) * (2 : ℝ) ^ (-3 * r * (k : ℝ))) := by
  let a : ℝ := (2 : ℝ) ^ k - 1 - c
  have ha_ge : (2 : ℝ) ^ (k - 2) ≤ a := by
    have hk2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 2) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ k - 2)
    have h1 : (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) := by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    have h2 : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]
    dsimp [a]; linarith
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_ge
  have hpre : (fun t : ℝ ↦ t - c) ⁻¹' Set.Ioi a = Set.Ioi ((2 : ℝ) ^ k - 1) := by
    ext t; simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> dsimp [a] at * <;> linarith
  have hmp := (measurePreserving_sub_right (volume : Measure ℝ) c).restrict_preimage_emb
    (Homeomorph.subRight c).measurableEmbedding (Set.Ioi a)
  rw [hpre] at hmp
  have hshift : (∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖Real.exp (-(t - c) ^ 2)‖ₑ ^ r ∂volume) =
      ∫⁻ u in Set.Ioi a, ENNReal.ofReal (Real.exp (-r * u ^ 2)) ∂volume := by
    have h1 : (∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖Real.exp (-(t - c) ^ 2)‖ₑ ^ r ∂volume) =
        ∫⁻ u in Set.Ioi a, ‖Real.exp (-u ^ 2)‖ₑ ^ r ∂volume := by
      simpa using hmp.lintegral_comp_emb (Homeomorph.subRight c).measurableEmbedding
        (fun u : ℝ ↦ ‖Real.exp (-u ^ 2)‖ₑ ^ r)
    rw [h1]; refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← Real.exp_mul]; congr 2; ring
  have hmono : ∫⁻ u in Set.Ioi a, ENNReal.ofReal (Real.exp (-r * u ^ 2)) ∂volume ≤
      ∫⁻ u in Set.Ioi a, ENNReal.ofReal (Real.exp (-(r * a) * u)) ∂volume :=
    setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (by rw [neg_mul, neg_mul, neg_le_neg_iff, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [ha_pos, mem_Ioi.mp hu]) hr0.le))
  have hint_exp : (∫⁻ u in Set.Ioi a, ENNReal.ofReal (Real.exp (-(r * a) * u)) ∂volume) =
      ENNReal.ofReal (Real.exp (-r * a ^ 2) / (r * a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (a := -(r * a))
      (by nlinarith) a) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_exp_mul_Ioi (a := -(r * a)) (by nlinarith) a]
    congr 1; rw [show -(r * a) * a = -r * a ^ 2 by ring, neg_div_neg_eq]
  have hexp_bound : Real.exp (-r * a ^ 2) / (r * a) ≤
      (64 / r ^ 2) * (2 : ℝ) ^ (-3 * r * (k : ℝ)) := by
    have hexp_le : Real.exp (-r * a ^ 2) ≤ 1 / (r * a ^ 2) := by
      rw [show -r * a ^ 2 = -(r * a ^ 2) by ring, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (r * a ^ 2)])
    have hcub : (2 : ℝ) ^ (3 * k) / 64 ≤ a ^ 3 := by
      have h1 : (2 : ℝ) ^ k / 4 ≤ a := by
        have hpow : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]
        linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      rw [div_pow, show (4 : ℝ) ^ 3 = 64 by norm_num, ← pow_mul, mul_comm k 3] at h2; exact h2
    have hpow_le : (2 : ℝ) ^ (-3 * (k : ℝ)) ≤ (2 : ℝ) ^ (-3 * r * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    calc Real.exp (-r * a ^ 2) / (r * a)
        ≤ (1 / (r * a ^ 2)) / (r * a) := div_le_div_of_nonneg_right hexp_le (by positivity)
      _ = 1 / (r ^ 2 * a ^ 3) := by rw [div_div]; congr 1; ring
      _ ≤ 1 / (r ^ 2 * ((2 : ℝ) ^ (3 * k) / 64)) := by gcongr
      _ = (64 / r ^ 2) * (2 : ℝ) ^ (-3 * (k : ℝ)) := by
          rw [show -3 * (k : ℝ) = -((3 * k : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_neg (by norm_num), Real.rpow_natCast]; ring
      _ ≤ (64 / r ^ 2) * (2 : ℝ) ^ (-3 * r * (k : ℝ)) := by gcongr
  exact (hshift ▸ hmono).trans (hint_exp.trans_le (ENNReal.ofReal_le_ofReal hexp_bound))

private lemma tsum_geom_tail_le {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ < 1) (m₀ : ℕ) :
    ∑' m : ℕ, (if m₀ ≤ m then q₀ ^ (m + 1) else 0) ≤ q₀ ^ (m₀ + 1) / (1 - q₀) := by
  have hgeom_succ : Summable (fun m : ℕ ↦ q₀ ^ (m + 1)) :=
    (summable_geometric_of_lt_one hq0.le hq1).comp_injective Nat.succ_injective
  have hsum : Summable (fun m : ℕ ↦ if m₀ ≤ m then q₀ ^ (m + 1) else 0) :=
    .of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; positivity]) hgeom_succ
  have hsplit := (hsum.sum_add_tsum_nat_add m₀).symm
  have hzero : ∑ m ∈ Finset.range m₀, (if m₀ ≤ m then q₀ ^ (m + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (Finset.mem_range.mp hm) (not_lt.mpr h)
  have htail : ∑' j : ℕ, (if m₀ ≤ j + m₀ then q₀ ^ (j + m₀ + 1) else 0) =
      q₀ ^ (m₀ + 1) * ∑' j : ℕ, q₀ ^ j := by
    have hc : (fun j : ℕ ↦ if m₀ ≤ j + m₀ then q₀ ^ (j + m₀ + 1) else 0) =
        fun j : ℕ ↦ q₀ ^ (m₀ + 1) * q₀ ^ j := by
      ext j; rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left m₀ j) h,
        show j + m₀ + 1 = (m₀ + 1) + j by omega, pow_add]
    rw [hc, tsum_mul_left]
  rw [hsplit, hzero, zero_add, htail, tsum_geometric_of_lt_one hq0.le hq1, div_eq_mul_inv]

private lemma lintegral_gaussianBumpTerm_full_le {r : ℝ} (hr0 : 0 < r) (m : ℕ) :
    (∫⁻ t : ℝ, ‖Real.exp (-(t - (2 : ℝ) ^ (m + 1)) ^ 2)‖ₑ ^ r ∂volume) =
      ENNReal.ofReal (√(Real.pi / r)) := by
  have hmp := measurePreserving_sub_right (volume : Measure ℝ) ((2 : ℝ) ^ (m + 1))
  have h1 : (∫⁻ t : ℝ, ‖Real.exp (-(t - (2 : ℝ) ^ (m + 1)) ^ 2)‖ₑ ^ r ∂volume) =
      ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-r * u ^ 2)) ∂volume := by
    have hcomp := hmp.lintegral_comp_emb
      (Homeomorph.subRight ((2 : ℝ) ^ (m + 1))).measurableEmbedding
      (fun u : ℝ ↦ ‖Real.exp (-u ^ 2)‖ₑ ^ r)
    simpa [Real.eNorm_eq_ofReal (Real.exp_pos _).le,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm r] using hcomp
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hr0)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), integral_gaussian r]

private lemma lintegral_secondDeriv_gaussianBump_Ioi_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ k : ℕ, 3 ≤ k →
      (∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖deriv (deriv gaussianBump) t‖ₑ ^ r ∂volume) ≤
        ENNReal.ofReal (C' * (2 : ℝ) ^ (-3 * r * (k : ℝ))) := by
  let q₀ : ℝ := (2 : ℝ) ^ (-3 * r)
  have hq₀_pos : 0 < q₀ := by dsimp [q₀]; positivity
  have hq₀_lt : q₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom_succ : Summable (fun m : ℕ ↦ q₀ ^ (m + 1)) :=
    (summable_geometric_of_lt_one hq₀_pos.le hq₀_lt).comp_injective Nat.succ_injective
  have hgeom_eq : ∑' m : ℕ, q₀ ^ (m + 1) = q₀ / (1 - q₀) := by
    simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀_pos.le hq₀_lt]; ring
  let C' : ℝ := 64 / r ^ 2 + (64 / r ^ 2) * (q₀ / (1 - q₀)) + √(Real.pi / r) / (1 - q₀)
  refine ⟨C', by dsimp [C']; positivity, fun k hk ↦ ?_⟩
  have hpt : ∀ t : ℝ, ‖deriv (deriv gaussianBump) t‖ₑ ^ r ≤
      ‖Real.exp (-t ^ 2)‖ₑ ^ r + ∑' m : ℕ, ‖gaussianBumpTerm m t‖ₑ ^ r := fun t ↦ by
    rw [secondDeriv_gaussianBump, Real.eNorm_eq_ofReal (gaussianSecondDeriv_pos t).le,
      gaussianSecondDeriv_apply, ENNReal.ofReal_add (Real.exp_pos _).le
        (tsum_nonneg fun m ↦ (gaussianBumpTerm_pos m t).le),
      ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (gaussianBumpTerm_pos m t).le)
        (summable_gaussianBumpTerm t)]
    refine (ENNReal.rpow_add_le_add_rpow _ _ hr0.le (by linarith)).trans (add_le_add ?_ ?_)
    · rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    · refine (ennreal_rpow_tsum_le _ hr0 (by linarith)).trans (le_of_eq (tsum_congr fun m ↦ ?_))
      rw [Real.eNorm_eq_ofReal (gaussianBumpTerm_pos m t).le]
  have hint_le : (∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖deriv (deriv gaussianBump) t‖ₑ ^ r ∂volume) ≤
      (∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖Real.exp (-t ^ 2)‖ₑ ^ r ∂volume) +
        ∑' m : ℕ, ∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖gaussianBumpTerm m t‖ₑ ^ r ∂volume := by
    refine (lintegral_mono hpt).trans_eq ?_
    rw [lintegral_add_left'
        ((Continuous.measurable (by fun_prop)).eNorm.pow_const r).aemeasurable,
      lintegral_tsum fun m ↦ ((Continuous.measurable
        (by rw [gaussianBumpTerm_def]; fun_prop)).eNorm.pow_const r).aemeasurable]
  have hcoeff_pow : ∀ m : ℕ, ((2 : ℝ) ^ (-3 * ((m : ℝ) + 1))) ^ r = q₀ ^ (m + 1) := fun m ↦ by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_natCast q₀ (m + 1)]
    dsimp [q₀]; rw [← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hterm_eq : ∀ m : ℕ,
      (∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖gaussianBumpTerm m t‖ₑ ^ r ∂volume) =
        ENNReal.ofReal (q₀ ^ (m + 1)) *
          ∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1),
            ‖Real.exp (-(t - (2 : ℝ) ^ (m + 1)) ^ 2)‖ₑ ^ r ∂volume := fun m ↦ by
    have hfun : (fun t : ℝ ↦ ‖gaussianBumpTerm m t‖ₑ ^ r) = fun t ↦
        ENNReal.ofReal (q₀ ^ (m + 1)) * ‖Real.exp (-(t - (2 : ℝ) ^ (m + 1)) ^ 2)‖ₑ ^ r := by
      ext t
      rw [gaussianBumpTerm_apply, Real.eNorm_eq_ofReal (by positivity),
        Real.eNorm_eq_ofReal (Real.exp_pos _).le, ENNReal.ofReal_rpow_of_pos (by positivity),
        Real.mul_rpow (by positivity) (by positivity), hcoeff_pow m,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
    rw [hfun, lintegral_const_mul _ ((Continuous.measurable (by fun_prop)).eNorm.pow_const r)]
  let b1 : ℕ → ℝ := fun m ↦ q₀ ^ (m + 1) * ((64 / r ^ 2) * (2 : ℝ) ^ (-3 * r * (k : ℝ)))
  let b2 : ℕ → ℝ := fun m ↦ if k - 1 ≤ m then q₀ ^ (m + 1) * √(Real.pi / r) else 0
  have hb1_sum : Summable b1 := hgeom_succ.mul_right _
  have hb2_sum : Summable b2 := .of_nonneg_of_le (fun m ↦ by dsimp [b2]; split_ifs <;> positivity)
    (fun m ↦ by dsimp [b2]; split_ifs <;> [exact le_rfl; positivity]) (hgeom_succ.mul_right _)
  have hterm_b : ∀ m : ℕ,
      (∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖gaussianBumpTerm m t‖ₑ ^ r ∂volume) ≤
        ENNReal.ofReal (b1 m + b2 m) := fun m ↦ by
    rw [hterm_eq m]
    by_cases hm : m < k - 1
    · have hle := lintegral_exp_neg_sq_sub_Ioi_le hr0 hr1 hk
        (pow_le_pow_right₀ (by norm_num) (by omega) : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (k - 1))
      refine ((mul_le_mul_of_nonneg_left hle bot_le).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm).trans (ENNReal.ofReal_le_ofReal ?_)
      exact le_add_of_nonneg_right (by dsimp [b2]; split_ifs <;> positivity)
    · have hk1 : k - 1 ≤ m := not_lt.mp hm
      have hfull := (setLIntegral_le_lintegral (Set.Ioi ((2 : ℝ) ^ k - 1))
        (fun t : ℝ ↦ ‖Real.exp (-(t - (2 : ℝ) ^ (m + 1)) ^ 2)‖ₑ ^ r)).trans_eq
        (lintegral_gaussianBumpTerm_full_le hr0 m)
      refine ((mul_le_mul_of_nonneg_left hfull bot_le).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [b2, hk1, ↓reduceIte]; exact le_add_of_nonneg_left (by positivity)
  have hsum1 : ∑' m : ℕ, b1 m = (64 / r ^ 2) * (q₀ / (1 - q₀)) * (2 : ℝ) ^ (-3 * r * (k : ℝ)) := by
    dsimp [b1]; rw [tsum_mul_right, hgeom_eq]; ring
  have hsum2 : ∑' m : ℕ, b2 m ≤ (√(Real.pi / r) / (1 - q₀)) * (2 : ℝ) ^ (-3 * r * (k : ℝ)) := by
    have hpull : b2 = fun m ↦ (if k - 1 ≤ m then q₀ ^ (m + 1) else 0) * √(Real.pi / r) := by
      ext m; dsimp [b2]; split_ifs <;> ring
    rw [hpull, tsum_mul_right]
    have htail := tsum_geom_tail_le hq₀_pos hq₀_lt (k - 1)
    have hqk : q₀ ^ (k - 1 + 1) = (2 : ℝ) ^ (-3 * r * (k : ℝ)) := by
      rw [Nat.sub_add_cancel (by omega)]; dsimp [q₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hqk] at htail
    calc (∑' m : ℕ, if k - 1 ≤ m then q₀ ^ (m + 1) else 0) * √(Real.pi / r)
        ≤ ((2 : ℝ) ^ (-3 * r * (k : ℝ)) / (1 - q₀)) * √(Real.pi / r) := by gcongr
      _ = (√(Real.pi / r) / (1 - q₀)) * (2 : ℝ) ^ (-3 * r * (k : ℝ)) := by ring
  have hsum_enn : ∑' m : ℕ, ∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖gaussianBumpTerm m t‖ₑ ^ r ∂volume ≤
      ENNReal.ofReal (((64 / r ^ 2) * (q₀ / (1 - q₀)) + √(Real.pi / r) / (1 - q₀)) *
        (2 : ℝ) ^ (-3 * r * (k : ℝ))) := by
    refine (tsum_le_tsum hterm_b).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by dsimp [b1, b2]; split_ifs <;> positivity)
      (hb1_sum.add hb2_sum), hb1_sum.tsum_add hb2_sum]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hbase : (∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖Real.exp (-t ^ 2)‖ₑ ^ r ∂volume) ≤
      ENNReal.ofReal ((64 / r ^ 2) * (2 : ℝ) ^ (-3 * r * (k : ℝ))) := by
    simpa using lintegral_exp_neg_sq_sub_Ioi_le (c := 0) hr0 hr1 hk (by positivity)
  refine hint_le.trans ((add_le_add hbase hsum_enn).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; dsimp [C']; ring

private lemma eLpNorm_secondDeriv_gaussianBump_Ioi_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
      eLpNorm (deriv (deriv gaussianBump)) (ENNReal.ofReal r)
          (volume.restrict (Set.Ioi ((2 : ℝ) ^ k - 1))) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-3 * (k : ℝ))) := by
  obtain ⟨C', hC'pos, hC'⟩ := lintegral_secondDeriv_gaussianBump_Ioi_le hr0 hr1
  refine ⟨C' ^ (1 / r), Real.rpow_pos_of_pos hC'pos _, fun k hk ↦ ?_⟩
  have hm : AEStronglyMeasurable (deriv (deriv gaussianBump))
      (volume.restrict (Set.Ioi ((2 : ℝ) ^ k - 1))) :=
    (measurable_secondDeriv inAsymptoticClass_gaussianBump).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hr0.le]
  refine (ENNReal.rpow_le_rpow (hC' k hk) (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hC'pos.le (by positivity), ← Real.rpow_mul (by norm_num)]
  congr 2; field_simp [hr0.ne']

/-- Failure of uniform two-tangent `L^p` error bounds on the compatible dyadic intervals
`J_k = (2^k - 1, 2^{k+1} + 1)` for `gaussianBump` and every exponent `0 < p ≤ ∞`. -/
theorem lem_bound_counterexample {p : ℝ≥0∞} (hp : 0 < p) (A : ℝ) :
    ∃ k : ℕ, 3 ≤ k ∧
      let x : EReal := (((2 : ℝ) ^ k - 1 : ℝ) : EReal)
      let y : EReal := (((2 : ℝ) ^ (k + 1) + 1 : ℝ) : EReal)
      ENNReal.ofReal A *
        eLpNorm (deriv (deriv gaussianBump)) (tangentValExp p)
          (volume.restrict (erealIoo x y)) <
      eLpNorm (fun t ↦ gaussianBump t - twoTangentApprox gaussianBump x y t) p
        (volume.restrict (erealIoo x y)) := by
  let r : ℝ := (tangentValExp p).toReal
  have hr0 : 0 < r := tangentValExp_toReal_pos hp
  have hr1 : r ≤ 1 / 2 := by
    by_cases hptop : p = ⊤
    · simp [r, hptop]
    · have hq := ENNReal.toReal_pos hp.ne' hptop
      dsimp [r]; rw [tangentValExp_of_ne_top hptop, ENNReal.toReal_ofReal (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨C, hCpos, hC⟩ := eLpNorm_secondDeriv_gaussianBump_Ioi_le hr0 hr1
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (max A 1 * C * 32 * Real.exp 1)
    (by norm_num : (1 : ℝ) < 2)
  let k : ℕ := max 3 k₀
  have hk3 : 3 ≤ k := le_max_left 3 k₀
  have h2k_gt : max A 1 * C * 32 * Real.exp 1 < (2 : ℝ) ^ k :=
    hk₀.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_right 3 k₀))
  refine ⟨k, hk3, ?_⟩; dsimp only
  let x : EReal := (((2 : ℝ) ^ k - 1 : ℝ) : EReal)
  let y : EReal := (((2 : ℝ) ^ (k + 1) + 1 : ℝ) : EReal)
  have hub_der : ENNReal.ofReal A *
      eLpNorm (deriv (deriv gaussianBump)) (tangentValExp p) (volume.restrict (erealIoo x y)) ≤
      ENNReal.ofReal (max A 1 * C * (2 : ℝ) ^ (-3 * (k : ℝ))) := by
    rw [(ENNReal.ofReal_toReal (tangentValExp_ne_top p)).symm]
    have hm_le := (eLpNorm_mono_measure (deriv (deriv gaussianBump))
      (Measure.restrict_mono (fun t (ht : t ∈ erealIoo x y) ↦ EReal.coe_lt_coe_iff.mp ht.1)
        le_rfl)).trans (hC k hk3)
    exact (mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_left A 1)) hm_le bot_le bot_le).trans_eq
      (by rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ max A 1), mul_assoc])
  obtain ⟨a, b, _, hab, _, hlen, hsub_ab, hlow⟩ :=
    gaussianBump_sub_twoTangentApprox_ge_subinterval hk3 (le_rfl : x ≤ x) (le_rfl : y ≤ y)
  have hpow8 : (1 : ℝ) ≤ (2 : ℝ) ^ k / 8 := by
    have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk3]
  have hm_val : AEStronglyMeasurable
      (fun t ↦ gaussianBump t - twoTangentApprox gaussianBump x y t) volume :=
    ((inAsymptoticClass_gaussianBump).continuous.measurable.sub
      (measurable_twoTangentApprox _ _ _)).aestronglyMeasurable
  have hlow_lp : ENNReal.ofReal ((Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ))) ≤
      eLpNorm (fun t ↦ gaussianBump t - twoTangentApprox gaussianBump x y t) p
        (volume.restrict (erealIoo x y)) := by
    by_cases hptop : p = ⊤
    · subst hptop; exact eLpNorm_top_ge_of_bound hm_val measurableSet_Ioo hsub_ab
        (by rw [Real.volume_Ioo]; simp [sub_pos.mpr hab]) hlow
    · have hq := ENNReal.toReal_pos hp.ne' hptop
      have hge := eLpNorm_ge_of_const_Ioo hm_val hab (by positivity) hq hlow hsub_ab
      rw [ENNReal.ofReal_toReal hptop] at hge
      refine (ENNReal.ofReal_le_ofReal ?_).trans hge
      have h1 : 1 ≤ (b - a) ^ p.toReal⁻¹ := Real.one_le_rpow (hlen ▸ hpow8) (by positivity)
      calc (Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ))
          = ((Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ))) * 1 := (mul_one _).symm
        _ ≤ ((Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ))) * (b - a) ^ p.toReal⁻¹ := by gcongr
  have hstrict : max A 1 * C * (2 : ℝ) ^ (-3 * (k : ℝ)) <
      (Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ)) := by
    have h1 : max A 1 * C * 32 * Real.exp 1 < (2 : ℝ) ^ (k : ℝ) := by
      simpa [Real.rpow_natCast] using h2k_gt
    have h2 := mul_lt_mul_of_pos_right h1 (by positivity : 0 < (2 : ℝ) ^ (-3 * (k : ℝ)))
    rw [← Real.rpow_add (by norm_num), show (k : ℝ) + -3 * (k : ℝ) = -2 * (k : ℝ) by ring] at h2
    have hdiv := div_lt_div_of_pos_right h2 (by positivity : (0 : ℝ) < 32 * Real.exp 1)
    have hlhs : max A 1 * C * 32 * Real.exp 1 * (2 : ℝ) ^ (-3 * (k : ℝ)) / (32 * Real.exp 1) =
        max A 1 * C * (2 : ℝ) ^ (-3 * (k : ℝ)) := by field_simp [(Real.exp_pos 1).ne']
    have hrhs : (2 : ℝ) ^ (-2 * (k : ℝ)) / (32 * Real.exp 1) =
        (Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ)) := by
      rw [div_eq_mul_inv, mul_inv, (Real.exp_neg 1).symm]; ring
    linarith
  exact hub_der.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict |>.trans_le
    hlow_lp)

/-- `HasTangentBounds` fails for `gaussianBump` on `compatiblePartition_gaussianBump` for every
exponent `p > 0` and all constants `A, B : ℝ`. -/
theorem not_exists_hasTangentBounds_gaussianBump (p : ℝ≥0∞) (hp : 0 < p) (A B : ℝ) :
    ¬ HasTangentBounds gaussianBump compatiblePartition_gaussianBump p A B := by
  intro h
  obtain ⟨k, _, hlt⟩ := lem_bound_counterexample hp A
  dsimp only at hlt
  exact hlt.not_ge (h.val_bound 0 (x := (((2 : ℝ) ^ k - 1 : ℝ) : EReal))
    (y := (((2 : ℝ) ^ (k + 1) + 1 : ℝ) : EReal)) bot_le
    (EReal.coe_lt_coe_iff.mpr (by
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [pow_succ']; linarith)) le_top)

end GlobalLemmaTwoCounterexample

/-! ### Proposition 1 Equidistributed Rate Obstruction -/

section EquidistributedRateObstruction

/-- Equidistribution predicate for `S : TangentNodes ρ n` with respect to `‖ρ''‖ₑ ^ r`: every
subinterval `(S_k, S_{k+1})` carries `1 / (n - 1)` of the total `∫⁻ |ρ''|^r` mass. -/
def IsEquidistributedNodes (ρ : ℝ → ℝ) (r : ℝ) {n : ℕ} (S : TangentNodes ρ n) : Prop :=
  ∀ k : Fin (n - 1),
    (∫⁻ t in erealIoo (S.nodes ⟨k, by have := S.two_le; omega⟩)
        (S.nodes ⟨k + 1, by have := S.two_le; omega⟩), ‖deriv (deriv ρ) t‖ₑ ^ r ∂volume) =
      ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ t : ℝ, ‖deriv (deriv ρ) t‖ₑ ^ r ∂volume

theorem isEquidistributedNodes_def (ρ : ℝ → ℝ) (r : ℝ) {n : ℕ} (S : TangentNodes ρ n) :
    IsEquidistributedNodes ρ r S ↔
      ∀ k : Fin (n - 1),
        (∫⁻ t in erealIoo (S.nodes ⟨k, by have := S.two_le; omega⟩)
            (S.nodes ⟨k + 1, by have := S.two_le; omega⟩), ‖deriv (deriv ρ) t‖ₑ ^ r ∂volume) =
          ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ t : ℝ, ‖deriv (deriv ρ) t‖ₑ ^ r ∂volume :=
  Iff.rfl

private lemma lintegral_secondDeriv_gaussianBump_pos_lt_top {r : ℝ} (hr : 1 / 3 < r) :
    0 < (∫⁻ t : ℝ, ‖deriv (deriv gaussianBump) t‖ₑ ^ r ∂volume) ∧
      (∫⁻ t : ℝ, ‖deriv (deriv gaussianBump) t‖ₑ ^ r ∂volume) < ⊤ := by
  have hr0 : 0 < r := lt_trans (by norm_num) hr
  have hmem := memLp_secondDeriv zero_lt_one inAsymptoticClass_gaussianBump
    (by linarith : 1 / (2 + 1 : ℝ) < r)
  have hnorm_lt := hmem.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top
      (measurable_secondDeriv inAsymptoticClass_gaussianBump).aestronglyMeasurable,
    ENNReal.toReal_ofReal hr0.le] at hnorm_lt
  have hlt_top : (∫⁻ t : ℝ, ‖deriv (deriv gaussianBump) t‖ₑ ^ r ∂volume) < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hnorm_lt; exact lt_irrefl ⊤ hnorm_lt
  have hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (-r)) ≤ ‖deriv (deriv gaussianBump) t‖ₑ ^ r := fun t ht ↦ by
    have h1 : Real.exp (-1) ≤ Real.exp (-t ^ 2) := Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    have hts : 0 ≤ ∑' m : ℕ, gaussianBumpTerm m t :=
      tsum_nonneg fun m ↦ (gaussianBumpTerm_pos m t).le
    have h2 : Real.exp (-1) ≤ deriv (deriv gaussianBump) t := by
      rw [secondDeriv_gaussianBump, gaussianSecondDeriv_apply]; linarith
    rw [Real.eNorm_eq_ofReal (secondDeriv_gaussianBump_pos t).le,
      ENNReal.ofReal_rpow_of_pos (secondDeriv_gaussianBump_pos t),
      show Real.exp (-r) = (Real.exp (-1)) ^ r by rw [← Real.exp_mul]; ring_nf]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.exp_pos _).le h2 hr0.le)
  have hIcc : ENNReal.ofReal (Real.exp (-r)) ≤
      ∫⁻ t in Set.Icc (0 : ℝ) 1, ‖deriv (deriv gaussianBump) t‖ₑ ^ r ∂volume := by
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Icc hlow)
    rw [setLIntegral_const, Real.volume_Icc]; simp
  exact ⟨lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
    (hIcc.trans (setLIntegral_le_lintegral _ _)), hlt_top⟩

private lemma exists_trapped_dyadic_scale {C' M₀ r : ℝ} (hC' : 0 < C') (hM₀ : 0 < M₀)
    (hr : 0 < r) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, 3 ≤ k ∧
      C' * (2 : ℝ) ^ (-3 * r * (k : ℝ)) < M₀ / ((n - 1 : ℕ) : ℝ) ∧
      c₀ / (n : ℝ) ≤ (2 : ℝ) ^ (-3 * r * (k : ℝ)) := by
  let c₀ : ℝ := min ((2 : ℝ) ^ (-9 * r)) (M₀ / (C' * (2 : ℝ) ^ (3 * r)))
  refine ⟨c₀, lt_min (by positivity) (by positivity), fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hbase : 1 < (2 : ℝ) ^ (3 * r) := Real.one_lt_rpow (by norm_num) (by positivity)
  have hex : ∃ k : ℕ, 3 ≤ k ∧ C' * (2 : ℝ) ^ (-3 * r * (k : ℝ)) < M₀ / ((n - 1 : ℕ) : ℝ) := by
    obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt ((C' * ((n - 1 : ℕ) : ℝ)) / M₀) hbase
    let k : ℕ := max 3 k₀
    have hk_pow : (C' * ((n - 1 : ℕ) : ℝ)) / M₀ < ((2 : ℝ) ^ (3 * r)) ^ k :=
      hk₀.trans_le (pow_le_pow_right₀ hbase.le (le_max_right 3 k₀))
    have hpow_eq : ((2 : ℝ) ^ (3 * r)) ^ k = ((2 : ℝ) ^ (-3 * r * (k : ℝ)))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show -3 * r * (k : ℝ) = -(3 * r * (k : ℝ)) by ring, Real.rpow_neg (by norm_num), inv_inv]
    have hp_pos : 0 < (2 : ℝ) ^ (-3 * r * (k : ℝ)) := by positivity
    rw [hpow_eq, div_lt_iff₀ hM₀, inv_mul_eq_div, lt_div_iff₀ hp_pos] at hk_pow
    refine ⟨k, le_max_left 3 k₀, (lt_div_iff₀ hn1).mpr ?_⟩
    rwa [mul_right_comm]
  classical
  let k : ℕ := Nat.find hex
  have hk_spec := Nat.find_spec hex
  refine ⟨k, hk_spec.1, hk_spec.2, ?_⟩
  by_cases hk3 : k = 3
  · rw [hk3]; have hn1_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc c₀ / (n : ℝ) ≤ (2 : ℝ) ^ (-9 * r) / (n : ℝ) :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ (-9 * r) := div_le_self (by positivity) hn1_ge
      _ = (2 : ℝ) ^ (-3 * r * ((3 : ℕ) : ℝ)) := by congr 1; push_cast; ring
  · have hfail : M₀ / ((n - 1 : ℕ) : ℝ) ≤ C' * (2 : ℝ) ^ (-3 * r * ((k - 1 : ℕ) : ℝ)) := by
      by_contra hlt; exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, not_le.mp hlt⟩
    have hshift : (2 : ℝ) ^ (-3 * r * ((k - 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (3 * r) * (2 : ℝ) ^ (-3 * r * (k : ℝ)) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (show 1 ≤ k by omega) (R := ℝ)
      rw [hk1, ← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [hshift] at hfail
    have hn_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc c₀ / (n : ℝ)
        ≤ (M₀ / (C' * (2 : ℝ) ^ (3 * r))) / (n : ℝ) :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (M₀ / (C' * (2 : ℝ) ^ (3 * r))) / ((n - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hn1 hn_le
      _ = (M₀ / ((n - 1 : ℕ) : ℝ)) / (C' * (2 : ℝ) ^ (3 * r)) := by ring
      _ ≤ (2 : ℝ) ^ (-3 * r * (k : ℝ)) := by
          rwa [div_le_iff₀ (by positivity), mul_comm _ (C' * (2 : ℝ) ^ (3 * r)), mul_assoc]

private lemma gaussianBump_equidist_last_node_trapped {r : ℝ} (hr : 1 / 3 < r)
    {n : ℕ} (S : TangentNodes gaussianBump n) (hS : IsEquidistributedNodes gaussianBump r S)
    {C' : ℝ} (hC'pos : 0 < C') {k : ℕ}
    (hC' : (∫⁻ t in Set.Ioi ((2 : ℝ) ^ k - 1), ‖deriv (deriv gaussianBump) t‖ₑ ^ r ∂volume) ≤
      ENNReal.ofReal (C' * (2 : ℝ) ^ (-3 * r * (k : ℝ))))
    (hlt : C' * (2 : ℝ) ^ (-3 * r * (k : ℝ)) <
      (∫⁻ t : ℝ, ‖deriv (deriv gaussianBump) t‖ₑ ^ r ∂volume).toReal / ((n - 1 : ℕ) : ℝ)) :
    S.nodes ⟨n - 2, by have := S.two_le; omega⟩ < (((2 : ℝ) ^ k - 1 : ℝ) : EReal) := by
  have h2 := S.two_le
  obtain ⟨_, hlt_top⟩ := lintegral_secondDeriv_gaussianBump_pos_lt_top hr
  set M : ℝ≥0∞ := ∫⁻ t : ℝ, ‖deriv (deriv gaussianBump) t‖ₑ ^ r ∂volume
  let klast : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hlast_idx : (⟨klast.1 + 1, by omega⟩ : Fin n) =
      ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := Fin.ext (by dsimp [klast]; omega)
  have heq := hS klast
  rw [hlast_idx, S.nodes_last] at heq
  by_contra hge
  have hge' : (((2 : ℝ) ^ k - 1 : ℝ) : EReal) ≤ S.nodes ⟨n - 2, by omega⟩ := not_lt.mp hge
  have hsub : erealIoo (S.nodes ⟨n - 2, by omega⟩) ⊤ ⊆ Set.Ioi ((2 : ℝ) ^ k - 1) := fun t ht ↦
    EReal.coe_lt_coe_iff.mp (hge'.trans_lt ht.1)
  have hLHS : ENNReal.ofReal (M.toReal / ((n - 1 : ℕ) : ℝ)) =
      ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ * M := by
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hlt_top.ne,
      ENNReal.ofReal_inv_of_pos hn1]
    congr 1; simp [ENNReal.ofReal_natCast]
  exact hlt.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    (hLHS.trans_le (heq.symm.trans_le ((lintegral_mono_set hsub).trans hC'))))

private lemma eLpNorm_gaussianBump_sub_cpwl_ge_on_trapped {n k : ℕ} (hk : 3 ≤ k)
    (S : TangentNodes gaussianBump n)
    (hnode : S.nodes ⟨n - 2, by have := S.two_le; omega⟩ < (((2 : ℝ) ^ k - 1 : ℝ) : EReal)) :
    ∃ a b : ℝ, a < b ∧ b - a = (2 : ℝ) ^ k / 8 ∧
      ∀ t ∈ Set.Ioo a b,
        (Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ)) ≤
          |gaussianBump t - cpwlFromNodes S t| := by
  have h2 := S.two_le
  let klast : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hlast_idx : (⟨klast.1 + 1, by omega⟩ : Fin n) =
      ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := Fin.ext (by dsimp [klast]; omega)
  obtain ⟨a, b, _, hab, _, hlen, hsub, hlow⟩ := gaussianBump_sub_twoTangentApprox_ge_subinterval hk
    (x := S.nodes ⟨n - 2, by omega⟩) (y := ⊤) hnode.le le_top
  refine ⟨a, b, hab, hlen, fun t ht ↦ ?_⟩
  have hmem_cc : t ∈ erealIcc (S.nodes ⟨klast.1, by omega⟩) (S.nodes ⟨klast.1 + 1, by omega⟩) := by
    rw [hlast_idx, S.nodes_last]; exact erealIoo_subset_erealIcc _ _ (hsub ht)
  have hne_slope : extSlope gaussianBump (S.nodes ⟨klast.1, by omega⟩) ≠
      extSlope gaussianBump (S.nodes ⟨klast.1 + 1, by omega⟩) := by
    rw [hlast_idx, S.nodes_last]
    exact (extSlope_lt_extSlope_of_pos zero_lt_one inAsymptoticClass_gaussianBump
      (fun s _ ↦ secondDeriv_gaussianBump_pos s) bot_le
      (by rw [← S.nodes_last, ← hlast_idx]; exact S.strictMono_nodes (Fin.mk_lt_mk.mpr (by omega)))
      le_rfl).ne
  have hcpwl := cpwlFromNodes_eq_twoTangentApprox zero_lt_one inAsymptoticClass_gaussianBump S
    klast hmem_cc hne_slope
  rw [hlast_idx, S.nodes_last] at hcpwl; rw [hcpwl]; exact hlow t ht

/-- Equidistributed `L^∞` CPWL approximation rate lower bound: every
`S : TangentNodes gaussianBump n` equidistributing `‖(gaussianBump)''‖ₑ^(1/2)` incurs
`‖gaussianBump - cpwlFromNodes S‖_{L^∞(ℝ)} = Ω(n^{-4/3})`. -/
theorem prop_cpwl_equidist_lower_bound_top :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (S : TangentNodes gaussianBump n),
      IsEquidistributedNodes gaussianBump (1 / 2) S →
      ENNReal.ofReal (c * (n : ℝ) ^ (-(4 / 3 : ℝ))) ≤
        eLpNorm (fun t ↦ gaussianBump t - cpwlFromNodes S t) ⊤ volume := by
  obtain ⟨C', hC'pos, hC'⟩ := lintegral_secondDeriv_gaussianBump_Ioi_le
    (r := 1 / 2) (by norm_num) le_rfl
  obtain ⟨hMpos, hMtop⟩ := lintegral_secondDeriv_gaussianBump_pos_lt_top (r := 1 / 2) (by norm_num)
  obtain ⟨c₀, hc₀, htrap⟩ := exists_trapped_dyadic_scale hC'pos
    (ENNReal.toReal_pos hMpos.ne' hMtop.ne) (r := 1 / 2) (by norm_num)
  let c : ℝ := (Real.exp (-1) / 32) * c₀ ^ (4 / 3 : ℝ)
  refine ⟨c, by dsimp [c]; positivity, fun {n} S hS ↦ ?_⟩
  have h2 := S.two_le
  obtain ⟨k, hk3, hlt_tail, hge_tail⟩ := htrap n h2
  have hnode := gaussianBump_equidist_last_node_trapped (by norm_num) S hS hC'pos (hC' k hk3)
    hlt_tail
  obtain ⟨a, b, hab, _, hlow⟩ := eLpNorm_gaussianBump_sub_cpwl_ge_on_trapped hk3 S hnode
  have hm : AEStronglyMeasurable (fun t ↦ gaussianBump t - cpwlFromNodes S t) volume :=
    ((inAsymptoticClass_gaussianBump).continuous.sub
      (continuous_cpwlFromNodes zero_lt_one inAsymptoticClass_gaussianBump S)).aestronglyMeasurable
  have htop_ge := eLpNorm_top_ge_of_bound hm measurableSet_Ioo (subset_univ (Set.Ioo a b))
    (by rw [Real.volume_Ioo]; simp [sub_pos.mpr hab]) hlow
  rw [Measure.restrict_univ] at htop_ge
  refine (ENNReal.ofReal_le_ofReal ?_).trans htop_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrpow_le := Real.rpow_le_rpow (by positivity) hge_tail (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have hlhs_eq : (c₀ / (n : ℝ)) ^ (4 / 3 : ℝ) = c₀ ^ (4 / 3 : ℝ) * (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hc₀.le (by positivity), ← Real.rpow_neg_one,
      ← Real.rpow_mul hn_pos.le]; norm_num
  have hrhs_eq : ((2 : ℝ) ^ (-3 * (1 / 2 : ℝ) * (k : ℝ))) ^ (4 / 3 : ℝ) =
      (2 : ℝ) ^ (-2 * (k : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [hlhs_eq, hrhs_eq] at hrpow_le
  dsimp [c]; rw [mul_assoc]; gcongr

/-- Equidistributed `L^q` CPWL approximation rate lower bound (`1 < q < ∞`): every
`S : TangentNodes gaussianBump n` equidistributing `‖(gaussianBump)''‖ₑ^(q/(2q+1))` incurs
`‖gaussianBump - cpwlFromNodes S‖_{L^q(ℝ)} = Ω(n^{-(4q^2 - 1)/(3q^2)})`. -/
theorem prop_cpwl_equidist_lower_bound_finite {q : ℝ} (hq : 1 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (S : TangentNodes gaussianBump n),
      IsEquidistributedNodes gaussianBump (q / (2 * q + 1)) S →
      ENNReal.ofReal (c * (n : ℝ) ^ (-((4 * q ^ 2 - 1) / (3 * q ^ 2)))) ≤
        eLpNorm (fun t ↦ gaussianBump t - cpwlFromNodes S t) (ENNReal.ofReal q) volume := by
  let r : ℝ := q / (2 * q + 1)
  have hr_gt : 1 / 3 < r := by
    dsimp [r]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hr_le : r ≤ 1 / 2 := by
    dsimp [r]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hr0 : 0 < r := lt_trans (by norm_num) hr_gt
  obtain ⟨C', hC'pos, hC'⟩ := lintegral_secondDeriv_gaussianBump_Ioi_le hr0 hr_le
  obtain ⟨hMpos, hMtop⟩ := lintegral_secondDeriv_gaussianBump_pos_lt_top hr_gt
  obtain ⟨c₀, hc₀, htrap⟩ := exists_trapped_dyadic_scale hC'pos
    (ENNReal.toReal_pos hMpos.ne' hMtop.ne) hr0
  let θ : ℝ := (4 * q ^ 2 - 1) / (3 * q ^ 2)
  have hθ_pos : 0 < θ := div_pos (by nlinarith) (by positivity)
  let c : ℝ := (Real.exp (-1) / (32 * (8 : ℝ) ^ (1 / q))) * c₀ ^ θ
  refine ⟨c, by dsimp [c]; positivity, fun {n} S hS ↦ ?_⟩
  have h2 := S.two_le
  obtain ⟨k, hk3, hlt_tail, hge_tail⟩ := htrap n h2
  have hnode := gaussianBump_equidist_last_node_trapped hr_gt S hS hC'pos (hC' k hk3) hlt_tail
  obtain ⟨a, b, hab, hlen, hlow⟩ := eLpNorm_gaussianBump_sub_cpwl_ge_on_trapped hk3 S hnode
  have hm : AEStronglyMeasurable (fun t ↦ gaussianBump t - cpwlFromNodes S t) volume :=
    ((inAsymptoticClass_gaussianBump).continuous.sub
      (continuous_cpwlFromNodes zero_lt_one inAsymptoticClass_gaussianBump S)).aestronglyMeasurable
  have hq0 : 0 < q := by linarith
  have hlp_ge := eLpNorm_ge_of_const_Ioo hm hab (by positivity) hq0 hlow (subset_univ (Set.Ioo a b))
  rw [Measure.restrict_univ] at hlp_ge
  refine (ENNReal.ofReal_le_ofReal ?_).trans hlp_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hrpow_le := Real.rpow_le_rpow (by positivity) hge_tail hθ_pos.le
  have hlhs_eq : (c₀ / (n : ℝ)) ^ θ = c₀ ^ θ * (n : ℝ) ^ (-θ) := by
    rw [div_eq_mul_inv, Real.mul_rpow hc₀.le (by positivity), ← Real.rpow_neg_one,
      ← Real.rpow_mul hn_pos.le, neg_one_mul]
  have hrhs_eq : ((2 : ℝ) ^ (-3 * r * (k : ℝ))) ^ θ = (2 : ℝ) ^ (-(2 - 1 / q) * (k : ℝ)) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; dsimp [r, θ]; field_simp [hq0.ne', (by linarith : 2 * q + 1 ≠ 0)]; ring
  rw [hlhs_eq, hrhs_eq] at hrpow_le
  have hlen_rpow : (b - a) ^ q⁻¹ = (8 : ℝ) ^ (-(1 / q)) * (2 : ℝ) ^ ((1 / q) * (k : ℝ)) := by
    rw [hlen, div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg_one (8 : ℝ), ← Real.rpow_mul (by norm_num)]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have hcombine : (Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ)) * (b - a) ^ q⁻¹ =
      (Real.exp (-1) / (32 * (8 : ℝ) ^ (1 / q))) * (2 : ℝ) ^ (-(2 - 1 / q) * (k : ℝ)) := by
    rw [hlen_rpow, Real.rpow_neg (by norm_num)]
    have hexp : (2 : ℝ) ^ (-2 * (k : ℝ)) * (2 : ℝ) ^ ((1 / q) * (k : ℝ)) =
        (2 : ℝ) ^ (-(2 - 1 / q) * (k : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    calc (Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ)) *
          (((8 : ℝ) ^ (1 / q))⁻¹ * (2 : ℝ) ^ ((1 / q) * (k : ℝ)))
        = (Real.exp (-1) / (32 * (8 : ℝ) ^ (1 / q))) *
            ((2 : ℝ) ^ (-2 * (k : ℝ)) * (2 : ℝ) ^ ((1 / q) * (k : ℝ))) := by ring
      _ = (Real.exp (-1) / (32 * (8 : ℝ) ^ (1 / q))) * (2 : ℝ) ^ (-(2 - 1 / q) * (k : ℝ)) := by
          rw [hexp]
  calc c * (n : ℝ) ^ (-θ)
      = (Real.exp (-1) / (32 * (8 : ℝ) ^ (1 / q))) * (c₀ ^ θ * (n : ℝ) ^ (-θ)) := by
        dsimp [c]; ring
    _ ≤ (Real.exp (-1) / (32 * (8 : ℝ) ^ (1 / q))) * (2 : ℝ) ^ (-(2 - 1 / q) * (k : ℝ)) := by
        gcongr
    _ = (Real.exp (-1) / 32) * (2 : ℝ) ^ (-2 * (k : ℝ)) * (b - a) ^ q⁻¹ := hcombine.symm

/-- Combined equidistributed CPWL approximation rate lower bound on `gaussianBump` for `q = ⊤`
(`Ω(n^{-4/3})`) and every `1 < q < ∞` (`Ω(n^{-(4q^2-1)/(3q^2)})`). -/
theorem prop_cpwl_equidist_lower_bound :
    (∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (S : TangentNodes gaussianBump n),
      IsEquidistributedNodes gaussianBump (1 / 2) S →
      ENNReal.ofReal (c * (n : ℝ) ^ (-(4 / 3 : ℝ))) ≤
        eLpNorm (fun t ↦ gaussianBump t - cpwlFromNodes S t) ⊤ volume) ∧
    (∀ {q : ℝ}, 1 < q → ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (S : TangentNodes gaussianBump n),
      IsEquidistributedNodes gaussianBump (q / (2 * q + 1)) S →
      ENNReal.ofReal (c * (n : ℝ) ^ (-((4 * q ^ 2 - 1) / (3 * q ^ 2)))) ≤
        eLpNorm (fun t ↦ gaussianBump t - cpwlFromNodes S t) (ENNReal.ofReal q) volume) :=
  ⟨prop_cpwl_equidist_lower_bound_top, fun hq ↦ prop_cpwl_equidist_lower_bound_finite hq⟩

/-- Specialization of `prop_cpwl_equidist_lower_bound` at `q = 2` (`L^2` rate `Ω(n^{-5/4})`). -/
theorem prop_cpwl_equidist_lower_bound_two :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (S : TangentNodes gaussianBump n),
      IsEquidistributedNodes gaussianBump (2 / 5) S →
      ENNReal.ofReal (c * (n : ℝ) ^ (-(5 / 4 : ℝ))) ≤
        eLpNorm (fun t ↦ gaussianBump t - cpwlFromNodes S t) 2 volume := by
  obtain ⟨c, hc, h⟩ := prop_cpwl_equidist_lower_bound_finite (q := 2) (by norm_num)
  refine ⟨c, hc, fun {n} S hS ↦ ?_⟩
  have h1 := h S (by convert hS using 2; norm_num)
  simpa [show -((4 * (2 : ℝ) ^ 2 - 1) / (3 * (2 : ℝ) ^ 2)) = -(5 / 4 : ℝ) by norm_num] using h1

end EquidistributedRateObstruction

end Papers.arxiv_2303_11617
