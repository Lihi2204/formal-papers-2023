module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Arsenović, Jelena Gajić,
   "Schwarz-Pick Lemma for $(\alpha, \beta)$-Harmonic Functions in the Unit Disc",
   arXiv:2312.06894, https://arxiv.org/abs/2312.06894. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06894.Defs
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Radial Fourier Modes and Hypergeometric ODE Uniqueness

Develops radial Fourier modes of `(\alpha, \beta)`-harmonic functions on `\mathbb{D}`, computes
Fourier modes of `u_{\alpha,\beta}` via `₂F₁`, proves boundary limit `1` (`r → 1⁻`), and proves
hypergeometric ODE uniqueness on `[0, 1)` (`arXiv:2312.06894`, Sec. 2, `main.tex:368-371`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Interval Laplacian Nat Polynomial Real

namespace Papers.arxiv_2312_06894

/-! ### Radial Fourier Coefficients and Hypergeometric Kernel Modes -/

section FourierAndKernelModes

/-- The `n`-th radial Fourier coefficient of `u : ℂ → ℂ` at radius `r : ℝ`. -/
def radialFourierCoeff (u : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ :=
  ∫ ζ, u ((r : ℂ) * ζ) * ζ ^ (-n) ∂unitCircleMeasure
lemma radialFourierCoeff_def (u : ℂ → ℂ) (n : ℤ) : radialFourierCoeff u n =
    fun r : ℝ ↦ ∫ ζ, u ((r : ℂ) * ζ) * ζ ^ (-n) ∂unitCircleMeasure := by rfl
@[simp, grind =] lemma radialFourierCoeff_apply (u : ℂ → ℂ) (n : ℤ) (r : ℝ) :
    radialFourierCoeff u n r = ∫ ζ, u ((r : ℂ) * ζ) * ζ ^ (-n) ∂unitCircleMeasure := by rfl

private lemma unitCircleParam_zpow (n : ℤ) (θ : ℝ) :
    (unitCircleParam θ) ^ n = Complex.exp ((n : ℂ) * (θ : ℂ) * I) := by
  rw [unitCircleParam_def]; rcases n with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  · rw [zpow_negSucc, ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring

/-- Interval-integral representation of `radialFourierCoeff u n r` over `[0, 2π]`. -/
theorem radialFourierCoeff_eq_intervalIntegral (u : ℂ → ℂ) (n : ℤ) (r : ℝ) :
    radialFourierCoeff u n r = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
      u ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) * Complex.exp (-(n : ℂ) * (θ : ℂ) * I) := by
  rw [radialFourierCoeff_apply, integral_unitCircleMeasure_eq]
  refine congrArg ((2 * π)⁻¹ • ·) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
  rw [unitCircleParam_zpow (-n) θ, unitCircleParam_def, mul_comm I (θ : ℂ)]
  simp only [Int.cast_neg, neg_mul]

private lemma radialFourierCoeff_comp_conj (u : ℂ → ℂ) (n : ℤ) (r : ℝ) :
    radialFourierCoeff (fun z ↦ u (star z)) (-n) r = radialFourierCoeff u n r := by
  simp only [radialFourierCoeff_apply]; rw [← integral_comp_star_unitCircleMeasure]
  refine integral_congr_ae ?_; filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  rw [show star ((r : ℂ) * star ζ) = (r : ℂ) * ζ by simp, neg_neg,
    star_eq_inv_of_mem_unitCircleSet hζ, inv_zpow, ← zpow_neg]

/-- Normalized hypergeometric radial kernel mode for index `n : ℤ`. -/
def hypergeomKernelMode (α β : ℂ) (n : ℤ) (x : ℂ) : ℂ :=
  if 0 ≤ n then alphaBetaNormConst α β * ((ascPochhammer ℂ n.toNat).eval (α + 1) /
    (n.toNat ! : ℂ)) * ordinaryHypergeometric (-α) ((n.toNat : ℂ) - β) ((n.toNat : ℂ) + 1) x
  else alphaBetaNormConst β α * ((ascPochhammer ℂ n.natAbs).eval (β + 1) /
    (n.natAbs ! : ℂ)) * ordinaryHypergeometric (-β) ((n.natAbs : ℂ) - α) ((n.natAbs : ℂ) + 1) x
lemma hypergeomKernelMode_def (α β : ℂ) (n : ℤ) (x : ℂ) : hypergeomKernelMode α β n x =
    if 0 ≤ n then alphaBetaNormConst α β * ((ascPochhammer ℂ n.toNat).eval (α + 1) /
      (n.toNat ! : ℂ)) * ordinaryHypergeometric (-α) ((n.toNat : ℂ) - β) ((n.toNat : ℂ) + 1) x
    else alphaBetaNormConst β α * ((ascPochhammer ℂ n.natAbs).eval (β + 1) /
      (n.natAbs ! : ℂ)) * ordinaryHypergeometric (-β) ((n.natAbs : ℂ) - α)
      ((n.natAbs : ℂ) + 1) x := by rfl
@[simp] lemma hypergeomKernelMode_nonneg (α β : ℂ) {n : ℤ} (hn : 0 ≤ n) (x : ℂ) :
    hypergeomKernelMode α β n x = alphaBetaNormConst α β * ((ascPochhammer ℂ n.toNat).eval
      (α + 1) / (n.toNat ! : ℂ)) * ordinaryHypergeometric (-α) ((n.toNat : ℂ) - β)
      ((n.toNat : ℂ) + 1) x := by simp [hypergeomKernelMode_def, hn]
@[simp] lemma hypergeomKernelMode_neg (α β : ℂ) {n : ℤ} (hn : n < 0) (x : ℂ) :
    hypergeomKernelMode α β n x = alphaBetaNormConst β α * ((ascPochhammer ℂ n.natAbs).eval
      (β + 1) / (n.natAbs ! : ℂ)) * ordinaryHypergeometric (-β) ((n.natAbs : ℂ) - α)
      ((n.natAbs : ℂ) + 1) x := by simp [hypergeomKernelMode_def, not_le.mpr hn]

/-- Index-negation symmetry of `hypergeomKernelMode`: negating `n` swaps `α` and `β`. -/
theorem hypergeomKernelMode_neg_index (α β : ℂ) (n : ℤ) (x : ℂ) :
    hypergeomKernelMode α β (-n) x = hypergeomKernelMode β α n x := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [hypergeomKernelMode_nonneg α β (by omega), hypergeomKernelMode_neg β α hn,
      show (-n).toNat = n.natAbs by omega]
  · simp [alphaBetaNormConst_symm, ordinaryHypergeometric_symm (-α) (-β) 1 x]
  · rw [hypergeomKernelMode_neg α β (by omega), hypergeomKernelMode_nonneg β α hn.le,
      show (-n).natAbs = n.toNat by omega]

end FourierAndKernelModes

/-! ### Fourier Coefficients and Boundary Limit of `P_{\alpha,\beta}` -/

section KernelFourierAndLimit

private lemma norm_r_unit {r : ℝ} (hr0 : 0 ≤ r) {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    ‖(r : ℂ) * ζ‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, mem_unitCircleSet_iff.mp hζ, mul_one]
private lemma norm_r_star {r : ℝ} (hr0 : 0 ≤ r) {ζ : ℂ} (hζ : ζ ∈ unitCircleSet) :
    ‖(r : ℂ) * star ζ‖ = r := by simpa [norm_star] using norm_r_unit hr0 hζ

private lemma hasSum_ucm {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {B : ℕ → ℝ}
    (hF : ∀ n, Continuous fun θ ↦ F n (unitCircleParam θ))
    (hbd : ∀ n, ∀ᵐ ζ ∂unitCircleMeasure, ‖F n ζ‖ ≤ B n) (hB : Summable B)
    (hsum : ∀ᵐ ζ ∂unitCircleMeasure, HasSum (fun n ↦ F n ζ) (f ζ)) :
    HasSum (fun n ↦ ∫ ζ, F n ζ ∂unitCircleMeasure) (∫ ζ, f ζ ∂unitCircleMeasure) :=
  have := isProbabilityMeasure_unitCircleMeasure
  hasSum_integral_of_dominated_convergence (fun n _ ↦ B n) (fun n ↦
    aestronglyMeasurable_unitCircleMeasure_iff.mpr (hF n).aestronglyMeasurable)
    hbd (ae_of_all _ fun _ ↦ hB) (integrable_const _) hsum

private lemma int_ucm_star_pow (m n : ℕ) :
    ∫ ζ : ℂ, (star ζ) ^ m * ζ ^ n ∂unitCircleMeasure = if m = n then (1 : ℂ) else 0 := by
  have := isProbabilityMeasure_unitCircleMeasure
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]; rw [integral_congr_ae (by
      filter_upwards [ae_ne_zero_unitCircleMeasure, ae_star_eq_inv_unitCircleMeasure] with ζ h0 hs
      rw [← mul_pow, hs, inv_mul_cancel₀ h0, one_pow] :
      (fun ζ : ℂ ↦ (star ζ) ^ m * ζ ^ m) =ᵐ[unitCircleMeasure] fun _ ↦ (1 : ℂ))]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn, integral_unitCircleMeasure_eq]
    set k : ℤ := (n : ℤ) - m
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hmn))
    have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt (fun t : ℝ ↦ (I * (k : ℂ))⁻¹ *
        Complex.exp (I * (k : ℂ) * (t : ℂ))) (Complex.exp (I * (k : ℂ) * (θ : ℂ))) θ := fun θ _ ↦
      ((((ofRealCLM.hasDerivAt (x := θ)).const_mul (I * (k : ℂ))).cexp).const_mul
        (I * (k : ℂ))⁻¹).congr_deriv (by
          simp only [ofRealCLM_apply, ofReal_one]; field_simp [mul_ne_zero I_ne_zero hkC])
    rw [show (fun θ : ℝ ↦ (star (unitCircleParam θ)) ^ m * (unitCircleParam θ) ^ n) =
        fun θ : ℝ ↦ Complex.exp (I * (k : ℂ) * (θ : ℂ)) from funext fun θ ↦ by
      rw [star_unitCircleParam, unitCircleParam_def, unitCircleParam_def, ← Complex.exp_nat_mul,
        ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; simp only [k]; push_cast; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul continuous_ofReal).cexp.intervalIntegrable _ _),
      show I * (k : ℂ) * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I]; simp

private lemma summable_poch_pow (a : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ)‖ * r ^ n) := by
  refine ((ordinaryHypergeometricSeries ℂ a 1 1).summable_norm_apply (eball_subset_eball
    (TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ a 1 1) (by
      rw [mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1))).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hr0, ascPochhammer_eval_one]; congr 1
  simp only [norm_mul, norm_div, norm_inv, norm_natCast]; field_simp [n.factorial_ne_zero]

private lemma int_one_sub_cpow_pow (a : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∫ ζ, (1 - (r : ℂ) * star ζ) ^ (-a) * ζ ^ k ∂unitCircleMeasure =
      (ascPochhammer ℂ k).eval a / (k ! : ℂ) * (r : ℂ) ^ k := by
  let c (j : ℕ) := (ascPochhammer ℂ j).eval a / (j ! : ℂ)
  let G (j : ℕ) (ζ : ℂ) := c j * ((r : ℂ) * star ζ) ^ j * ζ ^ k
  refine (hasSum_ucm (F := G) (f := fun ζ ↦ (1 - (r : ℂ) * star ζ) ^ (-a) * ζ ^ k) (fun j ↦
    (continuous_const.mul ((continuous_const.mul (continuous_star.comp
      continuous_unitCircleParam)).pow j)).mul (continuous_unitCircleParam.pow k)) (fun j ↦ by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ; rw [show ‖G j ζ‖ = ‖c j‖ * r ^ j by
        simp only [G, norm_mul, norm_pow, norm_r_star hr0 hζ, mem_unitCircleSet_iff.mp hζ,
          one_pow, mul_one] ]) (summable_poch_pow a hr0 hr1) (by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ; exact (hasSum_one_sub_cpow_neg a
        (by rw [norm_r_star hr0 hζ]; exact hr1)).mul_right _)).unique
    ((hasSum_ite_eq k (c k * (r : ℂ) ^ k)).congr_fun fun j ↦ ?_)
  rw [show (fun ζ ↦ G j ζ) = fun ζ ↦ (c j * (r : ℂ) ^ j) * ((star ζ) ^ j * ζ ^ k) by
    ext ζ; dsimp only [G]; rw [mul_pow]; ring, integral_const_mul, int_ucm_star_pow j k]
  split_ifs with hjk <;> simp [hjk]

private lemma poch_add_nat (m l : ℕ) (a : ℂ) : (ascPochhammer ℂ (m + l)).eval a =
    (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ l).eval (a + m) := by
  rw [← ascPochhammer_mul, Polynomial.eval_mul, show Polynomial.X + (m : ℂ[X]) =
    (Polynomial.X + (m : ℕ[X])).map (algebraMap ℕ ℂ) by simp, ascPochhammer_eval_comp]; simp

private lemma int_abKernel_pow (α β : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∫ ζ, alphaBetaKernel α β ((r : ℂ) * star ζ) * ζ ^ m ∂unitCircleMeasure = (r : ℂ) ^ m *
      ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
      ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1) ((r ^ 2 : ℝ) : ℂ) := by
  have h1r2 : (1 - (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (show 1 - r ^ 2 ≠ 0 by nlinarith)
  rw [integral_congr_ae (by
    filter_upwards [ae_mem_unitCircleSet] with ζ hζ
    rw [alphaBetaKernel_apply, norm_r_star hr0 hζ, star_mul, star_star,
      show star (r : ℂ) = (r : ℂ) from conj_ofReal r, div_eq_mul_inv, mul_inv, ← cpow_neg,
      ← cpow_neg]; push_cast; ac_rfl :
    (fun ζ ↦ alphaBetaKernel α β ((r : ℂ) * star ζ) * ζ ^ m) =ᵐ[unitCircleMeasure] fun ζ ↦
      (1 - (r : ℂ) ^ 2) ^ (α + β + 1) * ((1 - (r : ℂ) * star ζ) ^ (-(α + 1)) *
        (1 - (r : ℂ) * ζ) ^ (-(β + 1)) * ζ ^ m)), integral_const_mul]
  let b (l : ℕ) := (ascPochhammer ℂ l).eval (β + 1) / (l ! : ℂ)
  let F (l : ℕ) ζ := (1 - (r : ℂ) * star ζ) ^ (-(α + 1)) * (b l * ((r : ℂ) * ζ) ^ l) * ζ ^ m
  let B := ∑' j : ℕ, ‖(ascPochhammer ℂ j).eval (α + 1) / (j ! : ℂ)‖ * r ^ j
  let P := (r : ℂ) ^ m * ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ))
  have hbd : ∀ ζ ∈ unitCircleSet, ‖(1 - (r : ℂ) * star ζ) ^ (-(α + 1))‖ ≤ B := fun ζ hζ ↦ by
    have hnorm : Summable (fun j : ℕ ↦ ‖(ascPochhammer ℂ j).eval (α + 1) / (j ! : ℂ) *
        ((r : ℂ) * star ζ) ^ j‖) := by
      simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
        mem_unitCircleSet_iff.mp hζ] using summable_poch_pow (α + 1) hr0 hr1
    rw [← (hasSum_one_sub_cpow_neg (α + 1) (by rw [norm_r_star hr0 hζ]; exact hr1)).tsum_eq]
    simpa [B, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
      mem_unitCircleSet_iff.mp hζ] using norm_tsum_le_tsum_norm hnorm
  have hpow_c : Continuous fun θ : ℝ ↦ (1 - (r : ℂ) * star (unitCircleParam θ)) ^ (-(α + 1)) :=
    Continuous.cpow (continuous_const.sub (continuous_const.mul
      (continuous_star.comp continuous_unitCircleParam))) continuous_const fun θ ↦ Or.inl <| by
        simp only [sub_re, one_re, sub_pos]
        exact (re_le_norm _).trans_lt
          (by rw [norm_r_star hr0 (unitCircleParam_mem_unitCircleSet θ)]; exact hr1)
  have hterm (l : ℕ) : ∫ ζ, F l ζ ∂unitCircleMeasure = P *
      (ordinaryHypergeometricCoefficient (α + m + 1) (β + 1) (m + 1) l * ((r : ℂ) ^ 2) ^ l) := by
    rw [show (fun ζ ↦ F l ζ) = fun ζ ↦ (b l * (r : ℂ) ^ l) * ((1 - (r : ℂ) * star ζ) ^
        (-(α + 1)) * ζ ^ (m + l)) by ext ζ; dsimp only [F]; rw [mul_pow, pow_add]; ring,
      integral_const_mul, int_one_sub_cpow_pow (α + 1) hr0 hr1 (m + l), poch_add_nat m l (α + 1)]
    have hpm := factorial_mul_ascPochhammer ℂ m l
    have hp_ne : (ascPochhammer ℂ l).eval ((m : ℂ) + 1) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hpm; exact Nat.cast_ne_zero.mpr (m + l).factorial_ne_zero hpm.symm
    dsimp only [b, P, ordinaryHypergeometricCoefficient]
    rw [show ((r : ℂ) ^ 2) ^ l = (r : ℂ) ^ l * (r : ℂ) ^ l by rw [sq, mul_pow], pow_add,
      show α + 1 + (m : ℂ) = α + m + 1 by ring, ← hpm]
    field_simp [m.factorial_ne_zero, l.factorial_ne_zero, hp_ne]
  have hr2 : ‖(r : ℂ) ^ 2‖ < 1 := by simpa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    using (sq_lt_one_iff_abs_lt_one r).mpr (by simpa [abs_of_nonneg hr0] using hr1)
  have hint_eq := (hasSum_ucm (F := F) (f := fun ζ ↦ (1 - (r : ℂ) * star ζ) ^ (-(α + 1)) *
      (1 - (r : ℂ) * ζ) ^ (-(β + 1)) * ζ ^ m) (fun l ↦ (hpow_c.mul (continuous_const.mul
      ((continuous_const.mul continuous_unitCircleParam).pow l))).mul
      (continuous_unitCircleParam.pow m)) (fun l ↦ by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ; rw [show ‖F l ζ‖ =
        ‖(1 - (r : ℂ) * star ζ) ^ (-(α + 1))‖ * (‖b l‖ * r ^ l) by simp only [F, norm_mul,
          norm_pow, norm_r_unit hr0 hζ, mem_unitCircleSet_iff.mp hζ, one_pow, mul_one] ]
      exact mul_le_mul_of_nonneg_right (hbd ζ hζ) (by positivity))
    ((summable_poch_pow (β + 1) hr0 hr1).mul_left B) (by
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ; exact (((hasSum_one_sub_cpow_neg (β + 1)
        (by rw [norm_r_unit hr0 hζ]; exact hr1)).mul_left _).mul_right _).congr_fun
        fun _ ↦ rfl)).unique (((hasSum_ordinaryHypergeometric (α + m + 1) (β + 1) ((m : ℂ) + 1)
      hr2).mul_left P).congr_fun hterm)
  have hpc : (1 - (r : ℂ) ^ 2) ^ (α + β + 1) * (1 - (r : ℂ) ^ 2) ^ (-α - (β + 1)) = 1 := by
    rw [← cpow_add _ _ h1r2, show α + β + 1 + (-α - (β + 1)) = 0 by ring, cpow_zero]
  rw [hint_eq, ordinaryHypergeometric_euler_transform (α + m + 1) (β + 1)
      (fun k ↦ by exact_mod_cast (show m + 1 + k ≠ 0 by omega)) hr2,
    show ((m : ℂ) + 1) - (α + m + 1) = -α by ring,
    show ((m : ℂ) + 1) - (β + 1) = (m : ℂ) - β by ring, ofReal_pow]
  dsimp only [P]; linear_combination ((r : ℂ) ^ m * ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ))
    * ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1) ((r : ℂ) ^ 2)) * hpc

/-- Explicit Fourier-coefficient formula for `z ↦ P_{\alpha,\beta}(r, \zeta)` at `0 ≤ r < 1`. -/
theorem integral_alphaBetaKernel_mul_zpow (α β : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℤ) :
    alphaBetaNormConst α β *
        ∫ ζ, alphaBetaKernel α β ((r : ℂ) * star ζ) * ζ ^ n ∂unitCircleMeasure =
      (r : ℂ) ^ n.natAbs * hypergeomKernelMode α β n ((r ^ 2 : ℝ) : ℂ) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp only [Int.natAbs_natCast, hypergeomKernelMode_nonneg α β hn, Int.toNat_natCast,
      zpow_natCast]; rw [int_abKernel_pow α β hr0 hr1 m]; ring
  · have hconj : ∫ ζ, alphaBetaKernel α β ((r : ℂ) * star ζ) * ζ ^ n ∂unitCircleMeasure =
        ∫ ζ, alphaBetaKernel β α ((r : ℂ) * star ζ) * ζ ^ (-n) ∂unitCircleMeasure := by
      rw [← integral_comp_star_unitCircleMeasure]; refine integral_congr_ae ?_
      filter_upwards [ae_mem_unitCircleSet] with ζ hζ
      rw [star_star, show (r : ℂ) * ζ = star ((r : ℂ) * star ζ) by simp, alphaBetaKernel_conj_arg,
        star_eq_inv_of_mem_unitCircleSet hζ, inv_zpow, ← zpow_neg]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
    rw [hconj, hm]; simp_rw [zpow_natCast]
    rw [alphaBetaNormConst_symm, int_abKernel_pow β α hr0 hr1 m,
      hypergeomKernelMode_neg α β (not_le.mp hn), show m = n.natAbs by omega]; ring

private lemma tendsto_hgMode_ofNat {α β : ℂ} (hαβ : IsAdmissibleParams α β) (m : ℕ) :
    Tendsto (fun r : ℝ ↦ hypergeomKernelMode α β (m : ℤ) ((r ^ 2 : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 1) := by
  simp_rw [hypergeomKernelMode_nonneg α β (Int.natCast_nonneg m), Int.toNat_natCast]
  set a := -α; set b := (m : ℂ) - β; set c := (m : ℂ) + 1
  have hc (k : ℕ) : c + k ≠ 0 := by dsimp [c]; exact_mod_cast (by omega : m + 1 + k ≠ 0)
  have hcab : 0 < (c - a - b).re := by
    rw [show c - a - b = α + β + 1 by dsimp [a, b, c]; ring, add_re, add_re, one_re]
    linarith [hαβ.neg_one_lt_re_add]
  have htend : Tendsto (fun r : ℝ ↦ ordinaryHypergeometric a b c ((r ^ 2 : ℝ) : ℂ)) (𝓝[<] 1)
      (𝓝 (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)))) := by
    refine Tendsto.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      exact (hasSum_ordinaryHypergeometric a b c (by
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]; nlinarith [hr.1, hr.2])).tsum_eq)
      ?_
    rw [← (hasSum_ordinaryHypergeometricCoefficient hc hcab).tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (summable_norm_ordinaryHypergeometricCoefficient
      hc hcab) (fun k ↦ ?_) ?_
    · have hc_mul : Continuous fun r : ℝ ↦
          ordinaryHypergeometricCoefficient a b c k * ((r ^ 2 : ℝ) : ℂ) ^ k :=
        continuous_const.mul ((continuous_ofReal.comp (continuous_pow 2)).pow k)
      simpa using (hc_mul.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr k
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (sq_nonneg r) (by nlinarith [hr.1, hr.2]))
  have hconst_prod : alphaBetaNormConst α β * ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)) *
      (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) = 1 := by
    have hG_m : Gamma ((α + 1) + m) ≠ 0 := Gamma_ne_zero fun k hk ↦
      hαβ.alpha_add_nat_add_one_ne_zero (m + k) (by push_cast; linear_combination hk)
    have hG_eq : (ascPochhammer ℂ m).eval (α + 1) * Gamma (α + 1) = Gamma ((α + 1) + m) := by
      rw [← Gamma_add_nat_div_Gamma_eq (n := m) (α + 1) (fun k hk ↦
        hαβ.alpha_add_nat_add_one_ne_zero k (by linear_combination hk)),
        div_mul_cancel₀ _ hαβ.gamma_alpha_add_one_ne_zero]
    rw [alphaBetaNormConst_def, show Gamma c = (m ! : ℂ) by dsimp [c]; rw [Gamma_nat_eq_factorial],
      show c - a - b = α + β + 1 by dsimp [a, b, c]; ring,
      show c - a = (α + 1) + m by dsimp [a, c]; ring, show c - b = β + 1 by dsimp [b, c]; ring]
    field_simp [hαβ.gamma_beta_add_one_ne_zero, hαβ.gamma_add_add_one_ne_zero, hG_m,
      m.factorial_ne_zero]; rw [← hG_eq]; ring
  simpa only [hconst_prod] using htend.const_mul
    (alphaBetaNormConst α β * ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ)))

/-- For admissible parameters `(\alpha, \beta)` and any `n : ℤ`,
`hypergeomKernelMode α β n (r^2) → 1` as `r → 1^-`. -/
theorem tendsto_hypergeomKernelMode_one {α β : ℂ} (hαβ : IsAdmissibleParams α β) (n : ℤ) :
    Tendsto (fun r : ℝ ↦ hypergeomKernelMode α β n ((r ^ 2 : ℝ) : ℂ)) (𝓝[<] 1) (𝓝 1) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn; exact tendsto_hgMode_ofNat hαβ m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
    rw [show (fun r : ℝ ↦ hypergeomKernelMode α β n ((r ^ 2 : ℝ) : ℂ)) =
        fun r : ℝ ↦ hypergeomKernelMode β α (m : ℤ) ((r ^ 2 : ℝ) : ℂ) from funext fun r ↦ by
      rw [← neg_neg n, hm, hypergeomKernelMode_neg_index] ]
    exact tendsto_hgMode_ofNat hαβ.symm m

end KernelFourierAndLimit

/-! ### Polar Calculus and Radial Fourier ODE -/

section PolarCalculusAndODE

private def abOdeOp (α β ν : ℂ) (y : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((1 - r ^ 2 : ℝ) : ℂ) * (deriv (deriv y) r + (r : ℂ)⁻¹ * deriv y r -
    ν ^ 2 * ((r : ℂ) ^ 2)⁻¹ * y r) + 2 * (α + β) * (r : ℂ) * deriv y r -
    (2 * ν * (β - α) + 4 * α * β) * y r
private def polarZ (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)
private def polarZeta (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)
private def polarE (n : ℤ) (θ : ℝ) : ℂ := Complex.exp (-(n : ℂ) * (θ : ℂ) * I)
private lemma polarZ_mem {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) : polarZ r θ ∈ openUnitDisk := by
  simpa [mem_openUnitDisk_iff, polarZ, norm_exp_ofReal_mul_I, Real.norm_eq_abs, abs_lt]
private lemma hd_polarZ_r (r θ : ℝ) : HasDerivAt (fun x : ℝ ↦ polarZ x θ) (polarZeta θ) r := by
  simpa [polarZ, polarZeta] using (ofRealCLM.hasDerivAt (x := r)).mul_const (polarZeta θ)
private lemma hd_polarZ_θ (r θ : ℝ) : HasDerivAt (fun t : ℝ ↦ polarZ r t) (I * polarZ r θ) θ :=
  (((by simpa using (ofRealCLM.hasDerivAt (x := θ)).mul_const I :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I θ).cexp.const_mul (r : ℂ)).congr_deriv
      (by dsimp only [polarZ]; ring))
private lemma contDiff_polarZ : ContDiff ℝ ⊤ (Function.uncurry polarZ) :=
  (ofRealCLM.contDiff.comp contDiff_fst).mul
    ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
private lemma cont_polarZeta : Continuous polarZeta := (continuous_ofReal.mul continuous_const).cexp
private lemma cont_polarE (n : ℤ) : Continuous (polarE n) :=
  ((continuous_const.mul continuous_ofReal).mul continuous_const).cexp
private lemma diffAt_disk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℂ → E}
    {n : WithTop ℕ∞} (hg : ContDiffOn ℝ n g openUnitDisk) (hn : n ≠ 0) {z : ℂ}
    (hz : z ∈ openUnitDisk) : DifferentiableAt ℝ g z :=
  (hg.differentiableOn hn).differentiableAt (isOpen_openUnitDisk.mem_nhds hz)

private lemma hd_int_polar (g g' : ℝ → ℝ → ℂ)
    (hg_c : ContinuousOn (Function.uncurry g) (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]))
    (hg'_c : ContinuousOn (Function.uncurry g') (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]))
    (hg' : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ θ : ℝ, HasDerivAt (fun t ↦ g t θ) (g' x θ) x)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..(2 * π), g x θ)
      (∫ θ in (0 : ℝ)..(2 * π), g' r θ) r := by
  let s := Icc ((r - 1) / 2) ((r + 1) / 2)
  have hs_sub : s ⊆ Ioo (-1 : ℝ) 1 :=
    fun _ hx ↦ ⟨by linarith [hr.1, hx.1], by linarith [hr.2, hx.2]⟩
  have hint : ∀ {h : ℝ → ℝ → ℂ}, ContinuousOn (Function.uncurry h)
      (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]) → ∀ x ∈ Ioo (-1 : ℝ) 1,
      IntervalIntegrable (h x) volume 0 (2 * π) := fun hc x hx ↦
    (hc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hθ ↦ ⟨hx, hθ⟩).intervalIntegrable
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_uIcc).bddAbove_image
    (hg'_c.mono (prod_mono hs_sub Subset.rfl)).norm
  have hs_nhds : s ∈ 𝓝 r := Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2])
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦
    max M 0) hs_nhds (Eventually.mono hs_nhds fun x hx ↦ (intervalIntegrable_iff.mp
      (hint hg_c x (hs_sub hx))).aestronglyMeasurable) (hint hg_c r hr)
    (intervalIntegrable_iff.mp (hint hg'_c r hr)).aestronglyMeasurable (ae_of_all _ fun θ hθ x hx ↦
      (hM ⟨(x, θ), ⟨hx, uIoc_subset_uIcc hθ⟩, rfl⟩).trans (le_max_left _ _))
    intervalIntegrable_const (ae_of_all _ fun θ _ x hx ↦ hg' x (hs_sub hx) θ)).2

private lemma radialCoeff_hd12 {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u openUnitDisk)
    (n : ℤ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (radialFourierCoeff u n)
      ((2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ u (polarZ r θ) (polarZeta θ) * polarE n θ) r
    ∧ HasDerivAt (deriv (radialFourierCoeff u n)) ((2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π),
      fderiv ℝ (fderiv ℝ u) (polarZ r θ) (polarZeta θ) (polarZeta θ) * polarE n θ) r := by
  let S := Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]
  let g₁ x θ := fderiv ℝ u (polarZ x θ) (polarZeta θ) * polarE n θ
  have hfd := hu.fderiv_of_isOpen (m := 1) isOpen_openUnitDisk (by norm_num)
  have hmaps : MapsTo (Function.uncurry polarZ) S openUnitDisk := fun p hp ↦ polarZ_mem hp.1 p.2
  have hζ_c : ContinuousOn _ S := (cont_polarZeta.comp continuous_snd).continuousOn
  have hE_c : ContinuousOn _ S := ((cont_polarE n).comp continuous_snd).continuousOn
  have hZ_c : ContinuousOn _ S := contDiff_polarZ.continuous.continuousOn
  have hg₁ := ((hfd.continuousOn.comp hZ_c hmaps).clm_apply hζ_c).mul hE_c
  have hd1 {x} (hx : x ∈ Ioo (-1 : ℝ) 1) :=
    ((hd_int_polar (fun x θ ↦ u (polarZ x θ) * polarE n θ) g₁
      ((hu.continuousOn.comp hZ_c hmaps).mul hE_c) hg₁ (fun t ht θ ↦
        ((diffAt_disk hu (by norm_num) (polarZ_mem ht θ)).hasFDerivAt.comp_hasDerivAt t
          (hd_polarZ_r t θ)).mul_const _) hx).const_smul ((2 * π)⁻¹ : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ radialFourierCoeff_eq_intervalIntegral u n t)
  have hev : (fun t ↦ ((2 * π)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * π), g₁ t θ) =ᶠ[𝓝 r]
      deriv (radialFourierCoeff u n) :=
    Eventually.mono (isOpen_Ioo.mem_nhds hr) fun t ht ↦ (hd1 ht).deriv.symm
  refine ⟨hd1 hr, ((hd_int_polar g₁ (fun x θ ↦ fderiv ℝ (fderiv ℝ u) (polarZ x θ) (polarZeta θ)
      (polarZeta θ) * polarE n θ) hg₁
    ((((hfd.continuousOn_fderiv_of_isOpen isOpen_openUnitDisk le_rfl).comp hZ_c hmaps).clm_apply
      hζ_c).clm_apply hζ_c |>.mul hE_c) (fun x hx θ ↦ ?_) hr).const_smul
    ((2 * π)⁻¹ : ℝ)).congr_of_eventuallyEq hev.symm⟩
  have hF : HasFDerivAt (fun y : ℂ ↦ fderiv ℝ u y (polarZeta θ))
      ((fderiv ℝ (fderiv ℝ u) (polarZ x θ)).flip (polarZeta θ)) (polarZ x θ) :=
    ((((hu.contDiffAt (isOpen_openUnitDisk.mem_nhds (polarZ_mem hx θ))).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (polarZeta θ) (polarZ x θ))).congr_fderiv (by ext v; simp)
  exact (hF.comp_hasDerivAt x (hd_polarZ_r x θ)).mul_const (polarE n θ)

private lemma lap_polar_split (B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    B ζ ζ + B (I * ζ) (I * ζ) = B 1 1 + B I I := by
  set a : ℝ := ζ.re; set b : ℝ := ζ.im
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h := normSq_eq_norm_sq ζ; rwa [hζ, one_pow, normSq_apply, ← sq, ← sq] at h
  have hlin : B (a • (1 : ℂ) + b • I) (a • (1 : ℂ) + b • I) + B ((-b) • (1 : ℂ) + a • I)
      ((-b) • (1 : ℂ) + a • I) = (a ^ 2 + b ^ 2) • B 1 1 + (a ^ 2 + b ^ 2) • B I I := by
    simp only [map_add, add_apply, map_smul, smul_apply]; rw [sq, sq]; module
  rw [show I * ζ = (-b) • (1 : ℂ) + a • I by apply Complex.ext <;> simp [a, b],
    show ζ = a • (1 : ℂ) + b • I by apply Complex.ext <;> simp [a, b],
    hlin, hab, one_smul, one_smul]

private lemma abHarmonic_polar {α β : ℂ} {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (θ : ℝ) : ((1 - r ^ 2 : ℝ) : ℂ) * (fderiv ℝ (fderiv ℝ u)
        (polarZ r θ) (polarZeta θ) (polarZeta θ) + (r : ℂ)⁻¹ * fderiv ℝ u (polarZ r θ)
        (polarZeta θ) + ((r : ℂ) ^ 2)⁻¹ * (fderiv ℝ (fderiv ℝ u) (polarZ r θ) (I * polarZ r θ)
        (I * polarZ r θ) + fderiv ℝ u (polarZ r θ) (-polarZ r θ))) + 2 * (α + β) * (r : ℂ) *
        fderiv ℝ u (polarZ r θ) (polarZeta θ) + 2 * (β - α) * I * fderiv ℝ u (polarZ r θ)
        (I * polarZ r θ) - 4 * α * β * u (polarZ r θ) = 0 := by
  have hz : polarZ r θ ∈ openUnitDisk := polarZ_mem ⟨by linarith [hr.1], hr.2⟩ θ
  have hlap0 := hu.laplacian_eq_zero hz
  rw [alphaBetaLaplacian_eq_laplacian (hu.contDiffAt hz)] at hlap0
  set z := polarZ r θ; set ζ := polarZeta θ; have hζ : ‖ζ‖ = 1 := norm_exp_ofReal_mul_I θ
  have hz_norm : ‖z‖ = r := norm_r_unit hr.1.le (mem_unitCircleSet_iff.mpr hζ)
  have hinner := (mul_eq_zero.mp (by rwa [hz_norm] at hlap0)).resolve_left
    (ofReal_ne_zero.mpr (by nlinarith [hr.1, hr.2]))
  have hlap_eq : Δ u z = fderiv ℝ (fderiv ℝ u) z ζ ζ + fderiv ℝ (fderiv ℝ u) z (I * ζ) (I * ζ) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]; dsimp only
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact (lap_polar_split (fderiv ℝ (fderiv ℝ u) z) hζ).symm
  have hpolar_lap : fderiv ℝ (fderiv ℝ u) z ζ ζ + (r : ℂ)⁻¹ * fderiv ℝ u z ζ +
      ((r : ℂ) ^ 2)⁻¹ * (fderiv ℝ (fderiv ℝ u) z (I * z) (I * z) + fderiv ℝ u z (-z)) = Δ u z := by
    rw [show I * z = r • (I * ζ) by simp [z, ζ, polarZ, polarZeta, real_smul]; ring,
      show -z = (-r) • ζ by simp [z, ζ, polarZ, polarZeta, real_smul] ]
    simp only [map_smul, smul_apply]; simp only [real_smul]; rw [hlap_eq]
    field_simp [ofReal_ne_zero.mpr hr.1.ne']; push_cast; ring
  have hw1 : (r : ℂ) * fderiv ℝ u z ζ =
      z * planarWirtingerDeriv u z + star z * planarWirtingerDerivBar u z := by
    rw [show (r : ℂ) * fderiv ℝ u z ζ = fderiv ℝ u z z by
        rw [← real_smul, ← map_smul, real_smul]; rfl,
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, ← starRingEnd_apply]; ring
  have hw2 : fderiv ℝ u z (I * z) =
      I * (z * planarWirtingerDeriv u z - star z * planarWirtingerDerivBar u z) := by
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, map_mul,
      conj_I, ← starRingEnd_apply]; ring
  have hI2 : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  rw [hpolar_lap, mul_assoc (2 * (α + β)), hw1, hw2]
  linear_combination 4 * hinner +
    (2 * (β - α) * (z * planarWirtingerDeriv u z - star z * planarWirtingerDerivBar u z)) * hI2

private lemma int_deriv_polarE {f f' : ℝ → ℂ} (n : ℤ)
    (hf : ∀ θ : ℝ, HasDerivAt f (f' θ) θ) (hf' : Continuous f') (hper : f (2 * π) = f 0) :
    ∫ θ in (0 : ℝ)..(2 * π), f' θ * polarE n θ =
      I * (n : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), f θ * polarE n θ := by
  have hE_d : ∀ θ : ℝ, HasDerivAt (polarE n) (-(n : ℂ) * I * polarE n θ) θ := fun θ ↦
    ((((ofRealCLM.hasDerivAt (x := θ)).const_mul (-(n : ℂ))).mul_const I).cexp).congr_deriv
      (by dsimp only [polarE]; simp [ofRealCLM_apply]; ring)
  have hE_per : polarE n (2 * π) = polarE n 0 := by
    dsimp only [polarE]
    rw [show -(n : ℂ) * ((2 * π : ℝ) : ℂ) * I = ((-n : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, ofReal_zero, mul_zero, zero_mul, exp_zero]
  have hf_c := continuous_iff_continuousAt.mpr fun θ ↦ (hf θ).continuousAt
  have h := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := 2 * π)
    (fun θ _ ↦ hf θ) (fun θ _ ↦ hE_d θ) (hf'.intervalIntegrable (μ := volume) 0 (2 * π))
    ((continuous_const.mul (cont_polarE n)).intervalIntegrable (μ := volume) 0 (2 * π))
  have hadd := intervalIntegral.integral_add (f := fun θ ↦ f' θ * polarE n θ)
    (g := fun θ ↦ f θ * (-(n : ℂ) * I * polarE n θ))
    ((hf'.mul (cont_polarE n)).intervalIntegrable (μ := volume) 0 (2 * π))
    ((hf_c.mul (continuous_const.mul (cont_polarE n))).intervalIntegrable (μ := volume) 0 (2 * π))
  rw [show f (2 * π) * polarE n (2 * π) - f 0 * polarE n 0 = 0 by rw [hper, hE_per, sub_self],
    hadd] at h
  have h2 : ∫ θ in (0 : ℝ)..(2 * π), f θ * (-(n : ℂ) * I * polarE n θ) =
      -(I * (n : ℂ)) * ∫ θ in (0 : ℝ)..(2 * π), f θ * polarE n θ := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
  linear_combination h - h2

private lemma radCoeff_ode {α β : ℂ} {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u) (n : ℤ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : abOdeOp α β (n : ℂ) (radialFourierCoeff u n) r = 0 := by
  have hr_mem : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  obtain ⟨hd1, hd2⟩ := radialCoeff_hd12 hu.contDiffOn n hr_mem
  have hfd := hu.contDiffOn.fderiv_of_isOpen (m := 1) isOpen_openUnitDisk (by norm_num)
  have hpz : Continuous fun θ : ℝ ↦ polarZ r θ :=
    contDiff_polarZ.continuous.comp (continuous_const.prodMk continuous_id)
  have hDu := hfd.continuousOn.comp_continuous hpz fun θ ↦ polarZ_mem hr_mem θ
  have hD2u := (hfd.continuousOn_fderiv_of_isOpen isOpen_openUnitDisk le_rfl).comp_continuous
    hpz fun θ ↦ polarZ_mem hr_mem θ
  let U θ := u (polarZ r θ); let Ur θ := fderiv ℝ u (polarZ r θ) (polarZeta θ)
  let Uθ θ := fderiv ℝ u (polarZ r θ) (I * polarZ r θ)
  let Urr θ := fderiv ℝ (fderiv ℝ u) (polarZ r θ) (polarZeta θ) (polarZeta θ)
  let Uθθ θ := fderiv ℝ (fderiv ℝ u) (polarZ r θ) (I * polarZ r θ) (I * polarZ r θ) +
    fderiv ℝ u (polarZ r θ) (-polarZ r θ)
  have hU_d : ∀ θ, HasDerivAt U (Uθ θ) θ := fun θ ↦
    (diffAt_disk hu.contDiffOn (by norm_num) (polarZ_mem hr_mem θ)).hasFDerivAt.comp_hasDerivAt
      θ (hd_polarZ_θ r θ)
  have hUθ_d : ∀ θ, HasDerivAt Uθ (Uθθ θ) θ := fun θ ↦
    ((diffAt_disk hfd one_ne_zero (polarZ_mem hr_mem θ)).hasFDerivAt.comp_hasDerivAt θ
      (hd_polarZ_θ r θ)).clm_apply
      (((hd_polarZ_θ r θ).const_mul I).congr_deriv (by rw [← mul_assoc, I_mul_I, neg_one_mul]))
  have hper : polarZ r (2 * π) = polarZ r 0 := by simp [polarZ, exp_two_pi_mul_I]
  have hUθ_c : Continuous Uθ := hDu.clm_apply (continuous_const.mul hpz)
  have hUθθ_c : Continuous Uθθ := ((hD2u.clm_apply (continuous_const.mul hpz)).clm_apply
    (continuous_const.mul hpz)).add (hDu.clm_apply hpz.neg)
  have hibp1 := int_deriv_polarE n hU_d hUθ_c (by simp [U, hper])
  have hI2 : I ^ 2 + 1 = 0 := by rw [I_sq]; ring
  have hibp2 : ∫ θ in (0 : ℝ)..(2 * π), Uθθ θ * polarE n θ =
      -(n : ℂ) ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), U θ * polarE n θ := by
    rw [int_deriv_polarE n hUθ_d hUθθ_c (by simp [Uθ, hper]), hibp1]
    linear_combination ((n : ℂ) ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), U θ * polarE n θ) * hI2
  have ih {g : ℝ → ℂ} (hg : Continuous g) (c : ℂ) :
      IntervalIntegrable (fun θ ↦ c * (g θ * polarE n θ)) volume 0 (2 * π) :=
    ((hg.mul (cont_polarE n)).intervalIntegrable (μ := volume) 0 (2 * π)).const_mul c
  have hUrr_c : Continuous Urr := (hD2u.clm_apply cont_polarZeta).clm_apply cont_polarZeta
  have hUr_c : Continuous Ur := hDu.clm_apply cont_polarZeta
  have hU_c : Continuous U := hu.continuousOn.comp_continuous hpz fun θ ↦ polarZ_mem hr_mem θ
  have hpt_zero : ∫ θ in (0 : ℝ)..(2 * π), (((1 - r ^ 2 : ℝ) : ℂ) * (Urr θ * polarE n θ) +
      (((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ)⁻¹ + 2 * (α + β) * (r : ℂ)) * (Ur θ * polarE n θ) +
      ((1 - r ^ 2 : ℝ) : ℂ) * ((r : ℂ) ^ 2)⁻¹ * (Uθθ θ * polarE n θ) +
      2 * (β - α) * I * (Uθ θ * polarE n θ) - (4 * α * β) * (U θ * polarE n θ)) = 0 := by
    refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans intervalIntegral.integral_zero
    have hpw := congrArg (· * polarE n θ) (abHarmonic_polar hu hr θ)
    rw [zero_mul] at hpw; linear_combination hpw
  rw [intervalIntegral.integral_sub ((((ih hUrr_c _).add (ih hUr_c _)).add (ih hUθθ_c _)).add
      (ih hUθ_c _)) (ih hU_c _), intervalIntegral.integral_add (((ih hUrr_c _).add
      (ih hUr_c _)).add (ih hUθθ_c _)) (ih hUθ_c _), intervalIntegral.integral_add
      ((ih hUrr_c _).add (ih hUr_c _)) (ih hUθθ_c _),
    intervalIntegral.integral_add (ih hUrr_c _) (ih hUr_c _)] at hpt_zero
  simp only [intervalIntegral.integral_const_mul] at hpt_zero; rw [hibp1, hibp2] at hpt_zero
  replace hpt_zero := congr_arg (fun z : ℂ ↦ (((2 * π)⁻¹ : ℝ) : ℂ) * z) hpt_zero
  rw [mul_zero] at hpt_zero; dsimp only [abOdeOp]
  rw [radialFourierCoeff_eq_intervalIntegral u n r, hd1.deriv, hd2.deriv, real_smul, real_smul,
    real_smul]; dsimp only [U, Ur, Urr, polarZ, polarZeta, polarE] at hpt_zero ⊢
  linear_combination hpt_zero - ((((2 * π)⁻¹ : ℝ) : ℂ) * (2 * (n : ℂ) * (β - α) * ∫ θ in
    (0 : ℝ)..(2 * π), u ((r : ℂ) * cexp ((θ : ℂ) * I)) * cexp (-(n : ℂ) * (θ : ℂ) * I))) * hI2

end PolarCalculusAndODE

/-! ### Hypergeometric Mode ODE and Uniqueness -/

section HypergeometricODEUniqueness

private abbrev TwiceDiffIoo (y : ℝ → ℂ) : Prop :=
  ∀ r ∈ Ioo (-1 : ℝ) 1, HasDerivAt y (deriv y r) r ∧ HasDerivAt (deriv y) (deriv (deriv y) r) r
private lemma hg_hc (m k : ℕ) : ((m : ℂ) + 1) + k ≠ 0 := by
  exact_mod_cast (show m + 1 + k ≠ 0 by omega)
private lemma sq_norm_lt1 {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) : ‖((r ^ 2 : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]; nlinarith [hr.1, hr.2]
private def hgModeF (α β : ℂ) (m : ℕ) : ℂ → ℂ :=
  ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1)
private def radBase (α β : ℂ) (m : ℕ) (r : ℝ) : ℂ := (r : ℂ) ^ m * hgModeF α β m ((r ^ 2 : ℝ) : ℂ)
private def radBaseD (α β : ℂ) (m : ℕ) (r : ℝ) : ℂ :=
  (m : ℂ) * (r : ℂ) ^ (m - 1) * hgModeF α β m ((r ^ 2 : ℝ) : ℂ) +
    2 * (r : ℂ) ^ (m + 1) * deriv (hgModeF α β m) ((r ^ 2 : ℝ) : ℂ)

private lemma hgModeF_sq_hd (α β : ℂ) (m : ℕ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ hgModeF α β m ((x ^ 2 : ℝ) : ℂ))
      (deriv (hgModeF α β m) ((r : ℂ) ^ 2) * (2 * (r : ℂ))) r := by
  have hd := hasDerivAt_ordinaryHypergeometric (-α) ((m : ℂ) - β) (hg_hc m)
    (by simpa using sq_norm_lt1 hr : ‖(r : ℂ) ^ 2‖ < 1)
  simpa only [ofReal_pow] using
    (hd.deriv ▸ hd).comp r (by simpa [two_mul] using (hasDerivAt_pow 2 (r : ℂ)).comp_ofReal)

private lemma radBase_hd (α β : ℂ) (m : ℕ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (radBase α β m) (radBaseD α β m r) r := by
  refine (((by simpa using (hasDerivAt_pow m (r : ℂ)).comp_ofReal :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ m) _ r).mul (hgModeF_sq_hd α β m hr)).congr_deriv ?_)
  dsimp only [radBaseD]; push_cast; rw [pow_succ]; ring

private lemma radBase_hd2 (α β : ℂ) (m : ℕ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (radBase α β m))
      ((m : ℂ) * ((m - 1 : ℕ) : ℂ) * (r : ℂ) ^ (m - 2) * hgModeF α β m ((r ^ 2 : ℝ) : ℂ) +
        (4 * (m : ℂ) + 2) * (r : ℂ) ^ m * deriv (hgModeF α β m) ((r ^ 2 : ℝ) : ℂ) +
        4 * (r : ℂ) ^ (m + 2) * deriv (deriv (hgModeF α β m)) ((r ^ 2 : ℝ) : ℂ)) r := by
  have hr2 : ‖(r : ℂ) ^ 2‖ < 1 := by simpa using sq_norm_lt1 hr
  have hev : deriv (hgModeF α β m) =ᶠ[𝓝 ((r : ℂ) ^ 2)] fun w ↦ (-α) * ((m : ℂ) - β) /
      ((m : ℂ) + 1) * ordinaryHypergeometric (-α + 1) ((m : ℂ) - β + 1) ((m : ℂ) + 1 + 1) w := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hr2)] with w hw
    exact deriv_ordinaryHypergeometric (-α) ((m : ℂ) - β) (hg_hc m) (mem_ball_zero_iff.mp hw)
  have hF1_d : HasDerivAt (deriv (hgModeF α β m))
      (deriv (deriv (hgModeF α β m)) ((r : ℂ) ^ 2)) ((r : ℂ) ^ 2) := by
    have h1 := ((hasDerivAt_ordinaryHypergeometric (-α + 1) ((m : ℂ) - β + 1) (fun k ↦ by
      exact_mod_cast (show m + 1 + 1 + k ≠ 0 by omega)) hr2).const_mul ((-α) * ((m : ℂ) - β) /
      ((m : ℂ) + 1))).congr_of_eventuallyEq hev
    exact h1.deriv ▸ h1
  have hF1_r : HasDerivAt (fun x : ℝ ↦ deriv (hgModeF α β m) ((x ^ 2 : ℝ) : ℂ))
      (deriv (deriv (hgModeF α β m)) ((r : ℂ) ^ 2) * (2 * (r : ℂ))) r := by
    simpa only [Function.comp_def, ofReal_pow] using
      hF1_d.comp r (by simpa [two_mul] using (hasDerivAt_pow 2 (r : ℂ)).comp_ofReal)
  have hm1 := ((hasDerivAt_pow (m - 1) (r : ℂ)).comp_ofReal).const_mul (m : ℂ)
  have hm2 := ((hasDerivAt_pow (m + 1) (r : ℂ)).comp_ofReal).const_mul (2 : ℂ)
  refine (((hm1.mul (hgModeF_sq_hd α β m hr)).add (hm2.mul hF1_r)).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds hr) fun x hx ↦ (radBase_hd α β m hx).deriv)).congr_deriv
    ?_
  have hpow_m : (m : ℂ) * (r : ℂ) ^ (m - 1) * (2 * (r : ℂ)) = 2 * (m : ℂ) * (r : ℂ) ^ m := by
    cases m with | zero => simp | succ k => rw [Nat.succ_sub_one, pow_succ']; ring
  simp only [Nat.sub_sub]; push_cast
  linear_combination (deriv (hgModeF α β m) ((r : ℂ) ^ 2)) * hpow_m +
    (2 * deriv (deriv (hgModeF α β m)) ((r : ℂ) ^ 2)) *
      (by rw [pow_succ _ (m + 1)]; ring : (r : ℂ) ^ (m + 1) * (2 * (r : ℂ)) = 2 * (r : ℂ) ^ (m + 2))

private lemma radBase_ode (α β : ℂ) (m : ℕ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    abOdeOp α β (m : ℂ) (radBase α β m) r = 0 := by
  have hr_mem : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
  have hode := ordinaryHypergeometric_ode (-α) ((m : ℂ) - β) (hg_hc m) (sq_norm_lt1 hr_mem)
  dsimp only [abOdeOp]; rw [(radBase_hd α β m hr_mem).deriv, (radBase_hd2 α β m hr_mem).deriv]
  dsimp only [radBase, radBaseD, hgModeF] at *
  have hm1_mul : (r : ℂ) * ((m : ℂ) * (r : ℂ) ^ (m - 1)) = (m : ℂ) * (r : ℂ) ^ m := by
    cases m with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one, mul_left_comm (r : ℂ), ← pow_succ']
  have hm2_mul : (r : ℂ) ^ 2 * ((m : ℂ) * ((m - 1 : ℕ) : ℂ) * (r : ℂ) ^ (m - 2)) =
      (m : ℂ) * ((m : ℂ) - 1) * (r : ℂ) ^ m := match m with
    | 0 | 1 => by simp
    | k + 2 => by rw [show k + 2 - 2 = k by omega,
        show ((k + 2 - 1 : ℕ) : ℂ) = ((k + 2 : ℕ) : ℂ) - 1 by push_cast; ring,
        mul_left_comm ((r : ℂ) ^ 2), ← pow_add, add_comm 2 k]
  apply mul_left_cancel₀ (pow_ne_zero 2 hr_ne); rw [mul_zero]; push_cast at hode ⊢
  field_simp [hr_ne]; linear_combination 4 * (r : ℂ) ^ (m + 2) * hode +
    (1 - (r : ℂ) ^ 2) * ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1) ((r : ℂ) ^ 2) *
      hm2_mul + ((1 - (r : ℂ) ^ 2) + 2 * (α + β) * (r : ℂ) ^ 2) *
      ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1) ((r : ℂ) ^ 2) * hm1_mul

private lemma wronskian_zero {α β : ℂ} {m : ℕ} {y₁ y₂ : ℝ → ℂ} (hy₁ : TwiceDiffIoo y₁)
    (hy₂ : TwiceDiffIoo y₂) (hy₁_ode : ∀ r ∈ Ioo (0 : ℝ) 1, abOdeOp α β (m : ℂ) y₁ r = 0)
    (hy₂_ode : ∀ r ∈ Ioo (0 : ℝ) 1, abOdeOp α β (m : ℂ) y₂ r = 0) :
    ∀ r ∈ Ioo (0 : ℝ) 1, y₁ r * deriv y₂ r - deriv y₁ r * y₂ r = 0 := by
  let W (r : ℝ) := y₁ r * deriv y₂ r - deriv y₁ r * y₂ r
  let μ (r : ℝ) := (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) ^ (-(α + β))
  have hμW_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x ↦ μ x * W x) 0 r := fun r hr ↦ by
    have hr_mem : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h1r2_ne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1r2_pos.ne'
    have hpow_x := ((hasStrictDerivAt_cpow_const (c := -(α + β))
      (ofReal_mem_slitPlane.mpr h1r2_pos)).hasDerivAt).comp r (by
        simpa [ofReal_sub, ofReal_pow] using ((hasDerivAt_pow 2 (r : ℂ)).comp_ofReal.const_sub 1) :
        HasDerivAt (fun x : ℝ ↦ ((1 - x ^ 2 : ℝ) : ℂ)) (-2 * (r : ℂ)) r)
    have hμ_d : HasDerivAt μ
        (((r : ℂ)⁻¹ + 2 * (α + β) * (r : ℂ) / ((1 - r ^ 2 : ℝ) : ℂ)) * μ r) r := by
      refine (ofRealCLM.hasDerivAt.mul hpow_x).congr_deriv ?_; dsimp only [μ, Function.comp_def]
      have hcp := (cpow_add (-(α + β) - 1) 1 h1r2_ne).symm
      rw [show (-(α + β) - 1 + 1 : ℂ) = -(α + β) by ring, cpow_one] at hcp
      simp only [ofRealCLM_apply, ofReal_one]
      rw [← hcp]; field_simp [ofReal_ne_zero.mpr hr.1.ne', h1r2_ne]
    have hW_d : HasDerivAt W (y₁ r * deriv (deriv y₂) r - deriv (deriv y₁) r * y₂ r) r :=
      ((((hy₁ r hr_mem).1.mul (hy₂ r hr_mem).2).sub
        ((hy₁ r hr_mem).2.mul (hy₂ r hr_mem).1))).congr_deriv (by ring)
    have hW_ode : ((1 - r ^ 2 : ℝ) : ℂ) * (y₁ r * deriv (deriv y₂) r - deriv (deriv y₁) r * y₂ r) =
        -(((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ)⁻¹ + 2 * (α + β) * (r : ℂ)) * W r := by
      have hdiff := congr_arg₂ (fun a b ↦ y₁ r * a - y₂ r * b) (hy₂_ode r hr) (hy₁_ode r hr)
      dsimp only [W, abOdeOp] at hdiff ⊢; linear_combination hdiff
    refine (hμ_d.mul hW_d).congr_deriv ?_; apply mul_left_cancel₀ h1r2_ne; rw [mul_zero]
    have hmul : ((1 - r ^ 2 : ℝ) : ℂ) * (((r : ℂ)⁻¹ + 2 * (α + β) * (r : ℂ) /
        ((1 - r ^ 2 : ℝ) : ℂ)) * μ r) = (((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ)⁻¹ +
        2 * (α + β) * (r : ℂ)) * μ r := by
      rw [← mul_assoc, mul_add, mul_div_cancel₀ _ h1r2_ne, mul_assoc]
    linear_combination W r * hmul + μ r * hW_ode
  intro r hr; have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hμW_c : ContinuousAt (fun x ↦ μ x * W x) 0 :=
    (ofRealCLM.continuous.continuousAt.mul (((hasStrictDerivAt_cpow_const (c := -(α + β))
      (Or.inl (by norm_num : (0 : ℝ) < (1 : ℂ).re))).hasDerivAt.differentiableAt.continuousAt)
      |>.comp_of_eq (continuous_ofReal.comp (continuous_const.sub
      (continuous_pow 2))).continuousAt (by simp))).mul
    (((hy₁ 0 h0).1.continuousAt.mul (hy₂ 0 h0).2.continuousAt).sub
      ((hy₁ 0 h0).2.continuousAt.mul (hy₂ 0 h0).1.continuousAt))
  exact (mul_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact (isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 1).isPreconnected
      (fun t ht ↦ (hμW_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hμW_deriv t ht).deriv) hx hr).symm))
    (by simpa [μ] using hμW_c.tendsto.mono_left nhdsWithin_le_nhds))).resolve_left
    (mul_ne_zero (ofReal_ne_zero.mpr hr.1.ne')
      (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (by nlinarith [hr.1, hr.2])))))

private lemma ode_zero_Ioo {α β : ℂ} {m : ℕ} {w : ℝ → ℂ} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hw0 : w t₀ = 0) (hdw0 : deriv w t₀ = 0) (hw_d : TwiceDiffIoo w)
    (hw_ode : ∀ r ∈ Ioo (0 : ℝ) 1, abOdeOp α β (m : ℂ) w r = 0) :
    ∀ r ∈ Ioo (0 : ℝ) 1, w r = 0 := fun r hr ↦ by
  set a := min (r / 2) (t₀ / 2); set b := max ((r + 1) / 2) ((t₀ + 1) / 2)
  have ha_pos : 0 < a := lt_min (half_pos hr.1) (half_pos ht₀.1)
  have hb_lt1 : b < 1 := max_lt (by linarith [hr.2]) (by linarith [ht₀.2])
  let A (t : ℝ) := -((t : ℂ)⁻¹ + 2 * (α + β) * (t : ℂ) / ((1 - t ^ 2 : ℝ) : ℂ))
  let B (t : ℝ) :=
    (m : ℂ) ^ 2 / (t : ℂ) ^ 2 + (2 * (m : ℂ) * (β - α) + 4 * α * β) / ((1 - t ^ 2 : ℝ) : ℂ)
  let vf (t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := (p.2, A t * p.2 + B t * p.1)
  have ht_ne : ∀ t ∈ Icc a b, (t : ℂ) ≠ 0 :=
    fun _ ht ↦ ofReal_ne_zero.mpr (lt_of_lt_of_le ha_pos ht.1).ne'
  have h1t2_ne : ∀ t ∈ Icc a b, ((1 - t ^ 2 : ℝ) : ℂ) ≠ 0 := fun t ht ↦ ofReal_ne_zero.mpr
    (by have := lt_of_lt_of_le ha_pos ht.1; have := lt_of_le_of_lt ht.2 hb_lt1; nlinarith)
  have hden_c : Continuous fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_const.sub (continuous_pow 2))
  have hA_cont : ContinuousOn (fun t : ℝ ↦ ‖A t‖) (Icc a b) :=
    (((continuous_ofReal.continuousOn.inv₀ ht_ne).add
      ((continuousOn_const.mul continuous_ofReal.continuousOn).div
        hden_c.continuousOn h1t2_ne)).neg).norm
  have hB_cont : ContinuousOn (fun t : ℝ ↦ ‖B t‖) (Icc a b) :=
    ((continuousOn_const.div (continuous_ofReal.pow 2).continuousOn
        fun t ht ↦ pow_ne_zero 2 (ht_ne t ht)).add
      (continuousOn_const.div hden_c.continuousOn h1t2_ne)).norm
  obtain ⟨M_A, hMA⟩ := isCompact_Icc.bddAbove_image hA_cont
  obtain ⟨M_B, hMB⟩ := isCompact_Icc.bddAbove_image hB_cont
  let K : NNReal := ⟨max 1 (max M_A 0 + max M_B 0), by positivity⟩
  have hK_lip : ∀ t ∈ Ioo a b, LipschitzOnWith K (vf t) univ := fun t ht ↦
    LipschitzOnWith.of_dist_le_mul fun p _ q _ ↦ by
      have hA_bd : ‖A t‖ ≤ max M_A 0 :=
        le_trans (hMA ⟨t, Ioo_subset_Icc_self ht, rfl⟩) (le_max_left M_A 0)
      have hB_bd : ‖B t‖ ≤ max M_B 0 :=
        le_trans (hMB ⟨t, Ioo_subset_Icc_self ht, rfl⟩) (le_max_left M_B 0)
      rw [Prod.dist_eq]; refine max_le ((le_max_right (dist p.1 q.1) _).trans ((one_mul
        (dist p q)).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_left 1 _) dist_nonneg))) ?_
      rw [dist_eq_norm, show A t * p.2 + B t * p.1 - (A t * q.2 + B t * q.1) =
        A t * (p.2 - q.2) + B t * (p.1 - q.1) by ring]
      refine (norm_add_le _ _).trans ?_; simp only [norm_mul, ← dist_eq_norm]
      exact (add_le_add (mul_le_mul hA_bd (le_max_right _ _) dist_nonneg (by positivity))
        (mul_le_mul hB_bd (le_max_left _ _) dist_nonneg (by positivity))).trans
        (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity))
  have hw_sol : ∀ t ∈ Ioo a b, HasDerivAt (fun x ↦ (w x, deriv w x)) (vf t (w t, deriv w t)) t :=
    fun t ht ↦ by
    have ht01 : t ∈ Ioo 0 1 := ⟨lt_trans ha_pos ht.1, lt_trans ht.2 hb_lt1⟩
    have h1t2_ne_t : (1 - (t : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (show 1 - t ^ 2 ≠ 0 by nlinarith [ht01.1, ht01.2])
    have hode := hw_ode t ht01; dsimp only [abOdeOp] at hode
    refine (hw_d t ⟨by linarith [ht01.1], ht01.2⟩).1.prodMk
      ((hw_d t ⟨by linarith [ht01.1], ht01.2⟩).2.congr_deriv ?_)
    apply mul_left_cancel₀ h1t2_ne_t; dsimp only [vf, A, B]; push_cast at hode ⊢
    rw [div_eq_mul_inv ((m : ℂ) ^ 2)]
    linear_combination hode + deriv w t * mul_div_cancel₀ (2 * (α + β) * (t : ℂ)) h1t2_ne_t -
      w t * mul_div_cancel₀ (2 * (m : ℂ) * (β - α) + 4 * α * β) h1t2_ne_t
  exact congrArg Prod.fst (ODE_solution_unique_of_mem_Ioo hK_lip
    ⟨lt_of_le_of_lt (min_le_right _ _) (half_lt_self ht₀.1),
      lt_of_lt_of_le (by linarith [ht₀.2]) (le_max_right _ _)⟩
    (fun t ht ↦ ⟨hw_sol t ht, mem_univ _⟩) (fun t _ ↦ ⟨(hasDerivAt_const t ((0 : ℂ), (0 : ℂ)))
      |>.congr_deriv (by ext <;> simp [vf]), mem_univ _⟩) (Prod.ext hw0 hdw0)
    ⟨lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr.1),
      lt_of_lt_of_le (by linarith [hr.2]) (le_max_left _ _)⟩)

private lemma radialCoeff_ab_ofNat {α β : ℂ} (hαβ : IsAdmissibleParams α β) {u : ℂ → ℂ}
    (hu : IsAlphaBetaHarmonic α β u) (m : ℕ) : ∃ d : ℂ, ∀ r ∈ Ico (0 : ℝ) 1,
      radialFourierCoeff u (m : ℤ) r =
        d * (r : ℂ) ^ m * hypergeomKernelMode α β (m : ℤ) ((r ^ 2 : ℝ) : ℂ) := by
  let c := radialFourierCoeff u (m : ℤ); let v := radBase α β m
  have hc_fd : TwiceDiffIoo c := fun r hr ↦
    let ⟨h1, h2⟩ := radialCoeff_hd12 hu.contDiffOn (m : ℤ) hr; ⟨h1.deriv ▸ h1, h2.deriv ▸ h2⟩
  have hv_fd : TwiceDiffIoo v := fun r hr ↦
    let h1 := radBase_hd α β m hr; let h2 := radBase_hd2 α β m hr; ⟨h1.deriv ▸ h1, h2.deriv ▸ h2⟩
  have hW := wronskian_zero hv_fd hc_fd (fun r hr ↦ radBase_ode α β m hr)
    (fun r hr ↦ by simpa only [Int.cast_natCast] using radCoeff_ode hu (m : ℤ) hr)
  have hg_cont : ContinuousAt (fun r : ℝ ↦ hgModeF α β m ((r ^ 2 : ℝ) : ℂ)) 0 :=
    ((hasDerivAt_ordinaryHypergeometric (-α) ((m : ℂ) - β) (hg_hc m)
      (by simp : ‖(0 : ℂ)‖ < 1)).continuousAt).comp_of_eq
      (continuous_ofReal.comp (continuous_pow 2)).continuousAt (by simp)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (hg_cont.tendsto.eventually_ne (by simp [hgModeF] : hgModeF α β m (((0 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0))
  set δ₀ := min (δ / 2) (1 / 2); have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (by norm_num)
  have hδ₀_lt1 : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hv_ne : ∀ r ∈ Ioo 0 δ₀, v r ≠ 0 := fun r hr ↦
    mul_ne_zero (pow_ne_zero m (ofReal_ne_zero.mpr hr.1.ne')) (hδ_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact lt_of_lt_of_le hr.2 (le_trans (min_le_left _ _) (half_lt_self hδ_pos).le)))
  obtain ⟨C₀, hC₀'⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 δ₀).isPreconnected
    (fun r hr ↦ ((hc_fd r ⟨by linarith [hr.1], lt_trans hr.2 hδ₀_lt1⟩).1.div
      (hv_fd r ⟨by linarith [hr.1], lt_trans hr.2 hδ₀_lt1⟩).1
      (hv_ne r hr)).differentiableAt.differentiableWithinAt) fun r hr ↦ by
    have hr01 : r ∈ Ioo 0 1 := ⟨hr.1, lt_trans hr.2 hδ₀_lt1⟩
    rw [Pi.zero_apply, ((hc_fd r ⟨by linarith [hr.1], hr01.2⟩).1.div
      (hv_fd r ⟨by linarith [hr.1], hr01.2⟩).1 (hv_ne r hr)).deriv, div_eq_zero_iff]
    exact Or.inl (by linear_combination hW r hr01)
  have hC₀ {r} (hr : r ∈ Ioo 0 δ₀) := (div_eq_iff (hv_ne r hr)).mp (hC₀' r hr)
  let w r := c r - C₀ * v r; set t₀ := δ₀ / 2
  have ht₀_mem : t₀ ∈ Ioo 0 δ₀ := ⟨half_pos hδ₀_pos, half_lt_self hδ₀_pos⟩
  have hw_d1 : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt w (deriv c s - C₀ * deriv v s) s :=
    fun s hs ↦ (hc_fd s hs).1.sub ((hv_fd s hs).1.const_mul C₀)
  have hw_d2 : ∀ s ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (deriv w) (deriv (deriv c) s - C₀ * deriv (deriv v) s) s :=
    fun s hs ↦ ((hc_fd s hs).2.sub ((hv_fd s hs).2.const_mul C₀)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds hs) fun x hx ↦ (hw_d1 x hx).deriv)
  have hw_Ioo : ∀ r ∈ Ioo 0 1, c r = C₀ * v r := fun r hr ↦ sub_eq_zero.mp <|
    ode_zero_Ioo (α := α) (β := β) (m := m) (w := w) ⟨ht₀_mem.1, lt_trans ht₀_mem.2 hδ₀_lt1⟩
      (by rw [show w t₀ = c t₀ - C₀ * v t₀ from rfl, hC₀ ht₀_mem, sub_self])
      (by have hev : w =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℂ) := Eventually.mono
            (isOpen_Ioo.mem_nhds ht₀_mem) fun s hs ↦ by
              change c s - C₀ * v s = 0; rw [hC₀ hs, sub_self]
          rw [hev.deriv_eq]; exact deriv_const t₀ (0 : ℂ))
      (fun s hs ↦ ⟨(hw_d1 s hs).deriv ▸ hw_d1 s hs, (hw_d2 s hs).deriv ▸ hw_d2 s hs⟩)
      (fun s hs ↦ by
        have hm : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
        have hc_ode := radCoeff_ode hu (m : ℤ) hs; have hv_ode := radBase_ode α β m hs
        dsimp only [abOdeOp] at hc_ode hv_ode ⊢; rw [(hw_d1 s hm).deriv, (hw_d2 s hm).deriv]
        push_cast at hc_ode hv_ode ⊢; linear_combination hc_ode - C₀ * hv_ode) r hr
  have hw_Ico : ∀ r ∈ Ico (0 : ℝ) 1, c r = C₀ * v r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hpos
    · have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      exact tendsto_nhds_unique ((hc_fd 0 h0).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (((hv_fd 0 h0).1.continuousAt.const_mul C₀).tendsto.mono_left nhdsWithin_le_nhds |>.congr'
          (Eventually.mono (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
            fun r hr ↦ (hw_Ioo r hr).symm))
    · exact hw_Ioo r ⟨hpos, hr.2⟩
  let K₀ := alphaBetaNormConst α β * ((ascPochhammer ℂ m).eval (α + 1) / (m ! : ℂ))
  have hK₀_ne : K₀ ≠ 0 := mul_ne_zero (alphaBetaNormConst_ne_zero hαβ) (div_ne_zero (fun h0 ↦ by
    rw [ascPochhammer_eval_eq_zero_iff] at h0; obtain ⟨k, _, hk⟩ := h0
    exact hαβ.alpha_add_nat_add_one_ne_zero k (by linear_combination hk))
    (Nat.cast_ne_zero.mpr m.factorial_ne_zero))
  refine ⟨C₀ / K₀, fun r hr ↦ ?_⟩; change c r = _
  rw [hw_Ico r hr, hypergeomKernelMode_nonneg α β (Int.natCast_nonneg m), Int.toNat_natCast]
  dsimp only [v, radBase, hgModeF]
  rw [mul_assoc, mul_left_comm ((r : ℂ) ^ m), ← mul_assoc (C₀ / K₀), div_mul_cancel₀ _ hK₀_ne]

/-- **Radial Fourier mode ODE uniqueness (`Theorem \ref{ReprLp}`, `main.tex:368-371`)**:
for admissible parameters `(\alpha, \beta)`, any `u \in h_{\alpha,\beta}(\mathbb{D})`, and
any `n : ℤ`, there exists `d : ℂ` such that for all `0 ≤ r < 1`,
`radialFourierCoeff u n r = d * r^{|n|} * hypergeomKernelMode α β n (r^2)`. -/
theorem radialFourierCoeff_alphaBetaHarmonic_eq {α β : ℂ} (hαβ : IsAdmissibleParams α β)
    {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u) (n : ℤ) :
    ∃ d : ℂ, ∀ r ∈ Set.Ico (0 : ℝ) 1, radialFourierCoeff u n r =
      d * (r : ℂ) ^ n.natAbs * hypergeomKernelMode α β n ((r ^ 2 : ℝ) : ℂ) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simpa only [Int.natAbs_natCast] using radialCoeff_ab_ofNat hαβ hu m
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
    obtain ⟨d, hd⟩ := radialCoeff_ab_ofNat hαβ.symm hu.comp_conj m
    refine ⟨d, fun r hr ↦ ?_⟩
    rw [← radialFourierCoeff_comp_conj u n r, hm, hd r hr, ← hm,
      hypergeomKernelMode_neg_index β α n, show m = n.natAbs by omega]

end HypergeometricODEUniqueness

end Papers.arxiv_2312_06894

end
