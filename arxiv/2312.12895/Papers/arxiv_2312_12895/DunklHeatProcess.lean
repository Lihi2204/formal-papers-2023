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

public import Papers.arxiv_2312_12895.DunklKernelBessel
public import Papers.arxiv_2312_12895.DunklKernelAsymptotics
public import Papers.arxiv_2312_12895.BesselKernel
public import Papers.arxiv_2312_12895.DunklMeasure
public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.WithDensity

import PaperLib.Analysis.Fourier.BesselHankel.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Algebra.Order.Field

/-!
# Dunkl Heat Kernel, Transition Properties, Markov Process, and Càdlàg Paths

Formalization of Section 5 (`\eqref{HKexplicit}`, `\eqref{densityProperties}`,
`\eqref{denstiyrelation}`, `\eqref{nu=0}`) of Georg Junker, *"On the Path Integral Formulation of
Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`), together with the induced Markov
transition kernel, Ionescu–Tulcea trajectory measure, and Skorokhod càdlàg path-space properties,
under standard Lean axioms.

## Main declarations

* `dunklHeatKernel`, `dunklHeatKernel_eq_besselTransitionDensity`, `dunklHeatKernel_zero_order`.
* `dunklHeatKernel_pos`, `dunklHeatKernel_neg_order_neg_counterexample` (Erratum #6, part 1).
* `tendsto_integral_dunklHeatKernel`, `dunklHeatKernel_unweighted_limit_counterexample`
  (Erratum #6, part 2).
* `integral_dunklHeatKernel`, `dunklHeatKernel_add`.
* `dunklTransitionKernel`, `dunklTransitionKernel_comp`, `dunklTrajMeasure`,
  `dunklSkorokhodMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2312_12895

/-! ### 1. Explicit Dunkl Heat Kernel and Bessel Decomposition -/

/-- The Dunkl heat kernel / transition density `d_τ^{(ν)}(x, y)` (`\eqref{HKexplicit}`). -/
def dunklHeatKernel (ν τ x y : ℝ) : ℝ :=
  if 0 < τ then
    (dunklNormConst ν * τ ^ (ν + 1 / 2))⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) *
      (dunklKernel ν (((x * y / τ : ℝ) : ℂ))).re
  else 0

/-- Definitional unfolding of `dunklHeatKernel`. -/
theorem dunklHeatKernel_def (ν τ x y : ℝ) :
    dunklHeatKernel ν τ x y =
      if 0 < τ then
        (dunklNormConst ν * τ ^ (ν + 1 / 2))⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) *
          (dunklKernel ν (((x * y / τ : ℝ) : ℂ))).re
      else 0 := by rfl

/-- Zero value of `dunklHeatKernel` for `τ ≤ 0`. -/
@[simp] theorem dunklHeatKernel_of_nonpos {ν τ : ℝ} (hτ : τ ≤ 0) (x y : ℝ) :
    dunklHeatKernel ν τ x y = 0 := by simp [dunklHeatKernel_def, not_lt.mpr hτ]

/-- Symmetry of `dunklHeatKernel` in `x` and `y`. -/
theorem dunklHeatKernel_comm (ν τ x y : ℝ) :
    dunklHeatKernel ν τ x y = dunklHeatKernel ν τ y x := by
  simp only [dunklHeatKernel_def, add_comm (x ^ 2) (y ^ 2), mul_comm x y]

/-- Reflection invariance `d_τ^{(ν)}(-x, -y) = d_τ^{(ν)}(x, y)`. -/
theorem dunklHeatKernel_neg_neg (ν τ x y : ℝ) :
    dunklHeatKernel ν τ (-x) (-y) = dunklHeatKernel ν τ x y := by
  simp only [dunklHeatKernel_def, neg_sq, neg_mul_neg]

/-- Exact Bessel decomposition `\eqref{denstiyrelation}`:
`d_τ^{(ν)}(x, y) = b_τ^{(ν - 1/2)}(|x|, |y|) + x * y * b_τ^{(ν + 1/2)}(|x|, |y|)`. -/
theorem dunklHeatKernel_eq_besselTransitionDensity {ν τ : ℝ} (hν : -1 / 2 < ν) (hτ : 0 < τ)
    (x y : ℝ) :
    dunklHeatKernel ν τ x y =
      besselTransitionDensity (ν - 1 / 2) τ |x| |y| +
        x * y * besselTransitionDensity (ν + 1 / 2) τ |x| |y| := by
  simp only [dunklHeatKernel_def, besselTransitionDensity_def, hτ, ↓reduceIte]
  have hre := congrArg Complex.re (dunklKernel_eq_regularizedHGFun hν (((x * y / τ : ℝ) : ℂ)))
  rw [show (((x * y / τ : ℝ) : ℂ)) ^ 2 / 4 = (((x * y / (2 * τ)) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (ν : ℂ) + 3 / 2 = ((ν + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.add_re, Complex.re_ofReal_mul,
    show (((x * y / τ : ℝ) : ℂ) / (2 * (ν : ℂ) + 1) * (Real.Gamma (ν + 3 / 2) : ℂ)) =
      (((x * y / τ) / (2 * ν + 1) * Real.Gamma (ν + 3 / 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.re_ofReal_mul] at hre
  have hG : Real.Gamma (ν + 3 / 2) = (ν + 1 / 2) * Real.Gamma (ν + 1 / 2) := by
    rw [show ν + 3 / 2 = (ν + 1 / 2) + 1 by ring]; exact Real.Gamma_add_one (by linarith)
  have hpow1 : (2 * τ) ^ (-(ν - 1 / 2 + 1)) = (2 ^ (ν + 1 / 2) * τ ^ (ν + 1 / 2))⁻¹ := by
    rw [show -(ν - 1 / 2 + 1) = -(ν + 1 / 2) by ring, Real.rpow_neg (by positivity),
      Real.mul_rpow two_pos.le hτ.le]
  have hpow2 : (2 * τ) ^ (-(ν + 1 / 2 + 1)) =
      (2 ^ (ν + 1 / 2) * 2 * (τ ^ (ν + 1 / 2) * τ))⁻¹ := by
    rw [show -(ν + 1 / 2 + 1) = -((ν + 1 / 2) + 1) by ring, Real.rpow_neg (by positivity),
      Real.mul_rpow two_pos.le hτ.le, Real.rpow_add_one two_ne_zero, Real.rpow_add_one hτ.ne']
  rw [hre, show (|x| * |y| / (2 * τ)) ^ 2 = (x * y / (2 * τ)) ^ 2 by
      rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring,
    show |x| ^ 2 + |y| ^ 2 = x ^ 2 + y ^ 2 by rw [sq_abs, sq_abs],
    dunklNormConst_def, hG, hpow1, hpow2,
    show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, show ν + 1 / 2 + 1 = ν + 3 / 2 by ring]
  have hGne : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hd2ν : 2 * ν + 1 ≠ 0 := by linarith
  have hdiv : x * y / τ / (2 * ν + 1) * ((ν + 1 / 2) * Real.Gamma (ν + 1 / 2)) =
      x * y / (2 * τ) * Real.Gamma (ν + 1 / 2) := by
    rw [div_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero hτ.ne' hd2ν) (mul_ne_zero two_ne_zero hτ.ne')]
    ring
  rw [hdiv]
  have hrew : ∀ (P G T E H₁ H₂ : ℝ), G ≠ 0 →
      (P * G * T)⁻¹ * E * (G * H₁ + x * y / (2 * τ) * G * H₂) =
        (P * T)⁻¹ * E * H₁ + x * y * ((P * 2 * (T * τ))⁻¹ * E * H₂) := by
    intro P G T E H₁ H₂ hG0
    calc (P * G * T)⁻¹ * E * (G * H₁ + x * y / (2 * τ) * G * H₂)
        = (P * T)⁻¹ * E * H₁ * (G⁻¹ * G) +
            x * y * ((P * 2 * (T * τ))⁻¹ * E * H₂) * (G⁻¹ * G) := by
          simp only [mul_inv, div_eq_mul_inv]; ring
      _ = (P * T)⁻¹ * E * H₁ + x * y * ((P * 2 * (T * τ))⁻¹ * E * H₂) := by
          rw [inv_mul_cancel₀ hG0, mul_one, mul_one]
  exact hrew _ _ _ _ _ _ hGne

/-- Special case `ν = 0`: Wiener heat kernel (`\eqref{nu=0}`). -/
theorem dunklHeatKernel_zero_order {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    dunklHeatKernel 0 τ x y =
      (Real.sqrt (2 * Real.pi * τ))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * τ)) := by
  simp only [dunklHeatKernel_def, hτ, ↓reduceIte, dunklNormConst_zero, zero_add,
    ← Real.sqrt_eq_rpow, dunklKernel_zero_order, ← Complex.ofReal_exp, Complex.ofReal_re,
    mul_assoc, ← Real.exp_add]
  rw [← Real.sqrt_mul (by positivity), mul_assoc 2 Real.pi τ,
    show -(x ^ 2 + y ^ 2) / (2 * τ) + x * y / τ = -(x - y) ^ 2 / (2 * τ) by
      field_simp [hτ.ne']; ring]

/-- Joint continuity of `(x, y) ↦ d_τ^{(ν)}(x, y)` on `ℝ × ℝ` (`ν > -1/2`, `τ > 0`). -/
theorem continuous_dunklHeatKernel {ν : ℝ} (hν : -1 / 2 < ν) {τ : ℝ} (hτ : 0 < τ) :
    Continuous fun p : ℝ × ℝ ↦ dunklHeatKernel ν τ p.1 p.2 := by
  have heq : (fun p : ℝ × ℝ ↦ dunklHeatKernel ν τ p.1 p.2) = fun p ↦
      besselTransitionDensity (ν - 1 / 2) τ |p.1| |p.2| +
        p.1 * p.2 * besselTransitionDensity (ν + 1 / 2) τ |p.1| |p.2| :=
    funext fun p ↦ dunklHeatKernel_eq_besselTransitionDensity hν hτ p.1 p.2
  rw [heq]
  exact ((continuous_besselTransitionDensity hτ).comp (continuous_abs.prodMap continuous_abs)).add
    ((continuous_fst.mul continuous_snd).mul
      ((continuous_besselTransitionDensity hτ).comp (continuous_abs.prodMap continuous_abs)))

/-- Joint measurability of `(x, y) ↦ d_τ^{(ν)}(x, y)` on `ℝ × ℝ` for `ν > -1/2`. -/
theorem measurable_dunklHeatKernel {ν : ℝ} (hν : -1 / 2 < ν) (τ : ℝ) :
    Measurable (Function.uncurry (dunklHeatKernel ν τ)) :=
  (le_or_gt τ 0).elim
    (fun h ↦ by
      simp only [Function.uncurry_def, dunklHeatKernel_of_nonpos h]; exact measurable_const)
    fun h ↦ (continuous_dunklHeatKernel hν h).measurable

/-! ### 2. Positivity, Erratum #6 (Part 1), Normalization, and Chapman–Kolmogorov -/

/-- Strict positivity of `d_τ^{(ν)}(x, y)` for `ν ≥ 0`, `τ > 0` (`\eqref{densityProperties}`(i)). -/
theorem dunklHeatKernel_pos {ν τ : ℝ} (hν : 0 ≤ ν) (hτ : 0 < τ) (x y : ℝ) :
    0 < dunklHeatKernel ν τ x y := by
  simp only [dunklHeatKernel_def, hτ, ↓reduceIte]
  have := dunklNormConst_pos (by linarith : -1 / 2 < ν)
  have := dunklKernel_ofReal_re_pos hν (x * y / τ); positivity

/-- Nonnegativity of `d_τ^{(ν)}(x, y)` for all `ν ≥ 0` and `τ, x, y : ℝ`. -/
theorem dunklHeatKernel_nonneg {ν : ℝ} (hν : 0 ≤ ν) (τ x y : ℝ) :
    0 ≤ dunklHeatKernel ν τ x y :=
  (le_or_gt τ 0).elim (fun h ↦ by simp [h]) (fun h ↦ (dunklHeatKernel_pos hν h x y).le)

/-- **Erratum #6 (part 1) counterexample**: `\eqref{densityProperties}`(i) fails for
`-1/2 < ν < 0`; explicitly `d_1^{(-1/4)}(1, -1) < 0`. -/
theorem dunklHeatKernel_neg_order_neg_counterexample :
    dunklHeatKernel (-1 / 4) 1 1 (-1) < 0 := by
  simp only [dunklHeatKernel_def, zero_lt_one, ↓reduceIte]
  have hc := dunklNormConst_pos (by norm_num : (-1 / 2 : ℝ) < -1 / 4)
  refine mul_neg_of_pos_of_neg (by positivity) ?_
  rw [show ((1 * (-1 : ℝ) / 1 : ℝ) : ℂ) = (-1 : ℂ) by push_cast; ring]
  let a : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / dunklFactorialReal (-1 / 4) n
  have hsa : HasSum a (dunklKernel (-1 / 4) (-1 : ℂ)).re := by
    refine ((hasSum_dunklKernel (by norm_num : (-1 / 2 : ℝ) < -1 / 4) (-1 : ℂ)).map
      Complex.reCLM Complex.continuous_re).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, Complex.reCLM_apply, ← ofReal_dunklFactorialReal (-1 / 4) n,
      show (-1 : ℂ) ^ n = (((-1 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_div, Complex.ofReal_re]
    rfl
  have hpair (m : ℕ) : a (2 * m + 1) + a (2 * m + 2) ≤ 0 := by
    have hpos := dunklFactorialReal_pos (by norm_num : (-1 / 2 : ℝ) < -1 / 4) (2 * m + 1)
    have hsucc : dunklFactorialReal (-1 / 4) (2 * m + 2) =
        (2 * (m : ℝ) + 2) * dunklFactorialReal (-1 / 4) (2 * m + 1) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, dunklFactorialReal_succ,
        show (2 * m + 1) + 1 = 2 * (m + 1) by ring, dunklNumReal_two_mul]; push_cast; ring
    dsimp only [a]; rw [show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_add, pow_mul]; norm_num,
      show (-1 : ℝ) ^ (2 * m + 2) = 1 by
        rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; norm_num, hsucc, neg_div]
    have hinv : ((2 * (m : ℝ) + 2) * dunklFactorialReal (-1 / 4) (2 * m + 1))⁻¹ ≤
        (dunklFactorialReal (-1 / 4) (2 * m + 1))⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hpos]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [one_div (dunklFactorialReal (-1 / 4) (2 * m + 1)),
      one_div ((2 * (m : ℝ) + 2) * dunklFactorialReal (-1 / 4) (2 * m + 1))]
  have hf1 : dunklFactorialReal (-1 / 4) 1 = 1 / 2 := by
    rw [dunklFactorialReal_succ _ 0, dunklNumReal_def, dunklFactorialReal_zero]; norm_num
  have hf2 : dunklFactorialReal (-1 / 4) 2 = 1 := by
    rw [dunklFactorialReal_succ _ 1, dunklNumReal_def, hf1]; norm_num
  have hf3 : dunklFactorialReal (-1 / 4) 3 = 5 / 2 := by
    rw [dunklFactorialReal_succ _ 2, dunklNumReal_def, hf2]; norm_num
  have hf4 : dunklFactorialReal (-1 / 4) 4 = 10 := by
    rw [dunklFactorialReal_succ _ 3, dunklNumReal_def, hf3]; norm_num
  have hsum_le : ∀ M : ℕ, 2 ≤ M → ∑ n ∈ Finset.range (2 * M + 1), a n ≤ -3 / 10 := by
    intro M hM; induction M, hM using Nat.le_induction with
    | base =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, a,
        dunklFactorialReal_zero, hf1, hf2, hf3, hf4]
      norm_num
    | succ k _ ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, show 2 * k + 1 + 1 = 2 * k + 2 by ring]; linarith [hpair k]
  exact (le_of_tendsto (hsa.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr
    fun b ↦ ⟨b, fun n hn ↦ by omega⟩)) (eventually_atTop.mpr ⟨2, hsum_le⟩)).trans_lt (by norm_num)

private lemma integrable_abs_rpow_mul_exp_neg_mul_sq {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    Integrable (fun x : ℝ ↦ |x| ^ s * Real.exp (-b * x ^ 2)) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ |x| ^ s * Real.exp (-b * x ^ 2)) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hs).congr_fun
      (fun x hx ↦ by simp [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding,
    show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.Ici 0 by ext x; simp,
    IntegrableOn, ← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  exact hIoi.congr_fun (fun x _ ↦ by simp [Function.comp_apply, abs_neg]) measurableSet_Ioi

private lemma abs_dunklHeatKernel_le_gauss {ν τ : ℝ} (hν : -1 / 2 < ν) (hτ : 0 < τ) (x y : ℝ) :
    |dunklHeatKernel ν τ x y| ≤
      (dunklNormConst ν * τ ^ (ν + 1 / 2))⁻¹ * Real.exp (x ^ 2 / (2 * τ)) *
        (1 + |x| / ((2 * ν + 1) * τ) * |y|) * Real.exp (-y ^ 2 / (4 * τ)) := by
  have h2ν1 : 0 < 2 * ν + 1 := by linarith
  have hnorm : 0 < (dunklNormConst ν * τ ^ (ν + 1 / 2))⁻¹ :=
    inv_pos.mpr (mul_pos (dunklNormConst_pos hν) (Real.rpow_pos_of_pos hτ _))
  have hker := (Complex.abs_re_le_norm _).trans (norm_dunklKernel_le hν (((x * y / τ : ℝ) : ℂ)))
  rw [Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hτ,
    show |x| * |y| / τ / (2 * ν + 1) = |x| / ((2 * ν + 1) * τ) * |y| by
      field_simp [hτ.ne', h2ν1.ne']] at hker
  have hexp : Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) * Real.exp (|x| * |y| / τ) ≤
      Real.exp (x ^ 2 / (2 * τ)) * Real.exp (-y ^ 2 / (4 * τ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (|y| - 2 * |x|) ^ 2 / (4 * τ) := by positivity
    have halg : -(x ^ 2 + y ^ 2) / (2 * τ) + |x| * |y| / τ =
        x ^ 2 / (2 * τ) + -y ^ 2 / (4 * τ) - (|y| - 2 * |x|) ^ 2 / (4 * τ) := by
      field_simp [hτ.ne']; nlinarith [sq_abs x, sq_abs y]
    linarith
  simp only [dunklHeatKernel_def, hτ, ↓reduceIte, abs_mul, abs_of_pos hnorm,
    abs_of_pos (Real.exp_pos _)]
  calc _ ≤ (dunklNormConst ν * τ ^ (ν + 1 / 2))⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) *
          ((1 + |x| / ((2 * ν + 1) * τ) * |y|) * Real.exp (|x| * |y| / τ)) := by gcongr
    _ = (dunklNormConst ν * τ ^ (ν + 1 / 2))⁻¹ * (1 + |x| / ((2 * ν + 1) * τ) * |y|) *
          (Real.exp (-(x ^ 2 + y ^ 2) / (2 * τ)) * Real.exp (|x| * |y| / τ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)

private lemma exists_dunklHeatKernel_bound_left {ν τ : ℝ} (hν : -1 / 2 < ν) (hτ : 0 < τ)
    (y : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, |dunklHeatKernel ν τ x y| ≤ K := by
  have h2ν1 : 0 < 2 * ν + 1 := by linarith
  have hnorm := dunklNormConst_pos hν
  let A : ℝ := (dunklNormConst ν * τ ^ (ν + 1 / 2))⁻¹ * Real.exp (y ^ 2 / (2 * τ))
  let c : ℝ := |y| / ((2 * ν + 1) * τ)
  refine ⟨A * (1 + c * Real.sqrt (4 * τ)), by positivity, fun x ↦ ?_⟩
  rw [dunklHeatKernel_comm]
  refine (abs_dunklHeatKernel_le_gauss hν hτ y x).trans ?_
  have hs : 0 < Real.sqrt (4 * τ) := Real.sqrt_pos.mpr (by positivity)
  have hx_le : |x| * Real.exp (-x ^ 2 / (4 * τ)) ≤ Real.sqrt (4 * τ) := by
    have hsq : |x| / Real.sqrt (4 * τ) ≤ (|x| / Real.sqrt (4 * τ)) ^ 2 + 1 := by
      nlinarith [sq_nonneg (|x| / Real.sqrt (4 * τ) - 1 / 2)]
    rw [div_pow, sq_abs, Real.sq_sqrt (by positivity), div_le_iff₀ hs] at hsq
    have hle := hsq.trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hs.le)
    rw [show -x ^ 2 / (4 * τ) = -(x ^ 2 / (4 * τ)) by ring, Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
      (by field_simp [(Real.exp_pos _).ne'])
  have h1 : Real.exp (-x ^ 2 / (4 * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity)
  calc A * (1 + c * |x|) * Real.exp (-x ^ 2 / (4 * τ))
      = A * (Real.exp (-x ^ 2 / (4 * τ)) + c * (|x| * Real.exp (-x ^ 2 / (4 * τ)))) := by ring
    _ ≤ A * (1 + c * Real.sqrt (4 * τ)) := by gcongr

/-- Integrability of `y ↦ d_τ^{(ν)}(x, y)` against `dunklMeasure ν` for all `ν > -1/2`. -/
theorem integrable_dunklHeatKernel {ν : ℝ} (hν : -1 / 2 < ν) (τ x : ℝ) :
    Integrable (fun y : ℝ ↦ dunklHeatKernel ν τ x y) (dunklMeasure ν) := by
  rcases le_or_gt τ 0 with hτ | hτ
  · simp only [dunklHeatKernel_of_nonpos hτ]; exact integrable_zero _ _ _
  · rw [integrable_dunklMeasure_iff]
    let A : ℝ := (dunklNormConst ν * τ ^ (ν + 1 / 2))⁻¹ * Real.exp (x ^ 2 / (2 * τ))
    let c : ℝ := |x| / ((2 * ν + 1) * τ)
    have hdom := ((integrable_abs_rpow_mul_exp_neg_mul_sq (by positivity : 0 < (4 * τ)⁻¹)
      (by linarith : -1 < 2 * ν)).const_mul A).add
      ((integrable_abs_rpow_mul_exp_neg_mul_sq (by positivity : 0 < (4 * τ)⁻¹)
        (by linarith : -1 < 2 * ν + 1)).const_mul (A * c))
    refine hdom.mono' (((continuous_abs.measurable.pow_const _).smul
      ((continuous_dunklHeatKernel hν hτ).comp (f := fun y ↦ (x, y))
        (by fun_prop)).measurable).aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
    have hpow : |y| ^ (2 * ν + 1) = |y| ^ (2 * ν) * |y| := by
      rcases eq_or_lt_of_le (abs_nonneg y) with hy0 | hypos
      · rw [← hy0, mul_zero, Real.zero_rpow (by linarith : 2 * ν + 1 ≠ 0)]
      · rw [Real.rpow_add_one hypos.ne']
    refine (mul_le_mul_of_nonneg_left (abs_dunklHeatKernel_le_gauss hν hτ x y)
      (Real.rpow_nonneg (abs_nonneg y) _)).trans_eq ?_
    dsimp only [Pi.add_apply]; rw [show -(4 * τ)⁻¹ * y ^ 2 = -y ^ 2 / (4 * τ) by ring, hpow]; ring

private lemma integrable_dunklHeatKernel_mul_bdd {ν τ : ℝ} (hν : -1 / 2 < ν)
    (x : ℝ) {g : ℝ → ℝ} (hg_meas : AEStronglyMeasurable g (dunklMeasure ν))
    {M : ℝ} (hg_bd : ∀ y : ℝ, |g y| ≤ M) :
    Integrable (fun y : ℝ ↦ dunklHeatKernel ν τ x y * g y) (dunklMeasure ν) :=
  ((integrable_dunklHeatKernel hν τ x).norm.const_mul M).mono'
    ((integrable_dunklHeatKernel hν τ x).aestronglyMeasurable.mul hg_meas)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hg_bd y) (abs_nonneg _))

private lemma evenProj_oddProj_props {g : ℝ → ℝ} (hg_cont : Continuous g) {M : ℝ}
    (hg_bd : ∀ y : ℝ, |g y| ≤ M) :
    Continuous (evenProj g) ∧ Continuous (oddProj g) ∧
      (∀ y : ℝ, |evenProj g y| ≤ M) ∧ (∀ y : ℝ, |oddProj g y| ≤ M) := by
  have hev : evenProj g = fun y : ℝ ↦ (1 / 2 : ℝ) * (g y + g (-y)) := by ext y; simp
  have hod : oddProj g = fun y : ℝ ↦ (1 / 2 : ℝ) * (g y - g (-y)) := by ext y; simp
  refine ⟨hev ▸ continuous_const.mul (hg_cont.add (hg_cont.comp continuous_neg)),
    hod ▸ continuous_const.mul (hg_cont.sub (hg_cont.comp continuous_neg)), fun y ↦ ?_,
    fun y ↦ ?_⟩
  · rw [evenProj_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [(abs_add_le _ _).trans (add_le_add (hg_bd y) (hg_bd (-y)))]
  · rw [oddProj_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [(abs_sub _ _).trans (add_le_add (hg_bd y) (hg_bd (-y)))]

private lemma integral_dunklHeatKernel_mul_eq {ν τ : ℝ} (hν : -1 / 2 < ν) (hτ : 0 < τ) (x : ℝ)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {M : ℝ} (hg_bd : ∀ y : ℝ, |g y| ≤ M) :
    ∫ y, dunklHeatKernel ν τ x y * g y ∂(dunklMeasure ν) =
      (∫ y in Set.Ioi (0 : ℝ),
        2 * y ^ (2 * (ν - 1 / 2) + 1) * besselTransitionDensity (ν - 1 / 2) τ |x| y *
          evenProj g y) +
      (∫ y in Set.Ioi (0 : ℝ),
        2 * y ^ (2 * ν + 1) * besselTransitionDensity (ν + 1 / 2) τ |x| y *
          (x * oddProj g y)) := by
  let k₀ : ℝ → ℝ := fun y ↦ besselTransitionDensity (ν - 1 / 2) τ |x| |y|
  let k₁ : ℝ → ℝ := fun y ↦ x * y * besselTransitionDensity (ν + 1 / 2) τ |x| |y|
  have hk_eq : ∀ y, dunklHeatKernel ν τ x y = k₀ y + k₁ y :=
    dunklHeatKernel_eq_besselTransitionDensity hν hτ x
  have hk₀_ev : IsEvenFun k₀ := (isEvenFun_def _).mpr fun y ↦ by simp [k₀]
  have hk₁_od : IsOddFun k₁ := (isOddFun_def _).mpr fun y ↦ by simp [k₁]
  obtain ⟨hev_c, hod_c, hev_b, hod_b⟩ := evenProj_oddProj_props hg_cont hg_bd
  have hk_neg : Integrable (fun y ↦ dunklHeatKernel ν τ x (-y)) (dunklMeasure ν) :=
    (measurePreserving_neg_dunklMeasure ν).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding |>.mpr (integrable_dunklHeatKernel hν τ x)
  have hk₀_int : Integrable k₀ (dunklMeasure ν) := by
    rw [show k₀ = (1 / 2 : ℝ) • ((fun y ↦ dunklHeatKernel ν τ x y) +
        fun y ↦ dunklHeatKernel ν τ x (-y)) by
      ext y; simp [hk_eq, (isEvenFun_def _).mp hk₀_ev y, (isOddFun_def _).mp hk₁_od y]; ring]
    exact ((integrable_dunklHeatKernel hν τ x).add hk_neg).smul _
  have hk₁_int : Integrable k₁ (dunklMeasure ν) := by
    rw [show k₁ = (1 / 2 : ℝ) • ((fun y ↦ dunklHeatKernel ν τ x y) -
        fun y ↦ dunklHeatKernel ν τ x (-y)) by
      ext y; simp [hk_eq, (isEvenFun_def _).mp hk₀_ev y, (isOddFun_def _).mp hk₁_od y]; ring]
    exact ((integrable_dunklHeatKernel hν τ x).sub hk_neg).smul _
  have int_p {u v : ℝ → ℝ} (hu : Integrable u (dunklMeasure ν)) (hvc : Continuous v)
      (hvb : ∀ y, |v y| ≤ M) : Integrable (fun y ↦ u y * v y) (dunklMeasure ν) :=
    (hu.norm.const_mul M).mono' (hu.aestronglyMeasurable.mul hvc.measurable.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M]; gcongr
                              exact hvb y)
  have hfn : (fun y ↦ dunklHeatKernel ν τ x y * g y) = fun y ↦
      (k₀ y * evenProj g y + k₁ y * oddProj g y) + (k₀ y * oddProj g y + k₁ y * evenProj g y) := by
    ext y; rw [hk_eq y, (congrFun (evenProj_add_oddProj g) y).symm]; simp only [Pi.add_apply]; ring
  have h00 := int_p hk₀_int hev_c hev_b
  have h11 := int_p hk₁_int hod_c hod_b
  have hodd : IsOddFun (fun y ↦ k₀ y * oddProj g y + k₁ y * evenProj g y) :=
    (isOddFun_def _).mpr fun y ↦ by
      rw [(isEvenFun_def _).mp hk₀_ev y, (isOddFun_def _).mp hk₁_od y,
        (isOddFun_def _).mp (isOddFun_oddProj g) y, (isEvenFun_def _).mp (isEvenFun_evenProj g) y]
      ring
  have hev00 : IsEvenFun (fun y ↦ k₀ y * evenProj g y) := (isEvenFun_def _).mpr fun y ↦ by
    rw [(isEvenFun_def _).mp hk₀_ev y, (isEvenFun_def _).mp (isEvenFun_evenProj g) y]
  have hev11 : IsEvenFun (fun y ↦ k₁ y * oddProj g y) := (isEvenFun_def _).mpr fun y ↦ by
    rw [(isOddFun_def _).mp hk₁_od y, (isOddFun_def _).mp (isOddFun_oddProj g) y]; ring
  have h01 : Integrable (fun y ↦ k₀ y * evenProj g y + k₁ y * oddProj g y) (dunklMeasure ν) :=
    h00.add h11
  have h10 : Integrable (fun y ↦ k₀ y * oddProj g y + k₁ y * evenProj g y) (dunklMeasure ν) :=
    (int_p hk₀_int hod_c hod_b).add (int_p hk₁_int hev_c hev_b)
  rw [hfn, integral_add h01 h10,
    integral_dunklMeasure_of_isOddFun ν hodd, add_zero, integral_add h00 h11,
    integral_dunklMeasure_of_isEvenFun ν hev00, integral_dunklMeasure_of_isEvenFun ν hev11,
    integral_besselMeasure1D_eq_setIntegral, integral_besselMeasure1D_eq_setIntegral,
    smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    simp [k₀, abs_of_pos (Set.mem_Ioi.mp hy)]; ring
  · refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    simp only [k₁, smul_eq_mul, abs_of_pos hy0]; rw [Real.rpow_add_one hy0.ne']; ring

/-- Right-variable normalization: `∫ y, d_τ^{(ν)}(x, y) ∂(dunklMeasure ν) = 1`. -/
theorem integral_dunklHeatKernel_right {ν τ : ℝ} (hν : -1 / 2 < ν) (hτ : 0 < τ) (x : ℝ) :
    ∫ y, dunklHeatKernel ν τ x y ∂(dunklMeasure ν) = 1 := by
  rw [show (fun y ↦ dunklHeatKernel ν τ x y) = fun y ↦ dunklHeatKernel ν τ x y * 1 by
      ext; ring,
    integral_dunklHeatKernel_mul_eq hν hτ x continuous_const (M := 1) fun _ ↦ by norm_num,
    show evenProj (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 1 from funext fun _ ↦ by simp; norm_num,
    show oddProj (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ by simp]
  simp only [mul_one, mul_zero, integral_zero, add_zero]
  exact integral_mul_besselTransitionDensity (by linarith) hτ |x|

/-- Markov normalization (`\eqref{densityProperties}`(iii)):
`∫ x, d_τ^{(ν)}(x, y) ∂(dunklMeasure ν) = 1` for `ν > -1/2`, `τ > 0`. -/
theorem integral_dunklHeatKernel {ν τ : ℝ} (hν : -1 / 2 < ν) (hτ : 0 < τ) (y : ℝ) :
    ∫ x, dunklHeatKernel ν τ x y ∂(dunklMeasure ν) = 1 := by
  simp_rw [dunklHeatKernel_comm ν τ _ y]; exact integral_dunklHeatKernel_right hν hτ y

/-- **Chapman–Kolmogorov convolution identity** (`\eqref{densityProperties}`(iv)):
`∫ z, d_{τ₂}^{(ν)}(x, z) * d_{τ₁}^{(ν)}(z, y) ∂(dunklMeasure ν) = d_{τ₁ + τ₂}^{(ν)}(x, y)`. -/
theorem dunklHeatKernel_add {ν τ₁ τ₂ : ℝ} (hν : -1 / 2 < ν) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (x y : ℝ) :
    ∫ z, dunklHeatKernel ν τ₂ x z * dunklHeatKernel ν τ₁ z y ∂(dunklMeasure ν) =
      dunklHeatKernel ν (τ₁ + τ₂) x y := by
  obtain ⟨K, _, hK⟩ := exists_dunklHeatKernel_bound_left hν hτ₁ y
  have hc : Continuous (fun z ↦ dunklHeatKernel ν τ₁ z y) :=
    (continuous_dunklHeatKernel hν hτ₁).comp (f := fun z ↦ (z, y)) (by fun_prop)
  rw [integral_dunklHeatKernel_mul_eq hν hτ₂ x hc hK]
  let b₀ : ℝ → ℝ := fun z ↦ besselTransitionDensity (ν - 1 / 2) τ₁ |z| |y|
  let b₁ : ℝ → ℝ := fun z ↦ z * y * besselTransitionDensity (ν + 1 / 2) τ₁ |z| |y|
  have hb_eq : ∀ z, dunklHeatKernel ν τ₁ z y = b₀ z + b₁ z :=
    fun z ↦ dunklHeatKernel_eq_besselTransitionDensity hν hτ₁ z y
  rw [show evenProj (fun z ↦ dunklHeatKernel ν τ₁ z y) = b₀ by
      ext z; simp [hb_eq z, hb_eq (-z), b₀, b₁]; ring,
    show oddProj (fun z ↦ dunklHeatKernel ν τ₁ z y) = b₁ by
      ext z; simp [hb_eq z, hb_eq (-z), b₀, b₁]; ring]
  have hc1 : ∫ z in Set.Ioi (0 : ℝ), 2 * z ^ (2 * (ν - 1 / 2) + 1) *
        besselTransitionDensity (ν - 1 / 2) τ₂ |x| z * b₀ z =
      ∫ z in Set.Ioi (0 : ℝ), 2 * z ^ (2 * (ν - 1 / 2) + 1) *
        besselTransitionDensity (ν - 1 / 2) τ₂ |x| z *
        besselTransitionDensity (ν - 1 / 2) τ₁ z |y| :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
      dsimp only [b₀]; rw [abs_of_pos (Set.mem_Ioi.mp hz)]
  have hc2 : ∫ z in Set.Ioi (0 : ℝ), 2 * z ^ (2 * ν + 1) *
        besselTransitionDensity (ν + 1 / 2) τ₂ |x| z * (x * b₁ z) =
      (x * y) * ∫ z in Set.Ioi (0 : ℝ), 2 * z ^ (2 * (ν + 1 / 2) + 1) *
        besselTransitionDensity (ν + 1 / 2) τ₂ |x| z *
        besselTransitionDensity (ν + 1 / 2) τ₁ z |y| := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hz0 : 0 < z := Set.mem_Ioi.mp hz
    have hpow : z ^ (2 * (ν + 1 / 2) + 1) = z ^ (2 * ν + 1) * z := by
      rw [show 2 * (ν + 1 / 2) + 1 = (2 * ν + 1) + 1 by ring, Real.rpow_add_one hz0.ne']
    simp only [b₁, abs_of_pos hz0, hpow]; ring
  rw [hc1, hc2, ← besselTransitionDensity_add (by linarith) hτ₁ hτ₂ |x| |y|,
    ← besselTransitionDensity_add (by linarith) hτ₁ hτ₂ |x| |y|,
    dunklHeatKernel_eq_besselTransitionDensity hν (add_pos hτ₁ hτ₂) x y]

/-! ### 3. Short-Time Initial Condition (`\eqref{densityProperties}`(ii)) and Erratum #6 (Part 2) -/

private lemma tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (s : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℝ ↦ τ ^ s * Real.exp (-c / τ)) (𝓝[>] 0) (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s) c hc).comp
    tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow hτ.le, Real.rpow_neg hτ.le, inv_inv, neg_mul, div_eq_mul_inv, neg_mul]

private lemma integrableOn_rpow_Ioc {r b : ℝ} (hr : -1 < r) :
    IntegrableOn (fun y : ℝ ↦ y ^ r) (Set.Ioc 0 b) volume := by
  have hdom : IntegrableOn (fun y : ℝ ↦ Real.exp (b ^ 2) * (y ^ r * Real.exp (-1 * y ^ 2)))
      (Set.Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_sq one_pos hr).const_mul (Real.exp (b ^ 2))
  refine (hdom.mono_set Set.Ioc_subset_Ioi_self).mono'
    ((measurable_id.pow_const r).aestronglyMeasurable.restrict)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
  have hexp : 1 ≤ Real.exp (b ^ 2) * Real.exp (-1 * y ^ 2) := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [pow_le_pow_left₀ hy.1.le hy.2 2])
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le _)]
  calc y ^ r = y ^ r * 1 := (mul_one _).symm
    _ ≤ y ^ r * (Real.exp (b ^ 2) * Real.exp (-1 * y ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hy.1.le r)
    _ = Real.exp (b ^ 2) * (y ^ r * Real.exp (-1 * y ^ 2)) := by ring

private lemma integrableOn_rpow_mul_besselTransitionDensity {α r x₀ : ℝ} (hα : -1 < α)
    (hr : -1 < r) (hrα : r ≤ 2 * α + 1) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun y : ℝ ↦ y ^ r * besselTransitionDensity α τ x₀ y) (Set.Ioi 0) volume := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext y; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hy ↦ (le_or_gt y 1).imp (fun h ↦ ⟨hy, h⟩) id,
      fun h ↦ h.elim (fun h ↦ h.1) (lt_trans zero_lt_one)⟩
  rw [hsplit, integrableOn_union]
  have hc : Continuous (fun y ↦ besselTransitionDensity α τ x₀ y) :=
    (continuous_besselTransitionDensity hτ).comp (f := fun y ↦ (x₀, y)) (by fun_prop)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image_of_continuousOn
    hc.continuousOn |>.isBounded.exists_norm_le
  have hm : Measurable (fun y : ℝ ↦ y ^ r * besselTransitionDensity α τ x₀ y) :=
    (measurable_id.pow_const r).mul hc.measurable
  refine ⟨((integrableOn_rpow_Ioc hr).const_mul B).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_),
    (((integrableOn_mul_besselTransitionDensity hα hτ x₀).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).const_mul (1 / 2 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_)⟩
  · have hnn : 0 ≤ y ^ r := Real.rpow_nonneg hy.1.le _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB _ ⟨y, ⟨hy.1.le, hy.2⟩, rfl⟩) hnn
  · have hbn := besselTransitionDensity_nonneg hα τ x₀ y
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hbn)]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hy.le hrα) hbn).trans_eq
      (by ring)

private lemma tendsto_setIntegral_rpow_mul_besselTransitionDensity_diff_ball
    {α r x₀ δ : ℝ} (hα : -1 < α) (hr : -1 < r) (hrα : r ≤ 2 * α + 1)
    (hx₀ : 0 ≤ x₀) (hδ0 : 0 < δ) (hδx : x₀ = 0 → r = 2 * α + 1)
    (hδlt : 0 < x₀ → δ < x₀ / 2) :
    Tendsto (fun τ : ℝ ↦ ∫ y in Set.Ioi 0 \ Metric.ball x₀ δ,
      y ^ r * besselTransitionDensity α τ x₀ y) (𝓝[>] 0) (𝓝 0) := by
  rcases hx₀.eq_or_lt with rfl | hx_pos
  · obtain rfl := hδx rfl
    have heq : Set.Ioi (0 : ℝ) \ Metric.ball 0 δ = Set.Ici δ := by
      ext y; simp only [Set.mem_sdiff, Set.mem_Ioi, Metric.mem_ball, Real.dist_eq, sub_zero,
        not_lt, Set.mem_Ici]
      exact ⟨fun ⟨hy, h⟩ ↦ by rwa [abs_of_pos hy] at h,
        fun h ↦ ⟨lt_of_lt_of_le hδ0 h, by rwa [abs_of_pos (lt_of_lt_of_le hδ0 h)]⟩⟩
    rw [heq]
    have ht := (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero 0
      (by positivity : 0 < δ ^ 2 / 4)).const_mul (2 ^ (α + 1) / 2)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Ici fun y hy ↦
        mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hδ0 hy).le _)
          (besselTransitionDensity_nonneg hα _ 0 y)) ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hΓpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hsub : Set.Ici δ ⊆ Set.Ioi 0 := fun _ hy ↦ lt_of_lt_of_le hδ0 hy
    let c₀ := Real.exp (-(δ ^ 2 / 4) / τ) * (2 * τ) ^ (-(α + 1)) * (Real.Gamma (α + 1))⁻¹
    have hdom_i : IntegrableOn (fun y : ℝ ↦ c₀ * (y ^ (2 * α + 1) * Real.exp (-(4 * τ)⁻¹ * y ^ 2)))
        (Set.Ici δ) volume :=
      IntegrableOn.mono_set ((integrableOn_rpow_mul_exp_neg_mul_sq (b := (4 * τ)⁻¹)
        (by positivity) (by linarith : -1 < 2 * α + 1)).const_mul c₀) hsub
    have h1 := setIntegral_mono_on
      ((integrableOn_rpow_mul_besselTransitionDensity hα hr le_rfl hτ).mono_set hsub)
      hdom_i
      measurableSet_Ici fun y (hy : δ ≤ y) ↦ by
        have hexp : Real.exp (-y ^ 2 / (2 * τ)) ≤
            Real.exp (-(δ ^ 2 / 4) / τ) * Real.exp (-(4 * τ)⁻¹ * y ^ 2) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hsq : δ ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hy
          field_simp [hτ.ne']; linarith
        rw [besselTransitionDensity_zero_left α hτ y]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by positivity)) (inv_nonneg.mpr hΓpos.le))
          (Real.rpow_nonneg (lt_of_lt_of_le hδ0 hy).le _)).trans_eq (by dsimp [c₀]; ring)
    rw [integral_const_mul] at h1
    have hI_bd := h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set
      (integrableOn_rpow_mul_exp_neg_mul_sq (b := (4 * τ)⁻¹) (by positivity) (by linarith))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hy).le _) (Real.exp_pos _).le)
      hsub.eventuallySubset) (by positivity))
    have h4τ : (4 * τ) ^ (α + 1) = 2 ^ (α + 1) * (2 * τ) ^ (α + 1) := by
      rw [show (4 : ℝ) * τ = 2 * (2 * τ) by ring, Real.mul_rpow two_pos.le (by positivity)]
    refine hI_bd.trans_eq ?_
    dsimp [c₀]
    rw [MeasureTheory.integral_rpow_mul_exp_neg_mul_sq_Ioi
        (by linarith : -1 < 2 * α + 1) (by positivity : 0 < (4 * τ)⁻¹),
      show (2 * α + 1 + 1) / 2 = α + 1 by ring, show -(2 * α + 1 + 1) / 2 = -(α + 1) by ring,
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      inv_inv, h4τ, Real.rpow_zero, one_mul]
    have h2τ : (2 * τ) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp [hΓpos.ne', h2τ]
  · have hδx' := hδlt hx_pos
    obtain ⟨C, hC, hU⟩ := MeasureTheory.exists_besselHeatKernel1D_upper_bound
      (by linarith : -1 < 2 * α + 1)
    let β : ℝ := 2 * α + 1
    let C_A : ℝ := (C / 2) * (Real.sqrt 2 * max ((Real.sqrt 2) ^ β) ((x₀ / 2 + 1) ^ (-β)))
    let s_A : ℝ := 1 / 2 + max 0 β / 2
    let I_A : ℝ := ∫ y in Set.Ioc (0 : ℝ) (x₀ / 2), y ^ r
    let K_B : ℝ :=
      (C / 2) * (x₀ / 2) ^ (r - β) * max 1 ((1 + 2 / x₀) ^ (-β)) * (4 * Real.sqrt Real.pi)
    have hbound_tend : Tendsto (fun τ : ℝ ↦ (C_A * I_A) * (τ ^ (-s_A) *
        Real.exp (-(x₀ ^ 2 / 16) / τ)) + K_B * Real.exp (-(δ ^ 2 / 8) / τ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (-s_A)
        (by positivity : 0 < x₀ ^ 2 / 16)).const_mul (C_A * I_A)).add
        ((tendsto_rpow_mul_exp_neg_div_nhdsGT_zero 0 (by positivity : 0 < δ ^ 2 / 8)).const_mul K_B)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg (measurableSet_Ioi.diff measurableSet_ball)
        fun y hy ↦ mul_nonneg (Real.rpow_nonneg hy.1.le _)
          (besselTransitionDensity_nonneg hα _ x₀ y))
      ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with τ ⟨hτ, hτ2⟩
    have hsub : Set.Ioc 0 (x₀ / 2) ⊆ Set.Ioi 0 \ Metric.ball x₀ δ := fun y hy ↦ ⟨hy.1, by
      simp only [Metric.mem_ball, Real.dist_eq, not_lt]
      rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]⟩
    have hsplit_set : Set.Ioi 0 \ Metric.ball x₀ δ =
        Set.Ioc 0 (x₀ / 2) ∪ (Set.Ioi (x₀ / 2) \ Metric.ball x₀ δ) := by
      ext y; simp only [Set.mem_sdiff, Set.mem_Ioi, Metric.mem_ball, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun ⟨hy0, hyd⟩ ↦ (le_or_gt y (x₀ / 2)).imp (fun h ↦ ⟨hy0, h⟩) (fun h ↦ ⟨h, hyd⟩),
        fun h ↦ h.elim (fun ⟨hy0, hyx⟩ ↦ ⟨hy0, fun hlt ↦ by
          rw [Real.dist_eq, abs_of_neg (by linarith)] at hlt; linarith⟩)
          fun ⟨hyx, hyd⟩ ↦ ⟨by linarith, hyd⟩⟩
    have hint_full : IntegrableOn (fun y : ℝ ↦ y ^ r * besselTransitionDensity α τ x₀ y)
        (Set.Ioi 0 \ Metric.ball x₀ δ) volume :=
      (integrableOn_rpow_mul_besselTransitionDensity (x₀ := x₀) hα hr hrα hτ).mono_set
        Set.sdiff_subset
    have hdisj : Disjoint (Set.Ioc 0 (x₀ / 2)) (Set.Ioi (x₀ / 2) \ Metric.ball x₀ δ) :=
      Set.disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt.mpr (Set.mem_Ioc.mp hy1).2 hy2.1
    rw [hsplit_set, setIntegral_union hdisj (measurableSet_Ioi.diff measurableSet_ball)
      (hint_full.mono_set hsub)
      (hint_full.mono_set (Set.sdiff_subset_sdiff_left (Set.Ioi_subset_Ioi (half_pos hx_pos).le)))]
    have hsτ : 0 < Real.sqrt (τ / 2) := Real.sqrt_pos.mpr (half_pos hτ)
    have hsτ1 : Real.sqrt (τ / 2) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    have hker_le (y : ℝ) (hy0 : 0 < y) : besselTransitionDensity α τ x₀ y ≤ (C / 2) *
        ((Real.sqrt (τ / 2))⁻¹ * (y + Real.sqrt (τ / 2)) ^ (-β)) *
          Real.exp (-(x₀ - y) ^ 2 / (4 * τ)) := by
      have hk := mul_le_mul_of_nonneg_left (hU (τ / 2) x₀ y (half_pos hτ) hx_pos hy0)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← besselTransitionDensity_eq_besselHeatKernel1D α hτ hx_pos hy0, mul_inv,
        ← Real.rpow_neg (by positivity)] at hk
      refine hk.trans_eq ?_; dsimp [β]; rw [show 8 * (τ / 2) = 4 * τ by ring]; ring
    have hA_bd : ∫ y in Set.Ioc (0 : ℝ) (x₀ / 2), y ^ r * besselTransitionDensity α τ x₀ y ≤
        (C_A * I_A) * (τ ^ (-s_A) * Real.exp (-(x₀ ^ 2 / 16) / τ)) := by
      have hpoint : ∀ y ∈ Set.Ioc (0 : ℝ) (x₀ / 2), y ^ r * besselTransitionDensity α τ x₀ y ≤
          (C_A * (τ ^ (-s_A) * Real.exp (-(x₀ ^ 2 / 16) / τ))) * y ^ r := fun y hy ↦ by
        have hexp : Real.exp (-(x₀ - y) ^ 2 / (4 * τ)) ≤ Real.exp (-(x₀ ^ 2 / 16) / τ) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq := sq_le_sq' (by linarith [hy.1, hy.2]) (show x₀ / 2 ≤ x₀ - y by linarith [hy.2])
          rw [div_le_div_iff₀ (by positivity) hτ]; nlinarith
        have hpow_le : (y + Real.sqrt (τ / 2)) ^ (-β) ≤
            max ((Real.sqrt 2) ^ β) ((x₀ / 2 + 1) ^ (-β)) * τ ^ (-(max 0 β / 2)) := by
          by_cases hβ0 : 0 ≤ β
          · have h1 : (y + Real.sqrt (τ / 2)) ^ (-β) ≤ (Real.sqrt (τ / 2)) ^ (-β) :=
              Real.rpow_le_rpow_of_nonpos hsτ (by linarith [hy.1]) (neg_nonpos.mpr hβ0)
            have h2 : (Real.sqrt (τ / 2)) ^ (-β) = (Real.sqrt 2) ^ β * τ ^ (-(β / 2)) := by
              rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.sqrt_div hτ.le,
                Real.div_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), inv_div]
              simp_rw [Real.sqrt_eq_rpow]
              rw [div_eq_mul_inv, ← Real.rpow_mul hτ.le, ← Real.rpow_neg hτ.le]; ring_nf
            rw [max_eq_right hβ0]
            exact h1.trans (h2.symm ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          · push Not at hβ0
            have h1 := Real.rpow_le_rpow (by linarith [hy.1, hsτ.le])
              (show y + Real.sqrt (τ / 2) ≤ x₀ / 2 + 1 by linarith [hy.2, hsτ1])
              (by linarith : 0 ≤ -β)
            have h2 : (1 : ℝ) ≤ τ ^ (-(max 0 β / 2)) := by
              rw [max_eq_left hβ0.le, zero_div, neg_zero, Real.rpow_zero]
            exact h1.trans (by simpa using mul_le_mul (le_max_right ((Real.sqrt 2) ^ β)
              ((x₀ / 2 + 1) ^ (-β))) h2 zero_le_one (by positivity))
        have hsqrt_inv : (Real.sqrt (τ / 2))⁻¹ = Real.sqrt 2 * τ ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_div hτ.le, inv_div]; simp_rw [Real.sqrt_eq_rpow]
          rw [Real.rpow_neg hτ.le]; ring
        have hτ_pow : τ ^ (-(1 / 2 : ℝ)) * τ ^ (-(max 0 β / 2)) = τ ^ (-s_A) := by
          rw [← Real.rpow_add hτ]; dsimp [s_A]; congr 1; ring
        have h0 : besselTransitionDensity α τ x₀ y ≤
            C_A * (τ ^ (-s_A) * Real.exp (-(x₀ ^ 2 / 16) / τ)) := by
          calc besselTransitionDensity α τ x₀ y
              ≤ (C / 2) * ((Real.sqrt (τ / 2))⁻¹ * (y + Real.sqrt (τ / 2)) ^ (-β)) *
                  Real.exp (-(x₀ - y) ^ 2 / (4 * τ)) := hker_le y hy.1
            _ ≤ (C / 2) * ((Real.sqrt 2 * τ ^ (-(1 / 2 : ℝ))) *
                  (max ((Real.sqrt 2) ^ β) ((x₀ / 2 + 1) ^ (-β)) * τ ^ (-(max 0 β / 2)))) *
                  Real.exp (-(x₀ ^ 2 / 16) / τ) := by rw [hsqrt_inv]; gcongr
            _ = C_A * (τ ^ (-s_A) * Real.exp (-(x₀ ^ 2 / 16) / τ)) := by
                dsimp [C_A]; rw [← hτ_pow]; ring
        exact (mul_le_mul_of_nonneg_left h0 (Real.rpow_nonneg hy.1.le _)).trans_eq (by ring)
      refine (setIntegral_mono_on (hint_full.mono_set hsub)
        ((integrableOn_rpow_Ioc hr).const_mul _) measurableSet_Ioc hpoint).trans_eq ?_
      rw [integral_const_mul]; dsimp [I_A]; ring
    have hB_bd : ∫ y in Set.Ioi (x₀ / 2) \ Metric.ball x₀ δ,
          y ^ r * besselTransitionDensity α τ x₀ y ≤ K_B * Real.exp (-(δ ^ 2 / 8) / τ) := by
      let M₀ : ℝ := (C / 2) * (x₀ / 2) ^ (r - β) * max 1 ((1 + 2 / x₀) ^ (-β)) *
        (Real.sqrt (τ / 2))⁻¹ * Real.exp (-(δ ^ 2 / 8) / τ)
      have hg_int : Integrable (fun y : ℝ ↦ Real.exp (-(8 * τ)⁻¹ * (y - x₀) ^ 2)) :=
        ((integrable_exp_neg_mul_sq (by positivity : 0 < (8 * τ)⁻¹)).comp_sub_right x₀).congr
          (ae_of_all _ fun _ ↦ by simp)
      have hpoint : ∀ y ∈ Set.Ioi (x₀ / 2) \ Metric.ball x₀ δ,
          y ^ r * besselTransitionDensity α τ x₀ y ≤ M₀ * Real.exp (-(8 * τ)⁻¹ * (y - x₀) ^ 2) := by
        rintro y ⟨hy, hyd⟩
        have hyx : x₀ / 2 < y := Set.mem_Ioi.mp hy
        have hy0 : 0 < y := by linarith
        have hyr : y ^ r ≤ (x₀ / 2) ^ (r - β) * y ^ β := by
          have h1 : y ^ (r - β) ≤ (x₀ / 2) ^ (r - β) :=
            Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) hyx.le (by dsimp [β]; linarith)
          calc y ^ r = y ^ (r - β) * y ^ β := by rw [← Real.rpow_add hy0]; ring_nf
            _ ≤ (x₀ / 2) ^ (r - β) * y ^ β := mul_le_mul_of_nonneg_right h1 (by positivity)
        have hratio : y ^ β * (y + Real.sqrt (τ / 2)) ^ (-β) ≤ max 1 ((1 + 2 / x₀) ^ (-β)) := by
          by_cases hβ0 : 0 ≤ β
          · have hle := Real.rpow_le_rpow_of_nonpos hy0
              (show y ≤ y + Real.sqrt (τ / 2) by linarith [hsτ]) (neg_nonpos.mpr hβ0)
            have h1 : y ^ β * (y + Real.sqrt (τ / 2)) ^ (-β) ≤ 1 := by
              simpa [← Real.rpow_add hy0] using
                mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hy0.le β)
            exact h1.trans (le_max_left _ _)
          · push Not at hβ0
            have h2y : 1 ≤ 2 / x₀ * y := by rw [div_mul_eq_mul_div, one_le_div hx_pos]; linarith
            have hpow := Real.rpow_le_rpow (by positivity)
              (show y + Real.sqrt (τ / 2) ≤ (1 + 2 / x₀) * y by linarith) (by linarith : 0 ≤ -β)
            rw [Real.mul_rpow (by positivity) hy0.le] at hpow
            have hmul : y ^ β * (y + Real.sqrt (τ / 2)) ^ (-β) ≤ (1 + 2 / x₀) ^ (-β) := by
              calc y ^ β * (y + Real.sqrt (τ / 2)) ^ (-β)
                  ≤ y ^ β * ((1 + 2 / x₀) ^ (-β) * y ^ (-β)) :=
                    mul_le_mul_of_nonneg_left hpow (by positivity)
                _ = (1 + 2 / x₀) ^ (-β) * (y ^ β * y ^ (-β)) := by ring
                _ = (1 + 2 / x₀) ^ (-β) := by
                    rw [← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero, mul_one]
            exact hmul.trans (le_max_right _ _)
        have hexp : Real.exp (-(x₀ - y) ^ 2 / (4 * τ)) ≤
            Real.exp (-(δ ^ 2 / 8) / τ) * Real.exp (-(8 * τ)⁻¹ * (y - x₀) ^ 2) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          simp only [Metric.mem_ball, Real.dist_eq, not_lt] at hyd
          have hsq : δ ^ 2 ≤ (y - x₀) ^ 2 := by
            rw [← sq_abs (y - x₀)]; exact pow_le_pow_left₀ hδ0.le hyd 2
          rw [show (x₀ - y) ^ 2 = (y - x₀) ^ 2 by ring]; field_simp [hτ.ne']; linarith
        calc y ^ r * besselTransitionDensity α τ x₀ y
            ≤ y ^ r * ((C / 2) * ((Real.sqrt (τ / 2))⁻¹ * (y + Real.sqrt (τ / 2)) ^ (-β)) *
                Real.exp (-(x₀ - y) ^ 2 / (4 * τ))) :=
              mul_le_mul_of_nonneg_left (hker_le y hy0) (Real.rpow_nonneg hy0.le _)
          _ ≤ ((x₀ / 2) ^ (r - β) * y ^ β) * ((C / 2) * ((Real.sqrt (τ / 2))⁻¹ *
                (y + Real.sqrt (τ / 2)) ^ (-β)) *
                (Real.exp (-(δ ^ 2 / 8) / τ) * Real.exp (-(8 * τ)⁻¹ * (y - x₀) ^ 2))) :=
              mul_le_mul hyr (mul_le_mul_of_nonneg_left hexp (by positivity))
                (by positivity) (by positivity)
          _ = (C / 2) * (x₀ / 2) ^ (r - β) * (y ^ β * (y + Real.sqrt (τ / 2)) ^ (-β)) *
                (Real.sqrt (τ / 2))⁻¹ * Real.exp (-(δ ^ 2 / 8) / τ) *
                Real.exp (-(8 * τ)⁻¹ * (y - x₀) ^ 2) := by ring
          _ ≤ M₀ * Real.exp (-(8 * τ)⁻¹ * (y - x₀) ^ 2) := by dsimp [M₀]; gcongr
      have hint_g := setIntegral_mono_on
        (hint_full.mono_set (Set.sdiff_subset_sdiff_left (Set.Ioi_subset_Ioi (half_pos hx_pos).le)))
        (hg_int.const_mul M₀).integrableOn (measurableSet_Ioi.diff measurableSet_ball) hpoint
      have hgauss : ∫ y in Set.Ioi (x₀ / 2) \ Metric.ball x₀ δ,
            Real.exp (-(8 * τ)⁻¹ * (y - x₀) ^ 2) ≤ Real.sqrt (8 * Real.pi * τ) := by
        have h1 := setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          (s := Set.Ioi (x₀ / 2) \ Metric.ball x₀ δ)
        have h2 : ∫ y : ℝ, Real.exp (-(8 * τ)⁻¹ * (y - x₀) ^ 2) = Real.sqrt (8 * Real.pi * τ) := by
          rw [integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-(8 * τ)⁻¹ * y ^ 2)) x₀,
            integral_gaussian]; congr 1; field_simp [hτ.ne']
        exact h1.trans_eq h2
      have hsqrt_cancel : (Real.sqrt (τ / 2))⁻¹ * Real.sqrt (8 * Real.pi * τ) =
          4 * Real.sqrt Real.pi := by
        rw [show 8 * Real.pi * τ = 16 * Real.pi * (τ / 2) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)]
        field_simp [hsτ.ne']
      rw [integral_const_mul] at hint_g
      calc ∫ y in Set.Ioi (x₀ / 2) \ Metric.ball x₀ δ, y ^ r * besselTransitionDensity α τ x₀ y
          ≤ M₀ * Real.sqrt (8 * Real.pi * τ) :=
            hint_g.trans (mul_le_mul_of_nonneg_left hgauss (by dsimp [M₀]; positivity))
        _ = K_B * Real.exp (-(δ ^ 2 / 8) / τ) := by dsimp [M₀, K_B]; rw [← hsqrt_cancel]; ring
    exact add_le_add hA_bd hB_bd

private lemma tendsto_setIntegral_rpow_mul_besselTransitionDensity_mul
    {α r x₀ : ℝ} (hα : -1 < α) (hr : -1 < r) (hrα : r ≤ 2 * α + 1) (hx₀ : 0 ≤ x₀)
    (hx0_r : x₀ = 0 → r = 2 * α + 1)
    {g : ℝ → ℝ} (hg_cont : Continuous g) {M : ℝ} (hg_bd : ∀ y : ℝ, |g y| ≤ M) :
    Tendsto (fun τ : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
      2 * y ^ r * besselTransitionDensity α τ x₀ y * g y)
      (𝓝[>] 0) (𝓝 (x₀ ^ (r - (2 * α + 1)) * g x₀)) := by
  let L : ℝ := x₀ ^ (r - (2 * α + 1)) * g x₀
  let ψ : ℝ → ℝ := fun y ↦ y ^ (r - (2 * α + 1)) * g y
  have hψ_cont : ContinuousAt ψ x₀ := by
    rcases hx₀.eq_or_lt with rfl | hx_pos
    · rw [show ψ = g by ext y; simp [ψ, sub_eq_zero.mpr (hx0_r rfl)]]; exact hg_cont.continuousAt
    · exact (continuousAt_id.rpow continuousAt_const (Or.inl hx_pos.ne')).mul hg_cont.continuousAt
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hδ₀_cont⟩ := Metric.continuousAt_iff.mp hψ_cont (ε / 2) (half_pos hε)
  let δ : ℝ := if x₀ = 0 then δ₀ else min δ₀ (x₀ / 4)
  have hδ : 0 < δ := by dsimp [δ]; split_ifs <;> positivity
  have hδle : δ ≤ δ₀ := by dsimp [δ]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
  have hδlt : 0 < x₀ → δ < x₀ / 2 := fun hx ↦ by
    dsimp [δ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne']
    exact (min_le_right _ _).trans_lt (by linarith)
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hg_bd 0)
  have ht_tail := ((tendsto_setIntegral_rpow_mul_besselTransitionDensity_diff_ball hα hr hrα
    hx₀ hδ hx0_r hδlt).const_mul (2 * M)).add
    ((tendsto_setIntegral_rpow_mul_besselTransitionDensity_diff_ball hα
        (by linarith : -1 < 2 * α + 1) le_rfl hx₀ hδ (fun _ ↦ rfl) hδlt).const_mul (2 * |L|))
  rw [mul_zero, mul_zero, add_zero] at ht_tail
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp ht_tail (ε / 2) (half_pos hε)]
    with τ (hτ : 0 < τ) hτ_tail
  let S₁ : Set ℝ := Set.Ioi 0 ∩ Metric.ball x₀ δ
  let S₂ : Set ℝ := Set.Ioi 0 \ Metric.ball x₀ δ
  have hnn1 : 0 ≤ ∫ y in S₂, y ^ r * besselTransitionDensity α τ x₀ y :=
    setIntegral_nonneg (measurableSet_Ioi.diff measurableSet_ball) fun y hy ↦
      mul_nonneg (Real.rpow_nonneg hy.1.le _) (besselTransitionDensity_nonneg hα τ x₀ y)
  have hnn2 : 0 ≤ ∫ y in S₂, y ^ (2 * α + 1) * besselTransitionDensity α τ x₀ y :=
    setIntegral_nonneg (measurableSet_Ioi.diff measurableSet_ball) fun y hy ↦
      mul_nonneg (Real.rpow_nonneg hy.1.le _) (besselTransitionDensity_nonneg hα τ x₀ y)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hM0) hnn1)
      (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg L)) hnn2))] at hτ_tail
  let k : ℝ → ℝ := fun y ↦ 2 * y ^ (2 * α + 1) * besselTransitionDensity α τ x₀ y
  let p : ℝ → ℝ := fun y ↦ 2 * y ^ r * besselTransitionDensity α τ x₀ y * g y
  have hint_k : IntegrableOn k (Set.Ioi 0) := integrableOn_mul_besselTransitionDensity hα hτ x₀
  have hint_p : IntegrableOn p (Set.Ioi 0) := by
    refine ((integrableOn_rpow_mul_besselTransitionDensity hα hr hrα hτ).const_mul (2 * M)).mono'
      (((((measurable_const.mul (measurable_id.pow_const _)).mul
        ((continuous_besselTransitionDensity hτ).comp (f := fun y ↦ (x₀, y))
          (by fun_prop)).measurable).mul hg_cont.measurable)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) ↦ by
        have hbn := besselTransitionDensity_nonneg hα τ x₀ y
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (Real.rpow_nonneg hy.le _), abs_of_nonneg hbn]
        exact (mul_le_mul_of_nonneg_left (hg_bd y)
          (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hy.le _)) hbn)).trans_eq (by ring))
  have hnorm1 : ∫ y in Set.Ioi (0 : ℝ), k y = 1 := integral_mul_besselTransitionDensity hα hτ x₀
  have hint_diff : IntegrableOn (fun y ↦ p y - k y * L) (Set.Ioi 0) :=
    hint_p.sub (hint_k.mul_const L)
  have hsub_int : (∫ y in Set.Ioi (0 : ℝ), p y) - L = ∫ y in Set.Ioi (0 : ℝ), (p y - k y * L) := by
    rw [integral_sub hint_p (hint_k.mul_const L), integral_mul_const, hnorm1, one_mul]
  rw [Real.dist_eq, hsub_int, ← Set.inter_union_sdiff (Set.Ioi (0 : ℝ)) (Metric.ball x₀ δ),
    setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      (measurableSet_Ioi.diff measurableSet_ball) (hint_diff.mono_set Set.inter_subset_left)
      (hint_diff.mono_set Set.sdiff_subset)]
  have h1 : |∫ y in S₁, (p y - k y * L)| ≤ ε / 2 := by
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ y in S₁, |p y - k y * L|
        ≤ ∫ y in S₁, (ε / 2) * k y := by
          refine setIntegral_mono_on (hint_diff.mono_set Set.inter_subset_left).abs
            ((hint_k.mono_set Set.inter_subset_left).const_mul _)
            (measurableSet_Ioi.inter measurableSet_ball) fun y hy ↦ ?_
          have hnn : 0 ≤ k y := mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hy.1.le _))
            (besselTransitionDensity_nonneg hα τ x₀ y)
          have hpow : y ^ r = y ^ (2 * α + 1) * y ^ (r - (2 * α + 1)) := by
            rw [← Real.rpow_add hy.1]; ring_nf
          rw [show p y - k y * L = k y * (ψ y - ψ x₀) by dsimp only [p, k, ψ, L]; rw [hpow]; ring,
            abs_mul, abs_of_nonneg hnn, mul_comm (ε / 2)]
          exact mul_le_mul_of_nonneg_left (hδ₀_cont (lt_of_lt_of_le hy.2 hδle)).le hnn
      _ ≤ (ε / 2) * ∫ y in Set.Ioi (0 : ℝ), k y := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_k
            (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
              mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (Set.mem_Ioi.mp hy).le _))
                (besselTransitionDensity_nonneg hα τ x₀ y))
            Set.inter_subset_left.eventuallySubset) (half_pos hε).le
      _ = ε / 2 := by rw [hnorm1, mul_one]
  have h2 : |∫ y in S₂, (p y - k y * L)| < ε / 2 := by
    have hint1 : IntegrableOn (fun y ↦ 2 * M * (y ^ r * besselTransitionDensity α τ x₀ y)) S₂ :=
      ((integrableOn_rpow_mul_besselTransitionDensity (x₀ := x₀) hα hr hrα hτ).mono_set
        Set.sdiff_subset).const_mul (2 * M)
    have hint2 : IntegrableOn
        (fun y ↦ 2 * |L| * (y ^ (2 * α + 1) * besselTransitionDensity α τ x₀ y)) S₂ :=
      ((integrableOn_rpow_mul_besselTransitionDensity (x₀ := x₀) hα (by linarith) le_rfl
        hτ).mono_set Set.sdiff_subset).const_mul (2 * |L|)
    have hmono := setIntegral_mono_on (hint_diff.mono_set Set.sdiff_subset).abs (hint1.add hint2)
      (measurableSet_Ioi.diff measurableSet_ball) fun y hy ↦ by
        have hbn := besselTransitionDensity_nonneg hα τ x₀ y
        have ht1 : |p y| ≤ 2 * M * (y ^ r * besselTransitionDensity α τ x₀ y) := by
          dsimp only [p]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (Real.rpow_nonneg hy.1.le _), abs_of_nonneg hbn]
          exact (mul_le_mul_of_nonneg_left (hg_bd y)
            (mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hy.1.le _)) hbn)).trans_eq
            (by ring)
        have ht2 : |k y * L| ≤ 2 * |L| * (y ^ (2 * α + 1) * besselTransitionDensity α τ x₀ y) := by
          dsimp only [k]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (Real.rpow_nonneg hy.1.le _), abs_of_nonneg hbn]; ring_nf; rfl
        exact (abs_sub _ _).trans (add_le_add ht1 ht2)
    have hadd : ∫ y in S₂, (2 * M * (y ^ r * besselTransitionDensity α τ x₀ y) +
        2 * |L| * (y ^ (2 * α + 1) * besselTransitionDensity α τ x₀ y)) =
        2 * M * (∫ y in S₂, y ^ r * besselTransitionDensity α τ x₀ y) +
        2 * |L| * ∫ y in S₂, y ^ (2 * α + 1) * besselTransitionDensity α τ x₀ y := by
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
    exact (abs_integral_le_integral_abs.trans (hmono.trans_eq hadd)).trans_lt hτ_tail
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Short-time initial condition (`\eqref{densityProperties}`(ii)):
`∫ y, d_τ^{(ν)}(x, y) * f y ∂(dunklMeasure ν) → f x` as `τ → 0⁺`. -/
theorem tendsto_integral_dunklHeatKernel {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bd : ∃ M : ℝ, ∀ y : ℝ, |f y| ≤ M) :
    Tendsto (fun τ : ℝ ↦ ∫ y, dunklHeatKernel ν τ x y * f y ∂(dunklMeasure ν))
      (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨M, hM⟩ := hf_bd
  obtain ⟨hev_cont, hod_cont, hev_bd, hod_bd⟩ := evenProj_oddProj_props hf_cont hM
  have h1 : Tendsto (fun τ : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
      2 * y ^ (2 * (ν - 1 / 2) + 1) * besselTransitionDensity (ν - 1 / 2) τ |x| y * evenProj f y)
      (𝓝[>] 0) (𝓝 (evenProj f x)) := by
    have hevx : |x| ^ (2 * (ν - 1 / 2) + 1 - (2 * (ν - 1 / 2) + 1)) * evenProj f |x| =
        evenProj f x := by
      rw [sub_self, Real.rpow_zero, one_mul]
      rcases abs_choice x with h | h
      · rw [h]
      · rw [h, (isEvenFun_def _).mp (isEvenFun_evenProj f) x]
    rw [← hevx]
    exact tendsto_setIntegral_rpow_mul_besselTransitionDensity_mul (by linarith : -1 < ν - 1 / 2)
      (by linarith : -1 < 2 * (ν - 1 / 2) + 1) le_rfl (abs_nonneg x) (fun _ ↦ rfl) hev_cont hev_bd
  have h2 : Tendsto (fun τ : ℝ ↦ ∫ y in Set.Ioi (0 : ℝ),
      2 * y ^ (2 * ν + 1) * besselTransitionDensity (ν + 1 / 2) τ |x| y * (x * oddProj f y))
      (𝓝[>] 0) (𝓝 (oddProj f x)) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hodx : |x| ^ (2 * ν + 1 - (2 * (ν + 1 / 2) + 1)) * (x * oddProj f |x|) =
          oddProj f x := by
        rw [show 2 * ν + 1 - (2 * (ν + 1 / 2) + 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
        rcases lt_or_gt_of_ne hx with hlt | hgt
        · rw [abs_of_neg hlt, (isOddFun_def _).mp (isOddFun_oddProj f) x]; field_simp [hlt.ne]
        · rw [abs_of_pos hgt]; field_simp [hgt.ne']
      rw [← hodx]
      exact tendsto_setIntegral_rpow_mul_besselTransitionDensity_mul (by linarith : -1 < ν + 1 / 2)
        (by linarith : -1 < 2 * ν + 1) (by linarith) (abs_nonneg x)
        (fun h ↦ absurd (abs_eq_zero.mp h) hx) (continuous_const.mul hod_cont) fun y ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hod_bd y) (abs_nonneg x)
  have hsum := h1.add h2
  rw [← Pi.add_apply (evenProj f) (oddProj f), evenProj_add_oddProj] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  exact (integral_dunklHeatKernel_mul_eq hν hτ x hf_cont hM).symm

/-- Short-time initial condition (`\eqref{densityProperties}`(ii)) for a
`BoundedContinuousFunction ℝ ℝ`. -/
theorem tendsto_integral_dunklHeatKernel_bcf {ν : ℝ} (hν : -1 / 2 < ν) (x : ℝ)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun τ : ℝ ↦ ∫ y, dunklHeatKernel ν τ x y * f y ∂(dunklMeasure ν))
      (𝓝[>] 0) (𝓝 (f x)) :=
  tendsto_integral_dunklHeatKernel hν x f.continuous
    ⟨‖f‖, fun y ↦ (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm y)⟩

/-- **Erratum #6 (part 2) counterexample**: `\eqref{densityProperties}`(ii) holds against
`dunklMeasure ν`, not unweighted `volume`:
at `ν = 1`, `x = 2`, `∫ y, d_τ^{(1)}(2, y) * 1 ∂volume → |2|^{-2} = 1/4 ≠ 1`. -/
theorem dunklHeatKernel_unweighted_limit_counterexample :
    Tendsto (fun τ : ℝ ↦ ∫ y, dunklHeatKernel 1 τ 2 y * (1 : ℝ) ∂volume)
      (𝓝[>] 0) (𝓝 (|(2 : ℝ)| ^ (-2 * (1 : ℝ)))) ∧
      (|(2 : ℝ)| ^ (-2 * (1 : ℝ)) : ℝ) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  let φ : ℝ → ℝ := fun y ↦ (max 1 (y ^ 2))⁻¹
  have hφ_cont : Continuous φ := (continuous_const.max (continuous_pow 2)).inv₀
    fun y ↦ (zero_lt_one.trans_le (le_max_left 1 (y ^ 2))).ne'
  have hφ_bd : ∀ y : ℝ, |φ y| ≤ 1 := fun y ↦ by
    have h1 : (1 : ℝ) ≤ max 1 (y ^ 2) := le_max_left 1 _
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h1))]; exact inv_le_one_of_one_le₀ h1
  have hlim_w :=
    tendsto_integral_dunklHeatKernel (by norm_num : (-1 / 2 : ℝ) < 1) 2 hφ_cont ⟨1, hφ_bd⟩
  rw [show φ 2 = |(2 : ℝ)| ^ (-2 * (1 : ℝ)) by dsimp [φ]; norm_num] at hlim_w
  let err : ℝ → ℝ :=
    fun τ ↦ 2 * (dunklNormConst 1 * τ ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(1 / 2 : ℝ) / τ)
  have herr_tend : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    have h1 : (fun τ : ℝ ↦ (2 * (dunklNormConst 1)⁻¹) *
        (τ ^ (-(3 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) / τ))) =ᶠ[𝓝[>] 0] err := by
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      dsimp only [err]; rw [mul_inv, Real.rpow_neg hτ.le]; ring
    have ht := (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (-3 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (2 * (dunklNormConst 1)⁻¹)
    rw [mul_zero] at ht
    exact ht.congr' (h1.mono fun τ h ↦ by simpa [show (-3 : ℝ) / 2 = -(3 / 2 : ℝ) by ring] using h)
  have hdiff_tend : Tendsto (fun τ : ℝ ↦
      (∫ y, dunklHeatKernel 1 τ 2 y * (1 : ℝ) ∂volume) -
      (∫ y, dunklHeatKernel 1 τ 2 y * φ y ∂(dunklMeasure 1))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds herr_tend (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hint1 : Integrable (fun y : ℝ ↦ dunklHeatKernel 1 τ 2 y * (1 : ℝ)) volume := by
      let A : ℝ := (dunklNormConst 1 * τ ^ (1 + 1 / 2 : ℝ))⁻¹ * Real.exp (2 ^ 2 / (2 * τ))
      let c : ℝ := |(2 : ℝ)| / ((2 * (1 : ℝ) + 1) * τ)
      have hdom := ((integrable_exp_neg_mul_sq (by positivity : 0 < (4 * τ)⁻¹)).const_mul A).add
        ((integrable_abs_rpow_mul_exp_neg_mul_sq (by positivity : 0 < (4 * τ)⁻¹)
          (by norm_num : (-1 : ℝ) < 1)).const_mul (A * c))
      refine hdom.mono' (((continuous_dunklHeatKernel (by norm_num) hτ).comp (f := fun y ↦ (2, y))
        (by fun_prop)).mul continuous_const).aestronglyMeasurable (ae_of_all _ fun y ↦ by
          rw [mul_one, Real.norm_eq_abs]
          refine (abs_dunklHeatKernel_le_gauss (by norm_num) hτ 2 y).trans_eq ?_
          dsimp only [Pi.add_apply]
          rw [Real.rpow_one, show -(4 * τ)⁻¹ * y ^ 2 = -y ^ 2 / (4 * τ) by ring]; ring)
    have hint2 : Integrable (fun y ↦ |y| ^ (2 * (1 : ℝ)) * (dunklHeatKernel 1 τ 2 y * φ y))
        volume := by
      simpa [smul_eq_mul] using (integrable_dunklMeasure_iff 1
        (fun y ↦ dunklHeatKernel 1 τ 2 y * φ y)).mp
        (integrable_dunklHeatKernel_mul_bdd (by norm_num) 2
          hφ_cont.measurable.aestronglyMeasurable hφ_bd)
    have hrew2 : ∫ y, dunklHeatKernel 1 τ 2 y * φ y ∂(dunklMeasure 1) =
        ∫ y, |y| ^ (2 * (1 : ℝ)) * (dunklHeatKernel 1 τ 2 y * φ y) ∂volume := by
      simp_rw [integral_dunklMeasure_eq_integral, smul_eq_mul]
    rw [hrew2, ← integral_sub hint1 hint2]
    let d : ℝ → ℝ := fun y ↦
      dunklHeatKernel 1 τ 2 y * (1 : ℝ) - |y| ^ (2 * (1 : ℝ)) * (dunklHeatKernel 1 τ 2 y * φ y)
    have hd_int : Integrable d := hint1.sub hint2
    have hd_zero : ∀ y ∈ (Set.Ioo (-1 : ℝ) 1)ᶜ, d y = 0 := fun y hy ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt] at hy
      have hy1 : 1 ≤ y ^ 2 := by
        rcases le_or_gt y (-1) with hle | hgt <;> [nlinarith; nlinarith [hy hgt]]
      have habs : |y| ^ (2 * (1 : ℝ)) = y ^ 2 := by
        rw [show (2 * (1 : ℝ) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
      dsimp only [d, φ]; rw [max_eq_right hy1, habs, mul_one, ← mul_assoc, mul_comm (y ^ 2),
        mul_assoc, mul_inv_cancel₀ (by linarith : y ^ 2 ≠ 0), mul_one, sub_self]
    rw [Real.norm_eq_abs, ← integral_add_compl measurableSet_Ioo hd_int,
      setIntegral_eq_zero_of_forall_eq_zero hd_zero, add_zero]
    have hbd_Ioo : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        |d y| ≤ (dunklNormConst 1 * τ ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(1 / 2 : ℝ) / τ) := by
      intro y hy
      have habs : |y| ^ (2 * (1 : ℝ)) = y ^ 2 := by
        rw [show (2 * (1 : ℝ) : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
      have hd_eq : d y = dunklHeatKernel 1 τ 2 y * (1 - y ^ 2) := by
        dsimp only [d, φ]; rw [max_eq_left (by nlinarith [hy.1, hy.2]), habs]; ring
      have h1y : |1 - y ^ 2| ≤ 1 := by
        rw [abs_of_nonneg (by nlinarith [hy.1, hy.2])]; linarith [sq_nonneg y]
      have hker := (Complex.abs_re_le_norm _).trans
        (norm_dunklKernel_le_exp_of_nonneg zero_le_one (((2 * y / τ : ℝ) : ℂ)))
      simp only [Complex.ofReal_re, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hτ] at hker
      have hexp : Real.exp (-(2 ^ 2 + y ^ 2) / (2 * τ)) * Real.exp (2 * |y| / τ) ≤
          Real.exp (-(1 / 2 : ℝ) / τ) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have h1 : 1 ≤ 2 - |y| := by linarith [abs_lt.mpr hy]
        have hsq : 1 ≤ (2 - |y|) ^ 2 := by nlinarith
        have halg : -(2 ^ 2 + y ^ 2) / (2 * τ) + 2 * |y| / τ = -((2 - |y|) ^ 2) / (2 * τ) := by
          field_simp [hτ.ne']; nlinarith [sq_abs y]
        rw [halg, div_le_div_iff₀ (by positivity) hτ]; nlinarith
      have hnorm_pos : 0 < (dunklNormConst 1 * τ ^ (3 / 2 : ℝ))⁻¹ :=
        inv_pos.mpr (mul_pos (dunklNormConst_pos (by norm_num)) (Real.rpow_pos_of_pos hτ _))
      rw [hd_eq, abs_mul]
      calc |dunklHeatKernel 1 τ 2 y| * |1 - y ^ 2|
          ≤ |dunklHeatKernel 1 τ 2 y| :=
            (mul_le_mul_of_nonneg_left h1y (abs_nonneg _)).trans_eq (mul_one _)
        _ = (dunklNormConst 1 * τ ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(2 ^ 2 + y ^ 2) / (2 * τ)) *
              |(dunklKernel 1 (((2 * y / τ : ℝ) : ℂ))).re| := by
            simp only [dunklHeatKernel_def, hτ, ↓reduceIte, abs_mul,
              show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num, abs_of_pos hnorm_pos,
              abs_of_pos (Real.exp_pos _)]
        _ ≤ (dunklNormConst 1 * τ ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(2 ^ 2 + y ^ 2) / (2 * τ)) *
              Real.exp (2 * |y| / τ) := by gcongr
        _ ≤ (dunklNormConst 1 * τ ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(1 / 2 : ℝ) / τ) := by
            rw [mul_assoc]; gcongr
    have hvol : volume.real (Set.Ioo (-1 : ℝ) 1) = 2 := by
      rw [Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
    calc |∫ y in Set.Ioo (-1 : ℝ) 1, d y|
        ≤ ∫ y in Set.Ioo (-1 : ℝ) 1, |d y| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Set.Ioo (-1 : ℝ) 1,
            (dunklNormConst 1 * τ ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(1 / 2 : ℝ) / τ) :=
          setIntegral_mono_on hd_int.integrableOn.abs (integrableOn_const (by simp))
            measurableSet_Ioo hbd_Ioo
      _ = err τ := by rw [setIntegral_const, smul_eq_mul, hvol]; dsimp [err]; ring
  simpa using hdiff_tend.add hlim_w

/-! ### 4. Dunkl Markov Transition Kernel, Trajectory Measure, and Càdlàg Paths -/

/-- The Dunkl Markov transition kernel `κ_τ^{(ν)}(x, dy) = d_τ^{(ν)}(x, y) |y|^{2ν} dy` for
`τ > 0` and `Kernel.id` for `τ ≤ 0` (`\eqref{HKexplicit}`–`\eqref{densityProperties}`). -/
def dunklTransitionKernel (ν : ℝ) (hν : 0 ≤ ν) (τ : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  if 0 < τ then
    have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure (by linarith)
    ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const ℝ (dunklMeasure ν))
      fun x y ↦ ENNReal.ofReal (dunklHeatKernel ν τ x y)
  else ProbabilityTheory.Kernel.id

/-- Definitional unfolding of `dunklTransitionKernel`. -/
theorem dunklTransitionKernel_def (ν : ℝ) (hν : 0 ≤ ν) (τ : ℝ) :
    dunklTransitionKernel ν hν τ =
      if 0 < τ then
        have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure (by linarith)
        ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const ℝ (dunklMeasure ν))
          fun x y ↦ ENNReal.ofReal (dunklHeatKernel ν τ x y)
      else ProbabilityTheory.Kernel.id := by rfl

/-- Evaluation of `dunklTransitionKernel` for `τ > 0`. -/
@[simp]
theorem dunklTransitionKernel_apply (ν : ℝ) (hν : 0 ≤ ν) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    dunklTransitionKernel ν hν τ x =
      (dunklMeasure ν).withDensity fun y ↦ ENNReal.ofReal (dunklHeatKernel ν τ x y) := by
  have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure (by linarith)
  have hm : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (dunklHeatKernel ν τ x y)) :=
    ENNReal.measurable_ofReal.comp (measurable_dunklHeatKernel (by linarith) τ)
  rw [dunklTransitionKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hτ h,
    Kernel.withDensity_apply _ hm, Kernel.const_apply]

/-- Evaluation of `dunklTransitionKernel` for `τ ≤ 0`. -/
@[simp]
theorem dunklTransitionKernel_apply_nonpos (ν : ℝ) (hν : 0 ≤ ν) {τ : ℝ} (hτ : τ ≤ 0) :
    dunklTransitionKernel ν hν τ = ProbabilityTheory.Kernel.id := by
  rw [dunklTransitionKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ)]

/-- Set-measure formula for `dunklTransitionKernel` (`τ > 0`). -/
theorem dunklTransitionKernel_apply_set (ν : ℝ) (hν : 0 ≤ ν) {τ : ℝ} (hτ : 0 < τ) (x : ℝ)
    (s : Set ℝ) :
    dunklTransitionKernel ν hν τ x s =
      ∫⁻ y in s, ENNReal.ofReal (dunklHeatKernel ν τ x y) ∂(dunklMeasure ν) := by
  have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure (by linarith)
  rw [dunklTransitionKernel_apply ν hν hτ x, withDensity_apply' _ s]

/-- `dunklTransitionKernel ν hν τ` is a Markov kernel for every `ν ≥ 0` and `τ : ℝ`. -/
instance instIsMarkovKernel_dunklTransitionKernel (ν : ℝ) (hν : 0 ≤ ν) (τ : ℝ) :
    ProbabilityTheory.IsMarkovKernel (dunklTransitionKernel ν hν τ) := by
  by_cases hτ : 0 < τ
  · refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [dunklTransitionKernel_apply_set ν hν hτ x Set.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_dunklHeatKernel (by linarith) τ x)
        (ae_of_all _ fun y ↦ dunklHeatKernel_nonneg hν τ x y),
      integral_dunklHeatKernel_right (by linarith : -1 / 2 < ν) hτ x, ENNReal.ofReal_one]
  · rw [dunklTransitionKernel_apply_nonpos ν hν (not_lt.mp hτ)]; infer_instance

/-- Chapman–Kolmogorov semigroup property of `dunklTransitionKernel` for `τ₁, τ₂ ≥ 0`. -/
theorem dunklTransitionKernel_comp (ν : ℝ) (hν : 0 ≤ ν) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    dunklTransitionKernel ν hν τ₁ ∘ₖ dunklTransitionKernel ν hν τ₂ =
      dunklTransitionKernel ν hν (τ₁ + τ₂) := by
  rcases hτ₁.eq_or_lt with rfl | hτ₁_pos; · simp
  rcases hτ₂.eq_or_lt with rfl | hτ₂_pos; · simp
  have : SigmaFinite (dunklMeasure ν) := sigmaFinite_dunklMeasure (by linarith)
  ext x s hs
  have hm_left : Measurable fun z : ℝ ↦ ENNReal.ofReal (dunklHeatKernel ν τ₂ x z) :=
    ENNReal.measurable_ofReal.comp ((continuous_dunklHeatKernel (ν := ν) (by linarith)
      hτ₂_pos).comp (f := fun z ↦ (x, z)) (by fun_prop)).measurable
  rw [Kernel.comp_apply' _ _ _ hs, dunklTransitionKernel_apply ν hν hτ₂_pos x,
    lintegral_withDensity_eq_lintegral_mul _ hm_left (Kernel.measurable_coe _ hs)]
  simp_rw [Pi.mul_apply]
  have hrew : (fun z : ℝ ↦ ENNReal.ofReal (dunklHeatKernel ν τ₂ x z) *
        dunklTransitionKernel ν hν τ₁ z s) = fun z : ℝ ↦ ∫⁻ y in s,
        ENNReal.ofReal (dunklHeatKernel ν τ₂ x z) * ENNReal.ofReal (dunklHeatKernel ν τ₁ z y)
        ∂(dunklMeasure ν) := by
    ext z
    have hmz : Measurable fun y : ℝ ↦ ENNReal.ofReal (dunklHeatKernel ν τ₁ z y) :=
      ENNReal.measurable_ofReal.comp ((continuous_dunklHeatKernel (ν := ν) (by linarith)
        hτ₁_pos).comp (f := fun y ↦ (z, y)) (by fun_prop)).measurable
    rw [dunklTransitionKernel_apply_set ν hν hτ₁_pos z s, ← lintegral_const_mul _ hmz]
  have hm2 : Measurable (Function.uncurry fun z y : ℝ ↦
      ENNReal.ofReal (dunklHeatKernel ν τ₂ x z) * ENNReal.ofReal (dunklHeatKernel ν τ₁ z y)) :=
    (hm_left.comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp (measurable_dunklHeatKernel (by linarith) τ₁))
  rw [hrew, lintegral_lintegral_swap hm2.aemeasurable,
    dunklTransitionKernel_apply_set ν hν (add_pos hτ₁_pos hτ₂_pos) x s]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  obtain ⟨K, _, hK⟩ := exists_dunklHeatKernel_bound_left (by linarith : -1 / 2 < ν) hτ₁_pos y
  have hint_prod : Integrable (fun z : ℝ ↦ dunklHeatKernel ν τ₂ x z * dunklHeatKernel ν τ₁ z y)
      (dunklMeasure ν) :=
    integrable_dunklHeatKernel_mul_bdd (by linarith : -1 / 2 < ν) (τ := τ₂) x
      ((continuous_dunklHeatKernel (ν := ν) (by linarith) hτ₁_pos).comp
        (f := fun z ↦ (z, y)) (by fun_prop)).measurable.aestronglyMeasurable hK
  have heq : (fun z : ℝ ↦ ENNReal.ofReal (dunklHeatKernel ν τ₂ x z) *
        ENNReal.ofReal (dunklHeatKernel ν τ₁ z y)) =
      fun z : ℝ ↦ ENNReal.ofReal (dunklHeatKernel ν τ₂ x z * dunklHeatKernel ν τ₁ z y) :=
    funext fun z ↦ (ENNReal.ofReal_mul (dunklHeatKernel_nonneg hν τ₂ x z)).symm
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ fun z ↦ mul_nonneg
      (dunklHeatKernel_nonneg hν τ₂ x z) (dunklHeatKernel_nonneg hν τ₁ z y)),
    dunklHeatKernel_add (by linarith) hτ₁_pos hτ₂_pos x y]

/-- One-step Markov kernel on path prefixes `Π _ : Finset.Iic n, ℝ → ℝ` induced by
`dunklTransitionKernel ν hν Δ`. -/
def dunklStepKernel (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (n : ℕ) :
    ProbabilityTheory.Kernel (Π _ : Finset.Iic n, ℝ) ℝ :=
  (dunklTransitionKernel ν hν Δ).comap
    (fun x : Π _ : Finset.Iic n, ℝ ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n))

instance instIsMarkovKernel_dunklStepKernel (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (dunklStepKernel ν hν Δ n) := by
  rw [dunklStepKernel]; infer_instance

/-- Ionescu–Tulcea trajectory probability measure on `ℕ → ℝ` for the discrete-time Dunkl
Markov chain with step size `Δ` and initial law `μ₀`. -/
def dunklTrajMeasure (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (μ₀ : Measure ℝ) : Measure (ℕ → ℝ) :=
  ProbabilityTheory.Kernel.trajMeasure μ₀ (dunklStepKernel ν hν Δ)

instance instIsProbabilityMeasure_dunklTrajMeasure (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (dunklTrajMeasure ν hν Δ μ₀) := by
  rw [dunklTrajMeasure]; infer_instance

/-- Initial-time marginal distribution of `dunklTrajMeasure`. -/
theorem dunklTrajMeasure_map_eval_zero (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (μ₀ : Measure ℝ) :
    (dunklTrajMeasure ν hν Δ μ₀).map (fun ω : ℕ → ℝ ↦ ω 0) = μ₀ := by
  let i0 : Finset.Iic 0 := ⟨0, Finset.mem_Iic.mpr le_rfl⟩
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℝ)
  have hi0 : Measurable (fun x : Π _ : Finset.Iic 0, ℝ ↦ x i0) := measurable_pi_apply i0
  have hf : (fun ω : ℕ → ℝ ↦ ω 0) =
      (fun x : Π _ : Finset.Iic 0, ℝ ↦ x i0) ∘ Preorder.frestrictLe 0 := rfl
  rw [dunklTrajMeasure, Kernel.trajMeasure, hf,
    ← Measure.map_map hi0 (Preorder.measurable_frestrictLe 0),
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map hi0 e.symm.measurable]
  have hid : ((fun x : Π _ : Finset.Iic 0, ℝ ↦ x i0) ∘ e.symm) = id := by ext x; rfl
  rw [hid, Measure.map_id]

/-- One-step pushforward identity for `dunklTrajMeasure`. -/
theorem dunklTrajMeasure_map_eval_succ (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] (n : ℕ) :
    (dunklTrajMeasure ν hν Δ μ₀).map (fun ω : ℕ → ℝ ↦ ω (n + 1)) =
      (dunklTransitionKernel ν hν Δ) ∘ₘ
        ((dunklTrajMeasure ν hν Δ μ₀).map (fun ω : ℕ → ℝ ↦ ω n)) := by
  let in_ : Finset.Iic n := ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  have hm_pair : Measurable (fun ω : ℕ → ℝ ↦ (Preorder.frestrictLe n ω, ω (n + 1))) :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
  have h1 : (dunklTrajMeasure ν hν Δ μ₀).map (fun ω : ℕ → ℝ ↦ ω (n + 1)) =
      ((dunklTrajMeasure ν hν Δ μ₀).map
        (fun ω : ℕ → ℝ ↦ (Preorder.frestrictLe n ω, ω (n + 1)))).snd := by
    rw [Measure.snd, Measure.map_map measurable_snd hm_pair]; rfl
  rw [h1, dunklTrajMeasure, ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
    Measure.snd_compProd]
  ext s hs
  have hp : Measurable (fun x : Π _ : Finset.Iic n, ℝ ↦ x in_) := measurable_pi_apply in_
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp_rw [dunklStepKernel, Kernel.comap_apply']
  rw [show (fun ω : ℕ → ℝ ↦ ω n) = (fun x : Π _ : Finset.Iic n, ℝ ↦ x in_) ∘
      Preorder.frestrictLe n from rfl,
    ← Measure.map_map hp (Preorder.measurable_frestrictLe n),
    lintegral_map (Kernel.measurable_coe _ hs) hp]

/-- `n`-step marginal law of `dunklTrajMeasure` for `Δ ≥ 0`. -/
theorem dunklTrajMeasure_map_eval (ν : ℝ) (hν : 0 ≤ ν) {Δ : ℝ} (hΔ : 0 ≤ Δ) (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] (n : ℕ) :
    (dunklTrajMeasure ν hν Δ μ₀).map (fun ω : ℕ → ℝ ↦ ω n) =
      (dunklTransitionKernel ν hν ((n : ℝ) * Δ)) ∘ₘ μ₀ := by
  induction n with
  | zero => simp [dunklTrajMeasure_map_eval_zero]
  | succ k ih =>
    rw [dunklTrajMeasure_map_eval_succ, ih, Measure.comp_assoc,
      dunklTransitionKernel_comp ν hν hΔ (mul_nonneg (Nat.cast_nonneg k) hΔ)]
    congr 2; push_cast; ring

/-- Markov property of the Dunkl trajectory kernel (`Kernel.condExp_traj`). -/
theorem dunklTraj_condExp (ν : ℝ) (hν : 0 ≤ ν) (Δ : ℝ) {a b : ℕ} (hab : a ≤ b)
    (x₀ : Π _ : Finset.Iic a, ℝ) {f : (ℕ → ℝ) → ℝ}
    (hf : Integrable f (ProbabilityTheory.Kernel.traj (dunklStepKernel ν hν Δ) a x₀)) :
    (ProbabilityTheory.Kernel.traj (dunklStepKernel ν hν Δ) a x₀)[f | Filtration.piLE b]
      =ᵐ[ProbabilityTheory.Kernel.traj (dunklStepKernel ν hν Δ) a x₀]
      fun x ↦ ∫ y, f y ∂ProbabilityTheory.Kernel.traj (dunklStepKernel ν hν Δ) b
        (Preorder.frestrictLe b x) :=
  ProbabilityTheory.Kernel.condExp_traj hab hf

/-- Piecewise-constant càdlàg interpolation `t ↦ ω ⌊c * t⌋₊` in `SkorokhodSpace ℝ` for `c ≥ 0`. -/
def dunklStepPath {c : ℝ} (hc : 0 ≤ c) (ω : ℕ → ℝ) : ProbabilityTheory.SkorokhodSpace ℝ :=
  ⟨fun t : ℝ≥0 ↦ ω ⌊c * (t : ℝ)⌋₊, ProbabilityTheory.isCadlag_floor_mul ω hc⟩

/-- Pointwise evaluation of `dunklStepPath`. -/
@[simp]
theorem dunklStepPath_apply {c : ℝ} (hc : 0 ≤ c) (ω : ℕ → ℝ) (t : ℝ≥0) :
    dunklStepPath hc ω t = ω ⌊c * (t : ℝ)⌋₊ := by rfl

/-- Measurability of `dunklStepPath : (ℕ → ℝ) → SkorokhodSpace ℝ` via the cylindrical `σ`-algebra.
-/
theorem measurable_dunklStepPath {c : ℝ} (hc : 0 ≤ c) : Measurable (dunklStepPath hc) := by
  rw [measurable_iff_comap_le, show ProbabilityTheory.SkorokhodSpace.instMeasurableSpace =
      ProbabilityTheory.SkorokhodSpace.cylindricalMeasurableSpace from
      ProbabilityTheory.SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    ProbabilityTheory.SkorokhodSpace.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (measurable_pi_apply ⌊c * (t : ℝ)⌋₊)

/-- Induced probability law on `SkorokhodSpace ℝ` of the piecewise-constant Dunkl jump paths. -/
def dunklSkorokhodMeasure (ν : ℝ) (hν : 0 ≤ ν) (Δ c : ℝ) (hc : 0 ≤ c) (μ₀ : Measure ℝ) :
    Measure (ProbabilityTheory.SkorokhodSpace ℝ) :=
  (dunklTrajMeasure ν hν Δ μ₀).map (dunklStepPath hc)

instance instIsProbabilityMeasure_dunklSkorokhodMeasure (ν : ℝ) (hν : 0 ≤ ν) (Δ c : ℝ)
    (hc : 0 ≤ c) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (dunklSkorokhodMeasure ν hν Δ c hc μ₀) :=
  ⟨by rw [dunklSkorokhodMeasure,
    Measure.map_apply (measurable_dunklStepPath hc) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Positive reflection-jump probability across the origin under `dunklTransitionKernel`. -/
theorem dunklTransitionKernel_Iio_pos (ν : ℝ) (hν : 0 ≤ ν) {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    0 < dunklTransitionKernel ν hν τ x (Set.Iio 0) := by
  rw [dunklTransitionKernel_apply_set ν hν hτ x (Set.Iio 0)]
  by_contra! h0
  have hae := (setLIntegral_eq_zero_iff' measurableSet_Iio
    (ENNReal.measurable_ofReal.comp ((continuous_dunklHeatKernel (by linarith) hτ).comp
      (f := fun y : ℝ ↦ (x, y)) (by fun_prop)).measurable).aemeasurable).mp
    (nonpos_iff_eq_zero.mp h0)
  have hfalse : ∀ᵐ y ∂(dunklMeasure ν), y ∉ Set.Iio (0 : ℝ) := by
    filter_upwards [hae] with y hy hy0
    exact (ENNReal.ofReal_pos.mpr (dunklHeatKernel_pos hν hτ x y)).ne' (hy hy0)
  have hnull : (dunklMeasure ν) (Set.Iio (0 : ℝ)) = 0 := by
    have h := ae_iff.mp hfalse
    simpa only [not_not, Set.ofPred_mem_eq] using h
  have hvol0 : volume (Set.Iio (0 : ℝ)) = 0 := volume_absolutelyContinuous_dunklMeasure ν hnull
  have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo (-2 : ℝ) (-1)) := by simp [Real.volume_Ioo]
  have hle : volume (Set.Ioo (-2 : ℝ) (-1)) ≤ volume (Set.Iio (0 : ℝ)) :=
    measure_mono fun y hy ↦ Set.mem_Iio.mpr (by linarith [(Set.mem_Ioo.mp hy).2])
  exact hpos.ne' (nonpos_iff_eq_zero.mp (hle.trans_eq hvol0))

/-- Any sequence `ω : ℕ → ℝ` with `ω 0 ≠ ω 1` defines a discontinuous càdlàg path in
`SkorokhodSpace ℝ`. -/
theorem not_continuous_dunklStepPath_of_ne {ω : ℕ → ℝ} (hne : ω 0 ≠ ω 1) :
    ¬ Continuous (dunklStepPath zero_le_one ω) := by
  intro hc
  let seq : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (1 - 1 / ((n : ℝ) + 2))
  have hlt : ∀ n : ℕ, seq n < 1 := fun n ↦ by
    rw [← Real.toNNReal_one, Real.toNNReal_lt_toNNReal_iff zero_lt_one]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    rw [show (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
      (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) ∘ (fun n : ℕ ↦ n + 1) by ext n; simp; ring]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hseq : Tendsto seq atTop (𝓝 (1 : ℝ≥0)) := by
    simpa [seq, Function.comp_def] using continuous_real_toNNReal.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.sub h0 :
        Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1))
  have hlim := (hc.continuousAt (x := (1 : ℝ≥0))).tendsto.comp hseq
  have hval : (fun n : ℕ ↦ dunklStepPath zero_le_one ω (seq n)) = fun _ ↦ ω 0 := by
    ext n; simp only [dunklStepPath_apply, one_mul]
    rw [Nat.floor_eq_zero.mpr (by exact_mod_cast hlt n)]
  have hval1 : dunklStepPath zero_le_one ω 1 = ω 1 := by simp [dunklStepPath_apply]
  simp only [Function.comp_def, hval, hval1] at hlim
  exact hne (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Explicit witness of a discontinuous càdlàg path in `SkorokhodSpace ℝ` via `dunklStepPath`. -/
theorem exists_dunklStepPath_not_continuous :
    ∃ X : ProbabilityTheory.SkorokhodSpace ℝ, ¬ Continuous X :=
  ⟨dunklStepPath zero_le_one (fun n ↦ if n = 0 then 1 else -1),
    not_continuous_dunklStepPath_of_ne (by norm_num)⟩

/-- Positive jump probability in `SkorokhodSpace ℝ`: starting from `x > 0` with step `Δ > 0`,
`dunklSkorokhodMeasure` assigns positive measure to discontinuous càdlàg paths. -/
theorem dunklTrajMeasure_jump_pos (ν : ℝ) (hν : 0 ≤ ν) {Δ x : ℝ} (hΔ : 0 < Δ) (hx : 0 < x) :
    0 < dunklSkorokhodMeasure ν hν Δ 1 zero_le_one (Measure.dirac x)
      {X : ProbabilityTheory.SkorokhodSpace ℝ | ¬ Continuous X} := by
  let S : Set (ℕ → ℝ) := {ω : ℕ → ℝ | 0 < ω 0 ∧ ω 1 < 0}
  have hsub : S ⊆ (dunklStepPath zero_le_one) ⁻¹'
      {X : ProbabilityTheory.SkorokhodSpace ℝ | ¬ Continuous X} := fun ω hω ↦
    not_continuous_dunklStepPath_of_ne (by linarith [hω.1, hω.2])
  have hpos_S : 0 < dunklTrajMeasure ν hν Δ (Measure.dirac x) S := by
    let i0 : Finset.Iic 0 := ⟨0, Finset.mem_Iic.mpr le_rfl⟩
    let T : Set ((Π _ : Finset.Iic 0, ℝ) × ℝ) := {u : Π _ : Finset.Iic 0, ℝ | 0 < u i0} ×ˢ Set.Iio 0
    have hmT1 : MeasurableSet {u : Π _ : Finset.Iic 0, ℝ | 0 < u i0} :=
      measurableSet_lt measurable_const (measurable_pi_apply i0)
    have hm_pair : Measurable (fun ω : ℕ → ℝ ↦ (Preorder.frestrictLe 0 ω, ω 1)) :=
      (Preorder.measurable_frestrictLe 0).prodMk (measurable_pi_apply 1)
    have hpre : S = (fun ω : ℕ → ℝ ↦ (Preorder.frestrictLe 0 ω, ω 1)) ⁻¹' T := by
      ext ω; simp [S, T, Preorder.frestrictLe_apply, i0]
    rw [hpre, ← Measure.map_apply hm_pair (hmT1.prod measurableSet_Iio), dunklTrajMeasure,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.compProd_apply (hmT1.prod measurableSet_Iio)]
    have hmap0 : (Kernel.trajMeasure (X := fun _ ↦ ℝ) (Measure.dirac x)
          (dunklStepKernel ν hν Δ)).map (Preorder.frestrictLe 0) =
        Measure.dirac (fun _ : Finset.Iic 0 ↦ x) := by
      rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp, Measure.map_dirac x]
      rfl
    have hpre_T : Prod.mk (fun _ : Finset.Iic 0 ↦ x) ⁻¹' T = Set.Iio 0 := by
      ext y; simp [T, hx]
    rw [hmap0, lintegral_dirac, hpre_T, dunklStepKernel, Kernel.comap_apply']
    exact dunklTransitionKernel_Iio_pos ν hν hΔ x
  exact hpos_S.trans_le ((measure_mono hsub).trans
    (Measure.le_map_apply (measurable_dunklStepPath zero_le_one).aemeasurable _))

end Papers.arxiv_2312_12895

end
