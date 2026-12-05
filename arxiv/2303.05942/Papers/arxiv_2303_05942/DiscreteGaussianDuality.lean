module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05942.DiscreteGaussianCumulants
public import Papers.arxiv_2303_05942.KilledExitHitting

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Relation
import TauCeti.Probability.Distributions.DiscreteGaussian.Moments
import TauCeti.Probability.Distributions.DiscreteGaussian.Transforms

/-!
# Modular Duality of Discrete Gaussian Theta Moments and Parity Expectations

First part of Section 7.3 (`main.tex:1258-1380`) of Salminen and Vignat (`arXiv:2303.05942v1`):

1. **Even-moment modular duality** (`theorem_DU1_REC`, `corollary_DU2_REC1`,
   `remark_variance_duality_lattice`, `corollary_DU3_REC2`, `corollary_DU4_REC3`): Maclaurin
   expansion of the shifted-lattice modular identity `modular_shifted_lattice` around $r = 0$,
   establishing the $2m$-th centered-moment duality between $\theta_3(k)$ and $\theta_3(k')$
   and its variance and lemniscatic specializations.
2. **Parity expectations and alternating first-moment duality** (`theorem_PR0_ODD`, `corollary_OE`,
   `corollary_OE_lemniscate`, `theorem_PR1`): expectations $\mathbb{E}[(-1)^{X_{\theta_2}}] = 0$
   and $\mathbb{E}[(-1)^{X_{\theta_3}}] = \sqrt{k'}$, odd/even integer probabilities, and the
   $\theta_2$ alternating first-moment duality deduced from `theorem_prop51_mod4`.

The Shannon-entropy duality and Kolmogorov distribution subsections of Section 7.3
(`main.tex:1381-1457`) are formalized in
`Papers.«arxiv-2303.05942».DiscreteGaussianEntropyKolmogorov`.
-/

public section

noncomputable section

open Complex Real Filter Topology MeasureTheory ProbabilityTheory Set Finset
open scoped Real ENNReal NNReal

namespace Papers.arxiv_2303_05942

/-! ### 1. Even-Moment Modular Duality (`DU1`–`DU4`) -/

/-- For an integrable real-valued function on a countable measurable-singleton space, the
weighted point-mass series `x ↦ μ.real {x} * f x` is summable. -/
theorem summable_measureReal_mul_of_integrable {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) : Summable fun x : X ↦ μ.real {x} * f x := by
  have hsum : HasSum (fun x : X ↦ ∫ y, f y ∂(μ {x} • Measure.dirac x))
      (∫ y, f y ∂Measure.sum (fun x : X ↦ μ {x} • Measure.dirac x)) :=
    hasSum_integral_measure (by rwa [Measure.sum_smul_dirac μ])
  refine hsum.summable.congr fun x ↦ ?_
  rw [integral_smul_measure, integral_dirac, measureReal_def, smul_eq_mul]

/-- Because `discreteGaussianTheta3Measure c` ($c > 0$) has mean $0$, its $p$-th central moment
coincides with its raw $p$-th moment $\int n^p\,d\mu_c$ for every $p \in \mathbb{N}$. -/
theorem centralMoment_discreteGaussianTheta3Measure_eq_integral {c : ℝ} (hc : 0 < c) (p : ℕ) :
    centralMoment (Int.cast : ℤ → ℝ) p (discreteGaussianTheta3Measure c) =
      ∫ n : ℤ, (n : ℝ) ^ p ∂discreteGaussianTheta3Measure c := by
  rw [centralMoment, integral_discreteGaussianTheta3Measure hc]
  exact integral_congr_ae (Eventually.of_forall fun n ↦ by simp [Pi.pow_apply])

/-- Zeroth central moment of `discreteGaussianTheta3Measure c` ($c > 0$) equals $1$. -/
theorem centralMoment_zero_discreteGaussianTheta3Measure {c : ℝ} (hc : 0 < c) :
    centralMoment (Int.cast : ℤ → ℝ) 0 (discreteGaussianTheta3Measure c) = 1 := by
  have := isProbabilityMeasure_discreteGaussianTheta3Measure hc
  rw [centralMoment_discreteGaussianTheta3Measure_eq_integral hc 0]
  simp only [pow_zero, integral_const, probReal_univ, one_smul]

/-- Complementary-modulus bounds and reciprocal `ellipticRatio` relation on $(0, 1)$. -/
theorem complementary_ellipticRatio {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < Real.sqrt (1 - k ^ 2) ∧ Real.sqrt (1 - k ^ 2) < 1 ∧
      Real.sqrt (1 - Real.sqrt (1 - k ^ 2) ^ 2) = k ∧
      ellipticRatio (Real.sqrt (1 - k ^ 2)) = 1 / ellipticRatio k := by
  have h1mk2 : 0 < 1 - k ^ 2 := by nlinarith
  have hk'0 : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr h1mk2
  have hk'_sq : Real.sqrt (1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1mk2.le
  have hk'1 : Real.sqrt (1 - k ^ 2) < 1 := by nlinarith [hk'_sq]
  have hcomp : Real.sqrt (1 - Real.sqrt (1 - k ^ 2) ^ 2) = k := by
    rw [hk'_sq, sub_sub_cancel, Real.sqrt_sq hk0.le]
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have hK' : 0 < TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) :=
    TauCeti.Real.legendreK_pos (by rw [hk'_sq]; nlinarith)
  refine ⟨hk'0, hk'1, hcomp, ?_⟩
  rw [ellipticRatio_apply, ellipticRatio_apply, hcomp, one_div_div]

private lemma hasSum_even_of_hasSum_sq {a : ℕ → ℝ} {r S : ℝ}
    (h : HasSum (fun m : ℕ ↦ a m * (r ^ 2) ^ m) S) :
    HasSum (fun k : ℕ ↦ (if Even k then a (k / 2) else 0) * r ^ k) S := by
  let f : ℕ → ℝ := fun k ↦ (if Even k then a (k / 2) else 0) * r ^ k
  have he : HasSum (fun m : ℕ ↦ f (2 * m)) S := by
    refine h.congr_fun fun m ↦ ?_
    dsimp only [f]
    have hev : Even (2 * m) := ⟨m, by omega⟩
    simp only [hev, ↓reduceIte, Nat.mul_div_cancel_left m two_pos, pow_mul]
  have ho : HasSum (fun m : ℕ ↦ f (2 * m + 1)) 0 := by
    refine hasSum_zero.congr_fun fun m ↦ ?_
    dsimp only [f]
    have hodd : ¬ Even (2 * m + 1) := by intro ⟨j, hj⟩; omega
    simp only [hodd, ↓reduceIte, zero_mul]
  simpa only [add_zero] using he.even_add_odd ho

private lemma integrable_cosh_mul_theta3 {s : ℝ} (_hs : 0 < s) (u : ℝ) :
    Integrable (fun n : ℤ ↦ Real.cosh (u * (n : ℝ))) (discreteGaussianTheta3Measure s) := by
  have h1 : Integrable (fun n : ℤ ↦ Real.exp (u * (n : ℝ))) (discreteGaussianTheta3Measure s) := by
    rw [discreteGaussianTheta3Measure_apply]
    exact TauCeti.Probability.integrable_exp_mul_intCast_discreteGaussianMeasure 0 _ u
  have h2 : Integrable (fun n : ℤ ↦ Real.exp (-u * (n : ℝ))) (discreteGaussianTheta3Measure s) := by
    rw [discreteGaussianTheta3Measure_apply]
    exact TauCeti.Probability.integrable_exp_mul_intCast_discreteGaussianMeasure 0 _ (-u)
  refine ((h1.add h2).div_const 2).congr (Eventually.of_forall fun n ↦ ?_)
  simp only [Pi.add_apply, neg_mul, ← Real.cosh_eq]

private lemma integral_exp_eq_integral_cosh_theta3 {s : ℝ} (hs : 0 < s) (u : ℝ) :
    ∫ n : ℤ, Real.exp (u * (n : ℝ)) ∂discreteGaussianTheta3Measure s =
      ∫ n : ℤ, Real.cosh (u * (n : ℝ)) ∂discreteGaussianTheta3Measure s := by
  have h1 : Integrable (fun n : ℤ ↦ Real.exp (u * (n : ℝ))) (discreteGaussianTheta3Measure s) := by
    rw [discreteGaussianTheta3Measure_apply]
    exact TauCeti.Probability.integrable_exp_mul_intCast_discreteGaussianMeasure 0 _ u
  have h2 : Integrable (fun n : ℤ ↦ Real.exp (-u * (n : ℝ))) (discreteGaussianTheta3Measure s) := by
    rw [discreteGaussianTheta3Measure_apply]
    exact TauCeti.Probability.integrable_exp_mul_intCast_discreteGaussianMeasure 0 _ (-u)
  have hneg : ∫ n : ℤ, Real.exp (-u * (n : ℝ)) ∂discreteGaussianTheta3Measure s =
      ∫ n : ℤ, Real.exp (u * (n : ℝ)) ∂discreteGaussianTheta3Measure s := by
    rw [integral_countable h2, integral_countable h1, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [Equiv.neg_apply, discreteGaussianTheta3Measure_singleton hs (-n),
      discreteGaussianTheta3Measure_singleton hs n, Int.cast_neg, neg_sq]
    congr 2; ring
  have hcosh : ∫ n : ℤ, Real.cosh (u * (n : ℝ)) ∂discreteGaussianTheta3Measure s =
      ((∫ n : ℤ, Real.exp (u * (n : ℝ)) ∂discreteGaussianTheta3Measure s) +
        ∫ n : ℤ, Real.exp (-u * (n : ℝ)) ∂discreteGaussianTheta3Measure s) / 2 := by
    rw [← integral_add h1 h2, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun n ↦ by simp [Real.cosh_eq, neg_mul])
  rw [hcosh, hneg]; ring

private lemma hasSum_integral_cosh_theta3 {s : ℝ} (hs : 0 < s) (a r : ℝ) :
    HasSum
      (fun j : ℕ ↦
        (a ^ (2 * j) / ((2 * j).factorial : ℝ) *
          centralMoment (Int.cast : ℤ → ℝ) (2 * j) (discreteGaussianTheta3Measure s)) *
          (r ^ 2) ^ j)
      (∫ n : ℤ, Real.cosh (a * (n : ℝ) * r) ∂discreteGaussianTheta3Measure s) := by
  let F : ℤ → ℕ → ℝ := fun n j ↦
    (discreteGaussianTheta3Measure s).real {n} *
      ((a * (n : ℝ) * r) ^ (2 * j) / ((2 * j).factorial : ℝ))
  have hdom : Summable fun p : ℤ × ℕ ↦ ‖F p.1 p.2‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have hrow_hasSum : ∀ n : ℤ,
        HasSum (fun j : ℕ ↦ ‖F n j‖)
          ((discreteGaussianTheta3Measure s).real {n} * Real.cosh (|a * r| * |(n : ℝ)|)) :=
      fun n ↦ by
        refine ((Real.hasSum_cosh (|a * r| * |(n : ℝ)|)).mul_left
          ((discreteGaussianTheta3Measure s).real {n})).congr_fun fun j ↦ ?_
        dsimp only [F]
        rw [show a * (n : ℝ) * r = (a * r) * (n : ℝ) by ring, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg measureReal_nonneg, abs_div,
          abs_of_pos (by positivity : 0 < ((2 * j).factorial : ℝ)), abs_pow, abs_mul]
    refine ⟨fun n ↦ (hrow_hasSum n).summable, ?_⟩
    have houter : Summable fun n : ℤ ↦
        (discreteGaussianTheta3Measure s).real {n} * Real.cosh (|a * r| * (n : ℝ)) :=
      summable_measureReal_mul_of_integrable (integrable_cosh_mul_theta3 hs |a * r|)
    refine houter.congr fun n ↦ ?_
    rw [(hrow_hasSum n).tsum_eq]
    congr 1
    rcases le_total 0 (n : ℝ) with hn | hn
    · rw [abs_of_nonneg hn]
    · rw [abs_of_nonpos hn, mul_neg, Real.cosh_neg]
  have hprod : Summable (Function.uncurry F) := Summable.of_norm hdom
  have hcol : Summable fun j : ℕ ↦ ∑' n : ℤ, F n j := summable_tsum_snd_of_summable_norm hdom
  have htot : (∑' j : ℕ, ∑' n : ℤ, F n j) =
      ∫ n : ℤ, Real.cosh (a * (n : ℝ) * r) ∂discreteGaussianTheta3Measure s := by
    rw [hprod.tsum_comm, integral_countable
      ((integrable_cosh_mul_theta3 hs (a * r)).congr
        (Eventually.of_forall fun n ↦
          show Real.cosh (a * r * (n : ℝ)) = Real.cosh (a * (n : ℝ) * r) by congr 1; ring))]
    refine tsum_congr fun n ↦ ?_
    rw [smul_eq_mul, ← ((Real.hasSum_cosh (a * (n : ℝ) * r)).mul_left
      ((discreteGaussianTheta3Measure s).real {n})).tsum_eq]
  rw [← htot]
  refine hcol.hasSum.congr_fun fun j ↦ ?_
  have hint_pow : Integrable (fun n : ℤ ↦ (n : ℝ) ^ (2 * j)) (discreteGaussianTheta3Measure s) := by
    rw [discreteGaussianTheta3Measure_apply]
    exact TauCeti.Probability.integrable_pow_intCast_discreteGaussianMeasure 0 _ (2 * j)
  rw [centralMoment_discreteGaussianTheta3Measure_eq_integral hs (2 * j),
    integral_countable hint_pow, ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rw [smul_eq_mul, mul_pow, mul_pow, ← pow_mul]
  ring

private lemma hasSum_integral_cos_theta3 {c : ℝ} (hc : 0 < c) (r : ℝ) :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ) *
          centralMoment (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure c)) *
          (r ^ 2) ^ m)
      (∫ n : ℤ, Real.cos (2 * (n : ℝ) * Real.pi * r) ∂discreteGaussianTheta3Measure c) := by
  let G : ℤ → ℕ → ℝ := fun n m ↦
    (discreteGaussianTheta3Measure c).real {n} *
      ((-1 : ℝ) ^ m * (2 * (n : ℝ) * Real.pi * r) ^ (2 * m) / ((2 * m).factorial : ℝ))
  have hdom : Summable fun p : ℤ × ℕ ↦ ‖G p.1 p.2‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have hrow_hasSum : ∀ n : ℤ,
        HasSum (fun m : ℕ ↦ ‖G n m‖)
          ((discreteGaussianTheta3Measure c).real {n} *
            Real.cosh (|2 * Real.pi * r| * |(n : ℝ)|)) := fun n ↦ by
      refine ((Real.hasSum_cosh (|2 * Real.pi * r| * |(n : ℝ)|)).mul_left
        ((discreteGaussianTheta3Measure c).real {n})).congr_fun fun m ↦ ?_
      dsimp only [G]
      rw [show 2 * (n : ℝ) * Real.pi * r = (2 * Real.pi * r) * (n : ℝ) by ring, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg measureReal_nonneg, abs_div,
        abs_of_pos (by positivity : 0 < ((2 * m).factorial : ℝ)), abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, abs_pow, abs_mul]
    refine ⟨fun n ↦ (hrow_hasSum n).summable, ?_⟩
    have houter : Summable fun n : ℤ ↦
        (discreteGaussianTheta3Measure c).real {n} * Real.cosh (|2 * Real.pi * r| * (n : ℝ)) :=
      summable_measureReal_mul_of_integrable (integrable_cosh_mul_theta3 hc |2 * Real.pi * r|)
    refine houter.congr fun n ↦ ?_
    rw [(hrow_hasSum n).tsum_eq]
    congr 1
    rcases le_total 0 (n : ℝ) with hn | hn
    · rw [abs_of_nonneg hn]
    · rw [abs_of_nonpos hn, mul_neg, Real.cosh_neg]
  have hprod : Summable (Function.uncurry G) := Summable.of_norm hdom
  have hcol : Summable fun m : ℕ ↦ ∑' n : ℤ, G n m := summable_tsum_snd_of_summable_norm hdom
  have hcos_int : Integrable (fun n : ℤ ↦ Real.cos (2 * (n : ℝ) * Real.pi * r))
      (discreteGaussianTheta3Measure c) := by
    have := isProbabilityMeasure_discreteGaussianTheta3Measure hc
    exact (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun n ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have htot : (∑' m : ℕ, ∑' n : ℤ, G n m) =
      ∫ n : ℤ, Real.cos (2 * (n : ℝ) * Real.pi * r) ∂discreteGaussianTheta3Measure c := by
    rw [hprod.tsum_comm, integral_countable hcos_int]
    refine tsum_congr fun n ↦ ?_
    rw [smul_eq_mul, ← ((Real.hasSum_cos (2 * (n : ℝ) * Real.pi * r)).mul_left
      ((discreteGaussianTheta3Measure c).real {n})).tsum_eq]
  rw [← htot]
  refine hcol.hasSum.congr_fun fun m ↦ ?_
  have hint_pow : Integrable (fun n : ℤ ↦ (n : ℝ) ^ (2 * m)) (discreteGaussianTheta3Measure c) := by
    rw [discreteGaussianTheta3Measure_apply]
    exact TauCeti.Probability.integrable_pow_intCast_discreteGaussianMeasure 0 _ (2 * m)
  rw [centralMoment_discreteGaussianTheta3Measure_eq_integral hc (2 * m),
    integral_countable hint_pow, ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  dsimp only [G]
  rw [smul_eq_mul, mul_pow, mul_pow, ← pow_mul]
  ring

private lemma modular_theta3_cosh_eq_cos {c : ℝ} (hc : 0 < c) (r : ℝ) :
    Real.exp (-Real.pi * r ^ 2 / c) *
        (∫ n : ℤ, Real.cosh (2 * Real.pi / c * (n : ℝ) * r)
          ∂discreteGaussianTheta3Measure (1 / c)) =
      ∫ n : ℤ, Real.cos (2 * (n : ℝ) * Real.pi * r) ∂discreteGaussianTheta3Measure c := by
  have hinv : 0 < 1 / c := one_div_pos.mpr hc
  have h3c : 0 < theta3Real c := theta3Real_pos hc
  have hmod := modular_shifted_lattice r hc
  have hzero := theta3_zero_modular_real hc
  have hcos_int : Integrable (fun n : ℤ ↦ Real.cos (2 * (n : ℝ) * Real.pi * r))
      (discreteGaussianTheta3Measure c) := by
    have := isProbabilityMeasure_discreteGaussianTheta3Measure hc
    exact (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun n ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hrhs : ∫ n : ℤ, Real.cos (2 * (n : ℝ) * Real.pi * r) ∂discreteGaussianTheta3Measure c =
      (∑' n : ℤ, Real.exp (-c * Real.pi * (n : ℝ) ^ 2) *
        Real.cos (2 * (n : ℝ) * Real.pi * r)) / theta3Real c := by
    rw [integral_countable hcos_int, ← tsum_div_const]
    exact tsum_congr fun n ↦ by
      rw [discreteGaussianTheta3Measure_singleton hc n, smul_eq_mul, div_mul_eq_mul_div]
  have hexp_int : Integrable (fun n : ℤ ↦ Real.exp ((-2 * Real.pi * r / c) * (n : ℝ)))
      (discreteGaussianTheta3Measure (1 / c)) := by
    rw [discreteGaussianTheta3Measure_apply]
    exact TauCeti.Probability.integrable_exp_mul_intCast_discreteGaussianMeasure 0 _ _
  have hlhs_cosh :
      ∫ n : ℤ, Real.cosh (2 * Real.pi / c * (n : ℝ) * r)
          ∂discreteGaussianTheta3Measure (1 / c) =
        ∫ n : ℤ, Real.exp ((-2 * Real.pi * r / c) * (n : ℝ))
          ∂discreteGaussianTheta3Measure (1 / c) := by
    rw [integral_exp_eq_integral_cosh_theta3 hinv (-2 * Real.pi * r / c)]
    refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [show (-2 * Real.pi * r / c) * (n : ℝ) = -(2 * Real.pi / c * (n : ℝ) * r) by ring,
      Real.cosh_neg]
  rw [hlhs_cosh, integral_countable hexp_int, hrhs, ← hmod]
  have hpull' : Real.exp (-Real.pi * r ^ 2 / c) *
        (∑' n : ℤ, (discreteGaussianTheta3Measure (1 / c)).real {n} •
          Real.exp ((-2 * Real.pi * r / c) * (n : ℝ))) =
      (∑' n : ℤ, Real.exp (-Real.pi * (r + (n : ℝ)) ^ 2 / c)) /
        (Real.sqrt c * theta3Real c) := by
    rw [← tsum_mul_left, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    rw [discreteGaussianTheta3Measure_singleton hinv n, ← hzero, smul_eq_mul,
      show Real.exp (-Real.pi * r ^ 2 / c) *
        (Real.exp (-(1 / c) * Real.pi * (n : ℝ) ^ 2) / (Real.sqrt c * theta3Real c) *
          Real.exp ((-2 * Real.pi * r / c) * (n : ℝ))) =
        (Real.exp (-Real.pi * r ^ 2 / c) * Real.exp (-(1 / c) * Real.pi * (n : ℝ) ^ 2) *
          Real.exp ((-2 * Real.pi * r / c) * (n : ℝ))) / (Real.sqrt c * theta3Real c) by ring,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; field_simp [hc.ne']; ring
  rw [hpull']
  field_simp [(Real.sqrt_pos.mpr hc).ne', h3c.ne']

/-- Modular duality for the $2m$-th centered moments of two $\theta_3$-distributed random variables
with complementary elliptic moduli $k \in (0, 1)$ and $k' = \sqrt{1 - k^2}$:
$$\frac{\mu_{2m}(\theta_3(k))}{K(k)^{2m}} - (-1)^m \frac{\mu_{2m}(\theta_3(k'))}{K(k')^{2m}}
= \sum_{l=1}^m \frac{(2m)!}{l!\,(2m - 2l)!} \frac{(-1)^{m-l}}{(4\pi K(k) K(k'))^l}
\frac{\mu_{2m-2l}(\theta_3(k'))}{K(k')^{2(m-l)}}.$$ -/
theorem theorem_DU1_REC {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {m : ℕ} (_hm : 1 ≤ m) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    centralMoment (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure (ellipticRatio k)) /
        TauCeti.Real.legendreK k ^ (2 * m) -
      (-1 : ℝ) ^ m *
        (centralMoment (Int.cast : ℤ → ℝ) (2 * m)
            (discreteGaussianTheta3Measure (ellipticRatio k')) /
          TauCeti.Real.legendreK k' ^ (2 * m)) =
      ∑ l ∈ Finset.Icc 1 m,
        (((2 * m).factorial : ℝ) / ((l.factorial : ℝ) * ((2 * m - 2 * l).factorial : ℝ))) *
          ((-1 : ℝ) ^ (m - l) /
            (4 * Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK k') ^ l) *
          (centralMoment (Int.cast : ℤ → ℝ) (2 * m - 2 * l)
              (discreteGaussianTheta3Measure (ellipticRatio k')) /
            TauCeti.Real.legendreK k' ^ (2 * (m - l))) := by
  intro k'
  rcases complementary_ellipticRatio hk0 hk1 with ⟨hk'0, hk'1, _, hratio_k'⟩
  set c : ℝ := ellipticRatio k
  have hc : 0 < c := ellipticRatio_pos hk0 hk1
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have hK' : 0 < TauCeti.Real.legendreK k' := ellipticRatio_pos hk'0 hk'1 |> fun _ ↦
    TauCeti.Real.legendreK_pos (by dsimp [k']; rw [Real.sq_sqrt (by nlinarith)]; nlinarith)
  let a : ℕ → ℝ := fun l ↦ (-Real.pi / c) ^ l / (l.factorial : ℝ)
  let b : ℕ → ℝ := fun j ↦
    (2 * Real.pi / c) ^ (2 * j) / ((2 * j).factorial : ℝ) *
      centralMoment (Int.cast : ℤ → ℝ) (2 * j) (discreteGaussianTheta3Measure (1 / c))
  let d : ℕ → ℝ := fun p ↦
    (-1 : ℝ) ^ p * (2 * Real.pi) ^ (2 * p) / ((2 * p).factorial : ℝ) *
      centralMoment (Int.cast : ℤ → ℝ) (2 * p) (discreteGaussianTheta3Measure c)
  let F : ℝ → ℝ := fun r ↦
    ∫ n : ℤ, Real.cos (2 * (n : ℝ) * Real.pi * r) ∂discreteGaussianTheta3Measure c
  have hd_pow : ∀ r : ℝ, |r| < 1 →
      HasSum (fun q : ℕ ↦ (if Even q then d (q / 2) else 0) * r ^ q) (F (0 + r)) := fun r _ ↦ by
    rw [zero_add]
    exact hasSum_even_of_hasSum_sq (a := d) (hasSum_integral_cos_theta3 hc r)
  have hab_pow : ∀ r : ℝ, |r| < 1 →
      HasSum (fun q : ℕ ↦
        (if Even q then ∑ lj ∈ Finset.antidiagonal (q / 2), a lj.1 * b lj.2 else 0) * r ^ q)
        (F (0 + r)) := fun r _ ↦ by
    rw [zero_add]
    refine hasSum_even_of_hasSum_sq
      (a := fun p ↦ ∑ lj ∈ Finset.antidiagonal p, a lj.1 * b lj.2) ?_
    have ha_sum : HasSum (fun l : ℕ ↦ a l * (r ^ 2) ^ l) (Real.exp (-Real.pi * r ^ 2 / c)) := by
      have hexp := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-Real.pi * r ^ 2 / c)
      rw [← Real.exp_eq_exp_ℝ] at hexp
      refine hexp.congr_fun fun l ↦ ?_
      dsimp only [a]
      rw [show -Real.pi * r ^ 2 / c = (-Real.pi / c) * r ^ 2 by ring, mul_pow]
      ring
    have ha_norm : Summable fun l : ℕ ↦ ‖a l * (r ^ 2) ^ l‖ := by
      have hexp := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Real.pi * r ^ 2 / c)).summable
      refine hexp.congr fun l ↦ ?_
      dsimp only [a]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_div, abs_neg,
        abs_of_pos Real.pi_pos, abs_of_pos hc,
        abs_of_pos (by positivity : 0 < (l.factorial : ℝ)),
        abs_of_nonneg (pow_nonneg (sq_nonneg r) l),
        show Real.pi * r ^ 2 / c = (Real.pi / c) * r ^ 2 by ring, mul_pow]
      ring
    have hb_sum : HasSum (fun j : ℕ ↦ b j * (r ^ 2) ^ j)
        (∫ n : ℤ, Real.cosh (2 * Real.pi / c * (n : ℝ) * r)
          ∂discreteGaussianTheta3Measure (1 / c)) :=
      hasSum_integral_cosh_theta3 (one_div_pos.mpr hc) (2 * Real.pi / c) r
    have hb_norm : Summable fun j : ℕ ↦ ‖b j * (r ^ 2) ^ j‖ := by
      refine hb_sum.summable.congr fun j ↦ ?_
      dsimp only [b]
      have hcm_nn : 0 ≤ centralMoment (Int.cast : ℤ → ℝ) (2 * j)
          (discreteGaussianTheta3Measure (1 / c)) := by
        rw [centralMoment_discreteGaussianTheta3Measure_eq_integral (one_div_pos.mpr hc)]
        exact integral_nonneg fun n ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) j
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (by positivity) hcm_nn) (pow_nonneg (sq_nonneg r) j))]
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm
    have hsum_prod : Summable fun p : ℕ ↦
        (∑ lj ∈ Finset.antidiagonal p, a lj.1 * b lj.2) * (r ^ 2) ^ p := by
      refine (summable_norm_sum_mul_antidiagonal_of_summable_norm ha_norm hb_norm).of_norm.congr
        fun p ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun lj hlj ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hlj, pow_add]; ring
    dsimp only [F]
    rw [← modular_theta3_cosh_eq_cos hc r, ← ha_sum.tsum_eq, ← hb_sum.tsum_eq, hcauchy]
    have htsum_eq :
        (∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
            a kl.1 * (r ^ 2) ^ kl.1 * (b kl.2 * (r ^ 2) ^ kl.2)) =
          ∑' p : ℕ, (∑ lj ∈ Finset.antidiagonal p, a lj.1 * b lj.2) * (r ^ 2) ^ p := by
      refine tsum_congr fun p ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun lj hlj ↦ ?_
      rw [← Finset.mem_antidiagonal.mp hlj, pow_add]; ring
    rw [htsum_eq]
    exact hsum_prod.hasSum
  have h1 := iteratedDeriv_of_hasSum_pow one_pos hd_pow (2 * m)
  have h2 := iteratedDeriv_of_hasSum_pow one_pos hab_pow (2 * m)
  have hev : Even (2 * m) := ⟨m, by omega⟩
  simp only [hev, ↓reduceIte, Nat.mul_div_cancel_left m two_pos] at h1 h2
  have hcoeff : d m = ∑ lj ∈ Finset.antidiagonal m, a lj.1 * b lj.2 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))) (h1.symm.trans h2)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l j ↦ a l * b j) m,
    Finset.sum_range_succ'] at hcoeff
  have hIcc : (∑ j ∈ Finset.range m, a (j + 1) * b (m - (j + 1))) =
      ∑ l ∈ Finset.Icc 1 m, a l * b (m - l) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
    · intro _ _ _ _ h; omega
    · intro l hl
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hlm⟩
      exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intros; rfl
  rw [hIcc, Nat.sub_zero] at hcoeff
  have ha0 : a 0 = 1 := by simp [a]
  rw [ha0, one_mul] at hcoeff
  have hc_def : c = TauCeti.Real.legendreK k' / TauCeti.Real.legendreK k := ellipticRatio_apply k
  have h1c : 1 / c = ellipticRatio k' := hratio_k'.symm
  have hfac_ne : ((2 * m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  have h2pi_ne : (2 * Real.pi) ^ (2 * m) ≠ 0 := by positivity
  have hm1_sq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hlhs_eq :
      centralMoment (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure c) /
          TauCeti.Real.legendreK k ^ (2 * m) -
        (-1 : ℝ) ^ m *
          (centralMoment (Int.cast : ℤ → ℝ) (2 * m)
              (discreteGaussianTheta3Measure (ellipticRatio k')) /
            TauCeti.Real.legendreK k' ^ (2 * m)) =
      ((-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) /
          ((2 * Real.pi) ^ (2 * m) * TauCeti.Real.legendreK k ^ (2 * m))) * (d m - b m) := by
    dsimp only [d, b]
    rw [h1c]
    set μ₁ := centralMoment (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure c)
    set μ₂ := centralMoment (Int.cast : ℤ → ℝ) (2 * m)
      (discreteGaussianTheta3Measure (ellipticRatio k'))
    rw [hc_def, mul_sub]
    have hterm1 :
        ((-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) /
            ((2 * Real.pi) ^ (2 * m) * TauCeti.Real.legendreK k ^ (2 * m))) *
          ((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ) * μ₁) =
        μ₁ / TauCeti.Real.legendreK k ^ (2 * m) := by
      calc ((-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) /
              ((2 * Real.pi) ^ (2 * m) * TauCeti.Real.legendreK k ^ (2 * m))) *
            ((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ) * μ₁)
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
              (((2 * m).factorial : ℝ) * (2 * Real.pi) ^ (2 * m) * μ₁ /
                (((2 * Real.pi) ^ (2 * m) * TauCeti.Real.legendreK k ^ (2 * m)) *
                  ((2 * m).factorial : ℝ))) := by ring
        _ = μ₁ / TauCeti.Real.legendreK k ^ (2 * m) := by
            rw [hm1_sq, one_mul]; field_simp [hfac_ne, h2pi_ne, hK.ne']
    have hterm2 :
        ((-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) /
            ((2 * Real.pi) ^ (2 * m) * TauCeti.Real.legendreK k ^ (2 * m))) *
          ((2 * Real.pi / (TauCeti.Real.legendreK k' / TauCeti.Real.legendreK k)) ^ (2 * m) /
            ((2 * m).factorial : ℝ) * μ₂) =
        (-1 : ℝ) ^ m * (μ₂ / TauCeti.Real.legendreK k' ^ (2 * m)) := by
      rw [div_div_eq_mul_div, div_pow, mul_pow]
      field_simp [hfac_ne, h2pi_ne, hK.ne', hK'.ne']
      ring
    rw [hterm1, hterm2]
  rw [hlhs_eq, show d m - b m = ∑ l ∈ Finset.Icc 1 m, a l * b (m - l) by linarith [hcoeff],
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨_, hlm⟩
  dsimp only [a, b]
  rw [h1c, show 2 * (m - l) = 2 * m - 2 * l by omega]
  have hsign : (-1 : ℝ) ^ m * (-Real.pi / c) ^ l =
      (-1 : ℝ) ^ (m - l) * (Real.pi / c) ^ l := by
    rw [show -Real.pi / c = (-1 : ℝ) * (Real.pi / c) by ring, mul_pow, ← mul_assoc]
    congr 1
    have hml : m = (m - l) + l := by omega
    conv_lhs => rw [hml]
    rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  have h_alg :
      ((-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) /
          ((2 * Real.pi) ^ (2 * m) * TauCeti.Real.legendreK k ^ (2 * m))) *
        ((-Real.pi / c) ^ l / (l.factorial : ℝ) *
          ((2 * Real.pi / c) ^ (2 * m - 2 * l) / ((2 * m - 2 * l).factorial : ℝ))) =
      (((2 * m).factorial : ℝ) / ((l.factorial : ℝ) * ((2 * m - 2 * l).factorial : ℝ))) *
        ((-1 : ℝ) ^ (m - l) /
          (4 * Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK k') ^ l) /
        TauCeti.Real.legendreK k' ^ (2 * m - 2 * l) := by
    have hsplit_2m : 2 * m = 2 * l + (2 * m - 2 * l) := by omega
    have h2pi_pow : (2 * Real.pi) ^ (2 * m) =
        (4 * Real.pi ^ 2) ^ l * (2 * Real.pi) ^ (2 * m - 2 * l) := by
      conv_lhs => rw [hsplit_2m]
      rw [pow_add, pow_mul]
      congr 1; ring
    have hK_pow : TauCeti.Real.legendreK k ^ (2 * m) =
        TauCeti.Real.legendreK k ^ (2 * l) * TauCeti.Real.legendreK k ^ (2 * m - 2 * l) := by
      conv_lhs => rw [hsplit_2m]
      exact pow_add _ _ _
    have hl_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hml_ne : ((2 * m - 2 * l).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc ((-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) /
            ((2 * Real.pi) ^ (2 * m) * TauCeti.Real.legendreK k ^ (2 * m))) *
          ((-Real.pi / c) ^ l / (l.factorial : ℝ) *
            ((2 * Real.pi / c) ^ (2 * m - 2 * l) / ((2 * m - 2 * l).factorial : ℝ)))
        = (((2 * m).factorial : ℝ) / ((l.factorial : ℝ) * ((2 * m - 2 * l).factorial : ℝ))) *
            (((-1 : ℝ) ^ m * (-Real.pi / c) ^ l) * (2 * Real.pi / c) ^ (2 * m - 2 * l) /
              ((2 * Real.pi) ^ (2 * m) * TauCeti.Real.legendreK k ^ (2 * m))) := by ring
      _ = (((2 * m).factorial : ℝ) / ((l.factorial : ℝ) * ((2 * m - 2 * l).factorial : ℝ))) *
            ((-1 : ℝ) ^ (m - l) /
              (4 * Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK k') ^ l) /
            TauCeti.Real.legendreK k' ^ (2 * m - 2 * l) := by
          rw [hsign, h2pi_pow, hK_pow, hc_def, div_div_eq_mul_div, div_div_eq_mul_div,
            div_pow, div_pow, pow_mul _ 2 l]
          field_simp [Real.pi_ne_zero, hK.ne', hK'.ne', hl_ne, hml_ne]
          ring
  calc ((-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) /
          ((2 * Real.pi) ^ (2 * m) * TauCeti.Real.legendreK k ^ (2 * m))) *
        ((-Real.pi / c) ^ l / (l.factorial : ℝ) *
          ((2 * Real.pi / c) ^ (2 * m - 2 * l) / ((2 * m - 2 * l).factorial : ℝ) *
            centralMoment (Int.cast : ℤ → ℝ) (2 * m - 2 * l)
              (discreteGaussianTheta3Measure (ellipticRatio k'))))
      = (((-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) /
            ((2 * Real.pi) ^ (2 * m) * TauCeti.Real.legendreK k ^ (2 * m))) *
          ((-Real.pi / c) ^ l / (l.factorial : ℝ) *
            ((2 * Real.pi / c) ^ (2 * m - 2 * l) / ((2 * m - 2 * l).factorial : ℝ)))) *
          centralMoment (Int.cast : ℤ → ℝ) (2 * m - 2 * l)
            (discreteGaussianTheta3Measure (ellipticRatio k')) := by ring
    _ = (((2 * m).factorial : ℝ) / ((l.factorial : ℝ) * ((2 * m - 2 * l).factorial : ℝ))) *
          ((-1 : ℝ) ^ (m - l) /
            (4 * Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK k') ^ l) *
          (centralMoment (Int.cast : ℤ → ℝ) (2 * m - 2 * l)
              (discreteGaussianTheta3Measure (ellipticRatio k')) /
            TauCeti.Real.legendreK k' ^ (2 * m - 2 * l)) := by
          rw [h_alg]; ring

/-- Specialization $m = 1$ of `theorem_DU1_REC`:
$$\frac{\mu_2(\theta_3(k))}{K(k)^2} + \frac{\mu_2(\theta_3(k'))}{K(k')^2}
= \frac{1}{2\pi K(k) K(k')}.$$ -/
theorem corollary_DU2_REC1 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    centralMoment (Int.cast : ℤ → ℝ) 2 (discreteGaussianTheta3Measure (ellipticRatio k)) /
        TauCeti.Real.legendreK k ^ 2 +
      centralMoment (Int.cast : ℤ → ℝ) 2 (discreteGaussianTheta3Measure (ellipticRatio k')) /
        TauCeti.Real.legendreK k' ^ 2 =
      1 / (2 * Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK k') := by
  intro k'
  rcases complementary_ellipticRatio hk0 hk1 with ⟨hk'0, hk'1, _, _⟩
  have h1 := theorem_DU1_REC hk0 hk1 (m := 1) le_rfl
  dsimp only at h1
  rw [Finset.Icc_self] at h1
  simp only [Finset.sum_singleton, Nat.sub_self, mul_zero, Nat.factorial, Nat.succ_eq_add_one,
    Nat.zero_add, Nat.cast_add, Nat.cast_one, pow_zero, pow_one, mul_one, div_one,
    centralMoment_zero_discreteGaussianTheta3Measure (ellipticRatio_pos hk'0 hk'1)] at h1
  dsimp only [k'] at *
  have hK : TauCeti.Real.legendreK k ≠ 0 :=
    (TauCeti.Real.legendreK_pos (by nlinarith)).ne'
  have hK' : TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) ≠ 0 :=
    (TauCeti.Real.legendreK_pos (by rw [Real.sq_sqrt (by nlinarith)]; nlinarith)).ne'
  field_simp [Real.pi_ne_zero, hK, hK'] at h1 ⊢
  linarith

/-- Lattice-parameter variance duality for `discreteGaussianTheta3Measure`: for every $c > 0$,
$$c\,\sigma^2(\theta_3(c)) + \frac{1}{c}\,\sigma^2(\theta_3(1/c)) = \frac{1}{2\pi}.$$ -/
theorem remark_variance_duality_lattice {c : ℝ} (hc : 0 < c) :
    c * variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) +
      (1 / c) * variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (1 / c)) =
      1 / (2 * Real.pi) := by
  rcases ellipticModulusOfLattice_mem_Ioo hc with ⟨hk0, hk1⟩
  set k : ℝ := ellipticModulusOfLattice c
  have hc_eq : ellipticRatio k = c := ellipticRatio_ellipticModulusOfLattice hc
  rcases complementary_ellipticRatio hk0 hk1 with ⟨hk'0, hk'1, _, hc'_eq⟩
  have hrec1 := corollary_DU2_REC1 hk0 hk1
  dsimp only at hrec1
  rw [hc_eq] at hc'_eq
  rw [centralMoment_two_eq_variance (by fun_prop),
    centralMoment_two_eq_variance (by fun_prop), hc_eq, hc'_eq] at hrec1
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have hK' : 0 < TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) :=
    TauCeti.Real.legendreK_pos (by rw [Real.sq_sqrt (by nlinarith)]; nlinarith)
  have hc_def : c = TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) / TauCeti.Real.legendreK k :=
    hc_eq ▸ ellipticRatio_apply k
  set v₁ := variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c)
  set v₂ := variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure (1 / c))
  rw [hc_def]
  field_simp [hK.ne', hK'.ne', Real.pi_ne_zero] at hrec1 ⊢
  linarith

/-- Self-dual lemniscatic specialization ($c = 1$, $k = 1/\sqrt{2}$) of `theorem_DU1_REC` for every
$m \ge 1$:
$$(1 - (-1)^m)\frac{\mu_{2m}(\theta_3(1))}{K(1/\sqrt{2})^{2m}}
= \sum_{l=1}^m \frac{(2m)!}{l!\,(2(m-l))!} \frac{(-1)^{m-l}}{(4\pi K(1/\sqrt{2})^2)^l}
\frac{\mu_{2m-2l}(\theta_3(1))}{K(1/\sqrt{2})^{2(m-l)}}.$$ -/
theorem corollary_DU3_REC2 {m : ℕ} (hm : 1 ≤ m) :
    let k : ℝ := 1 / Real.sqrt 2
    (1 - (-1 : ℝ) ^ m) *
        (centralMoment (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure 1) /
          TauCeti.Real.legendreK k ^ (2 * m)) =
      ∑ l ∈ Finset.Icc 1 m,
        (((2 * m).factorial : ℝ) / ((l.factorial : ℝ) * ((2 * (m - l)).factorial : ℝ))) *
          ((-1 : ℝ) ^ (m - l) / (4 * Real.pi * TauCeti.Real.legendreK k ^ 2) ^ l) *
          (centralMoment (Int.cast : ℤ → ℝ) (2 * m - 2 * l) (discreteGaussianTheta3Measure 1) /
            TauCeti.Real.legendreK k ^ (2 * (m - l))) := by
  intro k
  have hk0 : 0 < k := by dsimp [k]; positivity
  have hsq2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hk1 : k < 1 := by
    dsimp [k]
    have hgt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    exact (div_lt_one (by positivity)).mpr hgt1
  have hk' : Real.sqrt (1 - k ^ 2) = k := by
    dsimp [k]; rw [hsq2, show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by rw [hsq2]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hc1 : ellipticRatio k = 1 := by
    rw [ellipticRatio_apply, hk',
      div_self (TauCeti.Real.legendreK_pos (by dsimp [k]; nlinarith)).ne']
  have hdu := theorem_DU1_REC hk0 hk1 hm
  dsimp only at hdu
  rw [hk', hc1] at hdu
  have hlhs :
      centralMoment (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure 1) /
          TauCeti.Real.legendreK k ^ (2 * m) -
        (-1 : ℝ) ^ m *
          (centralMoment (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure 1) /
            TauCeti.Real.legendreK k ^ (2 * m)) =
      (1 - (-1 : ℝ) ^ m) *
        (centralMoment (Int.cast : ℤ → ℝ) (2 * m) (discreteGaussianTheta3Measure 1) /
          TauCeti.Real.legendreK k ^ (2 * m)) := by ring
  rw [← hlhs, hdu]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rcases Finset.mem_Icc.mp hl with ⟨_, hlm⟩
  rw [show 2 * m - 2 * l = 2 * (m - l) by omega,
    show 4 * Real.pi * TauCeti.Real.legendreK k * TauCeti.Real.legendreK k =
      4 * Real.pi * TauCeti.Real.legendreK k ^ 2 by ring]

/-- Specialization $c = 1$, $m = 1$ of `corollary_DU3_REC2`:
$\sigma^2(\theta_3(1)) = \frac{1}{4\pi}$. -/
theorem corollary_DU4_REC3 :
    variance (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure 1) = 1 / (4 * Real.pi) := by
  have h := corollary_DU3_REC2 (m := 1) le_rfl
  dsimp only at h
  rw [Finset.Icc_self, centralMoment_two_eq_variance (by fun_prop)] at h
  simp only [Finset.sum_singleton, Nat.sub_self, mul_zero, Nat.factorial, Nat.succ_eq_add_one,
    Nat.zero_add, Nat.cast_add, Nat.cast_one, pow_zero, pow_one, mul_one, div_one,
    centralMoment_zero_discreteGaussianTheta3Measure zero_lt_one] at h
  have hK : TauCeti.Real.legendreK (1 / Real.sqrt 2) ≠ 0 :=
    (TauCeti.Real.legendreK_pos
      (by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num)).ne'
  field_simp [Real.pi_ne_zero, hK] at h ⊢
  linarith

/-! ### 2. Parity Expectations and Alternating First-Moment Duality (`PR0`, `OE`, `PR1`) -/

private lemma cos_int_mul_pi (n : ℤ) : Real.cos ((n : ℝ) * Real.pi) = (-1 : ℝ) ^ n := by
  rcases Int.natAbs_eq n with h | h
  · conv_lhs => rw [h, Int.cast_natCast]
    conv_rhs => rw [h, zpow_natCast]
    exact Real.cos_nat_mul_pi n.natAbs
  · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
    conv_rhs => rw [h, zpow_neg, ← inv_zpow, inv_neg, inv_one, zpow_natCast]
    exact Real.cos_nat_mul_pi n.natAbs

/-- Integrability of `n ↦ (-1) ^ n * f n` from `Integrable f μ` on `ℤ`. -/
theorem integrable_neg_one_zpow_mul_pow (μ : Measure ℤ)
    {f : ℤ → ℝ} (hf : Integrable f μ) :
    Integrable (fun n : ℤ ↦ (-1 : ℝ) ^ n * f n) μ := by
  refine hf.mono ((Measurable.of_discrete).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- For every $c > 0$, the alternating expectation $\mathbb{E}[(-1)^{X_{\theta_2(c)}}]$ vanishes. -/
theorem integral_neg_one_zpow_discreteGaussianTheta2Measure {c : ℝ} (hc : 0 < c) :
    ∫ n : ℤ, (-1 : ℝ) ^ n ∂discreteGaussianTheta2Measure c = 0 := by
  have := isProbabilityMeasure_discreteGaussianTheta2Measure hc
  have hint : Integrable (fun n : ℤ ↦ (-1 : ℝ) ^ n) (discreteGaussianTheta2Measure c) := by
    simpa only [mul_one] using integrable_neg_one_zpow_mul_pow _ (integrable_const (1 : ℝ))
  let e : ℤ ≃ ℤ :=
    { toFun := fun n ↦ -n - 1
      invFun := fun n ↦ -n - 1
      left_inv := fun n ↦ by dsimp; omega
      right_inv := fun n ↦ by dsimp; omega }
  have hneg : ∫ n : ℤ, (-1 : ℝ) ^ n ∂discreteGaussianTheta2Measure c =
      -(∫ n : ℤ, (-1 : ℝ) ^ n ∂discreteGaussianTheta2Measure c) := by
    rw [integral_countable hint, ← tsum_neg, ← e.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    have hpmf : (discreteGaussianTheta2Measure c).real {-n - 1} =
        (discreteGaussianTheta2Measure c).real {n} := by
      rw [discreteGaussianTheta2Measure_singleton hc (-n - 1),
        discreteGaussianTheta2Measure_singleton hc n]
      congr 2; push_cast; ring
    have hzpow : (-1 : ℝ) ^ (-n - 1 : ℤ) = -((-1 : ℝ) ^ n) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, ← inv_zpow, inv_neg, inv_one,
        zpow_neg_one]; ring
    rw [hpmf, hzpow, smul_eq_mul, smul_eq_mul]; ring
  linarith

/-- Alternating expectations of $\theta_2$- and $\theta_3$-distributed random variables with
elliptic modulus $k \in (0, 1)$ and complementary modulus $k' = \sqrt{1 - k^2}$:
$$\mathbb{E}\big[(-1)^{X_{\theta_2}}\big] = 0 \qquad\text{and}\qquad
\mathbb{E}\big[(-1)^{X_{\theta_3}}\big] = \sqrt{k'}.$$ -/
theorem theorem_PR0_ODD {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∫ n : ℤ, (-1 : ℝ) ^ n ∂discreteGaussianTheta2Measure (ellipticRatio k) = 0 ∧
      ∫ n : ℤ, (-1 : ℝ) ^ n ∂discreteGaussianTheta3Measure (ellipticRatio k) =
        Real.sqrt (Real.sqrt (1 - k ^ 2)) := by
  rcases complementary_ellipticRatio hk0 hk1 with ⟨hk'0, hk'1, _, hratio_k'⟩
  set c : ℝ := ellipticRatio k
  have hc : 0 < c := ellipticRatio_pos hk0 hk1
  refine ⟨integral_neg_one_zpow_discreteGaussianTheta2Measure hc, ?_⟩
  have := isProbabilityMeasure_discreteGaussianTheta3Measure hc
  have hint : Integrable (fun n : ℤ ↦ (-1 : ℝ) ^ n) (discreteGaussianTheta3Measure c) := by
    simpa only [mul_one] using integrable_neg_one_zpow_mul_pow _ (integrable_const (1 : ℝ))
  have hmod := modular_shifted_lattice (1 / 2) hc
  have hinv : 0 < 1 / c := one_div_pos.mpr hc
  have hlhs : (∑' n : ℤ, Real.exp (-Real.pi * (1 / 2 + (n : ℝ)) ^ 2 / c)) =
      theta2Real (1 / c) := by
    rw [theta2Real_eq_gaussianLatticeSum hinv, Real.gaussianLatticeSum_def]
    refine tsum_congr fun n ↦ ?_
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * (1 / c))]
    congr 1; field_simp [Real.pi_ne_zero, hc.ne']; ring
  have hrhs : (∑' n : ℤ, Real.exp (-c * Real.pi * (n : ℝ) ^ 2) *
        Real.cos (2 * (n : ℝ) * Real.pi * (1 / 2))) =
      theta3Real c * ∫ n : ℤ, (-1 : ℝ) ^ n ∂discreteGaussianTheta3Measure c := by
    rw [integral_countable hint, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [discreteGaussianTheta3Measure_singleton hc n, smul_eq_mul,
      show 2 * (n : ℝ) * Real.pi * (1 / 2) = (n : ℝ) * Real.pi by ring, cos_int_mul_pi,
      ← mul_assoc, mul_div_cancel₀ _ (theta3Real_pos hc).ne']
  rw [hlhs, hrhs, ← hratio_k', theta2Real_ellipticRatio hk'0 hk'1] at hmod
  have hd_eq : c = ellipticRatio k := rfl
  rw [hd_eq, theta3Real_ellipticRatio hk0 hk1] at hmod
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have hK' : 0 < TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) :=
    TauCeti.Real.legendreK_pos (by rw [Real.sq_sqrt (by nlinarith)]; nlinarith)
  have hrt3 : 0 < Real.sqrt (2 / Real.pi * TauCeti.Real.legendreK k) := by positivity
  have hprod : 1 / Real.sqrt c *
        Real.sqrt (2 / Real.pi * Real.sqrt (1 - k ^ 2) *
          TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2))) =
      Real.sqrt (2 / Real.pi * TauCeti.Real.legendreK k) *
        Real.sqrt (Real.sqrt (1 - k ^ 2)) := by
    rw [hd_eq, ellipticRatio_apply, Real.sqrt_div hK'.le, one_div_div,
      div_mul_eq_mul_div, ← Real.sqrt_mul hK.le, ← Real.sqrt_mul (by positivity)]
    have hinner :
        TauCeti.Real.legendreK k *
            (2 / Real.pi * Real.sqrt (1 - k ^ 2) *
              TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2))) =
          TauCeti.Real.legendreK (Real.sqrt (1 - k ^ 2)) *
            (2 / Real.pi * TauCeti.Real.legendreK k * Real.sqrt (1 - k ^ 2)) := by ring
    rw [hinner, Real.sqrt_mul hK'.le,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hK').ne']
  rw [hprod] at hmod
  exact mul_left_cancel₀ hrt3.ne' hmod.symm

private lemma measureReal_odd_eq_one_sub_integral_zpow (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    μ.real {n : ℤ | Odd n} = (1 - ∫ n : ℤ, (-1 : ℝ) ^ n ∂μ) / 2 := by
  have hint : Integrable (fun n : ℤ ↦ (-1 : ℝ) ^ n) μ := by
    simpa only [mul_one] using integrable_neg_one_zpow_mul_pow μ (integrable_const (1 : ℝ))
  have hind : ({n : ℤ | Odd n}).indicator (1 : ℤ → ℝ) =
      fun n : ℤ ↦ (1 - (-1 : ℝ) ^ n) / 2 := by
    ext n
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | hodd
    · have hnot : ¬ Odd (m + m) := Int.not_odd_iff_even.mpr ⟨m, rfl⟩
      rw [Set.indicator_of_notMem hnot, show m + m = 2 * m by ring, zpow_mul, zpow_two,
        neg_one_mul, neg_neg, one_zpow]
      norm_num
    · rw [Set.indicator_of_mem hodd, Pi.one_apply]
      rcases hodd with ⟨m, rfl⟩
      rw [zpow_add₀ (by norm_num), zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow, zpow_one]
      norm_num
  have h1 := integral_indicator_one (μ := μ) (MeasurableSet.of_discrete (s := {n : ℤ | Odd n}))
  rw [hind, integral_div, integral_sub (integrable_const 1) hint, integral_const, probReal_univ,
    one_smul] at h1
  exact h1.symm

/-- Odd-integer probabilities of $\theta_2$- and $\theta_3$-distributed random variables with
elliptic modulus $k \in (0, 1)$ and complementary modulus $k' = \sqrt{1 - k^2}$:
$$\mathbb{P}(X_{\theta_2}\text{ is odd}) = \frac{1}{2} \qquad\text{and}\qquad
\mathbb{P}(X_{\theta_3}\text{ is odd}) = \frac{1 - \sqrt{k'}}{2}.$$ -/
theorem corollary_OE {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (discreteGaussianTheta2Measure (ellipticRatio k)).real {n : ℤ | Odd n} = 1 / 2 ∧
      (discreteGaussianTheta3Measure (ellipticRatio k)).real {n : ℤ | Odd n} =
        (1 - Real.sqrt (Real.sqrt (1 - k ^ 2))) / 2 := by
  have hc := ellipticRatio_pos hk0 hk1
  have := isProbabilityMeasure_discreteGaussianTheta2Measure hc
  have := isProbabilityMeasure_discreteGaussianTheta3Measure hc
  rcases theorem_PR0_ODD hk0 hk1 with ⟨h2, h3⟩
  refine ⟨?_, ?_⟩
  · rw [measureReal_odd_eq_one_sub_integral_zpow, h2, sub_zero]
  · rw [measureReal_odd_eq_one_sub_integral_zpow, h3]

/-- Lemniscatic even-integer probability ($c = 1$, $k = 1/\sqrt{2}$):
$\mathbb{P}(X_{\theta_3(1)}\text{ is even}) = \frac{1}{2} + \frac{1}{2 \cdot 2^{1/4}}$. -/
theorem corollary_OE_lemniscate :
    (discreteGaussianTheta3Measure 1).real {n : ℤ | Even n} =
      1 / 2 + 1 / (2 * Real.sqrt (Real.sqrt 2)) := by
  have := isProbabilityMeasure_discreteGaussianTheta3Measure zero_lt_one
  have hk0 : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hk1 : (1 / Real.sqrt 2 : ℝ) < 1 := by
    have hgt1 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    exact (div_lt_one (by positivity)).mpr hgt1
  have hk' : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt zero_le_two,
      show (1 : ℝ) - 1 / 2 = (1 / Real.sqrt 2) ^ 2 by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num,
      Real.sqrt_sq hk0.le]
  have hc1 : ellipticRatio (1 / Real.sqrt 2) = 1 := by
    rw [ellipticRatio_apply, hk',
      div_self (TauCeti.Real.legendreK_pos (by nlinarith [hk0, hk1])).ne']
  have hodd := (corollary_OE hk0 hk1).2
  rw [hc1, hk', Real.sqrt_div zero_le_one, Real.sqrt_one] at hodd
  have hcompl : {n : ℤ | Even n} = ({n : ℤ | Odd n})ᶜ := by
    ext n; simp [Int.not_odd_iff_even]
  rw [hcompl, probReal_compl_eq_one_sub (MeasurableSet.of_discrete), hodd]
  field_simp [(Real.sqrt_pos.mpr (Real.sqrt_pos.mpr two_pos)).ne']
  ring

private lemma integral_zpow_mul_theta2_eq_tsum_odd {c : ℝ} (hc : 0 < c) :
    ∫ n : ℤ, (-1 : ℝ) ^ n * (n : ℝ) ∂discreteGaussianTheta2Measure c =
      (1 / (2 * theta2Real c)) *
        ∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
          Real.exp (-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2) := by
  have := isProbabilityMeasure_discreteGaussianTheta2Measure hc
  have hint_n : Integrable (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) := by
    rw [discreteGaussianTheta2Measure_apply]
    simpa only [pow_one] using
      TauCeti.Probability.integrable_pow_intCast_discreteGaussianMeasure (-1 / 2) _ 1
  have hint_zn := integrable_neg_one_zpow_mul_pow _ hint_n
  have hint_z : Integrable (fun n : ℤ ↦ (-1 : ℝ) ^ n) (discreteGaussianTheta2Measure c) := by
    simpa only [mul_one] using integrable_neg_one_zpow_mul_pow _ (integrable_const (1 : ℝ))
  have h0 := integral_neg_one_zpow_discreteGaussianTheta2Measure hc
  have hlin : ∫ n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) ∂discreteGaussianTheta2Measure c =
      2 * ∫ n : ℤ, (-1 : ℝ) ^ n * (n : ℝ) ∂discreteGaussianTheta2Measure c := by
    have hsplit : (fun n : ℤ ↦ (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1)) =
        fun n : ℤ ↦ 2 * ((-1 : ℝ) ^ n * (n : ℝ)) + (-1 : ℝ) ^ n := by ext n; ring
    rw [hsplit, integral_add (hint_zn.const_mul 2) hint_z, integral_const_mul, h0, add_zero]
  have hint_odd : Integrable (fun n : ℤ ↦ (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1))
      (discreteGaussianTheta2Measure c) := by
    refine ((hint_zn.const_mul 2).add hint_z).congr (Eventually.of_forall fun n ↦ by
      simp only [Pi.add_apply]; ring)
  rw [integral_countable hint_odd] at hlin
  have htsum : (∑' n : ℤ, (discreteGaussianTheta2Measure c).real {n} •
        ((-1 : ℝ) ^ n * (2 * (n : ℝ) + 1))) =
      (∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
        Real.exp (-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2)) / theta2Real c := by
    rw [← tsum_div_const]
    exact tsum_congr fun n ↦ by
      rw [discreteGaussianTheta2Measure_singleton hc n, smul_eq_mul]; ring
  set S : ℝ := ∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
    Real.exp (-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2)
  rw [htsum] at hlin
  field_simp [(theta2Real_pos hc).ne'] at hlin ⊢
  linarith

/-- Alternating first-moment modular duality for two $\theta_2$-distributed random variables with
complementary elliptic moduli $k \in (0, 1)$ and $k' = \sqrt{1 - k^2}$:
$$\frac{\sqrt{k}}{K(k)}\,\mathbb{E}\big[(-1)^{X_k} X_k\big]
= \frac{\sqrt{k'}}{K(k')}\,\mathbb{E}\big[(-1)^{X_{k'}} X_{k'}\big].$$ -/
theorem theorem_PR1 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    Real.sqrt k / TauCeti.Real.legendreK k *
        (∫ n : ℤ, (-1 : ℝ) ^ n * (n : ℝ) ∂discreteGaussianTheta2Measure (ellipticRatio k)) =
      Real.sqrt k' / TauCeti.Real.legendreK k' *
        (∫ n : ℤ, (-1 : ℝ) ^ n * (n : ℝ) ∂discreteGaussianTheta2Measure (ellipticRatio k')) := by
  intro k'
  rcases complementary_ellipticRatio hk0 hk1 with ⟨hk'0, hk'1, _, hratio_k'⟩
  set c : ℝ := ellipticRatio k
  have hc : 0 < c := ellipticRatio_pos hk0 hk1
  have hinv : 0 < 1 / c := one_div_pos.mpr hc
  set t : ℝ := 2 * c / Real.pi
  have ht : 0 < t := by dsimp [t]; positivity
  have hmod := theorem_prop51_mod4 ht
  have hlhs_exp : ∀ n : ℤ, -((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t =
      -c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2 := fun n ↦ by
    dsimp only [t]; field_simp [Real.pi_ne_zero]; ring
  have hrhs_exp : ∀ n : ℤ, -(2 * (n : ℝ) + 1) ^ 2 / (2 * t) =
      -(1 / c) * Real.pi * ((n : ℝ) + 1 / 2) ^ 2 := fun n ↦ by
    dsimp only [t]; field_simp [Real.pi_ne_zero, hc.ne']
  simp_rw [hlhs_exp, hrhs_exp] at hmod
  have hrt_t : Real.sqrt (2 * Real.pi * t ^ 3) = 4 * c * Real.sqrt c / Real.pi := by
    have hid : 2 * Real.pi * t ^ 3 = (4 * c / Real.pi) ^ 2 * c := by
      dsimp only [t]; field_simp [Real.pi_ne_zero]; ring
    rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
  rw [hrt_t, one_div_div] at hmod
  rw [hratio_k', integral_zpow_mul_theta2_eq_tsum_odd hc,
    integral_zpow_mul_theta2_eq_tsum_odd hinv]
  set S₁ : ℝ := ∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
    Real.exp (-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2)
  set S₂ : ℝ := ∑' n : ℤ, (-1 : ℝ) ^ n * (2 * (n : ℝ) + 1) *
    Real.exp (-(1 / c) * Real.pi * ((n : ℝ) + 1 / 2) ^ 2)
  have hS : S₂ = c * Real.sqrt c * S₁ := by
    field_simp [Real.pi_ne_zero, hc.ne', (Real.sqrt_pos.mpr hc).ne'] at hmod; linarith
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have hK' : 0 < TauCeti.Real.legendreK k' :=
    TauCeti.Real.legendreK_pos (by dsimp [k']; rw [Real.sq_sqrt (by nlinarith)]; nlinarith)
  have ht2_k : theta2Real c = Real.sqrt (2 / Real.pi) * Real.sqrt k *
      Real.sqrt (TauCeti.Real.legendreK k) := by
    rw [show c = ellipticRatio k from rfl, theta2Real_ellipticRatio hk0 hk1,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have ht2_k' : theta2Real (1 / c) = Real.sqrt (2 / Real.pi) * Real.sqrt k' *
      Real.sqrt (TauCeti.Real.legendreK k') := by
    rw [← hratio_k', theta2Real_ellipticRatio hk'0 hk'1,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hc_def : c = TauCeti.Real.legendreK k' / TauCeti.Real.legendreK k := ellipticRatio_apply k
  have hrtc : Real.sqrt c =
      Real.sqrt (TauCeti.Real.legendreK k') / Real.sqrt (TauCeti.Real.legendreK k) := by
    rw [hc_def, Real.sqrt_div hK'.le]
  rw [hS, ht2_k, ht2_k', hrtc, hc_def]
  have hrk : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk0).ne'
  have hrk' : Real.sqrt k' ≠ 0 := (Real.sqrt_pos.mpr hk'0).ne'
  have hrK : Real.sqrt (TauCeti.Real.legendreK k) ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  have hrK' : Real.sqrt (TauCeti.Real.legendreK k') ≠ 0 := (Real.sqrt_pos.mpr hK').ne'
  have hr2pi : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hK.ne', hK'.ne', hrk, hrk', hrK, hrK', hr2pi]

end Papers.arxiv_2303_05942

end

end
