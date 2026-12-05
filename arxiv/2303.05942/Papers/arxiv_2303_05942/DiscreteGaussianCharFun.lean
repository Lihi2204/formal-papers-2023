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

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2303_05942.DiscreteGaussianElliptic

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Papers.arxiv_2303_05942.InfiniteProducts
import TauCeti.Probability.Distributions.DiscreteGaussian.Transforms

/-!
# Moment Generating and Characteristic Functions for Discrete Gaussian and Bernoulli Measures

Formalization of the analytic and probability-space foundations for Section 7.2 of Salminen and
Vignat (`arXiv:2303.05942v1`):

1. Complex and real moment generating functions `(MOM1)` and hyperbolic-cosine infinite-product
   characteristic functions for `discreteGaussianTheta3Measure` and
   `discreteGaussianTheta2Measure`.
2. Asymmetric $\pm 1/2$ Bernoulli measures `bernoulliHalfMeasure`, bias weights
   `bernoulliBiasProb`, infinite-product probability spaces `bernoulliPairMeasure`, mutual and
   sequence independence, Borel--Cantelli almost-sure finite support, almost-surely finite-sum
   characteristic-function convergence, and multipliability of the hyperbolic-cosine factors.
-/

public section

noncomputable section

open Complex Real Filter Topology MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal

namespace Papers.arxiv_2303_05942

/-! ### 1. Moment Generating Functions `(MOM1)` and Characteristic Functions -/

private lemma integrable_cexp_mul_discreteGaussianMeasure (μ₀ : ℝ) {c : ℝ} (_hc : 0 < c)
    (z : ℂ) : Integrable (fun n : ℤ ↦ Complex.exp (z * (n : ℂ)))
      (TauCeti.Probability.discreteGaussianMeasure μ₀ (1 / Real.sqrt (2 * Real.pi * c))) := by
  have hint := TauCeti.Probability.integrable_exp_mul_intCast_discreteGaussianMeasure μ₀
    (1 / Real.sqrt (2 * Real.pi * c)) z.re
  refine hint.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Complex.norm_exp]
  have hre : (z * (n : ℂ)).re = z.re * (n : ℝ) := by simp
  rw [hre]

/-- Integrability of `n ↦ Complex.exp (z * n)` against `discreteGaussianTheta3Measure c`. -/
theorem integrable_cexp_mul_discreteGaussianTheta3Measure {c : ℝ} (hc : 0 < c) (z : ℂ) :
    Integrable (fun n : ℤ ↦ Complex.exp (z * (n : ℂ))) (discreteGaussianTheta3Measure c) := by
  rw [discreteGaussianTheta3Measure_apply]
  exact integrable_cexp_mul_discreteGaussianMeasure 0 hc z

/-- Integrability of `n ↦ Complex.exp (z * n)` against `discreteGaussianTheta2Measure c`. -/
theorem integrable_cexp_mul_discreteGaussianTheta2Measure {c : ℝ} (hc : 0 < c) (z : ℂ) :
    Integrable (fun n : ℤ ↦ Complex.exp (z * (n : ℂ))) (discreteGaussianTheta2Measure c) := by
  rw [discreteGaussianTheta2Measure_apply]
  exact integrable_cexp_mul_discreteGaussianMeasure (-1 / 2) hc z

/-- Complex moment generating function `(MOM1)` of `discreteGaussianTheta3Measure c`:
$\mathbb{E}[e^{z X_{\theta_3(c)}}] = \theta_3(z / (2i), e^{-\pi c}) / \theta_3(0, e^{-\pi c})$. -/
theorem integral_cexp_mul_discreteGaussianTheta3Measure {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ∫ n : ℤ, Complex.exp (z * (n : ℂ)) ∂discreteGaussianTheta3Measure c =
      theta3 (z / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
        theta3 0 (Real.exp (-Real.pi * c)) := by
  rw [integral_countable (integrable_cexp_mul_discreteGaussianTheta3Measure hc z)]
  have hsum : (∑' n : ℤ,
        (discreteGaussianTheta3Measure c).real {n} • Complex.exp (z * (n : ℂ))) =
      (∑' n : ℤ, Complex.exp (-(c : ℂ) * Real.pi * (n : ℂ) ^ 2 + z * (n : ℂ))) /
        (theta3Real c : ℂ) := by
    rw [← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    rw [discreteGaussianTheta3Measure_singleton hc n, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_exp, div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hsum, ofReal_theta3Real c]
  congr 1
  rw [theta3_apply]
  refine tsum_congr fun n ↦ ?_
  have hsq : ((n ^ 2).natAbs : ℂ) = (n : ℂ) ^ 2 := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (sq_nonneg n), Int.cast_pow]
  rw [Complex.ofReal_exp, ← Complex.exp_nat_mul, hsq, ← Complex.exp_add]
  congr 1; push_cast; field_simp [Complex.I_ne_zero]

/-- Real moment generating function `(MOM1)` of `discreteGaussianTheta3Measure c`. -/
theorem mgf_discreteGaussianTheta3Measure {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) t : ℂ) =
      theta3 ((t : ℂ) / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
        theta3 0 (Real.exp (-Real.pi * c)) := by
  have hint :
      Integrable (fun n : ℤ ↦ Real.exp (t * (n : ℝ))) (discreteGaussianTheta3Measure c) := by
    rw [discreteGaussianTheta3Measure_apply]
    exact TauCeti.Probability.integrable_exp_mul_intCast_discreteGaussianMeasure 0 _ t
  rw [mgf, ← integral_cexp_mul_discreteGaussianTheta3Measure hc (t : ℂ)]
  change Complex.ofRealCLM
    (∫ n : ℤ, Real.exp (t * (n : ℝ)) ∂discreteGaussianTheta3Measure c) = _
  rw [← Complex.ofRealCLM.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
  simp [Complex.ofReal_exp]

/-- Characteristic function of `(discreteGaussianTheta3Measure c).map Int.cast` as a normalized
$\theta_3$ quotient. -/
theorem charFun_discreteGaussianTheta3Measure_eq_theta3 {c : ℝ} (hc : 0 < c) (t : ℝ) :
    charFun ((discreteGaussianTheta3Measure c).map (Int.cast : ℤ → ℝ)) t =
      theta3 ((Complex.I * (t : ℂ)) / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
        theta3 0 (Real.exp (-Real.pi * c)) := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    ← integral_cexp_mul_discreteGaussianTheta3Measure hc (Complex.I * (t : ℂ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
  push_cast; ring_nf

/-- Hyperbolic-cosine infinite product for the characteristic function of
`discreteGaussianTheta3Measure c`. -/
theorem charFun_discreteGaussianTheta3Measure_eq_tprod_cosh {c : ℝ} (hc : 0 < c) (t : ℝ) :
    charFun ((discreteGaussianTheta3Measure c).map (Int.cast : ℤ → ℝ)) t =
      ∏' n : ℕ,
        (Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c + Complex.I * (t : ℂ) / 2) *
          Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c - Complex.I * (t : ℂ) / 2)) /
          Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c) ^ 2 := by
  rw [charFun_discreteGaussianTheta3Measure_eq_theta3 hc t]
  exact theta3_div_theta3_zero_eq_tprod_cosh (Complex.I * (t : ℂ)) hc

/-- Complex moment generating function `(MOM1)` of `discreteGaussianTheta2Measure c`:
$\mathbb{E}[e^{z X_{\theta_2(c)}}] =
e^{-z/2} \theta_2(z / (2i), e^{-\pi c}) / \theta_2(0, e^{-\pi c})$. -/
theorem integral_cexp_mul_discreteGaussianTheta2Measure {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ∫ n : ℤ, Complex.exp (z * (n : ℂ)) ∂discreteGaussianTheta2Measure c =
      Complex.exp (-z / 2) *
        (theta2 (z / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
          theta2 0 (Real.exp (-Real.pi * c))) := by
  rw [integral_countable (integrable_cexp_mul_discreteGaussianTheta2Measure hc z)]
  have hsum : (∑' n : ℤ,
        (discreteGaussianTheta2Measure c).real {n} • Complex.exp (z * (n : ℂ))) =
      Complex.exp (-z / 2) *
        ((∑' n : ℤ,
            Complex.exp (-(c : ℂ) * Real.pi * ((n : ℂ) + 1 / 2) ^ 2 +
              z * ((n : ℂ) + 1 / 2))) /
          (theta2Real c : ℂ)) := by
    rw [← tsum_div_const, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [discreteGaussianTheta2Measure_singleton hc n, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_exp, div_mul_eq_mul_div]
    have hnum : Complex.exp ((-c * Real.pi * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) *
          Complex.exp (z * (n : ℂ)) =
        Complex.exp (-z / 2) *
          Complex.exp (-(c : ℂ) * Real.pi * ((n : ℂ) + 1 / 2) ^ 2 + z * ((n : ℂ) + 1 / 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hnum]; ring
  rw [hsum, ofReal_theta2Real hc]
  congr 2
  rw [theta2_apply]
  refine tsum_congr fun n ↦ ?_
  have hpos : 0 < Real.exp (-Real.pi * c) := Real.exp_pos _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, Real.log_exp, ← Complex.exp_add]
  congr 1; push_cast; field_simp [Complex.I_ne_zero]

/-- Real moment generating function `(MOM1)` of `discreteGaussianTheta2Measure c`. -/
theorem mgf_discreteGaussianTheta2Measure {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) t : ℂ) =
      Complex.exp (-(t : ℂ) / 2) *
        (theta2 ((t : ℂ) / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
          theta2 0 (Real.exp (-Real.pi * c))) := by
  have hint :
      Integrable (fun n : ℤ ↦ Real.exp (t * (n : ℝ))) (discreteGaussianTheta2Measure c) := by
    rw [discreteGaussianTheta2Measure_apply]
    exact TauCeti.Probability.integrable_exp_mul_intCast_discreteGaussianMeasure (-1 / 2) _ t
  rw [mgf, ← integral_cexp_mul_discreteGaussianTheta2Measure hc (t : ℂ)]
  change Complex.ofRealCLM
    (∫ n : ℤ, Real.exp (t * (n : ℝ)) ∂discreteGaussianTheta2Measure c) = _
  rw [← Complex.ofRealCLM.integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
  simp [Complex.ofReal_exp]

/-- Characteristic function of `(discreteGaussianTheta2Measure c).map Int.cast` as a normalized
$\theta_2$ quotient. -/
theorem charFun_discreteGaussianTheta2Measure_eq_theta2 {c : ℝ} (hc : 0 < c) (t : ℝ) :
    charFun ((discreteGaussianTheta2Measure c).map (Int.cast : ℤ → ℝ)) t =
      Complex.exp (-(Complex.I * (t : ℂ)) / 2) *
        (theta2 ((Complex.I * (t : ℂ)) / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
          theta2 0 (Real.exp (-Real.pi * c))) := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    ← integral_cexp_mul_discreteGaussianTheta2Measure hc (Complex.I * (t : ℂ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
  push_cast; ring_nf

/-- Hyperbolic-cosine infinite product for the characteristic function of
`discreteGaussianTheta2Measure c`. -/
theorem charFun_discreteGaussianTheta2Measure_eq_tprod_cosh {c : ℝ} (hc : 0 < c) (t : ℝ) :
    charFun ((discreteGaussianTheta2Measure c).map (Int.cast : ℤ → ℝ)) t =
      Complex.exp (-(Complex.I * (t : ℂ)) / 2) * Complex.cosh (Complex.I * (t : ℂ) / 2) *
        ∏' n : ℕ,
          (Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c + Complex.I * (t : ℂ) / 2) *
            Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c - Complex.I * (t : ℂ) / 2)) /
            Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c) ^ 2 := by
  rw [charFun_discreteGaussianTheta2Measure_eq_theta2 hc t,
    theta2_div_theta2_zero_eq_tprod_cosh (Complex.I * (t : ℂ)) hc]
  ring

/-! ### 2. Asymmetric $\pm 1/2$ Bernoulli Measures and Product Probability Spaces -/

/-- Bernoulli probability measure on $\mathbb{R}$ supported on $\{1/2, -1/2\}$ with weights $p$
and $1 - p$. -/
def bernoulliHalfMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (1 / 2 : ℝ) +
    ENNReal.ofReal (1 - p) • Measure.dirac (-1 / 2 : ℝ)

/-- Unapplied definitional unfolding of `bernoulliHalfMeasure`. -/
theorem bernoulliHalfMeasure_def : bernoulliHalfMeasure = fun p : ℝ ↦
    ENNReal.ofReal p • Measure.dirac (1 / 2 : ℝ) +
      ENNReal.ofReal (1 - p) • Measure.dirac (-1 / 2 : ℝ) := by rfl

/-- Evaluation of `bernoulliHalfMeasure p`. -/
@[simp] theorem bernoulliHalfMeasure_apply (p : ℝ) : bernoulliHalfMeasure p =
    ENNReal.ofReal p • Measure.dirac (1 / 2 : ℝ) +
      ENNReal.ofReal (1 - p) • Measure.dirac (-1 / 2 : ℝ) := by rfl

/-- For `p ∈ [0, 1]`, `bernoulliHalfMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliHalfMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliHalfMeasure p) := by
  refine ⟨?_⟩
  rw [bernoulliHalfMeasure_apply, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
    add_sub_cancel, ENNReal.ofReal_one]

/-- Probability of `{1/2}` under `bernoulliHalfMeasure p`. -/
theorem bernoulliHalfMeasure_real_half {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    (bernoulliHalfMeasure p).real {1 / 2} = p := by
  have hne : (-1 / 2 : ℝ) ∉ ({1 / 2} : Set ℝ) := by norm_num
  rw [measureReal_def, bernoulliHalfMeasure_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem hne, Pi.one_apply,
    smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hp0]

/-- Probability of `{-1/2}` under `bernoulliHalfMeasure p`. -/
theorem bernoulliHalfMeasure_real_neg_half {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliHalfMeasure p).real {-1 / 2} = 1 - p := by
  have hne : (1 / 2 : ℝ) ∉ ({-1 / 2} : Set ℝ) := by norm_num
  rw [measureReal_def, bernoulliHalfMeasure_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem hne, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply,
    smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Probability of `{1/2}ᶜ` under `bernoulliHalfMeasure p` is `1 - p`. -/
theorem bernoulliHalfMeasure_real_compl_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliHalfMeasure p).real ({1 / 2}ᶜ) = 1 - p := by
  have := isProbabilityMeasure_bernoulliHalfMeasure hp0 hp1
  rw [probReal_compl_eq_one_sub (measurableSet_singleton (1 / 2 : ℝ)),
    bernoulliHalfMeasure_real_half hp0 hp1]

/-- Probability of `{-1/2}ᶜ` under `bernoulliHalfMeasure p` is `p`. -/
theorem bernoulliHalfMeasure_real_compl_neg_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliHalfMeasure p).real ({-1 / 2}ᶜ) = p := by
  have := isProbabilityMeasure_bernoulliHalfMeasure hp0 hp1
  rw [probReal_compl_eq_one_sub (measurableSet_singleton (-1 / 2 : ℝ)),
    bernoulliHalfMeasure_real_neg_half hp0 hp1, sub_sub_cancel]

/-- Almost surely under `bernoulliHalfMeasure p`, $x = 1/2$ or $x = -1/2$. -/
theorem ae_mem_bernoulliHalfMeasure (p : ℝ) :
    ∀ᵐ x ∂bernoulliHalfMeasure p, x = 1 / 2 ∨ x = -1 / 2 := by
  rw [ae_iff, bernoulliHalfMeasure_apply, add_apply, smul_apply, smul_apply]
  have hm : MeasurableSet {x : ℝ | ¬(x = 1 / 2 ∨ x = -1 / 2)} :=
    ((measurableSet_singleton (1 / 2 : ℝ)).union (measurableSet_singleton (-1 / 2 : ℝ))).compl
  rw [Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
    Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp)]
  simp

private lemma integrable_dirac_complex (a : ℝ) (f : ℝ → ℂ) :
    Integrable f (Measure.dirac a) :=
  integrable_dirac (by simp)

/-- Characteristic function of `bernoulliHalfMeasure p`. -/
theorem charFun_bernoulliHalfMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    charFun (bernoulliHalfMeasure p) t =
      (p : ℂ) * Complex.exp (Complex.I * (t : ℂ) / 2) +
        ((1 - p : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) / 2) := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hf1 : Integrable f (ENNReal.ofReal p • Measure.dirac (1 / 2 : ℝ)) :=
    (integrable_dirac_complex (1 / 2) f).smul_measure ENNReal.ofReal_ne_top
  have hf2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac (-1 / 2 : ℝ)) :=
    (integrable_dirac_complex (-1 / 2) f).smul_measure ENNReal.ofReal_ne_top
  rw [charFun_apply_real, bernoulliHalfMeasure_apply]
  change ∫ x : ℝ, f x ∂(ENNReal.ofReal p • Measure.dirac (1 / 2 : ℝ) +
      ENNReal.ofReal (1 - p) • Measure.dirac (-1 / 2 : ℝ)) = _
  rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
    integral_dirac' f (1 / 2) (by fun_prop), integral_dirac' f (-1 / 2) (by fun_prop),
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    Complex.real_smul, Complex.real_smul]
  dsimp only [f]
  congr 1 <;> congr 1 <;> congr 1 <;> push_cast <;> ring

/-- Asymmetric Bernoulli bias weight $e^x / (2 \cosh x) \in (0, 1)$. -/
def bernoulliBiasProb (x : ℝ) : ℝ := Real.exp x / (2 * Real.cosh x)

/-- Unapplied definitional unfolding of `bernoulliBiasProb`. -/
theorem bernoulliBiasProb_def :
    bernoulliBiasProb = fun x : ℝ ↦ Real.exp x / (2 * Real.cosh x) := by rfl

/-- Evaluation of `bernoulliBiasProb x`. -/
@[simp] theorem bernoulliBiasProb_apply (x : ℝ) :
    bernoulliBiasProb x = Real.exp x / (2 * Real.cosh x) := by rfl

/-- `bernoulliBiasProb x > 0` for all $x \in \mathbb{R}$. -/
theorem bernoulliBiasProb_pos (x : ℝ) : 0 < bernoulliBiasProb x :=
  div_pos (Real.exp_pos x) (mul_pos two_pos (Real.cosh_pos x))

/-- `bernoulliBiasProb x < 1` for all $x \in \mathbb{R}$. -/
theorem bernoulliBiasProb_lt_one (x : ℝ) : bernoulliBiasProb x < 1 := by
  rw [bernoulliBiasProb_apply, div_lt_one (mul_pos two_pos (Real.cosh_pos x)), Real.cosh_eq]
  linarith [Real.exp_pos (-x)]

/-- Complement identity `1 - bernoulliBiasProb x = exp (-x) / (2 * cosh x)`. -/
theorem one_sub_bernoulliBiasProb (x : ℝ) :
    1 - bernoulliBiasProb x = Real.exp (-x) / (2 * Real.cosh x) := by
  rw [bernoulliBiasProb_apply, one_sub_div (mul_ne_zero two_ne_zero (Real.cosh_pos x).ne'),
    Real.cosh_eq]
  ring

/-- Complement equality `1 - bernoulliBiasProb x = bernoulliBiasProb (-x)`. -/
theorem one_sub_bernoulliBiasProb_eq_neg (x : ℝ) :
    1 - bernoulliBiasProb x = bernoulliBiasProb (-x) := by
  rw [one_sub_bernoulliBiasProb, bernoulliBiasProb_apply, Real.cosh_neg]

/-- Tail bound `1 - bernoulliBiasProb x ≤ Real.exp (-2 * x)` for all $x \in \mathbb{R}$. -/
theorem one_sub_bernoulliBiasProb_le_exp (x : ℝ) :
    1 - bernoulliBiasProb x ≤ Real.exp (-2 * x) := by
  rw [one_sub_bernoulliBiasProb]
  have hle : Real.exp x ≤ 2 * Real.cosh x := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
  calc Real.exp (-x) / (2 * Real.cosh x)
      ≤ Real.exp (-x) / Real.exp x :=
        div_le_div_of_nonneg_left (Real.exp_pos (-x)).le (Real.exp_pos x) hle
    _ = Real.exp (-2 * x) := by rw [← Real.exp_sub]; congr 1; ring

/-- Characteristic function of `bernoulliHalfMeasure (bernoulliBiasProb x)`. -/
theorem charFun_bernoulliHalfMeasure_bias (x t : ℝ) :
    charFun (bernoulliHalfMeasure (bernoulliBiasProb x)) t =
      Complex.cosh ((x : ℂ) + Complex.I * (t : ℂ) / 2) / Complex.cosh (x : ℂ) := by
  rw [charFun_bernoulliHalfMeasure (bernoulliBiasProb_pos x).le
      (bernoulliBiasProb_lt_one x).le t, one_sub_bernoulliBiasProb, bernoulliBiasProb_apply]
  push_cast [Complex.ofReal_exp, Complex.ofReal_cosh]
  have hcosh : Complex.cosh (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos x).ne'
  have hexp1 : Complex.exp (x : ℂ) = Complex.cosh (x : ℂ) + Complex.sinh (x : ℂ) :=
    (Complex.cosh_add_sinh _).symm
  have hexp2 : Complex.exp (-(x : ℂ)) = Complex.cosh (x : ℂ) - Complex.sinh (x : ℂ) :=
    (Complex.cosh_sub_sinh _).symm
  have hexp3 : Complex.exp (Complex.I * (t : ℂ) / 2) =
      Complex.cosh (Complex.I * (t : ℂ) / 2) + Complex.sinh (Complex.I * (t : ℂ) / 2) :=
    (Complex.cosh_add_sinh _).symm
  have hexp4 : Complex.exp (-(Complex.I * (t : ℂ) / 2)) =
      Complex.cosh (Complex.I * (t : ℂ) / 2) - Complex.sinh (Complex.I * (t : ℂ) / 2) :=
    (Complex.cosh_sub_sinh _).symm
  rw [show -Complex.I * (t : ℂ) / 2 = -(Complex.I * (t : ℂ) / 2) by ring,
    hexp1, hexp2, hexp3, hexp4, Complex.cosh_add]
  field_simp [hcosh]; ring

/-- Characteristic function of `bernoulliHalfMeasure (1 - bernoulliBiasProb x)`. -/
theorem charFun_bernoulliHalfMeasure_one_sub_bias (x t : ℝ) :
    charFun (bernoulliHalfMeasure (1 - bernoulliBiasProb x)) t =
      Complex.cosh ((x : ℂ) - Complex.I * (t : ℂ) / 2) / Complex.cosh (x : ℂ) := by
  rw [one_sub_bernoulliBiasProb_eq_neg, charFun_bernoulliHalfMeasure_bias (-x) t]
  push_cast
  rw [show -(x : ℂ) + Complex.I * (t : ℂ) / 2 = -((x : ℂ) - Complex.I * (t : ℂ) / 2) by ring,
    Complex.cosh_neg, Complex.cosh_neg]

/-- Product probability measure on `ℕ → ℝ × ℝ` whose `n`-th coordinate is the product of two
independent $\pm 1/2$ Bernoulli measures with biases `bernoulliBiasProb (a n)` and
`1 - bernoulliBiasProb (a n)`. -/
def bernoulliPairMeasure (a : ℕ → ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun n : ℕ ↦
    (bernoulliHalfMeasure (bernoulliBiasProb (a n))).prod
      (bernoulliHalfMeasure (1 - bernoulliBiasProb (a n)))

/-- Unapplied definitional unfolding of `bernoulliPairMeasure`. -/
theorem bernoulliPairMeasure_def : bernoulliPairMeasure = fun a : ℕ → ℝ ↦
    Measure.infinitePi fun n : ℕ ↦
      (bernoulliHalfMeasure (bernoulliBiasProb (a n))).prod
        (bernoulliHalfMeasure (1 - bernoulliBiasProb (a n))) := by rfl

/-- Evaluation of `bernoulliPairMeasure a`. -/
@[simp] theorem bernoulliPairMeasure_apply (a : ℕ → ℝ) : bernoulliPairMeasure a =
    Measure.infinitePi fun n : ℕ ↦
      (bernoulliHalfMeasure (bernoulliBiasProb (a n))).prod
        (bernoulliHalfMeasure (1 - bernoulliBiasProb (a n))) := by rfl

/-- `bernoulliPairMeasure a` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliPairMeasure (a : ℕ → ℝ) :
    IsProbabilityMeasure (bernoulliPairMeasure a) := by
  have h1 : ∀ n, IsProbabilityMeasure (bernoulliHalfMeasure (bernoulliBiasProb (a n))) :=
    fun n ↦ isProbabilityMeasure_bernoulliHalfMeasure
      (bernoulliBiasProb_pos (a n)).le (bernoulliBiasProb_lt_one (a n)).le
  have h2 : ∀ n, IsProbabilityMeasure (bernoulliHalfMeasure (1 - bernoulliBiasProb (a n))) :=
    fun n ↦ isProbabilityMeasure_bernoulliHalfMeasure
      (sub_nonneg.mpr (bernoulliBiasProb_lt_one (a n)).le)
      (sub_le_self 1 (bernoulliBiasProb_pos (a n)).le)
  rw [bernoulliPairMeasure_apply]
  infer_instance

/-- Marginal law of the `n`-th pair coordinate under `bernoulliPairMeasure a`. -/
theorem hasLaw_pair_bernoulliPairMeasure (a : ℕ → ℝ) (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ × ℝ ↦ ω n)
      ((bernoulliHalfMeasure (bernoulliBiasProb (a n))).prod
        (bernoulliHalfMeasure (1 - bernoulliBiasProb (a n))))
      (bernoulliPairMeasure a) := by
  have h1 : ∀ k, IsProbabilityMeasure (bernoulliHalfMeasure (bernoulliBiasProb (a k))) :=
    fun k ↦ isProbabilityMeasure_bernoulliHalfMeasure
      (bernoulliBiasProb_pos (a k)).le (bernoulliBiasProb_lt_one (a k)).le
  have h2 : ∀ k, IsProbabilityMeasure (bernoulliHalfMeasure (1 - bernoulliBiasProb (a k))) :=
    fun k ↦ isProbabilityMeasure_bernoulliHalfMeasure
      (sub_nonneg.mpr (bernoulliBiasProb_lt_one (a k)).le)
      (sub_le_self 1 (bernoulliBiasProb_pos (a k)).le)
  refine ⟨(measurable_pi_apply n).aemeasurable, ?_⟩
  rw [bernoulliPairMeasure_apply]
  exact Measure.infinitePi_map_eval _ n

/-- Marginal law of the first coordinate `(ω n).1` under `bernoulliPairMeasure a`. -/
theorem hasLaw_fst_bernoulliPairMeasure (a : ℕ → ℝ) (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ × ℝ ↦ (ω n).1)
      (bernoulliHalfMeasure (bernoulliBiasProb (a n))) (bernoulliPairMeasure a) := by
  have h1 := isProbabilityMeasure_bernoulliHalfMeasure
    (bernoulliBiasProb_pos (a n)).le (bernoulliBiasProb_lt_one (a n)).le
  have h2 := isProbabilityMeasure_bernoulliHalfMeasure
    (sub_nonneg.mpr (bernoulliBiasProb_lt_one (a n)).le)
    (sub_le_self 1 (bernoulliBiasProb_pos (a n)).le)
  exact measurePreserving_fst.fun_comp_hasLaw (hasLaw_pair_bernoulliPairMeasure a n)

/-- Marginal law of the second coordinate `(ω n).2` under `bernoulliPairMeasure a`. -/
theorem hasLaw_snd_bernoulliPairMeasure (a : ℕ → ℝ) (n : ℕ) :
    HasLaw (fun ω : ℕ → ℝ × ℝ ↦ (ω n).2)
      (bernoulliHalfMeasure (1 - bernoulliBiasProb (a n))) (bernoulliPairMeasure a) := by
  have h1 := isProbabilityMeasure_bernoulliHalfMeasure
    (bernoulliBiasProb_pos (a n)).le (bernoulliBiasProb_lt_one (a n)).le
  have h2 := isProbabilityMeasure_bernoulliHalfMeasure
    (sub_nonneg.mpr (bernoulliBiasProb_lt_one (a n)).le)
    (sub_le_self 1 (bernoulliBiasProb_pos (a n)).le)
  exact measurePreserving_snd.fun_comp_hasLaw (hasLaw_pair_bernoulliPairMeasure a n)

/-- Mutual independence of all first and second coordinates under `bernoulliPairMeasure a`. -/
theorem iIndepFun_bernoulliPairMeasure (a : ℕ → ℝ) :
    iIndepFun (Sum.elim (fun n (ω : ℕ → ℝ × ℝ) ↦ (ω n).1) (fun n ω ↦ (ω n).2))
      (bernoulliPairMeasure a) := by
  classical
  have h1 : ∀ k, IsProbabilityMeasure (bernoulliHalfMeasure (bernoulliBiasProb (a k))) :=
    fun k ↦ isProbabilityMeasure_bernoulliHalfMeasure
      (bernoulliBiasProb_pos (a k)).le (bernoulliBiasProb_lt_one (a k)).le
  have h2 : ∀ k, IsProbabilityMeasure (bernoulliHalfMeasure (1 - bernoulliBiasProb (a k))) :=
    fun k ↦ isProbabilityMeasure_bernoulliHalfMeasure
      (sub_nonneg.mpr (bernoulliBiasProb_lt_one (a k)).le)
      (sub_le_self 1 (bernoulliBiasProb_pos (a k)).le)
  have hpair : iIndepFun (fun n (ω : ℕ → ℝ × ℝ) ↦ ω n) (bernoulliPairMeasure a) := by
    rw [bernoulliPairMeasure_apply]
    exact iIndepFun_infinitePi (X := fun _ p ↦ p) (fun _ ↦ measurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset ℕ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset ℕ := S.preimage Sum.inr Sum.inr_injective.injOn
  let I : Finset ℕ := S₁ ∪ S₂
  let A : ℕ → Set ℝ := fun n ↦ if Sum.inl n ∈ S then sets (Sum.inl n) else Set.univ
  let B : ℕ → Set ℝ := fun n ↦ if Sum.inr n ∈ S then sets (Sum.inr n) else Set.univ
  have hinter :
      (⋂ i ∈ S, Sum.elim (fun n (ω : ℕ → ℝ × ℝ) ↦ (ω n).1) (fun n ω ↦ (ω n).2) i ⁻¹' sets i) =
        ⋂ n ∈ I, (fun ω : ℕ → ℝ × ℝ ↦ ω n) ⁻¹' (A n ×ˢ B n) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A, B]
    refine ⟨fun h n hn ↦ ?_, fun h i hi ↦ ?_⟩
    · constructor
      · split_ifs with hmem
        · exact h (Sum.inl n) hmem
        · trivial
      · split_ifs with hmem
        · exact h (Sum.inr n) hmem
        · trivial
    · rcases i with n | n
      · have hni : n ∈ I := Finset.mem_union.mpr (Or.inl (Finset.mem_preimage.mpr hi))
        simpa [hi] using (h n hni).1
      · have hni : n ∈ I := Finset.mem_union.mpr (Or.inr (Finset.mem_preimage.mpr hi))
        simpa [hi] using (h n hni).2
  have hAB : ∀ n : ℕ, MeasurableSet (A n ×ˢ B n) := fun n ↦ by
    refine MeasurableSet.prod ?_ ?_
    · by_cases hm : Sum.inl n ∈ S
      · simp only [A, hm, ↓reduceIte]; exact hsets _ hm
      · simp only [A, hm, ↓reduceIte, MeasurableSet.univ]
    · by_cases hm : Sum.inr n ∈ S
      · simp only [B, hm, ↓reduceIte]; exact hsets _ hm
      · simp only [B, hm, ↓reduceIte, MeasurableSet.univ]
  have hcoord : ∀ n : ℕ,
      (bernoulliPairMeasure a) ((fun ω : ℕ → ℝ × ℝ ↦ ω n) ⁻¹' (A n ×ˢ B n)) =
        bernoulliHalfMeasure (bernoulliBiasProb (a n)) (A n) *
          bernoulliHalfMeasure (1 - bernoulliBiasProb (a n)) (B n) := fun n ↦ by
    rw [← Measure.map_apply (measurable_pi_apply n) (hAB n),
      (hasLaw_pair_bernoulliPairMeasure a n).map_eq, Measure.prod_prod]
  rw [hinter, hpair.measure_inter_preimage_eq_mul I (fun n _ ↦ hAB n)]
  simp_rw [hcoord, Finset.prod_mul_distrib]
  have hprod1 :
      (∏ n ∈ I, bernoulliHalfMeasure (bernoulliBiasProb (a n)) (A n)) =
        ∏ n ∈ S₁, bernoulliHalfMeasure (bernoulliBiasProb (a n)) (sets (Sum.inl n)) := by
    rw [← Finset.prod_subset (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))]
    · refine Finset.prod_congr rfl fun n hn ↦ ?_
      simp only [A, S₁, Finset.mem_preimage] at hn ⊢
      simp only [hn, ↓reduceIte]
    · intro n _ hn
      simp only [A, S₁, Finset.mem_preimage] at hn ⊢
      simp only [hn, ↓reduceIte, measure_univ]
  have hprod2 :
      (∏ n ∈ I, bernoulliHalfMeasure (1 - bernoulliBiasProb (a n)) (B n)) =
        ∏ n ∈ S₂, bernoulliHalfMeasure (1 - bernoulliBiasProb (a n)) (sets (Sum.inr n)) := by
    rw [← Finset.prod_subset (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))]
    · refine Finset.prod_congr rfl fun n hn ↦ ?_
      simp only [B, S₂, Finset.mem_preimage] at hn ⊢
      simp only [hn, ↓reduceIte]
    · intro n _ hn
      simp only [B, S₂, Finset.mem_preimage] at hn ⊢
      simp only [hn, ↓reduceIte, measure_univ]
  rw [hprod1, hprod2, ← Finset.prod_filter_mul_prod_filter_not S (fun i ↦ i.isLeft)]
  congr 1
  · refine Finset.prod_bij (fun n _ ↦ Sum.inl n) ?_ ?_ ?_ ?_
    · intro n hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hn, rfl⟩
    · intro _ _ _ _ h
      exact Sum.inl.inj h
    · intro i hi
      rcases i with n | n
      · exact ⟨n, Finset.mem_preimage.mpr (Finset.mem_filter.mp hi).1, rfl⟩
      · simp at hi
    · intro n hn
      have hm : MeasurableSet (sets (Sum.inl n)) := hsets _ (Finset.mem_preimage.mp hn)
      dsimp only [Sum.elim]
      rw [← (hasLaw_fst_bernoulliPairMeasure a n).map_eq]
      exact Measure.map_apply (measurable_fst.comp (measurable_pi_apply n)) hm
  · refine Finset.prod_bij (fun n _ ↦ Sum.inr n) ?_ ?_ ?_ ?_
    · intro n hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hn, by simp⟩
    · intro _ _ _ _ h
      exact Sum.inr.inj h
    · intro i hi
      rcases i with n | n
      · simp at hi
      · exact ⟨n, Finset.mem_preimage.mpr (Finset.mem_filter.mp hi).1, rfl⟩
    · intro n hn
      have hm : MeasurableSet (sets (Sum.inr n)) := hsets _ (Finset.mem_preimage.mp hn)
      dsimp only [Sum.elim]
      rw [← (hasLaw_snd_bernoulliPairMeasure a n).map_eq]
      exact Measure.map_apply (measurable_snd.comp (measurable_pi_apply n)) hm

/-- Independence between the first-coordinate sequence and second-coordinate sequence under
`bernoulliPairMeasure a`. -/
theorem indepFun_bernoulliPairMeasure_seqs (a : ℕ → ℝ) :
    IndepFun (fun (ω : ℕ → ℝ × ℝ) (n : ℕ) ↦ (ω n).1)
      (fun (ω : ℕ → ℝ × ℝ) (n : ℕ) ↦ (ω n).2) (bernoulliPairMeasure a) := by
  have hset := (iIndepFun_bernoulliPairMeasure a).indepFun_set
    (Set.range Sum.inl) (Set.range Sum.inr)
    (Set.disjoint_iff.mpr fun x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by cases ha.trans hb.symm)
    (fun i ↦ by
      rcases i with n | n
      · exact measurable_fst.comp (measurable_pi_apply n)
      · exact measurable_snd.comp (measurable_pi_apply n))
  have hφ1 : Measurable fun (g : Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) → ℝ) (n : ℕ) ↦
      g ⟨Sum.inl n, Set.mem_range_self n⟩ :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hφ2 : Measurable fun (g : Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) → ℝ) (n : ℕ) ↦
      g ⟨Sum.inr n, Set.mem_range_self n⟩ :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  exact hset.comp hφ1 hφ2

/-- Borel--Cantelli finite-support lemma for `bernoulliPairMeasure a`. -/
theorem ae_eventually_eq_half_bernoulliPairMeasure {a : ℕ → ℝ}
    (ha : Summable fun n : ℕ ↦ Real.exp (-2 * a n)) :
    ∀ᵐ ω ∂bernoulliPairMeasure a, ∀ᶠ n in atTop, (ω n).1 = 1 / 2 ∧ (ω n).2 = -1 / 2 := by
  have := isProbabilityMeasure_bernoulliPairMeasure a
  let E₁ : ℕ → Set (ℕ → ℝ × ℝ) := fun n ↦ {ω | (ω n).1 ≠ 1 / 2}
  let E₂ : ℕ → Set (ℕ → ℝ × ℝ) := fun n ↦ {ω | (ω n).2 ≠ -1 / 2}
  have hE1_sum : Summable fun n : ℕ ↦ (bernoulliPairMeasure a).real (E₁ n) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) ha
    have hlaw := hasLaw_fst_bernoulliPairMeasure a n
    have hp0 := (bernoulliBiasProb_pos (a n)).le
    have hp1 := (bernoulliBiasProb_lt_one (a n)).le
    have hmeq : (bernoulliPairMeasure a).real (E₁ n) =
        (bernoulliHalfMeasure (bernoulliBiasProb (a n))).real ({1 / 2}ᶜ) :=
      hlaw.measureReal_eq (measurableSet_singleton (1 / 2 : ℝ)).compl
    rw [hmeq, bernoulliHalfMeasure_real_compl_half hp0 hp1]
    exact one_sub_bernoulliBiasProb_le_exp (a n)
  have hE2_sum : Summable fun n : ℕ ↦ (bernoulliPairMeasure a).real (E₂ n) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) ha
    have hlaw := hasLaw_snd_bernoulliPairMeasure a n
    have hp0 := sub_nonneg.mpr (bernoulliBiasProb_lt_one (a n)).le
    have hp1 := sub_le_self 1 (bernoulliBiasProb_pos (a n)).le
    have hmeq : (bernoulliPairMeasure a).real (E₂ n) =
        (bernoulliHalfMeasure (1 - bernoulliBiasProb (a n))).real ({-1 / 2}ᶜ) :=
      hlaw.measureReal_eq (measurableSet_singleton (-1 / 2 : ℝ)).compl
    rw [hmeq, bernoulliHalfMeasure_real_compl_neg_half hp0 hp1]
    exact one_sub_bernoulliBiasProb_le_exp (a n)
  have hae1 : ∀ᵐ ω ∂bernoulliPairMeasure a, ∀ᶠ n in atTop, (ω n).1 = 1 / 2 := by
    have h0 := measure_limsup_eq_zero_of_summable_measureReal hE1_sum
    rw [← compl_compl (limsup E₁ atTop)] at h0
    filter_upwards [ae_iff.mpr h0] with ω hω
    simpa [E₁, Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] using hω
  have hae2 : ∀ᵐ ω ∂bernoulliPairMeasure a, ∀ᶠ n in atTop, (ω n).2 = -1 / 2 := by
    have h0 := measure_limsup_eq_zero_of_summable_measureReal hE2_sum
    rw [← compl_compl (limsup E₂ atTop)] at h0
    filter_upwards [ae_iff.mpr h0] with ω hω
    simpa [E₂, Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] using hω
  filter_upwards [hae1, hae2] with ω h1 h2
  exact h1.and h2

/-- Almost-everywhere measurability and partial-sum convergence of a countable sum of measurable
real-valued functions that vanish eventually almost surely. -/
theorem aemeasurable_tsum_of_ae_eventually_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_fin : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω = 0) :
    AEMeasurable (fun ω ↦ ∑' n : ℕ, X n ω) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, X n ω) atTop
        (𝓝 (∑' n : ℕ, X n ω))) := by
  have hlim : ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, X n ω) atTop (𝓝 (∑' n : ℕ, X n ω)) := by
    filter_upwards [hX_fin] with ω hω
    rcases Filter.eventually_atTop.mp hω with ⟨N₀, hN₀⟩
    have hsum : Summable (fun n : ℕ ↦ X n ω) :=
      summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn ↦
        hN₀ n (by simpa [Finset.mem_range] using hn)
    exact hsum.hasSum.tendsto_sum_nat
  exact ⟨aemeasurable_of_tendsto_metrizable_ae'
    (fun N ↦ (Finset.measurable_sum _ fun n _ ↦ hX_meas n).aemeasurable) hlim, hlim⟩

/-- Characteristic function of an almost-surely finitely supported infinite sum of mutually
independent random variables equals the infinite product of their characteristic functions. -/
theorem charFun_map_tsum_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X μ) (hX_fin : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X n ω = 0) (t : ℝ)
    {L : ℂ} (hL : HasProd (fun n : ℕ ↦ charFun (μ.map (X n)) t) L) :
    charFun (μ.map (fun ω ↦ ∑' n : ℕ, X n ω)) t = L := by
  rcases aemeasurable_tsum_of_ae_eventually_zero hX_meas hX_fin with ⟨hS_meas, hlim⟩
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ n ∈ Finset.range N, X n ω
  have hS_cf : ∀ N : ℕ, charFun (μ.map (S N)) t = ∏ n ∈ Finset.range N, charFun (μ.map (X n)) t :=
    fun N ↦ by
    have := (hX_indep.restrict (Finset.range N)).charFun_map_fun_finsetSum_eq_prod
      (fun i _ ↦ (hX_meas i).aemeasurable)
    have hfn := congrFun this t
    simp only [Finset.prod_apply] at hfn
    exact hfn
  have hcf_tendsto : Tendsto (fun N : ℕ ↦ charFun (μ.map (S N)) t) atTop
      (𝓝 (charFun (μ.map (fun ω ↦ ∑' n : ℕ, X n ω)) t)) := by
    have h_int : Tendsto
        (fun N : ℕ ↦ ∫ ω, Complex.exp ((t : ℂ) * ((S N ω : ℝ) : ℂ) * Complex.I) ∂μ)
        atTop (𝓝 (∫ ω, Complex.exp ((t : ℂ) * ((∑' n : ℕ, X n ω : ℝ) : ℂ) * Complex.I) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ (Measurable.aestronglyMeasurable
          (by have := Finset.measurable_sum (Finset.range N) fun n _ ↦ hX_meas n; fun_prop)))
        (integrable_const (1 : ℝ))
        (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
          rw [Complex.norm_exp]; simp) ?_
      filter_upwards [hlim] with ω hω
      have hcont : Continuous fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
        fun_prop
      exact hcont.continuousAt.tendsto.comp hω
    rw [charFun_apply_real, integral_map hS_meas (by fun_prop)]
    refine h_int.congr' (Eventually.of_forall fun N ↦ ?_)
    dsimp only
    rw [charFun_apply_real,
      integral_map (Finset.measurable_sum _ fun n _ ↦ hX_meas n).aemeasurable (by fun_prop)]
  have hprod_tendsto : Tendsto (fun N : ℕ ↦ charFun (μ.map (S N)) t) atTop (𝓝 L) :=
    hL.tendsto_prod_nat.congr fun N ↦ (hS_cf N).symm
  exact tendsto_nhds_unique hcf_tendsto hprod_tendsto

private lemma complex_cosh_add_mul_cosh_sub_div_sq (a b : ℂ) (ha : Complex.cosh a ≠ 0) :
    (Complex.cosh (a + b) * Complex.cosh (a - b)) / Complex.cosh a ^ 2 =
      1 + Complex.sinh b ^ 2 / Complex.cosh a ^ 2 := by
  rw [Complex.cosh_add, Complex.cosh_sub]
  field_simp [ha]
  linear_combination Complex.sinh b ^ 2 * Complex.cosh_sq_sub_sinh_sq a +
    Complex.cosh a ^ 2 * Complex.cosh_sq_sub_sinh_sq b

/-- Multipliability of the hyperbolic-cosine infinite product factors. -/
theorem multipliable_cosh_div_sq {a : ℕ → ℝ} (ha : Summable fun n : ℕ ↦ Real.exp (-2 * a n))
    (t : ℝ) :
    Multipliable fun n : ℕ ↦
      (Complex.cosh ((a n : ℂ) + Complex.I * (t : ℂ) / 2) *
        Complex.cosh ((a n : ℂ) - Complex.I * (t : ℂ) / 2)) / Complex.cosh (a n : ℂ) ^ 2 := by
  have hsum : Summable fun n : ℕ ↦
      Complex.sinh (Complex.I * (t : ℂ) / 2) ^ 2 / Complex.cosh (a n : ℂ) ^ 2 := by
    refine Summable.of_norm
      ((ha.mul_left (4 * ‖Complex.sinh (Complex.I * (t : ℂ) / 2)‖ ^ 2)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [norm_div, norm_pow, norm_pow, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    have hexp : Real.exp (a n) / 2 ≤ Real.cosh (a n) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(a n))]
    have hsq : Real.exp (2 * a n) / 4 ≤ Real.cosh (a n) ^ 2 := by
      have h1 : (Real.exp (a n) / 2) ^ 2 ≤ Real.cosh (a n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp 2
      rwa [div_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * a n = 2 * a n by norm_num,
        show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
    have hinv : 1 / Real.cosh (a n) ^ 2 ≤ 4 * Real.exp (-2 * a n) := by
      calc 1 / Real.cosh (a n) ^ 2
          ≤ 1 / (Real.exp (2 * a n) / 4) :=
            (one_div_le_one_div (pow_pos (Real.cosh_pos _) 2) (by positivity)).mpr hsq
        _ = 4 * Real.exp (-2 * a n) := by
            rw [one_div_div, show -2 * a n = -(2 * a n) by ring, Real.exp_neg]; ring
    calc ‖Complex.sinh (Complex.I * (t : ℂ) / 2)‖ ^ 2 / Real.cosh (a n) ^ 2
        = ‖Complex.sinh (Complex.I * (t : ℂ) / 2)‖ ^ 2 * (1 / Real.cosh (a n) ^ 2) := by ring
      _ ≤ ‖Complex.sinh (Complex.I * (t : ℂ) / 2)‖ ^ 2 * (4 * Real.exp (-2 * a n)) := by gcongr
      _ = 4 * ‖Complex.sinh (Complex.I * (t : ℂ) / 2)‖ ^ 2 * Real.exp (-2 * a n) := by ring
  refine (Complex.multipliable_one_add_of_summable hsum).congr fun n ↦ ?_
  have hcosh : Complex.cosh (a n : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos (a n)).ne'
  exact (complex_cosh_add_mul_cosh_sub_div_sq (a n : ℂ) (Complex.I * (t : ℂ) / 2) hcosh).symm

end Papers.arxiv_2303_05942
