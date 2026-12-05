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

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2303_05942.DiscreteGaussianCharFun
public import Papers.arxiv_2303_05942.DiscreteGaussianElliptic
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.EtaAsymptotics
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Papers.arxiv_2303_05942.InfiniteProducts
import TauCeti.Probability.Distributions.DiscreteGaussian.Transforms

/-!
# Stochastic Representations of Discrete Gaussian $\theta_2$ and $\theta_3$ Random Variables

Formalization of Section 7.2 of Salminen and Vignat (`arXiv:2303.05942v1`):

1. Complex and real moment generating functions `(MOM1)` and hyperbolic-cosine infinite-product
   characteristic functions for `discreteGaussianTheta3Measure` and
   `discreteGaussianTheta2Measure`.
2. Infinite-product probability spaces (`Measure.infinitePi`) for the two independent sequences
   of independent asymmetric $\pm 1/2$ Bernoulli random variables $(Z_n^+, Z_n^-)$ and
   $(Y_n^+, Y_n^-)$, almost-sure finite support via Borel--Cantelli, and the stochastic
   representations `eq:theta3` and `eq:theta2` proved via `Measure.ext_of_charFun`.
3. Remark 7.7: the Heine distribution on $\mathbb{N}$ (normalized via Euler's second
   $q$-exponential identity `QCalculus.tsum_euler_qPochhammerInf`), an almost-sure divergence
   counterexample refuting `main.tex:1229-1230` ($\sum Z_n^+$, $-\sum Z_n^-$), and the repaired
   shifted Heine difference decomposition $X_A = \sum_{n \ge 1} (\frac12 + Z_n^-)$,
   $X_B = \sum_{n \ge 1} (\frac12 - Z_n^+)$, all under standard Lean axioms.

## Source correspondence and errata

* Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 7.2,
  lines 1161–1233).
* **Source erratum (`main.tex:1229-1230`)**: Remark 7.7 identifies the Heine components as
  $X_A = \sum_{n \ge 1} Z_n^+$ and $X_B = -\sum_{n \ge 1} Z_n^-$. Since $Z_n^+ \to +1/2$ and
  $Z_n^- \to -1/2$ eventually almost surely, both naive series diverge to $+\infty$ almost surely
  (`heine_naive_series_ae_diverge`). Shifting each term to $\frac12 + Z_n^-$ and
  $\frac12 - Z_n^+$ preserves the difference $X_A - X_B = \sum (Z_n^+ + Z_n^-)$ and produces
  independent Heine random variables (`kemp_heine_decomposition`).
-/

public section

noncomputable section

open Complex Real Filter Topology MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal

namespace Papers.arxiv_2303_05942

/-! ### 3. Stochastic Representations `eq:theta3` and `eq:theta2` -/

/-- Product probability measure on `ℕ → ℝ × ℝ` for the $\theta_3$ Bernoulli representation. -/
def theta3BernoulliMeasure (c : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  bernoulliPairMeasure fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.pi * c

/-- Unapplied definitional unfolding of `theta3BernoulliMeasure`. -/
theorem theta3BernoulliMeasure_def : theta3BernoulliMeasure = fun c : ℝ ↦
    bernoulliPairMeasure fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.pi * c := by rfl

/-- Evaluation of `theta3BernoulliMeasure c`. -/
@[simp] theorem theta3BernoulliMeasure_apply (c : ℝ) : theta3BernoulliMeasure c =
    bernoulliPairMeasure fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * Real.pi * c := by rfl

/-- Coordinate random variable $Z_{n+1}^+$ (`n : ℕ`, 0-indexed). -/
def theta3ZPlus (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω n).1

/-- Unapplied definitional unfolding of `theta3ZPlus`. -/
theorem theta3ZPlus_def : theta3ZPlus = fun (n : ℕ) (ω : ℕ → ℝ × ℝ) ↦ (ω n).1 := by rfl

/-- Evaluation of `theta3ZPlus n ω`. -/
@[simp] theorem theta3ZPlus_apply (n : ℕ) (ω : ℕ → ℝ × ℝ) : theta3ZPlus n ω = (ω n).1 := by rfl

/-- Measurability of `theta3ZPlus n`. -/
@[fun_prop] theorem measurable_theta3ZPlus (n : ℕ) : Measurable (theta3ZPlus n) :=
  measurable_fst.comp (measurable_pi_apply n)

/-- Coordinate random variable $Z_{n+1}^-$ (`n : ℕ`, 0-indexed). -/
def theta3ZMinus (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω n).2

/-- Unapplied definitional unfolding of `theta3ZMinus`. -/
theorem theta3ZMinus_def : theta3ZMinus = fun (n : ℕ) (ω : ℕ → ℝ × ℝ) ↦ (ω n).2 := by rfl

/-- Evaluation of `theta3ZMinus n ω`. -/
@[simp] theorem theta3ZMinus_apply (n : ℕ) (ω : ℕ → ℝ × ℝ) : theta3ZMinus n ω = (ω n).2 := by rfl

/-- Measurability of `theta3ZMinus n`. -/
@[fun_prop] theorem measurable_theta3ZMinus (n : ℕ) : Measurable (theta3ZMinus n) :=
  measurable_snd.comp (measurable_pi_apply n)

private instance instIsProbBernoulliBias (x : ℝ) :
    IsProbabilityMeasure (bernoulliHalfMeasure (bernoulliBiasProb x)) :=
  isProbabilityMeasure_bernoulliHalfMeasure
    (bernoulliBiasProb_pos x).le (bernoulliBiasProb_lt_one x).le

private instance instIsProbOneSubBernoulliBias (x : ℝ) :
    IsProbabilityMeasure (bernoulliHalfMeasure (1 - bernoulliBiasProb x)) :=
  isProbabilityMeasure_bernoulliHalfMeasure
    (sub_nonneg.mpr (bernoulliBiasProb_lt_one x).le)
    (sub_le_self 1 (bernoulliBiasProb_pos x).le)

/-- Infinite Bernoulli series random variable $\sum_{n \ge 1} (Z_n^+ + Z_n^-)$. -/
def theta3SeriesRV (ω : ℕ → ℝ × ℝ) : ℝ := ∑' n : ℕ, (theta3ZPlus n ω + theta3ZMinus n ω)

/-- Unapplied definitional unfolding of `theta3SeriesRV`. -/
theorem theta3SeriesRV_def :
    theta3SeriesRV = fun ω : ℕ → ℝ × ℝ ↦ ∑' n : ℕ, (theta3ZPlus n ω + theta3ZMinus n ω) := by rfl

/-- Evaluation of `theta3SeriesRV ω`. -/
@[simp] theorem theta3SeriesRV_apply (ω : ℕ → ℝ × ℝ) :
    theta3SeriesRV ω = ∑' n : ℕ, (theta3ZPlus n ω + theta3ZMinus n ω) := by rfl

/-- `theta3BernoulliMeasure c` is a probability measure. -/
theorem isProbabilityMeasure_theta3BernoulliMeasure (c : ℝ) :
    IsProbabilityMeasure (theta3BernoulliMeasure c) :=
  isProbabilityMeasure_bernoulliPairMeasure _

/-- Mutual independence of the combined family `(Z_n^+, Z_n^-)_{n ∈ ℕ}` under
`theta3BernoulliMeasure c`. -/
theorem iIndepFun_theta3Z (c : ℝ) :
    iIndepFun (Sum.elim theta3ZPlus theta3ZMinus) (theta3BernoulliMeasure c) :=
  iIndepFun_bernoulliPairMeasure _

/-- Independence of the two sequences `(Z_n^+)_{n}` and `(Z_n^-)_{n}` under
`theta3BernoulliMeasure c`. -/
theorem indepFun_theta3ZPlus_theta3ZMinus (c : ℝ) :
    IndepFun (fun ω n ↦ theta3ZPlus n ω) (fun ω n ↦ theta3ZMinus n ω)
      (theta3BernoulliMeasure c) :=
  indepFun_bernoulliPairMeasure_seqs _

/-- Law of `theta3ZPlus n` under `theta3BernoulliMeasure c`. -/
theorem theta3ZPlus_real_half (c : ℝ) (n : ℕ) :
    (theta3BernoulliMeasure c).real {ω | theta3ZPlus n ω = 1 / 2} =
      Real.exp (((n : ℝ) + 1 / 2) * Real.pi * c) /
        (2 * Real.cosh (((n : ℝ) + 1 / 2) * Real.pi * c)) := by
  have hlaw := hasLaw_fst_bernoulliPairMeasure (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) n
  rw [← theta3BernoulliMeasure_apply] at hlaw
  simp only [theta3ZPlus_apply]
  rw [hlaw.measureReal_eq (measurableSet_singleton (1 / 2 : ℝ)), Set.ofPred_eq_eq_singleton,
    bernoulliHalfMeasure_real_half (bernoulliBiasProb_pos _).le (bernoulliBiasProb_lt_one _).le,
    bernoulliBiasProb_apply]

/-- Probability that `theta3ZPlus n = -1/2` under `theta3BernoulliMeasure c`. -/
theorem theta3ZPlus_real_neg_half (c : ℝ) (n : ℕ) :
    (theta3BernoulliMeasure c).real {ω | theta3ZPlus n ω = -1 / 2} =
      Real.exp (-(((n : ℝ) + 1 / 2) * Real.pi * c)) /
        (2 * Real.cosh (((n : ℝ) + 1 / 2) * Real.pi * c)) := by
  have hlaw := hasLaw_fst_bernoulliPairMeasure (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) n
  rw [← theta3BernoulliMeasure_apply] at hlaw
  simp only [theta3ZPlus_apply]
  rw [hlaw.measureReal_eq (measurableSet_singleton (-1 / 2 : ℝ)), Set.ofPred_eq_eq_singleton,
    bernoulliHalfMeasure_real_neg_half (bernoulliBiasProb_pos _).le
      (bernoulliBiasProb_lt_one _).le,
    one_sub_bernoulliBiasProb]

/-- Probability that `theta3ZMinus n = -1/2` under `theta3BernoulliMeasure c`. -/
theorem theta3ZMinus_real_neg_half (c : ℝ) (n : ℕ) :
    (theta3BernoulliMeasure c).real {ω | theta3ZMinus n ω = -1 / 2} =
      Real.exp (((n : ℝ) + 1 / 2) * Real.pi * c) /
        (2 * Real.cosh (((n : ℝ) + 1 / 2) * Real.pi * c)) := by
  have hlaw := hasLaw_snd_bernoulliPairMeasure (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) n
  rw [← theta3BernoulliMeasure_apply] at hlaw
  have hp0 := sub_nonneg.mpr (bernoulliBiasProb_lt_one (((n : ℝ) + 1 / 2) * Real.pi * c)).le
  have hp1 := sub_le_self 1 (bernoulliBiasProb_pos (((n : ℝ) + 1 / 2) * Real.pi * c)).le
  simp only [theta3ZMinus_apply]
  rw [hlaw.measureReal_eq (measurableSet_singleton (-1 / 2 : ℝ)), Set.ofPred_eq_eq_singleton,
    bernoulliHalfMeasure_real_neg_half hp0 hp1, sub_sub_cancel, bernoulliBiasProb_apply]

/-- Probability that `theta3ZMinus n = +1/2` under `theta3BernoulliMeasure c`. -/
theorem theta3ZMinus_real_half (c : ℝ) (n : ℕ) :
    (theta3BernoulliMeasure c).real {ω | theta3ZMinus n ω = 1 / 2} =
      Real.exp (-(((n : ℝ) + 1 / 2) * Real.pi * c)) /
        (2 * Real.cosh (((n : ℝ) + 1 / 2) * Real.pi * c)) := by
  have hlaw := hasLaw_snd_bernoulliPairMeasure (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) n
  rw [← theta3BernoulliMeasure_apply] at hlaw
  have hp0 := sub_nonneg.mpr (bernoulliBiasProb_lt_one (((n : ℝ) + 1 / 2) * Real.pi * c)).le
  have hp1 := sub_le_self 1 (bernoulliBiasProb_pos (((n : ℝ) + 1 / 2) * Real.pi * c)).le
  simp only [theta3ZMinus_apply]
  rw [hlaw.measureReal_eq (measurableSet_singleton (1 / 2 : ℝ)), Set.ofPred_eq_eq_singleton,
    bernoulliHalfMeasure_real_half hp0 hp1, one_sub_bernoulliBiasProb]

private lemma summable_exp_theta3Rate {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-2 * (((n : ℝ) + 1 / 2) * Real.pi * c)) := by
  have hr : Real.exp (-2 * Real.pi * c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (Real.exp (-Real.pi * c))).congr fun n ↦ ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

/-- Borel--Cantelli finite-support lemma for `theta3BernoulliMeasure c`: almost surely, eventually
$Z_n^+ = 1/2$ and $Z_n^- = -1/2$. -/
theorem theta3Z_ae_eventually_eq {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂theta3BernoulliMeasure c,
      ∀ᶠ n in atTop, theta3ZPlus n ω = 1 / 2 ∧ theta3ZMinus n ω = -1 / 2 :=
  ae_eventually_eq_half_bernoulliPairMeasure (summable_exp_theta3Rate hc)

/-- Almost-sure summability of `n ↦ theta3ZPlus n ω + theta3ZMinus n ω`. -/
theorem summable_theta3SeriesRV_ae {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂theta3BernoulliMeasure c, Summable fun n : ℕ ↦ theta3ZPlus n ω + theta3ZMinus n ω := by
  filter_upwards [theta3Z_ae_eventually_eq hc] with ω hω
  rcases Filter.eventually_atTop.mp hω with ⟨N, hN⟩
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  rcases hN n (by simpa [Finset.mem_range] using hn) with ⟨h1, h2⟩
  rw [h1, h2]; ring

/-- Stochastic series representation for the discrete Gaussian $\theta_3$ law: for $c > 0$,
$\sum_{n \ge 1} (Z_n^+ + Z_n^-) \stackrel{(d)}{=} X_{\theta_3(c)}$. -/
theorem hasLaw_theta3SeriesRV {c : ℝ} (hc : 0 < c) :
    HasLaw theta3SeriesRV ((discreteGaussianTheta3Measure c).map (Int.cast : ℤ → ℝ))
      (theta3BernoulliMeasure c) := by
  have := isProbabilityMeasure_theta3BernoulliMeasure c
  have := isProbabilityMeasure_discreteGaussianTheta3Measure hc
  have : IsProbabilityMeasure ((discreteGaussianTheta3Measure c).map (Int.cast : ℤ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h_ae0 : ∀ᵐ ω ∂theta3BernoulliMeasure c,
      ∀ᶠ n in atTop, theta3ZPlus n ω + theta3ZMinus n ω = 0 := by
    filter_upwards [theta3Z_ae_eventually_eq hc] with ω hω
    exact hω.mono fun n ⟨h1, h2⟩ ↦ by rw [h1, h2]; ring
  have hmeas_sum := (aemeasurable_tsum_of_ae_eventually_zero
    (X := fun n ω ↦ theta3ZPlus n ω + theta3ZMinus n ω) (fun _ ↦ by fun_prop) h_ae0).1
  refine ⟨hmeas_sum, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hindep : iIndepFun (fun n ω ↦ theta3ZPlus n ω + theta3ZMinus n ω)
      (theta3BernoulliMeasure c) := by
    rw [theta3BernoulliMeasure_apply, bernoulliPairMeasure_apply]
    exact iIndepFun_infinitePi (X := fun _ (p : ℝ × ℝ) ↦ p.1 + p.2) (fun _ ↦ by fun_prop)
  have hterm : ∀ n : ℕ,
      charFun ((theta3BernoulliMeasure c).map (fun ω ↦ theta3ZPlus n ω + theta3ZMinus n ω)) t =
        (Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c + Complex.I * (t : ℂ) / 2) *
          Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c - Complex.I * (t : ℂ) / 2)) /
          Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c) ^ 2 := fun n ↦ by
    have hlaw := hasLaw_pair_bernoulliPairMeasure
      (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) n
    rw [← theta3BernoulliMeasure_apply] at hlaw
    have hcomp : ((theta3BernoulliMeasure c).map (fun ω ↦ theta3ZPlus n ω + theta3ZMinus n ω)) =
        (((bernoulliHalfMeasure (bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c))).prod
          (bernoulliHalfMeasure (1 - bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c)))).map
          (fun p : ℝ × ℝ ↦ p.1 + p.2)) := by
      rw [← hlaw.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hcomp, charFun_map_add_prod_eq_mul, Pi.mul_apply,
      charFun_bernoulliHalfMeasure_bias, charFun_bernoulliHalfMeasure_one_sub_bias]
    push_cast; ring
  have hmult : Multipliable fun n : ℕ ↦
      (Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c + Complex.I * (t : ℂ) / 2) *
        Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c - Complex.I * (t : ℂ) / 2)) /
        Complex.cosh (((n : ℂ) + 1 / 2) * Real.pi * c) ^ 2 :=
    (multipliable_cosh_div_sq (summable_exp_theta3Rate hc) t).congr fun n ↦ by push_cast; rfl
  have hL : HasProd (fun n : ℕ ↦
      charFun ((theta3BernoulliMeasure c).map (fun ω ↦ theta3ZPlus n ω + theta3ZMinus n ω)) t)
      (charFun ((discreteGaussianTheta3Measure c).map (Int.cast : ℤ → ℝ)) t) := by
    rw [charFun_discreteGaussianTheta3Measure_eq_tprod_cosh hc t]
    exact hmult.hasProd.congr_fun hterm
  simpa [theta3SeriesRV_def] using
    charFun_map_tsum_of_iIndepFun (fun _ ↦ by fun_prop) hindep h_ae0 t hL

/-- Real moment generating function `(MOM1)` of `theta3SeriesRV`. -/
theorem mgf_theta3SeriesRV {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (mgf theta3SeriesRV (theta3BernoulliMeasure c) t : ℂ) =
      theta3 ((t : ℂ) / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
        theta3 0 (Real.exp (-Real.pi * c)) := by
  have hlaw := hasLaw_theta3SeriesRV hc
  rw [← mgf_id_map hlaw.aemeasurable, hlaw.map_eq, mgf_id_map (by fun_prop)]
  exact mgf_discreteGaussianTheta3Measure hc t

/-- Product probability measure on `ℕ → ℝ × ℝ` for the $\theta_2$ Bernoulli representation. -/
def theta2BernoulliMeasure (c : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  bernoulliPairMeasure fun n : ℕ ↦ (n : ℝ) * Real.pi * c

/-- Unapplied definitional unfolding of `theta2BernoulliMeasure`. -/
theorem theta2BernoulliMeasure_def : theta2BernoulliMeasure = fun c : ℝ ↦
    bernoulliPairMeasure fun n : ℕ ↦ (n : ℝ) * Real.pi * c := by rfl

/-- Evaluation of `theta2BernoulliMeasure c`. -/
@[simp] theorem theta2BernoulliMeasure_apply (c : ℝ) : theta2BernoulliMeasure c =
    bernoulliPairMeasure fun n : ℕ ↦ (n : ℝ) * Real.pi * c := by rfl

/-- Coordinate random variable $Y_n^+$ (`n : ℕ`). -/
def theta2YPlus (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω n).1

/-- Unapplied definitional unfolding of `theta2YPlus`. -/
theorem theta2YPlus_def : theta2YPlus = fun (n : ℕ) (ω : ℕ → ℝ × ℝ) ↦ (ω n).1 := by rfl

/-- Evaluation of `theta2YPlus n ω`. -/
@[simp] theorem theta2YPlus_apply (n : ℕ) (ω : ℕ → ℝ × ℝ) : theta2YPlus n ω = (ω n).1 := by rfl

/-- Measurability of `theta2YPlus n`. -/
@[fun_prop] theorem measurable_theta2YPlus (n : ℕ) : Measurable (theta2YPlus n) :=
  measurable_fst.comp (measurable_pi_apply n)

/-- Coordinate random variable $Y_n^-$ (`n : ℕ`). -/
def theta2YMinus (n : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := (ω n).2

/-- Unapplied definitional unfolding of `theta2YMinus`. -/
theorem theta2YMinus_def : theta2YMinus = fun (n : ℕ) (ω : ℕ → ℝ × ℝ) ↦ (ω n).2 := by rfl

/-- Evaluation of `theta2YMinus n ω`. -/
@[simp] theorem theta2YMinus_apply (n : ℕ) (ω : ℕ → ℝ × ℝ) : theta2YMinus n ω = (ω n).2 := by rfl

/-- Measurability of `theta2YMinus n`. -/
@[fun_prop] theorem measurable_theta2YMinus (n : ℕ) : Measurable (theta2YMinus n) :=
  measurable_snd.comp (measurable_pi_apply n)

/-- Infinite Bernoulli series random variable $-1/2 + Y_0^+ + \sum_{n \ge 1} (Y_n^+ + Y_n^-)$. -/
def theta2SeriesRV (ω : ℕ → ℝ × ℝ) : ℝ :=
  -1 / 2 + theta2YPlus 0 ω + ∑' n : ℕ, (theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω)

/-- Unapplied definitional unfolding of `theta2SeriesRV`. -/
theorem theta2SeriesRV_def : theta2SeriesRV = fun ω : ℕ → ℝ × ℝ ↦
    -1 / 2 + theta2YPlus 0 ω + ∑' n : ℕ, (theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω) := by
  rfl

/-- Evaluation of `theta2SeriesRV ω`. -/
@[simp] theorem theta2SeriesRV_apply (ω : ℕ → ℝ × ℝ) : theta2SeriesRV ω =
    -1 / 2 + theta2YPlus 0 ω + ∑' n : ℕ, (theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω) := by
  rfl

/-- `theta2BernoulliMeasure c` is a probability measure. -/
theorem isProbabilityMeasure_theta2BernoulliMeasure (c : ℝ) :
    IsProbabilityMeasure (theta2BernoulliMeasure c) :=
  isProbabilityMeasure_bernoulliPairMeasure _

/-- Mutual independence of the combined family `(Y_n^+, Y_n^-)_{n ∈ ℕ}` under
`theta2BernoulliMeasure c`. -/
theorem iIndepFun_theta2Y (c : ℝ) :
    iIndepFun (Sum.elim theta2YPlus theta2YMinus) (theta2BernoulliMeasure c) :=
  iIndepFun_bernoulliPairMeasure _

/-- Independence of the two sequences `(Y_n^+)_{n}` and `(Y_n^-)_{n}` under
`theta2BernoulliMeasure c`. -/
theorem indepFun_theta2YPlus_theta2YMinus (c : ℝ) :
    IndepFun (fun ω n ↦ theta2YPlus n ω) (fun ω n ↦ theta2YMinus n ω)
      (theta2BernoulliMeasure c) :=
  indepFun_bernoulliPairMeasure_seqs _

/-- Probability that `theta2YPlus n = +1/2` under `theta2BernoulliMeasure c`. -/
theorem theta2YPlus_real_half (c : ℝ) (n : ℕ) :
    (theta2BernoulliMeasure c).real {ω | theta2YPlus n ω = 1 / 2} =
      Real.exp ((n : ℝ) * Real.pi * c) / (2 * Real.cosh ((n : ℝ) * Real.pi * c)) := by
  have hlaw := hasLaw_fst_bernoulliPairMeasure (fun k : ℕ ↦ (k : ℝ) * Real.pi * c) n
  rw [← theta2BernoulliMeasure_apply] at hlaw
  simp only [theta2YPlus_apply]
  rw [hlaw.measureReal_eq (measurableSet_singleton (1 / 2 : ℝ)), Set.ofPred_eq_eq_singleton,
    bernoulliHalfMeasure_real_half (bernoulliBiasProb_pos _).le (bernoulliBiasProb_lt_one _).le,
    bernoulliBiasProb_apply]

/-- Probability that `theta2YPlus n = -1/2` under `theta2BernoulliMeasure c`. -/
theorem theta2YPlus_real_neg_half (c : ℝ) (n : ℕ) :
    (theta2BernoulliMeasure c).real {ω | theta2YPlus n ω = -1 / 2} =
      Real.exp (-((n : ℝ) * Real.pi * c)) / (2 * Real.cosh ((n : ℝ) * Real.pi * c)) := by
  have hlaw := hasLaw_fst_bernoulliPairMeasure (fun k : ℕ ↦ (k : ℝ) * Real.pi * c) n
  rw [← theta2BernoulliMeasure_apply] at hlaw
  simp only [theta2YPlus_apply]
  rw [hlaw.measureReal_eq (measurableSet_singleton (-1 / 2 : ℝ)), Set.ofPred_eq_eq_singleton,
    bernoulliHalfMeasure_real_neg_half (bernoulliBiasProb_pos _).le
      (bernoulliBiasProb_lt_one _).le,
    one_sub_bernoulliBiasProb]

/-- Probability that `theta2YMinus n = -1/2` under `theta2BernoulliMeasure c`. -/
theorem theta2YMinus_real_neg_half (c : ℝ) (n : ℕ) :
    (theta2BernoulliMeasure c).real {ω | theta2YMinus n ω = -1 / 2} =
      Real.exp ((n : ℝ) * Real.pi * c) / (2 * Real.cosh ((n : ℝ) * Real.pi * c)) := by
  have hlaw := hasLaw_snd_bernoulliPairMeasure (fun k : ℕ ↦ (k : ℝ) * Real.pi * c) n
  rw [← theta2BernoulliMeasure_apply] at hlaw
  have hp0 := sub_nonneg.mpr (bernoulliBiasProb_lt_one ((n : ℝ) * Real.pi * c)).le
  have hp1 := sub_le_self 1 (bernoulliBiasProb_pos ((n : ℝ) * Real.pi * c)).le
  simp only [theta2YMinus_apply]
  rw [hlaw.measureReal_eq (measurableSet_singleton (-1 / 2 : ℝ)), Set.ofPred_eq_eq_singleton,
    bernoulliHalfMeasure_real_neg_half hp0 hp1, sub_sub_cancel, bernoulliBiasProb_apply]

/-- Probability that `theta2YMinus n = +1/2` under `theta2BernoulliMeasure c`. -/
theorem theta2YMinus_real_half (c : ℝ) (n : ℕ) :
    (theta2BernoulliMeasure c).real {ω | theta2YMinus n ω = 1 / 2} =
      Real.exp (-((n : ℝ) * Real.pi * c)) / (2 * Real.cosh ((n : ℝ) * Real.pi * c)) := by
  have hlaw := hasLaw_snd_bernoulliPairMeasure (fun k : ℕ ↦ (k : ℝ) * Real.pi * c) n
  rw [← theta2BernoulliMeasure_apply] at hlaw
  have hp0 := sub_nonneg.mpr (bernoulliBiasProb_lt_one ((n : ℝ) * Real.pi * c)).le
  have hp1 := sub_le_self 1 (bernoulliBiasProb_pos ((n : ℝ) * Real.pi * c)).le
  simp only [theta2YMinus_apply]
  rw [hlaw.measureReal_eq (measurableSet_singleton (1 / 2 : ℝ)), Set.ofPred_eq_eq_singleton,
    bernoulliHalfMeasure_real_half hp0 hp1, one_sub_bernoulliBiasProb]

private lemma summable_exp_theta2Rate {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-2 * ((n : ℝ) * Real.pi * c)) := by
  have hr : Real.exp (-2 * Real.pi * c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  refine (summable_geometric_of_lt_one (Real.exp_pos _).le hr).congr fun n ↦ ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma summable_exp_theta2TailRate {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * Real.pi * c)) :=
  (summable_exp_theta2Rate hc).comp_injective Nat.succ_injective

/-- Borel--Cantelli finite-support lemma for `theta2BernoulliMeasure c`. -/
theorem theta2Y_ae_eventually_eq {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂theta2BernoulliMeasure c,
      ∀ᶠ n in atTop, theta2YPlus n ω = 1 / 2 ∧ theta2YMinus n ω = -1 / 2 :=
  ae_eventually_eq_half_bernoulliPairMeasure (summable_exp_theta2Rate hc)

/-- Almost-sure summability of `n ↦ theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω`. -/
theorem summable_theta2SeriesRV_ae {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂theta2BernoulliMeasure c,
      Summable fun n : ℕ ↦ theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω := by
  filter_upwards [theta2Y_ae_eventually_eq hc] with ω hω
  rcases Filter.eventually_atTop.mp hω with ⟨N, hN⟩
  refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  rcases hN (n + 1) (by simp only [Finset.mem_range, not_lt] at hn; omega) with ⟨h1, h2⟩
  rw [h1, h2]; ring

/-- Stochastic series representation for the discrete Gaussian $\theta_2$ law: for $c > 0$,
$-1/2 + Y_0^+ + \sum_{n \ge 1} (Y_n^+ + Y_n^-) \stackrel{(d)}{=} X_{\theta_2(c)}$. -/
theorem hasLaw_theta2SeriesRV {c : ℝ} (hc : 0 < c) :
    HasLaw theta2SeriesRV ((discreteGaussianTheta2Measure c).map (Int.cast : ℤ → ℝ))
      (theta2BernoulliMeasure c) := by
  have := isProbabilityMeasure_theta2BernoulliMeasure c
  have := isProbabilityMeasure_discreteGaussianTheta2Measure hc
  have : IsProbabilityMeasure ((discreteGaussianTheta2Measure c).map (Int.cast : ℤ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let Y₀ : (ℕ → ℝ × ℝ) → ℝ := theta2YPlus 0
  have hY0_meas : Measurable Y₀ := measurable_theta2YPlus 0
  let T : (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ ∑' n : ℕ, (theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω)
  have h_ae0 : ∀ᵐ ω ∂theta2BernoulliMeasure c,
      ∀ᶠ n in atTop, theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω = 0 := by
    filter_upwards [theta2Y_ae_eventually_eq hc] with ω hω
    rcases Filter.eventually_atTop.mp hω with ⟨N, hN⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rcases hN (n + 1) (by omega) with ⟨h1, h2⟩
    rw [h1, h2]; ring
  have hT_meas : AEMeasurable T (theta2BernoulliMeasure c) :=
    (aemeasurable_tsum_of_ae_eventually_zero
      (X := fun n ω ↦ theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω)
      (fun _ ↦ by fun_prop) h_ae0).1
  have hseries_meas : AEMeasurable theta2SeriesRV (theta2BernoulliMeasure c) := by
    have heq : theta2SeriesRV = fun ω ↦ -1 / 2 + Y₀ ω + T ω := by ext ω; simp [Y₀, T]
    rw [heq]
    exact (aemeasurable_const.add hY0_meas.aemeasurable).add hT_meas
  refine ⟨hseries_meas, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hpair_indep : iIndepFun (fun n (ω : ℕ → ℝ × ℝ) ↦ ω n) (theta2BernoulliMeasure c) := by
    rw [theta2BernoulliMeasure_apply, bernoulliPairMeasure_apply]
    exact iIndepFun_infinitePi (X := fun _ p ↦ p) (fun _ ↦ measurable_id)
  have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici (1 : ℕ)) := by simp
  have hblock := hpair_indep.indepFun_set ({0} : Set ℕ) (Set.Ici 1) hdisj
    (fun i ↦ measurable_pi_apply i)
  let π₀ : (({0} : Set ℕ) → ℝ × ℝ) → ℝ := fun g ↦ (g ⟨0, rfl⟩).1
  let π₁ : (Set.Ici (1 : ℕ) → ℝ × ℝ) → (ℕ → ℝ × ℝ) :=
    fun g n ↦ g ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n)⟩
  have hπ0_meas : Measurable π₀ :=
    measurable_fst.comp (measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ)))
  have hπ1_meas : Measurable π₁ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have h01 : IndepFun Y₀ (fun ω ↦ fun n : ℕ ↦ ω (n + 1)) (theta2BernoulliMeasure c) :=
    hblock.comp hπ0_meas hπ1_meas
  have hS_meas : MeasurableSet {u : ℕ → ℝ × ℝ | ∀ᶠ n in atTop, (u n).1 + (u n).2 = 0} := by
    have heq : {u : ℕ → ℝ × ℝ | ∀ᶠ n in atTop, (u n).1 + (u n).2 = 0} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {u : ℕ → ℝ × ℝ | (u n).1 + (u n).2 = 0} := by
      ext u; simp [Filter.eventually_atTop]
    rw [heq]
    refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact (measurableSet_singleton (0 : ℝ)).preimage
      ((measurable_fst.comp (measurable_pi_apply n)).add
        (measurable_snd.comp (measurable_pi_apply n)))
  have hshift_meas : Measurable (fun (ω : ℕ → ℝ × ℝ) (n : ℕ) ↦ ω (n + 1)) :=
    Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1)
  have htail_ae : ∀ᵐ u ∂(theta2BernoulliMeasure c).map (fun ω n ↦ ω (n + 1)),
      ∀ᶠ n in atTop, (u n).1 + (u n).2 = 0 := by
    rw [ae_map_iff hshift_meas.aemeasurable hS_meas]
    simpa [theta2YPlus_apply, theta2YMinus_apply] using h_ae0
  have htail_sum_meas : AEMeasurable (fun u : ℕ → ℝ × ℝ ↦ ∑' n : ℕ, ((u n).1 + (u n).2))
      ((theta2BernoulliMeasure c).map (fun ω n ↦ ω (n + 1))) :=
    (aemeasurable_tsum_of_ae_eventually_zero (fun _ ↦ by fun_prop) htail_ae).1
  have hY0_T_indep : IndepFun Y₀ T (theta2BernoulliMeasure c) :=
    h01.comp₀ hY0_meas.aemeasurable hshift_meas.aemeasurable measurable_id.aemeasurable
      htail_sum_meas
  have hcf_add : charFun ((theta2BernoulliMeasure c).map theta2SeriesRV) t =
      Complex.exp (-(Complex.I * (t : ℂ)) / 2) *
        (charFun ((theta2BernoulliMeasure c).map Y₀) t *
          charFun ((theta2BernoulliMeasure c).map T) t) := by
    have h1 : theta2SeriesRV = (fun x : ℝ ↦ (-1 / 2 : ℝ) + x) ∘ (Y₀ + T) := by
      ext ω
      change theta2SeriesRV ω = (-1 / 2 : ℝ) + (Y₀ ω + T ω)
      rw [theta2SeriesRV_apply]
      dsimp only [Y₀, T]
      ring
    rw [h1,
      ← AEMeasurable.map_map_of_aemeasurable (g := fun x : ℝ ↦ (-1 / 2 : ℝ) + x) (by fun_prop)
        (hY0_meas.aemeasurable.add hT_meas),
      charFun_map_const_add, hY0_T_indep.charFun_map_add_eq_mul hY0_meas.aemeasurable hT_meas,
      Pi.mul_apply, mul_comm _ (Complex.exp _)]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1; congr 1; push_cast; ring
  have hcf_Y0 : charFun ((theta2BernoulliMeasure c).map Y₀) t =
      Complex.cosh (Complex.I * (t : ℂ) / 2) := by
    have hlaw := hasLaw_fst_bernoulliPairMeasure (fun k : ℕ ↦ (k : ℝ) * Real.pi * c) 0
    rw [← theta2BernoulliMeasure_apply] at hlaw
    have hY0_map : (theta2BernoulliMeasure c).map Y₀ =
        bernoulliHalfMeasure (bernoulliBiasProb (((0 : ℕ) : ℝ) * Real.pi * c)) := hlaw.map_eq
    rw [hY0_map, charFun_bernoulliHalfMeasure_bias]
    simp [Complex.cosh_zero]
  have hindep_tail : iIndepFun (fun n ω ↦ theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω)
      (theta2BernoulliMeasure c) := by
    have hp : iIndepFun (fun n ω ↦ theta2YPlus n ω + theta2YMinus n ω)
        (theta2BernoulliMeasure c) := by
      rw [theta2BernoulliMeasure_apply, bernoulliPairMeasure_apply]
      exact iIndepFun_infinitePi (X := fun _ (p : ℝ × ℝ) ↦ p.1 + p.2) (fun _ ↦ by fun_prop)
    exact hp.precomp Nat.succ_injective
  have hterm_tail : ∀ n : ℕ,
      charFun ((theta2BernoulliMeasure c).map
        (fun ω ↦ theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω)) t =
        (Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c + Complex.I * (t : ℂ) / 2) *
          Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c - Complex.I * (t : ℂ) / 2)) /
          Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c) ^ 2 := fun n ↦ by
    have hlaw := hasLaw_pair_bernoulliPairMeasure (fun k : ℕ ↦ (k : ℝ) * Real.pi * c) (n + 1)
    rw [← theta2BernoulliMeasure_apply] at hlaw
    have h1 := isProbabilityMeasure_bernoulliHalfMeasure
      (bernoulliBiasProb_pos (((n + 1 : ℕ) : ℝ) * Real.pi * c)).le
      (bernoulliBiasProb_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi * c)).le
    have h2 := isProbabilityMeasure_bernoulliHalfMeasure
      (sub_nonneg.mpr (bernoulliBiasProb_lt_one (((n + 1 : ℕ) : ℝ) * Real.pi * c)).le)
      (sub_le_self 1 (bernoulliBiasProb_pos (((n + 1 : ℕ) : ℝ) * Real.pi * c)).le)
    have hcomp :
        (theta2BernoulliMeasure c).map (fun ω ↦ theta2YPlus (n + 1) ω + theta2YMinus (n + 1) ω) =
          (((bernoulliHalfMeasure (bernoulliBiasProb (((n + 1 : ℕ) : ℝ) * Real.pi * c))).prod
            (bernoulliHalfMeasure
              (1 - bernoulliBiasProb (((n + 1 : ℕ) : ℝ) * Real.pi * c)))).map
            (fun p : ℝ × ℝ ↦ p.1 + p.2)) := by
      rw [← hlaw.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hcomp, charFun_map_add_prod_eq_mul, Pi.mul_apply,
      charFun_bernoulliHalfMeasure_bias, charFun_bernoulliHalfMeasure_one_sub_bias]
    push_cast; ring
  have hmult : Multipliable fun n : ℕ ↦
      (Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c + Complex.I * (t : ℂ) / 2) *
        Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c - Complex.I * (t : ℂ) / 2)) /
        Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c) ^ 2 :=
    (multipliable_cosh_div_sq (summable_exp_theta2TailRate hc) t).congr fun n ↦ by push_cast; rfl
  have hcf_T : charFun ((theta2BernoulliMeasure c).map T) t =
      ∏' n : ℕ,
        (Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c + Complex.I * (t : ℂ) / 2) *
          Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c - Complex.I * (t : ℂ) / 2)) /
          Complex.cosh (((n + 1 : ℕ) : ℂ) * Real.pi * c) ^ 2 :=
    charFun_map_tsum_of_iIndepFun (fun _ ↦ by fun_prop) hindep_tail h_ae0 t
      (hmult.hasProd.congr_fun hterm_tail)
  rw [hcf_add, hcf_Y0, hcf_T, charFun_discreteGaussianTheta2Measure_eq_tprod_cosh hc t, mul_assoc]

/-- Real moment generating function `(MOM1)` of `theta2SeriesRV`. -/
theorem mgf_theta2SeriesRV {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (mgf theta2SeriesRV (theta2BernoulliMeasure c) t : ℂ) =
      Complex.exp (-(t : ℂ) / 2) *
        (theta2 ((t : ℂ) / (2 * Complex.I)) (Real.exp (-Real.pi * c)) /
          theta2 0 (Real.exp (-Real.pi * c))) := by
  have hlaw := hasLaw_theta2SeriesRV hc
  rw [← mgf_id_map hlaw.aemeasurable, hlaw.map_eq, mgf_id_map (by fun_prop)]
  exact mgf_discreteGaussianTheta2Measure hc t

/-! ### 4. Remark 7.7: Heine Distribution, Divergence Counterexample, and Repaired Decomposition -/

/-- Normalized Heine probability weight on $\mathbb{N}$:
$w_q(i) = (-q; q^2)_\infty^{-1} q^{i^2} / (q^2; q^2)_i$. -/
def heineWeight (q : ℝ) (i : ℕ) : ℝ :=
  (TauCeti.qPochhammerInf (-q) (q ^ 2))⁻¹ * q ^ (i ^ 2) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) i

/-- Unapplied definitional unfolding of `heineWeight`. -/
theorem heineWeight_def : heineWeight = fun (q : ℝ) (i : ℕ) ↦
    (TauCeti.qPochhammerInf (-q) (q ^ 2))⁻¹ * q ^ (i ^ 2) /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) i := by rfl

/-- Evaluation of `heineWeight q i`. -/
@[simp] theorem heineWeight_apply (q : ℝ) (i : ℕ) : heineWeight q i =
    (TauCeti.qPochhammerInf (-q) (q ^ 2))⁻¹ * q ^ (i ^ 2) /
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) i := by rfl

/-- Heine distribution on $\mathbb{N}$ with parameter $q$. -/
def heineMeasure (q : ℝ) : Measure ℕ :=
  Measure.sum fun i : ℕ ↦ ENNReal.ofReal (heineWeight q i) • Measure.dirac i

/-- Unapplied definitional unfolding of `heineMeasure`. -/
theorem heineMeasure_def : heineMeasure = fun q : ℝ ↦
    Measure.sum fun i : ℕ ↦ ENNReal.ofReal (heineWeight q i) • Measure.dirac i := by rfl

/-- Evaluation of `heineMeasure q`. -/
@[simp] theorem heineMeasure_apply (q : ℝ) : heineMeasure q =
    Measure.sum fun i : ℕ ↦ ENNReal.ofReal (heineWeight q i) • Measure.dirac i := by rfl

private lemma two_mul_choose_two_add (i : ℕ) : 2 * i.choose 2 + i = i ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith [ih]

private lemma heine_euler_hasSum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    HasSum (fun i : ℕ ↦ w ^ i * q ^ (i ^ 2) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) i)
      (TauCeti.qPochhammerInf (-w * q) (q ^ 2)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  refine (QCalculus.hasSum_euler_qPochhammerInf hq2 (-w * q)).congr_fun fun i ↦ ?_
  have hsq : (-1 : 𝕜) ^ i * (q ^ 2) ^ (i.choose 2) * (-w * q) ^ i = w ^ i * q ^ (i ^ 2) := by
    rw [show -w * q = (-1 : 𝕜) * w * q by ring, mul_pow, mul_pow, ← pow_mul,
      ← two_mul_choose_two_add i, pow_add]
    have hneg : (-1 : 𝕜) ^ i * (-1 : 𝕜) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc (-1 : 𝕜) ^ i * q ^ (2 * i.choose 2) * (((-1 : 𝕜) ^ i * w ^ i) * q ^ i)
        = ((-1 : 𝕜) ^ i * (-1 : 𝕜) ^ i) * (w ^ i * (q ^ (2 * i.choose 2) * q ^ i)) := by ring
      _ = w ^ i * (q ^ (2 * i.choose 2) * q ^ i) := by rw [hneg, one_mul]
  rw [hsq]

/-- Positivity of `TauCeti.qPochhammer (q ^ 2) (q ^ 2) i` for `0 ≤ q < 1`. -/
theorem qPochhammer_sq_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (i : ℕ) :
    0 < TauCeti.qPochhammer (q ^ 2) (q ^ 2) i :=
  TauCeti.qPochhammer_pos (sq_lt_one_iff₀ hq0 |>.mpr hq1) (sq_nonneg q)
    (sq_le_one_iff₀ hq0 |>.mpr hq1.le) i

/-- Positivity `1 ≤ TauCeti.qPochhammerInf (-q) (q ^ 2)` for `0 ≤ q < 1`. -/
theorem one_le_qPochhammerInf_neg_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    1 ≤ TauCeti.qPochhammerInf (-q) (q ^ 2) := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hs := heine_euler_hasSum hq (1 : ℝ)
  simp only [one_pow, one_mul, neg_mul] at hs
  have h0 : (1 : ℝ) = q ^ (0 ^ 2) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) 0 := by simp
  rw [h0]
  exact hs.summable.le_tsum 0 (fun i _ ↦ div_nonneg (pow_nonneg hq0 _)
    (qPochhammer_sq_pos hq0 hq1 i).le) |>.trans_eq hs.tsum_eq

/-- Nonnegativity of `heineWeight q i` for `0 ≤ q < 1`. -/
theorem heineWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (i : ℕ) : 0 ≤ heineWeight q i := by
  have hinf : 0 < TauCeti.qPochhammerInf (-q) (q ^ 2) :=
    lt_of_lt_of_le zero_lt_one (one_le_qPochhammerInf_neg_sq hq0 hq1)
  exact div_nonneg (mul_nonneg (inv_nonneg.mpr hinf.le) (pow_nonneg hq0 _))
    (qPochhammer_sq_pos hq0 hq1 i).le

/-- Zero-index value `heineWeight q 0 = (-q; q^2)_\infty⁻¹`. -/
theorem heineWeight_zero (q : ℝ) : heineWeight q 0 = (TauCeti.qPochhammerInf (-q) (q ^ 2))⁻¹ := by
  simp [heineWeight_apply]

/-- Kemp's weight recursion `P(X_A = i) = P(X_A = 0) * q^{i^2} / (q^2; q^2)_i`. -/
theorem heineWeight_eq_zero_mul (q : ℝ) (i : ℕ) :
    heineWeight q i =
      heineWeight q 0 * q ^ (i ^ 2) / TauCeti.qPochhammer (q ^ 2) (q ^ 2) i := by
  rw [heineWeight_apply, heineWeight_zero]

/-- Normalization `HasSum (heineWeight q) 1` for `0 ≤ q < 1`. -/
theorem hasSum_heineWeight {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : HasSum (heineWeight q) 1 := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hinf : 0 < TauCeti.qPochhammerInf (-q) (q ^ 2) :=
    lt_of_lt_of_le zero_lt_one (one_le_qPochhammerInf_neg_sq hq0 hq1)
  have hs := (heine_euler_hasSum hq (1 : ℝ)).mul_left (TauCeti.qPochhammerInf (-q) (q ^ 2))⁻¹
  simp only [one_pow, one_mul, neg_mul] at hs
  rw [inv_mul_cancel₀ hinf.ne'] at hs
  refine hs.congr_fun fun i ↦ ?_
  simp only [heineWeight_apply]; ring

/-- For `0 ≤ q < 1`, `heineMeasure q` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_heineMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IsProbabilityMeasure (heineMeasure q) := by
  rw [heineMeasure_apply]
  exact (hasSum_heineWeight hq0 hq1).isProbabilityMeasure_sum_dirac (heineWeight_nonneg hq0 hq1)

/-- Singleton mass `(heineMeasure q).real {i} = heineWeight q i` for `0 ≤ q < 1`. -/
theorem heineMeasure_real_singleton {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (i : ℕ) :
    (heineMeasure q).real {i} = heineWeight q i := by
  rw [measureReal_def, heineMeasure_apply, Measure.sum_smul_dirac_singleton,
    ENNReal.toReal_ofReal (heineWeight_nonneg hq0 hq1 i)]

/-- Characteristic function of `(heineMeasure q).map Nat.cast` at `t : ℝ`. -/
theorem charFun_heineMeasure_map_natCast {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (t : ℝ) :
    charFun ((heineMeasure q).map (Nat.cast : ℕ → ℝ)) t =
      TauCeti.qPochhammerInf (-Complex.exp (Complex.I * (t : ℂ)) * (q : ℂ)) ((q : ℂ) ^ 2) /
        TauCeti.qPochhammerInf (-(q : ℂ)) ((q : ℂ) ^ 2) := by
  have hnorm_sum : Summable fun i : ℕ ↦
      (ENNReal.ofReal (heineWeight q i)).toReal *
        ‖Complex.exp ((t * (i : ℝ) : ℝ) * Complex.I)‖ := by
    refine (hasSum_heineWeight hq0 hq1).summable.congr fun i ↦ ?_
    rw [ENNReal.toReal_ofReal (heineWeight_nonneg hq0 hq1 i), Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hint := hasSum_integral_sum_dirac
    (f := fun i : ℕ ↦ Complex.exp ((t : ℂ) * ((i : ℝ) : ℂ) * Complex.I))
    (x := id) (c := fun i : ℕ ↦ ENNReal.ofReal (heineWeight q i))
    (fun _ ↦ ENNReal.ofReal_ne_top)
    (hnorm_sum.congr fun i ↦ by dsimp only [id_eq]; congr 2; push_cast; ring)
  have hcf : charFun ((heineMeasure q).map (Nat.cast : ℕ → ℝ)) t =
      ∑' i : ℕ, (heineWeight q i : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (i : ℂ)) := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), heineMeasure_apply]
    change (∫ x : ℕ, Complex.exp ((t : ℂ) * ((x : ℝ) : ℂ) * Complex.I) ∂
      Measure.sum fun i ↦ ENNReal.ofReal (heineWeight q i) • Measure.dirac (id i)) = _
    rw [← hint.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    simp only [ENNReal.toReal_ofReal (heineWeight_nonneg hq0 hq1 i), Complex.real_smul, id_eq]
    congr 2; push_cast; ring
  have hq : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hq0]
  have heuler := (heine_euler_hasSum hq (Complex.exp (Complex.I * (t : ℂ)))).tsum_eq
  rw [hcf, ← heuler, div_eq_inv_mul, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hinf_coe : ((TauCeti.qPochhammerInf (-q) (q ^ 2) : ℝ) : ℂ) =
      TauCeti.qPochhammerInf (-(q : ℂ)) ((q : ℂ) ^ 2) := by
    have hq_abs : |q| < 1 := by rwa [abs_of_nonneg hq0]
    have hq2_abs : |q ^ 2| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq_abs two_ne_zero
    rw [QSeries.qPochhammerInf_ofReal (-q) (q := q ^ 2) hq2_abs]
    simp
  have hpoc_coe : ((TauCeti.qPochhammer (q ^ 2) (q ^ 2) i : ℝ) : ℂ) =
      TauCeti.qPochhammer ((q : ℂ) ^ 2) ((q : ℂ) ^ 2) i := by
    simp [TauCeti.qPochhammer_def]
  rw [heineWeight_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_pow, hinf_coe, hpoc_coe, ← Complex.exp_nat_mul]
  rw [show ((i : ℕ) : ℂ) * (Complex.I * (t : ℂ)) = Complex.I * (t : ℂ) * (i : ℂ) by ring]
  ring

/-- Almost-sure divergence of the unshifted Bernoulli half-series: for every $c > 0$, almost surely
under `theta3BernoulliMeasure c`, the series $\sum_{n \ge 1} Z_n^+$ and $-\sum_{n \ge 1} Z_n^-$ are
non-summable and their partial sums diverge to $+\infty$. -/
theorem heine_naive_series_ae_diverge {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂theta3BernoulliMeasure c,
      ¬ Summable (fun n : ℕ ↦ theta3ZPlus n ω) ∧
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, theta3ZPlus n ω) atTop atTop ∧
        ¬ Summable (fun n : ℕ ↦ -theta3ZMinus n ω) ∧
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-theta3ZMinus n ω)) atTop atTop := by
  have hdiv_of_ev_half : ∀ {f : ℕ → ℝ}, (∀ᶠ n in atTop, f n = 1 / 2) →
      ¬ Summable f ∧ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop atTop := by
    intro f hf
    rcases Filter.eventually_atTop.mp hf with ⟨N₀, hN₀⟩
    have hsum_eq : ∀ N ≥ N₀, (∑ n ∈ Finset.range N, f n) =
        (∑ n ∈ Finset.range N₀, f n) + ((N : ℝ) - N₀) * (1 / 2) := fun N hN ↦ by
      rw [← Finset.sum_range_add_sum_Ico f hN]
      congr 1
      calc ∑ k ∈ Finset.Ico N₀ N, f k
          = ∑ _k ∈ Finset.Ico N₀ N, (1 / 2 : ℝ) :=
            Finset.sum_congr rfl fun k hk ↦ hN₀ k (Finset.mem_Ico.mp hk).1
        _ = ((N - N₀ : ℕ) : ℝ) * (1 / 2) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = ((N : ℝ) - N₀) * (1 / 2) := by rw [Nat.cast_sub hN]
    have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop atTop := by
      have hlin : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N₀, f n) + ((N : ℝ) - N₀) * (1 / 2))
          atTop atTop :=
        tendsto_const_nhds.add_atTop
          ((tendsto_atTop_add_const_right atTop (-(N₀ : ℝ))
            tendsto_natCast_atTop_atTop).atTop_mul_const
            (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun N ↦ by ring)
      exact hlin.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ (hsum_eq N hN).symm⟩)
    refine ⟨fun hs ↦ ?_, htend⟩
    exact not_tendsto_atTop_of_tendsto_nhds hs.hasSum.tendsto_sum_nat htend
  filter_upwards [theta3Z_ae_eventually_eq hc] with ω hω
  have hp : ∀ᶠ n in atTop, theta3ZPlus n ω = 1 / 2 := hω.mono fun _ h ↦ h.1
  have hm : ∀ᶠ n in atTop, -theta3ZMinus n ω = 1 / 2 := hω.mono fun _ h ↦ by rw [h.2]; norm_num
  exact ⟨(hdiv_of_ev_half hp).1, (hdiv_of_ev_half hp).2,
    (hdiv_of_ev_half hm).1, (hdiv_of_ev_half hm).2⟩

/-- Repaired first Heine component $X_A = \sum_{n \ge 1} (\frac12 + Z_n^-)$ on `ℕ → ℝ × ℝ`. -/
def heineRepairedA (ω : ℕ → ℝ × ℝ) : ℝ := ∑' n : ℕ, (1 / 2 + theta3ZMinus n ω)

/-- Unapplied definitional unfolding of `heineRepairedA`. -/
theorem heineRepairedA_def :
    heineRepairedA = fun ω : ℕ → ℝ × ℝ ↦ ∑' n : ℕ, (1 / 2 + theta3ZMinus n ω) := by rfl

/-- Evaluation of `heineRepairedA ω`. -/
@[simp] theorem heineRepairedA_apply (ω : ℕ → ℝ × ℝ) :
    heineRepairedA ω = ∑' n : ℕ, (1 / 2 + theta3ZMinus n ω) := by rfl

/-- Repaired second Heine component $X_B = \sum_{n \ge 1} (\frac12 - Z_n^+)$ on `ℕ → ℝ × ℝ`. -/
def heineRepairedB (ω : ℕ → ℝ × ℝ) : ℝ := ∑' n : ℕ, (1 / 2 - theta3ZPlus n ω)

/-- Unapplied definitional unfolding of `heineRepairedB`. -/
theorem heineRepairedB_def :
    heineRepairedB = fun ω : ℕ → ℝ × ℝ ↦ ∑' n : ℕ, (1 / 2 - theta3ZPlus n ω) := by rfl

/-- Evaluation of `heineRepairedB ω`. -/
@[simp] theorem heineRepairedB_apply (ω : ℕ → ℝ × ℝ) :
    heineRepairedB ω = ∑' n : ℕ, (1 / 2 - theta3ZPlus n ω) := by rfl

/-- Almost surely under `theta3BernoulliMeasure c`, both repaired Heine series have finite
support, take values in `ℕ`, and satisfy $X_A - X_B = \sum_{n \ge 1} (Z_n^+ + Z_n^-)$. -/
theorem heineRepaired_ae_props {c : ℝ} (hc : 0 < c) :
    ∀ᵐ ω ∂theta3BernoulliMeasure c,
      (∀ᶠ n in atTop, 1 / 2 + theta3ZMinus n ω = 0) ∧
      (∀ᶠ n in atTop, 1 / 2 - theta3ZPlus n ω = 0) ∧
      (∃ i : ℕ, heineRepairedA ω = (i : ℝ)) ∧
      (∃ j : ℕ, heineRepairedB ω = (j : ℝ)) ∧
      heineRepairedA ω - heineRepairedB ω = theta3SeriesRV ω := by
  have hae_supp_plus : ∀ᵐ ω ∂theta3BernoulliMeasure c,
      ∀ n : ℕ, theta3ZPlus n ω = 1 / 2 ∨ theta3ZPlus n ω = -1 / 2 := by
    rw [ae_all_iff]
    intro n
    have hlaw := hasLaw_fst_bernoulliPairMeasure (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) n
    rw [← theta3BernoulliMeasure_apply] at hlaw
    have hm : Measurable (fun x : ℝ ↦ x = (1 / 2 : ℝ) ∨ x = (-1 / 2 : ℝ)) := by
      change Measurable fun x : ℝ ↦ x ∈ ({1 / 2} ∪ {-1 / 2} : Set ℝ)
      exact measurable_mem.mpr
        ((measurableSet_singleton (1 / 2 : ℝ)).union (measurableSet_singleton (-1 / 2 : ℝ)))
    exact (hlaw.ae_iff hm).mpr (ae_mem_bernoulliHalfMeasure _)
  have hae_supp_minus : ∀ᵐ ω ∂theta3BernoulliMeasure c,
      ∀ n : ℕ, theta3ZMinus n ω = 1 / 2 ∨ theta3ZMinus n ω = -1 / 2 := by
    rw [ae_all_iff]
    intro n
    have hlaw := hasLaw_snd_bernoulliPairMeasure (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) n
    rw [← theta3BernoulliMeasure_apply] at hlaw
    have hm : Measurable (fun x : ℝ ↦ x = (1 / 2 : ℝ) ∨ x = (-1 / 2 : ℝ)) := by
      change Measurable fun x : ℝ ↦ x ∈ ({1 / 2} ∪ {-1 / 2} : Set ℝ)
      exact measurable_mem.mpr
        ((measurableSet_singleton (1 / 2 : ℝ)).union (measurableSet_singleton (-1 / 2 : ℝ)))
    exact (hlaw.ae_iff hm).mpr (ae_mem_bernoulliHalfMeasure _)
  filter_upwards [theta3Z_ae_eventually_eq hc, hae_supp_plus, hae_supp_minus] with ω hω hp hm
  have ha_ev : ∀ᶠ n in atTop, 1 / 2 + theta3ZMinus n ω = 0 :=
    hω.mono fun _ h ↦ by rw [h.2]; ring
  have hb_ev : ∀ᶠ n in atTop, 1 / 2 - theta3ZPlus n ω = 0 :=
    hω.mono fun _ h ↦ by rw [h.1]; ring
  rcases Filter.eventually_atTop.mp hω with ⟨N, hN⟩
  have hA_fin : heineRepairedA ω = ∑ n ∈ Finset.range N, (1 / 2 + theta3ZMinus n ω) :=
    tsum_eq_sum fun n hn ↦ by
      rw [(hN n (by simpa [Finset.mem_range] using hn)).2]; ring
  have hB_fin : heineRepairedB ω = ∑ n ∈ Finset.range N, (1 / 2 - theta3ZPlus n ω) :=
    tsum_eq_sum fun n hn ↦ by
      rw [(hN n (by simpa [Finset.mem_range] using hn)).1]; ring
  have hS_fin : theta3SeriesRV ω = ∑ n ∈ Finset.range N, (theta3ZPlus n ω + theta3ZMinus n ω) :=
    tsum_eq_sum fun n hn ↦ by
      rcases hN n (by simpa [Finset.mem_range] using hn) with ⟨h1, h2⟩
      rw [h1, h2]; ring
  have hA_nat : ∃ i : ℕ, heineRepairedA ω = (i : ℝ) := by
    rw [hA_fin]
    have hterm : ∀ n : ℕ, ∃ k : ℕ, 1 / 2 + theta3ZMinus n ω = (k : ℝ) := fun n ↦ by
      rcases hm n with h | h
      · exact ⟨1, by rw [h]; norm_num⟩
      · exact ⟨0, by rw [h]; norm_num⟩
    choose k hk using hterm
    exact ⟨∑ n ∈ Finset.range N, k n, by push_cast; exact Finset.sum_congr rfl fun n _ ↦ hk n⟩
  have hB_nat : ∃ j : ℕ, heineRepairedB ω = (j : ℝ) := by
    rw [hB_fin]
    have hterm : ∀ n : ℕ, ∃ k : ℕ, 1 / 2 - theta3ZPlus n ω = (k : ℝ) := fun n ↦ by
      rcases hp n with h | h
      · exact ⟨0, by rw [h]; norm_num⟩
      · exact ⟨1, by rw [h]; norm_num⟩
    choose k hk using hterm
    exact ⟨∑ n ∈ Finset.range N, k n, by push_cast; exact Finset.sum_congr rfl fun n _ ↦ hk n⟩
  have hdiff : heineRepairedA ω - heineRepairedB ω = theta3SeriesRV ω := by
    rw [hA_fin, hB_fin, hS_fin, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  exact ⟨ha_ev, hb_ev, hA_nat, hB_nat, hdiff⟩

/-- Independence of the repaired Heine random variables $X_A$ and $X_B$. -/
theorem indepFun_heineRepaired {c : ℝ} (hc : 0 < c) :
    IndepFun heineRepairedA heineRepairedB (theta3BernoulliMeasure c) := by
  have := isProbabilityMeasure_theta3BernoulliMeasure c
  have hseqs := (indepFun_theta3ZPlus_theta3ZMinus c).symm
  have hS_A : MeasurableSet {u : ℕ → ℝ | ∀ᶠ n in atTop, 1 / 2 + u n = 0} := by
    have heq : {u : ℕ → ℝ | ∀ᶠ n in atTop, 1 / 2 + u n = 0} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {u : ℕ → ℝ | 1 / 2 + u n = 0} := by
      ext u; simp [Filter.eventually_atTop]
    rw [heq]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ (measurableSet_singleton (0 : ℝ)).preimage
        (measurable_const.add (measurable_pi_apply n))
  have hS_B : MeasurableSet {v : ℕ → ℝ | ∀ᶠ n in atTop, 1 / 2 - v n = 0} := by
    have heq : {v : ℕ → ℝ | ∀ᶠ n in atTop, 1 / 2 - v n = 0} =
        ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {v : ℕ → ℝ | 1 / 2 - v n = 0} := by
      ext v; simp [Filter.eventually_atTop]
    rw [heq]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦ (measurableSet_singleton (0 : ℝ)).preimage
        (measurable_const.sub (measurable_pi_apply n))
  have hmZMinus : Measurable (fun (ω : ℕ → ℝ × ℝ) (n : ℕ) ↦ theta3ZMinus n ω) :=
    Measurable.of_eval fun n ↦ measurable_theta3ZMinus n
  have hmZPlus : Measurable (fun (ω : ℕ → ℝ × ℝ) (n : ℕ) ↦ theta3ZPlus n ω) :=
    Measurable.of_eval fun n ↦ measurable_theta3ZPlus n
  have hae_A : ∀ᵐ u ∂(theta3BernoulliMeasure c).map (fun ω n ↦ theta3ZMinus n ω),
      ∀ᶠ n in atTop, 1 / 2 + u n = 0 := by
    rw [ae_map_iff hmZMinus.aemeasurable hS_A]
    exact (heineRepaired_ae_props hc).mono fun _ h ↦ h.1
  have hae_B : ∀ᵐ v ∂(theta3BernoulliMeasure c).map (fun ω n ↦ theta3ZPlus n ω),
      ∀ᶠ n in atTop, 1 / 2 - v n = 0 := by
    rw [ae_map_iff hmZPlus.aemeasurable hS_B]
    exact (heineRepaired_ae_props hc).mono fun _ h ↦ h.2.1
  have hm_A := (aemeasurable_tsum_of_ae_eventually_zero
    (fun n ↦ measurable_const.add (measurable_pi_apply n)) hae_A).1
  have hm_B := (aemeasurable_tsum_of_ae_eventually_zero
    (fun n ↦ measurable_const.sub (measurable_pi_apply n)) hae_B).1
  exact hseqs.comp₀ hmZMinus.aemeasurable hmZPlus.aemeasurable hm_A hm_B

private lemma qPochhammerInf_neg_mul_eq_tprod_odd {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    TauCeti.qPochhammerInf (-w * q) (q ^ 2) = ∏' n : ℕ, (1 + w * q ^ (2 * n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hm1 : Multipliable fun n : ℕ ↦ 1 + w * q ^ (2 * (n + 1) + 1) := by
    refine Complex.multipliable_one_add_of_summable (Summable.of_norm ?_)
    exact ((summable_geometric_of_lt_one (norm_nonneg _) hq2).mul_left
      (‖w‖ * ‖q‖ ^ 3)).congr fun n ↦ by simp [norm_pow, pow_add, pow_mul]; ring
  rw [TauCeti.qPochhammerInf_def]
  conv_rhs =>
    rw [(HasProd.zero_mul (f := fun n : ℕ ↦ 1 + w * q ^ (2 * n + 1)) hm1.hasProd).tprod_eq]
  congr 1
  · ring
  · refine tprod_congr fun n ↦ ?_
    rw [← pow_mul]; ring

private lemma heine_term_charFun_eq {c : ℝ} (_hc : 0 < c) (t : ℝ) (n : ℕ) :
    (bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c) : ℂ) +
        ((1 - bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ)) =
      (1 + Complex.exp (Complex.I * (t : ℂ)) * (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1)) /
        (1 + (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1)) := by
  set a : ℝ := ((n : ℝ) + 1 / 2) * Real.pi * c
  have hpow : (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1) = Complex.exp (-2 * (a : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
    congr 1; dsimp only [a]; push_cast; ring
  have hsub := one_sub_bernoulliBiasProb a
  rw [hsub, bernoulliBiasProb_apply, hpow]
  push_cast [Complex.ofReal_exp, Complex.ofReal_cosh]
  have h2cosh : 2 * Complex.cosh (a : ℂ) = Complex.exp (a : ℂ) + Complex.exp (-(a : ℂ)) := by
    rw [Complex.cosh]; ring
  have he1 : Complex.exp (a : ℂ) * Complex.exp (-(a : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have he2 : Complex.exp (-(a : ℂ)) * Complex.exp (-(a : ℂ)) = Complex.exp (-2 * (a : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hnum : (Complex.exp (a : ℂ) + Complex.exp (-(a : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) *
      Complex.exp (-(a : ℂ)) =
      1 + Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-2 * (a : ℂ)) := by
    linear_combination he1 + Complex.exp (Complex.I * (t : ℂ)) * he2
  have hden_eq : (2 * Complex.cosh (a : ℂ)) * Complex.exp (-(a : ℂ)) =
      1 + Complex.exp (-2 * (a : ℂ)) := by
    rw [h2cosh]; linear_combination he1 + he2
  rw [div_mul_eq_mul_div, ← add_div, ← mul_div_mul_right _ _ (Complex.exp_ne_zero (-(a : ℂ))),
    hnum, hden_eq]

private lemma hasLaw_heine_of_charFun {c : ℝ} (hc : 0 < c) {X : (ℕ → ℝ × ℝ) → ℝ}
    (hX_meas : AEMeasurable X (theta3BernoulliMeasure c))
    (hX_cf : ∀ t : ℝ, charFun ((theta3BernoulliMeasure c).map X) t =
      ∏' n : ℕ,
        (1 + Complex.exp (Complex.I * (t : ℂ)) * (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1)) /
          (1 + (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1))) :
    HasLaw X ((heineMeasure (Real.exp (-Real.pi * c))).map (Nat.cast : ℕ → ℝ))
      (theta3BernoulliMeasure c) := by
  have := isProbabilityMeasure_theta3BernoulliMeasure c
  have hq0 : 0 ≤ Real.exp (-Real.pi * c) := (Real.exp_pos _).le
  have hq1 : Real.exp (-Real.pi * c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have := isProbabilityMeasure_heineMeasure hq0 hq1
  have : IsProbabilityMeasure
      ((heineMeasure (Real.exp (-Real.pi * c))).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine ⟨hX_meas, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [hX_cf t, charFun_heineMeasure_map_natCast hq0 hq1 t]
  set q : ℂ := (Real.exp (-Real.pi * c) : ℂ)
  have hq : ‖q‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hq0]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hm_num : Multipliable fun n : ℕ ↦ 1 + Complex.exp (Complex.I * (t : ℂ)) * q ^ (2 * n + 1) :=
    Complex.multipliable_one_add_of_summable (Summable.of_norm
      (((summable_geometric_of_lt_one (norm_nonneg _) hq2).mul_left
        (‖Complex.exp (Complex.I * (t : ℂ))‖ * ‖q‖)).congr fun n ↦ by
        simp [norm_pow, pow_succ, pow_mul]; ring))
  have hm_den : Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) :=
    TauCeti.multipliable_one_add_pow_odd hq
  have hq1_prod : TauCeti.qPochhammerInf (-q) (q ^ 2) = ∏' n : ℕ, (1 + q ^ (2 * n + 1)) := by
    simpa [one_mul, neg_one_mul] using qPochhammerInf_neg_mul_eq_tprod_odd hq 1
  have hden_ne : (∏' n : ℕ, (1 + q ^ (2 * n + 1))) ≠ 0 := by
    rw [← hq1_prod]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa [q] using hq)
  rw [hm_num.tprod_div₀ hm_den hden_ne, ← qPochhammerInf_neg_mul_eq_tprod_odd hq _, ← hq1_prod]

/-- The repaired Heine component $X_A = \sum_{n \ge 1} (\frac12 + Z_n^-)$ follows the Heine
distribution with parameter $q = e^{-\pi c}$. -/
theorem hasLaw_heineRepairedA {c : ℝ} (hc : 0 < c) :
    HasLaw heineRepairedA ((heineMeasure (Real.exp (-Real.pi * c))).map (Nat.cast : ℕ → ℝ))
      (theta3BernoulliMeasure c) := by
  have := isProbabilityMeasure_theta3BernoulliMeasure c
  have hae0 : ∀ᵐ ω ∂theta3BernoulliMeasure c, ∀ᶠ n in atTop, 1 / 2 + theta3ZMinus n ω = 0 :=
    (heineRepaired_ae_props hc).mono fun _ h ↦ h.1
  have hmA := (aemeasurable_tsum_of_ae_eventually_zero
    (X := fun n ω ↦ 1 / 2 + theta3ZMinus n ω) (fun _ ↦ by fun_prop) hae0).1
  refine hasLaw_heine_of_charFun hc hmA fun t ↦ ?_
  have hindep : iIndepFun (fun n ω ↦ 1 / 2 + theta3ZMinus n ω) (theta3BernoulliMeasure c) := by
    rw [theta3BernoulliMeasure_apply, bernoulliPairMeasure_apply]
    exact iIndepFun_infinitePi (X := fun _ (p : ℝ × ℝ) ↦ 1 / 2 + p.2) (fun _ ↦ by fun_prop)
  have hterm : ∀ n : ℕ,
      charFun ((theta3BernoulliMeasure c).map (fun ω ↦ 1 / 2 + theta3ZMinus n ω)) t =
        (1 + Complex.exp (Complex.I * (t : ℂ)) * (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1)) /
          (1 + (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1)) := fun n ↦ by
    have hlaw := hasLaw_snd_bernoulliPairMeasure
      (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) n
    rw [← theta3BernoulliMeasure_apply] at hlaw
    have hp0 := sub_nonneg.mpr (bernoulliBiasProb_lt_one (((n : ℝ) + 1 / 2) * Real.pi * c)).le
    have hp1 := sub_le_self 1 (bernoulliBiasProb_pos (((n : ℝ) + 1 / 2) * Real.pi * c)).le
    have hcomp : (theta3BernoulliMeasure c).map (fun ω ↦ 1 / 2 + theta3ZMinus n ω) =
        (bernoulliHalfMeasure (1 - bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c))).map
          (fun x : ℝ ↦ 1 / 2 + x) := by
      rw [← hlaw.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hcomp, charFun_map_const_add, charFun_bernoulliHalfMeasure hp0 hp1 t]
    rw [sub_sub_cancel, ← heine_term_charFun_eq hc t n]
    simp only [RCLike.inner_apply, conj_trivial]
    have he1 : Complex.exp (Complex.I * (t : ℂ) / 2) *
        Complex.exp (((t * (1 / 2) : ℝ) : ℂ) * Complex.I) = Complex.exp (Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (-Complex.I * (t : ℂ) / 2) *
        Complex.exp (((t * (1 / 2) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (t : ℂ) / 2 + ((t * (1 / 2) : ℝ) : ℂ) * Complex.I = 0
        by push_cast; ring, Complex.exp_zero]
    rw [add_mul]
    conv_lhs =>
      rw [mul_assoc, he1,
        show ((bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) / 2) *
            Complex.exp (((t * (1 / 2) : ℝ) : ℂ) * Complex.I) =
          ((bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (t : ℂ) / 2) *
              Complex.exp (((t * (1 / 2) : ℝ) : ℂ) * Complex.I)) by ring,
        he2, mul_one, add_comm]
  have hq : ‖(Real.exp (-Real.pi * c) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq2 : ‖(Real.exp (-Real.pi * c) : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hm_num : Multipliable fun n : ℕ ↦
      1 + Complex.exp (Complex.I * (t : ℂ)) * (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1) :=
    Complex.multipliable_one_add_of_summable (Summable.of_norm
      (((summable_geometric_of_lt_one (norm_nonneg _) hq2).mul_left
        (‖Complex.exp (Complex.I * (t : ℂ))‖ * ‖(Real.exp (-Real.pi * c) : ℂ)‖)).congr
        fun n ↦ by simp [norm_pow, pow_succ, pow_mul]; ring))
  have hm_den := TauCeti.multipliable_one_add_pow_odd hq
  have hq1_prod : TauCeti.qPochhammerInf (-(Real.exp (-Real.pi * c) : ℂ))
      ((Real.exp (-Real.pi * c) : ℂ) ^ 2) =
      ∏' n : ℕ, (1 + (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1)) := by
    simpa [one_mul, neg_one_mul] using qPochhammerInf_neg_mul_eq_tprod_odd hq 1
  have hden_ne : (∏' n : ℕ, (1 + (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1))) ≠ 0 := by
    rw [← hq1_prod]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa only [norm_neg] using hq)
  have hmult := hm_num.div₀ hm_den hden_ne
  exact charFun_map_tsum_of_iIndepFun (fun _ ↦ by fun_prop) hindep hae0 t
    (hmult.hasProd.congr_fun hterm)

/-- The repaired Heine component $X_B = \sum_{n \ge 1} (\frac12 - Z_n^+)$ follows the Heine
distribution with parameter $q = e^{-\pi c}$. -/
theorem hasLaw_heineRepairedB {c : ℝ} (hc : 0 < c) :
    HasLaw heineRepairedB ((heineMeasure (Real.exp (-Real.pi * c))).map (Nat.cast : ℕ → ℝ))
      (theta3BernoulliMeasure c) := by
  have := isProbabilityMeasure_theta3BernoulliMeasure c
  have hae0 : ∀ᵐ ω ∂theta3BernoulliMeasure c, ∀ᶠ n in atTop, 1 / 2 - theta3ZPlus n ω = 0 :=
    (heineRepaired_ae_props hc).mono fun _ h ↦ h.2.1
  have hmB := (aemeasurable_tsum_of_ae_eventually_zero
    (X := fun n ω ↦ 1 / 2 - theta3ZPlus n ω) (fun _ ↦ by fun_prop) hae0).1
  refine hasLaw_heine_of_charFun hc hmB fun t ↦ ?_
  have hindep : iIndepFun (fun n ω ↦ 1 / 2 - theta3ZPlus n ω) (theta3BernoulliMeasure c) := by
    rw [theta3BernoulliMeasure_apply, bernoulliPairMeasure_apply]
    exact iIndepFun_infinitePi (X := fun _ (p : ℝ × ℝ) ↦ 1 / 2 - p.1) (fun _ ↦ by fun_prop)
  have hterm : ∀ n : ℕ,
      charFun ((theta3BernoulliMeasure c).map (fun ω ↦ 1 / 2 - theta3ZPlus n ω)) t =
        (1 + Complex.exp (Complex.I * (t : ℂ)) * (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1)) /
          (1 + (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1)) := fun n ↦ by
    have hlaw := hasLaw_fst_bernoulliPairMeasure
      (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Real.pi * c) n
    rw [← theta3BernoulliMeasure_apply] at hlaw
    have hp0 := (bernoulliBiasProb_pos (((n : ℝ) + 1 / 2) * Real.pi * c)).le
    have hp1 := (bernoulliBiasProb_lt_one (((n : ℝ) + 1 / 2) * Real.pi * c)).le
    have hcomp : (theta3BernoulliMeasure c).map (fun ω ↦ 1 / 2 - theta3ZPlus n ω) =
        ((bernoulliHalfMeasure (bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c))).map
          Neg.neg).map (fun x : ℝ ↦ 1 / 2 + x) := by
      rw [← hlaw.map_eq, Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
    rw [hcomp, charFun_map_const_add, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    have hneg : (∫ x : ℝ, Complex.exp ((t : ℂ) * ((-x : ℝ) : ℂ) * Complex.I) ∂
        bernoulliHalfMeasure (bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c))) =
        charFun (bernoulliHalfMeasure (bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c)))
          (-t) := by
      rw [charFun_apply_real]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      congr 1; push_cast; ring
    rw [hneg, charFun_bernoulliHalfMeasure hp0 hp1 (-t), ← heine_term_charFun_eq hc t n]
    simp only [RCLike.inner_apply, conj_trivial]
    have he1 : Complex.exp (Complex.I * ((-t : ℝ) : ℂ) / 2) *
        Complex.exp (((t * (1 / 2) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add,
        show Complex.I * ((-t : ℝ) : ℂ) / 2 + ((t * (1 / 2) : ℝ) : ℂ) * Complex.I = 0
          by push_cast; ring,
        Complex.exp_zero]
    have he2 : Complex.exp (-Complex.I * ((-t : ℝ) : ℂ) / 2) *
        Complex.exp (((t * (1 / 2) : ℝ) : ℂ) * Complex.I) = Complex.exp (Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [add_mul]
    conv_lhs =>
      rw [mul_assoc, he1, mul_one,
        show (((1 - bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((-t : ℝ) : ℂ) / 2) *
            Complex.exp (((t * (1 / 2) : ℝ) : ℂ) * Complex.I)) =
          ((1 - bernoulliBiasProb (((n : ℝ) + 1 / 2) * Real.pi * c) : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * ((-t : ℝ) : ℂ) / 2) *
              Complex.exp (((t * (1 / 2) : ℝ) : ℂ) * Complex.I)) by ring,
        he2]
  have hq : ‖(Real.exp (-Real.pi * c) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq2 : ‖(Real.exp (-Real.pi * c) : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hm_num : Multipliable fun n : ℕ ↦
      1 + Complex.exp (Complex.I * (t : ℂ)) * (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1) :=
    Complex.multipliable_one_add_of_summable (Summable.of_norm
      (((summable_geometric_of_lt_one (norm_nonneg _) hq2).mul_left
        (‖Complex.exp (Complex.I * (t : ℂ))‖ * ‖(Real.exp (-Real.pi * c) : ℂ)‖)).congr
        fun n ↦ by simp [norm_pow, pow_succ, pow_mul]; ring))
  have hm_den := TauCeti.multipliable_one_add_pow_odd hq
  have hq1_prod : TauCeti.qPochhammerInf (-(Real.exp (-Real.pi * c) : ℂ))
      ((Real.exp (-Real.pi * c) : ℂ) ^ 2) =
      ∏' n : ℕ, (1 + (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1)) := by
    simpa [one_mul, neg_one_mul] using qPochhammerInf_neg_mul_eq_tprod_odd hq 1
  have hden_ne : (∏' n : ℕ, (1 + (Real.exp (-Real.pi * c) : ℂ) ^ (2 * n + 1))) ≠ 0 := by
    rw [← hq1_prod]
    exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa only [norm_neg] using hq)
  have hmult := hm_num.div₀ hm_den hden_ne
  exact charFun_map_tsum_of_iIndepFun (fun _ ↦ by fun_prop) hindep hae0 t
    (hmult.hasProd.congr_fun hterm)

/-- Shifted Kemp Heine difference decomposition: for every $c > 0$, `heineRepairedA` and
`heineRepairedB` are independent, each has the Heine distribution with parameter $q = e^{-\pi c}$,
their difference equals `theta3SeriesRV` almost surely, and hence $X_A - X_B$ follows
`discreteGaussianTheta3Measure c`. -/
theorem kemp_heine_decomposition {c : ℝ} (hc : 0 < c) :
    IndepFun heineRepairedA heineRepairedB (theta3BernoulliMeasure c) ∧
      HasLaw heineRepairedA ((heineMeasure (Real.exp (-Real.pi * c))).map (Nat.cast : ℕ → ℝ))
        (theta3BernoulliMeasure c) ∧
      HasLaw heineRepairedB ((heineMeasure (Real.exp (-Real.pi * c))).map (Nat.cast : ℕ → ℝ))
        (theta3BernoulliMeasure c) ∧
      (∀ᵐ ω ∂theta3BernoulliMeasure c, heineRepairedA ω - heineRepairedB ω = theta3SeriesRV ω) ∧
      HasLaw (fun ω ↦ heineRepairedA ω - heineRepairedB ω)
        ((discreteGaussianTheta3Measure c).map (Int.cast : ℤ → ℝ)) (theta3BernoulliMeasure c) := by
  have hae : ∀ᵐ ω ∂theta3BernoulliMeasure c,
      heineRepairedA ω - heineRepairedB ω = theta3SeriesRV ω :=
    (heineRepaired_ae_props hc).mono fun _ h ↦ h.2.2.2.2
  exact ⟨indepFun_heineRepaired hc, hasLaw_heineRepairedA hc, hasLaw_heineRepairedB hc, hae,
    (hasLaw_theta3SeriesRV hc).congr hae⟩

end Papers.arxiv_2303_05942

end
end
