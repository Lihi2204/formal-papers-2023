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

public import Papers.arxiv_2303_05942.DiscreteGaussianConvolution

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen

/-!
# Bernoulli-Mixture Convolution and Stability Laws for Discrete Gaussian $\theta_3$ Distributions

Formalization of Section 7.5 (`main.tex:1569-1715`) of Salminen and Vignat (`arXiv:2303.05942v1`):

1. **Mixture weight $p_c$ and descending Landen modulus audit** (`theta3MixtureWeight`,
   `one_sub_theta3MixtureWeight`, `theta3MixtureWeight_ellipticRatio`,
   `repaired_pc_landen_modulus`, `erratum_pc_landen_modulus_counterexample`):
   $$p_c = \frac{\theta_3(0, e^{-2\pi c})^2}{\theta_3(0, e^{-\pi c})^2}
   = \frac{1 + \sqrt{1 - k^2}}{2} = \frac{1}{1 + k(q^2)},$$
   $$1 - p_c = \frac{\theta_2(0, e^{-2\pi c})^2}{\theta_3(0, e^{-\pi c})^2}
   = \frac{1 - \sqrt{1 - k^2}}{2} = \frac{k(q^2)}{1 + k(q^2)},$$
   refuting the printed rightmost expressions $1 - k(q^2)$ and $k(q^2)$ (`main.tex:1651, 1656`)
   for every $k \in (0, 1)$.
2. **Linear-combination mixture theorem (`eq:theta3conv`)** (`theta3_linear_conv_measure_eq`,
   `identDistrib_theta3_linear_conv`, `theta3LinearMixtureSpace_witness`): for any $c > 0$ and any
   $a, b \in \mathbb{R}$, $a X_{\theta_3(c)} + b X'_{\theta_3(c)} \stackrel{(d)}{=} \pi_c Z_3 +
   (1 - \pi_c) Z_2$, deduced via Lawden's product identity `theta3_mul_theta3_eq_lawden`.
3. **Sum corollary ($a = b = 1$)** (`theta3_sum_conv_measure_eq`, `hasLaw_add_theta3_eq_mixture`):
   $X_{\theta_3(c)} + X'_{\theta_3(c)}$ equals $2 X_{\theta_3(2c)}$ with probability $p_c$ and
   $2 X_{\theta_2(2c)} + 1$ with probability $1 - p_c$.
-/

public section

noncomputable section

open Complex Real Filter Topology MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal

namespace Papers.arxiv_2303_05942

/-! ### 1. Mixture Weight `p_c` and Descending Landen Modulus Audit -/

/-- Bernoulli mixture weight $p_c = \frac{\theta_3(0, e^{-2\pi c})^2}{\theta_3(0, e^{-\pi c})^2}$
governing the sum and linear combinations of two independent $\theta_3(c)$ random variables. -/
def theta3MixtureWeight (c : ℝ) : ℝ := theta3Real (2 * c) ^ 2 / theta3Real c ^ 2

/-- Definitional unfolding of `theta3MixtureWeight`. -/
theorem theta3MixtureWeight_def :
    theta3MixtureWeight = fun c : ℝ ↦ theta3Real (2 * c) ^ 2 / theta3Real c ^ 2 := by rfl

/-- Pointwise evaluation of `theta3MixtureWeight`. -/
@[simp] theorem theta3MixtureWeight_apply (c : ℝ) :
    theta3MixtureWeight c = theta3Real (2 * c) ^ 2 / theta3Real c ^ 2 := by rfl

/-- Complement identity $1 - p_c = \frac{\theta_2(0, e^{-2\pi c})^2}{\theta_3(0, e^{-\pi c})^2}$
and strict bounds $0 < p_c < 1$ for every $c > 0$. -/
theorem one_sub_theta3MixtureWeight {c : ℝ} (hc : 0 < c) :
    1 - theta3MixtureWeight c = theta2Real (2 * c) ^ 2 / theta3Real c ^ 2 ∧
      0 < theta3MixtureWeight c ∧ theta3MixtureWeight c < 1 := by
  have h2c : 0 < 2 * c := by positivity
  have h3c : 0 < theta3Real c := theta3Real_pos hc
  have h3_2c : 0 < theta3Real (2 * c) := theta3Real_pos h2c
  have h2_2c : 0 < theta2Real (2 * c) := theta2Real_pos h2c
  have hsum : theta3Real (2 * c) ^ 2 + theta2Real (2 * c) ^ 2 = theta3Real c ^ 2 := by
    have h := Real.jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two (one_div_pos.mpr h2c)
    rw [← theta3Real_apply, ← theta4Real_apply, show 2 * (1 / (2 * c)) = 1 / c by ring,
      ← theta3Real_apply, ← theta3_zero_modular_real h2c, ← theta2_zero_modular_real h2c,
      ← theta3_zero_modular_real hc, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h2c.le,
      Real.sq_sqrt hc.le] at h
    exact mul_left_cancel₀ hc.ne' (by linarith)
  have hcomp : 1 - theta3MixtureWeight c = theta2Real (2 * c) ^ 2 / theta3Real c ^ 2 := by
    rw [theta3MixtureWeight_apply]
    field_simp [h3c.ne']
    linarith
  have hpos : 0 < theta3MixtureWeight c := by
    rw [theta3MixtureWeight_apply]; positivity
  have hlt1 : theta3MixtureWeight c < 1 := by
    have hc_pos : 0 < 1 - theta3MixtureWeight c := by rw [hcomp]; positivity
    linarith
  exact ⟨hcomp, hpos, hlt1⟩

/-- Elliptic-modulus closed forms of $p_c$ and $1 - p_c$ for $k \in (0, 1)$ and
$c = \mathrm{ellipticRatio}(k)$:
$$p_c = \frac{1 + \sqrt{1 - k^2}}{2} \qquad\text{and}\qquad
1 - p_c = \frac{1 - \sqrt{1 - k^2}}{2}.$$ -/
theorem theta3MixtureWeight_ellipticRatio {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    theta3MixtureWeight (ellipticRatio k) = (1 + Real.sqrt (1 - k ^ 2)) / 2 ∧
      1 - theta3MixtureWeight (ellipticRatio k) = (1 - Real.sqrt (1 - k ^ 2)) / 2 := by
  set k' : ℝ := Real.sqrt (1 - k ^ 2)
  have hk'0 : 0 < k' := Real.sqrt_pos.mpr (by nlinarith)
  rcases ellipticRatio_descending_landen hk0 hk1 with ⟨⟨hk1_pos, hk1_lt⟩, hrat_2⟩
  set k₁ : ℝ := (1 - k') / (1 + k')
  have hK : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  have hK1 : 0 < TauCeti.Real.legendreK k₁ := TauCeti.Real.legendreK_pos (by nlinarith)
  have hK_rel : TauCeti.Real.legendreK k = (1 + k₁) * TauCeti.Real.legendreK k₁ :=
    TauCeti.Real.legendreK_eq_one_add_mul_legendreK (by nlinarith)
  have hpc : theta3MixtureWeight (ellipticRatio k) = (1 + k') / 2 := by
    rw [theta3MixtureWeight_apply, ← hrat_2, theta3Real_ellipticRatio hk1_pos hk1_lt,
      theta3Real_ellipticRatio hk0 hk1, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), hK_rel]
    set K₁ : ℝ := TauCeti.Real.legendreK k₁
    have hK1_ne : K₁ ≠ 0 := hK1.ne'
    dsimp only [k₁]
    field_simp [Real.pi_ne_zero, hK1_ne, (by linarith : (1 + k') ≠ 0)]
    ring
  exact ⟨hpc, by linarith⟩

/-- Repaired descending Landen modulus formulas for $p_c$ and $1 - p_c$: with
$k_1 = k(q^2) = \mathrm{ellipticModulusOfLattice}(2 \cdot \mathrm{ellipticRatio}(k))$ for
$k \in (0, 1)$,
$$p_c = \frac{1}{1 + k_1} \qquad\text{and}\qquad 1 - p_c = \frac{k_1}{1 + k_1}.$$ -/
theorem repaired_pc_landen_modulus {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k₁ : ℝ := ellipticModulusOfLattice (2 * ellipticRatio k)
    theta3MixtureWeight (ellipticRatio k) = 1 / (1 + k₁) ∧
      1 - theta3MixtureWeight (ellipticRatio k) = k₁ / (1 + k₁) := by
  intro k₁
  have hk'0 : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hk1_eq : k₁ = (1 - Real.sqrt (1 - k ^ 2)) / (1 + Real.sqrt (1 - k ^ 2)) :=
    ellipticModulusOfLattice_two_mul hk0 hk1
  rcases theta3MixtureWeight_ellipticRatio hk0 hk1 with ⟨hpc, h1mpc⟩
  refine ⟨?_, ?_⟩
  · rw [hpc, hk1_eq]; field_simp [(by linarith : (1 + Real.sqrt (1 - k ^ 2)) ≠ 0)]; ring
  · rw [h1mpc, hk1_eq]; field_simp [(by linarith : (1 + Real.sqrt (1 - k ^ 2)) ≠ 0)]; ring

/-- Universal counterexample on $(0, 1)$ refuting the rightmost equalities $p_c = 1 - k(q^2)$ and
$1 - p_c = k(q^2)$: for every $k \in (0, 1)$ and
$k_1 = k(q^2) = \mathrm{ellipticModulusOfLattice}(2 \cdot \mathrm{ellipticRatio}(k))$,
$$p_c > 1 - k_1 \quad (p_c \ne 1 - k_1) \qquad\text{and}\qquad
1 - p_c < k_1 \quad (1 - p_c \ne k_1).$$ -/
theorem erratum_pc_landen_modulus_counterexample {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k₁ : ℝ := ellipticModulusOfLattice (2 * ellipticRatio k)
    1 - k₁ < theta3MixtureWeight (ellipticRatio k) ∧
      theta3MixtureWeight (ellipticRatio k) ≠ 1 - k₁ ∧
      1 - theta3MixtureWeight (ellipticRatio k) < k₁ ∧
      1 - theta3MixtureWeight (ellipticRatio k) ≠ k₁ := by
  intro k₁
  have hk1_mem : k₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ellipticModulusOfLattice_mem_Ioo (mul_pos two_pos (ellipticRatio_pos hk0 hk1))
  rcases hk1_mem with ⟨hk1_0, hk1_1⟩
  rcases repaired_pc_landen_modulus hk0 hk1 with ⟨hpc, h1mpc⟩
  change theta3MixtureWeight (ellipticRatio k) = 1 / (1 + k₁) at hpc
  change 1 - theta3MixtureWeight (ellipticRatio k) = k₁ / (1 + k₁) at h1mpc
  have hgt : 1 - k₁ < 1 / (1 + k₁) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [sq_pos_of_pos hk1_0]
  have hlt : k₁ / (1 + k₁) < k₁ :=
    div_lt_self hk1_0 (by linarith)
  rw [h1mpc, hpc]
  exact ⟨hgt, hgt.ne', hlt, hlt.ne⟩

/-! ### 2. Linear-Combination Mixture Theorem (`eq:theta3conv`) and Sum Corollary -/

/-- $\{0, 1\}$-valued Bernoulli probability measure with weight $p$ at $1$ and $1 - p$ at $0$. -/
def bernoulliZeroOneMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (1 : ℝ) + ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)

/-- Definitional unfolding of `bernoulliZeroOneMeasure`. -/
theorem bernoulliZeroOneMeasure_def : bernoulliZeroOneMeasure = fun p : ℝ ↦
    ENNReal.ofReal p • Measure.dirac (1 : ℝ) + ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) := by
  rfl

/-- Pointwise evaluation of `bernoulliZeroOneMeasure`. -/
@[simp] theorem bernoulliZeroOneMeasure_apply (p : ℝ) : bernoulliZeroOneMeasure p =
    ENNReal.ofReal p • Measure.dirac (1 : ℝ) + ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) := by
  rfl

/-- For $p \in [0, 1]$, a convex combination `ENNReal.ofReal p • μ₁ + ENNReal.ofReal (1 - p) • μ₂`
of two probability measures is a probability measure. -/
theorem isProbabilityMeasure_convex_add {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (ENNReal.ofReal p • μ₁ + ENNReal.ofReal (1 - p) • μ₂) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
    add_sub_cancel, ENNReal.ofReal_one]

/-- For $p \in [0, 1]$, `bernoulliZeroOneMeasure p` is a probability measure on $\mathbb{R}$ with
point masses $p$ at $1$ and $1 - p$ at $0$. -/
theorem bernoulliZeroOneMeasure_probs {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliZeroOneMeasure p) ∧
      (bernoulliZeroOneMeasure p).real {1} = p ∧
      (bernoulliZeroOneMeasure p).real {0} = 1 - p := by
  refine ⟨isProbabilityMeasure_convex_add hp0 hp1, ?_, ?_⟩
  · have hne : (0 : ℝ) ∉ ({1} : Set ℝ) := by norm_num
    rw [measureReal_def, bernoulliZeroOneMeasure_apply, add_apply, smul_apply,
      smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem hne, Pi.one_apply,
      smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hp0]
  · have hne : (1 : ℝ) ∉ ({0} : Set ℝ) := by norm_num
    rw [measureReal_def, bernoulliZeroOneMeasure_apply, add_apply, smul_apply,
      smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem hne, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply,
      smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma charFun_convex_add {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    charFun (ENNReal.ofReal p • μ₁ + ENNReal.ofReal (1 - p) • μ₂) t =
      (p : ℂ) * charFun μ₁ t + ((1 - p : ℝ) : ℂ) * charFun μ₂ t := by
  let f : ℝ → ℂ := fun x ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hf_bdd : ∀ ν : Measure ℝ, [IsProbabilityMeasure ν] → Integrable f ν := fun ν _ ↦
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      dsimp only [f]
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have hf1 := (hf_bdd μ₁).smul_measure (c := ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hf2 := (hf_bdd μ₂).smul_measure (c := ENNReal.ofReal (1 - p)) ENNReal.ofReal_ne_top
  rw [charFun_apply_real]
  change ∫ x : ℝ, f x ∂(ENNReal.ofReal p • μ₁ + ENNReal.ofReal (1 - p) • μ₂) = _
  rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    Complex.real_smul, Complex.real_smul, ← charFun_apply_real, ← charFun_apply_real]

private lemma charFun_map_mul_left (μ : Measure ℝ) (r t : ℝ) :
    charFun (μ.map (fun x : ℝ ↦ r * x)) t = charFun μ (r * t) := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply_real]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; congr 1; push_cast; ring

private lemma charFun_map_add_const (μ : Measure ℝ) (r t : ℝ) :
    charFun (μ.map (fun x : ℝ ↦ r + x)) t =
      Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) * charFun μ t := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply_real,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Measure-level linear-combination convolution theorem (`eq:theta3conv`) for two independent
$\theta_3(c)$ random variables ($c > 0$, arbitrary $a, b \in \mathbb{R}$): the pushforward of
`(discreteGaussianTheta3Measure c).prod (discreteGaussianTheta3Measure c)` under
$(m, n) \mapsto a m + b n$ equals the convex combination with weights $p_c$ and $1 - p_c$ of the
laws of $Z_3 = a(X_3 + X_3') + b(X_3 - X_3')$ ($X_3, X_3' \sim \theta_3(2c)$ independent) and
$Z_2 = a(X_2 + X_2' + 1) + b(X_2 - X_2')$ ($X_2, X_2' \sim \theta_2(2c)$ independent). -/
theorem theta3_linear_conv_measure_eq {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    ((discreteGaussianTheta3Measure c).prod (discreteGaussianTheta3Measure c)).map
        (fun p : ℤ × ℤ ↦ a * (p.1 : ℝ) + b * (p.2 : ℝ)) =
      ENNReal.ofReal (theta3MixtureWeight c) •
          (((discreteGaussianTheta3Measure (2 * c)).prod
            (discreteGaussianTheta3Measure (2 * c))).map
            (fun p : ℤ × ℤ ↦
              a * ((p.1 : ℝ) + (p.2 : ℝ)) + b * ((p.1 : ℝ) - (p.2 : ℝ)))) +
        ENNReal.ofReal (1 - theta3MixtureWeight c) •
          (((discreteGaussianTheta2Measure (2 * c)).prod
            (discreteGaussianTheta2Measure (2 * c))).map
            (fun p : ℤ × ℤ ↦
              a * ((p.1 : ℝ) + (p.2 : ℝ) + 1) + b * ((p.1 : ℝ) - (p.2 : ℝ)))) := by
  have h2c : 0 < 2 * c := by positivity
  rcases one_sub_theta3MixtureWeight hc with ⟨h1mpc, hpc_pos, hpc_lt1⟩
  have hP3 := isProbabilityMeasure_discreteGaussianTheta3Measure hc
  have hP3_2 := isProbabilityMeasure_discreteGaussianTheta3Measure h2c
  have hP2_2 := isProbabilityMeasure_discreteGaussianTheta2Measure h2c
  let μL : Measure ℝ :=
    ((discreteGaussianTheta3Measure c).prod (discreteGaussianTheta3Measure c)).map
      (fun p : ℤ × ℤ ↦ a * (p.1 : ℝ) + b * (p.2 : ℝ))
  let μZ3 : Measure ℝ :=
    ((discreteGaussianTheta3Measure (2 * c)).prod (discreteGaussianTheta3Measure (2 * c))).map
      (fun p : ℤ × ℤ ↦ a * ((p.1 : ℝ) + (p.2 : ℝ)) + b * ((p.1 : ℝ) - (p.2 : ℝ)))
  let μZ2 : Measure ℝ :=
    ((discreteGaussianTheta2Measure (2 * c)).prod (discreteGaussianTheta2Measure (2 * c))).map
      (fun p : ℤ × ℤ ↦ a * ((p.1 : ℝ) + (p.2 : ℝ) + 1) + b * ((p.1 : ℝ) - (p.2 : ℝ)))
  have hPL : IsProbabilityMeasure μL :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance
  have hPZ3 : IsProbabilityMeasure μZ3 :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance
  have hPZ2 : IsProbabilityMeasure μZ2 :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance
  have hPR : IsProbabilityMeasure
      (ENNReal.ofReal (theta3MixtureWeight c) • μZ3 +
        ENNReal.ofReal (1 - theta3MixtureWeight c) • μZ2) :=
    isProbabilityMeasure_convex_add hpc_pos.le hpc_lt1.le
  change μL = _
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_convex_add hpc_pos.le hpc_lt1.le t]
  have hprod_lin_cf : ∀ (ν : Measure ℤ) [IsProbabilityMeasure ν] (r₁ r₂ : ℝ),
      charFun ((ν.prod ν).map (fun p : ℤ × ℤ ↦ r₁ * (p.1 : ℝ) + r₂ * (p.2 : ℝ))) t =
        charFun (ν.map (Int.cast : ℤ → ℝ)) (r₁ * t) *
          charFun (ν.map (Int.cast : ℤ → ℝ)) (r₂ * t) := by
    intro ν _ r₁ r₂
    let νR : Measure ℝ := ν.map (Int.cast : ℤ → ℝ)
    have hPR_ν : IsProbabilityMeasure νR :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hPR_r1 : IsProbabilityMeasure (νR.map (fun x : ℝ ↦ r₁ * x)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hPR_r2 : IsProbabilityMeasure (νR.map (fun x : ℝ ↦ r₂ * x)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hmap_eq : (ν.prod ν).map (fun p : ℤ × ℤ ↦ r₁ * (p.1 : ℝ) + r₂ * (p.2 : ℝ)) =
        ((νR.map (fun x : ℝ ↦ r₁ * x)).prod (νR.map (fun x : ℝ ↦ r₂ * x))).map
          (fun q : ℝ × ℝ ↦ q.1 + q.2) := by
      have hp1 : ((ν.prod ν).map (Prod.map (fun x : ℤ ↦ r₁ * (x : ℝ))
            (fun x : ℤ ↦ r₂ * (x : ℝ)))) =
          (νR.map (fun x : ℝ ↦ r₁ * x)).prod (νR.map (fun x : ℝ ↦ r₂ * x)) := by
        rw [← Measure.map_prod_map ν ν Measurable.of_discrete Measurable.of_discrete]
        dsimp only [νR]
        rw [Measure.map_map (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      rw [← hp1, Measure.map_map (by fun_prop) Measurable.of_discrete]
      rfl
    rw [hmap_eq, charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_map_mul_left,
      charFun_map_mul_left]
  have hcf_L : charFun μL t =
      charFun ((discreteGaussianTheta3Measure c).map (Int.cast : ℤ → ℝ)) (a * t) *
        charFun ((discreteGaussianTheta3Measure c).map (Int.cast : ℤ → ℝ)) (b * t) :=
    hprod_lin_cf (discreteGaussianTheta3Measure c) a b
  have hcf_Z3 : charFun μZ3 t =
      charFun ((discreteGaussianTheta3Measure (2 * c)).map (Int.cast : ℤ → ℝ)) ((a + b) * t) *
        charFun ((discreteGaussianTheta3Measure (2 * c)).map (Int.cast : ℤ → ℝ)) ((a - b) * t) := by
    have hrew : μZ3 = ((discreteGaussianTheta3Measure (2 * c)).prod
        (discreteGaussianTheta3Measure (2 * c))).map
        (fun p : ℤ × ℤ ↦ (a + b) * (p.1 : ℝ) + (a - b) * (p.2 : ℝ)) :=
      Measure.map_congr (Eventually.of_forall fun p ↦ by ring)
    rw [hrew, hprod_lin_cf (discreteGaussianTheta3Measure (2 * c)) (a + b) (a - b)]
  have hcf_Z2 : charFun μZ2 t =
      Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) *
        (charFun ((discreteGaussianTheta2Measure (2 * c)).map (Int.cast : ℤ → ℝ)) ((a + b) * t) *
          charFun ((discreteGaussianTheta2Measure (2 * c)).map (Int.cast : ℤ → ℝ))
            ((a - b) * t)) := by
    have hrew : μZ2 = (((discreteGaussianTheta2Measure (2 * c)).prod
        (discreteGaussianTheta2Measure (2 * c))).map
        (fun p : ℤ × ℤ ↦ (a + b) * (p.1 : ℝ) + (a - b) * (p.2 : ℝ))).map
        (fun x : ℝ ↦ a + x) := by
      rw [Measure.map_map (by fun_prop) (Measurable.of_discrete)]
      exact Measure.map_congr (Eventually.of_forall fun p ↦ by
        dsimp only [Function.comp_apply]; ring)
    rw [hrew, charFun_map_add_const,
      hprod_lin_cf (discreteGaussianTheta2Measure (2 * c)) (a + b) (a - b)]
  rw [hcf_L, hcf_Z3, hcf_Z2,
    charFun_discreteGaussianTheta3Measure_eq_theta3 hc (a * t),
    charFun_discreteGaussianTheta3Measure_eq_theta3 hc (b * t),
    charFun_discreteGaussianTheta3Measure_eq_theta3 h2c ((a + b) * t),
    charFun_discreteGaussianTheta3Measure_eq_theta3 h2c ((a - b) * t),
    charFun_discreteGaussianTheta2Measure_eq_theta2 h2c ((a + b) * t),
    charFun_discreteGaussianTheta2Measure_eq_theta2 h2c ((a - b) * t)]
  set q : ℝ := Real.exp (-Real.pi * c)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq2 : (Real.exp (-Real.pi * (2 * c)) : ℂ) = (q : ℂ) ^ 2 := by
    dsimp only [q]
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hpc_c : (theta3MixtureWeight c : ℂ) =
      theta3 0 ((q : ℂ) ^ 2) ^ 2 / theta3 0 (q : ℂ) ^ 2 := by
    rw [theta3MixtureWeight_apply, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
      ofReal_theta3Real (2 * c), ofReal_theta3Real c, hq2]
  have h1mpc_c : ((1 - theta3MixtureWeight c : ℝ) : ℂ) =
      theta2 0 ((q : ℂ) ^ 2) ^ 2 / theta3 0 (q : ℂ) ^ 2 := by
    rw [h1mpc, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
      ofReal_theta2Real h2c, ofReal_theta3Real c, hq2]
  set x : ℂ := ((a * t : ℝ) : ℂ) / 2
  set y : ℂ := ((b * t : ℝ) : ℂ) / 2
  have hx : (Complex.I * ((a * t : ℝ) : ℂ)) / (2 * Complex.I) = x := by
    dsimp only [x]; field_simp [Complex.I_ne_zero]
  have hy : (Complex.I * ((b * t : ℝ) : ℂ)) / (2 * Complex.I) = y := by
    dsimp only [y]; field_simp [Complex.I_ne_zero]
  have hxpy : (Complex.I * (((a + b) * t : ℝ) : ℂ)) / (2 * Complex.I) = x + y := by
    dsimp only [x, y]; push_cast; field_simp [Complex.I_ne_zero]
  have hxmy : (Complex.I * (((a - b) * t : ℝ) : ℂ)) / (2 * Complex.I) = x - y := by
    dsimp only [x, y]; push_cast; field_simp [Complex.I_ne_zero]
  have hexp_cancel :
      Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) *
          (Complex.exp (-(Complex.I * (((a + b) * t : ℝ) : ℂ)) / 2) *
            Complex.exp (-(Complex.I * (((a - b) * t : ℝ) : ℂ)) / 2)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have h0 : Complex.I * (a : ℂ) * (t : ℂ) +
        (-(Complex.I * (((a + b) * t : ℝ) : ℂ)) / 2 +
          -(Complex.I * (((a - b) * t : ℝ) : ℂ)) / 2) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have ht3_ne : theta3 0 (q : ℂ) ≠ 0 := by
    dsimp only [q]; rw [← ofReal_theta3Real c]
    exact Complex.ofReal_ne_zero.mpr (theta3Real_pos hc).ne'
  have ht3_2_ne : theta3 0 ((q : ℂ) ^ 2) ≠ 0 := by
    rw [← hq2, ← ofReal_theta3Real (2 * c)]
    exact Complex.ofReal_ne_zero.mpr (theta3Real_pos h2c).ne'
  have ht2_2_ne : theta2 0 ((q : ℂ) ^ 2) ≠ 0 := by
    rw [← hq2, ← ofReal_theta2Real h2c]
    exact Complex.ofReal_ne_zero.mpr (theta2Real_pos h2c).ne'
  rw [hq2, hpc_c, h1mpc_c, hx, hy, hxpy, hxmy]
  have hlawden := theta3_mul_theta3_eq_lawden x y hq0 hq1
  have hprod2 :
      Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) *
          (Complex.exp (-(Complex.I * (((a + b) * t : ℝ) : ℂ)) / 2) *
              (theta2 (x + y) ((q : ℂ) ^ 2) / theta2 0 ((q : ℂ) ^ 2)) *
            (Complex.exp (-(Complex.I * (((a - b) * t : ℝ) : ℂ)) / 2) *
              (theta2 (x - y) ((q : ℂ) ^ 2) / theta2 0 ((q : ℂ) ^ 2)))) =
        (theta2 (x + y) ((q : ℂ) ^ 2) / theta2 0 ((q : ℂ) ^ 2)) *
          (theta2 (x - y) ((q : ℂ) ^ 2) / theta2 0 ((q : ℂ) ^ 2)) := by
    linear_combination
      (theta2 (x + y) ((q : ℂ) ^ 2) / theta2 0 ((q : ℂ) ^ 2)) *
        (theta2 (x - y) ((q : ℂ) ^ 2) / theta2 0 ((q : ℂ) ^ 2)) * hexp_cancel
  rw [hprod2]
  field_simp [ht3_ne, ht3_2_ne, ht2_2_ne]
  exact hlawden

private lemma map_bernoulli_selector_prod {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((bernoulliZeroOneMeasure p).prod μ).map
        (fun q : ℝ × (ℝ × ℝ) ↦ q.1 * q.2.1 + (1 - q.1) * q.2.2) =
      ENNReal.ofReal p • (μ.map Prod.fst) + ENNReal.ofReal (1 - p) • (μ.map Prod.snd) := by
  have hPB : IsProbabilityMeasure (bernoulliZeroOneMeasure p) :=
    (bernoulliZeroOneMeasure_probs hp0 hp1).1
  have hP1 : IsProbabilityMeasure (μ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hP2 : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hPL : IsProbabilityMeasure
      (((bernoulliZeroOneMeasure p).prod μ).map
        (fun q : ℝ × (ℝ × ℝ) ↦ q.1 * q.2.1 + (1 - q.1) * q.2.2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hPR : IsProbabilityMeasure
      (ENNReal.ofReal p • (μ.map Prod.fst) + ENNReal.ofReal (1 - p) • (μ.map Prod.snd)) :=
    isProbabilityMeasure_convex_add hp0 hp1
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_convex_add hp0 hp1 t, charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]
  let g : ℝ × (ℝ × ℝ) → ℂ := fun q ↦
    Complex.exp ((t : ℂ) * ((q.1 * q.2.1 + (1 - q.1) * q.2.2 : ℝ) : ℂ) * Complex.I)
  have hg_int : Integrable g ((bernoulliZeroOneMeasure p).prod μ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun q ↦ by
      dsimp only [g]
      rw [show (t : ℂ) * ((q.1 * q.2.1 + (1 - q.1) * q.2.2 : ℝ) : ℂ) * Complex.I =
        ((t * (q.1 * q.2.1 + (1 - q.1) * q.2.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  change ∫ q, g q ∂((bernoulliZeroOneMeasure p).prod μ) = _
  rw [integral_prod g hg_int]
  let H : ℝ → ℂ := fun r ↦ ∫ y : ℝ × ℝ, g (r, y) ∂μ
  change ∫ r : ℝ, H r ∂bernoulliZeroOneMeasure p = _
  rw [bernoulliZeroOneMeasure_apply,
    integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    Complex.real_smul, Complex.real_smul]
  have hH1 : H 1 = charFun (μ.map Prod.fst) t := by
    dsimp only [H, g]
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; congr 1; push_cast; ring)
  have hH0 : H 0 = charFun (μ.map Prod.snd) t := by
    dsimp only [H, g]
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; congr 1; push_cast; ring)
  rw [hH1, hH0]

private lemma indepFun_of_intCast_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₁ Y₂ : Ω → ℤ}
    (h : IndepFun (fun ω ↦ (Y₁ ω : ℝ)) (fun ω ↦ (Y₂ ω : ℝ)) P) :
    IndepFun Y₁ Y₂ P := by
  simpa only [Function.comp_def, Int.floor_intCast] using
    h.comp Int.measurable_floor Int.measurable_floor

/-- Random-variable formulation of the linear-combination mixture theorem (`eq:theta3conv`):
for any $c > 0$, any $a, b \in \mathbb{R}$, any independent $\theta_3(c)$ random variables
$X, X' : \Omega_1 \to \mathbb{Z}$ on $(\Omega_1, P_1)$, and any mutually independent family
$(X_2, X_2', X_3, X_3', \pi_c)$ on $(\Omega_2, P_2)$ with $X_2, X_2' \sim \theta_2(2c)$,
$X_3, X_3' \sim \theta_3(2c)$, and $\pi_c \sim \mathrm{bernoulliZeroOneMeasure}(p_c)$,
$$a X + b X' \stackrel{(d)}{=} \pi_c Z_3 + (1 - \pi_c) Z_2.$$ -/
theorem identDistrib_theta3_linear_conv {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {c : ℝ} (hc : 0 < c) (a b : ℝ)
    {X X' : Ω₁ → ℤ}
    (hX : HasLaw X (discreteGaussianTheta3Measure c) P₁)
    (hX' : HasLaw X' (discreteGaussianTheta3Measure c) P₁)
    (hind₁ : IndepFun X X' P₁)
    {X₂ X₂' X₃ X₃' : Ω₂ → ℤ} {π_c : Ω₂ → ℝ}
    (hX₂ : HasLaw X₂ (discreteGaussianTheta2Measure (2 * c)) P₂)
    (hX₂' : HasLaw X₂' (discreteGaussianTheta2Measure (2 * c)) P₂)
    (hX₃ : HasLaw X₃ (discreteGaussianTheta3Measure (2 * c)) P₂)
    (hX₃' : HasLaw X₃' (discreteGaussianTheta3Measure (2 * c)) P₂)
    (hπ : HasLaw π_c (bernoulliZeroOneMeasure (theta3MixtureWeight c)) P₂)
    (hind₂ : iIndepFun
      ![fun ω ↦ (X₂ ω : ℝ), fun ω ↦ (X₂' ω : ℝ),
        fun ω ↦ (X₃ ω : ℝ), fun ω ↦ (X₃' ω : ℝ), π_c] P₂) :
    IdentDistrib
      (fun ω ↦ a * (X ω : ℝ) + b * (X' ω : ℝ))
      (fun ω ↦
        π_c ω * (a * ((X₃ ω : ℝ) + (X₃' ω : ℝ)) + b * ((X₃ ω : ℝ) - (X₃' ω : ℝ))) +
          (1 - π_c ω) *
            (a * ((X₂ ω : ℝ) + (X₂' ω : ℝ) + 1) + b * ((X₂ ω : ℝ) - (X₂' ω : ℝ))))
      P₁ P₂ := by
  rcases one_sub_theta3MixtureWeight hc with ⟨_, hpc_pos, hpc_lt1⟩
  let v : Fin 5 → Ω₂ → ℝ :=
    ![fun ω ↦ (X₂ ω : ℝ), fun ω ↦ (X₂' ω : ℝ),
      fun ω ↦ (X₃ ω : ℝ), fun ω ↦ (X₃' ω : ℝ), π_c]
  have hm_cast : Measurable (Int.cast : ℤ → ℝ) := Measurable.of_discrete
  have hv_meas : ∀ i : Fin 5, AEMeasurable (v i) P₂ := fun i ↦ by
    fin_cases i
    · exact hm_cast.comp_aemeasurable hX₂.aemeasurable
    · exact hm_cast.comp_aemeasurable hX₂'.aemeasurable
    · exact hm_cast.comp_aemeasurable hX₃.aemeasurable
    · exact hm_cast.comp_aemeasurable hX₃'.aemeasurable
    · exact hπ.aemeasurable
  let Z₃ : Ω₂ → ℝ := fun ω ↦ a * ((X₃ ω : ℝ) + (X₃' ω : ℝ)) + b * ((X₃ ω : ℝ) - (X₃' ω : ℝ))
  let Z₂ : Ω₂ → ℝ :=
    fun ω ↦ a * ((X₂ ω : ℝ) + (X₂' ω : ℝ) + 1) + b * ((X₂ ω : ℝ) - (X₂' ω : ℝ))
  have hZ₃_am : AEMeasurable Z₃ P₂ := by
    have h1 : AEMeasurable (fun ω ↦ (X₃ ω : ℝ)) P₂ := hv_meas 2
    have h2 : AEMeasurable (fun ω ↦ (X₃' ω : ℝ)) P₂ := hv_meas 3
    exact ((h1.add h2).const_mul a).add ((h1.sub h2).const_mul b)
  have hZ₂_am : AEMeasurable Z₂ P₂ := by
    have h1 : AEMeasurable (fun ω ↦ (X₂ ω : ℝ)) P₂ := hv_meas 0
    have h2 : AEMeasurable (fun ω ↦ (X₂' ω : ℝ)) P₂ := hv_meas 1
    exact (((h1.add h2).add_const 1).const_mul a).add ((h1.sub h2).const_mul b)
  have hL_am : AEMeasurable (fun ω ↦ a * (X ω : ℝ) + b * (X' ω : ℝ)) P₁ :=
    ((hm_cast.comp_aemeasurable hX.aemeasurable).const_mul a).add
      ((hm_cast.comp_aemeasurable hX'.aemeasurable).const_mul b)
  have hR_am : AEMeasurable (fun ω ↦ π_c ω * Z₃ ω + (1 - π_c ω) * Z₂ ω) P₂ :=
    (hπ.aemeasurable.mul hZ₃_am).add ((hπ.aemeasurable.const_sub 1).mul hZ₂_am)
  refine ⟨hL_am, hR_am, ?_⟩
  have hmap_L : P₁.map (fun ω ↦ a * (X ω : ℝ) + b * (X' ω : ℝ)) =
      ((discreteGaussianTheta3Measure c).prod (discreteGaussianTheta3Measure c)).map
        (fun p : ℤ × ℤ ↦ a * (p.1 : ℝ) + b * (p.2 : ℝ)) := by
    have hprod := hind₁.map_prod_eq_prod_map_map hX.aemeasurable hX'.aemeasurable
    rw [hX.map_eq, hX'.map_eq] at hprod
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable (Measurable.of_discrete).aemeasurable
      (hX.aemeasurable.prodMk hX'.aemeasurable)]
    rfl
  let S : Finset (Fin 5) := {4}
  let T : Finset (Fin 5) := {0, 1, 2, 3}
  have hind_ST := hind₂.indepFun_finset₀ S T (by decide) hv_meas
  let φS : (S → ℝ) → ℝ := fun g ↦ g ⟨4, by decide⟩
  let φT : (T → ℝ) → ℝ × ℝ := fun g ↦
    (a * (g ⟨2, by decide⟩ + g ⟨3, by decide⟩) + b * (g ⟨2, by decide⟩ - g ⟨3, by decide⟩),
     a * (g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + 1) + b * (g ⟨0, by decide⟩ - g ⟨1, by decide⟩))
  have hφS_meas : Measurable φS := measurable_pi_apply _
  have hφT_meas : Measurable φT := by
    have m0 : Measurable fun g : T → ℝ ↦ g ⟨0, by decide⟩ := measurable_pi_apply _
    have m1 : Measurable fun g : T → ℝ ↦ g ⟨1, by decide⟩ := measurable_pi_apply _
    have m2 : Measurable fun g : T → ℝ ↦ g ⟨2, by decide⟩ := measurable_pi_apply _
    have m3 : Measurable fun g : T → ℝ ↦ g ⟨3, by decide⟩ := measurable_pi_apply _
    exact (((m2.add m3).const_mul a).add ((m2.sub m3).const_mul b)).prodMk
      ((((m0.add m1).add_const 1).const_mul a).add ((m0.sub m1).const_mul b))
  have hind_πZ : IndepFun π_c (fun ω ↦ (Z₃ ω, Z₂ ω)) P₂ :=
    hind_ST.comp hφS_meas hφT_meas
  have hmap_πZ : P₂.map (fun ω ↦ (π_c ω, (Z₃ ω, Z₂ ω))) =
      (bernoulliZeroOneMeasure (theta3MixtureWeight c)).prod
        (P₂.map (fun ω ↦ (Z₃ ω, Z₂ ω))) := by
    rw [hind_πZ.map_prod_eq_prod_map_map hπ.aemeasurable (hZ₃_am.prodMk hZ₂_am), hπ.map_eq]
  have hmap_R : P₂.map (fun ω ↦ π_c ω * Z₃ ω + (1 - π_c ω) * Z₂ ω) =
      ENNReal.ofReal (theta3MixtureWeight c) • (P₂.map Z₃) +
        ENNReal.ofReal (1 - theta3MixtureWeight c) • (P₂.map Z₂) := by
    have hP_pair : IsProbabilityMeasure (P₂.map (fun ω ↦ (Z₃ ω, Z₂ ω))) :=
      (Measure.isProbabilityMeasure_map_iff (hZ₃_am.prodMk hZ₂_am)).mpr inferInstance
    have hcomp : P₂.map (fun ω ↦ π_c ω * Z₃ ω + (1 - π_c ω) * Z₂ ω) =
        (P₂.map (fun ω ↦ (π_c ω, (Z₃ ω, Z₂ ω)))).map
          (fun q : ℝ × (ℝ × ℝ) ↦ q.1 * q.2.1 + (1 - q.1) * q.2.2) := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (hπ.aemeasurable.prodMk (hZ₃_am.prodMk hZ₂_am))]
      rfl
    rw [hcomp, hmap_πZ, map_bernoulli_selector_prod hpc_pos.le hpc_lt1.le,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hZ₃_am.prodMk hZ₂_am),
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hZ₃_am.prodMk hZ₂_am)]
    rfl
  have hind_3 : IndepFun X₃ X₃' P₂ :=
    indepFun_of_intCast_indepFun (hind₂.indepFun (by decide : (2 : Fin 5) ≠ 3))
  have hind_2 : IndepFun X₂ X₂' P₂ :=
    indepFun_of_intCast_indepFun (hind₂.indepFun (by decide : (0 : Fin 5) ≠ 1))
  have hmap_Z3 : P₂.map Z₃ =
      ((discreteGaussianTheta3Measure (2 * c)).prod (discreteGaussianTheta3Measure (2 * c))).map
        (fun p : ℤ × ℤ ↦ a * ((p.1 : ℝ) + (p.2 : ℝ)) + b * ((p.1 : ℝ) - (p.2 : ℝ))) := by
    have hprod := hind_3.map_prod_eq_prod_map_map hX₃.aemeasurable hX₃'.aemeasurable
    rw [hX₃.map_eq, hX₃'.map_eq] at hprod
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable (Measurable.of_discrete).aemeasurable
      (hX₃.aemeasurable.prodMk hX₃'.aemeasurable)]
    rfl
  have hmap_Z2 : P₂.map Z₂ =
      ((discreteGaussianTheta2Measure (2 * c)).prod (discreteGaussianTheta2Measure (2 * c))).map
        (fun p : ℤ × ℤ ↦ a * ((p.1 : ℝ) + (p.2 : ℝ) + 1) + b * ((p.1 : ℝ) - (p.2 : ℝ))) := by
    have hprod := hind_2.map_prod_eq_prod_map_map hX₂.aemeasurable hX₂'.aemeasurable
    rw [hX₂.map_eq, hX₂'.map_eq] at hprod
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable (Measurable.of_discrete).aemeasurable
      (hX₂.aemeasurable.prodMk hX₂'.aemeasurable)]
    rfl
  rw [hmap_L, hmap_R, hmap_Z3, hmap_Z2, theta3_linear_conv_measure_eq hc a b]

/-- Canonical product-space non-vacuity witness showing that for every $c > 0$, there exists an
explicit probability space carrying five mutually independent random variables
$(X_2, X_2', X_3, X_3', \pi_c)$ satisfying all hypotheses of `identDistrib_theta3_linear_conv`. -/
theorem theta3LinearMixtureSpace_witness {c : ℝ} (hc : 0 < c) :
    ∃ (P₂ : Measure ((ℤ × ℤ) × (ℤ × ℤ) × ℝ)) (_ : IsProbabilityMeasure P₂)
      (X₂ X₂' X₃ X₃' : (ℤ × ℤ) × (ℤ × ℤ) × ℝ → ℤ)
      (π_c : (ℤ × ℤ) × (ℤ × ℤ) × ℝ → ℝ),
      HasLaw X₂ (discreteGaussianTheta2Measure (2 * c)) P₂ ∧
      HasLaw X₂' (discreteGaussianTheta2Measure (2 * c)) P₂ ∧
      HasLaw X₃ (discreteGaussianTheta3Measure (2 * c)) P₂ ∧
      HasLaw X₃' (discreteGaussianTheta3Measure (2 * c)) P₂ ∧
      HasLaw π_c (bernoulliZeroOneMeasure (theta3MixtureWeight c)) P₂ ∧
      iIndepFun
        ![fun ω ↦ (X₂ ω : ℝ), fun ω ↦ (X₂' ω : ℝ),
          fun ω ↦ (X₃ ω : ℝ), fun ω ↦ (X₃' ω : ℝ), π_c] P₂ := by
  have h2c : 0 < 2 * c := by positivity
  rcases one_sub_theta3MixtureWeight hc with ⟨_, hpc_pos, hpc_lt1⟩
  have hP2 := isProbabilityMeasure_discreteGaussianTheta2Measure h2c
  have hP3 := isProbabilityMeasure_discreteGaussianTheta3Measure h2c
  have hPB : IsProbabilityMeasure (bernoulliZeroOneMeasure (theta3MixtureWeight c)) :=
    (bernoulliZeroOneMeasure_probs hpc_pos.le hpc_lt1.le).1
  let μ2 := discreteGaussianTheta2Measure (2 * c)
  let μ3 := discreteGaussianTheta3Measure (2 * c)
  let μB := bernoulliZeroOneMeasure (theta3MixtureWeight c)
  let P₂ : Measure ((ℤ × ℤ) × (ℤ × ℤ) × ℝ) :=
    (μ2.prod μ2).prod ((μ3.prod μ3).prod μB)
  have hPP : IsProbabilityMeasure P₂ := inferInstance
  let X₂ : (ℤ × ℤ) × (ℤ × ℤ) × ℝ → ℤ := fun ω ↦ ω.1.1
  let X₂' : (ℤ × ℤ) × (ℤ × ℤ) × ℝ → ℤ := fun ω ↦ ω.1.2
  let X₃ : (ℤ × ℤ) × (ℤ × ℤ) × ℝ → ℤ := fun ω ↦ ω.2.1.1
  let X₃' : (ℤ × ℤ) × (ℤ × ℤ) × ℝ → ℤ := fun ω ↦ ω.2.1.2
  let π_c : (ℤ × ℤ) × (ℤ × ℤ) × ℝ → ℝ := fun ω ↦ ω.2.2
  have hlX₂ : HasLaw X₂ μ2 P₂ :=
    ⟨(measurable_fst.comp measurable_fst).aemeasurable,
      (measurePreserving_fst.comp measurePreserving_fst).map_eq⟩
  have hlX₂' : HasLaw X₂' μ2 P₂ :=
    ⟨(measurable_snd.comp measurable_fst).aemeasurable,
      (measurePreserving_snd.comp measurePreserving_fst).map_eq⟩
  have hlX₃ : HasLaw X₃ μ3 P₂ :=
    ⟨(measurable_fst.comp (measurable_fst.comp measurable_snd)).aemeasurable,
      (measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_snd)).map_eq⟩
  have hlX₃' : HasLaw X₃' μ3 P₂ :=
    ⟨(measurable_snd.comp (measurable_fst.comp measurable_snd)).aemeasurable,
      (measurePreserving_snd.comp (measurePreserving_fst.comp measurePreserving_snd)).map_eq⟩
  have hlπ : HasLaw π_c μB P₂ :=
    ⟨(measurable_snd.comp measurable_snd).aemeasurable,
      (measurePreserving_snd.comp measurePreserving_snd).map_eq⟩
  let v : Fin 5 → (ℤ × ℤ) × (ℤ × ℤ) × ℝ → ℝ :=
    ![fun ω ↦ (X₂ ω : ℝ), fun ω ↦ (X₂' ω : ℝ),
      fun ω ↦ (X₃ ω : ℝ), fun ω ↦ (X₃' ω : ℝ), π_c]
  have hm_cast : Measurable (Int.cast : ℤ → ℝ) := Measurable.of_discrete
  have hmX₂ : Measurable X₂ := measurable_fst.comp measurable_fst
  have hmX₂' : Measurable X₂' := measurable_snd.comp measurable_fst
  have hmX₃ : Measurable X₃ := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hmX₃' : Measurable X₃' := measurable_snd.comp (measurable_fst.comp measurable_snd)
  have hmπ : Measurable π_c := measurable_snd.comp measurable_snd
  have hv_meas : ∀ i : Fin 5, Measurable (v i) := fun i ↦ by
    fin_cases i
    · exact hm_cast.comp hmX₂
    · exact hm_cast.comp hmX₂'
    · exact hm_cast.comp hmX₃
    · exact hm_cast.comp hmX₃'
    · exact hmπ
  have hind : iIndepFun v P₂ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hv_meas i).aemeasurable)]
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_pi_iff.mpr hv_meas) (MeasurableSet.univ_pi hs)]
    have hpre : (fun ω (i : Fin 5) ↦ v i ω) ⁻¹' (Set.univ.pi s) =
        (((Int.cast ⁻¹' s 0) ×ˢ (Int.cast ⁻¹' s 1)) ×ˢ
          (((Int.cast ⁻¹' s 2) ×ˢ (Int.cast ⁻¹' s 3)) ×ˢ s 4)) := by
      ext ⟨⟨x0, x1⟩, ⟨x2, x3⟩, x4⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Fin.forall_fin_succ,
        Fin.isValue, IsEmpty.forall_iff, and_true]
      change (x0 : ℝ) ∈ s 0 ∧ (x1 : ℝ) ∈ s 1 ∧ (x2 : ℝ) ∈ s 2 ∧ (x3 : ℝ) ∈ s 3 ∧ x4 ∈ s 4 ↔ _
      tauto
    rw [hpre]
    have hm0 : (P₂.map (v 0)) (s 0) = μ2 (Int.cast ⁻¹' s 0) := by
      rw [Measure.map_apply (hv_meas 0) (hs 0), ← hlX₂.map_eq,
        Measure.map_apply hmX₂ (hm_cast (hs 0))]; rfl
    have hm1 : (P₂.map (v 1)) (s 1) = μ2 (Int.cast ⁻¹' s 1) := by
      rw [Measure.map_apply (hv_meas 1) (hs 1), ← hlX₂'.map_eq,
        Measure.map_apply hmX₂' (hm_cast (hs 1))]; rfl
    have hm2 : (P₂.map (v 2)) (s 2) = μ3 (Int.cast ⁻¹' s 2) := by
      rw [Measure.map_apply (hv_meas 2) (hs 2), ← hlX₃.map_eq,
        Measure.map_apply hmX₃ (hm_cast (hs 2))]; rfl
    have hm3 : (P₂.map (v 3)) (s 3) = μ3 (Int.cast ⁻¹' s 3) := by
      rw [Measure.map_apply (hv_meas 3) (hs 3), ← hlX₃'.map_eq,
        Measure.map_apply hmX₃' (hm_cast (hs 3))]; rfl
    have hm4 : (P₂.map (v 4)) (s 4) = μB (s 4) := by
      rw [← hlπ.map_eq]; rfl
    conv_lhs =>
      dsimp only [P₂]
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    conv_rhs =>
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
        Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      change (P₂.map (v 0)) (s 0) * ((P₂.map (v 1)) (s 1) * ((P₂.map (v 2)) (s 2) *
        ((P₂.map (v 3)) (s 3) * (P₂.map (v 4)) (s 4))))
    rw [hm0, hm1, hm2, hm3, hm4]
    ring
  exact ⟨P₂, hPP, X₂, X₂', X₃, X₃', π_c, hlX₂, hlX₂', hlX₃, hlX₃', hlπ, hind⟩

/-- Corollary ($a = b = 1$) on $\mathbb{Z}$: the sum of two independent $\theta_3(c)$ random
variables ($c > 0$) has law equal to the $p_c$-mixture of $2 X_{\theta_3(2c)}$ and
$2 X_{\theta_2(2c)} + 1$. -/
theorem theta3_sum_conv_measure_eq {c : ℝ} (hc : 0 < c) :
    ((discreteGaussianTheta3Measure c).prod (discreteGaussianTheta3Measure c)).map
        (fun p : ℤ × ℤ ↦ p.1 + p.2) =
      ENNReal.ofReal (theta3MixtureWeight c) •
          ((discreteGaussianTheta3Measure (2 * c)).map (fun n : ℤ ↦ 2 * n)) +
        ENNReal.ofReal (1 - theta3MixtureWeight c) •
          ((discreteGaussianTheta2Measure (2 * c)).map (fun n : ℤ ↦ 2 * n + 1)) := by
  have h2c : 0 < 2 * c := by positivity
  have hP3_2 := isProbabilityMeasure_discreteGaussianTheta3Measure h2c
  have hP2_2 := isProbabilityMeasure_discreteGaussianTheta2Measure h2c
  apply measure_ext_of_map_intCast_eq
  have hlhs : (((discreteGaussianTheta3Measure c).prod (discreteGaussianTheta3Measure c)).map
        (fun p : ℤ × ℤ ↦ p.1 + p.2)).map (Int.cast : ℤ → ℝ) =
      ((discreteGaussianTheta3Measure c).prod (discreteGaussianTheta3Measure c)).map
        (fun p : ℤ × ℤ ↦ (1 : ℝ) * (p.1 : ℝ) + (1 : ℝ) * (p.2 : ℝ)) := by
    rw [Measure.map_map (by fun_prop) (Measurable.of_discrete)]
    exact Measure.map_congr (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_apply]; push_cast; ring)
  have hrhs1 : (((discreteGaussianTheta3Measure (2 * c)).prod
        (discreteGaussianTheta3Measure (2 * c))).map
        (fun p : ℤ × ℤ ↦
          (1 : ℝ) * ((p.1 : ℝ) + (p.2 : ℝ)) + (1 : ℝ) * ((p.1 : ℝ) - (p.2 : ℝ)))) =
      ((discreteGaussianTheta3Measure (2 * c)).map (fun n : ℤ ↦ 2 * n)).map
        (Int.cast : ℤ → ℝ) := by
    have hfst : (((discreteGaussianTheta3Measure (2 * c)).prod
        (discreteGaussianTheta3Measure (2 * c))).map Prod.fst) =
      discreteGaussianTheta3Measure (2 * c) := measurePreserving_fst.map_eq
    conv_rhs =>
      rw [Measure.map_map (by fun_prop) Measurable.of_discrete, ← hfst,
        Measure.map_map (by fun_prop) measurable_fst]
    exact Measure.map_congr (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_apply]; push_cast; ring)
  have hrhs2 : (((discreteGaussianTheta2Measure (2 * c)).prod
        (discreteGaussianTheta2Measure (2 * c))).map
        (fun p : ℤ × ℤ ↦
          (1 : ℝ) * ((p.1 : ℝ) + (p.2 : ℝ) + 1) + (1 : ℝ) * ((p.1 : ℝ) - (p.2 : ℝ)))) =
      ((discreteGaussianTheta2Measure (2 * c)).map (fun n : ℤ ↦ 2 * n + 1)).map
        (Int.cast : ℤ → ℝ) := by
    have hfst : (((discreteGaussianTheta2Measure (2 * c)).prod
        (discreteGaussianTheta2Measure (2 * c))).map Prod.fst) =
      discreteGaussianTheta2Measure (2 * c) := measurePreserving_fst.map_eq
    conv_rhs =>
      rw [Measure.map_map (by fun_prop) Measurable.of_discrete, ← hfst,
        Measure.map_map (by fun_prop) measurable_fst]
    exact Measure.map_congr (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_apply]; push_cast; ring)
  rw [hlhs, theta3_linear_conv_measure_eq hc 1 1, hrhs1, hrhs2, Measure.map_add,
    Measure.map_smul, Measure.map_smul]
  all_goals fun_prop

/-- Random-variable statement of the $a = b = 1$ corollary: for any independent $\theta_3(c)$
random variables $X, X' : \Omega \to \mathbb{Z}$ ($c > 0$) on $(\Omega, P)$, the law of $X + X'$
equals the mixture of $2 X_{\theta_3(2c)}$ (weight $p_c$) and $2 X_{\theta_2(2c)} + 1$ (weight
$1 - p_c$). -/
theorem hasLaw_add_theta3_eq_mixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {X X' : Ω → ℤ}
    (hX : HasLaw X (discreteGaussianTheta3Measure c) P)
    (hX' : HasLaw X' (discreteGaussianTheta3Measure c) P) (hind : IndepFun X X' P) :
    HasLaw (fun ω ↦ X ω + X' ω)
      (ENNReal.ofReal (theta3MixtureWeight c) •
          ((discreteGaussianTheta3Measure (2 * c)).map (fun n : ℤ ↦ 2 * n)) +
        ENNReal.ofReal (1 - theta3MixtureWeight c) •
          ((discreteGaussianTheta2Measure (2 * c)).map (fun n : ℤ ↦ 2 * n + 1))) P := by
  refine ⟨hX.aemeasurable.add hX'.aemeasurable, ?_⟩
  have hprod := hind.map_prod_eq_prod_map_map hX.aemeasurable hX'.aemeasurable
  rw [hX.map_eq, hX'.map_eq] at hprod
  rw [← theta3_sum_conv_measure_eq hc, ← hprod,
    AEMeasurable.map_map_of_aemeasurable (Measurable.of_discrete).aemeasurable
      (hX.aemeasurable.prodMk hX'.aemeasurable)]
  rfl

end Papers.arxiv_2303_05942

end

end
