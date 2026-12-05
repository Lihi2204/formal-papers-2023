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
public import Papers.arxiv_2303_05942.DiscreteGaussianEisenstein

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Landen
import TauCeti.Probability.Distributions.DiscreteGaussian.Moments
import TauCeti.Probability.Distributions.DiscreteGaussian.Transforms

/-!
# Landen Transformation and Four Proofs of the $\theta_2 + \theta_3$ Addition Law

Formalization of Section 7.4 (`main.tex:1458-1567`) of Salminen and Vignat (`arXiv:2303.05942v1`):

1. **Ascending and descending Landen transformations on `ellipticRatio`**
   (`ellipticRatio_ascending_landen`, `ellipticModulusOfLattice_half`,
   `ellipticRatio_descending_landen`, `ellipticModulusOfLattice_two_mul`): correspondence between
   $q^2 \mapsto q$, $c \mapsto c/2$, and $k \mapsto 2\sqrt{k}/(1+k)$, as well as $q \mapsto q^2$,
   $c \mapsto 2c$, and $k \mapsto (1 - k')/(1 + k')$.
2. **Addition law $X_{\theta_2(c)} + X_{\theta_3(c)} \stackrel{(d)}{=} X_{\theta_2(c/2)}$ via all
   four proofs** (`main.tex:1479-1567`):
   - *First proof* (`tsum_exp_sub_half_add_quarter_eq`,
     `discreteGaussian_convolution_pmf_completing_square`, `discreteGaussian_convolution_via_pmf`):
     direct point-mass convolution, completing the square, parity invariance in $m \in \mathbb{Z}$,
     and probability normalization.
   - *Second proof* (`theta2_mul_theta3_div_zero_landen`, `integral_cexp_discreteGaussian_mul`,
     `mgf_discreteGaussian_mul`, `hasLaw_add_discreteGaussianTheta2_theta3`): moment generating
     and characteristic functions via Landen's nome-squaring identity
     `theta2_sq_mul_theta3_sq_landen`.
   - *Third proof* (`cumulant_even_add_theta2_theta3`, `cumulant_odd_add_theta2_theta3`,
     `erratum_convolution_first_cumulant_counterexample`): Lambert-series cumulant addition for
     $\kappa_{2n}$ ($n \ge 1$) and $\kappa_{2n+1} = 0$ ($n \ge 1$), plus the first-cumulant
     audit $\kappa_1(\theta_2(c) + \theta_3(c)) = -1/2 = \kappa_1(\theta_2(c/2)) \ne 0$ at $n = 0$.
   - *Fourth proof* (`eisenstein_lattice_add_eq_half`, `cumulant_even_add_via_eisenstein`,
     `eisenstein_theta3_half_lattice_eq_half`,
     `erratum_eisenstein_half_lattice_counterexample`): 2D Eisenstein parity-splitting proof for
     $n \ge 2$ (and iterated form for $n \ge 1$), together with the exact factor-$1/2$ audit and
     counterexample for the $n_1 \ge 1$ half-lattice restriction at `main.tex:1563`.

Section 7.5 (`main.tex:1569-1715`) is formalized in
`Papers.«arxiv-2303.05942».DiscreteGaussianStability`.
-/

public section

noncomputable section

open Complex Real Filter Topology MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal

namespace Papers.arxiv_2303_05942

/-! ### 1. Measure Injectivity and Ascending/Descending Landen Transformations -/

/-- Pushforward along `Int.cast : ℤ → ℝ` is injective on `Measure ℤ`. -/
theorem measure_ext_of_map_intCast_eq {μ ν : Measure ℤ}
    (h : μ.map (Int.cast : ℤ → ℝ) = ν.map (Int.cast : ℤ → ℝ)) : μ = ν := by
  ext s _
  have hm : MeasurableSet ((Int.cast : ℤ → ℝ) '' s) :=
    ((Set.to_countable s).image _).measurableSet
  have h1 := congrArg (fun m : Measure ℝ ↦ m ((Int.cast : ℤ → ℝ) '' s)) h
  rwa [Measure.map_apply (by fun_prop) hm, Measure.map_apply (by fun_prop) hm,
    Set.preimage_image_eq s Int.cast_injective] at h1

/-- Two probability measures on $\mathbb{Z}$ with equal real singleton masses coincide. -/
theorem measure_ext_of_real_singleton_eq {μ ν : Measure ℤ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ m : ℤ, μ.real {m} = ν.real {m}) : μ = ν := by
  rw [← Measure.sum_smul_dirac μ, ← Measure.sum_smul_dirac ν]
  congr 1; ext m : 1
  have hm : μ {m} = ν {m} :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ {m}) (measure_ne_top ν {m})).mp (h m)
  rw [hm]

/-- Ascending Landen transformation on $(0, 1)$: $\tilde{k} = \frac{2\sqrt{k}}{1 + k} \in (0, 1)$
halves `ellipticRatio`, i.e., `ellipticRatio (2 * √k / (1 + k)) = ellipticRatio k / 2`. -/
theorem ellipticRatio_ascending_landen {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    (2 * Real.sqrt k / (1 + k)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ellipticRatio (2 * Real.sqrt k / (1 + k)) = ellipticRatio k / 2 := by
  have h1pk : 0 < 1 + k := by linarith
  have h1mk : 0 < 1 - k := by linarith
  have hrk_lt : Real.sqrt k < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hk0.le hk1
  have hkt_pos : 0 < 2 * Real.sqrt k / (1 + k) := by positivity
  have hkt_lt : 2 * Real.sqrt k / (1 + k) < 1 := by
    rw [div_lt_one h1pk]
    have hsq : 0 < (1 - Real.sqrt k) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith [Real.sq_sqrt hk0.le]
  have hcomp_kt : Real.sqrt (1 - (2 * Real.sqrt k / (1 + k)) ^ 2) = (1 - k) / (1 + k) := by
    have hid : 1 - (2 * Real.sqrt k / (1 + k)) ^ 2 = ((1 - k) / (1 + k)) ^ 2 := by
      field_simp [h1pk.ne']
      nlinarith [Real.sq_sqrt hk0.le]
    rw [hid, Real.sqrt_sq (div_pos h1mk h1pk).le]
  set k' : ℝ := Real.sqrt (1 - k ^ 2)
  have hk'_sq : k' ^ 2 < 1 := by
    dsimp only [k']; rw [Real.sq_sqrt (by nlinarith)]; nlinarith
  have hcomp_k' : Real.sqrt (1 - k' ^ 2) = k := by
    dsimp only [k']; rw [Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq hk0.le]
  have hK_desc := TauCeti.Real.legendreK_eq_one_add_mul_legendreK hk'_sq
  rw [hcomp_k'] at hK_desc
  have hK_asc := TauCeti.Real.legendreK_two_mul_sqrt_div_one_add hk0.le hk1
  have hK_pos : 0 < TauCeti.Real.legendreK k := TauCeti.Real.legendreK_pos (by nlinarith)
  refine ⟨⟨hkt_pos, hkt_lt⟩, ?_⟩
  rw [ellipticRatio_apply, ellipticRatio_apply, hcomp_kt, hK_asc]
  have h1add : 1 + (1 - k) / (1 + k) = 2 / (1 + k) := by field_simp [h1pk.ne']; ring
  rw [h1add] at hK_desc
  have hK_num : TauCeti.Real.legendreK ((1 - k) / (1 + k)) =
      (1 + k) / 2 * TauCeti.Real.legendreK k' := by
    field_simp [h1pk.ne'] at hK_desc ⊢; linarith
  rw [hK_num]
  dsimp only [k']
  field_simp [h1pk.ne', hK_pos.ne']

/-- Ascending Landen formula for `ellipticModulusOfLattice`: for $c > 0$ and
$k = \mathrm{ellipticModulusOfLattice}(c)$,
$\mathrm{ellipticModulusOfLattice}(c / 2) = \frac{2\sqrt{k}}{1 + k}$. -/
theorem ellipticModulusOfLattice_half {c : ℝ} (hc : 0 < c) :
    let k : ℝ := ellipticModulusOfLattice c
    ellipticModulusOfLattice (c / 2) = 2 * Real.sqrt k / (1 + k) := by
  intro k
  rcases ellipticModulusOfLattice_mem_Ioo hc with ⟨hk0, hk1⟩
  rcases ellipticRatio_ascending_landen hk0 hk1 with ⟨hmem, hrat⟩
  rw [ellipticRatio_ellipticModulusOfLattice hc] at hrat
  exact strictAntiOn_ellipticRatio.injOn (ellipticModulusOfLattice_mem_Ioo (half_pos hc)) hmem
    ((ellipticRatio_ellipticModulusOfLattice (half_pos hc)).trans hrat.symm)

/-- Descending Landen transformation on $(0, 1)$: with $k' = \sqrt{1 - k^2}$, the modulus
$k_1 = \frac{1 - k'}{1 + k'} \in (0, 1)$ doubles `ellipticRatio`, i.e.,
`ellipticRatio ((1 - k') / (1 + k')) = 2 * ellipticRatio k`. -/
theorem ellipticRatio_descending_landen {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    ((1 - k') / (1 + k')) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ellipticRatio ((1 - k') / (1 + k')) = 2 * ellipticRatio k := by
  intro k'
  have h1mk2 : 0 < 1 - k ^ 2 := by nlinarith
  have hk'0 : 0 < k' := Real.sqrt_pos.mpr h1mk2
  have hk'_sq : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt h1mk2.le
  have hk'1 : k' < 1 := by nlinarith [hk'_sq]
  set k₁ : ℝ := (1 - k') / (1 + k')
  have hk1_pos : 0 < k₁ := div_pos (by linarith) (by linarith)
  have hk1_lt : k₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hinv : 2 * Real.sqrt k₁ / (1 + k₁) = k := by
    have h1pk1 : 1 + k₁ = 2 / (1 + k') := by
      dsimp only [k₁]; field_simp [(by linarith : (1 + k') ≠ 0)]; ring
    have hsq_eq : (2 * Real.sqrt k₁ / (1 + k₁)) ^ 2 = k ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hk1_pos.le, h1pk1]
      dsimp only [k₁]
      field_simp [(by linarith : (1 + k') ≠ 0)]
      nlinarith [hk'_sq]
    have hpos_lhs : 0 ≤ 2 * Real.sqrt k₁ / (1 + k₁) := by positivity
    rw [← Real.sqrt_sq hpos_lhs, hsq_eq, Real.sqrt_sq hk0.le]
  have hasc := (ellipticRatio_ascending_landen hk1_pos hk1_lt).2
  rw [hinv] at hasc
  exact ⟨⟨hk1_pos, hk1_lt⟩, by linarith⟩

/-- Descending Landen formula for `ellipticModulusOfLattice`: for $k \in (0, 1)$ and
$k' = \sqrt{1 - k^2}$,
$\mathrm{ellipticModulusOfLattice}(2 \cdot \mathrm{ellipticRatio}(k)) = \frac{1 - k'}{1 + k'}$. -/
theorem ellipticModulusOfLattice_two_mul {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    let k' : ℝ := Real.sqrt (1 - k ^ 2)
    ellipticModulusOfLattice (2 * ellipticRatio k) = (1 - k') / (1 + k') := by
  intro k'
  have hc2 : 0 < 2 * ellipticRatio k := mul_pos two_pos (ellipticRatio_pos hk0 hk1)
  rcases ellipticRatio_descending_landen hk0 hk1 with ⟨hmem, hrat⟩
  exact strictAntiOn_ellipticRatio.injOn (ellipticModulusOfLattice_mem_Ioo hc2) hmem
    ((ellipticRatio_ellipticModulusOfLattice hc2).trans hrat.symm)

/-! ### 2. First Proof of Convolution via Point Masses and Completing the Square -/

/-- Parity-invariance of the completed-square Gaussian lattice sum: for every $c > 0$ and every
$m \in \mathbb{Z}$,
$$\sum_{n \in \mathbb{Z}} e^{-2\pi c (n - m/2 + 1/4)^2}
= \sum_{n \in \mathbb{Z}} e^{-2\pi c (n + 1/4)^2}.$$ -/
theorem tsum_exp_sub_half_add_quarter_eq {c : ℝ} (_hc : 0 < c) (m : ℤ) :
    (∑' n : ℤ, Real.exp (-2 * Real.pi * c * ((n : ℝ) - (m : ℝ) / 2 + 1 / 4) ^ 2)) =
      ∑' n : ℤ, Real.exp (-2 * Real.pi * c * ((n : ℝ) + 1 / 4) ^ 2) := by
  rcases Int.even_or_odd m with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · let e : ℤ ≃ ℤ :=
      { toFun := fun n ↦ n + p
        invFun := fun n ↦ n - p
        left_inv := fun n ↦ by dsimp; omega
        right_inv := fun n ↦ by dsimp; omega }
    rw [← e.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    congr 1; push_cast; ring
  · let e : ℤ ≃ ℤ :=
      { toFun := fun n ↦ p - n
        invFun := fun n ↦ p - n
        left_inv := fun n ↦ by dsimp; omega
        right_inv := fun n ↦ by dsimp; omega }
    rw [← e.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    congr 1; push_cast; ring

private lemma map_add_prod_real_singleton {μ ν : Measure ℤ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (m : ℤ) :
    ((μ.prod ν).map (fun p : ℤ × ℤ ↦ p.1 + p.2)).real {m} =
      ∑' n : ℤ, ν.real {m - n} * μ.real {n} := by
  let ind_m : ℤ → ℝ := ({m} : Set ℤ).indicator 1
  have hm_meas : Measurable (fun p : ℤ × ℤ ↦ p.1 + p.2) := Measurable.of_discrete
  have hind_meas : Measurable ind_m := Measurable.of_discrete
  have hint_prod : Integrable (fun p : ℤ × ℤ ↦ ind_m (p.1 + p.2)) (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' (hind_meas.comp hm_meas).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only [ind_m]
    by_cases hp : p.1 + p.2 ∈ ({m} : Set ℤ)
    · rw [Set.indicator_of_mem hp, Pi.one_apply, Real.norm_eq_abs, abs_one]
    · rw [Set.indicator_of_notMem hp, norm_zero]; norm_num
  have h1 := (integral_indicator_one (μ := (μ.prod ν).map (fun p : ℤ × ℤ ↦ p.1 + p.2))
    (measurableSet_singleton m)).symm
  change _ = ∫ k : ℤ, ind_m k ∂((μ.prod ν).map (fun p : ℤ × ℤ ↦ p.1 + p.2)) at h1
  rw [h1, integral_map hm_meas.aemeasurable hind_meas.aestronglyMeasurable,
    integral_prod _ hint_prod]
  have hinner : ∀ n : ℤ, (∫ l : ℤ, ind_m (n + l) ∂ν) = ν.real {m - n} := fun n ↦ by
    have heq : (fun l : ℤ ↦ ind_m (n + l)) = ({m - n} : Set ℤ).indicator 1 := by
      ext l; dsimp only [ind_m]
      by_cases hl : l = m - n
      · subst hl
        rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr (by omega)),
          Set.indicator_of_mem (Set.mem_singleton _)]
        rfl
      · have hnl : n + l ∉ ({m} : Set ℤ) := by
          rw [Set.mem_singleton_iff]; omega
        rw [Set.indicator_of_notMem hnl,
          Set.indicator_of_notMem (by rwa [Set.mem_singleton_iff])]
    rw [heq, integral_indicator_one (measurableSet_singleton (m - n))]
  simp_rw [hinner]
  have hint_outer : Integrable (fun n : ℤ ↦ ν.real {m - n}) μ :=
    (integrable_const (1 : ℝ)).mono' (Measurable.of_discrete).aestronglyMeasurable
      (Eventually.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [integral_countable hint_outer]
  exact tsum_congr fun n ↦ by rw [smul_eq_mul, mul_comm]

/-- Completing-the-square point-mass identity for the discrete convolution of
`discreteGaussianTheta2Measure c` and `discreteGaussianTheta3Measure c` ($c > 0$): for every
$m \in \mathbb{Z}$,
$$\sum_{n \in \mathbb{Z}} \mu_{\theta_3(c)}(\{m - n\})\,\mu_{\theta_2(c)}(\{n\})
= \frac{e^{-\pi (c/2)(m + 1/2)^2}}{\theta_3(0, e^{-\pi c})\,\theta_2(0, e^{-\pi c})}
\sum_{n \in \mathbb{Z}} e^{-2\pi c (n + 1/4)^2}.$$ -/
theorem discreteGaussian_convolution_pmf_completing_square {c : ℝ} (hc : 0 < c) (m : ℤ) :
    (∑' n : ℤ, (discreteGaussianTheta3Measure c).real {m - n} *
        (discreteGaussianTheta2Measure c).real {n}) =
      (Real.exp (-(c / 2) * Real.pi * ((m : ℝ) + 1 / 2) ^ 2) /
        (theta3Real c * theta2Real c)) *
        ∑' n : ℤ, Real.exp (-2 * Real.pi * c * ((n : ℝ) + 1 / 4) ^ 2) := by
  rw [← tsum_exp_sub_half_add_quarter_eq hc m, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [discreteGaussianTheta3Measure_singleton hc (m - n),
    discreteGaussianTheta2Measure_singleton hc n,
    div_mul_div_comm, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
  congr 1; congr 1; push_cast; ring

/-- First proof of the convolution theorem via point masses, completing the square, parity
invariance, and probability normalization: for every $c > 0$, the pushforward of
`(discreteGaussianTheta2Measure c).prod (discreteGaussianTheta3Measure c)` under addition equals
`discreteGaussianTheta2Measure (c / 2)`, and the quarter-shifted lattice sum equals
$\frac{\theta_3(0, e^{-\pi c})\,\theta_2(0, e^{-\pi c})}{\theta_2(0, e^{-\pi c/2})}$. -/
theorem discreteGaussian_convolution_via_pmf {c : ℝ} (hc : 0 < c) :
    ((discreteGaussianTheta2Measure c).prod (discreteGaussianTheta3Measure c)).map
        (fun p : ℤ × ℤ ↦ p.1 + p.2) = discreteGaussianTheta2Measure (c / 2) ∧
      (∀ m : ℤ,
        (∑' n : ℤ, (discreteGaussianTheta3Measure c).real {m - n} *
            (discreteGaussianTheta2Measure c).real {n}) =
          (discreteGaussianTheta2Measure (c / 2)).real {m}) ∧
      (∑' n : ℤ, Real.exp (-2 * Real.pi * c * ((n : ℝ) + 1 / 4) ^ 2)) =
        theta3Real c * theta2Real c / theta2Real (c / 2) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hP2 := isProbabilityMeasure_discreteGaussianTheta2Measure hc
  have hP3 := isProbabilityMeasure_discreteGaussianTheta3Measure hc
  have hP2_half := isProbabilityMeasure_discreteGaussianTheta2Measure hc2
  let μ_conv : Measure ℤ :=
    ((discreteGaussianTheta2Measure c).prod (discreteGaussianTheta3Measure c)).map
      (fun p : ℤ × ℤ ↦ p.1 + p.2)
  have hP_conv : IsProbabilityMeasure μ_conv :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance
  set S₄ : ℝ := ∑' n : ℤ, Real.exp (-2 * Real.pi * c * ((n : ℝ) + 1 / 4) ^ 2)
  set K₀ : ℝ := S₄ / (theta3Real c * theta2Real c)
  have hpmf_K : ∀ m : ℤ,
      μ_conv.real {m} = K₀ * Real.exp (-(c / 2) * Real.pi * ((m : ℝ) + 1 / 2) ^ 2) := fun m ↦ by
    dsimp only [μ_conv, K₀, S₄]
    rw [map_add_prod_real_singleton m, discreteGaussian_convolution_pmf_completing_square hc m]
    ring
  have hsum_one : ∀ ν : Measure ℤ, [IsProbabilityMeasure ν] → (∑' m : ℤ, ν.real {m}) = 1 := by
    intro ν _
    have h := integral_countable (μ := ν) (integrable_const (1 : ℝ))
    simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using h.symm
  have h1 := hsum_one μ_conv
  have h2 := hsum_one (discreteGaussianTheta2Measure (c / 2))
  simp_rw [hpmf_K, discreteGaussianTheta2Measure_singleton hc2] at h1 h2
  rw [tsum_mul_left] at h1
  rw [tsum_div_const] at h2
  set T₂ : ℝ := ∑' m : ℤ, Real.exp (-(c / 2) * Real.pi * ((m : ℝ) + 1 / 2) ^ 2)
  have hT2_eq : T₂ = theta2Real (c / 2) := by
    have ht2 := theta2Real_pos hc2
    field_simp [ht2.ne'] at h2; linarith
  rw [hT2_eq] at h1
  have hK0_eq : K₀ = 1 / theta2Real (c / 2) := eq_one_div_of_mul_eq_one_left h1
  have hpmf_eq : ∀ m : ℤ, μ_conv.real {m} = (discreteGaussianTheta2Measure (c / 2)).real {m} :=
    fun m ↦ by
      rw [hpmf_K m, hK0_eq, discreteGaussianTheta2Measure_singleton hc2 m, one_div_mul_eq_div]
  have hmeas_eq : μ_conv = discreteGaussianTheta2Measure (c / 2) :=
    measure_ext_of_real_singleton_eq hpmf_eq
  have hS4_eq : S₄ = theta3Real c * theta2Real c / theta2Real (c / 2) := by
    dsimp only [K₀] at hK0_eq
    have hprod_ne : theta3Real c * theta2Real c ≠ 0 :=
      mul_ne_zero (theta3Real_pos hc).ne' (theta2Real_pos hc).ne'
    rw [(div_eq_iff hprod_ne).mp hK0_eq, one_div_mul_eq_div]
  refine ⟨hmeas_eq, fun m ↦ ?_, hS4_eq⟩
  rw [← map_add_prod_real_singleton m]
  exact hpmf_eq m

/-! ### 3. Second Proof via Moment Generating Functions and Landen's Identity -/

/-- Normalized Landen quotient identity for $c > 0$ and all $z \in \mathbb{C}$:
$$\frac{\theta_2(z, e^{-\pi c})}{\theta_2(0, e^{-\pi c})}
\cdot \frac{\theta_3(z, e^{-\pi c})}{\theta_3(0, e^{-\pi c})}
= \frac{\theta_2(z, e^{-\pi c / 2})}{\theta_2(0, e^{-\pi c / 2})}.$$ -/
theorem theta2_mul_theta3_div_zero_landen {c : ℝ} (hc : 0 < c) (z : ℂ) :
    (theta2 z (Real.exp (-Real.pi * c)) / theta2 0 (Real.exp (-Real.pi * c))) *
        (theta3 z (Real.exp (-Real.pi * c)) / theta3 0 (Real.exp (-Real.pi * c))) =
      theta2 z (Real.exp (-Real.pi * (c / 2))) / theta2 0 (Real.exp (-Real.pi * (c / 2))) := by
  have hc2 : 0 < c / 2 := half_pos hc
  set q : ℝ := Real.exp (-Real.pi * (c / 2))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq2 : (q : ℂ) ^ 2 = (Real.exp (-Real.pi * c) : ℂ) := by
    dsimp only [q]
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hlz := theta2_sq_mul_theta3_sq_landen z hq0 hq1
  have hl0 := theta2_sq_mul_theta3_sq_landen 0 hq0 hq1
  rw [hq2] at hlz hl0
  have ht2c : theta2 0 (Real.exp (-Real.pi * c)) ≠ 0 := by
    rw [← ofReal_theta2Real hc]
    exact Complex.ofReal_ne_zero.mpr (theta2Real_pos hc).ne'
  have ht3c : theta3 0 (Real.exp (-Real.pi * c)) ≠ 0 := by
    rw [← ofReal_theta3Real c]
    exact Complex.ofReal_ne_zero.mpr (theta3Real_pos hc).ne'
  have ht2h : theta2 0 (q : ℂ) ≠ 0 := by
    dsimp only [q]; rw [← ofReal_theta2Real hc2]
    exact Complex.ofReal_ne_zero.mpr (theta2Real_pos hc2).ne'
  rw [div_mul_div_comm, hlz, hl0]
  field_simp [ht2h]

/-- Complex moment generating function product identity (`MOM1` + Landen): for $c > 0$ and all
$w \in \mathbb{C}$,
$$\left(\int_{\mathbb{Z}} e^{w n}\,d\mu_{\theta_2(c)}(n)\right)
\left(\int_{\mathbb{Z}} e^{w n}\,d\mu_{\theta_3(c)}(n)\right)
= \int_{\mathbb{Z}} e^{w n}\,d\mu_{\theta_2(c/2)}(n).$$ -/
theorem integral_cexp_discreteGaussian_mul {c : ℝ} (hc : 0 < c) (w : ℂ) :
    (∫ n : ℤ, Complex.exp (w * (n : ℂ)) ∂discreteGaussianTheta2Measure c) *
        (∫ n : ℤ, Complex.exp (w * (n : ℂ)) ∂discreteGaussianTheta3Measure c) =
      ∫ n : ℤ, Complex.exp (w * (n : ℂ)) ∂discreteGaussianTheta2Measure (c / 2) := by
  rw [integral_cexp_mul_discreteGaussianTheta2Measure hc w,
    integral_cexp_mul_discreteGaussianTheta3Measure hc w,
    integral_cexp_mul_discreteGaussianTheta2Measure (half_pos hc) w, mul_assoc,
    theta2_mul_theta3_div_zero_landen hc (w / (2 * Complex.I))]

/-- Real moment generating function product identity for $c > 0$ and all $t \in \mathbb{R}$:
$$\mathrm{mgf}(\mu_{\theta_2(c)}, t)\,\mathrm{mgf}(\mu_{\theta_3(c)}, t)
= \mathrm{mgf}(\mu_{\theta_2(c/2)}, t).$$ -/
theorem mgf_discreteGaussian_mul {c : ℝ} (hc : 0 < c) (t : ℝ) :
    mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure c) t *
        mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta3Measure c) t =
      mgf (Int.cast : ℤ → ℝ) (discreteGaussianTheta2Measure (c / 2)) t := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, mgf_discreteGaussianTheta2Measure hc t,
    mgf_discreteGaussianTheta3Measure hc t,
    mgf_discreteGaussianTheta2Measure (half_pos hc) t, mul_assoc,
    theta2_mul_theta3_div_zero_landen hc ((t : ℂ) / (2 * Complex.I))]

/-- Second proof of the addition theorem via characteristic functions and Landen's identity:
for $c > 0$ and any independent random variables $X, Y : \Omega \to \mathbb{Z}$ on a probability
space $(\Omega, P)$ with laws `discreteGaussianTheta2Measure c` and
`discreteGaussianTheta3Measure c`, the sum $X + Y$ has law `discreteGaussianTheta2Measure (c / 2)`.
-/
theorem hasLaw_add_discreteGaussianTheta2_theta3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {X Y : Ω → ℤ}
    (hX : HasLaw X (discreteGaussianTheta2Measure c) P)
    (hY : HasLaw Y (discreteGaussianTheta3Measure c) P) (hind : IndepFun X Y P) :
    HasLaw (fun ω ↦ X ω + Y ω) (discreteGaussianTheta2Measure (c / 2)) P := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hP2 := isProbabilityMeasure_discreteGaussianTheta2Measure hc
  have hP3 := isProbabilityMeasure_discreteGaussianTheta3Measure hc
  have hP2h := isProbabilityMeasure_discreteGaussianTheta2Measure hc2
  refine ⟨hX.aemeasurable.add hY.aemeasurable, measure_ext_of_map_intCast_eq ?_⟩
  have hmap_sum : (P.map (fun ω ↦ X ω + Y ω)).map (Int.cast : ℤ → ℝ) =
      P.map (fun ω ↦ (X ω : ℝ) + (Y ω : ℝ)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (show AEMeasurable (fun ω ↦ X ω + Y ω) P from hX.aemeasurable.add hY.aemeasurable)]
    exact Measure.map_congr (Eventually.of_forall fun ω ↦ Int.cast_add (X ω) (Y ω))
  have hmap_X : P.map (fun ω ↦ (X ω : ℝ)) =
      (discreteGaussianTheta2Measure c).map (Int.cast : ℤ → ℝ) := by
    rw [← hX.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable]; rfl
  have hmap_Y : P.map (fun ω ↦ (Y ω : ℝ)) =
      (discreteGaussianTheta3Measure c).map (Int.cast : ℤ → ℝ) := by
    rw [← hY.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable]; rfl
  have hind_real : IndepFun (fun ω ↦ (X ω : ℝ)) (fun ω ↦ (Y ω : ℝ)) P :=
    hind.comp (by fun_prop) (by fun_prop)
  rw [hmap_sum]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hcf := hind_real.charFun_map_fun_add_eq_mul
    ((Measurable.of_discrete).comp_aemeasurable hX.aemeasurable)
    ((Measurable.of_discrete).comp_aemeasurable hY.aemeasurable)
  have hcf_t := congrFun hcf t
  change charFun (P.map fun ω ↦ (X ω : ℝ) + (Y ω : ℝ)) t =
    (charFun (P.map fun ω ↦ (X ω : ℝ)) * charFun (P.map fun ω ↦ (Y ω : ℝ))) t at hcf_t
  rw [Pi.mul_apply, hmap_X, hmap_Y, charFun_discreteGaussianTheta2Measure_eq_theta2 hc t,
    charFun_discreteGaussianTheta3Measure_eq_theta3 hc t, mul_assoc,
    theta2_mul_theta3_div_zero_landen hc ((Complex.I * (t : ℂ)) / (2 * Complex.I)),
    ← charFun_discreteGaussianTheta2Measure_eq_theta2 hc2 t] at hcf_t
  exact hcf_t

/-! ### 4. Third Proof via Lambert Cumulants and First-Cumulant Repair -/

private lemma summable_lambert_theta3 {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Summable fun m : ℕ ↦
      (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ p) /
        Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi) := by
  set q : ℝ := Real.exp (-Real.pi * c)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq2_lt : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 two_ne_zero
  have hm_dom : Summable fun m : ℕ ↦
      (2 / (1 - q ^ 2)) * ((((m + 1 : ℕ) : ℝ) ^ p) * q ^ (m + 1)) := by
    have h1 := (hasSum_pow_mul_geometric_of_norm_lt_one p
      (by rwa [Real.norm_eq_abs, abs_of_pos hq0] : ‖q‖ < 1)).summable
    exact ((summable_nat_add_iff 1).mpr h1).mul_left (2 / (1 - q ^ 2))
  refine Summable.of_norm (hm_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
  have hsh := q_div_one_sub_q_sq_eq_inv_two_sinh hc m
  have h1_div : 1 / Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi) =
      2 * q ^ (m + 1) / (1 - (q ^ 2) ^ (m + 1)) := by
    dsimp only [q]; linear_combination -2 * hsh
  have hden_ge : 1 - q ^ 2 ≤ 1 - (q ^ 2) ^ (m + 1) := by
    have hpow_le : (q ^ 2) ^ (m + 1) ≤ (q ^ 2) ^ 1 :=
      pow_le_pow_of_le_one (sq_nonneg q) hq2_lt.le (by omega)
    rw [pow_one] at hpow_le; linarith
  have hsh_pos : 0 < Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi) :=
    Real.sinh_pos_iff.mpr (by positivity)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity), abs_of_pos hsh_pos, div_eq_mul_one_div, h1_div]
  have hbound : 2 * q ^ (m + 1) / (1 - (q ^ 2) ^ (m + 1)) ≤ 2 * q ^ (m + 1) / (1 - q ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge
  calc (((m + 1 : ℕ) : ℝ) ^ p) * (2 * q ^ (m + 1) / (1 - (q ^ 2) ^ (m + 1)))
      ≤ (((m + 1 : ℕ) : ℝ) ^ p) * (2 * q ^ (m + 1) / (1 - q ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 2 / (1 - q ^ 2) * ((((m + 1 : ℕ) : ℝ) ^ p) * q ^ (m + 1)) := by ring

private lemma summable_lambert_theta2 {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Summable fun m : ℕ ↦
      (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ p) *
        (Real.exp (-c * ((m + 1 : ℕ) : ℝ) * Real.pi) /
          Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi)) := by
  refine Summable.of_norm ((summable_lambert_theta3 hc p).norm.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
  have hexp_le : Real.exp (-c * ((m + 1 : ℕ) : ℝ) * Real.pi) ≤ 1 := by
    have hpos : 0 ≤ c * ((m + 1 : ℕ) : ℝ) * Real.pi := by positivity
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hsh_pos : 0 < Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi) :=
    Real.sinh_pos_iff.mpr (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _),
    abs_of_pos hsh_pos]
  calc (((m + 1 : ℕ) : ℝ) ^ p) *
          (Real.exp (-c * ((m + 1 : ℕ) : ℝ) * Real.pi) /
            Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi))
      ≤ (((m + 1 : ℕ) : ℝ) ^ p) * (1 / Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_le hsh_pos.le) (by positivity)
    _ = (((m + 1 : ℕ) : ℝ) ^ p) / Real.sinh (c * ((m + 1 : ℕ) : ℝ) * Real.pi) := mul_one_div _ _

/-- Third proof (even orders $2n$, $n \ge 1$) via Lambert cumulant addition: for every $c > 0$ and
$n \ge 1$,
$$\kappa_{2n}(\theta_2(c)) + \kappa_{2n}(\theta_3(c)) = \kappa_{2n}(\theta_2(c/2)).$$ -/
theorem cumulant_even_add_theta2_theta3 {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta2Measure c) +
        cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta3Measure c) =
      cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta2Measure (c / 2)) := by
  rw [cumulants_theta_2 hc hn, cumulants_theta_3 hc hn, cumulants_theta_2 (half_pos hc) hn,
    add_assoc, ← (summable_lambert_theta2 hc (2 * n - 1)).tsum_add
      (summable_lambert_theta3 hc (2 * n - 1))]
  congr 1
  refine tsum_congr fun m ↦ ?_
  set u : ℝ := c / 2 * ((m + 1 : ℕ) : ℝ) * Real.pi
  have hu : 0 < u := by dsimp only [u]; positivity
  have h2u : c * ((m + 1 : ℕ) : ℝ) * Real.pi = 2 * u := by dsimp only [u]; ring
  have hn2u : -c * ((m + 1 : ℕ) : ℝ) * Real.pi = -(2 * u) := by dsimp only [u]; ring
  have hnu : -(c / 2) * ((m + 1 : ℕ) : ℝ) * Real.pi = -u := by dsimp only [u]; ring
  rw [h2u, hn2u, hnu]
  have hhyp : Real.exp (-(2 * u)) / Real.sinh (2 * u) + 1 / Real.sinh (2 * u) =
      Real.exp (-u) / Real.sinh u := by
    have hsh : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
    have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hnum : Real.exp (-(2 * u)) + 1 = Real.exp (-u) * (2 * Real.cosh u) := by
      rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add,
        show -u + u = 0 by ring, show -u + -u = -(2 * u) by ring, Real.exp_zero, add_comm]
    rw [← add_div, hnum, Real.sinh_two_mul]
    field_simp [hsh, hch]
  linear_combination (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ (2 * n - 1)) * hhyp

/-- Third proof (odd orders $2n + 1$) via cumulants, with the repaired $n = 0$ case: for every
$c > 0$ and $n \in \mathbb{N}$,
$$\kappa_{2n+1}(\theta_2(c)) + \kappa_{2n+1}(\theta_3(c))
= \kappa_{2n+1}(\theta_2(c/2)) = \begin{cases} -1/2, & n = 0,\\ 0, & n \ge 1.\end{cases}$$ -/
theorem cumulant_odd_add_theta2_theta3 {c : ℝ} (hc : 0 < c) (n : ℕ) :
    cumulant (Int.cast : ℤ → ℝ) (2 * n + 1) (discreteGaussianTheta2Measure c) +
        cumulant (Int.cast : ℤ → ℝ) (2 * n + 1) (discreteGaussianTheta3Measure c) =
      cumulant (Int.cast : ℤ → ℝ) (2 * n + 1) (discreteGaussianTheta2Measure (c / 2)) ∧
    cumulant (Int.cast : ℤ → ℝ) (2 * n + 1) (discreteGaussianTheta2Measure (c / 2)) =
      if n = 0 then -1 / 2 else 0 := by
  rw [cumulant_odd_theta2 hc n, cumulant_odd_theta3 hc n, cumulant_odd_theta2 (half_pos hc) n,
    add_zero]
  exact ⟨rfl, rfl⟩

/-- Counterexample refuting $\kappa_{2n+1}(\theta_2(c) + \theta_3(c)) = 0$ at $n = 0$: for every
$c > 0$, $\kappa_1(\theta_2(c)) + \kappa_1(\theta_3(c)) = \kappa_1(\theta_2(c/2)) = -1/2 \ne 0$. -/
theorem erratum_convolution_first_cumulant_counterexample {c : ℝ} (hc : 0 < c) :
    cumulant (Int.cast : ℤ → ℝ) 1 (discreteGaussianTheta2Measure c) +
        cumulant (Int.cast : ℤ → ℝ) 1 (discreteGaussianTheta3Measure c) = -1 / 2 ∧
      cumulant (Int.cast : ℤ → ℝ) 1 (discreteGaussianTheta2Measure (c / 2)) = -1 / 2 ∧
      cumulant (Int.cast : ℤ → ℝ) 1 (discreteGaussianTheta2Measure c) +
        cumulant (Int.cast : ℤ → ℝ) 1 (discreteGaussianTheta3Measure c) ≠ 0 := by
  rcases cumulant_odd_add_theta2_theta3 hc 0 with ⟨hadd, hval⟩
  simp only [mul_zero, zero_add, ↓reduceIte] at hadd hval
  exact ⟨hadd.trans hval, hval, by rw [hadd, hval]; norm_num⟩

/-! ### 5. Fourth Proof via Eisenstein Series and Half-Lattice Audit -/

private def intSndOddEvenEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (n₁, m) => (n₁, 2 * m - 1)
    | Sum.inr (n₁, m) => (n₁, 2 * m)
  invFun p :=
    if p.2 % 2 = 0 then Sum.inr (p.1, p.2 / 2) else Sum.inl (p.1, (p.2 + 1) / 2)
  left_inv x := by
    rcases x with ⟨n₁, m⟩ | ⟨n₁, m⟩ <;> simp
  right_inv p := by
    rcases p with ⟨n₁, k⟩
    by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega

/-- Direct 2D lattice parity-splitting identity for the unconditional Eisenstein series ($c > 0$,
$n \ge 2$): splitting $k \in \mathbb{Z}$ into odd ($2m - 1$) and even ($2m$) integers identifies
the sum of the $\theta_3(c)$ and $\theta_2(c)$ Eisenstein series with the $\theta_2(c/2)$
Eisenstein series. -/
theorem eisenstein_lattice_add_eq_half {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    (∑' p : ℤ × ℤ,
        (1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (p.2 : ℂ) - 1)) ^ (2 * n)) +
      (∑' p : ℤ × ℤ,
        (1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (p.2 : ℂ))) ^ (2 * n)) =
    ∑' p : ℤ × ℤ,
      (1 : ℂ) /
        ((2 * (p.1 : ℂ) - 1) + Complex.I * ((c / 2 : ℝ) : ℂ) * (2 * (p.2 : ℂ))) ^ (2 * n) := by
  let F : ℤ × ℤ → ℂ := fun p ↦
    (1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * ((c / 2 : ℝ) : ℂ) * (2 * (p.2 : ℂ))) ^ (2 * n)
  have hF : Summable F := summable_theta2_eisenstein (half_pos hc) hn
  have hinl : Summable ((F ∘ intSndOddEvenEquiv) ∘ Sum.inl) :=
    hF.comp_injective (intSndOddEvenEquiv.injective.comp Sum.inl_injective)
  have hinr : Summable ((F ∘ intSndOddEvenEquiv) ∘ Sum.inr) :=
    hF.comp_injective (intSndOddEvenEquiv.injective.comp Sum.inr_injective)
  change _ = ∑' p : ℤ × ℤ, F p
  rw [← intSndOddEvenEquiv.tsum_eq F,
    show (fun c ↦ F (intSndOddEvenEquiv c)) = F ∘ intSndOddEvenEquiv from rfl,
    hinl.tsum_sum hinr]
  congr 1
  · refine tsum_congr fun p ↦ ?_
    dsimp only [Function.comp_apply, F, intSndOddEvenEquiv, Equiv.coe_fn_mk]
    congr 2; push_cast; ring
  · refine tsum_congr fun p ↦ ?_
    dsimp only [Function.comp_apply, F, intSndOddEvenEquiv, Equiv.coe_fn_mk]
    congr 2; push_cast; ring

/-- Fourth proof of even-cumulant addition ($n \ge 2$) directly from the unconditional 2D
Eisenstein series representations and `eisenstein_lattice_add_eq_half` (together with the iterated
Eisenstein series identity for all $n \ge 1$). -/
theorem cumulant_even_add_via_eisenstein {c : ℝ} (hc : 0 < c) :
    (∀ {n : ℕ}, 2 ≤ n →
      cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta3Measure c) +
          cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta2Measure c) =
        cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta2Measure (c / 2))) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
          (∑' n₂ : ℤ, ∑' n₁ : ℤ,
            (1 : ℂ) /
              ((2 * (n₁ : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (n₂ : ℂ) - 1)) ^ (2 * n)) +
        (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
          (∑' n₂ : ℤ, ∑' n₁ : ℤ,
            (1 : ℂ) /
              ((2 * (n₁ : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (n₂ : ℂ))) ^ (2 * n)) =
        (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
          ∑' n₂ : ℤ, ∑' n₁ : ℤ,
            (1 : ℂ) /
              ((2 * (n₁ : ℂ) - 1) +
                Complex.I * ((c / 2 : ℝ) : ℂ) * (2 * (n₂ : ℂ))) ^ (2 * n)) := by
  refine ⟨fun {n} hn ↦ ?_, fun {n} hn ↦ ?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_add, cumulants_theta_3_Eisenstein hc hn,
      cumulants_theta_2_Eisenstein hc hn, cumulants_theta_2_Eisenstein (half_pos hc) hn,
      ← mul_add, eisenstein_lattice_add_eq_half hc hn]
  · rw [← cumulants_theta_3_Eisenstein_iterated hc hn,
      ← cumulants_theta_2_Eisenstein_iterated hc hn,
      ← cumulants_theta_2_Eisenstein_iterated (half_pos hc) hn, ← Complex.ofReal_add,
      add_comm, cumulant_even_add_theta2_theta3 hc hn]

private def halfLatticeInvolutionEquiv : (ℕ × ℤ) ⊕ (ℕ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (m, n₂) => (((m + 1 : ℕ) : ℤ), n₂)
    | Sum.inr (m, n₂) => (-(m : ℤ), 1 - n₂)
  invFun p :=
    if 1 ≤ p.1 then Sum.inl ((p.1 - 1).toNat, p.2) else Sum.inr ((-p.1).toNat, 1 - p.2)
  left_inv x := by
    rcases x with ⟨m, n₂⟩ | ⟨m, n₂⟩
    · simp
    · have h1 : ¬ (1 : ℤ) ≤ -(m : ℤ) := by omega
      simp [h1]
  right_inv p := by
    rcases p with ⟨n₁, n₂⟩
    by_cases h1 : (1 : ℤ) ≤ n₁
    · simp only [h1, ↓reduceIte, Prod.mk.injEq, and_true, Nat.cast_add, Nat.cast_one]
      rw [Int.toNat_of_nonneg (by omega)]; omega
    · simp only [h1, ↓reduceIte, Prod.mk.injEq]
      refine ⟨?_, by omega⟩
      rw [Int.toNat_of_nonneg (by omega)]; omega

/-- Exact factor-$1/2$ relation for the $n_1 \ge 1$ half-lattice Eisenstein sum ($c > 0$,
$n \ge 2$): under the involution $(n_1, n_2) \mapsto (1 - n_1, 1 - n_2)$, the $n_1 \ge 1$ sum
equals half of the full $\mathbb{Z} \times \mathbb{Z}$ $\theta_3(c)$ cumulant series. -/
theorem eisenstein_theta3_half_lattice_eq_half {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    (((-1 : ℂ) ^ (n + 1) / (Real.pi : ℂ) ^ (2 * n)) * ((2 * n - 1).factorial : ℂ)) *
        (∑' p : ℕ × ℤ,
          (1 : ℂ) /
            ((2 * (((p.1 + 1 : ℕ) : ℤ) : ℂ) - 1) +
              Complex.I * (c : ℂ) * (2 * (p.2 : ℂ) - 1)) ^ (2 * n)) =
      (1 / 2 : ℂ) *
        ((cumulant (Int.cast : ℤ → ℝ) (2 * n) (discreteGaussianTheta3Measure c) : ℝ) : ℂ) := by
  let G : ℤ × ℤ → ℂ := fun p ↦
    (1 : ℂ) / ((2 * (p.1 : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (p.2 : ℂ) - 1)) ^ (2 * n)
  have hG : Summable G := summable_theta3_eisenstein hc hn
  have hinl : Summable ((G ∘ halfLatticeInvolutionEquiv) ∘ Sum.inl) :=
    hG.comp_injective (halfLatticeInvolutionEquiv.injective.comp Sum.inl_injective)
  have hinr : Summable ((G ∘ halfLatticeInvolutionEquiv) ∘ Sum.inr) :=
    hG.comp_injective (halfLatticeInvolutionEquiv.injective.comp Sum.inr_injective)
  have hsymm : (∑' q : ℕ × ℤ, G (halfLatticeInvolutionEquiv (Sum.inr q))) =
      ∑' q : ℕ × ℤ, G (halfLatticeInvolutionEquiv (Sum.inl q)) := by
    refine tsum_congr fun ⟨m, n₂⟩ ↦ ?_
    dsimp only [G, halfLatticeInvolutionEquiv, Equiv.coe_fn_mk]
    have hneg :
        (2 * ((-(m : ℤ) : ℤ) : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * ((1 - n₂ : ℤ) : ℂ) - 1) =
          -((2 * (((m + 1 : ℕ) : ℤ) : ℂ) - 1) + Complex.I * (c : ℂ) * (2 * (n₂ : ℂ) - 1)) := by
      push_cast; ring
    rw [hneg, pow_mul, neg_sq, ← pow_mul]
  have hfull : (∑' p : ℤ × ℤ, G p) =
      2 * ∑' q : ℕ × ℤ, G (halfLatticeInvolutionEquiv (Sum.inl q)) := by
    rw [← halfLatticeInvolutionEquiv.tsum_eq G,
      show (fun c ↦ G (halfLatticeInvolutionEquiv c)) = G ∘ halfLatticeInvolutionEquiv from rfl,
      hinl.tsum_sum hinr]
    change (∑' q : ℕ × ℤ, G (halfLatticeInvolutionEquiv (Sum.inl q))) +
        (∑' q : ℕ × ℤ, G (halfLatticeInvolutionEquiv (Sum.inr q))) = _
    rw [hsymm]; ring
  have hinl_eq : (∑' q : ℕ × ℤ, G (halfLatticeInvolutionEquiv (Sum.inl q))) =
      ∑' p : ℕ × ℤ,
        (1 : ℂ) /
          ((2 * (((p.1 + 1 : ℕ) : ℤ) : ℂ) - 1) +
            Complex.I * (c : ℂ) * (2 * (p.2 : ℂ) - 1)) ^ (2 * n) := rfl
  rw [hinl_eq] at hfull
  rw [cumulants_theta_3_Eisenstein hc hn]
  change _ = (1 / 2 : ℂ) * (_ * ∑' p : ℤ × ℤ, G p)
  rw [hfull]; ring

/-- Counterexample at $c = 4$, $n = 2$ refuting the $n_1 \ge 1$ half-lattice restriction in the
Eisenstein proof: $\kappa_4(\theta_3(4)) > 0$, so the $n_1 \ge 1$ sum equals
$\frac{1}{2}\kappa_4(\theta_3(4)) \ne \kappa_4(\theta_3(4))$, and adding it to
$\kappa_4(\theta_2(4))$ does not equal $\kappa_4(\theta_2(2))$. -/
theorem erratum_eisenstein_half_lattice_counterexample :
    0 < cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta3Measure 4) ∧
      (((-1 : ℂ) ^ 3 / (Real.pi : ℂ) ^ 4) * ((3 : ℕ).factorial : ℂ)) *
          (∑' p : ℕ × ℤ,
            (1 : ℂ) /
              ((2 * (((p.1 + 1 : ℕ) : ℤ) : ℂ) - 1) +
                Complex.I * (4 : ℂ) * (2 * (p.2 : ℂ) - 1)) ^ 4) ≠
        ((cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta3Measure 4) : ℝ) : ℂ) ∧
      (((-1 : ℂ) ^ 3 / (Real.pi : ℂ) ^ 4) * ((3 : ℕ).factorial : ℂ)) *
          (∑' p : ℕ × ℤ,
            (1 : ℂ) /
              ((2 * (((p.1 + 1 : ℕ) : ℤ) : ℂ) - 1) +
                Complex.I * (4 : ℂ) * (2 * (p.2 : ℂ) - 1)) ^ 4) +
        (((-1 : ℂ) ^ 3 / (Real.pi : ℂ) ^ 4) * ((3 : ℕ).factorial : ℂ)) *
          (∑' p : ℤ × ℤ,
            (1 : ℂ) /
              ((2 * (p.1 : ℂ) - 1) + Complex.I * (4 : ℂ) * (2 * (p.2 : ℂ))) ^ 4) ≠
        ((cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta2Measure 2) : ℝ) : ℂ) := by
  have hc4 : (0 : ℝ) < 4 := by norm_num
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  let f : ℕ → ℝ := fun m ↦
    (-1 : ℝ) ^ m * (((m + 1 : ℕ) : ℝ) ^ 3) / Real.sinh (4 * ((m + 1 : ℕ) : ℝ) * Real.pi)
  have hf_sum : Summable f := summable_lambert_theta3 hc4 3
  have hf_shift : Summable fun k : ℕ ↦ f (k + 1) := (summable_nat_add_iff 1).mpr hf_sum
  have htail_bound : ∀ k : ℕ,
      ‖f (k + 1)‖ ≤ Real.exp (-4 * Real.pi) * (Real.exp (-2 * Real.pi)) ^ k := fun k ↦ by
    set m : ℕ := k + 2
    have hm_pos : (2 : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
    have hu_pos : 0 ≤ 2 * (m : ℝ) * Real.pi / 3 := by positivity
    have hexp_cube : 4 * (m : ℝ) ^ 3 ≤ Real.exp (2 * (m : ℝ) * Real.pi) := by
      have h1 : 1 + 2 * (m : ℝ) * Real.pi / 3 ≤ Real.exp (2 * (m : ℝ) * Real.pi / 3) := by
        linarith [Real.add_one_le_exp (2 * (m : ℝ) * Real.pi / 3)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (2 * (m : ℝ) * Real.pi / 3) =
        2 * (m : ℝ) * Real.pi by push_cast; ring] at h2
      have h3 : 4 * (m : ℝ) ^ 3 ≤ (1 + 2 * (m : ℝ) * Real.pi / 3) ^ 3 := by
        have hm2 : 2 * (m : ℝ) < 2 * (m : ℝ) * Real.pi / 3 := by
          have : (m : ℝ) > 0 := by linarith
          nlinarith
        have hpow : (2 * (m : ℝ)) ^ 3 ≤ (1 + 2 * (m : ℝ) * Real.pi / 3) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)) 3]
      exact h3.trans h2
    have hsinh_lb : Real.exp (4 * (m : ℝ) * Real.pi) / 4 ≤ Real.sinh (4 * (m : ℝ) * Real.pi) := by
      rw [Real.sinh_eq]
      have hexp_gt2 : 2 ≤ Real.exp (4 * (m : ℝ) * Real.pi) := by
        nlinarith [Real.add_one_le_exp (4 * (m : ℝ) * Real.pi)]
      have hinv_le1 : Real.exp (-(4 * (m : ℝ) * Real.pi)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have hsh_pos : 0 < Real.sinh (4 * (m : ℝ) * Real.pi) :=
      Real.sinh_pos_iff.mpr (by positivity)
    dsimp only [f]
    rw [show k + 1 + 1 = m from rfl, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (by positivity), abs_of_pos hsh_pos]
    calc (m : ℝ) ^ 3 / Real.sinh (4 * (m : ℝ) * Real.pi)
        ≤ (m : ℝ) ^ 3 / (Real.exp (4 * (m : ℝ) * Real.pi) / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsinh_lb
      _ = 4 * (m : ℝ) ^ 3 * Real.exp (-4 * (m : ℝ) * Real.pi) := by
          rw [show -4 * (m : ℝ) * Real.pi = -(4 * (m : ℝ) * Real.pi) by ring, Real.exp_neg]
          field_simp
      _ ≤ Real.exp (2 * (m : ℝ) * Real.pi) * Real.exp (-4 * (m : ℝ) * Real.pi) :=
          mul_le_mul_of_nonneg_right hexp_cube (Real.exp_pos _).le
      _ = Real.exp (-4 * Real.pi) * (Real.exp (-2 * Real.pi)) ^ k := by
          rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; dsimp [m]; push_cast; ring
  have hr_lt1 : Real.exp (-2 * Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom_sum : Summable fun k : ℕ ↦ Real.exp (-4 * Real.pi) * (Real.exp (-2 * Real.pi)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt1).mul_left _
  have hnorm_sum : Summable fun k : ℕ ↦ ‖f (k + 1)‖ :=
    hgeom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_bound
  have htail_abs : ‖∑' k : ℕ, f (k + 1)‖ < 2 * Real.exp (-4 * Real.pi) := by
    have h1 :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum htail_bound hgeom_sum)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr_lt1] at h1
    have he2pi : Real.exp (-2 * Real.pi) < 1 / 2 := by
      rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp (2 * Real.pi)]
    have h2 : Real.exp (-4 * Real.pi) / (1 - Real.exp (-2 * Real.pi)) <
        2 * Real.exp (-4 * Real.pi) := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [Real.exp_pos (-4 * Real.pi)]
    exact h1.trans_lt h2
  have hf0_lb : 2 * Real.exp (-4 * Real.pi) < f 0 := by
    dsimp only [f]
    simp only [pow_zero, Nat.zero_add, Nat.cast_one, one_pow, mul_one]
    rw [lt_div_iff₀ (Real.sinh_pos_iff.mpr (by positivity)), Real.sinh_eq,
      show -(4 * Real.pi) = -4 * Real.pi by ring]
    have hprod : Real.exp (-4 * Real.pi) * Real.exp (4 * Real.pi) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos_neg : 0 < Real.exp (-4 * Real.pi) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    nlinarith
  have hk4_pos : 0 < cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta3Measure 4) := by
    have h4 : cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta3Measure 4) = ∑' m : ℕ, f m := by
      simpa [f] using cumulants_theta_3 hc4 (n := 2) (by norm_num)
    rw [h4, hf_sum.tsum_eq_zero_add]
    rw [Real.norm_eq_abs] at htail_abs
    linarith [(abs_lt.mp htail_abs).1]
  have hhalf := eisenstein_theta3_half_lattice_eq_half hc4 (n := 2) (by norm_num)
  rw [show (2 + 1 : ℕ) = 3 from rfl, show 2 * 2 = 4 from rfl, show 4 - 1 = 3 from rfl,
    Complex.ofReal_ofNat] at hhalf
  have h2_eq := cumulants_theta_2_Eisenstein hc4 (n := 2) (by norm_num)
  rw [show (2 + 1 : ℕ) = 3 from rfl, show 2 * 2 = 4 from rfl, show 4 - 1 = 3 from rfl,
    Complex.ofReal_ofNat] at h2_eq
  have hadd_real := cumulant_even_add_theta2_theta3 hc4 (n := 2) (by norm_num)
  simp only [show 2 * 2 = 4 from rfl, show (4 : ℝ) / 2 = 2 by norm_num] at hadd_real
  refine ⟨hk4_pos, ?_, ?_⟩
  · intro heq
    rw [hhalf] at heq
    have hreal : (1 / 2 : ℝ) * cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta3Measure 4) =
        cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta3Measure 4) :=
      Complex.ofReal_injective (by push_cast; exact heq)
    linarith
  · intro heq
    rw [hhalf, ← h2_eq, ← hadd_real] at heq
    have hreal : (1 / 2 : ℝ) * cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta3Measure 4) +
        cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta2Measure 4) =
        cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta2Measure 4) +
          cumulant (Int.cast : ℤ → ℝ) 4 (discreteGaussianTheta3Measure 4) :=
      Complex.ofReal_injective (by push_cast at heq ⊢; exact heq)
    linarith

end Papers.arxiv_2303_05942

end

end
