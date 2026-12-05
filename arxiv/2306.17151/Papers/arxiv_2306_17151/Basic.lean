module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.Thermodynamics
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Tilted
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Foundational Risk Functionals, Entropic Complexities, and PAC-Bayesian Localization

This module develops the foundational aggregation framework, entropic complexity measures, and
PAC-Bayesian relative-entropy localization identities for *"Local Risk Bounds for Statistical
Aggregation"* (`arXiv:2306.17151v1`) in Lean with standard axioms:

1. **Predictors, empirical/population risk, variance decompositions, and online-to-batch**:
   `mixturePredictor`, `empiricalNormSq`, `empiricalInner`, `empiricalRisk`, `empiricalVariance`,
   `populationRisk`, `populationL2Sq`, `populationVariance`, `progressiveMixture`, and
   `online_to_batch_excess_risk`.
2. **Localized priors and entropic complexities**: `tiltedPrior`, Donsker–Varadhan duality,
   automatic moment integrability (`integrable_mul_exp_neg_of_nonneg`), `globalEntropicComplexity`,
   `localEntropicComplexity`, derivative/integral identities, antitonicity, and free-energy bounds.
3. **PAC-Bayesian KL localization**: change-of-measure identities `toReal_klDiv_tilted_neg` and
   `toReal_klDiv_tilted_neg_sub` against localized priors $\pi_{-f}$.

## Main declarations

- `Papers.arxiv_2306_17151.mixturePredictor`, `Papers.arxiv_2306_17151.empiricalNormSq`,
  `Papers.arxiv_2306_17151.empiricalInner`, `Papers.arxiv_2306_17151.empiricalRisk`,
  `Papers.arxiv_2306_17151.empiricalVariance`, `Papers.arxiv_2306_17151.populationRisk`,
  `Papers.arxiv_2306_17151.populationL2Sq`, `Papers.arxiv_2306_17151.populationVariance`,
  `Papers.arxiv_2306_17151.progressiveMixture`,
  `Papers.arxiv_2306_17151.online_to_batch_excess_risk`.
- `Papers.arxiv_2306_17151.tiltedPrior`,
  `Papers.arxiv_2306_17151.sup_integral_sub_toReal_klDiv_eq_log_integral_exp`,
  `Papers.arxiv_2306_17151.integrable_mul_exp_neg_of_nonneg`,
  `Papers.arxiv_2306_17151.globalEntropicComplexity`,
  `Papers.arxiv_2306_17151.localEntropicComplexity`,
  `Papers.arxiv_2306_17151.hasDerivAt_mul_globalEntropicComplexity`,
  `Papers.arxiv_2306_17151.globalEntropicComplexity_eq_integral_localEntropicComplexity`,
  `Papers.arxiv_2306_17151.localEntropicComplexity_two_mul_le_globalEntropicComplexity_tilted`,
  `Papers.arxiv_2306_17151.globalEntropicComplexity_tilted_le_localEntropicComplexity`,
  `Papers.arxiv_2306_17151.toReal_klDiv_tilted_neg_sub`.

## Source correspondence

- Section 1 — `\label{eq:online-batch}`,
  `\label{eq:localvsglobalbound}`: `online_to_batch_excess_risk`, `progressiveMixture`,
  `populationRisk_progressiveMixture_le`, `tiltedPrior`, `globalEntropicComplexity`,
  `globalEntropicComplexity_eq_csInf`, `localEntropicComplexity`,
  `hasDerivAt_mul_globalEntropicComplexity`,
  `globalEntropicComplexity_eq_integral_localEntropicComplexity`,
  `globalEntropicComplexity_tilted_eq_integral_localEntropicComplexity`,
  `localEntropicComplexity_antitoneOn`, `localEntropicComplexity_le_globalEntropicComplexity`,
  `localEntropicComplexity_two_mul_le_globalEntropicComplexity_tilted`,
  `globalEntropicComplexity_tilted_le_localEntropicComplexity`.
- Section 1.3 — `\label{eq:empirical-risk}`: `mixturePredictor`,
  `empiricalNormSq`, `empiricalInner`, `empiricalRisk`, `populationRisk`, `populationL2Sq`,
  `populationVariance`.
- Appendix A.1 — `\label{eq:pacbayes}`, Lemma 1, `\label{eq:variance-identity}`:
  `sup_integral_sub_toReal_klDiv_eq_log_integral_exp`, `toReal_klDiv_tilted_neg`,
  `toReal_klDiv_tilted_neg_sub`, `empiricalVariance_eq_sub`,
  `empiricalVariance_add_empiricalNormSq_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2306_17151

/-! ### 1. Predictors, Empirical/Population Risk, Variance, and Online-to-Batch -/

section RiskAndVariance

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ]

/-- The **mixture predictor** $f_\rho(x) = \int_\Theta f_\theta(x)\,d\rho(\theta)$. -/
noncomputable def mixturePredictor (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) (x : 𝒳) : ℝ := ∫ θ, f θ x ∂ρ

/-- Defining formula for `mixturePredictor`. -/
theorem mixturePredictor_def (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) :
    mixturePredictor f ρ = fun x ↦ ∫ θ, f θ x ∂ρ := rfl

@[simp, grind =]
theorem mixturePredictor_apply (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) (x : 𝒳) :
    mixturePredictor f ρ x = ∫ θ, f θ x ∂ρ := rfl

/-- Evaluating `mixturePredictor` against the zero measure yields zero. -/
@[grind =]
theorem mixturePredictor_zero_measure (f : Θ → 𝒳 → ℝ) (x : 𝒳) :
    mixturePredictor f (0 : Measure Θ) x = 0 := by simp

/-- Evaluating `mixturePredictor` against a Dirac measure recovers the base predictor. -/
@[grind =]
theorem mixturePredictor_dirac [MeasurableSingletonClass Θ] (f : Θ → 𝒳 → ℝ) (θ₀ : Θ) (x : 𝒳) :
    mixturePredictor f (Measure.dirac θ₀) x = f θ₀ x := by simp

/-- The squared **empirical $L^2$ norm**
$\lVert g \rVert_n^2 = \frac{1}{n}\sum_{i=1}^n g(X_i)^2$. -/
noncomputable def empiricalNormSq {n : ℕ} (X : Fin n → 𝒳) (g : 𝒳 → ℝ) : ℝ :=
  (∑ i : Fin n, (g (X i)) ^ 2) / (n : ℝ)

/-- Defining formula for `empiricalNormSq`. -/
theorem empiricalNormSq_def {n : ℕ} (X : Fin n → 𝒳) (g : 𝒳 → ℝ) :
    empiricalNormSq X g = (∑ i : Fin n, (g (X i)) ^ 2) / (n : ℝ) := rfl

@[simp, grind =]
theorem empiricalNormSq_zero {n : ℕ} (X : Fin n → 𝒳) :
    empiricalNormSq X (fun _ ↦ 0) = 0 := by simp [empiricalNormSq_def]

/-- Nonnegativity of `empiricalNormSq`. -/
theorem empiricalNormSq_nonneg {n : ℕ} (X : Fin n → 𝒳) (g : 𝒳 → ℝ) :
    0 ≤ empiricalNormSq X g :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- Symmetry $\lVert g - h \rVert_n^2 = \lVert h - g \rVert_n^2$. -/
theorem empiricalNormSq_sub_comm {n : ℕ} (X : Fin n → 𝒳) (g h : 𝒳 → ℝ) :
    empiricalNormSq X (fun x ↦ g x - h x) = empiricalNormSq X (fun x ↦ h x - g x) := by
  have h_pt (i : Fin n) : (g (X i) - h (X i)) ^ 2 = (h (X i) - g (X i)) ^ 2 := by ring
  simp_rw [empiricalNormSq_def, h_pt]

/-- Measurability of $\theta \mapsto \lVert f_\theta - g \rVert_n^2$. -/
theorem measurable_empiricalNormSq_sub {n : ℕ} {X : Fin n → 𝒳} {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) (g : 𝒳 → ℝ) :
    Measurable (fun θ ↦ empiricalNormSq X (fun x ↦ f θ x - g x)) := by
  simp_rw [empiricalNormSq_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    ((hf i).sub measurable_const).pow_const 2).div measurable_const

/-- The **empirical inner product**
$\langle g, h \rangle_n = \frac{1}{n}\sum_{i=1}^n g(X_i)h(X_i)$. -/
noncomputable def empiricalInner {n : ℕ} (X : Fin n → 𝒳) (g h : 𝒳 → ℝ) : ℝ :=
  (∑ i : Fin n, g (X i) * h (X i)) / (n : ℝ)

/-- Defining formula for `empiricalInner`. -/
theorem empiricalInner_def {n : ℕ} (X : Fin n → 𝒳) (g h : 𝒳 → ℝ) :
    empiricalInner X g h = (∑ i : Fin n, g (X i) * h (X i)) / (n : ℝ) := rfl

/-- Symmetry of `empiricalInner`. -/
theorem empiricalInner_comm {n : ℕ} (X : Fin n → 𝒳) (g h : 𝒳 → ℝ) :
    empiricalInner X g h = empiricalInner X h g := by simp_rw [empiricalInner_def, mul_comm]

@[simp, grind =]
theorem empiricalInner_self {n : ℕ} (X : Fin n → 𝒳) (g : 𝒳 → ℝ) :
    empiricalInner X g g = empiricalNormSq X g := by
  simp_rw [empiricalInner_def, empiricalNormSq_def, sq]

/-- The **empirical risk** $R_n(g) = \frac{1}{n}\sum_{i=1}^n (g(X_i) - Y_i)^2$. -/
noncomputable def empiricalRisk {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → ℝ) (g : 𝒳 → ℝ) : ℝ :=
  (∑ i : Fin n, (g (X i) - Y i) ^ 2) / (n : ℝ)

/-- Defining formula for `empiricalRisk`. -/
theorem empiricalRisk_def {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → ℝ) (g : 𝒳 → ℝ) :
    empiricalRisk X Y g = (∑ i : Fin n, (g (X i) - Y i) ^ 2) / (n : ℝ) := rfl

/-- Nonnegativity of `empiricalRisk`. -/
theorem empiricalRisk_nonneg {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → ℝ) (g : 𝒳 → ℝ) :
    0 ≤ empiricalRisk X Y g :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- Measurability of $\theta \mapsto R_n(f_\theta)$ from coordinatewise measurability. -/
theorem measurable_empiricalRisk {n : ℕ} {X : Fin n → 𝒳} (Y : Fin n → ℝ) {f : Θ → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (fun θ ↦ f θ (X i))) :
    Measurable (fun θ ↦ empiricalRisk X Y (f θ)) := by
  simp_rw [empiricalRisk_def]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    ((hf i).sub measurable_const).pow_const 2).div measurable_const

/-- Coordinatewise $L^2(\rho)$ membership implies $\rho$-integrability of $R_n(f_\theta)$. -/
theorem integrable_empiricalRisk_of_memLp_two {n : ℕ} {X : Fin n → 𝒳} (Y : Fin n → ℝ)
    {f : Θ → 𝒳 → ℝ} {ρ : Measure Θ} [IsFiniteMeasure ρ]
    (hf : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 ρ) :
    Integrable (fun θ ↦ empiricalRisk X Y (f θ)) ρ := by
  simp_rw [empiricalRisk_def]
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    ((hf i).sub (memLp_const (Y i))).integrable_sq).div_const (n : ℝ)

/-- Conversely, $\rho$-integrability of $R_n(f_\theta)$ on a finite measure space implies
`MemLp (fun θ ↦ f θ (X i)) 2 ρ` for each $i : \mathrm{Fin}\,n$. -/
theorem memLp_two_of_integrable_empiricalRisk {n : ℕ} {X : Fin n → 𝒳} {Y : Fin n → ℝ}
    {f : Θ → 𝒳 → ℝ} {ρ : Measure Θ} [IsFiniteMeasure ρ]
    (h_int : Integrable (fun θ ↦ empiricalRisk X Y (f θ)) ρ)
    (hf_meas : ∀ i, AEStronglyMeasurable (fun θ ↦ f θ (X i)) ρ) (i : Fin n) :
    MemLp (fun θ ↦ f θ (X i)) 2 ρ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have h_sub_int : Integrable (fun θ ↦ (f θ (X i) - Y i) ^ 2) ρ :=
    (h_int.const_mul (n : ℝ)).mono' (((hf_meas i).sub aestronglyMeasurable_const).pow 2)
      (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), empiricalRisk_def, mul_div_cancel₀ _ hn_pos.ne']
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (f θ (X j) - Y j)) (Finset.mem_univ i))
  refine (memLp_two_iff_integrable_sq (hf_meas i)).mpr
    (((h_sub_int.const_mul 2).add (integrable_const (2 * (Y i) ^ 2))).mono'
      ((hf_meas i).pow 2) (.of_forall fun θ ↦ ?_))
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (f θ (X i) - Y i - Y i)]

/-- Equivalence between $\rho$-integrability of $R_n(f_\theta)$ and coordinatewise $L^2(\rho)$
membership on a finite measure space. -/
theorem integrable_empiricalRisk_iff_forall_memLp_two {n : ℕ} {X : Fin n → 𝒳} {Y : Fin n → ℝ}
    {f : Θ → 𝒳 → ℝ} {ρ : Measure Θ} [IsFiniteMeasure ρ]
    (hf_meas : ∀ i, AEStronglyMeasurable (fun θ ↦ f θ (X i)) ρ) :
    Integrable (fun θ ↦ empiricalRisk X Y (f θ)) ρ ↔
      ∀ i : Fin n, MemLp (fun θ ↦ f θ (X i)) 2 ρ :=
  ⟨fun h i ↦ memLp_two_of_integrable_empiricalRisk h hf_meas i,
    integrable_empiricalRisk_of_memLp_two Y⟩

/-- The **empirical variance**
$V_n(\rho) = \int_\Theta \lVert f_\theta - f_\rho \rVert_n^2\,d\rho$. -/
noncomputable def empiricalVariance {n : ℕ} (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) : ℝ :=
  ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f ρ x) ∂ρ

/-- Defining formula for `empiricalVariance`. -/
theorem empiricalVariance_def {n : ℕ} (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) :
    empiricalVariance X f ρ =
      ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f ρ x) ∂ρ := rfl

/-- Nonnegativity of `empiricalVariance`. -/
theorem empiricalVariance_nonneg {n : ℕ} (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) :
    0 ≤ empiricalVariance X f ρ :=
  integral_nonneg fun _ ↦ empiricalNormSq_nonneg X _

@[simp, grind =]
theorem empiricalVariance_dirac [MeasurableSingletonClass Θ] {n : ℕ} (X : Fin n → 𝒳)
    (f : Θ → 𝒳 → ℝ) (θ₀ : Θ) :
    empiricalVariance X f (Measure.dirac θ₀) = 0 := by simp [empiricalVariance_def]

/-- Bias–variance expansion around an arbitrary constant $c$:
$\int_\Theta (u(\theta) - c)^2\,d\rho = \int_\Theta (u(\theta) - \int u\,d\rho)^2\,d\rho +
(\int u\,d\rho - c)^2$. -/
theorem integral_sub_sq_eq_add_sq {ρ : Measure Θ} [IsProbabilityMeasure ρ] {u : Θ → ℝ}
    (hu : MemLp u 2 ρ) (c : ℝ) :
    ∫ θ, (u θ - c) ^ 2 ∂ρ = (∫ θ, (u θ - ∫ ϑ, u ϑ ∂ρ) ^ 2 ∂ρ) + ((∫ ϑ, u ϑ ∂ρ) - c) ^ 2 := by
  set m := ∫ ϑ, u ϑ ∂ρ
  have hu₁ : Integrable u ρ := hu.integrable one_le_two
  have hu_m2 : Integrable (fun θ ↦ (u θ - m) ^ 2) ρ := (hu.sub (memLp_const m)).integrable_sq
  have h_cross : Integrable (fun θ ↦ 2 * (m - c) * (u θ - m)) ρ :=
    (hu₁.sub (integrable_const m)).const_mul (2 * (m - c))
  have h_pt (θ : Θ) :
      (u θ - c) ^ 2 = ((u θ - m) ^ 2 + 2 * (m - c) * (u θ - m)) + (m - c) ^ 2 := by ring
  simp_rw [h_pt]
  rw [integral_add (f := fun θ ↦ (u θ - m) ^ 2 + 2 * (m - c) * (u θ - m))
      (hu_m2.add h_cross) (integrable_const _),
    integral_add hu_m2 h_cross, integral_const_mul, integral_sub hu₁ (integrable_const m)]
  simp [m]

/-- **Empirical variance risk decomposition**:
$\int_\Theta R_n(f_\theta)\,d\rho(\theta) - R_n(f_\rho) = V_n(\rho)$. -/
theorem empiricalVariance_eq_sub {n : ℕ} (X : Fin n → 𝒳) (Y : Fin n → ℝ) (f : Θ → 𝒳 → ℝ)
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] (hf : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 ρ) :
    (∫ θ, empiricalRisk X Y (f θ) ∂ρ) - empiricalRisk X Y (mixturePredictor f ρ) =
      empiricalVariance X f ρ := by
  simp_rw [empiricalVariance_def, empiricalRisk_def, empiricalNormSq_def, integral_div]
  rw [integral_finsetSum Finset.univ (f := fun i θ ↦ (f θ (X i) - Y i) ^ 2) (fun i _ ↦
        ((hf i).sub (memLp_const (Y i))).integrable_sq),
    integral_finsetSum Finset.univ
      (f := fun i θ ↦ (f θ (X i) - mixturePredictor f ρ (X i)) ^ 2) (fun i _ ↦
        ((hf i).sub (memLp_const (mixturePredictor f ρ (X i)))).integrable_sq),
    ← sub_div, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sub_sq_eq_add_sq (hf i) (Y i), mixturePredictor_apply, add_sub_cancel_right]

/-- **Empirical bias–variance identity**:
$V_n(\rho) + \lVert f_\rho - g \rVert_n^2 = \int_\Theta \lVert f_\theta - g \rVert_n^2\,d\rho$. -/
theorem empiricalVariance_add_empiricalNormSq_eq {n : ℕ} (X : Fin n → 𝒳) (f : Θ → 𝒳 → ℝ)
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] (hf : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 ρ)
    (g : 𝒳 → ℝ) :
    empiricalVariance X f ρ + empiricalNormSq X (fun x ↦ mixturePredictor f ρ x - g x) =
      ∫ θ, empiricalNormSq X (fun x ↦ f θ x - g x) ∂ρ := by
  simp_rw [empiricalVariance_def, empiricalNormSq_def, integral_div]
  rw [integral_finsetSum Finset.univ
      (f := fun i θ ↦ (f θ (X i) - mixturePredictor f ρ (X i)) ^ 2) (fun i _ ↦
        ((hf i).sub (memLp_const (mixturePredictor f ρ (X i)))).integrable_sq),
    integral_finsetSum Finset.univ (f := fun i θ ↦ (f θ (X i) - g (X i)) ^ 2) (fun i _ ↦
      ((hf i).sub (memLp_const (g (X i)))).integrable_sq),
    ← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (integral_sub_sq_eq_add_sq (hf i) (g (X i))).symm

/-- Specialization of `empiricalVariance_add_empiricalNormSq_eq` to $g = f_\gamma$. -/
theorem empiricalVariance_add_empiricalNormSq_mixturePredictor_eq {n : ℕ} (X : Fin n → 𝒳)
    (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (hf : ∀ i, MemLp (fun θ ↦ f θ (X i)) 2 ρ) (γ : Measure Θ) :
    empiricalVariance X f ρ +
        empiricalNormSq X (fun x ↦ mixturePredictor f ρ x - mixturePredictor f γ x) =
      ∫ θ, empiricalNormSq X (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ :=
  empiricalVariance_add_empiricalNormSq_eq X f ρ hf (mixturePredictor f γ)

/-- The **population risk** $R(g) = \int_{\mathcal{X} \times \mathbb{R}} (g(x) - y)^2\,dP(x,y)$. -/
noncomputable def populationRisk [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (g : 𝒳 → ℝ) : ℝ :=
  ∫ z, (g z.1 - z.2) ^ 2 ∂P

/-- Defining formula for `populationRisk`. -/
theorem populationRisk_def [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (g : 𝒳 → ℝ) :
    populationRisk P g = ∫ z, (g z.1 - z.2) ^ 2 ∂P := rfl

/-- Nonnegativity of `populationRisk`. -/
theorem populationRisk_nonneg [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (g : 𝒳 → ℝ) :
    0 ≤ populationRisk P g := integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =]
theorem populationRisk_zero_measure [MeasurableSpace 𝒳] (g : 𝒳 → ℝ) :
    populationRisk (0 : Measure (𝒳 × ℝ)) g = 0 := by simp [populationRisk_def]

/-- The squared **population $L^2(P_X)$ norm** $\lVert g \rVert_2^2 = \int g(x)^2\,dP(x,y)$. -/
noncomputable def populationL2Sq [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (g : 𝒳 → ℝ) : ℝ :=
  ∫ z, (g z.1) ^ 2 ∂P

/-- Defining formula for `populationL2Sq`. -/
theorem populationL2Sq_def [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (g : 𝒳 → ℝ) :
    populationL2Sq P g = ∫ z, (g z.1) ^ 2 ∂P := rfl

/-- Nonnegativity of `populationL2Sq`. -/
theorem populationL2Sq_nonneg [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (g : 𝒳 → ℝ) :
    0 ≤ populationL2Sq P g := integral_nonneg fun _ ↦ sq_nonneg _

@[simp, grind =]
theorem populationL2Sq_zero [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) :
    populationL2Sq P (fun _ ↦ 0) = 0 := by simp [populationL2Sq_def]

/-- Symmetry of squared population $L^2$ distance. -/
theorem populationL2Sq_sub_comm [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ)) (g h : 𝒳 → ℝ) :
    populationL2Sq P (fun x ↦ g x - h x) = populationL2Sq P (fun x ↦ h x - g x) := by
  have h_pt (z : 𝒳 × ℝ) : (g z.1 - h z.1) ^ 2 = (h z.1 - g z.1) ^ 2 := by ring
  simp_rw [populationL2Sq_def, h_pt]

/-- The **population variance**
$V(\rho) = \int_\Theta \lVert f_\theta - f_\rho \rVert_2^2\,d\rho$. -/
noncomputable def populationVariance [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ))
    (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) : ℝ :=
  ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f ρ x) ∂ρ

/-- Defining formula for `populationVariance`. -/
theorem populationVariance_def [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ))
    (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) :
    populationVariance P f ρ =
      ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f ρ x) ∂ρ := rfl

/-- Nonnegativity of `populationVariance`. -/
theorem populationVariance_nonneg [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℝ))
    (f : Θ → 𝒳 → ℝ) (ρ : Measure Θ) :
    0 ≤ populationVariance P f ρ := integral_nonneg fun _ ↦ populationL2Sq_nonneg P _

private lemma memLp_two_mixturePredictor [MeasurableSpace 𝒳] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] {f : Θ → 𝒳 → ℝ} {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hf : MemLp (fun p : Θ × (𝒳 × ℝ) ↦ f p.1 p.2.1) 2 (ρ.prod P)) :
    MemLp (fun z : 𝒳 × ℝ ↦ mixturePredictor f ρ z.1) 2 P := by
  have hf_int := hf.integrable one_le_two
  have hf_sq := hf.integrable_sq
  have h_meas : AEStronglyMeasurable (fun z : 𝒳 × ℝ ↦ mixturePredictor f ρ z.1) P := by
    simpa only [mixturePredictor_apply] using hf_int.integral_prod_right.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq h_meas).mpr
    (hf_sq.integral_prod_right.mono' (h_meas.pow 2) ?_)
  filter_upwards [hf_int.prod_left_ae, hf_sq.prod_left_ae] with z hz_int hz_sq
  rw [Real.norm_of_nonneg (sq_nonneg _), mixturePredictor_apply]
  have h0 := integral_sub_sq_eq_add_sq
    ((memLp_two_iff_integrable_sq hz_int.aestronglyMeasurable).mpr hz_sq) 0
  simp only [sub_zero] at h0
  linarith [integral_nonneg (μ := ρ) fun θ ↦ sq_nonneg (f θ z.1 - ∫ ϑ, f ϑ z.1 ∂ρ)]

/-- **Population bias–variance identity**:
$V(\rho) + \lVert f_\rho - g \rVert_2^2 = \int_\Theta \lVert f_\theta - g \rVert_2^2\,d\rho$. -/
theorem populationVariance_add_populationL2Sq_eq [MeasurableSpace 𝒳] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] {f : Θ → 𝒳 → ℝ} {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hf : MemLp (fun p : Θ × (𝒳 × ℝ) ↦ f p.1 p.2.1) 2 (ρ.prod P)) {g : 𝒳 → ℝ}
    (hg : MemLp (fun z : 𝒳 × ℝ ↦ g z.1) 2 P) :
    populationVariance P f ρ + populationL2Sq P (fun x ↦ mixturePredictor f ρ x - g x) =
      ∫ θ, populationL2Sq P (fun x ↦ f θ x - g x) ∂ρ := by
  have hmix := memLp_two_mixturePredictor hf
  have h_int_var : Integrable (fun p : Θ × (𝒳 × ℝ) ↦
      (f p.1 p.2.1 - mixturePredictor f ρ p.2.1) ^ 2) (ρ.prod P) :=
    (hf.sub (hmix.comp_snd ρ)).integrable_sq
  have h_int_rhs : Integrable (fun p : Θ × (𝒳 × ℝ) ↦
      (f p.1 p.2.1 - g p.2.1) ^ 2) (ρ.prod P) :=
    (hf.sub (hg.comp_snd ρ)).integrable_sq
  have h1 : populationVariance P f ρ =
      ∫ z, (∫ θ, (f θ z.1 - mixturePredictor f ρ z.1) ^ 2 ∂ρ) ∂P :=
    (integral_prod _ h_int_var).symm.trans (integral_prod_symm _ h_int_var)
  have h2 : ∫ θ, populationL2Sq P (fun x ↦ f θ x - g x) ∂ρ =
      ∫ z, (∫ θ, (f θ z.1 - g z.1) ^ 2 ∂ρ) ∂P :=
    (integral_prod _ h_int_rhs).symm.trans (integral_prod_symm _ h_int_rhs)
  have h_add : ∫ z, (∫ θ, (f θ z.1 - mixturePredictor f ρ z.1) ^ 2 ∂ρ) ∂P +
      ∫ z, (mixturePredictor f ρ z.1 - g z.1) ^ 2 ∂P =
      ∫ z, ((∫ θ, (f θ z.1 - mixturePredictor f ρ z.1) ^ 2 ∂ρ) +
        (mixturePredictor f ρ z.1 - g z.1) ^ 2) ∂P :=
    (integral_add h_int_var.integral_prod_right (hmix.sub hg).integrable_sq).symm
  rw [h1, h2, populationL2Sq_def, h_add]
  refine integral_congr_ae ?_
  filter_upwards [(hf.integrable one_le_two).prod_left_ae, hf.integrable_sq.prod_left_ae] with
    z hz_int hz_sq
  exact (integral_sub_sq_eq_add_sq
    ((memLp_two_iff_integrable_sq hz_int.aestronglyMeasurable).mpr hz_sq) (g z.1)).symm

/-- Specialization of `populationVariance_add_populationL2Sq_eq` to $g = f_\gamma$. -/
theorem populationVariance_add_populationL2Sq_mixturePredictor_eq [MeasurableSpace 𝒳]
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] {f : Θ → 𝒳 → ℝ}
    {ρ γ : Measure Θ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure γ]
    (hfρ : MemLp (fun p : Θ × (𝒳 × ℝ) ↦ f p.1 p.2.1) 2 (ρ.prod P))
    (hfγ : MemLp (fun p : Θ × (𝒳 × ℝ) ↦ f p.1 p.2.1) 2 (γ.prod P)) :
    populationVariance P f ρ +
        populationL2Sq P (fun x ↦ mixturePredictor f ρ x - mixturePredictor f γ x) =
      ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ :=
  populationVariance_add_populationL2Sq_eq hfρ (memLp_two_mixturePredictor hfγ)

/-- **Population variance risk decomposition**:
$\int_\Theta R(f_\theta)\,d\rho(\theta) - R(f_\rho) = V(\rho)$. -/
theorem populationVariance_eq_sub [MeasurableSpace 𝒳] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] {f : Θ → 𝒳 → ℝ} {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hf : MemLp (fun p : Θ × (𝒳 × ℝ) ↦ f p.1 p.2.1) 2 (ρ.prod P))
    (hY : MemLp Prod.snd 2 P) :
    (∫ θ, populationRisk P (f θ) ∂ρ) - populationRisk P (mixturePredictor f ρ) =
      populationVariance P f ρ := by
  have hmix := memLp_two_mixturePredictor hf
  have h_int_risk : Integrable (fun p : Θ × (𝒳 × ℝ) ↦ (f p.1 p.2.1 - p.2.2) ^ 2) (ρ.prod P) :=
    (hf.sub (hY.comp_snd ρ)).integrable_sq
  have h_int_var : Integrable (fun p : Θ × (𝒳 × ℝ) ↦
      (f p.1 p.2.1 - mixturePredictor f ρ p.2.1) ^ 2) (ρ.prod P) :=
    (hf.sub (hmix.comp_snd ρ)).integrable_sq
  have h1 : ∫ θ, populationRisk P (f θ) ∂ρ = ∫ z, (∫ θ, (f θ z.1 - z.2) ^ 2 ∂ρ) ∂P :=
    (integral_prod _ h_int_risk).symm.trans (integral_prod_symm _ h_int_risk)
  have h2 : populationVariance P f ρ =
      ∫ z, (∫ θ, (f θ z.1 - mixturePredictor f ρ z.1) ^ 2 ∂ρ) ∂P :=
    (integral_prod _ h_int_var).symm.trans (integral_prod_symm _ h_int_var)
  have h_sub : ∫ z, (∫ θ, (f θ z.1 - z.2) ^ 2 ∂ρ) ∂P -
      ∫ z, (mixturePredictor f ρ z.1 - z.2) ^ 2 ∂P =
      ∫ z, ((∫ θ, (f θ z.1 - z.2) ^ 2 ∂ρ) - (mixturePredictor f ρ z.1 - z.2) ^ 2) ∂P :=
    (integral_sub h_int_risk.integral_prod_right (hmix.sub hY).integrable_sq).symm
  rw [h1, h2, populationRisk_def, h_sub]
  refine integral_congr_ae ?_
  filter_upwards [(hf.integrable one_le_two).prod_left_ae, hf.integrable_sq.prod_left_ae] with
    z hz_int hz_sq
  rw [integral_sub_sq_eq_add_sq
    ((memLp_two_iff_integrable_sq hz_int.aestronglyMeasurable).mpr hz_sq) z.2,
    mixturePredictor_apply, add_sub_cancel_right]

/-- Bounded jointly measurable predictors belong to $L^2(\rho \otimes P)$ on finite measures. -/
theorem memLp_two_uncurry_of_bounded [MeasurableSpace 𝒳] {P : Measure (𝒳 × ℝ)} [IsFiniteMeasure P]
    {f : Θ → 𝒳 → ℝ} {ρ : Measure Θ} [IsFiniteMeasure ρ]
    (hf_meas : Measurable (Function.uncurry f)) {b : ℝ} (hb : ∀ θ x, |f θ x| ≤ b) :
    MemLp (fun p : Θ × (𝒳 × ℝ) ↦ f p.1 p.2.1) 2 (ρ.prod P) := by
  have hm : Measurable (fun p : Θ × (𝒳 × ℝ) ↦ f p.1 p.2.1) :=
    hf_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    (Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (b ^ 2) (.of_forall fun p ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb p.1 p.2.1) 2

/-- Specialization of `populationVariance_add_populationL2Sq_mixturePredictor_eq` to uniformly
bounded jointly measurable predictors $|f_\theta(x)| \le b$. -/
theorem populationVariance_add_populationL2Sq_of_bounded [MeasurableSpace 𝒳]
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P] {f : Θ → 𝒳 → ℝ}
    {ρ γ : Measure Θ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure γ]
    (hf_meas : Measurable (Function.uncurry f)) {b : ℝ} (hb : ∀ θ x, |f θ x| ≤ b) :
    populationVariance P f ρ +
        populationL2Sq P (fun x ↦ mixturePredictor f ρ x - mixturePredictor f γ x) =
      ∫ θ, populationL2Sq P (fun x ↦ f θ x - mixturePredictor f γ x) ∂ρ :=
  populationVariance_add_populationL2Sq_mixturePredictor_eq
    (memLp_two_uncurry_of_bounded hf_meas hb) (memLp_two_uncurry_of_bounded hf_meas hb)

/-- Specialization of `populationVariance_eq_sub` to uniformly bounded predictors $|f_\theta(x)|
\le b$ and almost surely bounded responses $|Y| \le b$. -/
theorem populationVariance_eq_sub_of_bounded [MeasurableSpace 𝒳] {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] {f : Θ → 𝒳 → ℝ} {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    (hf_meas : Measurable (Function.uncurry f)) {b : ℝ} (hb : ∀ θ x, |f θ x| ≤ b)
    (hY : ∀ᵐ z ∂P, |z.2| ≤ b) :
    (∫ θ, populationRisk P (f θ) ∂ρ) - populationRisk P (mixturePredictor f ρ) =
      populationVariance P f ρ := by
  refine populationVariance_eq_sub (memLp_two_uncurry_of_bounded hf_meas hb)
    ((memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr
      (Integrable.of_bound (measurable_snd.pow_const 2).aestronglyMeasurable (b ^ 2) ?_))
  filter_upwards [hY] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hz 2

end RiskAndVariance

section OnlineToBatch

/-- The **progressive mixture** predictor $\bar{f}_n(x) = \frac{1}{n+1}\sum_{i=0}^n g_i(x)$. -/
noncomputable def progressiveMixture {𝒳 : Type*} {n : ℕ} (g : Fin (n + 1) → 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  (∑ i : Fin (n + 1), g i x) / (n + 1 : ℝ)

/-- Defining formula for `progressiveMixture`. -/
theorem progressiveMixture_def {𝒳 : Type*} {n : ℕ} (g : Fin (n + 1) → 𝒳 → ℝ) :
    progressiveMixture g = fun x ↦ (∑ i : Fin (n + 1), g i x) / (n + 1 : ℝ) := rfl

@[simp, grind =]
theorem progressiveMixture_apply {𝒳 : Type*} {n : ℕ} (g : Fin (n + 1) → 𝒳 → ℝ) (x : 𝒳) :
    progressiveMixture g x = (∑ i : Fin (n + 1), g i x) / (n + 1 : ℝ) := rfl

/-- **Convexity (Jensen) risk bound for `progressiveMixture`**:
$R(\bar{f}_n) \le \frac{1}{n+1}\sum_{i=0}^n R(g_i)$. -/
theorem populationRisk_progressiveMixture_le {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}
    (P : Measure (𝒳 × ℝ)) {g : Fin (n + 1) → 𝒳 → ℝ} (hg_meas : ∀ i, Measurable (g i))
    (hg_int : ∀ i, Integrable (fun z ↦ (g i z.1 - z.2) ^ 2) P) :
    populationRisk P (progressiveMixture g) ≤
      (∑ i : Fin (n + 1), populationRisk P (g i)) / (n + 1 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h_pt (z : 𝒳 × ℝ) :
      (progressiveMixture g z.1 - z.2) ^ 2 ≤
        (∑ i : Fin (n + 1), (g i z.1 - z.2) ^ 2) / (n + 1 : ℝ) := by
    have h_diff : progressiveMixture g z.1 - z.2 =
        (∑ i : Fin (n + 1), (g i z.1 - z.2)) / (n + 1 : ℝ) := by
      rw [progressiveMixture_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; field_simp
    rw [h_diff, div_pow, div_le_iff₀ (sq_pos_of_pos hn_pos),
      div_mul_eq_mul_div, mul_div_assoc, sq ((n : ℝ) + 1), mul_div_cancel_left₀ _ hn_pos.ne']
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
      mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ g i z.1 - z.2)
  have h_rhs_int := (integrable_finsetSum Finset.univ fun i _ ↦ hg_int i).div_const ((n + 1 : ℝ))
  have h_lhs_int := h_rhs_int.mono'
    ((((Finset.measurable_sum Finset.univ fun i _ ↦
      (hg_meas i).comp measurable_fst).div measurable_const).sub
      measurable_snd).pow_const 2).aestronglyMeasurable
    (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h_pt z)
  rw [populationRisk_def]
  exact (integral_mono h_lhs_int h_rhs_int h_pt).trans_eq
    (by rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hg_int i]; rfl)

/-- **Online-to-batch conversion identity**: for mutually independent observations
$Z_0, \dots, Z_n$ with common probability law $P$ under $\mu$, adapted predictors $\widehat{f}_i$,
and a reference predictor $f_{\mathrm{ref}}$,
$\frac{1}{n+1}\sum_{i=0}^n \mathbb{E}[R(\widehat{f}_i)] - R(f_{\mathrm{ref}}) =
\mathbb{E}\!\left[\frac{1}{n+1}\sum_{i=0}^n (\widehat{f}_i(X_i) - Y_i)^2 -
\frac{1}{n+1}\sum_{i=0}^n (f_{\mathrm{ref}}(X_i) - Y_i)^2\right]$. -/
theorem online_to_batch_excess_risk {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {n : ℕ} {μ : Measure Ω} {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {Z : Fin (n + 1) → Ω → 𝒳 × ℝ} (h_indep : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    (hZ_law : ∀ i, HasLaw (Z i) P μ)
    (fHat : (i : Fin (n + 1)) → (Fin i.val → 𝒳 × ℝ) → 𝒳 → ℝ)
    (hfHat_meas : ∀ i, Measurable (fun p : (Fin i.val → 𝒳 × ℝ) × (𝒳 × ℝ) ↦ fHat i p.1 p.2.1))
    (hfHat_int : ∀ i : Fin (n + 1), Integrable (fun ω ↦
      (fHat i (fun j ↦ Z ⟨j.1, j.2.trans i.2⟩ ω) (Z i ω).1 - (Z i ω).2) ^ 2) μ)
    {fRef : 𝒳 → ℝ} (hfRef_meas : Measurable fRef)
    (hfRef_int : Integrable (fun z : 𝒳 × ℝ ↦ (fRef z.1 - z.2) ^ 2) P) :
    (∑ i : Fin (n + 1), ∫ ω,
        populationRisk P (fHat i (fun j ↦ Z ⟨j.1, j.2.trans i.2⟩ ω)) ∂μ) / (n + 1 : ℝ) -
        populationRisk P fRef =
      ∫ ω, ((∑ i : Fin (n + 1),
          (fHat i (fun j ↦ Z ⟨j.1, j.2.trans i.2⟩ ω) (Z i ω).1 - (Z i ω).2) ^ 2) / (n + 1 : ℝ) -
        (∑ i : Fin (n + 1), (fRef (Z i ω).1 - (Z i ω).2) ^ 2) / (n + 1 : ℝ)) ∂μ := by
  have : IsProbabilityMeasure μ := (hZ_law 0).isProbabilityMeasure
  have h_step (i : Fin (n + 1)) :
      ∫ ω, populationRisk P (fHat i (fun j ↦ Z ⟨j.1, j.2.trans i.2⟩ ω)) ∂μ =
        ∫ ω, (fHat i (fun j ↦ Z ⟨j.1, j.2.trans i.2⟩ ω) (Z i ω).1 - (Z i ω).2) ^ 2 ∂μ := by
    let S : Set (Fin (n + 1)) := {k | k.1 < i.1}
    let T : Set (Fin (n + 1)) := {i}
    let hist : Ω → Fin i.val → 𝒳 × ℝ := fun ω j ↦ Z ⟨j.1, j.2.trans i.2⟩ ω
    have h_hist_meas : Measurable hist := Measurable.of_eval fun _ ↦ hZ_meas _
    have h_ind : hist ⟂ᵢ[μ] Z i := by
      have h1 : hist = (fun (g : S → 𝒳 × ℝ) (j : Fin i.val) ↦
          g ⟨⟨j.1, j.2.trans i.2⟩, j.2⟩) ∘ (fun ω (k : S) ↦ Z k ω) := rfl
      have h2 : Z i = (fun g : T → 𝒳 × ℝ ↦ g ⟨i, rfl⟩) ∘ (fun ω (k : T) ↦ Z k ω) := rfl
      rw [h1, h2]
      exact (h_indep.indepFun_set S T (Set.disjoint_singleton_right.mpr (lt_irrefl i.1))
        hZ_meas).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _) (measurable_pi_apply _)
    have h_prod_law : HasLaw (fun ω ↦ (hist ω, Z i ω)) ((μ.map hist).prod P) μ :=
      h_ind.hasLaw_prod (hasLaw_map h_hist_meas.aemeasurable) (hZ_law i)
    let loss : (Fin i.val → 𝒳 × ℝ) × (𝒳 × ℝ) → ℝ := fun p ↦ (fHat i p.1 p.2.1 - p.2.2) ^ 2
    have h_loss_meas : Measurable loss :=
      ((hfHat_meas i).sub (measurable_snd.comp measurable_snd)).pow_const 2
    have h_loss_prod_int : Integrable loss ((μ.map hist).prod P) := by
      rw [← h_prod_law.map_eq, integrable_map_measure h_loss_meas.aestronglyMeasurable
        h_prod_law.aemeasurable]; exact hfHat_int i
    have : IsProbabilityMeasure (μ.map hist) :=
      (Measure.isProbabilityMeasure_map_iff h_hist_meas.aemeasurable).mpr inferInstance
    symm
    exact (h_prod_law.integral_comp h_loss_meas.aestronglyMeasurable).trans
      ((integral_prod loss h_loss_prod_int).trans (by
        rw [integral_map h_hist_meas.aemeasurable
          h_loss_prod_int.integral_prod_left.aestronglyMeasurable]; rfl))
  have h_ref_int_step (i : Fin (n + 1)) := (hZ_law i).integrable_fun_comp hfRef_int
  have h_ref_step (i : Fin (n + 1)) :
      ∫ ω, (fRef (Z i ω).1 - (Z i ω).2) ^ 2 ∂μ = populationRisk P fRef :=
    (hZ_law i).integral_comp
      (((hfRef_meas.comp measurable_fst).sub measurable_snd).pow_const 2).aestronglyMeasurable
  rw [integral_sub
      ((integrable_finsetSum Finset.univ fun i _ ↦ hfHat_int i).div_const ((n + 1 : ℝ)))
      ((integrable_finsetSum Finset.univ fun i _ ↦ h_ref_int_step i).div_const ((n + 1 : ℝ))),
    integral_div, integral_div, integral_finsetSum Finset.univ (fun i _ ↦ hfHat_int i),
    integral_finsetSum Finset.univ (fun i _ ↦ h_ref_int_step i)]
  simp_rw [h_step, h_ref_step]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)]

end OnlineToBatch

/-! ### 2. Localized Priors, Donsker–Varadhan Duality, and Entropic Complexities -/

section EntropicComplexities

variable {Θ : Type*} [MeasurableSpace Θ]

/-- The **exponentially tilted (localized) prior** $\pi_h = e^h \pi / \langle \pi, e^h \rangle$, so
$\pi_{-f}$ is `tiltedPrior π (fun θ ↦ -f θ) = π.tilted (-f)`. -/
noncomputable def tiltedPrior (π : Measure Θ) (h : Θ → ℝ) : Measure Θ := π.tilted h

/-- Defining formula for `tiltedPrior`. -/
theorem tiltedPrior_def (π : Measure Θ) (h : Θ → ℝ) : tiltedPrior π h = π.tilted h := rfl

@[simp, grind =]
theorem tiltedPrior_zero (π : Measure Θ) [IsProbabilityMeasure π] : tiltedPrior π 0 = π := by
  simp [tiltedPrior_def]

/-- Bridge identifying `π.tilted (fun θ ↦ -β * R θ)` with `MeasureTheory.gibbsMeasure π β R`. -/
theorem tilted_neg_mul_eq_gibbsMeasure (π : Measure Θ) (β : ℝ) (R : Θ → ℝ) :
    π.tilted (fun θ ↦ -β * R θ) = MeasureTheory.gibbsMeasure π β R := by
  simp_rw [MeasureTheory.gibbsMeasure_def, neg_mul]

/-- Bridge identifying `tiltedPrior π (fun θ ↦ -β * R θ)` with
`MeasureTheory.gibbsMeasure π β R`. -/
theorem tiltedPrior_neg_mul_eq_gibbsMeasure (π : Measure Θ) (β : ℝ) (R : Θ → ℝ) :
    tiltedPrior π (fun θ ↦ -β * R θ) = MeasureTheory.gibbsMeasure π β R :=
  tilted_neg_mul_eq_gibbsMeasure π β R

/-- **Donsker–Varadhan variational inequality**:
$\int_\Theta h\,d\rho - D_{\mathrm{KL}}(\rho \Vert \pi) \le \log \int_\Theta e^h\,d\pi$. -/
theorem integral_sub_toReal_klDiv_le_log_integral_exp {π ρ : Measure Θ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] {h : Θ → ℝ}
    (hh_ρ : Integrable h ρ) (hh_exp : Integrable (fun θ ↦ Real.exp (h θ)) π)
    (hkl : klDiv ρ π ≠ ⊤) :
    ∫ θ, h θ ∂ρ - (klDiv ρ π).toReal ≤ Real.log (∫ θ, Real.exp (h θ) ∂π) := by
  linarith [(ENNReal.ofReal_le_iff_le_toReal hkl).mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hh_ρ hh_exp)]

/-- **Donsker–Varadhan variational principle (`IsGreatest` form)** for general integrable tilts. -/
theorem isGreatest_integral_sub_toReal_klDiv_of_integrable {π : Measure Θ}
    [IsProbabilityMeasure π] {h : Θ → ℝ}
    (hh_exp : Integrable (fun θ ↦ Real.exp (h θ)) π) (hh_tilt : Integrable h (π.tilted h)) :
    IsGreatest
      ((fun ρ : Measure Θ ↦ ∫ θ, h θ ∂ρ - (klDiv ρ π).toReal) ''
        {ρ : Measure Θ | IsProbabilityMeasure ρ ∧ Integrable h ρ ∧ klDiv ρ π ≠ ⊤})
      (Real.log (∫ θ, Real.exp (h θ) ∂π)) := by
  have hZ : Integrable (fun θ ↦ Real.exp (-(1 * (-h) θ))) π := by simpa using hh_exp
  have hg_eq : gibbsMeasure π 1 (-h) = π.tilted h := gibbsMeasure_one_neg π h
  have hHg : Integrable (-h) (gibbsMeasure π 1 (-h)) := hg_eq ▸ hh_tilt.neg
  have hkl_t : klDiv (π.tilted h) π ≠ ⊤ := hg_eq ▸ klDiv_gibbsMeasure_self_ne_top hZ hHg
  have h_att : ∫ θ, h θ ∂(π.tilted h) - (klDiv (π.tilted h) π).toReal =
      Real.log (∫ θ, Real.exp (h θ) ∂π) := by
    have hself := toReal_klDiv_gibbsMeasure_self hZ hHg
    rw [hg_eq, logPartition_def, gibbsPartition_def] at hself
    simp only [Pi.neg_apply, one_mul, neg_neg, integral_neg] at hself; linarith
  refine ⟨⟨π.tilted h, ⟨isProbabilityMeasure_tilted hh_exp, hh_tilt, hkl_t⟩, h_att⟩, ?_⟩
  rintro _ ⟨ρ, ⟨hρ, hh_ρ, hkl_ρ⟩, rfl⟩
  have : IsProbabilityMeasure ρ := hρ
  exact integral_sub_toReal_klDiv_le_log_integral_exp hh_ρ hh_exp hkl_ρ

/-- **Donsker–Varadhan variational formula (`sSup` form)** for bounded measurable potentials. -/
theorem sup_integral_sub_toReal_klDiv_eq_log_integral_exp {π : Measure Θ}
    [IsProbabilityMeasure π] {h : Θ → ℝ} (hh : Measurable h) (hC : ∃ C, ∀ θ, |h θ| ≤ C) :
    sSup ((fun ρ : Measure Θ ↦ ∫ θ, h θ ∂ρ - (klDiv ρ π).toReal) ''
      {ρ : Measure Θ | IsProbabilityMeasure ρ ∧ klDiv ρ π ≠ ⊤}) =
      Real.log (∫ θ, Real.exp (h θ) ∂π) :=
  (MeasureTheory.isGreatest_integral_sub_toReal_klDiv hh hC).csSup_eq

/-- Uniform bound $x^k e^{-\beta x} \le (k / \beta)^k$ for $x \ge 0$, $\beta > 0$,
$k \in \mathbb{N}$. -/
theorem pow_mul_exp_neg_mul_le {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) (k : ℕ) :
    x ^ k * Real.exp (-β * x) ≤ ((k : ℝ) / β) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero, one_mul]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have h1 : β * x / (k : ℝ) ≤ Real.exp (β * x / (k : ℝ)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h2 : (β * x / (k : ℝ)) ^ k ≤ Real.exp (β * x) := by
      calc (β * x / (k : ℝ)) ^ k ≤ (Real.exp (β * x / (k : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (β * x / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (β * x) := by rw [mul_div_cancel₀ _ hk_pos.ne']
    have h3 : (β / (k : ℝ)) ^ k * (x ^ k * Real.exp (-β * x)) ≤ 1 := by
      calc (β / (k : ℝ)) ^ k * (x ^ k * Real.exp (-β * x))
          = (β * x / (k : ℝ)) ^ k * Real.exp (-(β * x)) := by rw [neg_mul]; ring
        _ ≤ Real.exp (β * x) * Real.exp (-(β * x)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact ((le_div_iff₀' (show 0 < (β / (k : ℝ)) ^ k by positivity)).mpr h3).trans_eq
      (by rw [one_div, ← inv_pow, inv_div])

/-- Automatic $\pi$-integrability of $e^{-\beta R}$ for $\beta \ge 0$ and $R \ge 0$. -/
theorem integrable_exp_neg_mul_of_nonneg {π : Measure Θ} [IsFiniteMeasure π] {β : ℝ}
    (hβ : 0 ≤ β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) :
    Integrable (fun θ ↦ Real.exp (-β * R θ)) π :=
  Integrable.of_bound ((hR_meas.const_mul (-β)).exp.aestronglyMeasurable) 1 (.of_forall fun θ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hR θ]))

/-- **Automatic polynomial-exponential integrability**: $R^k e^{-\beta R} \in L^1(\pi)$ for
$\beta > 0$ and $R \ge 0$ without boundedness or prior moment assumptions. -/
theorem integrable_pow_mul_exp_neg_of_nonneg {π : Measure Θ} [IsFiniteMeasure π] {β : ℝ}
    (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) (k : ℕ) :
    Integrable (fun θ ↦ (R θ) ^ k * Real.exp (-β * R θ)) π :=
  Integrable.of_bound
    (((hR_meas.pow_const k).mul (hR_meas.const_mul (-β)).exp).aestronglyMeasurable)
    (((k : ℝ) / β) ^ k) (.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hR θ) k) (Real.exp_pos _).le)]
      exact pow_mul_exp_neg_mul_le hβ (hR θ) k)

/-- Specialization of `integrable_pow_mul_exp_neg_of_nonneg` at $k = 1$:
$R e^{-\beta R} \in L^1(\pi)$ for $\beta > 0$ and $R \ge 0$. -/
theorem integrable_mul_exp_neg_of_nonneg {π : Measure Θ} [IsFiniteMeasure π] {β : ℝ}
    (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) :
    Integrable (fun θ ↦ R θ * Real.exp (-β * R θ)) π := by
  simpa using integrable_pow_mul_exp_neg_of_nonneg hβ hR_meas hR 1

/-- Every $\beta > 0$ lies in `interior (ProbabilityTheory.integrableExpSet (-R) π)` when
$R \ge 0$. -/
theorem mem_interior_integrableExpSet_neg_of_nonneg {π : Measure Θ} [IsFiniteMeasure π] {β : ℝ}
    (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) :
    β ∈ interior (ProbabilityTheory.integrableExpSet (-R) π) :=
  interior_mono (s := Set.Ici (0 : ℝ))
    (fun η hη ↦ by
      change Integrable (fun θ ↦ Real.exp (η * (-R θ))) π
      simpa [mul_neg, neg_mul] using integrable_exp_neg_mul_of_nonneg hη hR_meas hR)
    (by rwa [interior_Ici])

/-- For $\beta > 0$ and $R \ge 0$, $R \in L^p(\pi_{-\beta R})$ for all finite $p$. -/
theorem memLp_tilted_neg_mul_of_nonneg {π : Measure Θ} [IsFiniteMeasure π] {β : ℝ}
    (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) (p : ℝ≥0) :
    MemLp R p (π.tilted (fun θ ↦ -β * R θ)) :=
  tilted_neg_mul_eq_gibbsMeasure π β R ▸ MeasureTheory.memLp_gibbsMeasure_of_mem_interior
    (mem_interior_integrableExpSet_neg_of_nonneg hβ hR_meas hR) p

/-- Automatic integrability $R \in L^1(\pi_{-\beta R})$ for $\beta > 0$ and $R \ge 0$. -/
theorem integrable_tilted_neg_mul_of_nonneg {π : Measure Θ} [IsFiniteMeasure π] {β : ℝ}
    (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) :
    Integrable R (π.tilted (fun θ ↦ -β * R θ)) :=
  tilted_neg_mul_eq_gibbsMeasure π β R ▸ MeasureTheory.integrable_gibbsMeasure_of_mem_interior
    (mem_interior_integrableExpSet_neg_of_nonneg hβ hR_meas hR)

/-- The **global entropic complexity**
$G_\beta(\pi) = -\frac{1}{\beta} \log \int_\Theta e^{-\beta R(\theta)}\,d\pi(\theta)$. -/
noncomputable def globalEntropicComplexity (β : ℝ) (π : Measure Θ) (R : Θ → ℝ) : ℝ :=
  -(1 / β) * Real.log (∫ θ, Real.exp (-β * R θ) ∂π)

/-- Defining formula for `globalEntropicComplexity`. -/
theorem globalEntropicComplexity_def (β : ℝ) (π : Measure Θ) (R : Θ → ℝ) :
    globalEntropicComplexity β π R = -(1 / β) * Real.log (∫ θ, Real.exp (-β * R θ) ∂π) := rfl

/-- Bridge identifying `globalEntropicComplexity` with `MeasureTheory.helmholtzFreeEnergy`. -/
theorem globalEntropicComplexity_eq_helmholtzFreeEnergy (β : ℝ) (π : Measure Θ) (R : Θ → ℝ) :
    globalEntropicComplexity β π R = MeasureTheory.helmholtzFreeEnergy π β R := by
  simp_rw [globalEntropicComplexity_def, MeasureTheory.helmholtzFreeEnergy_def,
    MeasureTheory.logPartition_def, MeasureTheory.gibbsPartition_def, neg_mul]; ring

@[simp, grind =]
theorem globalEntropicComplexity_zero_temp (π : Measure Θ) (R : Θ → ℝ) :
    globalEntropicComplexity 0 π R = 0 := by simp [globalEntropicComplexity_def]

/-- Exact KL gap identity for `globalEntropicComplexity`. -/
theorem globalEntropicComplexity_gap_klDiv {π γ : Measure Θ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure γ] {β : ℝ} {R : Θ → ℝ} (hβ : 0 < β)
    (hZ : Integrable (fun θ ↦ Real.exp (-β * R θ)) π) (hRγ : Integrable R γ)
    (hkl : klDiv γ π ≠ ⊤) :
    (∫ θ, R θ ∂γ + (1 / β) * (klDiv γ π).toReal) - globalEntropicComplexity β π R =
      (1 / β) * (klDiv γ (π.tilted (fun θ ↦ -β * R θ))).toReal := by
  have hZ' : Integrable (fun θ ↦ Real.exp (-(β * R θ))) π := by simpa [neg_mul] using hZ
  simpa only [one_div, globalEntropicComplexity_eq_helmholtzFreeEnergy,
    tilted_neg_mul_eq_gibbsMeasure] using
    MeasureTheory.integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy hβ hZ' hRγ hkl

/-- Variational upper bound $G_\beta(\pi) \le \int R\,d\gamma + \frac{1}{\beta}
D_{\mathrm{KL}}(\gamma \Vert \pi)$. -/
theorem globalEntropicComplexity_le_add_klDiv {π γ : Measure Θ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure γ] {β : ℝ} {R : Θ → ℝ} (hβ : 0 < β)
    (hZ : Integrable (fun θ ↦ Real.exp (-β * R θ)) π) (hRγ : Integrable R γ)
    (hkl : klDiv γ π ≠ ⊤) :
    globalEntropicComplexity β π R ≤ ∫ θ, R θ ∂γ + (1 / β) * (klDiv γ π).toReal := by
  linarith [globalEntropicComplexity_gap_klDiv hβ hZ hRγ hkl,
    show 0 ≤ (1 / β) * (klDiv γ (π.tilted (fun θ ↦ -β * R θ))).toReal by positivity]

/-- **`IsLeast` variational characterization of `globalEntropicComplexity`** for $R \ge 0$. -/
theorem isLeast_globalEntropicComplexity {π : Measure Θ} [IsProbabilityMeasure π] {β : ℝ}
    (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) :
    IsLeast
      ((fun γ : Measure Θ ↦ ∫ θ, R θ ∂γ + (1 / β) * (klDiv γ π).toReal) ''
        {γ : Measure Θ | IsProbabilityMeasure γ ∧ Integrable R γ ∧ klDiv γ π ≠ ⊤})
      (globalEntropicComplexity β π R) := by
  have hZ := integrable_exp_neg_mul_of_nonneg hβ.le hR_meas hR
  have hZ' : Integrable (fun θ ↦ Real.exp (-(β * R θ))) π := by simpa [neg_mul] using hZ
  have hRt := integrable_tilted_neg_mul_of_nonneg hβ hR_meas hR
  have hprob_t : IsProbabilityMeasure (π.tilted (fun θ ↦ -β * R θ)) :=
    isProbabilityMeasure_tilted hZ
  have hkl_t : klDiv (π.tilted (fun θ ↦ -β * R θ)) π ≠ ⊤ := by
    rw [tilted_neg_mul_eq_gibbsMeasure]
    exact klDiv_gibbsMeasure_self_ne_top hZ' (by rwa [← tilted_neg_mul_eq_gibbsMeasure])
  have h_att : ∫ θ, R θ ∂(π.tilted (fun θ ↦ -β * R θ)) +
      (1 / β) * (klDiv (π.tilted (fun θ ↦ -β * R θ)) π).toReal =
      globalEntropicComplexity β π R := by
    have hgap := globalEntropicComplexity_gap_klDiv hβ hZ hRt hkl_t
    rw [klDiv_self, ENNReal.toReal_zero, mul_zero] at hgap; linarith
  refine ⟨⟨π.tilted (fun θ ↦ -β * R θ), ⟨hprob_t, hRt, hkl_t⟩, h_att⟩, ?_⟩
  rintro _ ⟨γ, ⟨hγ, hRγ, hklγ⟩, rfl⟩
  have : IsProbabilityMeasure γ := hγ
  exact globalEntropicComplexity_le_add_klDiv hβ hZ hRγ hklγ

/-- **Variational `sInf` identity for `globalEntropicComplexity`** for $\beta > 0$ and $R \ge 0$. -/
theorem globalEntropicComplexity_eq_csInf {π : Measure Θ} [IsProbabilityMeasure π] {β : ℝ}
    (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) :
    globalEntropicComplexity β π R =
      sInf ((fun γ : Measure Θ ↦ ∫ θ, R θ ∂γ + (1 / β) * (klDiv γ π).toReal) ''
        {γ : Measure Θ | IsProbabilityMeasure γ ∧ Integrable R γ ∧ klDiv γ π ≠ ⊤}) :=
  (isLeast_globalEntropicComplexity hβ hR_meas hR).csInf_eq.symm

/-- The **local entropic complexity** $L_\beta(\pi) = \int_\Theta R(\theta)\,d\pi_{-\beta R}$. -/
noncomputable def localEntropicComplexity (β : ℝ) (π : Measure Θ) (R : Θ → ℝ) : ℝ :=
  ∫ θ, R θ ∂(π.tilted (fun θ ↦ -β * R θ))

/-- Defining formula for `localEntropicComplexity`. -/
theorem localEntropicComplexity_def (β : ℝ) (π : Measure Θ) (R : Θ → ℝ) :
    localEntropicComplexity β π R = ∫ θ, R θ ∂(π.tilted (fun θ ↦ -β * R θ)) := rfl

/-- Bridge identifying `localEntropicComplexity` with expected energy under `gibbsMeasure`. -/
theorem localEntropicComplexity_eq_integral_gibbsMeasure (β : ℝ) (π : Measure Θ) (R : Θ → ℝ) :
    localEntropicComplexity β π R = ∫ θ, R θ ∂(MeasureTheory.gibbsMeasure π β R) := by
  rw [localEntropicComplexity_def, tilted_neg_mul_eq_gibbsMeasure]

/-- Ratio formula $L_\beta(\pi) = \frac{\int R e^{-\beta R}\,d\pi}{\int e^{-\beta R}\,d\pi}$. -/
theorem localEntropicComplexity_eq_div (β : ℝ) (π : Measure Θ) (R : Θ → ℝ) :
    localEntropicComplexity β π R =
      (∫ θ, R θ * Real.exp (-β * R θ) ∂π) / ∫ θ, Real.exp (-β * R θ) ∂π := by
  rw [localEntropicComplexity_def, integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm (Real.exp _) (R _), integral_div]

@[simp, grind =]
theorem localEntropicComplexity_zero_temp (π : Measure Θ) [IsProbabilityMeasure π] (R : Θ → ℝ) :
    localEntropicComplexity 0 π R = ∫ θ, R θ ∂π := by simp [localEntropicComplexity_def]

/-- Sequential tilting identity $L_{\beta_2}(\pi_{-\beta_1 R}) = L_{\beta_1 + \beta_2}(\pi)$. -/
theorem localEntropicComplexity_tilted {π : Measure Θ} {β₁ β₂ : ℝ} {R : Θ → ℝ}
    (hZ₁ : Integrable (fun θ ↦ Real.exp (-β₁ * R θ)) π) :
    localEntropicComplexity β₂ (π.tilted (fun θ ↦ -β₁ * R θ)) R =
      localEntropicComplexity (β₁ + β₂) π R := by
  rw [localEntropicComplexity_def, localEntropicComplexity_def, tilted_tilted hZ₁]
  congr 2 with θ; simp only [Pi.add_apply]; ring

/-- **Thermodynamic derivative identity**:
$\frac{d}{d\eta}\{\eta G_\eta(\pi)\}\big|_{\eta = \beta} = L_\beta(\pi)$. -/
theorem hasDerivAt_mul_globalEntropicComplexity {π : Measure Θ} [IsProbabilityMeasure π]
    {β : ℝ} (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) :
    HasDerivAt (fun η ↦ η * globalEntropicComplexity η π R) (localEntropicComplexity β π R) β := by
  have hint := mem_interior_integrableExpSet_neg_of_nonneg hβ hR_meas hR
  have hlog := (MeasureTheory.hasDerivAt_logPartition hint).neg
  rw [neg_neg, ← localEntropicComplexity_eq_integral_gibbsMeasure] at hlog
  refine hlog.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hβ] with η hη
  dsimp only [Pi.neg_apply]
  rw [globalEntropicComplexity_eq_helmholtzFreeEnergy, MeasureTheory.mul_helmholtzFreeEnergy hη.ne']

/-- **Antitonicity of `localEntropicComplexity` on $(0, \infty)$**. -/
theorem localEntropicComplexity_antitoneOn {π : Measure Θ} [IsProbabilityMeasure π]
    {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) :
    AntitoneOn (fun β ↦ localEntropicComplexity β π R) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  rw [Set.mem_Ioi] at hβ₁ hβ₂
  dsimp only
  rw [localEntropicComplexity_eq_integral_gibbsMeasure,
    localEntropicComplexity_eq_integral_gibbsMeasure]
  exact MeasureTheory.integral_gibbsMeasure_le_of_le
    (by simpa [neg_mul] using integrable_exp_neg_mul_of_nonneg hβ₁.le hR_meas hR)
    (by simpa [neg_mul] using integrable_exp_neg_mul_of_nonneg hβ₂.le hR_meas hR)
    (tilted_neg_mul_eq_gibbsMeasure π β₁ R ▸ integrable_tilted_neg_mul_of_nonneg hβ₁ hR_meas hR)
    (tilted_neg_mul_eq_gibbsMeasure π β₂ R ▸ integrable_tilted_neg_mul_of_nonneg hβ₂ hR_meas hR) hle

/-- **Antitonicity of `localEntropicComplexity` on $[0, \infty)$** when $R \in L^1(\pi)$. -/
theorem localEntropicComplexity_antitoneOn_Ici {π : Measure Θ} [IsProbabilityMeasure π]
    {R : Θ → ℝ} (hR_int : Integrable R π) (hR : ∀ θ, 0 ≤ R θ) :
    AntitoneOn (fun β ↦ localEntropicComplexity β π R) (Set.Ici 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle
  rw [Set.mem_Ici] at hβ₁ hβ₂
  dsimp only
  rw [localEntropicComplexity_eq_integral_gibbsMeasure,
    localEntropicComplexity_eq_integral_gibbsMeasure]
  have hH (b : ℝ) (hb : 0 ≤ b) : Integrable R (gibbsMeasure π b R) := by
    rcases hb.eq_or_lt with rfl | hpos
    · simpa using hR_int
    · exact tilted_neg_mul_eq_gibbsMeasure π b R ▸
        integrable_tilted_neg_mul_of_nonneg hpos hR_int.1.aemeasurable hR
  exact MeasureTheory.integral_gibbsMeasure_le_of_le
    (by simpa [neg_mul] using integrable_exp_neg_mul_of_nonneg hβ₁ hR_int.1.aemeasurable hR)
    (by simpa [neg_mul] using integrable_exp_neg_mul_of_nonneg hβ₂ hR_int.1.aemeasurable hR)
    (hH β₁ hβ₁) (hH β₂ hβ₂) hle

/-- **Integral representation of localized `globalEntropicComplexity`** on $[\beta, 2\beta]$:
$G_\beta(\pi_{-\beta R}) = \frac{1}{\beta} \int_\beta^{2\beta} L_\eta(\pi)\,d\eta$. -/
theorem globalEntropicComplexity_tilted_eq_integral_localEntropicComplexity {π : Measure Θ}
    [IsProbabilityMeasure π] {β : ℝ} (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π)
    (hR : ∀ θ, 0 ≤ R θ) :
    globalEntropicComplexity β (π.tilted (fun θ ↦ -β * R θ)) R =
      (1 / β) * ∫ η in β..(2 * β), localEntropicComplexity η π R := by
  have hderiv : ∀ η ∈ Set.uIcc β (2 * β),
      HasDerivAt (fun b ↦ -MeasureTheory.logPartition π b R)
        (localEntropicComplexity η π R) η := fun η hη ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hη
    have hlog := (MeasureTheory.hasDerivAt_logPartition
      (mem_interior_integrableExpSet_neg_of_nonneg (lt_of_lt_of_le hβ hη.1) hR_meas hR)).neg
    rwa [neg_neg, ← localEntropicComplexity_eq_integral_gibbsMeasure] at hlog
  have hcont_L : ContinuousOn (fun η ↦ localEntropicComplexity η π R) (Set.uIcc β (2 * β)) := by
    intro η hη
    rw [Set.uIcc_of_le (by linarith)] at hη
    have hη_pos : 0 < η := lt_of_lt_of_le hβ hη.1
    have heq : (fun b ↦ localEntropicComplexity b π R) =ᶠ[𝓝 η]
        fun b ↦ -deriv (fun t ↦ MeasureTheory.logPartition π t R) b := by
      filter_upwards [lt_mem_nhds hη_pos] with b hb
      rw [MeasureTheory.deriv_logPartition
        (mem_interior_integrableExpSet_neg_of_nonneg hb hR_meas hR), neg_neg,
        localEntropicComplexity_eq_integral_gibbsMeasure]
    exact ((MeasureTheory.analyticAt_logPartition
      (mem_interior_integrableExpSet_neg_of_nonneg hη_pos hR_meas hR)).deriv.neg.continuousAt.congr
      heq.symm).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_L.intervalIntegrable]
  have hZ₁ : Integrable (fun θ ↦ Real.exp (-(β * R θ))) π := by
    simpa [neg_mul] using integrable_exp_neg_mul_of_nonneg hβ.le hR_meas hR
  have hZ₂ : Integrable (fun θ ↦ Real.exp (-((2 * β) * R θ))) π := by
    simpa [neg_mul] using integrable_exp_neg_mul_of_nonneg (by positivity) hR_meas hR
  rw [globalEntropicComplexity_eq_helmholtzFreeEnergy, tilted_neg_mul_eq_gibbsMeasure,
    MeasureTheory.helmholtzFreeEnergy_def, MeasureTheory.logPartition_def,
    MeasureTheory.gibbsPartition_gibbsMeasure]
  have hsum : R + R = fun θ ↦ 2 * R θ := by ext θ; simp [two_mul]
  rw [hsum, ← MeasureTheory.gibbsPartition_smul_temp,
    Real.log_div (MeasureTheory.gibbsPartition_pos hZ₂).ne'
      (MeasureTheory.gibbsPartition_pos hZ₁).ne',
    ← MeasureTheory.logPartition_def, ← MeasureTheory.logPartition_def]; ring

/-- **Integral representation of `globalEntropicComplexity`** on $[0, \beta]$ when
$R \in L^1(\pi)$: $G_\beta(\pi) = \frac{1}{\beta} \int_0^\beta L_\eta(\pi)\,d\eta$. -/
theorem globalEntropicComplexity_eq_integral_localEntropicComplexity {π : Measure Θ}
    [IsProbabilityMeasure π] {β : ℝ} (hβ : 0 < β) {R : Θ → ℝ} (hR_int : Integrable R π)
    (hR : ∀ θ, 0 ≤ R θ) :
    globalEntropicComplexity β π R =
      (1 / β) * ∫ η in (0 : ℝ)..β, localEntropicComplexity η π R := by
  have hR_meas : AEMeasurable R π := hR_int.1.aemeasurable
  have hZ_cont : ContinuousOn (fun η ↦ ∫ θ, Real.exp (-η * R θ) ∂π) (Set.Icc 0 β) :=
    continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun η _ ↦ ((hR_meas.const_mul (-η)).exp).aestronglyMeasurable)
      (fun η hη ↦ .of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hη.1, hR θ]))
      (integrable_const 1) (.of_forall fun _ ↦ Continuous.continuousOn (by fun_prop))
  have hZ_pos : ∀ η ∈ Set.Icc 0 β, ∫ θ, Real.exp (-η * R θ) ∂π ≠ 0 := fun η hη ↦
    (integral_exp_pos (integrable_exp_neg_mul_of_nonneg hη.1 hR_meas hR)).ne'
  have hΦ_cont : ContinuousOn (fun η ↦ -MeasureTheory.logPartition π η R) (Set.Icc 0 β) := by
    simpa [MeasureTheory.logPartition_def, MeasureTheory.gibbsPartition_def, neg_mul] using
      (hZ_cont.log hZ_pos).neg
  have hN_cont : ContinuousOn (fun η ↦ ∫ θ, R θ * Real.exp (-η * R θ) ∂π) (Set.Icc 0 β) :=
    continuousOn_of_dominated (bound := R)
      (fun η _ ↦ (hR_meas.mul (hR_meas.const_mul (-η)).exp).aestronglyMeasurable)
      (fun η hη ↦ .of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hR θ) (Real.exp_pos _).le)]
        nlinarith [hR θ, Real.exp_le_one_iff.mpr (show -η * R θ ≤ 0 by nlinarith [hη.1, hR θ])])
      hR_int (.of_forall fun _ ↦ Continuous.continuousOn (by fun_prop))
  have hL_cont : ContinuousOn (fun η ↦ localEntropicComplexity η π R) (Set.Icc 0 β) := by
    simp_rw [localEntropicComplexity_eq_div]; exact hN_cont.div hZ_cont hZ_pos
  have hderiv : ∀ η ∈ Set.Ioo 0 β,
      HasDerivAt (fun b ↦ -MeasureTheory.logPartition π b R)
        (localEntropicComplexity η π R) η := fun η hη ↦ by
    have hlog := (MeasureTheory.hasDerivAt_logPartition
      (mem_interior_integrableExpSet_neg_of_nonneg hη.1 hR_meas hR)).neg
    rwa [neg_neg, ← localEntropicComplexity_eq_integral_gibbsMeasure] at hlog
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hβ.le hΦ_cont hderiv
      (Set.uIcc_of_le hβ.le ▸ hL_cont).intervalIntegrable,
    MeasureTheory.logPartition_zero_temp_prob, neg_zero, sub_zero,
    globalEntropicComplexity_eq_helmholtzFreeEnergy, MeasureTheory.helmholtzFreeEnergy_def]; ring

/-- Local entropic complexity never exceeds global entropic complexity: $L_\beta(\pi) \le
G_\beta(\pi)$. -/
theorem localEntropicComplexity_le_globalEntropicComplexity {π : Measure Θ}
    [IsProbabilityMeasure π] {β : ℝ} (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π)
    (hR : ∀ θ, 0 ≤ R θ) :
    localEntropicComplexity β π R ≤ globalEntropicComplexity β π R := by
  have hZ : Integrable (fun θ ↦ Real.exp (-(β * R θ))) π := by
    simpa [neg_mul] using integrable_exp_neg_mul_of_nonneg hβ.le hR_meas hR
  have hHg : Integrable R (gibbsMeasure π β R) :=
    tilted_neg_mul_eq_gibbsMeasure π β R ▸ integrable_tilted_neg_mul_of_nonneg hβ hR_meas hR
  have h_nonneg : 0 ≤ (klDiv (gibbsMeasure π β R) π).toReal := ENNReal.toReal_nonneg
  rw [MeasureTheory.toReal_klDiv_gibbsMeasure_self hZ hHg,
    ← localEntropicComplexity_eq_integral_gibbsMeasure] at h_nonneg
  refine le_of_mul_le_mul_left ?_ hβ
  rw [globalEntropicComplexity_eq_helmholtzFreeEnergy, MeasureTheory.mul_helmholtzFreeEnergy hβ.ne']
  linarith

/-- General two-temperature lower bound $L_{\beta_1 + \beta_2}(\pi) \le
G_{\beta_1}(\pi_{-\beta_2 R})$. -/
theorem localEntropicComplexity_add_le_globalEntropicComplexity_tilted {π : Measure Θ}
    [IsProbabilityMeasure π] {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) {R : Θ → ℝ}
    (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) :
    localEntropicComplexity (β₁ + β₂) π R ≤
      globalEntropicComplexity β₁ (π.tilted (fun θ ↦ -β₂ * R θ)) R := by
  have hZ₂ := integrable_exp_neg_mul_of_nonneg hβ₂ hR_meas hR
  have : IsProbabilityMeasure (π.tilted (fun θ ↦ -β₂ * R θ)) := isProbabilityMeasure_tilted hZ₂
  rw [add_comm, ← localEntropicComplexity_tilted hZ₂]
  exact localEntropicComplexity_le_globalEntropicComplexity hβ₁
    (hR_meas.mono_ac (tilted_absolutelyContinuous π _)) hR

/-- General two-temperature upper bound $G_{\beta_1}(\pi_{-\beta_2 R}) \le L_{\beta_2}(\pi)$. -/
theorem globalEntropicComplexity_tilted_le_localEntropicComplexity_of_pos {π : Measure Θ}
    [IsProbabilityMeasure π] {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {R : Θ → ℝ}
    (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) :
    globalEntropicComplexity β₁ (π.tilted (fun θ ↦ -β₂ * R θ)) R ≤
      localEntropicComplexity β₂ π R := by
  set π₂ := π.tilted (fun θ ↦ -β₂ * R θ)
  have : IsProbabilityMeasure π₂ :=
    isProbabilityMeasure_tilted (integrable_exp_neg_mul_of_nonneg hβ₂.le hR_meas hR)
  have hle := globalEntropicComplexity_le_add_klDiv (π := π₂) (γ := π₂) hβ₁
    (integrable_exp_neg_mul_of_nonneg hβ₁.le (hR_meas.mono_ac (tilted_absolutelyContinuous π _)) hR)
    (integrable_tilted_neg_mul_of_nonneg hβ₂ hR_meas hR) (by simp)
  simpa [localEntropicComplexity_def, π₂] using hle

/-- **Localized global-vs-local lower bound**: $L_{2\beta}(\pi) \le G_\beta(\pi_{-\beta R})$. -/
theorem localEntropicComplexity_two_mul_le_globalEntropicComplexity_tilted {π : Measure Θ}
    [IsProbabilityMeasure π] {β : ℝ} (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π)
    (hR : ∀ θ, 0 ≤ R θ) :
    localEntropicComplexity (2 * β) π R ≤
      globalEntropicComplexity β (π.tilted (fun θ ↦ -β * R θ)) R := by
  simpa [two_mul] using
    localEntropicComplexity_add_le_globalEntropicComplexity_tilted hβ hβ.le hR_meas hR

/-- **Localized global-vs-local upper bound**: $G_\beta(\pi_{-\beta R}) \le L_\beta(\pi)$. -/
theorem globalEntropicComplexity_tilted_le_localEntropicComplexity {π : Measure Θ}
    [IsProbabilityMeasure π] {β : ℝ} (hβ : 0 < β) {R : Θ → ℝ} (hR_meas : AEMeasurable R π)
    (hR : ∀ θ, 0 ≤ R θ) :
    globalEntropicComplexity β (π.tilted (fun θ ↦ -β * R θ)) R ≤
      localEntropicComplexity β π R :=
  globalEntropicComplexity_tilted_le_localEntropicComplexity_of_pos hβ hβ hR_meas hR

/-- Variational upper bound on `localEntropicComplexity (β₁ + β₂) π R` against any comparison
posterior $\gamma$. -/
theorem localEntropicComplexity_add_le_integral_add_klDiv_tilted {π γ : Measure Θ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure γ] {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂)
    {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) (hRγ : Integrable R γ)
    (hkl : klDiv γ (π.tilted (fun θ ↦ -β₂ * R θ)) ≠ ⊤) :
    localEntropicComplexity (β₁ + β₂) π R ≤
      ∫ θ, R θ ∂γ + (1 / β₁) * (klDiv γ (π.tilted (fun θ ↦ -β₂ * R θ))).toReal := by
  have : IsProbabilityMeasure (π.tilted (fun θ ↦ -β₂ * R θ)) :=
    isProbabilityMeasure_tilted (integrable_exp_neg_mul_of_nonneg hβ₂ hR_meas hR)
  exact (localEntropicComplexity_add_le_globalEntropicComplexity_tilted hβ₁ hβ₂ hR_meas hR).trans
    (globalEntropicComplexity_le_add_klDiv hβ₁
      (integrable_exp_neg_mul_of_nonneg hβ₁.le
        (hR_meas.mono_ac (tilted_absolutelyContinuous π _)) hR) hRγ hkl)

/-- Variational upper bound $L_{2\beta}(\pi) \le \int R\,d\gamma + \frac{1}{\beta}
D_{\mathrm{KL}}(\gamma \Vert \pi_{-\beta R})$. -/
theorem localEntropicComplexity_two_mul_le_integral_add_klDiv_tilted {π γ : Measure Θ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure γ] {β : ℝ} (hβ : 0 < β)
    {R : Θ → ℝ} (hR_meas : AEMeasurable R π) (hR : ∀ θ, 0 ≤ R θ) (hRγ : Integrable R γ)
    (hkl : klDiv γ (π.tilted (fun θ ↦ -β * R θ)) ≠ ⊤) :
    localEntropicComplexity (2 * β) π R ≤
      ∫ θ, R θ ∂γ + (1 / β) * (klDiv γ (π.tilted (fun θ ↦ -β * R θ))).toReal := by
  simpa [two_mul] using
    localEntropicComplexity_add_le_integral_add_klDiv_tilted hβ hβ.le hR_meas hR hRγ hkl

end EntropicComplexities

/-! ### 3. PAC-Bayesian Relative-Entropy Localization -/

section KLLocalization

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Finiteness of relative entropy against a localized prior $\pi_{-f}$. -/
theorem klDiv_tilted_neg_ne_top {π γ : Measure Θ} [IsProbabilityMeasure π]
    [IsProbabilityMeasure γ] {f : Θ → ℝ}
    (hf_exp : Integrable (fun θ ↦ Real.exp (-f θ)) π) (hf_γ : Integrable f γ)
    (hγ : klDiv γ π ≠ ⊤) :
    klDiv γ (π.tilted (fun θ ↦ -f θ)) ≠ ⊤ := by
  have hZ : Integrable (fun θ ↦ Real.exp (-(1 * f θ))) π := by simpa using hf_exp
  have hg : π.tilted (fun θ ↦ -f θ) = gibbsMeasure π 1 f := by simp [gibbsMeasure_def]
  exact hg ▸ MeasureTheory.klDiv_gibbsMeasure_ne_top hZ hf_γ hγ

/-- **Localized relative-entropy identity**:
$D_{\mathrm{KL}}(\gamma \Vert \pi_{-f}) = D_{\mathrm{KL}}(\gamma \Vert \pi) + \int f\,d\gamma +
\log \int e^{-f}\,d\pi$. -/
theorem toReal_klDiv_tilted_neg {π γ : Measure Θ} [IsProbabilityMeasure π]
    [IsProbabilityMeasure γ] {f : Θ → ℝ}
    (hf_exp : Integrable (fun θ ↦ Real.exp (-f θ)) π) (hf_γ : Integrable f γ)
    (hγ : klDiv γ π ≠ ⊤) :
    (klDiv γ (π.tilted (fun θ ↦ -f θ))).toReal =
      (klDiv γ π).toReal + (∫ θ, f θ ∂γ) + Real.log (∫ θ, Real.exp (-f θ) ∂π) := by
  have hZ : Integrable (fun θ ↦ Real.exp (-(1 * f θ))) π := by simpa using hf_exp
  have hgap := MeasureTheory.integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy
    zero_lt_one hZ hf_γ hγ
  have hg : gibbsMeasure π 1 f = π.tilted (fun θ ↦ -f θ) := by simp [gibbsMeasure_def]
  rw [hg, MeasureTheory.helmholtzFreeEnergy_def, MeasureTheory.logPartition_def,
    MeasureTheory.gibbsPartition_def] at hgap
  simp only [inv_one, one_mul, div_one] at hgap; linarith

/-- **PAC-Bayesian relative-entropy localization identity**:
$D_{\mathrm{KL}}(\rho \Vert \pi_{-f}) - D_{\mathrm{KL}}(\gamma \Vert \pi_{-f}) =
D_{\mathrm{KL}}(\rho \Vert \pi) - D_{\mathrm{KL}}(\gamma \Vert \pi) +
(\int f\,d\rho - \int f\,d\gamma)$. -/
theorem toReal_klDiv_tilted_neg_sub {π ρ γ : Measure Θ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] [IsProbabilityMeasure γ] {f : Θ → ℝ}
    (hf_exp : Integrable (fun θ ↦ Real.exp (-f θ)) π)
    (hf_ρ : Integrable f ρ) (hf_γ : Integrable f γ)
    (hρ : klDiv ρ π ≠ ⊤) (hγ : klDiv γ π ≠ ⊤) :
    (klDiv ρ (π.tilted (fun θ ↦ -f θ))).toReal -
        (klDiv γ (π.tilted (fun θ ↦ -f θ))).toReal =
      (klDiv ρ π).toReal - (klDiv γ π).toReal + ((∫ θ, f θ ∂ρ) - ∫ θ, f θ ∂γ) := by
  rw [toReal_klDiv_tilted_neg hf_exp hf_ρ hρ, toReal_klDiv_tilted_neg hf_exp hf_γ hγ]; ring

/-- Specialization of `klDiv_tilted_neg_ne_top` to nonnegative potentials $f \ge 0$. -/
theorem klDiv_tilted_neg_ne_top_of_nonneg {π γ : Measure Θ} [IsProbabilityMeasure π]
    [IsProbabilityMeasure γ] {f : Θ → ℝ} (hf_meas : AEMeasurable f π) (hf_nonneg : ∀ θ, 0 ≤ f θ)
    (hf_γ : Integrable f γ) (hγ : klDiv γ π ≠ ⊤) :
    klDiv γ (π.tilted (fun θ ↦ -f θ)) ≠ ⊤ :=
  klDiv_tilted_neg_ne_top
    (by simpa using integrable_exp_neg_mul_of_nonneg zero_le_one hf_meas hf_nonneg) hf_γ hγ

/-- Specialization of `toReal_klDiv_tilted_neg` to nonnegative potentials $f \ge 0$. -/
theorem toReal_klDiv_tilted_neg_of_nonneg {π γ : Measure Θ} [IsProbabilityMeasure π]
    [IsProbabilityMeasure γ] {f : Θ → ℝ} (hf_meas : AEMeasurable f π) (hf_nonneg : ∀ θ, 0 ≤ f θ)
    (hf_γ : Integrable f γ) (hγ : klDiv γ π ≠ ⊤) :
    (klDiv γ (π.tilted (fun θ ↦ -f θ))).toReal =
      (klDiv γ π).toReal + (∫ θ, f θ ∂γ) + Real.log (∫ θ, Real.exp (-f θ) ∂π) :=
  toReal_klDiv_tilted_neg
    (by simpa using integrable_exp_neg_mul_of_nonneg zero_le_one hf_meas hf_nonneg) hf_γ hγ

/-- Specialization of `toReal_klDiv_tilted_neg_sub` to nonnegative potentials $f \ge 0$. -/
theorem toReal_klDiv_tilted_neg_sub_of_nonneg {π ρ γ : Measure Θ}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ρ] [IsProbabilityMeasure γ] {f : Θ → ℝ}
    (hf_meas : AEMeasurable f π) (hf_nonneg : ∀ θ, 0 ≤ f θ)
    (hf_ρ : Integrable f ρ) (hf_γ : Integrable f γ)
    (hρ : klDiv ρ π ≠ ⊤) (hγ : klDiv γ π ≠ ⊤) :
    (klDiv ρ (π.tilted (fun θ ↦ -f θ))).toReal -
        (klDiv γ (π.tilted (fun θ ↦ -f θ))).toReal =
      (klDiv ρ π).toReal - (klDiv γ π).toReal + ((∫ θ, f θ ∂ρ) - ∫ θ, f θ ∂γ) :=
  toReal_klDiv_tilted_neg_sub
    (by simpa using integrable_exp_neg_mul_of_nonneg zero_le_one hf_meas hf_nonneg)
    hf_ρ hf_γ hρ hγ

end KLLocalization

end Papers.arxiv_2306_17151
