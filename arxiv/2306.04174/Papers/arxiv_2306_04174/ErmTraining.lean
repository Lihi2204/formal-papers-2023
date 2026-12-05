module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Rychener, Daniel Kuhn, Tobias Sutter,
   "End-to-End Learning for Stochastic Optimization: A Bayesian Perspective", arXiv:2306.04174,
   https://arxiv.org/abs/2306.04174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.InvStepWeight
public import Papers.arxiv_2306_04174.Defs

import PaperLib.MeasureTheory.Integral.Interchangeability

/-!
# End-to-End Learning for Empirical Risk Minimization

Formalization of the empirical risk minimization (ERM) equivalence and stochastic gradient descent
convergence theory from Rychener, Kuhn, and Sutter, *End-to-End Learning for Stochastic
Optimization: A Bayesian Perspective* (`arXiv:2306.04174`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_04174.condExp_ermLoss_comp_ae_eq`,
  `Papers.arxiv_2306_04174.ermStaticExpectedLoss_eq_integral_condExp`:
  invariance of the pointwise empirical risk under conditioning on the sample vector $X$ and the
  iterated-expectation reformulation of the static ERM objective.
* `Papers.arxiv_2306_04174.lemma_erm_equivalence`,
  `Papers.arxiv_2306_04174.lemma_erm_equivalence_univ`,
  `Papers.arxiv_2306_04174.lemma_erm_optimal_value_eq`:
  interchangeability equivalence between pointwise ERM minimization and the static functional ERM
  problem, plus measurable minimizer selection and optimal-value equality on compact action sets.
* `Papers.arxiv_2306_04174.abs_ermParametricExpectedLoss_le`,
  `Papers.arxiv_2306_04174.hasGradientAt_ermParametricExpectedLoss`,
  `Papers.arxiv_2306_04174.gradient_ermParametricExpectedLoss_eq`,
  `Papers.arxiv_2306_04174.hasLipschitzGrad_ermParametricExpectedLoss`:
  uniform boundedness, dominated gradient-expectation interchange, and $L$-smoothness of the
  parametric ERM objective $\psi$.
* `Papers.arxiv_2306_04174.thm_equivalence_algo_2_part_i`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_2_part_i_comap`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_2_part_ii_rate`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_2_part_ii_isBigO`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_2_markov_bound`,
  `Papers.arxiv_2306_04174.thm_equivalence_algo_2_tendsto_prob_zero`:
  conditional unbiasedness of ERM stochastic gradients, explicit $O(1 / \sqrt{K})$ expected
  squared gradient norm convergence under inverse-step weighted randomized stopping, Markov
  tail bound, and convergence in probability to zero.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2306.04174`, Section 4.3.1 &
Appendix B):
* `\label{lemma:erm-equivalence}` (lines 946–965, referenced at lines 594–599) —
  `condExp_ermLoss_comp_ae_eq`, `ermStaticExpectedLoss_eq_integral_condExp`,
  `lemma_erm_equivalence`, `lemma_erm_equivalence_univ`, `lemma_erm_optimal_value_eq`.
* `\label{thm:equivalence:algo:2}` (lines 616–623, proof lines 967–975) —
  `abs_ermParametricExpectedLoss_le`, `hasGradientAt_ermParametricExpectedLoss`,
  `hasLipschitzGrad_ermParametricExpectedLoss`, `thm_equivalence_algo_2_part_i`,
  `thm_equivalence_algo_2_part_i_comap`, `thm_equivalence_algo_2_part_ii_rate`,
  `thm_equivalence_algo_2_part_ii_isBigO`, `thm_equivalence_algo_2_markov_bound`,
  `thm_equivalence_algo_2_tendsto_prob_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2306_04174

/-! ### Equivalence of pointwise ERM and static functional ERM -/

section ErmEquivalence

private lemma measurable_ermLoss_left {N : ℕ} {𝒴 𝒜 : Type*} [MeasurableSpace 𝒴]
    {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ}
    (hℓ_meas : ∀ a ∈ 𝒜₀, Measurable (fun y ↦ ℓ y a)) {a : 𝒜} (ha : a ∈ 𝒜₀) :
    Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x a) := by
  have h : (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x a) =
      fun x ↦ ((N : ℝ)⁻¹) * ∑ n : Fin N, ℓ (x n) a := by
    ext x
    exact ermLoss_apply ℓ x a
  rw [h]
  exact measurable_const.mul
    (Finset.measurable_sum Finset.univ fun n _ ↦ (hℓ_meas a ha).comp (measurable_pi_apply n))

private lemma continuousOn_ermLoss {N : ℕ} {𝒴 𝒜 : Type*} [TopologicalSpace 𝒜]
    {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ} (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀) (x : Fin N → 𝒴) :
    ContinuousOn (ermLoss ℓ x) 𝒜₀ := by
  have h : ermLoss ℓ x = fun a ↦ ((N : ℝ)⁻¹) * ∑ n : Fin N, ℓ (x n) a := by
    ext a
    exact ermLoss_apply ℓ x a
  rw [h]
  refine continuousOn_const.mul ?_
  classical
  refine Finset.induction_on Finset.univ ?_ fun n s hn ih ↦ ?_
  · exact continuousOn_const
  · have hsum : (fun a ↦ ∑ m ∈ insert n s, ℓ (x m) a) =
        fun a ↦ ℓ (x n) a + ∑ m ∈ s, ℓ (x m) a := funext fun a ↦ Finset.sum_insert hn
    rw [hsum]
    exact (hℓ_cont (x n)).add ih

private lemma integrable_ermLoss_comp {N : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Fin N → 𝒴} {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ}
    {B_ℓ : ℝ} {m : (Fin N → 𝒴) → 𝒜}
    (hN : 0 < N) (hX : Measurable X)
    (hℓ_meas : ∀ a ∈ 𝒜₀, Measurable (fun y ↦ ℓ y a))
    (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀)
    (hB : IsBoundedLoss ℓ B_ℓ)
    (hm_meas : Measurable m) (hm_mem : ∀ x, m x ∈ 𝒜₀) :
    Integrable (fun ω ↦ ermLoss ℓ (X ω) (m (X ω))) P := by
  have hcomp : Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m x)) :=
    MeasureTheory.measurable_comp_of_continuousOn
      (fun a ha ↦ measurable_ermLoss_left hℓ_meas ha)
      (continuousOn_ermLoss hℓ_cont) hm_meas hm_mem
  exact Integrable.of_bound (hcomp.comp hX).aestronglyMeasurable B_ℓ
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_ermLoss_le_of_isBoundedLoss hN hB (X ω) (m (X ω)))

/-- Because the sample components are coordinate projections of the sample vector `X`, the
pointwise empirical risk `ermLoss ℓ (X ω) (m (X ω))` is measurable with respect to the
$\sigma$-algebra generated by `X`, and therefore agrees almost surely with its conditional
expectation given `X`. -/
theorem condExp_ermLoss_comp_ae_eq {N : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Fin N → 𝒴} {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ}
    {B_ℓ : ℝ} {m : (Fin N → 𝒴) → 𝒜}
    (hN : 0 < N) (hX : Measurable X)
    (hℓ_meas : ∀ a ∈ 𝒜₀, Measurable (fun y ↦ ℓ y a))
    (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀)
    (hB : IsBoundedLoss ℓ B_ℓ)
    (hm_meas : Measurable m) (hm_mem : ∀ x, m x ∈ 𝒜₀) :
    P[fun ω ↦ ermLoss ℓ (X ω) (m (X ω)) |
        (inferInstance : MeasurableSpace (Fin N → 𝒴)).comap X] =ᵐ[P]
      fun ω ↦ ermLoss ℓ (X ω) (m (X ω)) := by
  have hcomp : Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m x)) :=
    MeasureTheory.measurable_comp_of_continuousOn
      (fun a ha ↦ measurable_ermLoss_left hℓ_meas ha)
      (continuousOn_ermLoss hℓ_cont) hm_meas hm_mem
  have hX_comap :
      Measurable[(inferInstance : MeasurableSpace (Fin N → 𝒴)).comap X] X :=
    Measurable.of_comap_le le_rfl
  have hsm : StronglyMeasurable[(inferInstance : MeasurableSpace (Fin N → 𝒴)).comap X]
      (fun ω ↦ ermLoss ℓ (X ω) (m (X ω))) :=
    (hcomp.comp hX_comap).stronglyMeasurable
  have hint : Integrable (fun ω ↦ ermLoss ℓ (X ω) (m (X ω))) P :=
    integrable_ermLoss_comp hN hX hℓ_meas hℓ_cont hB hm_meas hm_mem
  exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hX.comap_le hsm hint)

/-- Tower-property reformulation of the static functional ERM objective via the conditional
expectation given the sample vector `X`. -/
theorem ermStaticExpectedLoss_eq_integral_condExp {N : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Fin N → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ}
    {m : (Fin N → 𝒴) → 𝒜} (hX : Measurable X) :
    ermStaticExpectedLoss P X ℓ m =
      ∫ ω, P[fun ω' ↦ ermLoss ℓ (X ω') (m (X ω')) |
        (inferInstance : MeasurableSpace (Fin N → 𝒴)).comap X] ω ∂P := by
  rw [ermStaticExpectedLoss_apply, integral_condExp hX.comap_le]

/-- Equivalence of pointwise empirical risk minimization and the static functional ERM problem on
a decision subset `𝒜₀`: a measurable decision map `mStar` valued in `𝒜₀` minimizes the static
expected empirical risk over all measurable maps into `𝒜₀` if and only if `mStar (X ω)` minimizes
the pointwise empirical risk `ermLoss ℓ (X ω)` on `𝒜₀` almost surely. -/
theorem lemma_erm_equivalence {N : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜] [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Fin N → 𝒴} {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ}
    {B_ℓ : ℝ} {mStar : (Fin N → 𝒴) → 𝒜}
    (hN : 0 < N) (hX : Measurable X)
    (hℓ_meas : ∀ a ∈ 𝒜₀, Measurable (fun y ↦ ℓ y a))
    (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀)
    (hB : IsBoundedLoss ℓ B_ℓ)
    (hmStar_meas : Measurable mStar) (hmStar_mem : ∀ x, mStar x ∈ 𝒜₀) :
    (∀ m : (Fin N → 𝒴) → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
        ermStaticExpectedLoss P X ℓ mStar ≤ ermStaticExpectedLoss P X ℓ m) ↔
      ∀ᵐ ω ∂P, IsMinOn (ermLoss ℓ (X ω)) 𝒜₀ (mStar (X ω)) := by
  simp only [ermStaticExpectedLoss_apply]
  exact MeasureTheory.forall_measurable_integral_le_iff_ae_isMinOn_of_bounded hX
    (fun a ha ↦ measurable_ermLoss_left hℓ_meas ha)
    (continuousOn_ermLoss hℓ_cont)
    (fun x a _ ↦ abs_ermLoss_le_of_isBoundedLoss hN hB x a)
    hmStar_meas hmStar_mem

/-- Unconstrained specialization of the ERM interchangeability equivalence to the whole decision
space `Set.univ`. -/
theorem lemma_erm_equivalence_univ {N : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [TopologicalSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [OpensMeasurableSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Fin N → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ}
    {B_ℓ : ℝ} {mStar : (Fin N → 𝒴) → 𝒜}
    (hN : 0 < N) (hX : Measurable X)
    (hℓ_meas : ∀ a, Measurable (fun y ↦ ℓ y a))
    (hℓ_cont : ∀ y, Continuous (ℓ y))
    (hB : IsBoundedLoss ℓ B_ℓ)
    (hmStar_meas : Measurable mStar) :
    (∀ m : (Fin N → 𝒴) → 𝒜, Measurable m →
        ermStaticExpectedLoss P X ℓ mStar ≤ ermStaticExpectedLoss P X ℓ m) ↔
      ∀ᵐ ω ∂P, IsMinOn (ermLoss ℓ (X ω)) Set.univ (mStar (X ω)) := by
  have h := lemma_erm_equivalence (P := P) (X := X) (𝒜₀ := Set.univ) (ℓ := ℓ) (B_ℓ := B_ℓ)
    (mStar := mStar) hN hX (fun a _ ↦ hℓ_meas a) (fun y ↦ (hℓ_cont y).continuousOn) hB
    hmStar_meas fun _ ↦ Set.mem_univ _
  simpa using h

/-- On a nonempty compact decision subset `𝒜₀` of a second-countable metric Borel space, there
exists a measurable ERM selector solving both the pointwise and static functional ERM problems,
and the infimum of the static expected empirical risk equals the expectation of the pointwise
minimum empirical risk. -/
theorem lemma_erm_optimal_value_eq {N : ℕ} {Ω 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MetricSpace 𝒜] [SecondCountableTopology 𝒜]
    [MeasurableSpace 𝒜] [BorelSpace 𝒜]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → Fin N → 𝒴} {𝒜₀ : Set 𝒜} {ℓ : 𝒴 → 𝒜 → ℝ}
    {B_ℓ : ℝ}
    (hN : 0 < N) (hX : Measurable X)
    (h𝒜₀_ne : 𝒜₀.Nonempty) (h𝒜₀_compact : IsCompact 𝒜₀)
    (hℓ_meas : ∀ a ∈ 𝒜₀, Measurable (fun y ↦ ℓ y a))
    (hℓ_cont : ∀ y, ContinuousOn (ℓ y) 𝒜₀)
    (hB : IsBoundedLoss ℓ B_ℓ) :
    (∃ mStar : (Fin N → 𝒴) → 𝒜, Measurable mStar ∧ (∀ x, mStar x ∈ 𝒜₀) ∧
        (∀ x, IsMinOn (ermLoss ℓ x) 𝒜₀ (mStar x)) ∧
        (∀ m : (Fin N → 𝒴) → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
          ermStaticExpectedLoss P X ℓ mStar ≤ ermStaticExpectedLoss P X ℓ m)) ∧
      sInf (ermStaticExpectedLoss P X ℓ ''
          {m : (Fin N → 𝒴) → 𝒜 | Measurable m ∧ ∀ x, m x ∈ 𝒜₀}) =
        ∫ ω, sInf ((ermLoss ℓ (X ω)) '' 𝒜₀) ∂P := by
  have hF_meas : ∀ a ∈ 𝒜₀, Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x a) :=
    fun a ha ↦ measurable_ermLoss_left hℓ_meas ha
  have hF_cont : ∀ x : Fin N → 𝒴, ContinuousOn (ermLoss ℓ x) 𝒜₀ :=
    continuousOn_ermLoss hℓ_cont
  have hF_bound : ∀ x : Fin N → 𝒴, ∀ a ∈ 𝒜₀, |ermLoss ℓ x a| ≤ B_ℓ :=
    fun x a _ ↦ abs_ermLoss_le_of_isBoundedLoss hN hB x a
  obtain ⟨mStar, hmStar_meas, hmStar_mem, hmStar_min⟩ :=
    MeasureTheory.exists_measurable_isMinOn_of_isCompact h𝒜₀_ne h𝒜₀_compact hF_meas hF_cont
  have hmStar_opt : ∀ m : (Fin N → 𝒴) → 𝒜, Measurable m → (∀ x, m x ∈ 𝒜₀) →
      ermStaticExpectedLoss P X ℓ mStar ≤ ermStaticExpectedLoss P X ℓ m :=
    (lemma_erm_equivalence hN hX hℓ_meas hℓ_cont hB hmStar_meas hmStar_mem).mpr
      (Filter.Eventually.of_forall fun ω ↦ hmStar_min (X ω))
  refine ⟨⟨mStar, hmStar_meas, hmStar_mem, hmStar_min, hmStar_opt⟩, ?_⟩
  rw [ermStaticExpectedLoss_def]
  exact MeasureTheory.sInf_measurable_integral_eq_integral_sInf hX h𝒜₀_ne h𝒜₀_compact
    hF_meas hF_cont hF_bound

end ErmEquivalence

/-! ### Boundedness, gradient interchange, and smoothness of the parametric ERM objective -/

section ParametricSmoothness

/-- Uniform boundedness of the parametric ERM objective `ermParametricExpectedLoss` under a
probability measure and a uniformly bounded loss function. -/
theorem abs_ermParametricExpectedLoss_le {N : ℕ} {Ω W 𝒴 𝒜 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin N → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ}
    {m : W → (Fin N → 𝒴) → 𝒜} {B_ℓ : ℝ}
    (hN : 0 < N) (hB : IsBoundedLoss ℓ B_ℓ) (w : W) :
    |ermParametricExpectedLoss P X ℓ m w| ≤ B_ℓ := by
  rw [ermParametricExpectedLoss_apply]
  have hle : ‖∫ ω, ermLoss ℓ (X ω) (m w (X ω)) ∂P‖ ≤ ∫ _ω, B_ℓ ∂P :=
    norm_integral_le_of_norm_le (integrable_const B_ℓ)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_ermLoss_le_of_isBoundedLoss hN hB (X ω) (m w (X ω)))
  simpa [Real.norm_eq_abs, MeasureTheory.integral_const, Measure.real] using hle

/-- Differentiation under the expectation for the parametric ERM objective
$\psi(w) = \mathbb{E}[\mathrm{ermLoss}(\ell, X, m_w(X))]$. -/
theorem hasGradientAt_ermParametricExpectedLoss {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin N → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ}
    (hN : 0 < N) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hX : Measurable X)
    (hℓ_meas : ∀ w', Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w' x)))
    (w : W)
    (hg_meas : StronglyMeasurable (fun x : Fin N → 𝒴 ↦ ermCompGrad gradℓ m Dm w x)) :
    HasGradientAt (ermParametricExpectedLoss P X ℓ m)
      (∫ ω, ermCompGrad gradℓ m Dm w (X ω) ∂P) w := by
  rw [ermParametricExpectedLoss_def]
  have hint : Integrable (fun ω ↦ ermLoss ℓ (X ω) (m w (X ω))) P :=
    Integrable.of_bound ((hℓ_meas w).comp hX).aestronglyMeasurable B_ℓ
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_ermLoss_le_of_isBoundedLoss hN hB (X ω) (m w (X ω)))
  have hres := ProbabilityTheory.hasGradientAt_integral_of_lipschitz (P := P)
    (F := fun w' ω ↦ ermLoss ℓ (X ω) (m w' (X ω)))
    (gradF := fun ω ↦ ermCompGrad gradℓ m Dm w (X ω)) (w₀ := w)
    hint (Filter.Eventually.of_forall fun w' ↦ ((hℓ_meas w').comp hX).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ hasGradientAt_erm_comp_loss hℓ hm (X ω) w)
    (hg_meas.comp_measurable hX).aestronglyMeasurable
    ⟨B_m * B_g, 1, zero_lt_one, Filter.Eventually.of_forall fun ω w' _ ↦
      abs_erm_comp_loss_sub_le hN hℓ hm (X ω) w' w⟩
  exact hres.2

/-- Explicit integral representation of the gradient of the parametric ERM objective. -/
theorem gradient_ermParametricExpectedLoss_eq {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin N → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ}
    (hN : 0 < N) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hX : Measurable X)
    (hℓ_meas : ∀ w', Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w' x)))
    (w : W)
    (hg_meas : StronglyMeasurable (fun x : Fin N → 𝒴 ↦ ermCompGrad gradℓ m Dm w x)) :
    gradient (ermParametricExpectedLoss P X ℓ m) w =
      ∫ ω, ermCompGrad gradℓ m Dm w (X ω) ∂P :=
  (hasGradientAt_ermParametricExpectedLoss hN hB hℓ hm hX hℓ_meas w hg_meas).gradient

/-- Lipschitz smoothness of the parametric ERM objective with composite smoothness constant
`smoothCompLip B_g L_g B_m L_m`. -/
theorem hasLipschitzGrad_ermParametricExpectedLoss {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin N → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ}
    (hN : 0 < N) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hX : Measurable X)
    (hℓ_meas : ∀ w, Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w x)))
    (hg_meas : ∀ w, StronglyMeasurable (fun x : Fin N → 𝒴 ↦ ermCompGrad gradℓ m Dm w x)) :
    TauCeti.HasLipschitzGrad (smoothCompLip B_g L_g B_m L_m)
      (ermParametricExpectedLoss P X ℓ m)
      (fun w ↦ ∫ ω, ermCompGrad gradℓ m Dm w (X ω) ∂P) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨smoothCompLip_nonneg (isSmoothLoss_iff.mp hℓ).1 (isSmoothLoss_iff.mp hℓ).2.1
      (isSmoothDecisionMap_iff.mp hm).2.1, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · have hfd :=
      (hasGradientAt_ermParametricExpectedLoss (P := P) hN hB hℓ hm hX hℓ_meas w
        (hg_meas w)).hasFDerivAt
    refine hfd.congr_fderiv ?_
    ext v
    simp
  · have hint : ∀ w, Integrable (fun ω ↦ ermCompGrad gradℓ m Dm w (X ω)) P := fun w ↦
      Integrable.of_bound ((hg_meas w).comp_measurable hX).aestronglyMeasurable (B_m * B_g)
        (Filter.Eventually.of_forall fun ω ↦ norm_ermCompGrad_le hN hℓ hm w (X ω))
    rw [← integral_sub (hint w₁) (hint w₂)]
    have hle :
        ‖∫ ω, (ermCompGrad gradℓ m Dm w₁ (X ω) - ermCompGrad gradℓ m Dm w₂ (X ω)) ∂P‖ ≤
          ∫ _ω, (smoothCompLip B_g L_g B_m L_m * ‖w₁ - w₂‖) ∂P :=
      norm_integral_le_of_norm_le (integrable_const _)
        (Filter.Eventually.of_forall fun ω ↦ norm_ermCompGrad_sub_le hN hℓ hm (X ω) w₁ w₂)
    simpa [MeasureTheory.integral_const, Measure.real] using hle

end ParametricSmoothness

/-! ### ERM SGD unbiasedness, convergence rate, and convergence in probability -/

section ErmTraining

private lemma stronglyMeasurable_alg2Iterate_and_grad {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {ℱ : Filtration ℕ mΩ}
    {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)}
    {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴}
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k)) :
    (∀ k, StronglyMeasurable[ℱ k] (alg2Iterate gradℓ m Dm η w₀ Xk k)) ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (alg2Grad gradℓ m Dm η w₀ Xk k)) := by
  have hw : ∀ k, StronglyMeasurable[ℱ k] (alg2Iterate gradℓ m Dm η w₀ Xk k) := by
    intro k
    induction k with
    | zero =>
      rw [alg2Iterate_zero]
      exact hw₀_meas
    | succ k ih =>
      have hwk_succ : StronglyMeasurable[ℱ (k + 1)] (alg2Iterate gradℓ m Dm η w₀ Xk k) :=
        ih.mono (ℱ.mono (Nat.le_succ k))
      have hgk_eq : alg2Grad gradℓ m Dm η w₀ Xk k =
          fun ω ↦ Function.uncurry (ermCompGrad gradℓ m Dm)
            (alg2Iterate gradℓ m Dm η w₀ Xk k ω, Xk k ω) := by
        ext ω
        exact alg2Grad_apply gradℓ m Dm η w₀ Xk k ω
      have hgk : StronglyMeasurable[ℱ (k + 1)] (alg2Grad gradℓ m Dm η w₀ Xk k) := by
        rw [hgk_eq]
        exact hG_meas.comp_measurable (hwk_succ.measurable.prodMk (hXk_meas k))
      have hsucc : alg2Iterate gradℓ m Dm η w₀ Xk (k + 1) =
          fun ω ↦ alg2Iterate gradℓ m Dm η w₀ Xk k ω -
            η k • alg2Grad gradℓ m Dm η w₀ Xk k ω := by
        ext ω
        exact alg2Iterate_succ gradℓ m Dm η w₀ Xk k ω
      rw [hsucc]
      exact hwk_succ.sub (hgk.const_smul (η k))
  refine ⟨hw, fun k ↦ ?_⟩
  have hwk_succ : StronglyMeasurable[ℱ (k + 1)] (alg2Iterate gradℓ m Dm η w₀ Xk k) :=
    (hw k).mono (ℱ.mono (Nat.le_succ k))
  have hgk_eq : alg2Grad gradℓ m Dm η w₀ Xk k =
      fun ω ↦ Function.uncurry (ermCompGrad gradℓ m Dm)
        (alg2Iterate gradℓ m Dm η w₀ Xk k ω, Xk k ω) := by
    ext ω
    exact alg2Grad_apply gradℓ m Dm η w₀ Xk k ω
  rw [hgk_eq]
  exact hG_meas.comp_measurable (hwk_succ.measurable.prodMk (hXk_meas k))

private lemma memLp_alg2Grad_of_filtration {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_g L_g B_m L_m : ℝ}
    {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴}
    (hN : 0 < N) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k)) (k : ℕ) :
    MemLp (alg2Grad gradℓ m Dm η w₀ Xk k) 2 P := by
  have hsm := ((stronglyMeasurable_alg2Iterate_and_grad (η := η) hG_meas hw₀_meas
    hXk_meas).2 k).mono (ℱ.le (k + 1))
  refine MemLp.of_bound hsm.aestronglyMeasurable (B_m * B_g)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [alg2Grad_apply]
  exact norm_ermCompGrad_le hN hℓ hm _ _

private lemma memLp_alg2Iterate_of_filtration {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_g L_g B_m L_m : ℝ}
    {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴}
    (hN : 0 < N) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k)) (k : ℕ) :
    MemLp (alg2Iterate gradℓ m Dm η w₀ Xk k) 2 P := by
  induction k with
  | zero =>
    rw [alg2Iterate_zero]
    exact hw₀_L2
  | succ k ih =>
    have hsucc : alg2Iterate gradℓ m Dm η w₀ Xk (k + 1) =
        fun ω ↦ alg2Iterate gradℓ m Dm η w₀ Xk k ω -
          η k • alg2Grad gradℓ m Dm η w₀ Xk k ω := by
      ext ω
      exact alg2Iterate_succ gradℓ m Dm η w₀ Xk k ω
    rw [hsucc]
    exact ih.sub
      ((memLp_alg2Grad_of_filtration (η := η) hN hℓ hm hG_meas hw₀_meas hXk_meas k).const_smul _)

private lemma condExp_norm_alg2Grad_sq_le {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_g L_g B_m L_m : ℝ}
    {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴}
    (hN : 0 < N) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k)) (k : ℕ) :
    P[fun ω ↦ ‖alg2Grad gradℓ m Dm η w₀ Xk k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun _ ↦ (B_m * B_g) ^ 2 := by
  have hg_L2 := memLp_alg2Grad_of_filtration (P := P) (η := η) hN hℓ hm hG_meas hw₀_meas hXk_meas k
  refine (condExp_mono (hg_L2.integrable_norm_pow (by norm_num))
    (integrable_const ((B_m * B_g) ^ 2)) ?_).trans ?_
  · exact Filter.Eventually.of_forall fun ω ↦ by
      dsimp only
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [alg2Grad_apply]
      exact norm_ermCompGrad_le hN hℓ hm _ _
  · rw [condExp_const (ℱ.le k)]

private lemma hasLipschitzGrad_erm_gradient {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin N → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ}
    (hN : 0 < N) (hB : IsBoundedLoss ℓ B_ℓ)
    (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g) (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hX : Measurable X)
    (hℓ_meas : ∀ w, Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w x)))
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm))) :
    TauCeti.HasLipschitzGrad (smoothCompLip B_g L_g B_m L_m)
      (ermParametricExpectedLoss P X ℓ m)
      (gradient (ermParametricExpectedLoss P X ℓ m)) := by
  have hg_slice : ∀ w, StronglyMeasurable (fun x : Fin N → 𝒴 ↦ ermCompGrad gradℓ m Dm w x) :=
    fun w ↦ hG_meas.comp_measurable (measurable_const.prodMk measurable_id)
  have hgrad_eq : (fun w ↦ ∫ ω, ermCompGrad gradℓ m Dm w (X ω) ∂P) =
      gradient (ermParametricExpectedLoss P X ℓ m) := by
    ext w
    exact (gradient_ermParametricExpectedLoss_eq hN hB hℓ hm hX hℓ_meas w (hg_slice w)).symm
  rw [← hgrad_eq]
  exact hasLipschitzGrad_ermParametricExpectedLoss hN hB hℓ hm hX hℓ_meas hg_slice

/-- Conditional unbiasedness of the ERM stochastic gradient with respect to any sub-$\sigma$-algebra
`𝒢` making the current iterate measurable and independent of the fresh sample batch `Xk k`. -/
theorem thm_equivalence_algo_2_part_i {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin N → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ}
    {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴} {k : ℕ}
    (hN : 0 < N) (h𝒢 : 𝒢 ≤ mΩ)
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hX : Measurable X) (hXk_meas : Measurable (Xk k))
    (hXk_law : P.map (Xk k) = P.map X)
    (hindep : Indep ((inferInstance : MeasurableSpace (Fin N → 𝒴)).comap (Xk k)) 𝒢 P)
    (hwk_meas : Measurable[𝒢] (alg2Iterate gradℓ m Dm η w₀ Xk k))
    (hℓ_meas : ∀ w, Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w x)))
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm))) :
    P[alg2Grad gradℓ m Dm η w₀ Xk k | 𝒢] =ᵐ[P]
      fun ω ↦ gradient (ermParametricExpectedLoss P X ℓ m)
        (alg2Iterate gradℓ m Dm η w₀ Xk k ω) := by
  have hwk_mΩ : Measurable (alg2Iterate gradℓ m Dm η w₀ Xk k) := hwk_meas.mono h𝒢 le_rfl
  have hG_int : Integrable (fun ω ↦
      ermCompGrad gradℓ m Dm (alg2Iterate gradℓ m Dm η w₀ Xk k ω) (Xk k ω)) P :=
    Integrable.of_bound
      (hG_meas.comp_measurable (hwk_mΩ.prodMk hXk_meas)).aestronglyMeasurable (B_m * B_g)
      (Filter.Eventually.of_forall fun ω ↦ norm_ermCompGrad_le hN hℓ hm _ _)
  have hmap_fin : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map (μ := P) (f := X)
  have hF_int : ∀ w' : W, Integrable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w' x)) (P.map X) :=
    fun w' ↦ Integrable.of_bound (hℓ_meas w').aestronglyMeasurable B_ℓ
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_ermLoss_le_of_isBoundedLoss hN hB x (m w' x))
  have hcond := (ProbabilityTheory.condExp_hasGradientAt_of_indep
    (m := mΩ) (𝒢 := 𝒢) (P := P) h𝒢 hwk_meas hXk_meas hindep hXk_law
    (F := fun w x ↦ ermLoss ℓ x (m w x)) (G := ermCompGrad gradℓ m Dm)
    hG_meas hG_int hF_int
    (fun _ ↦ Filter.Eventually.of_forall fun w' ↦ (hℓ_meas w').aestronglyMeasurable)
    (fun w' ↦ Filter.Eventually.of_forall fun x ↦ hasGradientAt_erm_comp_loss hℓ hm x w')
    (fun w' ↦
      (hG_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun w' ↦ ⟨B_m * B_g, 1, zero_lt_one, Filter.Eventually.of_forall fun x w'' _ ↦
      abs_erm_comp_loss_sub_le hN hℓ hm x w'' w'⟩)).2
  have hgrad_eq : alg2Grad gradℓ m Dm η w₀ Xk k =
      fun ω ↦ ermCompGrad gradℓ m Dm (alg2Iterate gradℓ m Dm η w₀ Xk k ω) (Xk k ω) := by
    ext ω
    exact alg2Grad_apply gradℓ m Dm η w₀ Xk k ω
  have hobj_eq : (fun w : W ↦ ∫ x, ermLoss ℓ x (m w x) ∂(P.map X)) =
      ermParametricExpectedLoss P X ℓ m := by
    ext w
    rw [integral_map hX.aemeasurable (hℓ_meas w).aestronglyMeasurable,
      ermParametricExpectedLoss_apply]
  rw [hgrad_eq, ← hobj_eq]
  exact hcond

/-- Unbiasedness of the ERM stochastic gradient conditioned directly on the current iterate
`alg2Iterate ... k` when the sample batch `Xk k` is independent of that iterate. -/
theorem thm_equivalence_algo_2_part_i_comap {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [MeasurableSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Fin N → 𝒴}
    {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜} {m : W → (Fin N → 𝒴) → 𝒜}
    {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)} {B_ℓ B_g L_g B_m L_m : ℝ}
    {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴} {k : ℕ}
    (hN : 0 < N) (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hX : Measurable X) (hXk_meas : Measurable (Xk k))
    (hXk_law : P.map (Xk k) = P.map X)
    (hwk_meas : Measurable (alg2Iterate gradℓ m Dm η w₀ Xk k))
    (hindep : IndepFun (Xk k) (alg2Iterate gradℓ m Dm η w₀ Xk k) P)
    (hℓ_meas : ∀ w, Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w x)))
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm))) :
    P[alg2Grad gradℓ m Dm η w₀ Xk k |
        MeasurableSpace.comap (alg2Iterate gradℓ m Dm η w₀ Xk k) inferInstance] =ᵐ[P]
      fun ω ↦ gradient (ermParametricExpectedLoss P X ℓ m)
        (alg2Iterate gradℓ m Dm η w₀ Xk k ω) :=
  thm_equivalence_algo_2_part_i hN hwk_meas.comap_le hB hℓ hm hX hXk_meas hXk_law hindep
    (Measurable.of_comap_le le_rfl) hℓ_meas hG_meas

/-- Explicit $O(1 / \sqrt{K})$ convergence rate of the expected squared gradient norm of the
parametric ERM objective at an inverse-step-size weighted randomly stopped iterate. -/
theorem thm_equivalence_algo_2_part_ii_rate {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → Fin N → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → (Fin N → 𝒴) → 𝒜} {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)}
    {B_ℓ B_g L_g B_m L_m c : ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴}
    {K : ℕ} {R : Ω → Fin K}
    (hN : 0 < N) (hK : 1 ≤ K) (hc : 0 < c)
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hX : Measurable X)
    (hℓ_meas : ∀ w, Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w x)))
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hindep_k : ∀ k, Indep ((inferInstance : MeasurableSpace (Fin N → 𝒴)).comap (Xk k)) (ℱ k) P)
    (hXk_law : ∀ k, P.map (Xk k) = P.map X)
    (hR : Measurable R)
    (hR_law : P.map R =
      invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
        (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one))))
    (hind : ∀ k : Fin K, IndepFun R
      (fun ω ↦ ‖gradient (ermParametricExpectedLoss P X ℓ m)
        (alg2Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1)) w₀ Xk
          ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    ∫ ω, ‖gradient (ermParametricExpectedLoss P X ℓ m)
        (alg2Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1)) w₀ Xk
          ((R ω : ℕ) + 1) ω)‖ ^ 2 ∂P ≤
      (3 * (2 * B_ℓ / c + c * smoothCompLip B_g L_g B_m L_m * (B_m * B_g) ^ 2 +
        2 * c ^ 2 * smoothCompLip B_g L_g B_m L_m ^ 2 * (B_m * B_g) ^ 2)) / Real.sqrt K := by
  let η : ℕ → ℝ := fun j ↦ c / Real.sqrt ((j : ℝ) + 1)
  have hsmooth := hasLipschitzGrad_erm_gradient (P := P) hN hB hℓ hm hX hℓ_meas hG_meas
  have hbd : ∀ w, -B_ℓ ≤ ermParametricExpectedLoss P X ℓ m w ∧
      ermParametricExpectedLoss P X ℓ m w ≤ B_ℓ :=
    fun w ↦ abs_le.mp (abs_ermParametricExpectedLoss_le hN hB w)
  have hw_meas := (stronglyMeasurable_alg2Iterate_and_grad (η := η) hG_meas hw₀_meas hXk_meas).1
  have hrate := ProbabilityTheory.invStepWeighted_randomizedStopping_rate (P := P) (ℱ := ℱ)
    hsmooth hbd hK hc
    (w := alg2Iterate gradℓ m Dm η w₀ Xk) (g := alg2Grad gradℓ m Dm η w₀ Xk)
    (G := B_m * B_g)
    (fun k _ ↦ hw_meas k)
    (fun k _ ↦ memLp_alg2Iterate_of_filtration hN hℓ hm hG_meas hw₀_meas hw₀_L2 hXk_meas k)
    (fun k _ ↦ memLp_alg2Grad_of_filtration hN hℓ hm hG_meas hw₀_meas hXk_meas k)
    (fun k _ ↦ thm_equivalence_algo_2_part_i hN (ℱ.le k) hB hℓ hm hX
      ((hXk_meas k).mono (ℱ.le (k + 1)) le_rfl) (hXk_law k) (hindep_k k)
      (hw_meas k).measurable hℓ_meas hG_meas)
    (fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ alg2Iterate_succ gradℓ m Dm η w₀ Xk k ω)
    (fun k _ ↦ condExp_norm_alg2Grad_sq_le hN hℓ hm hG_meas hw₀_meas hXk_meas k)
    hR hR_law hind
  have hsub : B_ℓ - -B_ℓ = 2 * B_ℓ := by ring
  rwa [hsub] at hrate

/-- Asymptotic $O(1 / \sqrt{K})$ convergence of the expected squared gradient norm of the
parametric ERM objective under inverse-step-size weighted randomized stopping. -/
theorem thm_equivalence_algo_2_part_ii_isBigO {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → Fin N → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → (Fin N → 𝒴) → 𝒜} {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)}
    {B_ℓ B_g L_g B_m L_m c : ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴}
    (hN : 0 < N) (hc : 0 < c)
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hX : Measurable X)
    (hℓ_meas : ∀ w, Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w x)))
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hindep_k : ∀ k, Indep ((inferInstance : MeasurableSpace (Fin N → 𝒴)).comap (Xk k)) (ℱ k) P)
    (hXk_law : ∀ k, P.map (Xk k) = P.map X)
    (R : ∀ K : ℕ, 1 ≤ K → Ω → Fin K)
    (hR : ∀ K (hK : 1 ≤ K), Measurable (R K hK))
    (hR_law : ∀ K (hK : 1 ≤ K), P.map (R K hK) =
      invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
        (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one))))
    (hind : ∀ K (hK : 1 ≤ K) (k : Fin K), IndepFun (R K hK)
      (fun ω ↦ ‖gradient (ermParametricExpectedLoss P X ℓ m)
        (alg2Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1)) w₀ Xk
          ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    (fun K : ℕ ↦ if hK : 1 ≤ K then
        ∫ ω, ‖gradient (ermParametricExpectedLoss P X ℓ m)
          (alg2Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1)) w₀ Xk
            ((R K hK ω : ℕ) + 1) ω)‖ ^ 2 ∂P else 0)
      =O[atTop] fun K : ℕ ↦ (1 : ℝ) / Real.sqrt K := by
  let η : ℕ → ℝ := fun j ↦ c / Real.sqrt ((j : ℝ) + 1)
  have hsmooth := hasLipschitzGrad_erm_gradient (P := P) hN hB hℓ hm hX hℓ_meas hG_meas
  have hbd : ∀ w, -B_ℓ ≤ ermParametricExpectedLoss P X ℓ m w ∧
      ermParametricExpectedLoss P X ℓ m w ≤ B_ℓ :=
    fun w ↦ abs_le.mp (abs_ermParametricExpectedLoss_le hN hB w)
  have hw_meas := (stronglyMeasurable_alg2Iterate_and_grad (η := η) hG_meas hw₀_meas hXk_meas).1
  exact ProbabilityTheory.invStepWeighted_randomizedStopping_isBigO (P := P) (ℱ := ℱ)
    hsmooth hbd hc
    (w := alg2Iterate gradℓ m Dm η w₀ Xk) (g := alg2Grad gradℓ m Dm η w₀ Xk)
    (G := B_m * B_g)
    hw_meas
    (fun k ↦ memLp_alg2Iterate_of_filtration hN hℓ hm hG_meas hw₀_meas hw₀_L2 hXk_meas k)
    (fun k ↦ memLp_alg2Grad_of_filtration hN hℓ hm hG_meas hw₀_meas hXk_meas k)
    (fun k ↦ thm_equivalence_algo_2_part_i hN (ℱ.le k) hB hℓ hm hX
      ((hXk_meas k).mono (ℱ.le (k + 1)) le_rfl) (hXk_law k) (hindep_k k)
      (hw_meas k).measurable hℓ_meas hG_meas)
    (fun k ↦ Filter.Eventually.of_forall fun ω ↦ alg2Iterate_succ gradℓ m Dm η w₀ Xk k ω)
    (fun k ↦ condExp_norm_alg2Grad_sq_le hN hℓ hm hG_meas hw₀_meas hXk_meas k)
    R hR hR_law hind

private lemma integrable_stopped_erm_grad_norm_sq {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → Fin N → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → (Fin N → 𝒴) → 𝒜} {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)}
    {B_ℓ B_g L_g B_m L_m : ℝ} {η : ℕ → ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴}
    {K : ℕ} {R : Ω → Fin K}
    (hN : 0 < N) (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m) (hX : Measurable X)
    (hℓ_meas : ∀ w, Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w x)))
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hR : Measurable R) :
    Integrable (fun ω ↦ ‖gradient (ermParametricExpectedLoss P X ℓ m)
      (alg2Iterate gradℓ m Dm η w₀ Xk ((R ω : ℕ) + 1) ω)‖ ^ 2) P := by
  have hsmooth := hasLipschitzGrad_erm_gradient (P := P) hN hB hℓ hm hX hℓ_meas hG_meas
  have hw_meas := (stronglyMeasurable_alg2Iterate_and_grad (η := η) hG_meas hw₀_meas hXk_meas).1
  have hsum_eq :
      (fun ω ↦ ‖gradient (ermParametricExpectedLoss P X ℓ m)
          (alg2Iterate gradℓ m Dm η w₀ Xk ((R ω : ℕ) + 1) ω)‖ ^ 2) =
        fun ω ↦ ∑ k : Fin K, Set.indicator (R ⁻¹' {k})
          (fun ω' ↦ ‖gradient (ermParametricExpectedLoss P X ℓ m)
            (alg2Iterate gradℓ m Dm η w₀ Xk ((k : ℕ) + 1) ω')‖ ^ 2) ω := by
    ext ω
    symm
    rw [Finset.sum_eq_single (R ω)]
    · simp
    · intro k _ hk
      exact Set.indicator_of_notMem (by simp [Ne.symm hk]) _
    · intro hmem
      exact absurd (Finset.mem_univ (R ω)) hmem
  have hf_meas : Measurable (fun ω ↦ ‖gradient (ermParametricExpectedLoss P X ℓ m)
      (alg2Iterate gradℓ m Dm η w₀ Xk ((R ω : ℕ) + 1) ω)‖ ^ 2) := by
    rw [hsum_eq]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hwk : Measurable (alg2Iterate gradℓ m Dm η w₀ Xk ((k : ℕ) + 1)) :=
      ((hw_meas ((k : ℕ) + 1)).mono (ℱ.le ((k : ℕ) + 1))).measurable
    have hterm : Measurable (fun ω' ↦ ‖gradient (ermParametricExpectedLoss P X ℓ m)
        (alg2Iterate gradℓ m Dm η w₀ Xk ((k : ℕ) + 1) ω')‖ ^ 2) :=
      ((hsmooth.continuous_grad.norm.pow 2).measurable).comp hwk
    exact hterm.indicator (hR (measurableSet_singleton k))
  have hgrad_bd : ∀ w : W, ‖gradient (ermParametricExpectedLoss P X ℓ m) w‖ ≤ B_m * B_g := by
    intro w
    have hg_slice : StronglyMeasurable (fun x : Fin N → 𝒴 ↦ ermCompGrad gradℓ m Dm w x) :=
      hG_meas.comp_measurable (measurable_const.prodMk measurable_id)
    rw [gradient_ermParametricExpectedLoss_eq hN hB hℓ hm hX hℓ_meas w hg_slice]
    have hle : ‖∫ ω, ermCompGrad gradℓ m Dm w (X ω) ∂P‖ ≤ ∫ _ω, (B_m * B_g) ∂P :=
      norm_integral_le_of_norm_le (integrable_const (B_m * B_g))
        (Filter.Eventually.of_forall fun ω ↦ norm_ermCompGrad_le hN hℓ hm w (X ω))
    simpa [MeasureTheory.integral_const, Measure.real] using hle
  refine Integrable.of_bound hf_meas.aestronglyMeasurable ((B_m * B_g) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_bd _) 2

/-- Markov tail bound for the squared gradient norm of the parametric ERM objective at an
inverse-step-size weighted randomly stopped iterate. -/
theorem thm_equivalence_algo_2_markov_bound {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → Fin N → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → (Fin N → 𝒴) → 𝒜} {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)}
    {B_ℓ B_g L_g B_m L_m c ε : ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴}
    {K : ℕ} {R : Ω → Fin K}
    (hN : 0 < N) (hK : 1 ≤ K) (hc : 0 < c) (hε : 0 < ε)
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hX : Measurable X)
    (hℓ_meas : ∀ w, Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w x)))
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hindep_k : ∀ k, Indep ((inferInstance : MeasurableSpace (Fin N → 𝒴)).comap (Xk k)) (ℱ k) P)
    (hXk_law : ∀ k, P.map (Xk k) = P.map X)
    (hR : Measurable R)
    (hR_law : P.map R =
      invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
        (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one))))
    (hind : ∀ k : Fin K, IndepFun R
      (fun ω ↦ ‖gradient (ermParametricExpectedLoss P X ℓ m)
        (alg2Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1)) w₀ Xk
          ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    P.real {ω | ε ≤ ‖gradient (ermParametricExpectedLoss P X ℓ m)
        (alg2Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1)) w₀ Xk
          ((R ω : ℕ) + 1) ω)‖ ^ 2} ≤
      (3 * (2 * B_ℓ / c + c * smoothCompLip B_g L_g B_m L_m * (B_m * B_g) ^ 2 +
        2 * c ^ 2 * smoothCompLip B_g L_g B_m L_m ^ 2 * (B_m * B_g) ^ 2)) /
        (ε * Real.sqrt K) := by
  have hint := integrable_stopped_erm_grad_norm_sq (P := P) (ℱ := ℱ)
    (η := fun j ↦ c / Real.sqrt ((j : ℝ) + 1))
    hN hB hℓ hm hX hℓ_meas hG_meas hw₀_meas hXk_meas hR
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint ε
  have hrate := thm_equivalence_algo_2_part_ii_rate hN hK hc hB hℓ hm hX hℓ_meas hG_meas
    hw₀_meas hw₀_L2 hXk_meas hindep_k hXk_law hR hR_law hind
  rw [mul_comm ε (Real.sqrt K), ← div_div, le_div_iff₀' hε]
  exact hmarkov.trans hrate

/-- Convergence in probability to zero of the squared gradient norm of the parametric ERM
objective at the inverse-step-size weighted randomly stopped iterates. -/
theorem thm_equivalence_algo_2_tendsto_prob_zero {N : ℕ} {Ω W 𝒴 𝒜 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒴]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup 𝒜] [InnerProductSpace ℝ 𝒜] [CompleteSpace 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Ω → Fin N → 𝒴} {ℓ : 𝒴 → 𝒜 → ℝ} {gradℓ : 𝒴 → 𝒜 → 𝒜}
    {m : W → (Fin N → 𝒴) → 𝒜} {Dm : W → (Fin N → 𝒴) → (W →L[ℝ] 𝒜)}
    {B_ℓ B_g L_g B_m L_m c : ℝ} {w₀ : Ω → W} {Xk : ℕ → Ω → Fin N → 𝒴}
    (hN : 0 < N) (hc : 0 < c)
    (hB : IsBoundedLoss ℓ B_ℓ) (hℓ : IsSmoothLoss ℓ gradℓ B_g L_g)
    (hm : IsSmoothDecisionMap m Dm B_m L_m)
    (hX : Measurable X)
    (hℓ_meas : ∀ w, Measurable (fun x : Fin N → 𝒴 ↦ ermLoss ℓ x (m w x)))
    (hG_meas : StronglyMeasurable (Function.uncurry (ermCompGrad gradℓ m Dm)))
    (hw₀_meas : StronglyMeasurable[ℱ 0] w₀) (hw₀_L2 : MemLp w₀ 2 P)
    (hXk_meas : ∀ k, Measurable[ℱ (k + 1)] (Xk k))
    (hindep_k : ∀ k, Indep ((inferInstance : MeasurableSpace (Fin N → 𝒴)).comap (Xk k)) (ℱ k) P)
    (hXk_law : ∀ k, P.map (Xk k) = P.map X)
    (R : ∀ K : ℕ, 1 ≤ K → Ω → Fin K)
    (hR : ∀ K (hK : 1 ≤ K), Measurable (R K hK))
    (hR_law : ∀ K (hK : 1 ≤ K), P.map (R K hK) =
      invStepWeightedMeasure (fun k ↦ c / Real.sqrt ((k : ℝ) + 1)) K hK
        (fun k _ ↦ div_pos hc (Real.sqrt_pos.mpr
          (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one))))
    (hind : ∀ K (hK : 1 ≤ K) (k : Fin K), IndepFun (R K hK)
      (fun ω ↦ ‖gradient (ermParametricExpectedLoss P X ℓ m)
        (alg2Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1)) w₀ Xk
          ((k : ℕ) + 1) ω)‖ ^ 2) P) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun K : ℕ ↦ if hK : 1 ≤ K then
          P.real {ω | ε ≤ ‖gradient (ermParametricExpectedLoss P X ℓ m)
            (alg2Iterate gradℓ m Dm (fun j ↦ c / Real.sqrt ((j : ℝ) + 1)) w₀ Xk
              ((R K hK ω : ℕ) + 1) ω)‖ ^ 2} else 0)
        atTop (𝓝 0) := by
  intro ε hε
  let C : ℝ := 3 * (2 * B_ℓ / c + c * smoothCompLip B_g L_g B_m L_m * (B_m * B_g) ^ 2 +
    2 * c ^ 2 * smoothCompLip B_g L_g B_m L_m ^ 2 * (B_m * B_g) ^ 2)
  have hupper : Tendsto (fun K : ℕ ↦ C / (ε * Real.sqrt K)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun K : ℕ ↦ Real.sqrt K) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun K : ℕ ↦ ε * Real.sqrt K) atTop atTop :=
      Tendsto.const_mul_atTop hε hsqrt
    have hinv : Tendsto (fun K : ℕ ↦ (ε * Real.sqrt K)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hmul
    simpa [div_eq_mul_inv] using hinv.const_mul C
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩) hupper
  · simp only [hK, ↓reduceDIte]
    exact measureReal_nonneg
  · simp only [hK, ↓reduceDIte]
    exact thm_equivalence_algo_2_markov_bound hN hK hc hε hB hℓ hm hX hℓ_meas hG_meas
      hw₀_meas hw₀_L2 hXk_meas hindep_k hXk_law (hR K hK) (hR_law K hK) (hind K hK)

end ErmTraining

end Papers.arxiv_2306_04174

end
end
