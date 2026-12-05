module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Youn Ahn, Himchan Jeong, Yang Lu, Mario
   V. Wüthrich, "A Classification of Observation-Driven State-Space Count Models for Panel
   Data", arXiv:2308.16058 (v1), https://arxiv.org/abs/2308.16058. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CondVar
public import Papers.arxiv_2308_16058.Model

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Moment Theory, Conditional Moments, and Total Variance Decompositions

Automatic $L^2$ integrability, exact conditional expectations and conditional variances,
first- and second-order moment identities, total variance decompositions, and the shape-ratio
variance recursion for the extended Harvey--Fernandes state-space count model of Jae Youn Ahn,
Himchan Jeong, Yang Lu, and Mario V. Wüthrich, *A Classification of Observation-Driven
State-Space Count Models for Panel Data* (`arXiv:2308.16058v1`):

1. **Automatic $L^2$ integrability and a.s. positivity**: every `ExtendedHFProcess` satisfies
   $\Theta_t > 0$ almost surely and has finite second moments for $\alpha_{t+1|t}$, $\Theta_t$,
   $Y_t$, and $\alpha_{t+1}$ at every time $t \ge 0$, proved unconditionally by induction on $t$.
2. **Exact conditional expectations and conditional variances**: closed-form expressions for
   $P[Y_t \mid \mathcal{F}_{t-1}]$, $\mathrm{Var}[Y_t \mid \mathcal{F}_{t-1}]$,
   $P[\Theta_t \mid \mathcal{F}_t]$, $\mathrm{Var}[\Theta_t \mid \mathcal{F}_t]$,
   $P[\Theta_{t+1} \mid \mathcal{F}_t]$, $\mathrm{Var}[\Theta_{t+1} \mid \mathcal{F}_t]$,
   $P[Y_t \mid \Theta_t]$, and $\mathrm{Var}[Y_t \mid \Theta_t]$.
3. **Unconditional moments and conditional-moment identities**: mean stationarity
   $E[\Theta_t] = 1$, $E[Y_t] = \lambda_t$, $E[\alpha_{t+1|t}] = \beta_{t+1|t}$,
   $E[\alpha_{t+1}] = \beta_{t+1}$, expected conditional variances, and scaling of the variance
   of the predictive conditional mean.
4. **Total variance decompositions**: closed-form total variance formulas for $\Theta_0$,
   $\Theta_t$, $\Theta_{t+1}$, strict positivity $\mathrm{Var}(\Theta_t) > 0$, and the count
   variance decomposition $\mathrm{Var}(Y_t) = \lambda_t + \lambda_t^2 \mathrm{Var}(\Theta_t)$.
5. **Shape-ratio variance recursion**: initial value, one-step recursion, and strict positivity
   of $\mathrm{Var}(\alpha_{t+1} / \beta_{t+1})$ at observed periods.

## Main declarations

- `Papers.arxiv_2308_16058.variance_eq_integral_condVar_add_variance_condExp`.
- `Papers.arxiv_2308_16058.ExtendedHFProcess.ae_pos_theta`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.memLp_two_shapePred`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.memLp_two_theta`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.memLp_two_Y`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.memLp_two_shapeFilt`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.integrable_shapePred`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.integrable_theta`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.integrable_Y`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.integrable_shapeFilt`.
- `Papers.arxiv_2308_16058.ExtendedHFProcess.condExp_Y_pred`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condVar_Y_pred`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condExp_theta_filt`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condVar_theta_filt`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condExp_theta_pred`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condVar_theta_pred`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condExp_Y_given_theta`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.condVar_Y_given_theta`.
- `Papers.arxiv_2308_16058.ExtendedHFProcess.integral_shapePred`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.integral_shapeFilt`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.integral_theta`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.integral_Y`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.integral_condVar_theta_filt`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.integral_condVar_theta_pred`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_condExp_theta_pred`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.lemma_moments`.
- `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_theta_zero`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_theta_eq`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_theta_eq_shapeFilt`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_theta_succ_eq`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_theta_succ_eq_shapeFilt`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_theta_pos`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_Y_eq`.
- `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_shapeFilt_div_rateFilt_zero`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_shapeFilt_div_rateFilt_succ`,
  `Papers.arxiv_2308_16058.ExtendedHFProcess.variance_shapeFilt_div_rateFilt_pos`.

## Source correspondence

- `main.tex` (`arXiv:2308.16058v1`):
  - Section 2.1, predictive mean `\eqref{predictivemean}`: `ExtendedHFProcess.condExp_Y_pred`,
    `ExtendedHFProcess.condVar_Y_pred`.
  - Section 3.2 and Appendix A.1, Lemma `\label{lem.app.1}` (parts i--iv):
    `ExtendedHFProcess.integral_shapePred`, `ExtendedHFProcess.integral_shapeFilt`,
    `ExtendedHFProcess.integral_theta`, `ExtendedHFProcess.integral_Y`,
    `ExtendedHFProcess.integral_condVar_theta_filt`,
    `ExtendedHFProcess.integral_condVar_theta_pred`,
    `ExtendedHFProcess.variance_condExp_theta_pred`, `ExtendedHFProcess.lemma_moments`.
  - Section 3.2, total variance equations `\eqref{nextvariance}` and `\eqref{previousvar3iance}`:
    `ExtendedHFProcess.variance_theta_zero`, `ExtendedHFProcess.variance_theta_eq`,
    `ExtendedHFProcess.variance_theta_eq_shapeFilt`,
    `ExtendedHFProcess.variance_theta_succ_eq`,
    `ExtendedHFProcess.variance_theta_succ_eq_shapeFilt`,
    `ExtendedHFProcess.variance_theta_pos`.
  - Appendix A.3, count variance decomposition `\eqref{variance decomposition Y}`:
    `ExtendedHFProcess.condExp_Y_given_theta`, `ExtendedHFProcess.condVar_Y_given_theta`,
    `ExtendedHFProcess.variance_Y_eq`.
  - Appendix A.4, `\eqref{step1}`--`\eqref{step2}` and shape-ratio variance recursion:
    `ExtendedHFProcess.variance_shapeFilt_div_rateFilt_zero`,
    `ExtendedHFProcess.variance_shapeFilt_div_rateFilt_succ`,
    `ExtendedHFProcess.variance_shapeFilt_div_rateFilt_pos`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2308_16058

/-! ### 1. General conditional-distribution moment and total-variance helpers -/

section Helpers

/-- Law of total variance for a square-integrable real random variable conditioned on a
sub-$\sigma$-algebra: $\mathrm{Var}(X) = E[\mathrm{Var}(X \mid m)] + \mathrm{Var}(E[X \mid m])$. -/
theorem variance_eq_integral_condVar_add_variance_condExp
    {Ω : Type*} {m₀ m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    variance X μ = ∫ ω, Var[X; μ | m] ω ∂μ + variance (μ[X | m]) μ :=
  (integral_condVar_add_variance_condExp hm hX).symm

/-- Integrability of an `m`-strongly measurable function with respect to `P.trim hm` is
equivalent to integrability with respect to `P`. -/
private theorem integrable_trim_iff {Ω : Type*} {mΩ m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) :
    Integrable f (P.trim hm) ↔ Integrable f P := by
  have hfin : HasFiniteIntegral f (P.trim hm) ↔ HasFiniteIntegral f P := by
    simp only [HasFiniteIntegral, lintegral_trim hm hf.eNorm]
  exact ⟨fun h ↦ ⟨(hf.mono hm).aestronglyMeasurable, hfin.mp h.2⟩,
    fun h ↦ ⟨hf.aestronglyMeasurable, hfin.mpr h.2⟩⟩

/-- Trimming a probability measure to a sub-$\sigma$-algebra yields a probability measure. -/
private theorem isProbabilityMeasure_trim {Ω : Type*} {mΩ m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {P : Measure[mΩ] Ω} [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.trim hm) :=
  ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩

/-- Joint pushforward equality of `HasCondDistrib X id κ P` rewritten in terms of `P.trim hm`. -/
private theorem map_prodMk_eq_trim_compProd {Ω β : Type*} {mΩ m : MeasurableSpace Ω}
    [MeasurableSpace β] (hm : m ≤ mΩ) {P : Measure[mΩ] Ω} {X : Ω → β}
    {κ : @Kernel Ω β m inferInstance} (hcond : @HasCondDistrib Ω Ω β mΩ m _ X id κ P) :
    @Measure.map Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) P = P.trim hm ⊗ₘ κ := by
  have hmap := hcond.map_eq
  dsimp only [id] at hmap
  rwa [← trim_eq_map hm] at hmap

/-- Almost-everywhere membership transfer from a conditional distribution kernel `κ` on a
sub-$\sigma$-algebra `m ≤ mΩ` to the marginal law of `X`. -/
private theorem ae_mem_of_hasCondDistrib {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} (hX : Measurable X) {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {κ : @Kernel Ω β m inferInstance} [IsMarkovKernel κ]
    (hcond : @HasCondDistrib Ω Ω β mΩ m _ X id κ P)
    {S : Set β} (hS : MeasurableSet S) (hκ : ∀ ω, ∀ᵐ y ∂κ ω, y ∈ S) :
    ∀ᵐ ω ∂P, X ω ∈ S := by
  rw [ae_iff]
  have hprod : @Measurable Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) :=
    (measurable_id'' hm).prodMk hX
  let _ := isProbabilityMeasure_trim (P := P) hm
  have hpre : {ω | ¬X ω ∈ S} = (fun ω ↦ (ω, X ω)) ⁻¹' (Set.univ ×ˢ Sᶜ) := by
    ext ω; simp
  rw [hpre, ← @Measure.map_apply Ω (Ω × β) mΩ (m.prod inferInstance) P (fun ω ↦ (ω, X ω))
      hprod (Set.univ ×ˢ Sᶜ) (MeasurableSet.univ.prod hS.compl),
    map_prodMk_eq_trim_compProd hm hcond,
    @Measure.compProd_apply_prod Ω β m _ (P.trim hm) κ _ _ Set.univ Sᶜ
      MeasurableSet.univ hS.compl,
    Measure.restrict_univ]
  have hzero : ∀ ω, κ ω Sᶜ = 0 := fun ω ↦ ae_iff.mp (hκ ω)
  simp [hzero]

/-- Transfer of integrability from a conditional distribution kernel `κ` to `φ ∘ X`. -/
private theorem integrable_comp_of_hasCondDistrib {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} (hX : Measurable X) {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {κ : @Kernel Ω β m inferInstance} [IsMarkovKernel κ]
    (hcond : @HasCondDistrib Ω Ω β mΩ m _ X id κ P)
    {φ : β → ℝ} (hφ : Measurable φ)
    (hφ_int : ∀ ω, Integrable φ (κ ω))
    (hnorm_int : Integrable (fun ω ↦ ∫ y, ‖φ y‖ ∂κ ω) P) :
    Integrable (fun ω ↦ φ (X ω)) P := by
  have hprod : @Measurable Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) :=
    (measurable_id'' hm).prodMk hX
  let _ := isProbabilityMeasure_trim (P := P) hm
  let Φ : Ω × β → ℝ := fun p ↦ φ p.2
  have hΦ_sm : @StronglyMeasurable (Ω × β) ℝ _ (m.prod inferInstance) Φ :=
    hφ.stronglyMeasurable.comp_measurable (@measurable_snd Ω β m _)
  have hnorm_sm : StronglyMeasurable[m] (fun ω ↦ ∫ y, ‖φ y‖ ∂κ ω) :=
    hφ.norm.stronglyMeasurable.integral_kernel
  have hΦ_int_cp : Integrable Φ (P.trim hm ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff hΦ_sm.aestronglyMeasurable]
    exact ⟨Eventually.of_forall hφ_int, (integrable_trim_iff hm hnorm_sm).mpr hnorm_int⟩
  have hΦ_int_map : Integrable Φ
      (@Measure.map Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) P) :=
    (map_prodMk_eq_trim_compProd hm hcond).symm ▸ hΦ_int_cp
  exact (integrable_map_measure hΦ_sm.aestronglyMeasurable hprod.aemeasurable).mp hΦ_int_map

/-- Exact conditional expectation of `φ ∘ X` given a sub-$\sigma$-algebra `m` via a regular
conditional distribution kernel `κ`. -/
private theorem condExp_comp_of_hasCondDistrib {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} (hX : Measurable X) {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {κ : @Kernel Ω β m inferInstance} [IsMarkovKernel κ]
    (hcond : @HasCondDistrib Ω Ω β mΩ m _ X id κ P)
    {φ : β → ℝ} (hφ : Measurable φ) (hφX : Integrable (fun ω ↦ φ (X ω)) P) :
    P[fun ω ↦ φ (X ω) | m] =ᵐ[P] fun ω ↦ ∫ y, φ y ∂κ ω := by
  let f : Ω → ℝ := fun ω ↦ ∫ y, φ y ∂κ ω
  have hf_sm : StronglyMeasurable[m] f := hφ.stronglyMeasurable.integral_kernel
  have hprod : @Measurable Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) :=
    (measurable_id'' hm).prodMk hX
  have hmap := map_prodMk_eq_trim_compProd hm hcond
  let _ := isProbabilityMeasure_trim (P := P) hm
  let Φ₀ : Ω × β → ℝ := fun p ↦ φ p.2
  have hΦ₀_sm : @StronglyMeasurable (Ω × β) ℝ _ (m.prod inferInstance) Φ₀ :=
    hφ.stronglyMeasurable.comp_measurable (@measurable_snd Ω β m _)
  have hΦ₀_int_cp : Integrable Φ₀ (P.trim hm ⊗ₘ κ) :=
    hmap ▸ (integrable_map_measure hΦ₀_sm.aestronglyMeasurable hprod.aemeasurable).mpr hφX
  have hnorm_trim : Integrable (fun ω ↦ ∫ y, ‖φ y‖ ∂κ ω) (P.trim hm) :=
    ((Measure.integrable_compProd_iff hΦ₀_sm.aestronglyMeasurable).mp hΦ₀_int_cp).2
  have hf_trim : Integrable f (P.trim hm) :=
    hnorm_trim.mono' hf_sm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_integral_le_integral_norm φ)
  have hf_int : Integrable f P := (integrable_trim_iff hm hf_sm).mp hf_trim
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hφX (fun _ _ _ ↦ hf_int.integrableOn)
    ?_ hf_sm.aestronglyMeasurable).symm
  intro s hs _
  let Φ : Ω × β → ℝ := (s ×ˢ Set.univ).indicator Φ₀
  have hΦ_sm : @StronglyMeasurable (Ω × β) ℝ _ (m.prod inferInstance) Φ :=
    hΦ₀_sm.indicator (hs.prod MeasurableSet.univ)
  have hΦ_comp : Φ ∘ (fun ω ↦ (ω, X ω)) = s.indicator (fun ω ↦ φ (X ω)) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [Φ, Φ₀, hω]
  have hΦ_int_map : Integrable Φ
      (@Measure.map Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) P) :=
    (integrable_map_measure hΦ_sm.aestronglyMeasurable hprod.aemeasurable).mpr
      (hΦ_comp ▸ hφX.indicator (hm s hs))
  have h_lhs : ∫ ω in s, φ (X ω) ∂P =
      ∫ p, Φ p ∂(@Measure.map Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) P) := by
    rw [← integral_indicator (hm s hs),
      integral_map hprod.aemeasurable hΦ_sm.aestronglyMeasurable]
    exact congrArg (fun g ↦ ∫ ω, g ω ∂P) hΦ_comp.symm
  have h_rhs : ∫ ω in s, f ω ∂P = ∫ p, Φ p ∂(P.trim hm ⊗ₘ κ) := by
    rw [setIntegral_trim hm hf_sm hs, ← integral_indicator hs,
      Measure.integral_compProd (hmap ▸ hΦ_int_map)]
    congr 1; ext ω
    by_cases hω : ω ∈ s <;> simp [Φ, Φ₀, f, hω]
  rw [h_rhs, ← hmap, ← h_lhs]

/-- Exact conditional variance of `φ ∘ X` given a sub-$\sigma$-algebra `m` via a regular
conditional distribution kernel `κ`. -/
private theorem condVar_comp_of_hasCondDistrib {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} (hX : Measurable X) {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {κ : @Kernel Ω β m inferInstance} [IsMarkovKernel κ]
    (hcond : @HasCondDistrib Ω Ω β mΩ m _ X id κ P)
    {φ : β → ℝ} (hφ : Measurable φ) (hφX : MemLp (fun ω ↦ φ (X ω)) 2 P)
    (hκLp : ∀ ω, MemLp φ 2 (κ ω)) :
    Var[fun ω ↦ φ (X ω); P | m] =ᵐ[P] fun ω ↦ variance φ (κ ω) := by
  have hce1 := @condExp_comp_of_hasCondDistrib Ω β mΩ _ P _ X hX m hm κ _ hcond φ hφ
    (hφX.integrable one_le_two)
  have hce2 := @condExp_comp_of_hasCondDistrib Ω β mΩ _ P _ X hX m hm κ _ hcond
    (fun y ↦ (φ y) ^ 2) (hφ.pow_const 2) hφX.integrable_sq
  have hsq : (fun ω ↦ φ (X ω)) ^ 2 = fun ω ↦ (φ (X ω)) ^ 2 := rfl
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp hm hφX, hce2, hce1] with ω hcv h2 h1
  simp only [Pi.sub_apply, Pi.pow_apply] at hcv h2 h1 ⊢
  rw [hcv, hsq, h2, h1, variance_eq_sub (hκLp ω)]
  rfl

/-- Lifting `HasCondDistrib Y Z κ P` to a regular conditional distribution on the comap
$\sigma$-algebra `MeasurableSpace.comap Z inferInstance`. -/
private theorem hasCondDistrib_comap_of_hasCondDistrib {Ω β γ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] [mγ : MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → β} {Z : Ω → γ} (hY : Measurable Y) (hZ : Measurable Z)
    {κ : Kernel γ β} [IsMarkovKernel κ] (hcond : HasCondDistrib Y Z κ P) :
    @HasCondDistrib Ω Ω β mΩ (mγ.comap Z) _ Y id
      (κ.comap Z (measurable_iff_comap_le.mpr le_rfl)) P := by
  have hm : mγ.comap Z ≤ mΩ := hZ.comap_le
  have hZm : @Measurable Ω γ (mγ.comap Z) mγ Z := measurable_iff_comap_le.mpr le_rfl
  let κ' : @Kernel Ω β (mγ.comap Z) inferInstance := κ.comap Z hZm
  have hprod : @Measurable Ω (Ω × β) mΩ ((mγ.comap Z).prod inferInstance) (fun ω ↦ (ω, Y ω)) :=
    (measurable_id'' hm).prodMk hY
  refine ⟨@Measurable.aemeasurable Ω (Ω × β) mΩ ((mγ.comap Z).prod inferInstance) _ _ hprod, ?_⟩
  rw [← trim_eq_map hm]
  let _ : IsProbabilityMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩
  let _ : IsProbabilityMeasure
      (@Measure.map Ω (Ω × β) mΩ ((mγ.comap Z).prod inferInstance) (fun ω ↦ (ω, Y ω)) P) :=
    ⟨by
      rw [@Measure.map_apply Ω (Ω × β) mΩ ((mγ.comap Z).prod inferInstance) P (fun ω ↦ (ω, Y ω))
        hprod Set.univ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let _ : IsProbabilityMeasure (P.map Z) :=
    ⟨by rw [Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine @Measure.ext_prod Ω β (mγ.comap Z) _ _ _ _ fun {s u} hs hu ↦ ?_
  dsimp only [id]
  rw [@Measure.map_apply Ω (Ω × β) mΩ ((mγ.comap Z).prod inferInstance) P (fun ω ↦ (ω, Y ω)) hprod
        (s ×ˢ u) (hs.prod hu),
    @Measure.compProd_apply_prod Ω β (mγ.comap Z) _ (P.trim hm) κ' _ _ s u hs hu,
    setLIntegral_trim hm (κ'.measurable_coe hu) hs]
  obtain ⟨A, hA, rfl⟩ := hs
  have hpre : (fun ω ↦ (ω, Y ω)) ⁻¹' ((Z ⁻¹' A) ×ˢ u) = (fun ω ↦ (Z ω, Y ω)) ⁻¹' (A ×ˢ u) := rfl
  rw [hpre, ← Measure.map_apply (hZ.prodMk hY) (hA.prod hu), hcond.map_eq,
    Measure.compProd_apply_prod hA hu, ← lintegral_indicator hA,
    lintegral_map ((κ.measurable_coe hu).indicator hA) hZ, ← lintegral_indicator (hZ hA)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : Z ω ∈ A <;> simp [κ', hω]

/-- Real cast of a Poisson count lies in $L^2(\mathrm{Pois}(r))$ for every $r \ge 0$. -/
private theorem memLp_natCast_poissonMeasure (r : ℝ≥0) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure r) := by
  have h := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).mp h

/-- Second raw moment of a Poisson count is $r^2 + r$. -/
private theorem integral_sq_natCast_poissonMeasure (r : ℝ≥0) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂poissonMeasure r = (r : ℝ) ^ 2 + (r : ℝ) := by
  have h : ∫ x : ℝ, x ^ 2 ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = (r : ℝ) ^ 2 + (r : ℝ) :=
    TauCeti.Probability.integral_sq_map_cast_poissonMeasure r
  rwa [integral_map (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable
    ((continuous_pow 2).measurable.aestronglyMeasurable)] at h

/-- Real cast of a Negative Binomial count lies in $L^2$ under `predictiveCountKernel`. -/
private theorem memLp_natCast_predictiveCountKernel (R : ThinningRates) {Ω : Type*}
    (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (predictiveCountKernel R Y t ω) := by
  rw [predictiveCountKernel_apply]
  have ha := shapePred_pos R Y t ω
  have hβ := ratePred_pos R t
  have hlam := R.lam_pos t
  have hp : 0 < ratePred R t / (ratePred R t + R.lam t) := div_pos hβ (add_pos hβ hlam)
  have hp1 : ratePred R t / (ratePred R t + R.lam t) ≤ 1 :=
    (div_le_one (add_pos hβ hlam)).mpr (by linarith)
  have h : MemLp id 2
      ((TauCeti.Probability.negativeBinomialMeasure (shapePred R Y t ω)
        (ratePred R t / (ratePred R t + R.lam t))).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).mp h

end Helpers

/-! ### 2. Automatic $L^2$ integrability and positivity -/

namespace ExtendedHFProcess

variable {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}

/-- Every latent state variable $\Theta_t$ is almost surely strictly positive. -/
theorem ae_pos_theta (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    ∀ᵐ ω ∂P, 0 < Θ t ω :=
  ae_mem_of_hasCondDistrib (hM.measurable_Θ t)
    (obsSigmaPred_le hM.measurable_Y R.observed t)
    (hM.condDistrib_Θ_pred_all t) measurableSet_Ioi fun ω ↦ by
      rw [predictiveStateKernel_apply]
      exact TauCeti.Probability.ae_pos_gammaMeasure (shapePred R Y t ω) (ratePred R t)

/-- Auxiliary step: $L^2$ membership of $\alpha_{t+1|t}$ implies $L^2$ membership of $\Theta_t$. -/
private theorem memLp_two_theta_of_shapePred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ)
    (hPred : MemLp (shapePred R Y t) 2 P) :
    MemLp (Θ t) 2 P := by
  rw [memLp_two_iff_integrable_sq (hM.measurable_Θ t).aestronglyMeasurable]
  refine integrable_comp_of_hasCondDistrib (hM.measurable_Θ t)
    (obsSigmaPred_le hM.measurable_Y R.observed t)
    (hM.condDistrib_Θ_pred_all t) (measurable_id.pow_const 2) (fun ω ↦ ?_) ?_
  · rw [predictiveStateKernel_apply]
    exact TauCeti.Probability.integrable_pow_gammaMeasure
      (shapePred_pos R Y t ω) (ratePred_pos R t) 2
  · have hnorm_eq : (fun ω ↦ ∫ x, ‖x ^ 2‖ ∂predictiveStateKernel R Y t ω) =
        fun ω ↦ ((shapePred R Y t ω) ^ 2 + shapePred R Y t ω) / (ratePred R t) ^ 2 := by
      ext ω
      rw [predictiveStateKernel_apply]
      have hnonneg : (fun x : ℝ ↦ ‖x ^ 2‖) = fun x : ℝ ↦ x ^ 2 := by
        ext x; rw [Real.norm_of_nonneg (sq_nonneg x)]
      rw [hnonneg, TauCeti.Probability.integral_sq_gammaMeasure
        (shapePred_pos R Y t ω) (ratePred_pos R t)]
      ring
    dsimp only [id]
    rw [hnorm_eq]
    exact (hPred.integrable_sq.add (hPred.integrable one_le_two)).div_const _

/-- Auxiliary step: $L^2$ membership of $\Theta_t$ implies $L^2$ membership of the count $Y_t$. -/
private theorem memLp_two_Y_of_theta (hM : ExtendedHFProcess R P Y Θ) (t : ℕ)
    (hΘ : MemLp (Θ t) 2 P) :
    MemLp (fun ω ↦ (Y t ω : ℝ)) 2 P := by
  have hYm : Measurable (fun ω ↦ (Y t ω : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hM.measurable_Y t)
  rw [memLp_two_iff_integrable_sq hYm.aestronglyMeasurable]
  have hcond := hasCondDistrib_comap_of_hasCondDistrib
    (hM.measurable_Y t) (hM.measurable_Θ t) (hM.condDistrib_Y_given_Θ t)
  refine integrable_comp_of_hasCondDistrib (hM.measurable_Y t)
    (hM.measurable_Θ t).comap_le hcond
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).pow_const 2) (fun ω ↦ ?_) ?_
  · exact (memLp_natCast_poissonMeasure (R.lam t * Θ t ω).toNNReal).integrable_sq
  · have hae : (fun ω ↦ ∫ k : ℕ, ‖(k : ℝ) ^ 2‖ ∂scaledPoissonKernel (R.lam t) (Θ t ω)) =ᵐ[P]
        fun ω ↦ (R.lam t) ^ 2 * (Θ t ω) ^ 2 + R.lam t * Θ t ω := by
      filter_upwards [hM.ae_pos_theta t] with ω hω
      have hnonneg : (fun k : ℕ ↦ ‖(k : ℝ) ^ 2‖) = fun k : ℕ ↦ (k : ℝ) ^ 2 := by
        ext k; rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [scaledPoissonKernel_apply, clampedPoissonKernel_apply, hnonneg,
        integral_sq_natCast_poissonMeasure,
        Real.coe_toNNReal _ (mul_nonneg (R.lam_pos t).le hω.le), mul_pow]
    have hint : Integrable (fun ω ↦ (R.lam t) ^ 2 * (Θ t ω) ^ 2 + R.lam t * Θ t ω) P :=
      (hΘ.integrable_sq.const_mul _).add ((hΘ.integrable one_le_two).const_mul _)
    exact hint.congr hae.symm

omit [IsProbabilityMeasure P] in
/-- Auxiliary step: $L^2$ membership of $\alpha_{t+1|t}$ and $Y_t$ implies $L^2$ membership of
$\alpha_{t+1}$. -/
private theorem memLp_two_shapeFilt_of_pred_Y (t : ℕ)
    (hPred : MemLp (shapePred R Y t) 2 P) (hY : MemLp (fun ω ↦ (Y t ω : ℝ)) 2 P) :
    MemLp (shapeFilt R Y t) 2 P := by
  by_cases hobs : R.observed t = true
  · have heq : shapeFilt R Y t = fun ω ↦ shapePred R Y t ω + (Y t ω : ℝ) := by
      ext ω; exact shapeFilt_of_observed R Y hobs ω
    rw [heq]; exact hPred.add hY
  · have heq : shapeFilt R Y t = shapePred R Y t := by
      ext ω; exact shapeFilt_of_unobserved R Y (Bool.eq_false_iff.mpr hobs) ω
    rw [heq]; exact hPred

/-- Every predictive shape variable $\alpha_{t+1|t}$ belongs to $L^2(P)$. -/
theorem memLp_two_shapePred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    MemLp (shapePred R Y t) 2 P := by
  induction t with
  | zero =>
    have h0 : shapePred R Y 0 = fun _ ↦ R.β₀ := rfl
    rw [h0]; exact memLp_const R.β₀
  | succ t ih =>
    have hΘ := hM.memLp_two_theta_of_shapePred t ih
    have hY := hM.memLp_two_Y_of_theta t hΘ
    have hFilt := memLp_two_shapeFilt_of_pred_Y (R := R) (P := P) (Y := Y) t ih hY
    have hsucc : shapePred R Y (t + 1) =
        fun ω ↦ R.qStar t * shapeFilt R Y t ω + (R.qStarStar t - R.qStar t) * rateFilt R t := rfl
    rw [hsucc]
    exact (hFilt.const_mul (R.qStar t)).add (memLp_const _)

/-- Every latent risk factor $\Theta_t$ belongs to $L^2(P)$. -/
theorem memLp_two_theta (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    MemLp (Θ t) 2 P :=
  hM.memLp_two_theta_of_shapePred t (hM.memLp_two_shapePred t)

/-- Every real-cast count observation $Y_t$ belongs to $L^2(P)$. -/
theorem memLp_two_Y (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    MemLp (fun ω ↦ (Y t ω : ℝ)) 2 P :=
  hM.memLp_two_Y_of_theta t (hM.memLp_two_theta t)

/-- Every filtering shape variable $\alpha_{t+1}$ belongs to $L^2(P)$. -/
theorem memLp_two_shapeFilt (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    MemLp (shapeFilt R Y t) 2 P :=
  memLp_two_shapeFilt_of_pred_Y t (hM.memLp_two_shapePred t) (hM.memLp_two_Y t)

/-- Every predictive shape variable $\alpha_{t+1|t}$ is integrable under $P$. -/
theorem integrable_shapePred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    Integrable (shapePred R Y t) P :=
  (hM.memLp_two_shapePred t).integrable one_le_two

/-- Every latent risk factor $\Theta_t$ is integrable under $P$. -/
theorem integrable_theta (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    Integrable (Θ t) P :=
  (hM.memLp_two_theta t).integrable one_le_two

/-- Every real-cast count observation $Y_t$ is integrable under $P$. -/
theorem integrable_Y (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    Integrable (fun ω ↦ (Y t ω : ℝ)) P :=
  (hM.memLp_two_Y t).integrable one_le_two

/-- Every filtering shape variable $\alpha_{t+1}$ is integrable under $P$. -/
theorem integrable_shapeFilt (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    Integrable (shapeFilt R Y t) P :=
  (hM.memLp_two_shapeFilt t).integrable one_le_two

/-! ### 3. Exact conditional expectations and conditional variances -/

/-- Exact predictive conditional expectation of $Y_t$ given past observations $\mathcal{F}_{t-1}$:
$P[Y_t \mid \mathcal{F}_{t-1}] = \lambda_t (\alpha_{t|t-1} / \beta_{t|t-1})$ almost surely. -/
theorem condExp_Y_pred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    P[fun ω ↦ (Y t ω : ℝ) | obsSigmaPred Y R.observed t] =ᵐ[P]
      fun ω ↦ R.lam t * (shapePred R Y t ω / ratePred R t) := by
  refine (condExp_comp_of_hasCondDistrib (hM.measurable_Y t)
    (obsSigmaPred_le hM.measurable_Y R.observed t) (hM.condDistrib_Y_pred t)
    (measurable_of_countable (Nat.cast : ℕ → ℝ)) (hM.integrable_Y t)).trans ?_
  exact Eventually.of_forall fun ω ↦ integral_cast_predictiveCountKernel R Y t ω

/-- Exact predictive conditional variance of $Y_t$ given past observations $\mathcal{F}_{t-1}$:
$\mathrm{Var}[Y_t \mid \mathcal{F}_{t-1}] = \lambda_t (\alpha_{t|t-1} / \beta_{t|t-1}) +
\lambda_t^2 (\alpha_{t|t-1} / \beta_{t|t-1}^2)$ almost surely. -/
theorem condVar_Y_pred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    Var[fun ω ↦ (Y t ω : ℝ); P | obsSigmaPred Y R.observed t] =ᵐ[P]
      fun ω ↦ R.lam t * (shapePred R Y t ω / ratePred R t) +
        (R.lam t) ^ 2 * (shapePred R Y t ω / (ratePred R t) ^ 2) := by
  refine (condVar_comp_of_hasCondDistrib (hM.measurable_Y t)
    (obsSigmaPred_le hM.measurable_Y R.observed t) (hM.condDistrib_Y_pred t)
    (measurable_of_countable (Nat.cast : ℕ → ℝ)) (hM.memLp_two_Y t)
    (memLp_natCast_predictiveCountKernel R Y t)).trans ?_
  exact Eventually.of_forall fun ω ↦ variance_cast_predictiveCountKernel R Y t ω

/-- Exact filtering conditional expectation of $\Theta_t$ given $\mathcal{F}_t$:
$P[\Theta_t \mid \mathcal{F}_t] = \alpha_t / \beta_t$ almost surely. -/
theorem condExp_theta_filt (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    P[Θ t | obsSigma Y R.observed t] =ᵐ[P] fun ω ↦ shapeFilt R Y t ω / rateFilt R t := by
  refine (condExp_comp_of_hasCondDistrib (hM.measurable_Θ t)
    (obsSigma_le hM.measurable_Y R.observed t) (hM.condDistrib_Θ_filt t)
    measurable_id (hM.integrable_theta t)).trans ?_
  refine Eventually.of_forall fun ω ↦ ?_
  dsimp only [id]
  rw [filteringKernel_apply]
  exact TauCeti.Probability.integral_id_gammaMeasure (shapeFilt_pos R Y t ω) (rateFilt_pos R t)

/-- Exact filtering conditional variance of $\Theta_t$ given $\mathcal{F}_t$:
$\mathrm{Var}[\Theta_t \mid \mathcal{F}_t] = \alpha_t / \beta_t^2$ almost surely. -/
theorem condVar_theta_filt (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    Var[Θ t; P | obsSigma Y R.observed t] =ᵐ[P]
      fun ω ↦ shapeFilt R Y t ω / (rateFilt R t) ^ 2 := by
  refine (condVar_comp_of_hasCondDistrib (hM.measurable_Θ t)
    (obsSigma_le hM.measurable_Y R.observed t) (hM.condDistrib_Θ_filt t)
    measurable_id (hM.memLp_two_theta t) fun ω ↦ by
      rw [filteringKernel_apply]
      exact TauCeti.Probability.memLp_id_gammaMeasure
        (shapeFilt_pos R Y t ω) (rateFilt_pos R t)).trans ?_
  refine Eventually.of_forall fun ω ↦ ?_
  dsimp only
  rw [filteringKernel_apply]
  exact TauCeti.Probability.variance_id_gammaMeasure (shapeFilt_pos R Y t ω) (rateFilt_pos R t)

/-- Exact predictive conditional expectation of $\Theta_{t+1}$ given $\mathcal{F}_t$:
$P[\Theta_{t+1} \mid \mathcal{F}_t] = \alpha_{t+1|t} / \beta_{t+1|t}$ almost surely. -/
theorem condExp_theta_pred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    P[Θ (t + 1) | obsSigma Y R.observed t] =ᵐ[P]
      fun ω ↦ shapePred R Y (t + 1) ω / ratePred R (t + 1) := by
  refine (condExp_comp_of_hasCondDistrib (hM.measurable_Θ (t + 1))
    (obsSigma_le hM.measurable_Y R.observed t) (hM.condDistrib_Θ_pred t)
    measurable_id (hM.integrable_theta (t + 1))).trans ?_
  refine Eventually.of_forall fun ω ↦ ?_
  dsimp only [id]
  rw [predictiveStateKernel_apply]
  exact TauCeti.Probability.integral_id_gammaMeasure
    (shapePred_pos R Y (t + 1) ω) (ratePred_pos R (t + 1))

/-- Exact predictive conditional variance of $\Theta_{t+1}$ given $\mathcal{F}_t$:
$\mathrm{Var}[\Theta_{t+1} \mid \mathcal{F}_t] = \alpha_{t+1|t} / \beta_{t+1|t}^2$ almost
surely. -/
theorem condVar_theta_pred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    Var[Θ (t + 1); P | obsSigma Y R.observed t] =ᵐ[P]
      fun ω ↦ shapePred R Y (t + 1) ω / (ratePred R (t + 1)) ^ 2 := by
  refine (condVar_comp_of_hasCondDistrib (hM.measurable_Θ (t + 1))
    (obsSigma_le hM.measurable_Y R.observed t) (hM.condDistrib_Θ_pred t)
    measurable_id (hM.memLp_two_theta (t + 1)) fun ω ↦ by
      rw [predictiveStateKernel_apply]
      exact TauCeti.Probability.memLp_id_gammaMeasure
        (shapePred_pos R Y (t + 1) ω) (ratePred_pos R (t + 1))).trans ?_
  refine Eventually.of_forall fun ω ↦ ?_
  dsimp only
  rw [predictiveStateKernel_apply]
  exact TauCeti.Probability.variance_id_gammaMeasure
    (shapePred_pos R Y (t + 1) ω) (ratePred_pos R (t + 1))

/-- Exact conditional expectation of $Y_t$ given $\sigma(\Theta_t)$:
$P[Y_t \mid \sigma(\Theta_t)] = \lambda_t \Theta_t$ almost surely. -/
theorem condExp_Y_given_theta (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    P[fun ω ↦ (Y t ω : ℝ) | MeasurableSpace.comap (Θ t) inferInstance] =ᵐ[P]
      fun ω ↦ R.lam t * Θ t ω := by
  have hcond := hasCondDistrib_comap_of_hasCondDistrib
    (hM.measurable_Y t) (hM.measurable_Θ t) (hM.condDistrib_Y_given_Θ t)
  refine (condExp_comp_of_hasCondDistrib (hM.measurable_Y t) (hM.measurable_Θ t).comap_le hcond
    (measurable_of_countable (Nat.cast : ℕ → ℝ)) (hM.integrable_Y t)).trans ?_
  filter_upwards [hM.ae_pos_theta t] with ω hω
  change ∫ k : ℕ, (k : ℝ) ∂scaledPoissonKernel (R.lam t) (Θ t ω) = R.lam t * Θ t ω
  rw [scaledPoissonKernel_apply, clampedPoissonKernel_apply,
    TauCeti.Probability.integral_natCast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg (R.lam_pos t).le hω.le)]

/-- Exact conditional variance of $Y_t$ given $\sigma(\Theta_t)$:
$\mathrm{Var}[Y_t \mid \sigma(\Theta_t)] = \lambda_t \Theta_t$ almost surely. -/
theorem condVar_Y_given_theta (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    Var[fun ω ↦ (Y t ω : ℝ); P | MeasurableSpace.comap (Θ t) inferInstance] =ᵐ[P]
      fun ω ↦ R.lam t * Θ t ω := by
  have hcond := hasCondDistrib_comap_of_hasCondDistrib
    (hM.measurable_Y t) (hM.measurable_Θ t) (hM.condDistrib_Y_given_Θ t)
  refine (condVar_comp_of_hasCondDistrib (hM.measurable_Y t) (hM.measurable_Θ t).comap_le hcond
    (measurable_of_countable (Nat.cast : ℕ → ℝ)) (hM.memLp_two_Y t) fun ω ↦ by
      exact memLp_natCast_poissonMeasure (R.lam t * Θ t ω).toNNReal).trans ?_
  filter_upwards [hM.ae_pos_theta t] with ω hω
  change variance (fun k : ℕ ↦ (k : ℝ)) (scaledPoissonKernel (R.lam t) (Θ t ω)) =
    R.lam t * Θ t ω
  rw [scaledPoissonKernel_apply, clampedPoissonKernel_apply,
    TauCeti.Probability.variance_natCast_poissonMeasure,
    Real.coe_toNNReal _ (mul_nonneg (R.lam_pos t).le hω.le)]

/-! ### 4. First-order moments and conditional-moment identities -/

/-- Auxiliary identity: $E[Y_t] = \lambda_t E[\Theta_t]$ from the conditional Poisson
measurement law. -/
private theorem integral_Y_eq_lam_mul_integral_theta (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    ∫ ω, (Y t ω : ℝ) ∂P = R.lam t * ∫ ω, Θ t ω ∂P := by
  rw [← integral_condExp (hM.measurable_Θ t).comap_le,
    integral_congr_ae (hM.condExp_Y_given_theta t), integral_const_mul]

/-- Auxiliary induction proving $E[\alpha_{t+1|t}] = \beta_{t+1|t}$ and $E[\Theta_t] = 1$
simultaneously. -/
private theorem integral_shapePred_and_theta (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    ∫ ω, shapePred R Y t ω ∂P = ratePred R t ∧ ∫ ω, Θ t ω ∂P = 1 := by
  induction t with
  | zero =>
    refine ⟨by simp [shapePred_zero, ratePred_zero], ?_⟩
    rw [hM.law_Θ_zero.integral_eq,
      TauCeti.Probability.integral_id_gammaMeasure R.β₀_pos R.β₀_pos, div_self R.β₀_pos.ne']
  | succ t ih =>
    have hY : ∫ ω, (Y t ω : ℝ) ∂P = R.lam t := by
      rw [hM.integral_Y_eq_lam_mul_integral_theta t, ih.2, mul_one]
    have hFilt : ∫ ω, shapeFilt R Y t ω ∂P = rateFilt R t := by
      by_cases hobs : R.observed t = true
      · have heq : shapeFilt R Y t = fun ω ↦ shapePred R Y t ω + (Y t ω : ℝ) := by
          ext ω; exact shapeFilt_of_observed R Y hobs ω
        rw [heq, integral_add (hM.integrable_shapePred t) (hM.integrable_Y t), ih.1, hY,
          rateFilt_of_observed R hobs]
      · have hobsF : R.observed t = false := Bool.eq_false_iff.mpr hobs
        have heq : shapeFilt R Y t = shapePred R Y t := by
          ext ω; exact shapeFilt_of_unobserved R Y hobsF ω
        rw [heq, ih.1, rateFilt_of_unobserved R hobsF]
    have hPred : ∫ ω, shapePred R Y (t + 1) ω ∂P = ratePred R (t + 1) := by
      have hsucc : shapePred R Y (t + 1) =
          fun ω ↦ R.qStar t * shapeFilt R Y t ω + (R.qStarStar t - R.qStar t) * rateFilt R t := rfl
      rw [hsucc, integral_add ((hM.integrable_shapeFilt t).const_mul _) (integrable_const _),
        integral_const_mul, integral_const, hFilt, ratePred_succ]
      simp only [probReal_univ, one_smul]
      ring
    have hΘ : ∫ ω, Θ (t + 1) ω ∂P = 1 := by
      rw [← integral_condExp (obsSigma_le hM.measurable_Y R.observed t),
        integral_congr_ae (hM.condExp_theta_pred t), integral_div, hPred,
        div_self (ratePred_pos R (t + 1)).ne']
    exact ⟨hPred, hΘ⟩

/-- The expectation of the predictive shape parameter equals the predictive rate:
$E[\alpha_{t+1|t}] = \beta_{t+1|t}$. -/
theorem integral_shapePred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    ∫ ω, shapePred R Y t ω ∂P = ratePred R t :=
  (hM.integral_shapePred_and_theta t).1

/-- Mean stationarity of the latent state process: $E[\Theta_t] = 1$ for every $t \ge 0$. -/
theorem integral_theta (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    ∫ ω, Θ t ω ∂P = 1 :=
  (hM.integral_shapePred_and_theta t).2

/-- The marginal expectation of the count process equals the exogenous exposure:
$E[Y_t] = \lambda_t$ for every $t \ge 0$. -/
theorem integral_Y (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    ∫ ω, (Y t ω : ℝ) ∂P = R.lam t := by
  rw [hM.integral_Y_eq_lam_mul_integral_theta t, hM.integral_theta t, mul_one]

/-- The expectation of the filtering shape parameter equals the filtering rate:
$E[\alpha_{t+1}] = \beta_{t+1}$ for every $t \ge 0$. -/
theorem integral_shapeFilt (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    ∫ ω, shapeFilt R Y t ω ∂P = rateFilt R t := by
  by_cases hobs : R.observed t = true
  · have heq : shapeFilt R Y t = fun ω ↦ shapePred R Y t ω + (Y t ω : ℝ) := by
      ext ω; exact shapeFilt_of_observed R Y hobs ω
    rw [heq, integral_add (hM.integrable_shapePred t) (hM.integrable_Y t),
      hM.integral_shapePred t, hM.integral_Y t, rateFilt_of_observed R hobs]
  · have hobsF : R.observed t = false := Bool.eq_false_iff.mpr hobs
    have heq : shapeFilt R Y t = shapePred R Y t := by
      ext ω; exact shapeFilt_of_unobserved R Y hobsF ω
    rw [heq, hM.integral_shapePred t, rateFilt_of_unobserved R hobsF]

/-- Expected filtering conditional variance:
$E[\mathrm{Var}(\Theta_t \mid \mathcal{F}_t)] = 1 / \beta_t$ for every $t \ge 0$. -/
theorem integral_condVar_theta_filt (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    ∫ ω, Var[Θ t; P | obsSigma Y R.observed t] ω ∂P = 1 / rateFilt R t := by
  rw [integral_congr_ae (hM.condVar_theta_filt t), integral_div, hM.integral_shapeFilt t]
  have hβ : rateFilt R t ≠ 0 := (rateFilt_pos R t).ne'
  field_simp [hβ]

/-- Expected one-step predictive conditional variance:
$E[\mathrm{Var}(\Theta_{t+1} \mid \mathcal{F}_t)] = 1 / (q_t^{\ast\ast} \beta_t)$ for every
$t \ge 0$. -/
theorem integral_condVar_theta_pred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    ∫ ω, Var[Θ (t + 1); P | obsSigma Y R.observed t] ω ∂P =
      1 / (R.qStarStar t * rateFilt R t) := by
  rw [integral_congr_ae (hM.condVar_theta_pred t), integral_div, hM.integral_shapePred (t + 1),
    ratePred_succ]
  have hq : R.qStarStar t ≠ 0 := (R.qStarStar_pos t).ne'
  have hβ : rateFilt R t ≠ 0 := (rateFilt_pos R t).ne'
  field_simp [hq, hβ]

/-- Variance scaling between the predictive and filtering conditional means:
$\mathrm{Var}(P[\Theta_{t+1} \mid \mathcal{F}_t]) = (q_t^\ast / q_t^{\ast\ast})^2
\mathrm{Var}(P[\Theta_t \mid \mathcal{F}_t])$. -/
theorem variance_condExp_theta_pred (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    variance (P[Θ (t + 1) | obsSigma Y R.observed t]) P =
      (R.qStar t / R.qStarStar t) ^ 2 * variance (P[Θ t | obsSigma Y R.observed t]) P := by
  have hae : P[Θ (t + 1) | obsSigma Y R.observed t] =ᵐ[P]
      fun ω ↦ (R.qStar t / R.qStarStar t) * (shapeFilt R Y t ω / rateFilt R t) +
        (1 - R.qStar t / R.qStarStar t) := by
    filter_upwards [hM.condExp_theta_pred t] with ω hω
    rw [hω, shapePred_div_ratePred_succ]
  have hsm : AEStronglyMeasurable
      (fun ω ↦ (R.qStar t / R.qStarStar t) * (shapeFilt R Y t ω / rateFilt R t)) P :=
    (((((measurable_shapeFilt R Y t).mono
      (obsSigma_le hM.measurable_Y R.observed t) le_rfl).div_const _).const_mul
      _).aestronglyMeasurable)
  rw [variance_congr hae, variance_add_const hsm, variance_const_mul,
    ← variance_congr (hM.condExp_theta_filt t)]

/-- Bundled first- and second-order moment properties of the extended Harvey--Fernandes process:
mean stationarity, expected filtering and predictive conditional variances, and variance scaling
of the predictive conditional expectation. -/
theorem lemma_moments (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    (∫ ω, shapeFilt R Y t ω ∂P = rateFilt R t ∧
      ∫ ω, Θ t ω ∂P = 1 ∧
      ∫ ω, (Y t ω : ℝ) ∂P = R.lam t) ∧
    ∫ ω, Var[Θ t; P | obsSigma Y R.observed t] ω ∂P = 1 / rateFilt R t ∧
    ∫ ω, Var[Θ (t + 1); P | obsSigma Y R.observed t] ω ∂P =
      1 / (R.qStarStar t * rateFilt R t) ∧
    variance (P[Θ (t + 1) | obsSigma Y R.observed t]) P =
      (R.qStar t / R.qStarStar t) ^ 2 * variance (P[Θ t | obsSigma Y R.observed t]) P :=
  ⟨⟨hM.integral_shapeFilt t, hM.integral_theta t, hM.integral_Y t⟩,
    hM.integral_condVar_theta_filt t,
    hM.integral_condVar_theta_pred t,
    hM.variance_condExp_theta_pred t⟩

/-! ### 5. Total variance decompositions -/

/-- Initial latent state variance: $\mathrm{Var}(\Theta_0) = 1 / \beta_0$. -/
theorem variance_theta_zero (hM : ExtendedHFProcess R P Y Θ) :
    variance (Θ 0) P = 1 / R.β₀ := by
  rw [hM.law_Θ_zero.variance_eq,
    TauCeti.Probability.variance_id_gammaMeasure R.β₀_pos R.β₀_pos]
  have hβ : R.β₀ ≠ 0 := R.β₀_pos.ne'
  field_simp [hβ]

/-- Total variance decomposition of $\Theta_t$ conditioned on $\mathcal{F}_t$:
$\mathrm{Var}(\Theta_t) = 1 / \beta_t + \mathrm{Var}(P[\Theta_t \mid \mathcal{F}_t])$. -/
theorem variance_theta_eq (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    variance (Θ t) P =
      1 / rateFilt R t + variance (P[Θ t | obsSigma Y R.observed t]) P := by
  rw [variance_eq_integral_condVar_add_variance_condExp
    (obsSigma_le hM.measurable_Y R.observed t) (hM.memLp_two_theta t),
    hM.integral_condVar_theta_filt t]

/-- Total variance decomposition of $\Theta_t$ in terms of the filtering shape-to-rate ratio:
$\mathrm{Var}(\Theta_t) = 1 / \beta_t + \mathrm{Var}(\alpha_t / \beta_t)$. -/
theorem variance_theta_eq_shapeFilt (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    variance (Θ t) P =
      1 / rateFilt R t + variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P := by
  rw [hM.variance_theta_eq t, variance_congr (hM.condExp_theta_filt t)]

/-- Total variance decomposition of $\Theta_{t+1}$ conditioned on $\mathcal{F}_t$:
$\mathrm{Var}(\Theta_{t+1}) = 1 / (q_t^{\ast\ast} \beta_t) +
(q_t^\ast / q_t^{\ast\ast})^2 \mathrm{Var}(P[\Theta_t \mid \mathcal{F}_t])$. -/
theorem variance_theta_succ_eq (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    variance (Θ (t + 1)) P =
      1 / (R.qStarStar t * rateFilt R t) +
        (R.qStar t / R.qStarStar t) ^ 2 * variance (P[Θ t | obsSigma Y R.observed t]) P := by
  rw [variance_eq_integral_condVar_add_variance_condExp
    (obsSigma_le hM.measurable_Y R.observed t) (hM.memLp_two_theta (t + 1)),
    hM.integral_condVar_theta_pred t, hM.variance_condExp_theta_pred t]

/-- Total variance decomposition of $\Theta_{t+1}$ in terms of the filtering shape-to-rate ratio:
$\mathrm{Var}(\Theta_{t+1}) = 1 / (q_t^{\ast\ast} \beta_t) +
(q_t^\ast / q_t^{\ast\ast})^2 \mathrm{Var}(\alpha_t / \beta_t)$. -/
theorem variance_theta_succ_eq_shapeFilt (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    variance (Θ (t + 1)) P =
      1 / (R.qStarStar t * rateFilt R t) +
        (R.qStar t / R.qStarStar t) ^ 2 *
          variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P := by
  rw [hM.variance_theta_succ_eq t, variance_congr (hM.condExp_theta_filt t)]

/-- Strict positivity of the latent state variance: $\mathrm{Var}(\Theta_t) > 0$ for every
$t \ge 0$. -/
theorem variance_theta_pos (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    0 < variance (Θ t) P := by
  rw [hM.variance_theta_eq t]
  exact add_pos_of_pos_of_nonneg (one_div_pos.mpr (rateFilt_pos R t)) (variance_nonneg _ _)

/-- Total variance decomposition of the count process $Y_t$ conditioned on $\Theta_t$:
$\mathrm{Var}(Y_t) = \lambda_t + \lambda_t^2 \mathrm{Var}(\Theta_t)$. -/
theorem variance_Y_eq (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) :
    variance (fun ω ↦ (Y t ω : ℝ)) P = R.lam t + (R.lam t) ^ 2 * variance (Θ t) P := by
  rw [variance_eq_integral_condVar_add_variance_condExp
    (hM.measurable_Θ t).comap_le (hM.memLp_two_Y t),
    integral_congr_ae (hM.condVar_Y_given_theta t), integral_const_mul, hM.integral_theta t,
    mul_one, variance_congr (hM.condExp_Y_given_theta t), variance_const_mul]

/-! ### 6. Exact shape-ratio variance recursion and strict positivity -/

/-- Exact initial variance of the filtering shape-to-rate ratio when $Y_0$ is observed:
$\mathrm{Var}(\alpha_1 / \beta_1) = \lambda_1 / (\beta_0 (\beta_0 + \lambda_1))$. -/
theorem variance_shapeFilt_div_rateFilt_zero (hM : ExtendedHFProcess R P Y Θ)
    (hobs : R.observed 0 = true) :
    variance (fun ω ↦ shapeFilt R Y 0 ω / rateFilt R 0) P =
      R.lam 0 / (R.β₀ * (R.β₀ + R.lam 0)) := by
  have heq : (fun ω ↦ shapeFilt R Y 0 ω / rateFilt R 0) =
      fun ω ↦ (rateFilt R 0)⁻¹ * (R.β₀ + (Y 0 ω : ℝ)) := by
    ext ω
    rw [shapeFilt_zero_of_observed R Y hobs ω, div_eq_inv_mul]
  rw [heq, variance_const_mul,
    variance_const_add (hM.memLp_two_Y 0).aestronglyMeasurable R.β₀,
    hM.variance_Y_eq 0, hM.variance_theta_zero, rateFilt_zero_of_observed R hobs]
  have hβ : R.β₀ ≠ 0 := R.β₀_pos.ne'
  have hsum : R.β₀ + R.lam 0 ≠ 0 := (add_pos R.β₀_pos (R.lam_pos 0)).ne'
  field_simp [hβ, hsum]

/-- Exact one-step recursion for the variance of the filtering shape-to-rate ratio at an observed
period $t + 1$, proved via the conditional-variance decomposition given $\mathcal{F}_t$. -/
theorem variance_shapeFilt_div_rateFilt_succ (hM : ExtendedHFProcess R P Y Θ) {t : ℕ}
    (hobs : R.observed (t + 1) = true) :
    variance (fun ω ↦ shapeFilt R Y (t + 1) ω / rateFilt R (t + 1)) P =
      (R.qStar t / R.qStarStar t) ^ 2 *
          variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P +
        R.lam (t + 1) / (rateFilt R (t + 1)) ^ 2 +
        (R.lam (t + 1)) ^ 2 /
          (R.qStarStar t * rateFilt R t * (rateFilt R (t + 1)) ^ 2) := by
  have hm : obsSigma Y R.observed t ≤ mΩ := obsSigma_le hM.measurable_Y R.observed t
  have hZ_eq : shapeFilt R Y (t + 1) =
      shapePred R Y (t + 1) + fun ω ↦ (Y (t + 1) ω : ℝ) := by
    ext ω; exact shapeFilt_of_observed R Y hobs ω
  have hPred_sm : StronglyMeasurable[obsSigma Y R.observed t] (shapePred R Y (t + 1)) :=
    stronglyMeasurable_shapePred R Y (t + 1)
  have hPred_ce :
      P[shapePred R Y (t + 1) | obsSigma Y R.observed t] = shapePred R Y (t + 1) :=
    condExp_of_stronglyMeasurable hm hPred_sm (hM.integrable_shapePred (t + 1))
  have hZ_ce_add : P[shapeFilt R Y (t + 1) | obsSigma Y R.observed t] =ᵐ[P]
      fun ω ↦ shapePred R Y (t + 1) ω +
        P[fun ω' ↦ (Y (t + 1) ω' : ℝ) | obsSigma Y R.observed t] ω := by
    rw [hZ_eq]
    filter_upwards [condExp_add (hM.integrable_shapePred (t + 1)) (hM.integrable_Y (t + 1))
      (obsSigma Y R.observed t)] with ω hω
    simpa only [Pi.add_apply, hPred_ce] using hω
  have hZ_ce : P[shapeFilt R Y (t + 1) | obsSigma Y R.observed t] =ᵐ[P]
      fun ω ↦ rateFilt R (t + 1) * (shapePred R Y (t + 1) ω / ratePred R (t + 1)) := by
    have hβ_ne : ratePred R (t + 1) ≠ 0 := (ratePred_pos R (t + 1)).ne'
    have hY_ce : P[fun ω ↦ (Y (t + 1) ω : ℝ) | obsSigma Y R.observed t] =ᵐ[P]
        fun ω ↦ R.lam (t + 1) * (shapePred R Y (t + 1) ω / ratePred R (t + 1)) :=
      hM.condExp_Y_pred (t + 1)
    filter_upwards [hZ_ce_add, hY_ce] with ω h1 h2
    rw [h1, h2, rateFilt_of_observed R hobs]
    field_simp [hβ_ne]
  have hZ_cv : Var[shapeFilt R Y (t + 1); P | obsSigma Y R.observed t] =ᵐ[P]
      Var[fun ω ↦ (Y (t + 1) ω : ℝ); P | obsSigma Y R.observed t] := by
    rw [condVar, condVar]
    refine condExp_congr_ae ?_
    filter_upwards [hZ_ce_add] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply]
    rw [hω, shapeFilt_of_observed R Y hobs ω]
    ring
  have hint_cv : ∫ ω, Var[shapeFilt R Y (t + 1); P | obsSigma Y R.observed t] ω ∂P =
      R.lam (t + 1) + (R.lam (t + 1)) ^ 2 / (R.qStarStar t * rateFilt R t) := by
    have h1 : Integrable
        (fun ω ↦ R.lam (t + 1) * (shapePred R Y (t + 1) ω / ratePred R (t + 1))) P :=
      ((hM.integrable_shapePred (t + 1)).div_const _).const_mul _
    have h2 : Integrable
        (fun ω ↦ (R.lam (t + 1)) ^ 2 * (shapePred R Y (t + 1) ω / (ratePred R (t + 1)) ^ 2)) P :=
      ((hM.integrable_shapePred (t + 1)).div_const _).const_mul _
    have hY_cv : Var[fun ω ↦ (Y (t + 1) ω : ℝ); P | obsSigma Y R.observed t] =ᵐ[P]
        fun ω ↦ R.lam (t + 1) * (shapePred R Y (t + 1) ω / ratePred R (t + 1)) +
          (R.lam (t + 1)) ^ 2 * (shapePred R Y (t + 1) ω / (ratePred R (t + 1)) ^ 2) :=
      hM.condVar_Y_pred (t + 1)
    rw [integral_congr_ae (hZ_cv.trans hY_cv),
      integral_add h1 h2, integral_const_mul, integral_const_mul, integral_div, integral_div,
      hM.integral_shapePred (t + 1), ratePred_succ]
    have hq : R.qStarStar t ≠ 0 := (R.qStarStar_pos t).ne'
    have hβ : rateFilt R t ≠ 0 := (rateFilt_pos R t).ne'
    field_simp [hq, hβ]
  have hvar_ce : variance (P[shapeFilt R Y (t + 1) | obsSigma Y R.observed t]) P =
      (rateFilt R (t + 1)) ^ 2 *
        ((R.qStar t / R.qStarStar t) ^ 2 *
          variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P) := by
    have hsm : AEStronglyMeasurable
        (fun ω ↦ (R.qStar t / R.qStarStar t) * (shapeFilt R Y t ω / rateFilt R t)) P :=
      (((((measurable_shapeFilt R Y t).mono hm le_rfl).div_const _).const_mul
        _).aestronglyMeasurable)
    rw [variance_congr hZ_ce, variance_const_mul]
    congr 1
    have hrew : (fun ω ↦ shapePred R Y (t + 1) ω / ratePred R (t + 1)) =
        fun ω ↦ (R.qStar t / R.qStarStar t) * (shapeFilt R Y t ω / rateFilt R t) +
          (1 - R.qStar t / R.qStarStar t) := by
      ext ω; exact shapePred_div_ratePred_succ R Y t ω
    rw [hrew, variance_add_const hsm, variance_const_mul]
  have hdiv : (fun ω ↦ shapeFilt R Y (t + 1) ω / rateFilt R (t + 1)) =
      fun ω ↦ (rateFilt R (t + 1))⁻¹ * shapeFilt R Y (t + 1) ω := by
    ext ω; rw [div_eq_inv_mul]
  rw [hdiv, variance_const_mul,
    variance_eq_integral_condVar_add_variance_condExp hm (hM.memLp_two_shapeFilt (t + 1)),
    hint_cv, hvar_ce]
  have hβ1 : rateFilt R (t + 1) ≠ 0 := (rateFilt_pos R (t + 1)).ne'
  have hq : R.qStarStar t ≠ 0 := (R.qStarStar_pos t).ne'
  have hβ : rateFilt R t ≠ 0 := (rateFilt_pos R t).ne'
  field_simp [hβ1, hq, hβ]
  ring

/-- Strict positivity of the filtering shape-to-rate variance $\mathrm{Var}(\alpha_{t+1} /
\beta_{t+1}) > 0$ at every observed period $t$. -/
theorem variance_shapeFilt_div_rateFilt_pos (hM : ExtendedHFProcess R P Y Θ) {t : ℕ}
    (hobs : R.observed t = true) :
    0 < variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P := by
  cases t with
  | zero =>
    rw [hM.variance_shapeFilt_div_rateFilt_zero hobs]
    exact div_pos (R.lam_pos 0) (mul_pos R.β₀_pos (add_pos R.β₀_pos (R.lam_pos 0)))
  | succ t =>
    rw [hM.variance_shapeFilt_div_rateFilt_succ hobs]
    have h1 : 0 ≤ (R.qStar t / R.qStarStar t) ^ 2 *
        variance (fun ω ↦ shapeFilt R Y t ω / rateFilt R t) P :=
      mul_nonneg (sq_nonneg _) (variance_nonneg _ _)
    have h2 : 0 < R.lam (t + 1) / (rateFilt R (t + 1)) ^ 2 :=
      div_pos (R.lam_pos (t + 1)) (sq_pos_of_pos (rateFilt_pos R (t + 1)))
    have h3 : 0 < (R.lam (t + 1)) ^ 2 /
        (R.qStarStar t * rateFilt R t * (rateFilt R (t + 1)) ^ 2) :=
      div_pos (sq_pos_of_pos (R.lam_pos (t + 1)))
        (mul_pos (mul_pos (R.qStarStar_pos t) (rateFilt_pos R t))
          (sq_pos_of_pos (rateFilt_pos R (t + 1))))
    linarith

end ExtendedHFProcess

end Papers.arxiv_2308_16058
