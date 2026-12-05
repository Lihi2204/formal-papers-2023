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

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2308_16058.Moments

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Stochastic Representation, Ionescu--Tulcea Realization, Static Model, and HF Martingale

Stochastic representation and canonical path-space realization of the extended Harvey--Fernandes
observation-driven state-space count model of Jae Youn Ahn, Himchan Jeong, Yang Lu, and Mario V.
Wüthrich, *A Classification of Observation-Driven State-Space Count Models for Panel Data*
(`arXiv:2308.16058v1`):

1. **Lukacs product & multiplicative--additive update**: `lukacs_gamma_beta_product`,
   `lukacs_gamma_beta_product_betaMeasure`, and `gamma_beta_update_law`.
2. **State-space transition & AR(1) conditional mean**: `stateTransitionSeqKernel`,
   `stateTransitionKernel`, `HasStateSpaceTransition`, `extendedHFProcess_of_stateSpaceTransition`,
   and the AR(1) conditional mean (`integral_div_qStarStar_betaLaw`,
   `integral_id_stateTransitionKernel`, `condExp_theta_succ_joint`).
3. **Constructive Ionescu--Tulcea realization**: `canonicalMeasure` on $\mathbb{N} \to \mathbb{R}
   \times \mathbb{N}$ via `ProbabilityTheory.Kernel.trajMeasure`, realizing both
   `ExtendedHFProcess` and `HasStateSpaceTransition` (`exists_extendedHFProcess`).
4. **Static shared random effect specialization** ($q_t^\ast = q_t^{\ast\ast} = 1$):
   `betaLaw_static_eq_dirac_one`, `gammaLaw_static_eq_dirac_zero`,
   `stateTransitionKernel_static_eq_dirac`, and `theta_ae_eq_theta_zero_of_static`.
5. **Harvey--Fernandes martingale & filtration clarification** ($q_t^\ast = q_t^{\ast\ast}$):
   `martingale_theta_joint`, `martingale_shapeFilt_div_rateFilt`, `theta_not_ae_eq_obsMeasurable`,
   `errata_hf_not_obs_martingale`, `errata_hf_not_obs_martingale_process`, and
   `errata_hf_not_obs_martingale_witness`.

## Main declarations

- `Papers.arxiv_2308_16058.lukacs_gamma_beta_product_betaMeasure`,
  `Papers.arxiv_2308_16058.lukacs_gamma_beta_product`,
  `Papers.arxiv_2308_16058.gamma_beta_update_law`.
- `Papers.arxiv_2308_16058.stateTransitionSeqKernel`,
  `Papers.arxiv_2308_16058.stateTransitionKernel`,
  `Papers.arxiv_2308_16058.HasStateSpaceTransition`,
  `Papers.arxiv_2308_16058.extendedHFProcess_of_stateSpaceTransition`.
- `Papers.arxiv_2308_16058.integral_div_qStarStar_betaLaw`,
  `Papers.arxiv_2308_16058.integral_div_qStarStar_betaLaw_le_one`,
  `Papers.arxiv_2308_16058.integral_id_stateTransitionKernel`,
  `Papers.arxiv_2308_16058.condExp_theta_succ_joint`.
- `Papers.arxiv_2308_16058.canonicalInitMeasure`,
  `Papers.arxiv_2308_16058.canonicalPrefixMap`,
  `Papers.arxiv_2308_16058.measurable_canonicalPrefixMap`,
  `Papers.arxiv_2308_16058.canonicalStateKernel`,
  `Papers.arxiv_2308_16058.canonicalStepKernel`,
  `Papers.arxiv_2308_16058.canonicalMeasure`,
  `Papers.arxiv_2308_16058.isProbabilityMeasure_canonicalMeasure`,
  `Papers.arxiv_2308_16058.hasStateSpaceTransition_canonicalMeasure`,
  `Papers.arxiv_2308_16058.extendedHFProcess_canonicalMeasure`,
  `Papers.arxiv_2308_16058.exists_extendedHFProcess`.
- `Papers.arxiv_2308_16058.betaLaw_static_eq_dirac_one`,
  `Papers.arxiv_2308_16058.gammaLaw_static_eq_dirac_zero`,
  `Papers.arxiv_2308_16058.stateTransitionKernel_static_eq_dirac`,
  `Papers.arxiv_2308_16058.theta_ae_eq_theta_zero_of_static`.
- `Papers.arxiv_2308_16058.martingale_theta_joint`,
  `Papers.arxiv_2308_16058.martingale_shapeFilt_div_rateFilt`,
  `Papers.arxiv_2308_16058.theta_not_ae_eq_obsMeasurable`,
  `Papers.arxiv_2308_16058.errata_hf_not_obs_martingale`,
  `Papers.arxiv_2308_16058.errata_hf_not_obs_martingale_process`,
  `Papers.arxiv_2308_16058.hfWitnessRates`,
  `Papers.arxiv_2308_16058.errata_hf_not_obs_martingale_witness`.

## Source correspondence

- `main.tex` (`arXiv:2308.16058v1`):
  - Section 2.2, Lemma `\label{lem.1}` (`\eqref{betaBeta}`):
    `lukacs_gamma_beta_product`, `lukacs_gamma_beta_product_betaMeasure`.
  - Section 2.2, `\eqref{lem.eq.1}`: `gamma_beta_update_law`.
  - Section 2.2, `\eqref{parametric state space update}`:
    `stateTransitionKernel`, `HasStateSpaceTransition`,
    `extendedHFProcess_of_stateSpaceTransition`, `canonicalMeasure`, `exists_extendedHFProcess`.
  - Section 2.3 (random-coefficient AR(1) conditional mean):
    `integral_div_qStarStar_betaLaw`, `integral_div_qStarStar_betaLaw_le_one`,
    `integral_id_stateTransitionKernel`, `condExp_theta_succ_joint`.
  - Section 3.1 (`\label{sec.3.2}`, `\eqref{eq.22}`):
    `betaLaw_static_eq_dirac_one`, `gammaLaw_static_eq_dirac_zero`,
    `stateTransitionKernel_static_eq_dirac`, `theta_ae_eq_theta_zero_of_static`.
  - Section 3.2 (`\label{sec.3.3}`, `\eqref{eq.14}`, `\eqref{martingale}`):
    `martingale_theta_joint`, `martingale_shapeFilt_div_rateFilt`,
    `errata_hf_not_obs_martingale`, `errata_hf_not_obs_martingale_process`,
    `errata_hf_not_obs_martingale_witness`.

## Formalization notes

- Section 3.2 (`main.tex`, `arXiv:2308.16058v1`, line 460):
  under $q_t^\ast = q_t^{\ast\ast} = q$, the paper asserts
  $\mathbb{E}[\Theta_{t+1} \mid Y_{1:t}] = \Theta_t$ and concludes that $(\Theta_t)$ is a
  martingale with respect to the observation filtration generated by $(Y_{1:t})$. Because the
  filtering distribution $\Theta_t \mid \mathcal{F}_t \sim \mathrm{Gamma}(\alpha_t, \beta_t)$
  vanishes on singletons, $\Theta_t$ is not $\mathcal{F}_t$-measurable up to null sets, so
  $\mathbb{E}[\Theta_{t+1} \mid \mathcal{F}_t] = \Theta_t$ fails a.s.
  (`errata_hf_not_obs_martingale`, `errata_hf_not_obs_martingale_witness`). The true martingale
  identities hold for $(\Theta_t)$ with respect to the joint filtration $\mathcal{G}_t$
  (`martingale_theta_joint`) and for $(\alpha_{t+1}/\beta_{t+1})$ with respect to $\mathcal{F}_t$
  (`martingale_shapeFilt_div_rateFilt`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2308_16058

/-! ### 1. Lukacs Gamma--Beta product and multiplicative--additive update -/

section LukacsUpdate

/-- Lukacs' Gamma--Beta product identity on strictly positive Beta parameters: for independent
$\Theta \sim \mathrm{Gamma}(\alpha, \beta)$ and $B \sim \mathrm{Beta}(q^\ast \alpha,
(1 - q^\ast)\alpha)$ with $\alpha, \beta > 0$ and $q^\ast \in (0, 1)$, the product $\Theta B$ has
law $\mathrm{Gamma}(q^\ast \alpha, \beta)$. -/
theorem lukacs_gamma_beta_product_betaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Θ B : Ω → ℝ} {α β qStar : ℝ}
    (hIndep : IndepFun Θ B P)
    (hΘ : HasLaw Θ (gammaMeasure α β) P)
    (hB : HasLaw B (betaMeasure (qStar * α) ((1 - qStar) * α)) P)
    (hα : 0 < α) (hβ : 0 < β) (hq0 : 0 < qStar) (hq1 : qStar < 1) :
    HasLaw (fun ω ↦ Θ ω * B ω) (gammaMeasure (qStar * α) β) P :=
  hIndep.hasLaw_mul_gammaMeasure_betaMeasure hΘ hB hα hβ hq0 hq1

/-- Lukacs' Gamma--Beta product identity including the boundary case $q^\ast = 1$ via `betaLaw`:
for independent $\Theta \sim \mathrm{Gamma}(\alpha, \beta)$ and
$B \sim \mathrm{betaLaw}(q^\ast \alpha, (1 - q^\ast)\alpha)$ with $\alpha, \beta > 0$ and
$q^\ast \in (0, 1]$, the product $\Theta B$ has law $\mathrm{Gamma}(q^\ast \alpha, \beta)$. -/
theorem lukacs_gamma_beta_product
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Θ B : Ω → ℝ} {α β qStar : ℝ}
    (hIndep : IndepFun Θ B P)
    (hΘ : HasLaw Θ (gammaMeasure α β) P)
    (hB : HasLaw B (betaLaw (qStar * α) ((1 - qStar) * α)) P)
    (hα : 0 < α) (hβ : 0 < β) (hq0 : 0 < qStar) (hq1 : qStar ≤ 1) :
    HasLaw (fun ω ↦ Θ ω * B ω) (gammaMeasure (qStar * α) β) P := by
  rw [← gammaLaw_of_pos hα] at hΘ
  rw [← gammaLaw_of_pos (mul_pos hq0 hα)]
  exact hIndep.hasLaw_mul_gammaLaw_betaLaw hΘ hB hα.le hβ hq0.le hq1

/-- Multiplicative--additive Gamma--Beta update law: for mutually independent
$\Theta \sim \mathrm{Gamma}(\alpha, \beta)$,
$B \sim \mathrm{betaLaw}(q^\ast \alpha, (1 - q^\ast)\alpha)$, and
$\eta \sim \mathrm{gammaLaw}((q^{\ast\ast} - q^\ast)\beta, q^{\ast\ast}\beta)$ with
$\alpha, \beta > 0$, $0 \le q^\ast \le q^{\ast\ast} \le 1$, and $q^{\ast\ast} > 0$, the update
$\Theta B / q^{\ast\ast} + \eta$ has law
$\mathrm{Gamma}(q^\ast \alpha + (q^{\ast\ast} - q^\ast)\beta, q^{\ast\ast}\beta)$. -/
theorem gamma_beta_update_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Θ B η : Ω → ℝ}
    {α β qStar qStarStar : ℝ}
    (hIndep1 : IndepFun Θ (fun ω ↦ (B ω, η ω)) P) (hIndep2 : IndepFun B η P)
    (hΘ : HasLaw Θ (gammaMeasure α β) P)
    (hB : HasLaw B (betaLaw (qStar * α) ((1 - qStar) * α)) P)
    (hη : HasLaw η (gammaLaw ((qStarStar - qStar) * β) (qStarStar * β)) P)
    (hα : 0 < α) (hβ : 0 < β)
    (hq1 : 0 ≤ qStar) (hq12 : qStar ≤ qStarStar) (hq2 : qStarStar ≤ 1)
    (hq2_pos : 0 < qStarStar) :
    HasLaw (fun ω ↦ Θ ω * B ω / qStarStar + η ω)
      (gammaMeasure (qStar * α + (qStarStar - qStar) * β) (qStarStar * β)) P := by
  have hpos : 0 < qStar * α + (qStarStar - qStar) * β := by
    rcases hq1.eq_or_lt with rfl | hq1_pos
    · simp [mul_pos hq2_pos hβ]
    · exact add_pos_of_pos_of_nonneg (mul_pos hq1_pos hα)
        (mul_nonneg (sub_nonneg.mpr hq12) hβ.le)
  rw [← gammaLaw_of_pos hα] at hΘ
  rw [← gammaLaw_of_pos hpos]
  exact hIndep1.hasLaw_div_add_gammaLaw hIndep2 hΘ hB hη hα.le hβ hq1 hq12 hq2 hq2_pos

end LukacsUpdate

/-! ### 2. Conditional-distribution helpers and state-space transition -/

section Helpers

/-- Rectangle criterion for `@HasCondDistrib Ω Ω β mΩ m _ X id κ P`. -/
private theorem hasCondDistrib_id_of_prod {Ω β : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} (hX : Measurable X) (hm : m ≤ mΩ)
    {κ : @Kernel Ω β m inferInstance} [IsMarkovKernel κ]
    (hrect : ∀ (s : Set Ω), @MeasurableSet Ω m s → ∀ (u : Set β), MeasurableSet u →
      P (s ∩ X ⁻¹' u) = ∫⁻ ω in s, κ ω u ∂P) :
    @HasCondDistrib Ω Ω β mΩ m _ X id κ P := by
  have hprod : @Measurable Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) :=
    (measurable_id'' hm).prodMk hX
  refine ⟨@Measurable.aemeasurable Ω (Ω × β) mΩ (m.prod inferInstance) _ _ hprod, ?_⟩
  have htrim : @Measure.map Ω Ω mΩ m id P = P.trim hm := (trim_eq_map hm).symm
  rw [htrim]
  let _ : IsProbabilityMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩
  let _ : IsProbabilityMeasure
      (@Measure.map Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) P) :=
    ⟨by
      rw [@Measure.map_apply Ω (Ω × β) mΩ (m.prod inferInstance) P (fun ω ↦ (ω, X ω)) hprod
        Set.univ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine @Measure.ext_prod Ω β m _ _ _ _ fun {s u} hs hu ↦ ?_
  dsimp only [id]
  rw [@Measure.map_apply Ω (Ω × β) mΩ (m.prod inferInstance) P (fun ω ↦ (ω, X ω)) hprod (s ×ˢ u)
        (hs.prod hu),
    @Measure.compProd_apply_prod Ω β m _ (P.trim hm) κ _ _ s u hs hu,
    setLIntegral_trim hm (κ.measurable_coe hu) hs]
  exact hrect s hs u hu

/-- Disintegration of Lebesgue integrals against `@HasCondDistrib Ω Ω β mΩ m _ X id κ P`. -/
private theorem lintegral_pair_of_hasCondDistrib_id {Ω β : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} (hX : Measurable X) (hm : m ≤ mΩ)
    {κ : @Kernel Ω β m inferInstance} [IsMarkovKernel κ]
    (hcd : @HasCondDistrib Ω Ω β mΩ m _ X id κ P)
    {g : Ω × β → ℝ≥0∞} (hg : @Measurable (Ω × β) ℝ≥0∞ (m.prod inferInstance) _ g) :
    ∫⁻ ω, g (ω, X ω) ∂P = ∫⁻ ω, ∫⁻ x, g (ω, x) ∂κ ω ∂P := by
  have hprod : @Measurable Ω (Ω × β) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) :=
    (measurable_id'' hm).prodMk hX
  have hmap := hcd.map_eq
  dsimp only [id] at hmap
  rw [← trim_eq_map hm] at hmap
  let _ : IsProbabilityMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩
  rw [← @lintegral_map Ω (Ω × β) mΩ (m.prod inferInstance) P g (fun ω ↦ (ω, X ω)) hg hprod,
    hmap, @Measure.lintegral_compProd Ω β m _ (P.trim hm) κ _ _ g hg,
    lintegral_trim hm (@Measurable.lintegral_kernel_prod_right' Ω β m _ κ _ g hg)]

/-- Rectangle measure evaluation from `@HasCondDistrib Ω Ω β mΩ m _ X id κ P`. -/
private theorem measure_inter_preimage_of_hasCondDistrib_id {Ω β : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → β} (hX : Measurable X) (hm : m ≤ mΩ)
    {κ : @Kernel Ω β m inferInstance} [IsMarkovKernel κ]
    (hcd : @HasCondDistrib Ω Ω β mΩ m _ X id κ P)
    {s : Set Ω} (hs : @MeasurableSet Ω m s) {u : Set β} (hu : MeasurableSet u) :
    P (s ∩ X ⁻¹' u) = ∫⁻ ω in s, κ ω u ∂P := by
  let g : Ω × β → ℝ≥0∞ := (s ×ˢ u).indicator 1
  have hg : @Measurable (Ω × β) ℝ≥0∞ (m.prod inferInstance) _ g :=
    measurable_const.indicator (hs.prod hu)
  have h1 : P (s ∩ X ⁻¹' u) = ∫⁻ ω, g (ω, X ω) ∂P := by
    rw [← lintegral_indicator_one ((hm s hs).inter (hX hu))]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ s <;> by_cases hXω : X ω ∈ u <;> simp [g, hω, hXω]
  rw [h1, lintegral_pair_of_hasCondDistrib_id hX hm hcd hg, ← lintegral_indicator (hm s hs)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω, ← lintegral_indicator_one hu]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ u <;> simp [g, hω, hx]
  · simp [g, hω]

/-- Transferring a conditional distribution along a factor map $Z \colon \Omega \to \mathcal{Z}$
whenever $m \le \sigma(Z)$ and $\kappa(\omega) = \eta(Z(\omega))$. -/
private theorem hasCondDistrib_id_of_comap {Ω β γ : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → β} (hW : Measurable W) {Z : Ω → γ} (hZ : Measurable Z)
    (hm : m ≤ MeasurableSpace.comap Z inferInstance)
    {η : Kernel γ β} [IsMarkovKernel η] (hcd : HasCondDistrib W Z η P)
    {κ : @Kernel Ω β m inferInstance} [IsMarkovKernel κ]
    (hκ : ∀ ω, κ ω = η (Z ω)) :
    @HasCondDistrib Ω Ω β mΩ m _ W id κ P := by
  refine hasCondDistrib_id_of_prod hW (hm.trans hZ.comap_le) fun s hs u hu ↦ ?_
  obtain ⟨A, hA, rfl⟩ := hm s hs
  let _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hpre : Z ⁻¹' A ∩ W ⁻¹' u = (fun ω ↦ (Z ω, W ω)) ⁻¹' (A ×ˢ u) := rfl
  rw [hpre, ← Measure.map_apply (hZ.prodMk hW) (hA.prod hu), hcd.map_eq,
    Measure.compProd_apply_prod hA hu, setLIntegral_map hA (η.measurable_coe hu) hZ]
  refine setLIntegral_congr_fun (hZ hA) fun ω _ ↦ ?_
  rw [hκ ω]

private theorem integrable_map_of_comp {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {P : Measure α} {φ : α → β} {f : β → ℝ}
    (hφ : Measurable φ) (hf : Measurable f) (hcomp : Integrable (f ∘ φ) P) :
    Integrable f (P.map φ) :=
  (integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).mpr hcomp

private theorem integral_map_of_comp {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {P : Measure α} {φ : α → β} {f : β → ℝ}
    (hφ : Measurable φ) (hf : Integrable f (P.map φ)) :
    ∫ x, f (φ x) ∂P = ∫ y, f y ∂P.map φ :=
  (integral_map hφ.aemeasurable hf.aestronglyMeasurable).symm

/-- Conditional expectation formula $P[X \mid m] = \int x\, d\kappa(\cdot)(x)$ a.s. derived from
`@HasCondDistrib Ω Ω ℝ mΩ m _ X id κ P` and `Integrable X P`. -/
private theorem condExp_of_hasCondDistrib_id {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hm : m ≤ mΩ)
    {κ : @Kernel Ω ℝ m inferInstance} [IsMarkovKernel κ]
    (hcd : @HasCondDistrib Ω Ω ℝ mΩ m _ X id κ P) (hInt : Integrable X P) :
    P[X | m] =ᵐ[P] fun ω ↦ ∫ x, x ∂κ ω := by
  let f : Ω → ℝ := fun ω ↦ ∫ x, x ∂κ ω
  have hf_sm : StronglyMeasurable[m] f :=
    @StronglyMeasurable.integral_kernel Ω ℝ m _ κ ℝ _ _ (fun x ↦ x) stronglyMeasurable_id
  have hprod : @Measurable Ω (Ω × ℝ) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) :=
    (measurable_id'' hm).prodMk hX
  have hmap := hcd.map_eq
  dsimp only [id] at hmap
  rw [← trim_eq_map hm] at hmap
  let _ : IsProbabilityMeasure (P.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩
  have hInt_snd : Integrable (Prod.snd : Ω × ℝ → ℝ) (P.trim hm ⊗ₘ κ) := by
    rw [← hmap]
    exact @integrable_map_of_comp Ω (Ω × ℝ) mΩ (m.prod inferInstance) P
      (fun ω ↦ (ω, X ω)) Prod.snd hprod (@measurable_snd Ω ℝ m _) hInt
  have hInt_norm_trim : Integrable (fun ω ↦ ∫ x, ‖x‖ ∂κ ω) (P.trim hm) :=
    ((Measure.integrable_compProd_iff hInt_snd.aestronglyMeasurable).mp hInt_snd).2
  have hf_int_trim : Integrable f (P.trim hm) :=
    hInt_norm_trim.mono' hf_sm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_integral_le_integral_norm (fun x : ℝ ↦ x))
  have hf_int : Integrable f P := by
    refine ⟨(hf_sm.mono hm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← lintegral_trim hm hf_sm.eNorm]
    exact hf_int_trim.2
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hInt (fun _ _ _ ↦ hf_int.integrableOn)
    ?_ hf_sm.aestronglyMeasurable).symm
  intro s hs _
  let Φ : Ω × ℝ → ℝ := (s ×ˢ Set.univ).indicator Prod.snd
  have hΦ_int_comp : Integrable Φ (P.trim hm ⊗ₘ κ) :=
    hInt_snd.indicator (hs.prod MeasurableSet.univ)
  have hΦ_int_map :
      Integrable Φ (@Measure.map Ω (Ω × ℝ) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) P) :=
    hmap ▸ hΦ_int_comp
  have h_lhs : ∫ ω in s, X ω ∂P =
      ∫ p, Φ p ∂(@Measure.map Ω (Ω × ℝ) mΩ (m.prod inferInstance) (fun ω ↦ (ω, X ω)) P) := by
    rw [← integral_indicator (hm s hs),
      ← @integral_map_of_comp Ω (Ω × ℝ) mΩ (m.prod inferInstance) P (fun ω ↦ (ω, X ω)) Φ
        hprod hΦ_int_map]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ s <;> simp [Φ, hω]
  have h_rhs : ∫ ω in s, f ω ∂P = ∫ p, Φ p ∂(P.trim hm ⊗ₘ κ) := by
    rw [setIntegral_trim hm hf_sm hs, ← integral_indicator hs,
      Measure.integral_compProd hΦ_int_comp]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ s <;> simp [Φ, f, hω]
  rw [h_lhs, h_rhs, hmap]

end Helpers

section StateSpaceTransition

/-- Canonical Gamma--Beta state-space transition kernel on finite count prefixes paired with the
current latent state: maps `(y, θ)` to
`gammaBetaTransitionKernel (R.qStar t) (R.qStarStar t) (shapeFiltSeq R t y) (rateFilt R t) θ`. -/
def stateTransitionSeqKernel (R : ThinningRates) (t : ℕ) :
    Kernel ((Fin (t + 1) → ℕ) × ℝ) ℝ where
  toFun p :=
    gammaBetaTransitionKernel (R.qStar t) (R.qStarStar t)
      (shapeFiltSeq R t p.1) (rateFilt R t) p.2
  measurable' := by
    intro s hs
    have hpre : (fun p : (Fin (t + 1) → ℕ) × ℝ ↦
        gammaBetaTransitionKernel (R.qStar t) (R.qStarStar t)
          (shapeFiltSeq R t p.1) (rateFilt R t) p.2) ⁻¹' s =
        ⋃ y : Fin (t + 1) → ℕ, ({y} : Set (Fin (t + 1) → ℕ)) ×ˢ
          ((gammaBetaTransitionKernel (R.qStar t) (R.qStarStar t)
            (shapeFiltSeq R t y) (rateFilt R t)) ⁻¹' s) := by
      ext ⟨y, θ⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun y ↦
      (MeasurableSet.singleton y).prod
        ((gammaBetaTransitionKernel (R.qStar t) (R.qStarStar t)
          (shapeFiltSeq R t y) (rateFilt R t)).measurable hs)

/-- Pointwise evaluation of `stateTransitionSeqKernel`. -/
@[simp]
theorem stateTransitionSeqKernel_apply (R : ThinningRates) (t : ℕ)
    (p : (Fin (t + 1) → ℕ) × ℝ) :
    stateTransitionSeqKernel R t p =
      gammaBetaTransitionKernel (R.qStar t) (R.qStarStar t)
        (shapeFiltSeq R t p.1) (rateFilt R t) p.2 := rfl

/-- `stateTransitionSeqKernel R t` is a Markov kernel. -/
instance instIsMarkovKernelStateTransitionSeqKernel (R : ThinningRates) (t : ℕ) :
    IsMarkovKernel (stateTransitionSeqKernel R t) where
  isProbabilityMeasure p := by
    rw [stateTransitionSeqKernel_apply]
    let _ := isMarkovKernel_gammaBetaTransitionKernel
      (shapeFiltSeq_pos R t p.1).le (rateFilt_pos R t) (R.qStar_nonneg t)
      (R.qStar_le_qStarStar t) (R.qStarStar_le_one t) (R.qStarStar_pos t)
    infer_instance

/-- Canonical multiplicative--additive state-space transition kernel on the joint history
$\sigma$-algebra `jointSigma Y Θ R.observed t`, mapping $\omega$ to
$\kappa_{\mathrm{GB}}(q_t^\ast, q_t^{\ast\ast}, \alpha_{t+1}(\omega),
\beta_{t+1})(\Theta_t(\omega))$. -/
def stateTransitionKernel (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ)
    (t : ℕ) : @Kernel Ω ℝ (jointSigma Y Θ R.observed t) inferInstance :=
  (stateTransitionSeqKernel R t).comap
    (fun ω ↦ (obsPrefix Y R.observed (t + 1) ω, Θ t ω))
    (((measurable_obsPrefix_succ Y R.observed t).mono le_sup_left le_rfl).prodMk
      ((measurable_theta_stateSigma Θ t).mono le_sup_right le_rfl))

/-- Pointwise evaluation of `stateTransitionKernel`. -/
@[simp]
theorem stateTransitionKernel_apply (R : ThinningRates) {Ω : Type*} (Y : ℕ → Ω → ℕ)
    (Θ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    stateTransitionKernel R Y Θ t ω =
      gammaBetaTransitionKernel (R.qStar t) (R.qStarStar t)
        (shapeFilt R Y t ω) (rateFilt R t) (Θ t ω) := rfl

/-- `stateTransitionKernel R Y Θ t` is a Markov kernel. -/
instance instIsMarkovKernelStateTransitionKernel (R : ThinningRates) {Ω : Type*}
    (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) (t : ℕ) :
    IsMarkovKernel (stateTransitionKernel R Y Θ t) where
  isProbabilityMeasure ω := by
    rw [stateTransitionKernel_apply]
    let _ := isMarkovKernel_gammaBetaTransitionKernel
      (shapeFilt_pos R Y t ω).le (rateFilt_pos R t) (R.qStar_nonneg t)
      (R.qStar_le_qStarStar t) (R.qStarStar_le_one t) (R.qStarStar_pos t)
    infer_instance

/-- Predicate asserting that the latent state process $(\Theta_t)$ evolves according to the
multiplicative--additive Gamma--Beta state-space transition kernel given the joint history
$\mathcal{G}_t = \mathcal{F}_t \vee \sigma(\Theta_{0:t})$ at every time $t \ge 0$. -/
def HasStateSpaceTransition (R : ThinningRates) {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) : Prop :=
  ∀ t, @HasCondDistrib Ω Ω ℝ mΩ (jointSigma Y Θ R.observed t) _
    (Θ (t + 1)) id (stateTransitionKernel R Y Θ t) P

/-- Joint predictive disintegration of $(\Theta_t, Y_t)$ at a single time step $t$. -/
private theorem lintegral_pred_joint_of_step {R : ThinningRates} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hY : ∀ s, Measurable (Y s)) (hΘ : ∀ s, Measurable (Θ s)) (t : ℕ)
    (hMeas : @HasCondDistrib Ω Ω ℕ mΩ (measurementSigma Y Θ R.observed t) _
      (Y t) id (poissonStateKernel R Y Θ t) P)
    (hPred : @HasCondDistrib Ω Ω ℝ mΩ (obsSigmaPred Y R.observed t) _
      (Θ t) id (predictiveStateKernel R Y t) P)
    {s : Set Ω} (hs : @MeasurableSet Ω (obsSigmaPred Y R.observed t) s)
    {u : Set ℕ} (hu : MeasurableSet u) {v : Set ℝ} (hv : MeasurableSet v) :
    P (s ∩ Y t ⁻¹' u ∩ Θ t ⁻¹' v) =
      ∫⁻ ω in s,
        (gammaMeasure (shapePred R Y t ω) (ratePred R t) ⊗ₘ scaledPoissonKernel (R.lam t))
          (v ×ˢ u) ∂P := by
  have hprev_le : obsSigmaPred Y R.observed t ≤ mΩ := obsSigmaPred_le hY R.observed t
  have hmeas_le : measurementSigma Y Θ R.observed t ≤ mΩ := measurementSigma_le hY hΘ R.observed t
  have hA : @MeasurableSet Ω (measurementSigma Y Θ R.observed t) (s ∩ Θ t ⁻¹' v) :=
    ((le_sup_left : obsSigmaPred Y R.observed t ≤ measurementSigma Y Θ R.observed t) s hs).inter
      (measurable_theta_measurementSigma Y Θ R.observed t hv)
  have hpre : s ∩ Y t ⁻¹' u ∩ Θ t ⁻¹' v = (s ∩ Θ t ⁻¹' v) ∩ Y t ⁻¹' u := by
    ext ω; simp only [Set.mem_inter_iff]; tauto
  rw [hpre, measure_inter_preimage_of_hasCondDistrib_id (hY t) hmeas_le hMeas hA hu]
  let g : Ω × ℝ → ℝ≥0∞ := (s ×ˢ v).indicator (fun p ↦ scaledPoissonKernel (R.lam t) p.2 u)
  have hg : @Measurable (Ω × ℝ) ℝ≥0∞ ((obsSigmaPred Y R.observed t).prod inferInstance) _ g :=
    (((scaledPoissonKernel (R.lam t)).measurable_coe hu).comp measurable_snd).indicator (hs.prod hv)
  have hstep : ∫⁻ ω in s ∩ Θ t ⁻¹' v, poissonStateKernel R Y Θ t ω u ∂P =
      ∫⁻ ω, g (ω, Θ t ω) ∂P := by
    rw [← lintegral_indicator (hmeas_le _ hA)]
    refine lintegral_congr fun ω ↦ by
      by_cases h1 : ω ∈ s <;> by_cases h2 : Θ t ω ∈ v <;> simp [g, h1, h2]
  rw [hstep, lintegral_pair_of_hasCondDistrib_id (hΘ t) hprev_le hPred hg,
    ← lintegral_indicator (hprev_le s hs)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω, predictiveStateKernel_apply]
    let _ := isProbabilityMeasure_gammaMeasure (shapePred_pos R Y t ω) (ratePred_pos R t)
    rw [Measure.compProd_apply_prod hv hu, ← lintegral_indicator hv]
    refine lintegral_congr fun θ ↦ by by_cases hθ : θ ∈ v <;> simp [g, hω, hθ]
  · simp [g, hω]

/-- Single-step Negative Binomial predictive law at time $t$. -/
private theorem hasCondDistrib_Y_pred_of_step {R : ThinningRates} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hY : ∀ s, Measurable (Y s)) (hΘ : ∀ s, Measurable (Θ s)) (t : ℕ)
    (hMeas : @HasCondDistrib Ω Ω ℕ mΩ (measurementSigma Y Θ R.observed t) _
      (Y t) id (poissonStateKernel R Y Θ t) P)
    (hPred : @HasCondDistrib Ω Ω ℝ mΩ (obsSigmaPred Y R.observed t) _
      (Θ t) id (predictiveStateKernel R Y t) P) :
    @HasCondDistrib Ω Ω ℕ mΩ (obsSigmaPred Y R.observed t) _
      (Y t) id (predictiveCountKernel R Y t) P := by
  refine hasCondDistrib_id_of_prod (hY t) (obsSigmaPred_le hY R.observed t) fun s hs u hu ↦ ?_
  have hpre : s ∩ Y t ⁻¹' u = s ∩ Y t ⁻¹' u ∩ Θ t ⁻¹' Set.univ := by ext ω; simp
  rw [hpre, lintegral_pred_joint_of_step hY hΘ t hMeas hPred hs hu MeasurableSet.univ]
  refine setLIntegral_congr_fun (obsSigmaPred_le hY R.observed t s hs) fun ω _ ↦ ?_
  rw [predictiveCountKernel_apply,
    ← snd_compProd_gammaMeasure_scaledPoissonKernel (shapePred_pos R Y t ω) (ratePred_pos R t)
      (R.lam_pos t), Measure.snd_apply hu, Set.univ_prod]

/-- Single-step posterior integral identity on `(obsSigmaPred t).prod ℕ` when $Y_t$ is observed. -/
private theorem lintegral_filt_joint_of_step_observed {R : ThinningRates} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hY : ∀ s, Measurable (Y s)) (hΘ : ∀ s, Measurable (Θ s)) {t : ℕ}
    (hobs : R.observed t = true)
    (hMeas : @HasCondDistrib Ω Ω ℕ mΩ (measurementSigma Y Θ R.observed t) _
      (Y t) id (poissonStateKernel R Y Θ t) P)
    (hPred : @HasCondDistrib Ω Ω ℝ mΩ (obsSigmaPred Y R.observed t) _
      (Θ t) id (predictiveStateKernel R Y t) P)
    {E : Set (Ω × ℕ)}
    (hE : @MeasurableSet (Ω × ℕ) ((obsSigmaPred Y R.observed t).prod inferInstance) E)
    {v : Set ℝ} (hv : MeasurableSet v) :
    P ((fun ω ↦ (ω, Y t ω)) ⁻¹' E ∩ Θ t ⁻¹' v) =
      ∫⁻ ω in (fun ω ↦ (ω, Y t ω)) ⁻¹' E, filteringKernel R Y t ω v ∂P := by
  have hprev_le : obsSigmaPred Y R.observed t ≤ mΩ := obsSigmaPred_le hY R.observed t
  have hYpred := hasCondDistrib_Y_pred_of_step hY hΘ t hMeas hPred
  let ψ : Ω → Ω × ℕ := fun ω ↦ (ω, Y t ω)
  have hψ_m : @Measurable Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance) ψ :=
    (measurable_id'' hprev_le).prodMk (hY t)
  let postSeqK : Kernel ((Fin t → ℕ) × ℕ) ℝ :=
    { toFun := fun q ↦ gammaMeasure (shapePredSeq R t q.1 + (q.2 : ℝ)) (ratePred R t + R.lam t)
      measurable' := Measurable.of_discrete }
  let postK : @Kernel (Ω × ℕ) ℝ ((obsSigmaPred Y R.observed t).prod inferInstance) inferInstance :=
    postSeqK.comap (Prod.map (obsPrefix Y R.observed t) id)
      (((measurable_obsPrefix Y R.observed t).comp
        (@measurable_fst Ω ℕ (obsSigmaPred Y R.observed t) _)).prodMk
        (@measurable_snd Ω ℕ (obsSigmaPred Y R.observed t) _))
  let μL : @Measure (Ω × ℕ) ((obsSigmaPred Y R.observed t).prod inferInstance) :=
    @Measure.map Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
      ψ (P.restrict (Θ t ⁻¹' v))
  let μR : @Measure (Ω × ℕ) ((obsSigmaPred Y R.observed t).prod inferInstance) :=
    (@Measure.map Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance) ψ P).withDensity
      (fun p ↦ postK p v)
  have hμL_fin : IsFiniteMeasure μL :=
    ⟨by
      rw [@Measure.map_apply Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
        (P.restrict (Θ t ⁻¹' v)) ψ hψ_m Set.univ MeasurableSet.univ, Set.preimage_univ]
      exact measure_lt_top _ _⟩
  have hμLR : μL = μR := by
    refine @Measure.ext_prod Ω ℕ (obsSigmaPred Y R.observed t) _ μL μR hμL_fin
      fun {s u} hs hu ↦ ?_
    have hL : μL (s ×ˢ u) = P (s ∩ Y t ⁻¹' u ∩ Θ t ⁻¹' v) := by
      rw [@Measure.map_apply Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
            (P.restrict (Θ t ⁻¹' v)) ψ hψ_m (s ×ˢ u) (hs.prod hu),
        Measure.restrict_apply (hψ_m (hs.prod hu))]
      rfl
    have hR : μR (s ×ˢ u) =
        ∫⁻ ω in s,
          (TauCeti.Probability.negativeBinomialMeasure (shapePred R Y t ω)
              (ratePred R t / (ratePred R t + R.lam t)) ⊗ₘ
            scaledGammaPoissonKernel (shapePred R Y t ω) (ratePred R t) (R.lam t))
            (u ×ˢ v) ∂P := by
      rw [withDensity_apply _ (hs.prod hu),
        ← @lintegral_indicator (Ω × ℕ) ((obsSigmaPred Y R.observed t).prod inferInstance)
            _ _ (hs.prod hu),
        @lintegral_map Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance) P
          ((s ×ˢ u).indicator fun p ↦ postK p v) ψ
          ((postK.measurable_coe hv).indicator (hs.prod hu)) hψ_m,
        lintegral_pair_of_hasCondDistrib_id (hY t) hprev_le hYpred
          ((postK.measurable_coe hv).indicator (hs.prod hu)),
        ← lintegral_indicator (hprev_le s hs)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω, predictiveCountKernel_apply]
        have ha := shapePred_pos R Y t ω
        have hβ := ratePred_pos R t
        have hlam := R.lam_pos t
        let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure ha.le
          (div_pos hβ (add_pos hβ hlam)) ((div_le_one (add_pos hβ hlam)).mpr (by linarith))
        let _ := isMarkovKernel_scaledGammaPoissonKernel ha hβ hlam
        rw [Measure.compProd_apply_prod hu hv, ← lintegral_indicator hu]
        refine lintegral_congr fun k ↦ by
          by_cases hk : k ∈ u <;> simp [postK, postSeqK, shapePred_def, hω, hk]
      · simp [hω]
    rw [hL, hR, lintegral_pred_joint_of_step hY hΘ t hMeas hPred hs hu hv]
    refine setLIntegral_congr_fun (hprev_le s hs) fun ω _ ↦ ?_
    rw [← map_swap_compProd_gammaMeasure_scaledPoissonKernel
      (shapePred_pos R Y t ω) (ratePred_pos R t) (R.lam_pos t),
      Measure.map_apply measurable_swap (hu.prod hv), Set.preimage_swap_prod]
  have heq := congrArg (fun μ ↦ μ E) hμLR
  rw [@Measure.map_apply Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance)
        (P.restrict (Θ t ⁻¹' v)) ψ hψ_m E hE,
    Measure.restrict_apply (hψ_m hE), withDensity_apply _ hE,
    ← @lintegral_indicator (Ω × ℕ) ((obsSigmaPred Y R.observed t).prod inferInstance) _ _ hE,
    @lintegral_map Ω (Ω × ℕ) mΩ ((obsSigmaPred Y R.observed t).prod inferInstance) P
      (E.indicator fun p ↦ postK p v) ψ ((postK.measurable_coe hv).indicator hE) hψ_m] at heq
  rw [heq, ← lintegral_indicator (hψ_m hE)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ψ ω ∈ E
  · simp only [Set.mem_preimage, hω, Set.indicator_of_mem]
    rw [filteringKernel_apply, shapeFilt_of_observed R Y hobs, rateFilt_of_observed R hobs]; rfl
  · simp [hω]

/-- Single-step Bayes filtering update from the measurement kernel and predictive Gamma law. -/
private theorem hasCondDistrib_filt_of_pred {R : ThinningRates} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hY : ∀ s, Measurable (Y s)) (hΘ : ∀ s, Measurable (Θ s)) (t : ℕ)
    (hMeas : @HasCondDistrib Ω Ω ℕ mΩ (measurementSigma Y Θ R.observed t) _
      (Y t) id (poissonStateKernel R Y Θ t) P)
    (hPred : @HasCondDistrib Ω Ω ℝ mΩ (obsSigmaPred Y R.observed t) _
      (Θ t) id (predictiveStateKernel R Y t) P) :
    @HasCondDistrib Ω Ω ℝ mΩ (obsSigma Y R.observed t) _
      (Θ t) id (filteringKernel R Y t) P := by
  refine hasCondDistrib_id_of_prod (hΘ t) (obsSigma_le hY R.observed t) fun S hS v hv ↦ ?_
  by_cases hobs : R.observed t = true
  · let ψ : Ω → Ω × ℕ := fun ω ↦ (ω, Y t ω)
    have hcomap : obsSigma Y R.observed t =
        MeasurableSpace.comap ψ ((obsSigmaPred Y R.observed t).prod inferInstance) := by
      rw [obsSigma_eq_sup_comap, hobs]; simp only [↓reduceIte]
      change obsSigmaPred Y R.observed t ⊔ MeasurableSpace.comap (Y t) inferInstance =
        MeasurableSpace.comap ψ (MeasurableSpace.comap Prod.fst (obsSigmaPred Y R.observed t) ⊔
          MeasurableSpace.comap Prod.snd inferInstance)
      rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      change obsSigmaPred Y R.observed t ⊔ MeasurableSpace.comap (Y t) inferInstance =
        MeasurableSpace.comap id (obsSigmaPred Y R.observed t) ⊔
          MeasurableSpace.comap (Y t) inferInstance
      rw [MeasurableSpace.comap_id]
    rw [hcomap] at hS
    obtain ⟨E, hE, rfl⟩ := hS
    exact lintegral_filt_joint_of_step_observed hY hΘ hobs hMeas hPred hE hv
  · have hobsF : R.observed t = false := Bool.eq_false_iff.mpr hobs
    have hsig : obsSigma Y R.observed t = obsSigmaPred Y R.observed t := by
      rw [obsSigma_eq_sup_comap, hobsF]; simp
    have hS' : @MeasurableSet Ω (obsSigmaPred Y R.observed t) S := hsig ▸ hS
    rw [measure_inter_preimage_of_hasCondDistrib_id (hΘ t) (obsSigmaPred_le hY R.observed t)
      hPred hS' hv]
    refine setLIntegral_congr_fun (obsSigmaPred_le hY R.observed t S hS') fun ω _ ↦ ?_
    rw [filteringKernel_apply, predictiveStateKernel_apply,
      shapeFilt_of_unobserved R Y hobsF, rateFilt_of_unobserved R hobsF]

/-- Single-step Gamma prediction update from the filtering Gamma law at time $t$ and the
multiplicative--additive state-space transition at time $t$. -/
private theorem hasCondDistrib_pred_succ_of_filt {R : ThinningRates} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hY : ∀ s, Measurable (Y s)) (hΘ : ∀ s, Measurable (Θ s)) (t : ℕ)
    (hFilt : @HasCondDistrib Ω Ω ℝ mΩ (obsSigma Y R.observed t) _
      (Θ t) id (filteringKernel R Y t) P)
    (hTrans : @HasCondDistrib Ω Ω ℝ mΩ (jointSigma Y Θ R.observed t) _
      (Θ (t + 1)) id (stateTransitionKernel R Y Θ t) P) :
    @HasCondDistrib Ω Ω ℝ mΩ (obsSigma Y R.observed t) _
      (Θ (t + 1)) id (predictiveStateKernel R Y (t + 1)) P := by
  have hobs_le : obsSigma Y R.observed t ≤ mΩ := obsSigma_le hY R.observed t
  have hjoint_le : jointSigma Y Θ R.observed t ≤ mΩ := jointSigma_le hY hΘ R.observed t
  refine hasCondDistrib_id_of_prod (hΘ (t + 1)) hobs_le fun s hs u hu ↦ ?_
  have hs_joint : @MeasurableSet Ω (jointSigma Y Θ R.observed t) s :=
    (le_sup_left : obsSigma Y R.observed t ≤ jointSigma Y Θ R.observed t) s hs
  rw [measure_inter_preimage_of_hasCondDistrib_id (hΘ (t + 1)) hjoint_le hTrans hs_joint hu]
  let g : Ω × ℝ → ℝ≥0∞ :=
    (s ×ˢ Set.univ).indicator
      (fun p ↦ stateTransitionSeqKernel R t (obsPrefix Y R.observed (t + 1) p.1, p.2) u)
  have hg : @Measurable (Ω × ℝ) ℝ≥0∞ ((obsSigma Y R.observed t).prod inferInstance) _ g := by
    refine Measurable.indicator ?_ (hs.prod MeasurableSet.univ)
    have hpair : @Measurable (Ω × ℝ) ((Fin (t + 1) → ℕ) × ℝ)
        ((obsSigma Y R.observed t).prod inferInstance) _
        (fun p ↦ (obsPrefix Y R.observed (t + 1) p.1, p.2)) :=
      ((measurable_obsPrefix_succ Y R.observed t).comp
        (@measurable_fst Ω ℝ (obsSigma Y R.observed t) _)).prodMk
        (@measurable_snd Ω ℝ (obsSigma Y R.observed t) _)
    exact ((stateTransitionSeqKernel R t).measurable_coe hu).comp hpair
  have hstep : ∫⁻ ω in s, stateTransitionKernel R Y Θ t ω u ∂P = ∫⁻ ω, g (ω, Θ t ω) ∂P := by
    rw [← lintegral_indicator (hobs_le s hs)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      dsimp only [g]
      rw [Set.indicator_of_mem (Set.mk_mem_prod hω (Set.mem_univ _))]
      rfl
    · simp [g, hω]
  rw [hstep, lintegral_pair_of_hasCondDistrib_id (hΘ t) hobs_le hFilt hg,
    ← lintegral_indicator (hobs_le s hs)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω, filteringKernel_apply, predictiveStateKernel_apply]
    have hinner : ∫⁻ θ, g (ω, θ) ∂gammaMeasure (shapeFilt R Y t ω) (rateFilt R t) =
        ((gammaLaw (shapeFilt R Y t ω) (rateFilt R t)).bind
          (gammaBetaTransitionKernel (R.qStar t) (R.qStarStar t)
            (shapeFilt R Y t ω) (rateFilt R t))) u := by
      rw [gammaLaw_of_pos (shapeFilt_pos R Y t ω),
        Measure.bind_apply hu
          (gammaBetaTransitionKernel (R.qStar t) (R.qStarStar t)
            (shapeFilt R Y t ω) (rateFilt R t)).aemeasurable]
      refine lintegral_congr fun θ ↦ ?_
      dsimp only [g]
      rw [Set.indicator_of_mem (Set.mk_mem_prod hω (Set.mem_univ _))]
      rfl
    rw [hinner,
      bind_gammaLaw_gammaBetaTransitionKernel (shapeFilt_pos R Y t ω).le (rateFilt_pos R t)
        (R.qStar_nonneg t) (R.qStar_le_qStarStar t) (R.qStarStar_le_one t) (R.qStarStar_pos t),
      ← shapePred_succ, ← ratePred_succ, gammaLaw_of_pos (shapePred_pos R Y (t + 1) ω)]
  · simp [g, hω]

/-- Equivalence between the observation-driven predictive Gamma specification and the
multiplicative--additive state-space representation: conditional Poisson measurements, initial
Gamma prior $\Theta_0 \sim \mathrm{Gamma}(\beta_0, \beta_0)$, and the Gamma--Beta state-space
transition kernel jointly imply `ExtendedHFProcess R P Y Θ`. -/
theorem extendedHFProcess_of_stateSpaceTransition {R : ThinningRates} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hY : ∀ t, Measurable (Y t)) (hΘ : ∀ t, Measurable (Θ t))
    (hMeas : ∀ t,
      @HasCondDistrib Ω Ω ℕ mΩ (measurementSigma Y Θ R.observed t) _
        (Y t) id (poissonStateKernel R Y Θ t) P)
    (hInit : HasLaw (Θ 0) (gammaMeasure R.β₀ R.β₀) P)
    (hTrans : HasStateSpaceTransition R P Y Θ) :
    ExtendedHFProcess R P Y Θ := by
  have hPredAll : ∀ t,
      @HasCondDistrib Ω Ω ℝ mΩ (obsSigmaPred Y R.observed t) _
        (Θ t) id (predictiveStateKernel R Y t) P := by
    intro t
    induction t with
    | zero =>
      refine hasCondDistrib_id_of_prod (hΘ 0) bot_le fun s hs u hu ↦ ?_
      rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · rw [Set.univ_inter, Measure.restrict_univ]
        have hconst : ∀ ω, predictiveStateKernel R Y 0 ω u = gammaMeasure R.β₀ R.β₀ u :=
          fun _ ↦ rfl
        simp_rw [hconst]
        rw [lintegral_const, measure_univ, mul_one, ← Measure.map_apply (hΘ 0) hu, hInit.map_eq]
    | succ t ih =>
      have hFilt := hasCondDistrib_filt_of_pred hY hΘ t (hMeas t) ih
      exact hasCondDistrib_pred_succ_of_filt hY hΘ t hFilt (hTrans t)
  exact ⟨hY, hΘ, hMeas, hInit, fun t ↦ hPredAll (t + 1)⟩

end StateSpaceTransition

/-! ### 3. Random-coefficient AR(1) conditional mean -/

section AR1Mean

/-- Mean of the rescaled Beta thinning factor $B_{t+1} / q_t^{\ast\ast}$ under
$\mathrm{betaLaw}(q_t^\ast a, (1 - q_t^\ast) a)$ for $a > 0$: equals $q_t^\ast / q_t^{\ast\ast}$. -/
theorem integral_div_qStarStar_betaLaw (R : ThinningRates) (t : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ b, b / R.qStarStar t ∂betaLaw (R.qStar t * a) ((1 - R.qStar t) * a) =
      R.qStar t / R.qStarStar t := by
  have hab : 0 < R.qStar t * a + (1 - R.qStar t) * a := by ring_nf; exact ha
  rw [integral_div,
    integral_id_betaLaw (mul_nonneg (R.qStar_nonneg t) ha.le)
      (mul_nonneg (sub_nonneg.mpr (R.qStar_le_one t)) ha.le) hab]
  have hsum : R.qStar t * a + (1 - R.qStar t) * a = a := by ring
  rw [hsum, mul_div_cancel_right₀ _ ha.ne']

/-- The mean of the rescaled Beta thinning factor $B_{t+1} / q_t^{\ast\ast}$ is bounded above by
$1$. -/
theorem integral_div_qStarStar_betaLaw_le_one (R : ThinningRates) (t : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ b, b / R.qStarStar t ∂betaLaw (R.qStar t * a) ((1 - R.qStar t) * a) ≤ 1 := by
  rw [integral_div_qStarStar_betaLaw R t ha]; exact R.qStar_div_qStarStar_le_one t

/-- Affine conditional mean under `stateTransitionKernel`:
$\int x\, d\kappa_{\mathrm{trans}, t}(\omega)(x) = (q_t^\ast / q_t^{\ast\ast})\Theta_t(\omega) +
(1 - q_t^\ast / q_t^{\ast\ast})$. -/
theorem integral_id_stateTransitionKernel (R : ThinningRates) {Ω : Type*}
    (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ∫ x, x ∂stateTransitionKernel R Y Θ t ω =
      (R.qStar t / R.qStarStar t) * Θ t ω + (1 - R.qStar t / R.qStarStar t) := by
  rw [stateTransitionKernel_apply]
  exact integral_id_gammaBetaTransitionKernel (shapeFilt_pos R Y t ω) (rateFilt_pos R t)
    (R.qStar_nonneg t) (R.qStar_le_qStarStar t) (R.qStarStar_le_one t) (R.qStarStar_pos t) (Θ t ω)

/-- Random-coefficient AR(1) conditional mean identity for the latent process given the joint
history $\mathcal{G}_t = \mathcal{F}_t \vee \sigma(\Theta_{0:t})$:
$P[\Theta_{t+1} \mid \mathcal{G}_t] = (q_t^\ast / q_t^{\ast\ast})\Theta_t +
(1 - q_t^\ast / q_t^{\ast\ast})$ almost surely. -/
theorem condExp_theta_succ_joint {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hM : ExtendedHFProcess R P Y Θ) (hT : HasStateSpaceTransition R P Y Θ) (t : ℕ) :
    P[Θ (t + 1) | jointSigma Y Θ R.observed t] =ᵐ[P]
      fun ω ↦ (R.qStar t / R.qStarStar t) * Θ t ω + (1 - R.qStar t / R.qStarStar t) := by
  filter_upwards [condExp_of_hasCondDistrib_id (hM.measurable_Θ (t + 1))
    (jointSigma_le hM.measurable_Y hM.measurable_Θ R.observed t) (hT t)
    (hM.integrable_theta (t + 1))] with ω hω
  rw [hω, integral_id_stateTransitionKernel]

end AR1Mean

/-! ### 4. Constructive Ionescu--Tulcea realization -/

section CanonicalRealization

/-- Initial joint distribution of $(\Theta_0, Y_0)$ on $\mathbb{R} \times \mathbb{N}$:
$\mathrm{Gamma}(\beta_0, \beta_0) \otimes \kappa_{\mathrm{Pois}, \lambda_0}$. -/
def canonicalInitMeasure (R : ThinningRates) : Measure (ℝ × ℕ) :=
  gammaMeasure R.β₀ R.β₀ ⊗ₘ scaledPoissonKernel (R.lam 0)

/-- `canonicalInitMeasure R` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalInitMeasure (R : ThinningRates) :
    IsProbabilityMeasure (canonicalInitMeasure R) := by
  rw [canonicalInitMeasure]; let _ := isProbabilityMeasure_gammaMeasure R.β₀_pos R.β₀_pos
  infer_instance

/-- Extract the masked count prefix of length `n + 1` and current latent state from a finite
trajectory prefix on `Finset.Iic n`. -/
def canonicalPrefixMap (R : ThinningRates) (n : ℕ)
    (x : Π _i : Finset.Iic n, ℝ × ℕ) : (Fin (n + 1) → ℕ) × ℝ :=
  (fun i ↦ if R.observed i.1 then
      (x ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2
    else 0,
    (x ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1)

/-- Measurability of `canonicalPrefixMap R n`. -/
theorem measurable_canonicalPrefixMap (R : ThinningRates) (n : ℕ) :
    Measurable (canonicalPrefixMap R n) := by
  refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_)
    (measurable_fst.comp (measurable_pi_apply _))
  by_cases hi : R.observed i.1 = true
  · simp only [hi, ite_true]; exact measurable_snd.comp (measurable_pi_apply _)
  · simp only [hi]; exact measurable_const

/-- One-step latent-state transition kernel from trajectories up to time `n` to $\Theta_{n+1}$. -/
def canonicalStateKernel (R : ThinningRates) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, ℝ × ℕ) ℝ :=
  (stateTransitionSeqKernel R n).comap (canonicalPrefixMap R n) (measurable_canonicalPrefixMap R n)

/-- `canonicalStateKernel R n` is a Markov kernel. -/
instance instIsMarkovKernelCanonicalStateKernel (R : ThinningRates) (n : ℕ) :
    IsMarkovKernel (canonicalStateKernel R n) := by
  rw [canonicalStateKernel]; infer_instance

/-- One-step joint trajectory transition kernel from trajectories up to time `n` to
$(\Theta_{n+1}, Y_{n+1}) \in \mathbb{R} \times \mathbb{N}$. -/
def canonicalStepKernel (R : ThinningRates) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, ℝ × ℕ) (ℝ × ℕ) :=
  canonicalStateKernel R n ⊗ₖ
    (scaledPoissonKernel (R.lam (n + 1))).prodMkLeft (Π _i : Finset.Iic n, ℝ × ℕ)

/-- `canonicalStepKernel R n` is a Markov kernel. -/
instance instIsMarkovKernelCanonicalStepKernel (R : ThinningRates) (n : ℕ) :
    IsMarkovKernel (canonicalStepKernel R n) := by
  rw [canonicalStepKernel]; infer_instance

/-- Canonical Ionescu--Tulcea probability measure on the path space $\mathbb{N} \to \mathbb{R}
\times \mathbb{N}$ realizing both the extended Harvey--Fernandes process and its
multiplicative--additive state-space transition for every `ThinningRates` specification `R`. -/
def canonicalMeasure (R : ThinningRates) : Measure (ℕ → ℝ × ℕ) :=
  Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ × ℕ) (canonicalInitMeasure R) (canonicalStepKernel R)

/-- `canonicalMeasure R` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalMeasure (R : ThinningRates) :
    IsProbabilityMeasure (canonicalMeasure R) := by
  rw [canonicalMeasure]; infer_instance

/-- `canonicalMeasure R` is a probability measure (theorem form). -/
theorem isProbabilityMeasure_canonicalMeasure (R : ThinningRates) :
    IsProbabilityMeasure (canonicalMeasure R) :=
  inferInstance

private theorem map_eval_zero_canonicalMeasure (R : ThinningRates) :
    (canonicalMeasure R).map (fun ω : ℕ → ℝ × ℕ ↦ ω 0) = canonicalInitMeasure R := by
  let X : ℕ → Type := fun _ ↦ ℝ × ℕ
  let e := MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)
  have heval : (fun ω : Π n, X n ↦ ω 0) = e ∘ Preorder.frestrictLe (π := X) 0 := rfl
  change (Kernel.trajMeasure (X := X) (canonicalInitMeasure R) (canonicalStepKernel R)).map
      (fun ω ↦ ω 0) = canonicalInitMeasure R
  rw [heval, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe (X := X) 0),
    Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe (X := X) 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

private theorem jointSigma_le_comap_frestrictLe (obs : ℕ → Bool) (t : ℕ) :
    jointSigma (fun s (ω : ℕ → ℝ × ℕ) ↦ (ω s).2) (fun s (ω : ℕ → ℝ × ℕ) ↦ (ω s).1) obs t ≤
      MeasurableSpace.comap (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ × ℕ) t) inferInstance := by
  refine sup_le ?_ ?_
  · refine iSup₂_le fun s hs ↦ ?_
    split_ifs
    · dsimp only
      have hfac : (fun ω : ℕ → ℝ × ℕ ↦ (ω s).2) =
          (fun x : Π _i : Finset.Iic t, ℝ × ℕ ↦ (x ⟨s, Finset.mem_Iic.mpr hs⟩).2) ∘
            Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ × ℕ) t := rfl
      rw [hfac, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_snd.comp (measurable_pi_apply _)).comap_le
    · exact bot_le
  · refine iSup₂_le fun s hs ↦ ?_
    dsimp only
    have hfac : (fun ω : ℕ → ℝ × ℕ ↦ (ω s).1) =
        (fun x : Π _i : Finset.Iic t, ℝ × ℕ ↦ (x ⟨s, Finset.mem_Iic.mpr hs⟩).1) ∘
          Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ × ℕ) t := rfl
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_fst.comp (measurable_pi_apply _)).comap_le

private theorem measurementSigma_succ_le_comap_pair (obs : ℕ → Bool) (n : ℕ) :
    measurementSigma (fun s (ω : ℕ → ℝ × ℕ) ↦ (ω s).2) (fun s (ω : ℕ → ℝ × ℕ) ↦ (ω s).1)
        obs (n + 1) ≤
      MeasurableSpace.comap
        (fun ω : ℕ → ℝ × ℕ ↦
          (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ × ℕ) n ω, (ω (n + 1)).1))
        inferInstance := by
  let Z : (ℕ → ℝ × ℕ) → (Π _i : Finset.Iic n, ℝ × ℕ) × ℝ :=
    fun ω ↦ (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ × ℕ) n ω, (ω (n + 1)).1)
  have hfst : MeasurableSpace.comap
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ × ℕ) n) inferInstance ≤
      MeasurableSpace.comap Z inferInstance := by
    have h : Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ × ℕ) n = Prod.fst ∘ Z := rfl
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hsnd : MeasurableSpace.comap (fun ω : ℕ → ℝ × ℕ ↦ (ω (n + 1)).1) inferInstance ≤
      MeasurableSpace.comap Z inferInstance := by
    have h : (fun ω : ℕ → ℝ × ℕ ↦ (ω (n + 1)).1) = Prod.snd ∘ Z := rfl
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  refine sup_le ?_ ?_
  · rw [obsSigmaPred_succ]
    exact le_sup_left.trans ((jointSigma_le_comap_frestrictLe obs n).trans hfst)
  · refine iSup₂_le fun s hs ↦ ?_
    rcases Nat.of_le_succ hs with hsn | rfl
    · have hle : MeasurableSpace.comap (fun ω : ℕ → ℝ × ℕ ↦ (ω s).1) inferInstance ≤
          stateSigma (fun k (ω : ℕ → ℝ × ℕ) ↦ (ω k).1) n :=
        le_iSup₂ (f := fun k (_ : k ≤ n) ↦
          MeasurableSpace.comap (fun ω : ℕ → ℝ × ℕ ↦ (ω k).1) inferInstance) s hsn
      exact hle.trans (le_sup_right.trans ((jointSigma_le_comap_frestrictLe obs n).trans hfst))
    · exact hsnd

private theorem hasCondDistrib_step_canonicalMeasure (R : ThinningRates) (n : ℕ) :
    HasCondDistrib (fun ω : ℕ → ℝ × ℕ ↦ ω (n + 1))
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ × ℕ) n)
      (canonicalStepKernel R n) (canonicalMeasure R) := by
  let X : ℕ → Type := fun _ ↦ ℝ × ℕ
  refine ⟨((Preorder.measurable_frestrictLe (X := X) n).prodMk
    (measurable_pi_apply (a := n + 1))).aemeasurable, ?_⟩
  change (Kernel.trajMeasure (X := X) (canonicalInitMeasure R) (canonicalStepKernel R)).map
      (fun x : Π k, X k ↦ (Preorder.frestrictLe (π := X) n x, x (n + 1))) =
    (Kernel.trajMeasure (X := X) (canonicalInitMeasure R) (canonicalStepKernel R)).map
      (Preorder.frestrictLe (π := X) n) ⊗ₘ canonicalStepKernel R n
  exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := X) (μ₀ := canonicalInitMeasure R) (κ := canonicalStepKernel R) (a := n)).symm

/-- The canonical Ionescu--Tulcea measure satisfies `HasStateSpaceTransition`. -/
theorem hasStateSpaceTransition_canonicalMeasure (R : ThinningRates) :
    HasStateSpaceTransition R (canonicalMeasure R)
      (fun t ω ↦ (ω t).2) (fun t ω ↦ (ω t).1) := by
  intro t
  have hStep := hasCondDistrib_step_canonicalMeasure R t
  have hFst : HasCondDistrib (fun ω : ℕ → ℝ × ℕ ↦ (ω (t + 1)).1)
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ × ℕ) t)
      (canonicalStateKernel R t) (canonicalMeasure R) := by
    have h := hStep.fst
    rw [canonicalStepKernel, Kernel.fst_compProd] at h
    exact h
  exact hasCondDistrib_id_of_comap (measurable_fst.comp (measurable_pi_apply (t + 1)))
    (Preorder.measurable_frestrictLe t) (jointSigma_le_comap_frestrictLe R.observed t) hFst
    fun ω ↦ by
      simp only [stateTransitionKernel_apply, canonicalStateKernel, Kernel.comap_apply,
        stateTransitionSeqKernel_apply, canonicalPrefixMap, shapeFilt_def,
        Preorder.frestrictLe_apply]
      rfl

/-- The canonical Ionescu--Tulcea measure realizes `ExtendedHFProcess R` on
$\mathbb{N} \to \mathbb{R} \times \mathbb{N}$. -/
theorem extendedHFProcess_canonicalMeasure (R : ThinningRates) :
    ExtendedHFProcess R (canonicalMeasure R)
      (fun t ω ↦ (ω t).2) (fun t ω ↦ (ω t).1) := by
  let Y : ℕ → (ℕ → ℝ × ℕ) → ℕ := fun t ω ↦ (ω t).2
  let Θ : ℕ → (ℕ → ℝ × ℕ) → ℝ := fun t ω ↦ (ω t).1
  have hY : ∀ t, Measurable (Y t) := fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  have hΘ : ∀ t, Measurable (Θ t) := fun t ↦ measurable_fst.comp (measurable_pi_apply t)
  have hInitPair : (canonicalMeasure R).map (fun ω ↦ (Θ 0 ω, Y 0 ω)) = canonicalInitMeasure R :=
    map_eval_zero_canonicalMeasure R
  have hInit : HasLaw (Θ 0) (gammaMeasure R.β₀ R.β₀) (canonicalMeasure R) := by
    refine ⟨(hΘ 0).aemeasurable, ?_⟩
    have hcomp : Θ 0 = Prod.fst ∘ (fun ω : ℕ → ℝ × ℕ ↦ ω 0) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
      map_eval_zero_canonicalMeasure R, canonicalInitMeasure]
    let _ := isProbabilityMeasure_gammaMeasure R.β₀_pos R.β₀_pos
    change (gammaMeasure R.β₀ R.β₀ ⊗ₘ scaledPoissonKernel (R.lam 0)).fst = _
    exact Measure.fst_compProd _ _
  have hMeas : ∀ t,
      @HasCondDistrib (ℕ → ℝ × ℕ) (ℕ → ℝ × ℕ) ℕ _ (measurementSigma Y Θ R.observed t) _
        (Y t) id (poissonStateKernel R Y Θ t) (canonicalMeasure R) := by
    intro t
    cases t with
    | zero =>
      have hcd0 : HasCondDistrib (Y 0) (Θ 0) (scaledPoissonKernel (R.lam 0))
          (canonicalMeasure R) := by
        refine ⟨((hΘ 0).prodMk (hY 0)).aemeasurable, ?_⟩
        rw [hInitPair, canonicalInitMeasure, hInit.map_eq]
      have hm0 : measurementSigma Y Θ R.observed 0 ≤
          MeasurableSpace.comap (Θ 0) inferInstance := by
        refine sup_le bot_le ?_
        exact iSup₂_le fun s hs ↦ by rw [Nat.le_zero.mp hs]
      exact hasCondDistrib_id_of_comap (hY 0) (hΘ 0) hm0 hcd0 fun _ ↦ rfl
    | succ n =>
      have hStep := hasCondDistrib_step_canonicalMeasure R n
      have hcd : HasCondDistrib (Y (n + 1))
          (fun ω : ℕ → ℝ × ℕ ↦
            (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ × ℕ) n ω, Θ (n + 1) ω))
          ((scaledPoissonKernel (R.lam (n + 1))).prodMkLeft (Π _i : Finset.Iic n, ℝ × ℕ))
          (canonicalMeasure R) :=
        hStep.of_compProd
      exact hasCondDistrib_id_of_comap (hY (n + 1))
        ((Preorder.measurable_frestrictLe n).prodMk (hΘ (n + 1)))
        (measurementSigma_succ_le_comap_pair R.observed n) hcd fun _ ↦ rfl
  exact extendedHFProcess_of_stateSpaceTransition hY hΘ hMeas hInit
    (hasStateSpaceTransition_canonicalMeasure R)

/-- Constructive existence of a joint extended Harvey--Fernandes process and state-space
realization on $\mathbb{N} \to \mathbb{R} \times \mathbb{N}$ for every `ThinningRates`
specification `R`. -/
theorem exists_extendedHFProcess (R : ThinningRates) :
    ∃ (P : Measure (ℕ → ℝ × ℕ)) (hP : IsProbabilityMeasure P),
      @ExtendedHFProcess R (ℕ → ℝ × ℕ) _ P hP
        (fun t ω ↦ (ω t).2) (fun t ω ↦ (ω t).1) ∧
      HasStateSpaceTransition R P (fun t ω ↦ (ω t).2) (fun t ω ↦ (ω t).1) :=
  ⟨canonicalMeasure R, isProbabilityMeasure_canonicalMeasure R,
    extendedHFProcess_canonicalMeasure R, hasStateSpaceTransition_canonicalMeasure R⟩

end CanonicalRealization

/-! ### 5. Static shared random effect model -/

section StaticModel

/-- Under the static specialization $q_t^\ast = q_t^{\ast\ast} = 1$, the Beta thinning law
degenerates to the Dirac mass $\delta_1$. -/
theorem betaLaw_static_eq_dirac_one {R : ThinningRates}
    (hStat : ∀ t, R.qStar t = 1 ∧ R.qStarStar t = 1) (t : ℕ) (a : ℝ) :
    betaLaw (R.qStar t * a) ((1 - R.qStar t) * a) = Measure.dirac 1 := by
  rw [(hStat t).1, sub_self, zero_mul, betaLaw_zero_right]

/-- Under the static specialization $q_t^\ast = q_t^{\ast\ast} = 1$, the additive Gamma innovation
law degenerates to the Dirac mass $\delta_0$. -/
theorem gammaLaw_static_eq_dirac_zero {R : ThinningRates}
    (hStat : ∀ t, R.qStar t = 1 ∧ R.qStarStar t = 1) (t : ℕ) (r : ℝ) :
    gammaLaw ((R.qStarStar t - R.qStar t) * r) (R.qStarStar t * r) = Measure.dirac 0 := by
  rw [(hStat t).1, (hStat t).2, sub_self, zero_mul, gammaLaw_zero_left]

/-- Under the static specialization $q_t^\ast = q_t^{\ast\ast} = 1$, the state-space transition
kernel reduces pointwise to the deterministic Dirac mass $\delta_{\Theta_t(\omega)}$. -/
theorem stateTransitionKernel_static_eq_dirac {R : ThinningRates}
    (hStat : ∀ t, R.qStar t = 1 ∧ R.qStarStar t = 1) {Ω : Type*}
    (Y : ℕ → Ω → ℕ) (Θ : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    stateTransitionKernel R Y Θ t ω = Measure.dirac (Θ t ω) := by
  rw [stateTransitionKernel_apply, gammaBetaTransitionKernel_apply,
    betaLaw_static_eq_dirac_one hStat t (shapeFilt R Y t ω),
    gammaLaw_static_eq_dirac_zero hStat t (rateFilt R t),
    Measure.dirac_prod_dirac, Measure.map_dirac' (by fun_prop), (hStat t).2]
  simp

/-- Under the static shared random effect specialization $q_t^\ast = q_t^{\ast\ast} = 1$, every
process with the state-space transition kernel satisfies $\Theta_t = \Theta_0$ almost surely for
all $t \ge 0$. -/
theorem theta_ae_eq_theta_zero_of_static {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hT : HasStateSpaceTransition R P Y Θ)
    (hStat : ∀ t, R.qStar t = 1 ∧ R.qStarStar t = 1) :
    ∀ t, Θ t =ᵐ[P] Θ 0 := by
  intro t
  induction t with
  | zero => exact EventuallyEq.rfl
  | succ t ih =>
    have hstep : Θ (t + 1) =ᵐ[P] Θ t := by
      let S : Set (Ω × ℝ) := {p : Ω × ℝ | p.2 ≠ Θ t p.1}
      have hΘm : @Measurable Ω ℝ (jointSigma Y Θ R.observed t) inferInstance (Θ t) :=
        (measurable_theta_stateSigma Θ t).mono le_sup_right le_rfl
      have hS : @MeasurableSet (Ω × ℝ) ((jointSigma Y Θ R.observed t).prod inferInstance) S := by
        have hpair : @Measurable (Ω × ℝ) (ℝ × ℝ)
            ((jointSigma Y Θ R.observed t).prod inferInstance) _
            (fun p ↦ (p.2, Θ t p.1)) :=
          (@measurable_snd Ω ℝ (jointSigma Y Θ R.observed t) _).prodMk
            (hΘm.comp (@measurable_fst Ω ℝ (jointSigma Y Θ R.observed t) _))
        exact hpair (isClosed_diagonal.measurableSet.compl)
      have hcd := hT t
      have hmap := hcd.map_eq
      dsimp only [id] at hmap
      let _ : IsProbabilityMeasure (@Measure.map Ω Ω mΩ (jointSigma Y Θ R.observed t) id P) :=
        (@Measure.isProbabilityMeasure_map_iff Ω Ω mΩ (jointSigma Y Θ R.observed t) P id
          hcd.aemeasurable_fst).mpr inferInstance
      have hzero : P {ω | Θ (t + 1) ω ≠ Θ t ω} = 0 := by
        have hpre : {ω | Θ (t + 1) ω ≠ Θ t ω} = (fun ω ↦ (ω, Θ (t + 1) ω)) ⁻¹' S := rfl
        rw [hpre, ← @Measure.map_apply_of_aemeasurable Ω (Ω × ℝ) mΩ
              ((jointSigma Y Θ R.observed t).prod inferInstance)
              P (fun ω ↦ (ω, Θ (t + 1) ω)) hcd.aemeasurable S hS,
          hmap, @Measure.compProd_apply Ω ℝ (jointSigma Y Θ R.observed t) _
            (@Measure.map Ω Ω mΩ (jointSigma Y Θ R.observed t) id P)
            (stateTransitionKernel R Y Θ t) _ _ S hS]
        have hzero_k : ∀ ω, stateTransitionKernel R Y Θ t ω (Prod.mk ω ⁻¹' S) = 0 := fun ω ↦ by
          have hsing : Prod.mk ω ⁻¹' S = ({Θ t ω} : Set ℝ)ᶜ := by ext x; simp [S]
          rw [stateTransitionKernel_static_eq_dirac hStat Y Θ t ω, hsing,
            Measure.dirac_apply' _ (MeasurableSet.singleton (Θ t ω)).compl]
          simp
        simp_rw [hzero_k]
        simp
      exact ae_iff.mpr hzero
    exact hstep.trans ih

end StaticModel

/-! ### 6. Harvey--Fernandes martingale and filtration clarification -/

section HFMartingale

/-- Under the Harvey--Fernandes parameter restriction $q_t^\ast = q_t^{\ast\ast}$ for all $t$,
the latent risk process $(\Theta_t)$ is a martingale with respect to the joint filtration
$\mathcal{G}_t = \mathcal{F}_t \vee \sigma(\Theta_{0:t})$. -/
theorem martingale_theta_joint {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hM : ExtendedHFProcess R P Y Θ) (hT : HasStateSpaceTransition R P Y Θ)
    (hHF : ∀ t, R.qStar t = R.qStarStar t) :
    Martingale Θ (jointFiltration Y hM.measurable_Y Θ hM.measurable_Θ R.observed) P := by
  refine martingale_nat
    (fun t ↦ ((measurable_theta_stateSigma Θ t).mono
      (le_sup_right : stateSigma Θ t ≤ jointSigma Y Θ R.observed t) le_rfl).stronglyMeasurable)
    (fun t ↦ hM.integrable_theta t) fun t ↦ ?_
  filter_upwards [condExp_theta_succ_joint hM hT t] with ω hω
  rw [jointFiltration_apply, hω, hHF t, div_self (R.qStarStar_pos t).ne']
  ring

/-- Under the Harvey--Fernandes parameter restriction $q_t^\ast = q_t^{\ast\ast}$ for all $t$,
the filtered mean process $(\alpha_{t+1} / \beta_{t+1})$ is a martingale with respect to the
observation filtration $\mathcal{F}_t$. -/
theorem martingale_shapeFilt_div_rateFilt {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hM : ExtendedHFProcess R P Y Θ) (hHF : ∀ t, R.qStar t = R.qStarStar t) :
    Martingale (fun t ω ↦ shapeFilt R Y t ω / rateFilt R t)
      (obsFiltration Y hM.measurable_Y R.observed) P := by
  refine martingale_nat
    (fun t ↦ ((measurable_shapeFilt R Y t).div_const (rateFilt R t)).stronglyMeasurable)
    (fun t ↦ (hM.integrable_shapeFilt t).div_const (rateFilt R t)) fun t ↦ ?_
  have hstep := condExp_congr_ae (m := obsSigma Y R.observed t) (hM.condExp_theta_filt (t + 1)).symm
  have htower := condExp_condExp_of_le (μ := P)
    (obsSigma_mono Y R.observed (Nat.le_succ t))
    (obsSigma_le hM.measurable_Y R.observed (t + 1)) (f := Θ (t + 1))
  filter_upwards [hstep, htower, hM.condExp_theta_pred t] with ω h1 h2 h3
  rw [obsFiltration_apply, h1, h2, h3, shapePred_div_ratePred_succ, hHF t,
    div_self (R.qStarStar_pos t).ne']
  ring

/-- Because the filtering conditional distribution $\Theta_t \mid \mathcal{F}_t \sim
\mathrm{Gamma}(\alpha_{t+1}, \beta_{t+1})$ vanishes on singletons, $\Theta_t$ cannot agree
almost surely with any $\mathcal{F}_t$-strongly measurable real-valued function $g$. -/
theorem theta_not_ae_eq_obsMeasurable {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hM : ExtendedHFProcess R P Y Θ) (t : ℕ) {g : Ω → ℝ}
    (hg : StronglyMeasurable[obsSigma Y R.observed t] g) :
    ¬ (Θ t =ᵐ[P] g) := by
  intro hae
  have hm : obsSigma Y R.observed t ≤ mΩ := obsSigma_le hM.measurable_Y R.observed t
  let D : Set (Ω × ℝ) := {p : Ω × ℝ | p.2 = g p.1}
  have hD : @MeasurableSet (Ω × ℝ) ((obsSigma Y R.observed t).prod inferInstance) D := by
    have hpair : @Measurable (Ω × ℝ) (ℝ × ℝ) ((obsSigma Y R.observed t).prod inferInstance) _
        (fun p ↦ (p.2, g p.1)) :=
      (@measurable_snd Ω ℝ (obsSigma Y R.observed t) _).prodMk
        (hg.measurable.comp (@measurable_fst Ω ℝ (obsSigma Y R.observed t) _))
    exact hpair isClosed_diagonal.measurableSet
  have hpre : {ω | Θ t ω = g ω} = (fun ω ↦ (ω, Θ t ω)) ⁻¹' D := rfl
  have hEqOne : P {ω | Θ t ω = g ω} = 1 := by
    have hcompl : P {ω | Θ t ω = g ω}ᶜ = 0 := by
      simpa only [Set.compl_ofPred] using ae_iff.mp hae
    have hmeas_eq : MeasurableSet {ω | Θ t ω = g ω} :=
      ((hM.measurable_Θ t).prodMk (hg.measurable.mono hm le_rfl)) isClosed_diagonal.measurableSet
    have hadd := measure_add_measure_compl hmeas_eq (μ := P)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  have hEqZero : P {ω | Θ t ω = g ω} = 0 := by
    have hprod : @Measurable Ω (Ω × ℝ) mΩ ((obsSigma Y R.observed t).prod inferInstance)
        (fun ω ↦ (ω, Θ t ω)) :=
      (measurable_id'' hm).prodMk (hM.measurable_Θ t)
    have hmap := (hM.condDistrib_Θ_filt t).map_eq
    dsimp only [id] at hmap
    rw [← trim_eq_map hm] at hmap
    let _ : IsProbabilityMeasure (P.trim hm) :=
      ⟨by rw [trim_measurableSet_eq hm MeasurableSet.univ, measure_univ]⟩
    rw [hpre, ← @Measure.map_apply Ω (Ω × ℝ) mΩ ((obsSigma Y R.observed t).prod inferInstance) P
          (fun ω ↦ (ω, Θ t ω)) hprod D hD,
      hmap, @Measure.compProd_apply Ω ℝ (obsSigma Y R.observed t) _ (P.trim hm)
        (filteringKernel R Y t) _ _ D hD]
    have hzero_k : ∀ ω, filteringKernel R Y t ω (Prod.mk ω ⁻¹' D) = 0 := fun ω ↦ by
      rw [filteringKernel_apply]
      have hsing : Prod.mk ω ⁻¹' D = {g ω} := by ext x; simp [D]
      rw [hsing]
      exact measure_singleton (g ω)
    simp_rw [hzero_k]
    simp
  exact one_ne_zero (hEqOne.symm.trans hEqZero)

/-- Under the Harvey--Fernandes restriction $q_t^\ast = q_t^{\ast\ast}$, for every extended HF
process and every $t \ge 0$, the observation-filtered conditional expectation
$P[\Theta_{t+1} \mid \mathcal{F}_t]$ equals $\alpha_{t+1}/\beta_{t+1}$ a.s. and is never almost
surely equal to $\Theta_t$. -/
theorem errata_hf_not_obs_martingale {R : ThinningRates} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hM : ExtendedHFProcess R P Y Θ) (hHF : ∀ t, R.qStar t = R.qStarStar t) (t : ℕ) :
    ¬ (P[Θ (t + 1) | obsSigma Y R.observed t] =ᵐ[P] Θ t) := by
  intro hEq
  have hFiltMean : P[Θ (t + 1) | obsSigma Y R.observed t] =ᵐ[P]
      fun ω ↦ shapeFilt R Y t ω / rateFilt R t := by
    filter_upwards [hM.condExp_theta_pred t] with ω hω
    rw [hω, shapePred_div_ratePred_succ, hHF t, div_self (R.qStarStar_pos t).ne']
    ring
  exact theta_not_ae_eq_obsMeasurable hM t
    (((measurable_shapeFilt R Y t).div_const (rateFilt R t)).stronglyMeasurable)
    (hEq.symm.trans hFiltMean)

/-- Under the Harvey--Fernandes restriction $q_t^\ast = q_t^{\ast\ast}$, the latent process
$(\Theta_t)$ is never a martingale with respect to the observation filtration $\mathcal{F}_t$. -/
theorem errata_hf_not_obs_martingale_process {R : ThinningRates} {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℕ} {Θ : ℕ → Ω → ℝ}
    (hM : ExtendedHFProcess R P Y Θ) (hHF : ∀ t, R.qStar t = R.qStarStar t) :
    ¬ Martingale Θ (obsFiltration Y hM.measurable_Y R.observed) P := by
  intro hMart
  exact errata_hf_not_obs_martingale hM hHF 0 (hMart.condExp_ae_eq (Nat.le_succ 0))

/-- Concrete Harvey--Fernandes parameter specification with $\beta_0 = 3$, $\lambda_t = 1$, and
$q_t^\ast = q_t^{\ast\ast} = 4/5$ for all $t \ge 0$. -/
def hfWitnessRates : ThinningRates where
  β₀ := 3
  β₀_pos := by norm_num
  lam := fun _ ↦ 1
  lam_pos := fun _ ↦ by norm_num
  qStar := fun _ ↦ 4 / 5
  qStarStar := fun _ ↦ 4 / 5
  qStar_nonneg := fun _ ↦ by norm_num
  qStar_le_qStarStar := fun _ ↦ le_rfl
  qStarStar_le_one := fun _ ↦ by norm_num
  qStarStar_pos := fun _ ↦ by norm_num
  observed := fun _ ↦ true

/-- Concrete counterexample on the canonical path-space realization with $\beta_0 = 3$,
$\lambda_t = 1$, and $q_t^\ast = q_t^{\ast\ast} = 4/5$: $(\Theta_t)$ is a genuine extended HF
process and joint-filtration martingale, yet $P[\Theta_{t+1} \mid \mathcal{F}_t] \neq \Theta_t$
a.s. for every $t \ge 0$ and $(\Theta_t)$ is not an observation-filtration martingale. -/
theorem errata_hf_not_obs_martingale_witness (t : ℕ) :
    let P := canonicalMeasure hfWitnessRates
    let Y : ℕ → (ℕ → ℝ × ℕ) → ℕ := fun s ω ↦ (ω s).2
    let Θ : ℕ → (ℕ → ℝ × ℕ) → ℝ := fun s ω ↦ (ω s).1
    ExtendedHFProcess hfWitnessRates P Y Θ ∧
      HasStateSpaceTransition hfWitnessRates P Y Θ ∧
      Martingale Θ
        (jointFiltration Y (extendedHFProcess_canonicalMeasure hfWitnessRates).measurable_Y
          Θ (extendedHFProcess_canonicalMeasure hfWitnessRates).measurable_Θ
          hfWitnessRates.observed) P ∧
      ¬ (P[Θ (t + 1) | obsSigma Y hfWitnessRates.observed t] =ᵐ[P] Θ t) ∧
      ¬ Martingale Θ
        (obsFiltration Y (extendedHFProcess_canonicalMeasure hfWitnessRates).measurable_Y
          hfWitnessRates.observed) P := by
  have hM := extendedHFProcess_canonicalMeasure hfWitnessRates
  have hT := hasStateSpaceTransition_canonicalMeasure hfWitnessRates
  have hHF : ∀ s, hfWitnessRates.qStar s = hfWitnessRates.qStarStar s := fun _ ↦ rfl
  exact ⟨hM, hT, martingale_theta_joint hM hT hHF,
    errata_hf_not_obs_martingale hM hHF t,
    errata_hf_not_obs_martingale_process hM hHF⟩

end HFMartingale

end Papers.arxiv_2308_16058
