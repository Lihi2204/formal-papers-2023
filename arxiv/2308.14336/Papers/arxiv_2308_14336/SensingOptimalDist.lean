module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yifeng Xiong, Fan Liu, and Marco Lops, "Generalized Deterministic-Random Tradeoff in Integrated
Sensing and Communications: The Sensing-Optimal Operating Point", arXiv:2308.14336 (v1),
https://arxiv.org/abs/2308.14336. Original paper copyright (c) 2023 Yifeng Xiong, Fan Liu, and
Marco Lops, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Papers.arxiv_2308_14336.GeneralTradeoff
public import Papers.arxiv_2308_14336.SupportingTangents

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Sensing-Optimal Waveform Distributions and Disintegration (`arXiv:2308.14336v1`)

This module formalizes Proposition 1 (Section 2, Eqs. (7)--(13), lines 119--178, and
Appendix A, lines 415--536) and the two-point tangent specialization ($|\mathcal{S}[\tilde{g}, C]|
= 2$, Eq. (16), lines 213--226) of Yifeng Xiong, Fan Liu, and Marco Lops, *Generalized
Deterministic-Random Tradeoff in Integrated Sensing and Communications: The Sensing-Optimal
Operating Point* (`arXiv:2308.14336v1`):

1. **Conditional Input Kernel and Eqs. (7)--(8) Disintegration**: regular conditional input kernel
   `condInputKernel c μ` via `MeasureTheory.Measure.condKernel`, disintegration reconstruction
   `condInputKernel_comp_map`, forward slice concentration `ae_condInputKernel_mem_optSliceSet`,
   and compact-continuous synthesis `ae_mem_optSliceSet_bind_of_ae`.
2. **Proposition 1 Sufficiency, Converse, and Two-Point Specialization**: slice-optimal sufficiency
   for Case 1 ($C \in \widetilde{\mathcal{G}}$) and Case 2 ($C \ge \max \widetilde{\mathcal{G}}$),
   supporting-tangent sufficiency and converse for Case 3, and explicit two-point mixture measures
   `twoPointMixtureMeasure` with weights `twoPointWeight₁`, `twoPointWeight₂`.
3. **Certificate-Free Compact + Slater Existence & Necessity**: under `IsCompact S`, `S.Nonempty`,
   `ContinuousOn e S`, `ContinuousOn c S`, and Slater regularity `∃ x ∈ S, c x < C`, constructs
   the maximum scalarized cost $\xi_{\max} = \max \widetilde{\mathcal{G}}$, dual tangent
   coefficients $(\lambda, \mu)$, at-most-2-point optimal mixture $\mu^*$, and universal necessity
   across all three regimes of Proposition 1 without caller-supplied dual certificates.

## Main declarations

* `Papers.«arxiv-2308.14336».condInputKernel`
* `Papers.«arxiv-2308.14336».condInputKernel_comp_map`
* `Papers.«arxiv-2308.14336».ae_condInputKernel_mem_optSliceSet`
* `Papers.«arxiv-2308.14336».measurable_paretoFrontFn_of_isCompact`
* `Papers.«arxiv-2308.14336».ae_mem_optSliceSet_bind_of_ae`
* `Papers.«arxiv-2308.14336».isSensingOptimalDist_of_mem_scalarizedDomain`
* `Papers.«arxiv-2308.14336».isSensingOptimalDist_of_ge_max_scalarizedDomain`
* `Papers.«arxiv-2308.14336».isSensingOptimalDist_of_tangent_support`
* `Papers.«arxiv-2308.14336».ae_mem_tangentContactSet_of_isSensingOptimalDist`
* `Papers.«arxiv-2308.14336».ae_mem_optSliceSet_of_isSensingOptimalDist_of_contact_singleton`
* `Papers.«arxiv-2308.14336».ae_mem_optSliceSet_of_isSensingOptimalDist_of_ge_max`
* `Papers.«arxiv-2308.14336».twoPointWeight₁`, `Papers.«arxiv-2308.14336».twoPointWeight₁_def`,
  `Papers.«arxiv-2308.14336».twoPointWeight₂`, `Papers.«arxiv-2308.14336».twoPointWeight₂_def`
* `Papers.«arxiv-2308.14336».unique_two_point_prob_weights`
* `Papers.«arxiv-2308.14336».twoPointMixtureMeasure`
* `Papers.«arxiv-2308.14336».isSensingOptimalDist_twoPoint_mixture`
* `Papers.«arxiv-2308.14336».exists_isGreatest_scalarizedDomain_of_isCompact`
* `Papers.«arxiv-2308.14336».exists_dual_line_and_isSensingOptimalDist_of_isCompact`
* `Papers.«arxiv-2308.14336».proposition_1_of_isCompact`
* `Papers.«arxiv-2308.14336».proposition_1_disintegration_of_isCompact`

## Source correspondence

* Conditional disintegration (Eqs. (7)--(8), lines 120--131):
  `condInputKernel`, `condInputKernel_comp_map`, `ae_condInputKernel_mem_optSliceSet`,
  `ae_mem_optSliceSet_bind_of_ae`, `proposition_1_disintegration_of_isCompact`
* Proposition 1 (Eqs. (9)--(11d), Appendix A lines 471--536):
  `isSensingOptimalDist_of_mem_scalarizedDomain`,
  `isSensingOptimalDist_of_ge_max_scalarizedDomain`, `isSensingOptimalDist_of_tangent_support`,
  `ae_mem_tangentContactSet_of_isSensingOptimalDist`,
  `ae_mem_optSliceSet_of_isSensingOptimalDist_of_contact_singleton`,
  `ae_mem_optSliceSet_of_isSensingOptimalDist_of_ge_max`,
  `exists_dual_line_and_isSensingOptimalDist_of_isCompact`, `proposition_1_of_isCompact`
* Two-point tangent specialization (Eq. (16), lines 213--220): `twoPointWeight₁`, `twoPointWeight₂`,
  `unique_two_point_prob_weights`, `twoPointMixtureMeasure`,
  `isSensingOptimalDist_twoPoint_mixture`

## Formalization notes

In Proposition 1 sufficiency/necessity on non-compact domains, domain `S : Set X` is carried
explicitly rather than via clamped extensions; on compact domains, existence and duality are derived
directly from Slater regularity. See `Papers/arxiv-2308.14336/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_14336

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Regular Conditional Input Kernel and Eqs. (7)--(8) Disintegration -/

section ConditionalInputDisintegration

section KernelDefs

variable {X : Type*} [MeasurableSpace X]

/-- The regular conditional input distribution
$p_{\mathbf{X} \mid c(\mathbf{X})}(\mathbf{X} \mid c(\mathbf{X}) = \xi)$ obtained by
disintegrating the joint law of $(c(\mathbf{X}), \mathbf{X})$ under $\mu$ along its cost
marginal $\mu \circ c^{-1}$ (Eqs. (7)--(8)). -/
noncomputable def condInputKernel [StandardBorelSpace X] [Nonempty X] (c : X → ℝ)
    (μ : Measure X) [IsFiniteMeasure (μ.map fun x ↦ (c x, x))] : Kernel ℝ X :=
  (μ.map fun x ↦ (c x, x)).condKernel

theorem condInputKernel_def [StandardBorelSpace X] [Nonempty X] (c : X → ℝ) (μ : Measure X)
    [IsFiniteMeasure (μ.map fun x ↦ (c x, x))] :
    condInputKernel c μ = (μ.map fun x ↦ (c x, x)).condKernel := by
  rfl

noncomputable instance instIsMarkovKernelCondInputKernel [StandardBorelSpace X] [Nonempty X]
    (c : X → ℝ) (μ : Measure X) [IsFiniteMeasure (μ.map fun x ↦ (c x, x))] :
    IsMarkovKernel (condInputKernel c μ) := by
  rw [condInputKernel_def]
  infer_instance

/-- **Disintegration reconstruction (Eq. (7), line 122)**:
$p_{\mathbf{X}} = \int p_{\mathbf{X} \mid c(\mathbf{X})}(\cdot \mid \xi)\,
\mathrm{d} p_{c(\mathbf{X})}(\xi)$, i.e. `condInputKernel c μ ∘ₘ μ.map c = μ`. -/
theorem condInputKernel_comp_map [StandardBorelSpace X] [Nonempty X] {c : X → ℝ}
    (hc : Measurable c) (μ : Measure X) [IsProbabilityMeasure μ] :
    condInputKernel c μ ∘ₘ (μ.map c) = μ := by
  let ρ : Measure (ℝ × X) := μ.map fun x ↦ (c x, x)
  have hρ_meas : Measurable fun x : X ↦ (c x, x) := hc.prodMk measurable_id
  have hfst : ρ.fst = μ.map c := by
    change (μ.map fun x ↦ (c x, x)).map Prod.fst = μ.map c
    rw [Measure.map_map measurable_fst hρ_meas]
    rfl
  have hsnd : ρ.snd = μ := by
    change (μ.map fun x ↦ (c x, x)).map Prod.snd = μ
    rw [Measure.map_map measurable_snd hρ_meas]
    exact Measure.map_id
  rw [← hfst, ← Measure.snd_compProd, condInputKernel_def, ρ.disintegrate ρ.condKernel, hsnd]

/-- **Forward slice support disintegration (Eq. (8), lines 125--130)**: whenever $\mu$-almost
every $x$ belongs to $\mathcal{S}_{\mathrm{opt}}(c(x))$, for $(\mu \circ c^{-1})$-almost every
cost $\xi$, the conditional fiber `condInputKernel c μ ξ` is supported almost everywhere on
$\mathcal{S}_{\mathrm{opt}}(\xi)$. -/
theorem ae_condInputKernel_mem_optSliceSet [StandardBorelSpace X] [Nonempty X]
    {S : Set X} {e c : X → ℝ} (hc : Measurable c) {μ : Measure X} [IsProbabilityMeasure μ]
    (hsupp : ∀ᵐ x ∂μ, x ∈ optSliceSet S e c (c x)) :
    ∀ᵐ ξ ∂(μ.map c), ∀ᵐ x ∂(condInputKernel c μ ξ), x ∈ optSliceSet S e c ξ := by
  let A : Set X := {x : X | x ∈ optSliceSet S e c (c x)}
  have hnull : μ Aᶜ = 0 := ae_iff.mp hsupp
  obtain ⟨N, hAN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  let M : Set X := Nᶜ
  have hM_meas : MeasurableSet M := hN_meas.compl
  have hMA : M ⊆ A := Set.compl_subset_comm.mp hAN
  have hM_ae : ∀ᵐ x ∂μ, x ∈ M := by
    rw [ae_iff]
    change μ Mᶜ = 0
    rwa [compl_compl N]
  let p : ℝ × X → Prop := fun q ↦ q.2 ∈ M ∧ q.1 - c q.2 = 0
  have hp_meas : MeasurableSet {q : ℝ × X | p q} :=
    (hM_meas.preimage measurable_snd).inter
      ((measurableSet_singleton 0).preimage (measurable_fst.sub (hc.comp measurable_snd)))
  let ρ : Measure (ℝ × X) := μ.map fun x ↦ (c x, x)
  have hρ_meas : Measurable fun x : X ↦ (c x, x) := hc.prodMk measurable_id
  have hfst : ρ.fst = μ.map c := by
    change (μ.map fun x ↦ (c x, x)).map Prod.fst = μ.map c
    rw [Measure.map_map measurable_fst hρ_meas]
    rfl
  have hρ_ae : ∀ᵐ q ∂ρ, p q := by
    rw [ae_map_iff hρ_meas.aemeasurable hp_meas]
    filter_upwards [hM_ae] with x hx
    exact ⟨hx, sub_self (c x)⟩
  have hdis : (μ.map c) ⊗ₘ condInputKernel c μ = ρ := by
    rw [← hfst, condInputKernel_def]
    exact ρ.disintegrate ρ.condKernel
  rw [← hdis, Measure.ae_compProd_iff hp_meas] at hρ_ae
  filter_upwards [hρ_ae] with ξ hξ
  filter_upwards [hξ] with x ⟨hxM, hsub⟩
  have hcx : c x = ξ := (sub_eq_zero.mp hsub).symm
  exact hcx ▸ hMA hxM

end KernelDefs

section CompactSliceMeasurability

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma paretoFrontFn_isGreatest_or_eq_zero {S : Set X} {e c : X → ℝ}
    (hS : IsCompact S) (he : ContinuousOn e S) (hc : ContinuousOn c S) :
    (∀ ξ ∈ c '' S, paretoFrontFn S e c ξ ∈ e '' {x ∈ S | c x = ξ} ∧
      ∀ y ∈ e '' {x ∈ S | c x = ξ}, paretoFrontFn S e c ξ ≤ y) ∧
    (∀ ξ ∉ c '' S, paretoFrontFn S e c ξ = 0) := by
  let K : Set (ℝ × ℝ) := (fun x ↦ (c x, e x)) '' S
  have hK_comp : IsCompact K := hS.image_of_continuousOn (hc.prodMk he)
  refine ⟨fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have hfib_eq : e '' {x ∈ S | c x = ξ} = Prod.snd '' (K ∩ Prod.fst ⁻¹' {ξ}) := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, K]
      constructor
      · rintro ⟨x, ⟨hxS, hcx⟩, rfl⟩
        exact ⟨(c x, e x), ⟨⟨x, hxS, rfl⟩, hcx⟩, rfl⟩
      · rintro ⟨_, ⟨⟨x, hxS, rfl⟩, hcx⟩, rfl⟩
        exact ⟨x, ⟨hxS, hcx⟩, rfl⟩
    have hfib_comp : IsCompact (e '' {x ∈ S | c x = ξ}) := by
      rw [hfib_eq]
      exact (hK_comp.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
    have hfib_ne : (e '' {x ∈ S | c x = ξ}).Nonempty := by
      rcases hξ with ⟨x, hxS, hcx⟩
      exact ⟨e x, x, ⟨hxS, hcx⟩, rfl⟩
    rw [paretoFrontFn_def]
    exact ⟨hfib_comp.sInf_mem hfib_ne, fun y hy ↦ csInf_le hfib_comp.bddBelow hy⟩
  · have h_empty : {x ∈ S | c x = ξ} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxS hcx
      exact hξ ⟨x, hxS, hcx⟩
    rw [paretoFrontFn_def, h_empty, Set.image_empty, Real.sInf_empty]

omit [MeasurableSpace X] [BorelSpace X] in
/-- When $S$ is compact and $e, c$ are continuous on $S$, the Pareto front function
$\tilde{g} = \mathrm{paretoFrontFn}\, S\, e\, c$ is Borel measurable. -/
theorem measurable_paretoFrontFn_of_isCompact {S : Set X} {e c : X → ℝ}
    (hS : IsCompact S) (he : ContinuousOn e S) (hc : ContinuousOn c S) :
    Measurable (paretoFrontFn S e c) := by
  refine measurable_of_Iic fun t ↦ ?_
  let D₀ : Set ℝ := c '' S
  let K : Set (ℝ × ℝ) := (fun x ↦ (c x, e x)) '' S
  have hD₀_comp : IsCompact D₀ := hS.image_of_continuousOn hc
  have hK_comp : IsCompact K := hS.image_of_continuousOn (hc.prodMk he)
  have hD₀_meas : MeasurableSet D₀ := hD₀_comp.isClosed.measurableSet
  obtain ⟨hmem_fib, hzero_out⟩ := paretoFrontFn_isGreatest_or_eq_zero hS he hc
  have hsub_eq : {ξ ∈ D₀ | paretoFrontFn S e c ξ ≤ t} =
      Prod.fst '' (K ∩ (Set.univ ×ˢ Set.Iic t)) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      true_and, Set.mem_Iic, K]
    constructor
    · rintro ⟨hξD₀, hle⟩
      rcases (hmem_fib ξ hξD₀).1 with ⟨x, ⟨hxS, hcx⟩, hex⟩
      exact ⟨(c x, e x), ⟨⟨x, hxS, rfl⟩, hex.symm ▸ hle⟩, hcx⟩
    · rintro ⟨_, ⟨⟨x, hxS, rfl⟩, hle⟩, rfl⟩
      have hxD₀ : c x ∈ D₀ := ⟨x, hxS, rfl⟩
      exact ⟨hxD₀, ((hmem_fib (c x) hxD₀).2 (e x) ⟨x, ⟨hxS, rfl⟩, rfl⟩).trans hle⟩
  have hsub_comp : IsCompact {ξ ∈ D₀ | paretoFrontFn S e c ξ ≤ t} := by
    rw [hsub_eq]
    exact (hK_comp.inter_right (isClosed_univ.prod isClosed_Iic)).image continuous_fst
  have hpre_eq : paretoFrontFn S e c ⁻¹' Set.Iic t =
      {ξ ∈ D₀ | paretoFrontFn S e c ξ ≤ t} ∪ (if 0 ≤ t then D₀ᶜ else ∅) := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hξ : ξ ∈ D₀
    · by_cases ht : 0 ≤ t <;> simp [hξ, ht]
    · by_cases ht : 0 ≤ t <;> simp [hξ, ht, hzero_out ξ hξ]
  rw [hpre_eq]
  refine hsub_comp.isClosed.measurableSet.union ?_
  split_ifs
  · exact hD₀_meas.compl
  · exact MeasurableSet.empty

omit [BorelSpace X] in
/-- **Backward slice synthesis (Eqs. (7)--(8), lines 120--131)**: under compact continuity on a
measurable set $S$, any probability cost distribution $\nu_c$ on $\mathbb{R}$ and Markov kernel
$\eta \colon \mathbb{R} \leadsto X$ whose fibers $\eta(\xi)$ are $\nu_c$-almost surely supported
on $\mathcal{S}_{\mathrm{opt}}(\xi)$ combine to $\mu = \eta \circ_m \nu_c$ satisfying
$\mu \circ c^{-1} = \nu_c$ and $\forall^{\text{a.e.}} x \sim \mu,\, x \in
\mathcal{S}_{\mathrm{opt}}(c(x))$. -/
theorem ae_mem_optSliceSet_bind_of_ae {S : Set X} {e c : X → ℝ}
    (hS : IsCompact S) (he : ContinuousOn e S) (hc : ContinuousOn c S)
    (hS_meas : MeasurableSet S) (he_meas : Measurable e) (hc_meas : Measurable c)
    {ν_c : Measure ℝ} [IsProbabilityMeasure ν_c] (η : Kernel ℝ X) [IsMarkovKernel η]
    (hfib : ∀ᵐ ξ ∂ν_c, ∀ᵐ x ∂(η ξ), x ∈ optSliceSet S e c ξ) :
    let μ : Measure X := η ∘ₘ ν_c
    IsProbabilityMeasure μ ∧ μ.map c = ν_c ∧ ∀ᵐ x ∂μ, x ∈ optSliceSet S e c (c x) := by
  intro μ
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hmap : μ.map c = ν_c := by
    ext s hs
    rw [Measure.map_apply hc_meas hs]
    change (ν_c.bind η) (c ⁻¹' s) = ν_c s
    rw [Measure.bind_apply (hs.preimage hc_meas) η.aemeasurable]
    have hae : (fun ξ ↦ η ξ (c ⁻¹' s)) =ᵐ[ν_c] fun ξ ↦ s.indicator (1 : ℝ → ℝ≥0∞) ξ := by
      filter_upwards [hfib] with ξ hξ
      by_cases hξs : ξ ∈ s
      · rw [Set.indicator_of_mem hξs, Pi.one_apply]
        have hae1 : ∀ᵐ x ∂(η ξ), x ∈ c ⁻¹' s := by
          filter_upwards [hξ] with x hx
          change c x ∈ s
          rw [((mem_optSliceSet_iff S e c ξ x).mp hx).2.1]
          exact hξs
        have hc0 : η ξ (c ⁻¹' s)ᶜ = 0 := ae_iff.mp hae1
        have huniv := measure_add_measure_compl (μ := η ξ) (hs.preimage hc_meas)
        rwa [hc0, add_zero, measure_univ] at huniv
      · rw [Set.indicator_of_notMem hξs]
        have hae0 : ∀ᵐ x ∂(η ξ), x ∉ c ⁻¹' s := by
          filter_upwards [hξ] with x hx
          change c x ∉ s
          rw [((mem_optSliceSet_iff S e c ξ x).mp hx).2.1]
          exact hξs
        rw [ae_iff] at hae0
        convert hae0 using 2
        ext x
        simp
    rw [lintegral_congr_ae hae, lintegral_indicator hs]
    exact setLIntegral_one s
  have hg_meas : Measurable (paretoFrontFn S e c) :=
    measurable_paretoFrontFn_of_isCompact hS he hc
  obtain ⟨hmem_fib, _⟩ := paretoFrontFn_isGreatest_or_eq_zero hS he hc
  let A : Set X := {x ∈ S | e x ≤ paretoFrontFn S e c (c x)}
  have hA_eq : A = {x : X | x ∈ optSliceSet S e c (c x)} := by
    ext x
    simp only [A, Set.mem_ofPred_eq, mem_optSliceSet_iff]
    constructor
    · rintro ⟨hxS, hle⟩
      refine ⟨hxS, trivial, fun x' hx'S hx'c ↦ ?_⟩
      have hpf : paretoFrontFn S e c (c x) ≤ e x' :=
        (hmem_fib (c x) ⟨x, hxS, rfl⟩).2 (e x') ⟨x', ⟨hx'S, hx'c⟩, rfl⟩
      exact hle.trans hpf
    · rintro ⟨hxS, _, hmin⟩
      refine ⟨hxS, ?_⟩
      rcases (hmem_fib (c x) ⟨x, hxS, rfl⟩).1 with ⟨x', ⟨hx'S, hx'c⟩, hex'⟩
      exact hex' ▸ hmin x' hx'S hx'c
  have hA_meas : MeasurableSet A :=
    hS_meas.inter (measurableSet_le he_meas (hg_meas.comp hc_meas))
  have hsupp : ∀ᵐ x ∂μ, x ∈ optSliceSet S e c (c x) := by
    have hnull : μ Aᶜ = 0 := by
      change (ν_c.bind η) Aᶜ = 0
      rw [Measure.bind_apply hA_meas.compl η.aemeasurable]
      have hae0 : (fun ξ ↦ η ξ Aᶜ) =ᵐ[ν_c] 0 := by
        filter_upwards [hfib] with ξ hξ
        have hA_ae : ∀ᵐ x ∂(η ξ), x ∈ A := by
          filter_upwards [hξ] with x hx
          rw [hA_eq, Set.mem_ofPred_eq]
          exact ((mem_optSliceSet_iff S e c ξ x).mp hx).2.1 ▸ hx
        change (η ξ) Aᶜ = 0
        exact ae_iff.mp hA_ae
      rw [lintegral_congr_ae hae0]
      simp
    have hA_ae : ∀ᵐ x ∂μ, x ∈ A := ae_iff.mpr hnull
    filter_upwards [hA_ae] with x hx
    rwa [hA_eq] at hx
  exact ⟨hμ_prob, hmap, hsupp⟩

end CompactSliceMeasurability

end ConditionalInputDisintegration

/-! ### 2. Proposition 1 Sufficiency and Converse -/

section Proposition1

variable {X : Type*} [MeasurableSpace X]

private lemma neg_affine_le_expectedSensingMetric
    {S : Set X} {e c : X → ℝ} {C lam mu : ℝ} (hmu : 0 ≤ mu)
    (hupper : ∀ x ∈ S, -e x ≤ lam + mu * c x) {μ' : Measure X}
    (hμ' : IsSensingCostFeasible S e c C μ') :
    -(lam + mu * C) ≤ expectedSensingMetric e μ' := by
  obtain ⟨hprob', hS', he', hc', hcost'⟩ := (isSensingCostFeasible_iff S e c C μ').mp hμ'
  have hae_pt : (fun x : X ↦ -lam - mu * c x) ≤ᵐ[μ'] e := by
    filter_upwards [hS'] with x hxS
    linarith [hupper x hxS]
  have hint_lhs : Integrable (fun x : X ↦ -lam - mu * c x) μ' :=
    (integrable_const (-lam)).sub (hc'.const_mul mu)
  have hint_le : (∫ x, (-lam - mu * c x) ∂μ') ≤ expectedSensingMetric e μ' := by
    rw [expectedSensingMetric_def]
    exact integral_mono_ae hint_lhs he' hae_pt
  have hint_eval :
      (∫ x, (-lam - mu * c x) ∂μ') = -lam - mu * expectedResourceCost c μ' := by
    change (∫ x, (-lam - (fun x' ↦ mu * c x') x) ∂μ') = -lam - mu * expectedResourceCost c μ'
    rw [integral_sub (integrable_const (-lam)) (hc'.const_mul mu), integral_const,
      probReal_univ, one_smul, integral_const_mul, expectedResourceCost_def]
  have hmul : mu * expectedResourceCost c μ' ≤ mu * C :=
    mul_le_mul_of_nonneg_left hcost' hmu
  linarith

/-- If a probability measure $\mu$ on $X$ is supported $\mu$-almost everywhere on the optimal slice
set $\mathcal{S}_{\mathrm{opt}}(S, e, c, \xi)$, then its expected resource cost equals $\xi$. -/
theorem expectedResourceCost_eq_of_ae_mem_optSliceSet {S : Set X} {e c : X → ℝ} {ξ : ℝ}
    {μ : Measure X} (hprob : IsProbabilityMeasure μ)
    (hsupp : ∀ᵐ x ∂μ, x ∈ optSliceSet S e c ξ) :
    expectedResourceCost c μ = ξ := by
  have hae : c =ᵐ[μ] fun _ ↦ ξ := by
    filter_upwards [hsupp] with x hx
    exact ((mem_optSliceSet_iff S e c ξ x).mp hx).2.1
  rw [expectedResourceCost_def, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- If a probability measure $\mu$ on $X$ is supported $\mu$-almost everywhere on the optimal slice
set $\mathcal{S}_{\mathrm{opt}}(S, e, c, \xi)$, then its expected sensing metric equals
$\tilde{g}(\xi)$. -/
theorem expectedSensingMetric_eq_of_ae_mem_optSliceSet {S : Set X} {e c : X → ℝ} {ξ : ℝ}
    {μ : Measure X} (hprob : IsProbabilityMeasure μ)
    (hsupp : ∀ᵐ x ∂μ, x ∈ optSliceSet S e c ξ) :
    expectedSensingMetric e μ = paretoFrontFn S e c ξ := by
  have hae : e =ᵐ[μ] fun _ ↦ paretoFrontFn S e c ξ := by
    filter_upwards [hsupp] with x hx
    exact (paretoFrontFn_eq_of_mem_optSliceSet hx).symm
  rw [expectedSensingMetric_def, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Any probability measure supported $\mu$-a.e. on $\mathcal{S}_{\mathrm{opt}}(S, e, c, \xi)$
automatically has integrable $e$ and $c$. -/
theorem integrable_of_ae_mem_optSliceSet {S : Set X} {e c : X → ℝ} {ξ : ℝ} {μ : Measure X}
    (hprob : IsProbabilityMeasure μ) (hsupp : ∀ᵐ x ∂μ, x ∈ optSliceSet S e c ξ) :
    Integrable e μ ∧ Integrable c μ := by
  have hae_e : e =ᵐ[μ] fun _ ↦ paretoFrontFn S e c ξ := by
    filter_upwards [hsupp] with x hx
    exact (paretoFrontFn_eq_of_mem_optSliceSet hx).symm
  have hae_c : c =ᵐ[μ] fun _ ↦ ξ := by
    filter_upwards [hsupp] with x hx
    exact ((mem_optSliceSet_iff S e c ξ x).mp hx).2.1
  exact ⟨(integrable_const _).congr hae_e.symm, (integrable_const _).congr hae_c.symm⟩

/-- **Proposition 1, Case 1 ($C \in \widetilde{\mathcal{G}}$)**: when
$C \in \widetilde{\mathcal{G}}$, any probability measure $\mu$ supported $\mu$-almost everywhere
on $\mathcal{S}_{\mathrm{opt}}(S, e, c, C)$ is sensing-optimal on $S$ under budget $C$. -/
theorem isSensingOptimalDist_of_mem_scalarizedDomain {S : Set X} {e c : X → ℝ} {C : ℝ}
    {μ : Measure X} (hC : C ∈ scalarizedDomain S e c) (hprob : IsProbabilityMeasure μ)
    (hsupp : ∀ᵐ x ∂μ, x ∈ optSliceSet S e c C) :
    IsSensingOptimalDist S e c C μ := by
  rcases (mem_scalarizedDomain_iff S e c C).mp hC with ⟨x₀, hx₀S, hcx₀, lam, hlam, hopt₀⟩
  have hS : ∀ᵐ x ∂μ, x ∈ S := hsupp.mono fun x hx ↦ ((mem_optSliceSet_iff S e c C x).mp hx).1
  obtain ⟨he, hc⟩ := integrable_of_ae_mem_optSliceSet hprob hsupp
  have hcost : expectedResourceCost c μ = C :=
    expectedResourceCost_eq_of_ae_mem_optSliceSet hprob hsupp
  have hfeas : IsSensingCostFeasible S e c C μ :=
    (isSensingCostFeasible_iff S e c C μ).mpr ⟨hprob, hS, he, hc, hcost.le⟩
  refine (isSensingOptimalDist_iff S e c C μ).mpr ⟨hfeas, fun μ' hμ' ↦ ?_⟩
  rw [expectedSensingMetric_eq_of_ae_mem_optSliceSet hprob hsupp, ← hcx₀,
    paretoFrontFn_eq_of_isScalarizedOpt hopt₀]
  have hupper : ∀ x ∈ S, -e x ≤ -(e x₀ + lam * C) + lam * c x := fun x hxS ↦ by
    have hle := ((isScalarizedOpt_iff S e c lam x₀).mp hopt₀).2 x hxS
    rw [scalarizedObj_def, scalarizedObj_def, hcx₀] at hle
    linarith
  have hbound := neg_affine_le_expectedSensingMetric hlam hupper hμ'
  linarith

/-- **Proposition 1, Case 2 ($C \ge \max_{\xi \in \widetilde{\mathcal{G}}} \xi$)**: if
$x_{\max} \in S$ achieves the unconstrained minimum of $e$ on $S$ (`IsScalarizedOpt S e c 0 x_max`)
with $c(x_{\max}) \le C$, then any probability measure $\mu$ supported $\mu$-almost everywhere on
$\mathcal{S}_{\mathrm{opt}}(S, e, c, c(x_{\max}))$ is sensing-optimal on $S$ under budget $C$. -/
theorem isSensingOptimalDist_of_ge_max_scalarizedDomain {S : Set X} {e c : X → ℝ} {C : ℝ}
    {x_max : X} {μ : Measure X} (hopt_max : IsScalarizedOpt S e c 0 x_max) (hC : c x_max ≤ C)
    (hprob : IsProbabilityMeasure μ) (hsupp : ∀ᵐ x ∂μ, x ∈ optSliceSet S e c (c x_max)) :
    IsSensingOptimalDist S e c C μ := by
  have hS : ∀ᵐ x ∂μ, x ∈ S :=
    hsupp.mono fun x hx ↦ ((mem_optSliceSet_iff S e c (c x_max) x).mp hx).1
  obtain ⟨he, hc⟩ := integrable_of_ae_mem_optSliceSet hprob hsupp
  have hcost : expectedResourceCost c μ = c x_max :=
    expectedResourceCost_eq_of_ae_mem_optSliceSet hprob hsupp
  have hfeas : IsSensingCostFeasible S e c C μ :=
    (isSensingCostFeasible_iff S e c C μ).mpr ⟨hprob, hS, he, hc, hcost.trans_le hC⟩
  refine (isSensingOptimalDist_iff S e c C μ).mpr ⟨hfeas, fun μ' hμ' ↦ ?_⟩
  rw [expectedSensingMetric_eq_of_ae_mem_optSliceSet hprob hsupp,
    paretoFrontFn_eq_of_isScalarizedOpt hopt_max]
  obtain ⟨hprob', hS', he', _, _⟩ := (isSensingCostFeasible_iff S e c C μ').mp hμ'
  have hae_pt : (fun _ : X ↦ e x_max) ≤ᵐ[μ'] e := by
    filter_upwards [hS'] with x hxS
    have hle := ((isScalarizedOpt_iff S e c 0 x_max).mp hopt_max).2 x hxS
    rw [scalarizedObj_def, scalarizedObj_def, zero_mul, zero_mul, add_zero, add_zero] at hle
    exact hle
  have hint_le : (∫ _ : X, e x_max ∂μ') ≤ expectedSensingMetric e μ' := by
    rw [expectedSensingMetric_def]
    exact integral_mono_ae (integrable_const (e x_max)) he' hae_pt
  simpa only [integral_const, probReal_univ, one_smul] using hint_le

/-- Under supporting tangent support on $S$, any probability measure $\mu$ on $X$ with integrable
$c$, expected resource cost $\mathbb{E}\{c(\mathbf{X})\} = C$, and support $\mu$-a.e. on
$\{x \in S \mid c(x) \in \mathcal{S}[\tilde{g}, C] \land x \in \mathcal{S}_{\mathrm{opt}}(c(x))\}$
achieves expected sensing metric $\mathbb{E}\{e(\mathbf{X})\} = -(\lambda + \mu_0 C)$. -/
theorem expectedSensingMetric_eq_of_tangent_support {S : Set X} {e c : X → ℝ} {C lam mu : ℝ}
    {μ : Measure X} (hprob : IsProbabilityMeasure μ) (hc : Integrable c μ)
    (hmean : expectedResourceCost c μ = C)
    (hsupp : ∀ᵐ x ∂μ,
      c x ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu ∧
        x ∈ optSliceSet S e c (c x)) :
    expectedSensingMetric e μ = -(lam + mu * C) := by
  have hae : e =ᵐ[μ] fun x ↦ -lam - mu * c x := by
    filter_upwards [hsupp] with x ⟨hcontact, hslice⟩
    have hpf : paretoFrontFn S e c (c x) = e x := paretoFrontFn_eq_of_mem_optSliceSet hslice
    have hline : -paretoFrontFn S e c (c x) = lam + mu * c x :=
      ((mem_tangentContactSet_iff _ _ _ _ _).mp hcontact).2
    linarith
  rw [expectedSensingMetric_def, integral_congr_ae hae]
  change (∫ x, (-lam - (fun x' ↦ mu * c x') x) ∂μ) = -(lam + mu * C)
  rw [integral_sub (integrable_const (-lam)) (hc.const_mul mu), integral_const, probReal_univ,
    one_smul, integral_const_mul, ← expectedResourceCost_def, hmean]
  ring

/-- **Proposition 1, Case 3 ($C \notin \widetilde{\mathcal{G}}$, supporting tangent sufficiency)**:
if $(\lambda, \mu_0)$ satisfies $\mu_0 \ge 0$ and $-e(x) \le \lambda + \mu_0 c(x)$ for all
$x \in S$, then any probability measure $\mu$ on $X$ with integrable $e$ and $c$, active expected
resource cost $\mathbb{E}\{c(\mathbf{X})\} = C$, and support $\mu$-almost everywhere on
$\{x \in S \mid c(x) \in \mathcal{S}[\tilde{g}, C] \land x \in \mathcal{S}_{\mathrm{opt}}(c(x))\}$
is sensing-optimal on $S$ under budget $C$. -/
theorem isSensingOptimalDist_of_tangent_support {S : Set X} {e c : X → ℝ} {C lam mu : ℝ}
    {μ : Measure X} (hmu : 0 ≤ mu) (hupper : ∀ x ∈ S, -e x ≤ lam + mu * c x)
    (hprob : IsProbabilityMeasure μ) (he : Integrable e μ) (hc : Integrable c μ)
    (hmean : expectedResourceCost c μ = C)
    (hsupp : ∀ᵐ x ∂μ,
      c x ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu ∧
        x ∈ optSliceSet S e c (c x)) :
    IsSensingOptimalDist S e c C μ := by
  have hS : ∀ᵐ x ∂μ, x ∈ S :=
    hsupp.mono fun x hx ↦ ((mem_optSliceSet_iff S e c (c x) x).mp hx.2).1
  have hfeas : IsSensingCostFeasible S e c C μ :=
    (isSensingCostFeasible_iff S e c C μ).mpr ⟨hprob, hS, he, hc, hmean.le⟩
  refine (isSensingOptimalDist_iff S e c C μ).mpr ⟨hfeas, fun μ' hμ' ↦ ?_⟩
  rw [expectedSensingMetric_eq_of_tangent_support hprob hc hmean hsupp]
  exact neg_affine_le_expectedSensingMetric hmu hupper hμ'

/-- **Proposition 1 Converse (Necessary support and active resource constraint)**: given any
supporting affine bound $\mu_0 \ge 0$, $\forall x \in S,\, -e(x) \le \lambda + \mu_0 c(x)$ and
feasible witness $\mu_0^*$ attaining $-(\lambda + \mu_0 C)$, EVERY sensing-optimal distribution
$\mu'$ on $S$ under budget $C$ satisfies $\mathbb{E}_{\mu'}\{e\} = -(\lambda + \mu_0 C)$,
$\mu_0 (\mathbb{E}_{\mu'}\{c\} - C) = 0$, and for $\mu'$-almost every $x$, $x \in S$,
$-e(x) = \lambda + \mu_0 c(x)$, $c(x) \in \mathcal{S}[\tilde{g}, C]$, and
$x \in \mathcal{S}_{\mathrm{opt}}(S, e, c, c(x))$. -/
theorem ae_mem_tangentContactSet_of_isSensingOptimalDist {S : Set X} {e c : X → ℝ}
    {C lam mu : ℝ} {μ₀ μ' : Measure X} (hmu : 0 ≤ mu)
    (hupper : ∀ x ∈ S, -e x ≤ lam + mu * c x) (hfeas₀ : IsSensingCostFeasible S e c C μ₀)
    (hval₀ : expectedSensingMetric e μ₀ ≤ -(lam + mu * C))
    (hopt' : IsSensingOptimalDist S e c C μ') :
    expectedSensingMetric e μ' = -(lam + mu * C) ∧
      mu * (expectedResourceCost c μ' - C) = 0 ∧
      ∀ᵐ x ∂μ',
        x ∈ S ∧ -e x = lam + mu * c x ∧
          c x ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu ∧
          x ∈ optSliceSet S e c (c x) := by
  obtain ⟨hfeas', hmin'⟩ := (isSensingOptimalDist_iff S e c C μ').mp hopt'
  obtain ⟨hprob', hS', he', hc', hcost'⟩ := (isSensingCostFeasible_iff S e c C μ').mp hfeas'
  have hle₀ : expectedSensingMetric e μ' ≤ -(lam + mu * C) :=
    (hmin' μ₀ hfeas₀).trans hval₀
  have hae_nonneg : (0 : X → ℝ) ≤ᵐ[μ'] fun x ↦ e x + lam + mu * c x := by
    filter_upwards [hS'] with x hxS
    change 0 ≤ e x + lam + mu * c x
    linarith [hupper x hxS]
  have hint_gap : Integrable (fun x ↦ e x + lam + mu * c x) μ' :=
    (he'.add (integrable_const lam)).add (hc'.const_mul mu)
  have hint_gap_nonneg : 0 ≤ ∫ x, (e x + lam + mu * c x) ∂μ' :=
    integral_nonneg_of_ae hae_nonneg
  have hint_gap_eval :
      (∫ x, (e x + lam + mu * c x) ∂μ') =
        expectedSensingMetric e μ' + lam + mu * expectedResourceCost c μ' := by
    have h1 : (∫ x, (e x + lam) ∂μ') = expectedSensingMetric e μ' + lam := by
      change (∫ x, (e x + (fun _ ↦ lam) x) ∂μ') = expectedSensingMetric e μ' + lam
      rw [integral_add he' (integrable_const lam), integral_const, probReal_univ, one_smul,
        expectedSensingMetric_def]
    have h2 : (∫ x, (mu * c x) ∂μ') = mu * expectedResourceCost c μ' := by
      rw [integral_const_mul, expectedResourceCost_def]
    have hint1 : Integrable (fun x ↦ e x + lam) μ' := he'.add (integrable_const lam)
    have hint2 : Integrable (fun x ↦ mu * c x) μ' := hc'.const_mul mu
    change (∫ x, ((fun x' ↦ e x' + lam) x + (fun x' ↦ mu * c x') x) ∂μ') =
      expectedSensingMetric e μ' + lam + mu * expectedResourceCost c μ'
    rw [integral_add hint1 hint2, h1, h2]
  have hmul : mu * expectedResourceCost c μ' ≤ mu * C :=
    mul_le_mul_of_nonneg_left hcost' hmu
  have heval_eq : expectedSensingMetric e μ' = -(lam + mu * C) := by linarith
  have hcomp_eq : mu * (expectedResourceCost c μ' - C) = 0 := by linarith
  have hint_zero : (∫ x, (e x + lam + mu * c x) ∂μ') = 0 := by linarith
  have hae_zero : (fun x : X ↦ e x + lam + mu * c x) =ᵐ[μ'] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_gap).mp hint_zero
  refine ⟨heval_eq, hcomp_eq, ?_⟩
  filter_upwards [hS', hae_zero] with x hxS hx
  simp only [Pi.zero_apply] at hx
  have hneg : -e x = lam + mu * c x := by linarith
  have hscal : IsScalarizedOpt S e c mu x := by
    refine (isScalarizedOpt_iff S e c mu x).mpr ⟨hxS, fun x' hx'S ↦ ?_⟩
    have hle := hupper x' hx'S
    rw [scalarizedObj_def, scalarizedObj_def]
    linarith
  have hdom : c x ∈ scalarizedDomain S e c :=
    (mem_scalarizedDomain_iff S e c (c x)).mpr ⟨x, hxS, rfl, mu, hmu, hscal⟩
  have hslice : x ∈ optSliceSet S e c (c x) := mem_optSliceSet_of_isScalarizedOpt hscal rfl
  have hpf : paretoFrontFn S e c (c x) = e x := paretoFrontFn_eq_of_isScalarizedOpt hscal
  have hcontact : c x ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu :=
    (mem_tangentContactSet_iff _ _ _ _ _).mpr ⟨hdom, by linarith⟩
  exact ⟨hxS, hneg, hcontact, hslice⟩

/-- **Proposition 1, Case 1 Converse ($C \in \widetilde{\mathcal{G}}$ with unique contact)**: if
$x_0 \in S$ achieves `IsScalarizedOpt S e c mu x_0` ($\mu \ge 0$) with $c(x_0) = C$, and the
supporting line at slope $\mu$ touches $\tilde{g}$ on $\widetilde{\mathcal{G}}$ solely at $\{C\}$,
then EVERY sensing-optimal distribution $\mu'$ on $S$ under budget $C$ is supported $\mu'$-a.e. in
$\mathcal{S}_{\mathrm{opt}}(S, e, c, C)$. -/
theorem ae_mem_optSliceSet_of_isSensingOptimalDist_of_contact_singleton
    [MeasurableSingletonClass X] {S : Set X} {e c : X → ℝ} {C mu : ℝ} {x₀ : X}
    {μ' : Measure X} (hmu : 0 ≤ mu) (hopt₀ : IsScalarizedOpt S e c mu x₀) (hcx₀ : c x₀ = C)
    (huniq : tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c)
      (-e x₀ - mu * C) mu = {C})
    (hopt' : IsSensingOptimalDist S e c C μ') :
    ∀ᵐ x ∂μ', x ∈ optSliceSet S e c C := by
  obtain ⟨hx₀S, hopt₀_min⟩ := (isScalarizedOpt_iff S e c mu x₀).mp hopt₀
  let lam : ℝ := -e x₀ - mu * C
  have hupper : ∀ x ∈ S, -e x ≤ lam + mu * c x := fun x hxS ↦ by
    have h := hopt₀_min x hxS
    rw [scalarizedObj_def, scalarizedObj_def, hcx₀] at h
    dsimp only [lam]
    linarith
  have hfeas₀ : IsSensingCostFeasible S e c C (Measure.dirac x₀) :=
    isSensingCostFeasible_dirac S e c hx₀S hcx₀.le
  have hval₀ : expectedSensingMetric e (Measure.dirac x₀) ≤ -(lam + mu * C) := by
    rw [expectedSensingMetric_dirac]
    dsimp only [lam]
    linarith
  obtain ⟨_, _, hae⟩ :=
    ae_mem_tangentContactSet_of_isSensingOptimalDist hmu hupper hfeas₀ hval₀ hopt'
  filter_upwards [hae] with x hx
  have hcx : c x = C := by
    have hmem := hx.2.2.1
    rw [huniq, Set.mem_singleton_iff] at hmem
    exact hmem
  exact hcx ▸ hx.2.2.2

/-- **Proposition 1, Case 2 Converse ($C \ge \max \widetilde{\mathcal{G}}$ under strict
antitonicity)**: if $x_{\max} \in S$ achieves the unconstrained minimum `IsScalarizedOpt S e c 0
x_max` with $c(x_{\max}) \le C$, $c(x_{\max})$ is the greatest element of
$\widetilde{\mathcal{G}}$, and $\tilde{g}$ is strictly antitone on $\widetilde{\mathcal{G}}$, then
EVERY sensing-optimal distribution $\mu'$ on $S$ under budget $C$ is supported $\mu'$-a.e. in
$\mathcal{S}_{\mathrm{opt}}(S, e, c, c(x_{\max}))$. -/
theorem ae_mem_optSliceSet_of_isSensingOptimalDist_of_ge_max [MeasurableSingletonClass X]
    {S : Set X} {e c : X → ℝ} {C : ℝ} {x_max : X} {μ' : Measure X}
    (hopt_max : IsScalarizedOpt S e c 0 x_max) (hC : c x_max ≤ C)
    (hmax : IsGreatest (scalarizedDomain S e c) (c x_max))
    (hstrict : StrictAntiOn (paretoFrontFn S e c) (scalarizedDomain S e c))
    (hopt' : IsSensingOptimalDist S e c C μ') :
    ∀ᵐ x ∂μ', x ∈ optSliceSet S e c (c x_max) := by
  obtain ⟨hx_max_S, hopt_max_min⟩ := (isScalarizedOpt_iff S e c 0 x_max).mp hopt_max
  let lam : ℝ := -e x_max
  have hupper : ∀ x ∈ S, -e x ≤ lam + 0 * c x := fun x hxS ↦ by
    have h := hopt_max_min x hxS
    rw [scalarizedObj_def, scalarizedObj_def, zero_mul, zero_mul, add_zero, add_zero] at h
    dsimp only [lam]
    linarith
  have hfeas₀ : IsSensingCostFeasible S e c C (Measure.dirac x_max) :=
    isSensingCostFeasible_dirac S e c hx_max_S hC
  have hval₀ : expectedSensingMetric e (Measure.dirac x_max) ≤ -(lam + 0 * C) := by
    rw [expectedSensingMetric_dirac]
    dsimp only [lam]
    linarith
  obtain ⟨_, _, hae⟩ :=
    ae_mem_tangentContactSet_of_isSensingOptimalDist le_rfl hupper hfeas₀ hval₀ hopt'
  filter_upwards [hae] with x hx
  have hx_dom : c x ∈ scalarizedDomain S e c :=
    ((mem_tangentContactSet_iff _ _ _ _ _).mp hx.2.2.1).1
  have hle : c x ≤ c x_max := hmax.2 hx_dom
  have hpf_eq : paretoFrontFn S e c (c x) = paretoFrontFn S e c (c x_max) := by
    have hneg : -e x = lam + 0 * c x := hx.2.1
    rw [paretoFrontFn_eq_of_mem_optSliceSet hx.2.2.2, paretoFrontFn_eq_of_isScalarizedOpt hopt_max]
    dsimp only [lam] at hneg
    linarith
  have hcx : c x = c x_max := by
    refine le_antisymm hle ?_
    by_contra hlt
    have hlt_pf := hstrict hx_dom hmax.1 (not_le.mp hlt)
    linarith
  exact hcx ▸ hx.2.2.2

end Proposition1

/-! ### 3. Two-Point Tangent Contact Set Specialization ($|\mathcal{S}[\tilde{g}, C]| = 2$) -/

section TwoPointTangent

variable {X : Type*} [MeasurableSpace X]

/-- The first barycentric probability weight $p_1 = (\xi_2 - C) / (\xi_2 - \xi_1)$ of the unique
two-point resource cost distribution supported on $\{\xi_1, \xi_2\}$ with mean $C$. -/
noncomputable def twoPointWeight₁ (ξ₁ ξ₂ C : ℝ) : ℝ :=
  (ξ₂ - C) / (ξ₂ - ξ₁)

theorem twoPointWeight₁_def (ξ₁ ξ₂ C : ℝ) :
    twoPointWeight₁ ξ₁ ξ₂ C = (ξ₂ - C) / (ξ₂ - ξ₁) := by
  rfl

/-- The second barycentric probability weight $p_2 = (C - \xi_1) / (\xi_2 - \xi_1)$ of the unique
two-point resource cost distribution supported on $\{\xi_1, \xi_2\}$ with mean $C$. -/
noncomputable def twoPointWeight₂ (ξ₁ ξ₂ C : ℝ) : ℝ :=
  (C - ξ₁) / (ξ₂ - ξ₁)

theorem twoPointWeight₂_def (ξ₁ ξ₂ C : ℝ) :
    twoPointWeight₂ ξ₁ ξ₂ C = (C - ξ₁) / (ξ₂ - ξ₁) := by
  rfl

theorem twoPointWeight₁_nonneg {ξ₁ ξ₂ C : ℝ} (h₁₂ : ξ₁ < ξ₂) (hC₂ : C ≤ ξ₂) :
    0 ≤ twoPointWeight₁ ξ₁ ξ₂ C :=
  div_nonneg (sub_nonneg.mpr hC₂) (sub_pos.mpr h₁₂).le

theorem twoPointWeight₂_nonneg {ξ₁ ξ₂ C : ℝ} (h₁₂ : ξ₁ < ξ₂) (h₁C : ξ₁ ≤ C) :
    0 ≤ twoPointWeight₂ ξ₁ ξ₂ C :=
  div_nonneg (sub_nonneg.mpr h₁C) (sub_pos.mpr h₁₂).le

/-- The two-point weights sum to $1$: $p_1 + p_2 = 1$ whenever $\xi_1 \ne \xi_2$. -/
theorem twoPointWeight₁_add_twoPointWeight₂ {ξ₁ ξ₂ : ℝ} (hne : ξ₁ ≠ ξ₂) (C : ℝ) :
    twoPointWeight₁ ξ₁ ξ₂ C + twoPointWeight₂ ξ₁ ξ₂ C = 1 := by
  have hsub : ξ₂ - ξ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [twoPointWeight₁, twoPointWeight₂, ← add_div]
  have hnum : ξ₂ - C + (C - ξ₁) = ξ₂ - ξ₁ := by ring
  rw [hnum, div_self hsub]

/-- The two-point weights have expected cost $C$: $p_1 \xi_1 + p_2 \xi_2 = C$ whenever
$\xi_1 \ne \xi_2$. -/
theorem twoPointWeight₁_mul_add_twoPointWeight₂_mul {ξ₁ ξ₂ : ℝ} (hne : ξ₁ ≠ ξ₂) (C : ℝ) :
    twoPointWeight₁ ξ₁ ξ₂ C * ξ₁ + twoPointWeight₂ ξ₁ ξ₂ C * ξ₂ = C := by
  have hsub : ξ₂ - ξ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [twoPointWeight₁, twoPointWeight₂, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  have hnum : (ξ₂ - C) * ξ₁ + (C - ξ₁) * ξ₂ = C * (ξ₂ - ξ₁) := by ring
  rw [hnum, mul_div_cancel_right₀ C hsub]

/-- **Uniqueness of the two-point cost distribution**: when $|\mathcal{S}[\tilde{g}, C]| = 2$ with
$\mathcal{S}[\tilde{g}, C] = \{\xi_1, \xi_2\}$ and $\xi_1 \ne \xi_2$, the normalization condition
$p_1 + p_2 = 1$ and mean constraint $p_1 \xi_1 + p_2 \xi_2 = C$ uniquely determine
$p_1 = (\xi_2 - C) / (\xi_2 - \xi_1)$ and $p_2 = (C - \xi_1) / (\xi_2 - \xi_1)$. -/
theorem unique_two_point_prob_weights {ξ₁ ξ₂ C p₁ p₂ : ℝ} (hne : ξ₁ ≠ ξ₂)
    (hsum : p₁ + p₂ = 1) (hmean : p₁ * ξ₁ + p₂ * ξ₂ = C) :
    p₁ = twoPointWeight₁ ξ₁ ξ₂ C ∧ p₂ = twoPointWeight₂ ξ₁ ξ₂ C := by
  have hsub : ξ₂ - ξ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hp₂ : p₂ = 1 - p₁ := by linarith
  have hp₁ : p₁ = 1 - p₂ := by linarith
  have hp₁_mul : p₁ * (ξ₂ - ξ₁) = ξ₂ - C := by
    calc
      p₁ * (ξ₂ - ξ₁) = ξ₂ - (p₁ * ξ₁ + (1 - p₁) * ξ₂) := by ring
      _ = ξ₂ - C := by rw [← hp₂, hmean]
  have hp₂_mul : p₂ * (ξ₂ - ξ₁) = C - ξ₁ := by
    calc
      p₂ * (ξ₂ - ξ₁) = ((1 - p₂) * ξ₁ + p₂ * ξ₂) - ξ₁ := by ring
      _ = C - ξ₁ := by rw [← hp₁, hmean]
  exact ⟨eq_div_of_mul_eq hsub hp₁_mul, eq_div_of_mul_eq hsub hp₂_mul⟩

/-- The two-point mixture probability measure
$p_1 \delta_{x_1} + p_2 \delta_{x_2}$ on $X$ with weights $p_1 = (\xi_2 - C)/(\xi_2 - \xi_1)$ and
$p_2 = (C - \xi_1)/(\xi_2 - \xi_1)$. -/
noncomputable def twoPointMixtureMeasure (ξ₁ ξ₂ C : ℝ) (x₁ x₂ : X) : Measure X :=
  ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) • Measure.dirac x₁ +
    ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) • Measure.dirac x₂

theorem twoPointMixtureMeasure_def (ξ₁ ξ₂ C : ℝ) (x₁ x₂ : X) :
    twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂ =
      ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) • Measure.dirac x₁ +
        ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) • Measure.dirac x₂ := by
  rfl

/-- For $\xi_1 \le C \le \xi_2$ with $\xi_1 < \xi_2$, the two-point mixture measure
`twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂` is a probability measure on $X$. -/
theorem isProbabilityMeasure_twoPointMixtureMeasure {ξ₁ ξ₂ C : ℝ} (h₁₂ : ξ₁ < ξ₂)
    (h₁C : ξ₁ ≤ C) (hC₂ : C ≤ ξ₂) (x₁ x₂ : X) :
    IsProbabilityMeasure (twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂) := by
  constructor
  simp only [twoPointMixtureMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (twoPointWeight₁_nonneg h₁₂ hC₂) (twoPointWeight₂_nonneg h₁₂ h₁C),
    twoPointWeight₁_add_twoPointWeight₂ h₁₂.ne C, ENNReal.ofReal_one]

/-- Every real-valued function on a measurable singleton space $X$ is integrable under the
two-point mixture measure `twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂`. -/
theorem integrable_twoPointMixtureMeasure [MeasurableSingletonClass X] (ξ₁ ξ₂ C : ℝ)
    (x₁ x₂ : X) (f : X → ℝ) :
    Integrable f (twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂) := by
  rw [twoPointMixtureMeasure, integrable_add_measure]
  exact ⟨(integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top,
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top⟩

/-- The integral of any function $f \colon X \to \mathbb{R}$ against the two-point mixture measure
equals $p_1 f(x_1) + p_2 f(x_2)$ whenever $\xi_1 \le C \le \xi_2$ and $\xi_1 < \xi_2$. -/
theorem integral_twoPointMixtureMeasure [MeasurableSingletonClass X] {ξ₁ ξ₂ C : ℝ}
    (h₁₂ : ξ₁ < ξ₂) (h₁C : ξ₁ ≤ C) (hC₂ : C ≤ ξ₂) (x₁ x₂ : X) (f : X → ℝ) :
    (∫ x, f x ∂twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂) =
      twoPointWeight₁ ξ₁ ξ₂ C * f x₁ + twoPointWeight₂ ξ₁ ξ₂ C * f x₂ := by
  have hint₁ :
      Integrable f (ENNReal.ofReal (twoPointWeight₁ ξ₁ ξ₂ C) • Measure.dirac x₁) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint₂ :
      Integrable f (ENNReal.ofReal (twoPointWeight₂ ξ₁ ξ₂ C) • Measure.dirac x₂) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointMixtureMeasure, integral_add_measure hint₁ hint₂, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (twoPointWeight₁_nonneg h₁₂ hC₂),
    ENNReal.toReal_ofReal (twoPointWeight₂_nonneg h₁₂ h₁C)]

/-- Whenever $x_1, x_2 \in S$, `twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂` is supported a.e. in $S$. -/
theorem ae_mem_twoPointMixtureMeasure [MeasurableSingletonClass X] {S : Set X} {ξ₁ ξ₂ C : ℝ}
    {x₁ x₂ : X} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    ∀ᵐ x ∂twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂, x ∈ S := by
  rw [ae_iff]
  change (twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂) Sᶜ = 0
  rw [twoPointMixtureMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply, Measure.dirac_apply]
  simp [hx₁, hx₂]

/-- **Two-point sensing-optimal mixture theorem**: if $x_1, x_2 \in S$ have resource costs
$c(x_1) = \xi_1 < \xi_2 = c(x_2)$ straddling $C \in [\xi_1, \xi_2]$ and touch a supporting line
$(\lambda, \mu_0)$ with $\mu_0 \ge 0$, $\forall x \in S,\, -e(x) \le \lambda + \mu_0 c(x)$,
$-e(x_1) = \lambda + \mu_0 \xi_1$, and $-e(x_2) = \lambda + \mu_0 \xi_2$, then the two-point mixture
measure $\mu = p_1 \delta_{x_1} + p_2 \delta_{x_2}$ is a probability measure on $S$ with expected
resource cost $C$, expected sensing metric $p_1 e(x_1) + p_2 e(x_2) = -(\lambda + \mu_0 C)$, and
is globally sensing-optimal on $S$ under resource budget $C$. -/
theorem isSensingOptimalDist_twoPoint_mixture [MeasurableSingletonClass X] {S : Set X}
    {e c : X → ℝ} {ξ₁ ξ₂ C lam mu : ℝ} {x₁ x₂ : X} (h₁₂ : ξ₁ < ξ₂) (h₁C : ξ₁ ≤ C)
    (hC₂ : C ≤ ξ₂) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hcx₁ : c x₁ = ξ₁) (hcx₂ : c x₂ = ξ₂)
    (hmu : 0 ≤ mu) (hupper : ∀ x ∈ S, -e x ≤ lam + mu * c x)
    (hcontact₁ : -e x₁ = lam + mu * ξ₁) (hcontact₂ : -e x₂ = lam + mu * ξ₂) :
    let μ := twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂
    IsProbabilityMeasure μ ∧
      expectedResourceCost c μ = C ∧
      expectedSensingMetric e μ =
        twoPointWeight₁ ξ₁ ξ₂ C * e x₁ + twoPointWeight₂ ξ₁ ξ₂ C * e x₂ ∧
      expectedSensingMetric e μ = -(lam + mu * C) ∧
      IsSensingOptimalDist S e c C μ := by
  intro μ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_twoPointMixtureMeasure h₁₂ h₁C hC₂ x₁ x₂
  have hS : ∀ᵐ x ∂μ, x ∈ S := ae_mem_twoPointMixtureMeasure hx₁ hx₂
  have hcost : expectedResourceCost c μ = C := by
    rw [expectedResourceCost_def, integral_twoPointMixtureMeasure h₁₂ h₁C hC₂ x₁ x₂ c, hcx₁,
      hcx₂, twoPointWeight₁_mul_add_twoPointWeight₂_mul h₁₂.ne C]
  have hsensing_lin :
      expectedSensingMetric e μ =
        twoPointWeight₁ ξ₁ ξ₂ C * e x₁ + twoPointWeight₂ ξ₁ ξ₂ C * e x₂ := by
    rw [expectedSensingMetric_def]
    exact integral_twoPointMixtureMeasure h₁₂ h₁C hC₂ x₁ x₂ e
  have hsensing_val : expectedSensingMetric e μ = -(lam + mu * C) := by
    rw [hsensing_lin]
    have hex₁ : e x₁ = -lam - mu * ξ₁ := by linarith
    have hex₂ : e x₂ = -lam - mu * ξ₂ := by linarith
    have hsum := twoPointWeight₁_add_twoPointWeight₂ h₁₂.ne C
    have hmean := twoPointWeight₁_mul_add_twoPointWeight₂_mul h₁₂.ne C
    rw [hex₁, hex₂]
    calc
      twoPointWeight₁ ξ₁ ξ₂ C * (-lam - mu * ξ₁) +
          twoPointWeight₂ ξ₁ ξ₂ C * (-lam - mu * ξ₂)
        = -lam * (twoPointWeight₁ ξ₁ ξ₂ C + twoPointWeight₂ ξ₁ ξ₂ C) -
            mu * (twoPointWeight₁ ξ₁ ξ₂ C * ξ₁ + twoPointWeight₂ ξ₁ ξ₂ C * ξ₂) := by ring
      _ = -(lam + mu * C) := by
        rw [hsum, hmean]
        ring
  have hfeas : IsSensingCostFeasible S e c C μ :=
    (isSensingCostFeasible_iff S e c C μ).mpr
      ⟨hprob, hS, integrable_twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂ e,
        integrable_twoPointMixtureMeasure ξ₁ ξ₂ C x₁ x₂ c, hcost.le⟩
  refine ⟨hprob, hcost, hsensing_lin, hsensing_val,
    (isSensingOptimalDist_iff S e c C μ).mpr ⟨hfeas, fun μ' hμ' ↦ ?_⟩⟩
  rw [hsensing_val]
  exact neg_affine_le_expectedSensingMetric hmu hupper hμ'

end TwoPointTangent

/-! ### 4. Certificate-Free Existence and Necessity for Compact Regular Domains -/

section CompactExistenceProposition1

private lemma measure_finset_sum_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

omit [MeasurableSpace X] in
/-- When $S$ is compact nonempty and $e, c$ are continuous on $S$, every scalarized problem
$\min_{x \in S} [e(x) + \lambda c(x)]$ ($\lambda \ge 0$) attains its minimum on $S$. -/
theorem exists_isScalarizedOpt_of_isCompact {S : Set X} {e c : X → ℝ}
    (hS : IsCompact S) (hSne : S.Nonempty) (he : ContinuousOn e S) (hc : ContinuousOn c S)
    (lam : ℝ) :
    ∃ x ∈ S, IsScalarizedOpt S e c lam x := by
  have hcont : ContinuousOn (fun x ↦ e x + lam * c x) S := he.add (continuousOn_const.mul hc)
  obtain ⟨x, hxS, hx_min⟩ := hS.exists_isMinOn hSne hcont
  refine ⟨x, hxS, (isScalarizedOpt_iff S e c lam x).mpr ⟨hxS, fun x' hx'S ↦ ?_⟩⟩
  rw [scalarizedObj_def, scalarizedObj_def]
  exact hx_min hx'S

omit [MeasurableSpace X] in
/-- When $S$ is compact nonempty and $e, c$ are continuous on $S$, the scalarized Pareto domain
$\widetilde{\mathcal{G}}$ has a greatest element $\xi_{\max} = c(x_{\max})$ achieved at an
unconstrained minimizer $x_{\max} \in S$ of $e$ (`IsScalarizedOpt S e c 0 x_max`). -/
theorem exists_isGreatest_scalarizedDomain_of_isCompact {S : Set X} {e c : X → ℝ}
    (hS : IsCompact S) (hSne : S.Nonempty) (he : ContinuousOn e S) (hc : ContinuousOn c S) :
    ∃ x_max ∈ S, IsScalarizedOpt S e c 0 x_max ∧
      IsGreatest (scalarizedDomain S e c) (c x_max) := by
  obtain ⟨x₀, hx₀S, hmin₀⟩ := hS.exists_isMinOn hSne he
  let K : Set (ℝ × ℝ) := (fun x ↦ (e x, c x)) '' S
  have hK_comp : IsCompact K := hS.image_of_continuousOn (he.prodMk hc)
  have hfib_eq : c '' {x ∈ S | e x = e x₀} = Prod.snd '' (K ∩ Prod.fst ⁻¹' {e x₀}) := by
    ext ξ
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, K]
    constructor
    · rintro ⟨x, ⟨hxS, hex⟩, rfl⟩
      exact ⟨(e x, c x), ⟨⟨x, hxS, rfl⟩, hex⟩, rfl⟩
    · rintro ⟨_, ⟨⟨x, hxS, rfl⟩, hex⟩, rfl⟩
      exact ⟨x, ⟨hxS, hex⟩, rfl⟩
  have hfib_comp : IsCompact (c '' {x ∈ S | e x = e x₀}) := by
    rw [hfib_eq]
    exact (hK_comp.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  have hfib_ne : (c '' {x ∈ S | e x = e x₀}).Nonempty := ⟨c x₀, x₀, ⟨hx₀S, rfl⟩, rfl⟩
  obtain ⟨ξ_max, hξ_mem, hξ_max⟩ := hfib_comp.exists_isGreatest hfib_ne
  rcases hξ_mem with ⟨x_max, ⟨hx_max_S, he_max⟩, hcx_max⟩
  have hopt_max : IsScalarizedOpt S e c 0 x_max := by
    refine (isScalarizedOpt_iff S e c 0 x_max).mpr ⟨hx_max_S, fun x' hx'S ↦ ?_⟩
    rw [scalarizedObj_def, scalarizedObj_def, zero_mul, zero_mul, add_zero, add_zero]
    rw [he_max]
    exact hmin₀ hx'S
  refine ⟨x_max, hx_max_S, hopt_max,
    (mem_scalarizedDomain_iff S e c (c x_max)).mpr ⟨x_max, hx_max_S, rfl, 0, le_rfl, hopt_max⟩,
    ?_⟩
  intro ξ hξ
  rcases (mem_scalarizedDomain_iff S e c ξ).mp hξ with ⟨x, hxS, rfl, lam, hlam, hopt⟩
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hx_le : e x ≤ e x₀ := by
      have h := ((isScalarizedOpt_iff S e c 0 x).mp hopt).2 x₀ hx₀S
      rw [scalarizedObj_def, scalarizedObj_def, zero_mul, zero_mul, add_zero, add_zero] at h
      exact h
    have hx_eq : e x = e x₀ := le_antisymm hx_le (hmin₀ hxS)
    exact (hξ_max ⟨x, ⟨hxS, hx_eq⟩, rfl⟩).trans_eq hcx_max.symm
  · have h_scal := ((isScalarizedOpt_iff S e c lam x).mp hopt).2 x_max hx_max_S
    have h_e : e x_max ≤ e x := by
      rw [he_max]
      exact hmin₀ hxS
    rw [scalarizedObj_def, scalarizedObj_def] at h_scal
    have hmul : lam * c x ≤ lam * c x_max := by linarith
    exact le_of_mul_le_mul_left hmul hlam_pos

/-- For compact $S$ with continuous $e, c$ on $S$, any $S$-feasible probability measure $\mu$ has
expected pair $(\mathbb{E}\{c\}, \mathbb{E}\{e\})$ inside the compact convex hull
$\mathrm{conv}(\{(c(x), e(x)) \mid x \in S\})$. -/
theorem expectedCostMetric_mem_convexHull_of_isCompact {S : Set X} {e c : X → ℝ}
    (hS : IsCompact S) (he : ContinuousOn e S) (hc : ContinuousOn c S)
    {μ : Measure X} [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, x ∈ S)
    (h_int_e : Integrable e μ) (h_int_c : Integrable c μ) :
    (expectedResourceCost c μ, expectedSensingMetric e μ) ∈
      convexHull ℝ ((fun x ↦ (c x, e x)) '' S) := by
  have hK_comp : IsCompact (convexHull ℝ ((fun x ↦ (c x, e x)) '' S)) :=
    (hS.image_of_continuousOn (hc.prodMk he)).convexHull
  have hmem := expectedCostMetric_mem_closure_convexHull hsupp h_int_e h_int_c
  rwa [hK_comp.isClosed.closure_eq] at hmem

/-- **Certificate-free existence of dual supporting line, optimal sparse mixture, and necessity**
(`prop:optimal_px` without smuggled dual certificates): under `IsCompact S`, `ContinuousOn e S`,
`ContinuousOn c S`, and Slater regularity `∃ x ∈ S, c x < C`:
1. There exist supporting tangent coefficients $(\lambda, \mu_0)$ with $\mu_0 \ge 0$ and
   $-e(x) \le \lambda + \mu_0 c(x)$ on $S$.
2. There exists a sensing-optimal probability measure $\mu^*$ supported on at most two points
   $\{x_1, x_2\} \subseteq S$ realizing $v^* = -(\lambda + \mu_0 C)$.
3. Every sensing-optimal distribution $\mu'$ on $S$ under budget $C$ satisfies
   $\mathbb{E}_{\mu'}\{e\} = -(\lambda + \mu_0 C)$, active budget $\mu_0 (\mathbb{E}_{\mu'}\{c\}
   - C) = 0$, and $\mu'$-a.e. membership in $\mathcal{S}_{\mathrm{opt}}(S, e, c, c(x))$ and
   `tangentContactSet`. -/
theorem exists_dual_line_and_isSensingOptimalDist_of_isCompact [MeasurableSingletonClass X]
    {S : Set X} {e c : X → ℝ} {C : ℝ} (hS : IsCompact S) (he : ContinuousOn e S)
    (hc : ContinuousOn c S) (hSlater : ∃ x ∈ S, c x < C) :
    ∃ lam mu : ℝ,
      0 ≤ mu ∧
      (∀ x ∈ S, -e x ≤ lam + mu * c x) ∧
      (∃ μ_opt : Measure X,
        IsSensingOptimalDist S e c C μ_opt ∧
        expectedSensingMetric e μ_opt = -(lam + mu * C) ∧
        (∃ x₁ x₂ : X, x₁ ∈ S ∧ x₂ ∈ S ∧
          ∀ᵐ x ∂μ_opt, x = x₁ ∨ x = x₂)) ∧
      (∀ μ' : Measure X, IsSensingOptimalDist S e c C μ' →
        expectedSensingMetric e μ' = -(lam + mu * C) ∧
        mu * (expectedResourceCost c μ' - C) = 0 ∧
        ∀ᵐ x ∂μ',
          x ∈ S ∧ -e x = lam + mu * c x ∧
            c x ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu ∧
            x ∈ optSliceSet S e c (c x)) := by
  classical
  rcases hSlater with ⟨x_a, hx_aS, hcx_a⟩
  let K : Set (ℝ × ℝ) := convexHull ℝ ((fun x ↦ (c x, e x)) '' S)
  have hK_comp : IsCompact K := (hS.image_of_continuousOn (hc.prodMk he)).convexHull
  have hK_conv : Convex ℝ K := convex_convexHull _ _
  let KC : Set (ℝ × ℝ) := K ∩ {p : ℝ × ℝ | p.1 ≤ C}
  have hKC_comp : IsCompact KC := hK_comp.inter_right (isClosed_le continuous_fst continuous_const)
  have hKC_ne : KC.Nonempty :=
    ⟨(c x_a, e x_a), subset_convexHull ℝ _ ⟨x_a, hx_aS, rfl⟩, hcx_a.le⟩
  obtain ⟨p_star, hp_star_mem, hp_star_min⟩ :=
    hKC_comp.exists_isMinOn hKC_ne continuous_snd.continuousOn
  let v_star : ℝ := p_star.2
  have hslope_conv : ∀ p ∈ K, p.1 < C → ∀ q ∈ K, C < q.1 →
      (v_star - q.2) / (q.1 - C) ≤ (p.2 - v_star) / (C - p.1) := by
    intro p hpK hpC q hqK hCq
    let d : ℝ := q.1 - p.1
    have hd_pos : 0 < d := by linarith
    have hd_ne : q.1 - p.1 ≠ 0 := hd_pos.ne'
    let t : ℝ := (q.1 - C) / d
    have ht0 : 0 ≤ t := div_nonneg (sub_pos.mpr hCq).le hd_pos.le
    have ht1 : 0 ≤ 1 - t := by
      have hle : t ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
      linarith
    have hsum1 : t + (1 - t) = 1 := by ring
    let r : ℝ × ℝ := t • p + (1 - t) • q
    have hrK : r ∈ K := hK_conv hpK hqK ht0 ht1 hsum1
    have hr1 : r.1 = C := by
      simp only [r, Prod.fst_add, Prod.smul_fst, smul_eq_mul, t, d]
      field_simp [hd_ne]
      ring
    have hv_le : v_star ≤ r.2 := hp_star_min ⟨hrK, hr1.le⟩
    have hr2 : r.2 = ((q.1 - C) * p.2 + (C - p.1) * q.2) / d := by
      simp only [r, Prod.snd_add, Prod.smul_snd, smul_eq_mul, t, d]
      field_simp [hd_ne]
      ring
    rw [hr2, le_div_iff₀ hd_pos] at hv_le
    rw [div_le_div_iff₀ (sub_pos.mpr hCq) (sub_pos.mpr hpC)]
    nlinarith
  let R : Set (ℝ × ℝ) := {p ∈ K | C < p.1}
  let slopes : Set ℝ := (fun p : ℝ × ℝ ↦ (v_star - p.2) / (p.1 - C)) '' R
  have hR_bdd : BddAbove slopes := by
    refine ⟨(e x_a - v_star) / (C - c x_a), ?_⟩
    rintro _ ⟨p, ⟨hpK, hCp⟩, rfl⟩
    exact hslope_conv (c x_a, e x_a) (subset_convexHull ℝ _ ⟨x_a, hx_aS, rfl⟩) hcx_a p hpK hCp
  let mu : ℝ := if R.Nonempty then max 0 (sSup slopes) else 0
  let lam : ℝ := -v_star - mu * C
  have hmu_nonneg : 0 ≤ mu := by
    dsimp only [mu]
    split_ifs
    · exact le_max_left 0 _
    · exact le_rfl
  have hupper_K : ∀ p ∈ K, -p.2 ≤ lam + mu * p.1 := by
    intro p hpK
    rcases le_or_gt p.1 C with hpC | hCp
    · have hv_le : v_star ≤ p.2 := hp_star_min ⟨hpK, hpC⟩
      rcases eq_or_lt_of_le hpC with hp_eq | hp_lt
      · rw [hp_eq]
        dsimp only [lam]
        linarith
      · have hmu_le : mu ≤ (p.2 - v_star) / (C - p.1) := by
          by_cases hR_ne : R.Nonempty
          · have hmu_eq : mu = max 0 (sSup slopes) := by dsimp only [mu]; split_ifs; rfl
            rw [hmu_eq]
            refine max_le (div_nonneg (sub_nonneg.mpr hv_le) (sub_pos.mpr hp_lt).le)
              (csSup_le (hR_ne.image _) ?_)
            rintro _ ⟨q, ⟨hqK, hCq⟩, rfl⟩
            exact hslope_conv p hpK hp_lt q hqK hCq
          · have hmu_eq : mu = 0 := by dsimp only [mu]; split_ifs; rfl
            rw [hmu_eq]
            exact div_nonneg (sub_nonneg.mpr hv_le) (sub_pos.mpr hp_lt).le
        rw [le_div_iff₀ (sub_pos.mpr hp_lt)] at hmu_le
        dsimp only [lam]
        linarith
    · have hR_ne : R.Nonempty := ⟨p, hpK, hCp⟩
      have hmu_eq : mu = max 0 (sSup slopes) := by dsimp only [mu]; split_ifs; rfl
      have hsl : (v_star - p.2) / (p.1 - C) ≤ mu := by
        rw [hmu_eq]
        exact (le_csSup hR_bdd ⟨p, ⟨hpK, hCp⟩, rfl⟩).trans (le_max_right 0 _)
      rw [div_le_iff₀ (sub_pos.mpr hCp)] at hsl
      dsimp only [lam]
      linarith
  have hupper_S : ∀ x ∈ S, -e x ≤ lam + mu * c x := fun x hxS ↦
    hupper_K (c x, e x) (subset_convexHull ℝ _ ⟨x, hxS, rfl⟩)
  have hcomp_star : mu * (p_star.1 - C) = 0 := by
    have h1 : -v_star ≤ lam + mu * p_star.1 := hupper_K p_star hp_star_mem.1
    have h2 : 0 ≤ mu * (p_star.1 - C) := by
      dsimp only [lam] at h1
      linarith
    have h3 : mu * (p_star.1 - C) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmu_nonneg
      (sub_nonpos.mpr hp_star_mem.2)
    exact le_antisymm h3 h2
  have hstar_line : -p_star.2 = lam + mu * C := by
    dsimp only [lam, v_star] at hcomp_star ⊢
    linarith
  obtain ⟨ι, _, w, x, hw₀, hw₁, hxS, hsum_c, hsum_e⟩ :=
    exists_finiteMixture_realizing_convexHull hp_star_mem.1
  let μ_raw : Measure X := ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (x i)
  have hraw_prob : IsProbabilityMeasure μ_raw := by
    constructor
    change (∑ i ∈ Finset.univ, ENNReal.ofReal (w i) • Measure.dirac (x i)) Set.univ = 1
    rw [measure_finset_sum_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw₀ i, hw₁, ENNReal.ofReal_one]
  have hraw_S : ∀ᵐ y ∂μ_raw, y ∈ S := by
    rw [ae_iff]
    change (∑ i ∈ Finset.univ, ENNReal.ofReal (w i) • Measure.dirac (x i)) Sᶜ = 0
    rw [measure_finset_sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply]
      simp [hxS i]
  have hraw_int_e : Integrable e μ_raw := by
    rw [show μ_raw = ∑ i ∈ Finset.univ, ENNReal.ofReal (w i) • Measure.dirac (x i) from rfl,
      integrable_finsetSum_measure]
    intro i _
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hraw_int_c : Integrable c μ_raw := by
    rw [show μ_raw = ∑ i ∈ Finset.univ, ENNReal.ofReal (w i) • Measure.dirac (x i) from rfl,
      integrable_finsetSum_measure]
    intro i _
    exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hraw_feas : IsSensingCostFeasible S e c C μ_raw :=
    (isSensingCostFeasible_iff S e c C μ_raw).mpr
      ⟨hraw_prob, hraw_S, hraw_int_e, hraw_int_c, hsum_c.trans_le hp_star_mem.2⟩
  have hraw_c_sum : ∑ i : ι, w i * c (x i) = p_star.1 := by
    change expectedResourceCost c μ_raw = p_star.1 at hsum_c
    rw [expectedResourceCost_def, show μ_raw = ∑ i ∈ Finset.univ,
      ENNReal.ofReal (w i) • Measure.dirac (x i) from rfl, integral_finsetSum_measure
      (fun i _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)] at hsum_c
    simpa only [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (hw₀ _)] using hsum_c
  have hraw_e_sum : ∑ i : ι, w i * e (x i) = p_star.2 := by
    change expectedSensingMetric e μ_raw = p_star.2 at hsum_e
    rw [expectedSensingMetric_def, show μ_raw = ∑ i ∈ Finset.univ,
      ENNReal.ofReal (w i) • Measure.dirac (x i) from rfl, integral_finsetSum_measure
      (fun i _ ↦ (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)] at hsum_e
    simpa only [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (hw₀ _)] using hsum_e
  have h_gap_sum : ∑ i : ι, w i * (e (x i) + lam + mu * c (x i)) = 0 := by
    have h_lam : (∑ i : ι, w i * lam) = lam := by rw [← Finset.sum_mul, hw₁, one_mul]
    have h_mu : (∑ i : ι, w i * (mu * c (x i))) = mu * p_star.1 := by
      simp_rw [mul_left_comm (w _) mu (c _), ← Finset.mul_sum, hraw_c_sum]
    simp_rw [mul_add, Finset.sum_add_distrib, hraw_e_sum, h_lam, h_mu]
    linarith [hcomp_star, hstar_line]
  have h_gap_nonneg : ∀ i : ι, 0 ≤ w i * (e (x i) + lam + mu * c (x i)) := fun i ↦
    mul_nonneg (hw₀ i) (by linarith [hupper_S (x i) (hxS i)])
  have h_line_active : ∀ i : ι, 0 < w i → -e (x i) = lam + mu * c (x i) := by
    intro i hi
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h_gap_nonneg j).mp h_gap_sum
      i (Finset.mem_univ i)
    have hgap0 : e (x i) + lam + mu * c (x i) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hi.ne'
    linarith
  have h_diff_sum : ∑ i : ι, w i * (c (x i) - p_star.1) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hraw_c_sum, hw₁, one_mul,
      sub_self]
  have h_lower_ex : ∃ i₁ : ι, 0 < w i₁ ∧ c (x i₁) ≤ p_star.1 := by
    by_contra hnot
    push Not at hnot
    have hpos_all : ∀ i : ι, 0 ≤ w i * (c (x i) - p_star.1) := by
      intro i
      rcases eq_or_lt_of_le (hw₀ i) with h0 | hp
      · rw [← h0, zero_mul]
      · exact mul_nonneg hp.le (sub_pos.mpr (hnot i hp)).le
    have hpos_i : ∃ i : ι, 0 < w i := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hw₀ i)
      linarith [hw₁]
    rcases hpos_i with ⟨i₀, hi₀⟩
    have hstrict : 0 < ∑ i : ι, w i * (c (x i) - p_star.1) :=
      Finset.sum_pos' (fun i _ ↦ hpos_all i)
        ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (sub_pos.mpr (hnot i₀ hi₀))⟩
    linarith
  have h_upper_ex : ∃ i₂ : ι, 0 < w i₂ ∧ p_star.1 ≤ c (x i₂) := by
    by_contra hnot
    push Not at hnot
    have hnonpos_all : ∀ i : ι, w i * (c (x i) - p_star.1) ≤ 0 := by
      intro i
      rcases eq_or_lt_of_le (hw₀ i) with h0 | hp
      · rw [← h0, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_neg.mpr (hnot i hp)).le
    have hpos_i : ∃ i : ι, 0 < w i := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hw₀ i)
      linarith [hw₁]
    rcases hpos_i with ⟨i₀, hi₀⟩
    have hsum_neg : ∑ i : ι, w i * (c (x i) - p_star.1) < 0 := by
      have hpos' : 0 < ∑ i : ι, -(w i * (c (x i) - p_star.1)) :=
        Finset.sum_pos' (fun i _ ↦ neg_nonneg.mpr (hnonpos_all i))
          ⟨i₀, Finset.mem_univ i₀,
            neg_pos.mpr (mul_neg_of_pos_of_neg hi₀ (sub_neg.mpr (hnot i₀ hi₀)))⟩
      rw [Finset.sum_neg_distrib] at hpos'
      linarith
    linarith
  rcases h_lower_ex with ⟨i₁, hw_i₁, hc_i₁⟩
  rcases h_upper_ex with ⟨i₂, hw_i₂, hc_i₂⟩
  have hline₁ : -e (x i₁) = lam + mu * c (x i₁) := h_line_active i₁ hw_i₁
  have hline₂ : -e (x i₂) = lam + mu * c (x i₂) := h_line_active i₂ hw_i₂
  have h_opt_all : ∀ μ' : Measure X, IsSensingCostFeasible S e c C μ' →
      v_star ≤ expectedSensingMetric e μ' := by
    intro μ' hμ'
    obtain ⟨hprob', hS', he', hc', hcost'⟩ := (isSensingCostFeasible_iff S e c C μ').mp hμ'
    have hmem' := expectedCostMetric_mem_convexHull_of_isCompact hS he hc hS' he' hc'
    exact hp_star_min ⟨hmem', hcost'⟩
  have h_cert_two : ∃ μ_opt : Measure X,
      IsSensingOptimalDist S e c C μ_opt ∧
      expectedSensingMetric e μ_opt = -(lam + mu * C) ∧
      ∃ x₁ x₂ : X, x₁ ∈ S ∧ x₂ ∈ S ∧ ∀ᵐ x ∂μ_opt, x = x₁ ∨ x = x₂ := by
    by_cases h_eq : c (x i₁) = c (x i₂)
    · have hc₁_eq : c (x i₁) = p_star.1 := le_antisymm hc_i₁ (h_eq ▸ hc_i₂)
      have he₁_eq : e (x i₁) = -(lam + mu * C) := by
        have : mu * (c (x i₁) - C) = 0 := hc₁_eq ▸ hcomp_star
        linarith
      have hfeas_dir : IsSensingCostFeasible S e c C (Measure.dirac (x i₁)) :=
        isSensingCostFeasible_dirac S e c (hxS i₁) (hc₁_eq.trans_le hp_star_mem.2)
      refine ⟨Measure.dirac (x i₁),
        (isSensingOptimalDist_iff S e c C (Measure.dirac (x i₁))).mpr ⟨hfeas_dir, fun μ' hμ' ↦ ?_⟩,
        ?_, x i₁, x i₁, hxS i₁, hxS i₁, ?_⟩
      · rw [expectedSensingMetric_dirac, he₁_eq, ← hstar_line, neg_neg]
        exact h_opt_all μ' hμ'
      · rw [expectedSensingMetric_dirac, he₁_eq]
      · rw [ae_dirac_eq]
        exact Filter.eventually_pure.mpr (Or.inl rfl)
    · have hlt : c (x i₁) < c (x i₂) := lt_of_le_of_ne (hc_i₁.trans hc_i₂) h_eq
      let μ₂ := twoPointMixtureMeasure (c (x i₁)) (c (x i₂)) p_star.1 (x i₁) (x i₂)
      have hprob₂ : IsProbabilityMeasure μ₂ :=
        isProbabilityMeasure_twoPointMixtureMeasure hlt hc_i₁ hc_i₂ (x i₁) (x i₂)
      have hS₂ : ∀ᵐ y ∂μ₂, y ∈ S := ae_mem_twoPointMixtureMeasure (hxS i₁) (hxS i₂)
      have hc₂ : expectedResourceCost c μ₂ = p_star.1 := by
        rw [expectedResourceCost_def,
          integral_twoPointMixtureMeasure hlt hc_i₁ hc_i₂ (x i₁) (x i₂) c,
          twoPointWeight₁_mul_add_twoPointWeight₂_mul hlt.ne p_star.1]
      have he₂ : expectedSensingMetric e μ₂ = -(lam + mu * C) := by
        rw [expectedSensingMetric_def,
          integral_twoPointMixtureMeasure hlt hc_i₁ hc_i₂ (x i₁) (x i₂) e]
        have h1 : e (x i₁) = -lam - mu * c (x i₁) := by linarith
        have h2 : e (x i₂) = -lam - mu * c (x i₂) := by linarith
        rw [h1, h2]
        have hsumw := twoPointWeight₁_add_twoPointWeight₂ hlt.ne p_star.1
        have hmeanw := twoPointWeight₁_mul_add_twoPointWeight₂_mul hlt.ne p_star.1
        calc
          twoPointWeight₁ (c (x i₁)) (c (x i₂)) p_star.1 * (-lam - mu * c (x i₁)) +
              twoPointWeight₂ (c (x i₁)) (c (x i₂)) p_star.1 * (-lam - mu * c (x i₂))
            = -lam * (twoPointWeight₁ (c (x i₁)) (c (x i₂)) p_star.1 +
                  twoPointWeight₂ (c (x i₁)) (c (x i₂)) p_star.1) -
                mu * (twoPointWeight₁ (c (x i₁)) (c (x i₂)) p_star.1 * c (x i₁) +
                  twoPointWeight₂ (c (x i₁)) (c (x i₂)) p_star.1 * c (x i₂)) := by ring
          _ = -(lam + mu * p_star.1) := by rw [hsumw, hmeanw]; ring
          _ = -(lam + mu * C) := by linarith [hcomp_star]
      have hfeas₂ : IsSensingCostFeasible S e c C μ₂ :=
        (isSensingCostFeasible_iff S e c C μ₂).mpr
          ⟨hprob₂, hS₂, integrable_twoPointMixtureMeasure _ _ _ _ _ e,
            integrable_twoPointMixtureMeasure _ _ _ _ _ c,
            hc₂.trans_le hp_star_mem.2⟩
      have hopt₂ : IsSensingOptimalDist S e c C μ₂ := by
        refine (isSensingOptimalDist_iff S e c C μ₂).mpr ⟨hfeas₂, fun μ' hμ' ↦ ?_⟩
        rw [he₂, ← hstar_line, neg_neg]
        exact h_opt_all μ' hμ'
      have hsupp₂ : ∀ᵐ y ∂μ₂, y = x i₁ ∨ y = x i₂ := by
        rw [ae_iff]
        change μ₂ ({y : X | y = x i₁ ∨ y = x i₂}ᶜ) = 0
        rw [show μ₂ = ENNReal.ofReal (twoPointWeight₁ (c (x i₁)) (c (x i₂)) p_star.1) •
            Measure.dirac (x i₁) +
          ENNReal.ofReal (twoPointWeight₂ (c (x i₁)) (c (x i₂)) p_star.1) •
            Measure.dirac (x i₂) from rfl,
          add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply, Measure.dirac_apply]
        simp
      exact ⟨μ₂, hopt₂, he₂, x i₁, x i₂, hxS i₁, hxS i₂, hsupp₂⟩
  rcases h_cert_two with ⟨μ_opt, hopt_opt, hval_opt, x₁, x₂, hx₁S, hx₂S, hsupp_opt⟩
  refine ⟨lam, mu, hmu_nonneg, hupper_S, ⟨μ_opt, hopt_opt, hval_opt, x₁, x₂, hx₁S, hx₂S,
    hsupp_opt⟩, fun μ' hμ' ↦ ?_⟩
  exact ae_mem_tangentContactSet_of_isSensingOptimalDist hmu_nonneg hupper_S
    ((isSensingOptimalDist_iff S e c C μ_opt).mp hopt_opt).1 hval_opt.le hμ'

/-- **Proposition 1 (Section 2, Eqs. (7)--(13), lines 119--178) on compact domains**:
without caller-supplied dual certificates, given `IsCompact S`, `S.Nonempty`, `ContinuousOn e S`,
`ContinuousOn c S`, and Slater condition `∃ x ∈ S, c x < C`:
1. If $C \in \widetilde{\mathcal{G}}$ (Case 1), a Dirac distribution supported on
   $\mathcal{S}_{\mathrm{opt}}(C)$ is sensing-optimal.
2. If $\xi_{\max} \le C$ where $\xi_{\max} = \max \widetilde{\mathcal{G}}$ (Case 2), a Dirac
   distribution supported on $\mathcal{S}_{\mathrm{opt}}(\xi_{\max})$ is sensing-optimal.
3. If $C \notin \widetilde{\mathcal{G}}$ and $C < \xi_{\max}$ (Case 3), there exists a
   supporting tangent pair $(\lambda, \mu_0)$ with `IsSupportingLine` on $\widetilde{\mathcal{G}}$
   and an at-most-2-point optimal mixture $\mu^*$ on $S$, and every sensing-optimal $\mu'$ on $S$
   lies $\mu'$-a.e. in $\mathcal{S}_{\mathrm{opt}}(c(x))$ with $c(x) \in \mathcal{S}[\tilde{g}, C]$.
-/
theorem proposition_1_of_isCompact [MeasurableSingletonClass X]
    {S : Set X} {e c : X → ℝ} {C : ℝ} (hS : IsCompact S) (hSne : S.Nonempty)
    (he : ContinuousOn e S) (hc : ContinuousOn c S) (hSlater : ∃ x ∈ S, c x < C) :
    (C ∈ scalarizedDomain S e c →
      ∃ x₀ ∈ optSliceSet S e c C, IsSensingOptimalDist S e c C (Measure.dirac x₀)) ∧
    (∀ ξ_max : ℝ, IsGreatest (scalarizedDomain S e c) ξ_max → ξ_max ≤ C →
      ∃ x_max ∈ optSliceSet S e c ξ_max, IsSensingOptimalDist S e c C (Measure.dirac x_max)) ∧
    (C ∉ scalarizedDomain S e c →
      ∀ ξ_max : ℝ, IsGreatest (scalarizedDomain S e c) ξ_max → C < ξ_max →
      ∃ lam mu : ℝ,
        0 ≤ mu ∧
        (∀ x ∈ S, -e x ≤ lam + mu * c x) ∧
        IsSupportingLine (paretoFrontFn S e c) (scalarizedDomain S e c) C lam mu ∧
        (∃ μ_opt : Measure X,
          IsSensingOptimalDist S e c C μ_opt ∧
          ∃ x₁ x₂ : X, x₁ ∈ S ∧ x₂ ∈ S ∧ ∀ᵐ x ∂μ_opt, x = x₁ ∨ x = x₂) ∧
        (∀ μ' : Measure X, IsSensingOptimalDist S e c C μ' →
          expectedSensingMetric e μ' = -(lam + mu * C) ∧
          mu * (expectedResourceCost c μ' - C) = 0 ∧
          ∀ᵐ x ∂μ',
            x ∈ S ∧ -e x = lam + mu * c x ∧
              c x ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c) lam mu ∧
              x ∈ optSliceSet S e c (c x))) := by
  refine ⟨fun hC ↦ ?_, fun ξ_max hmax hle ↦ ?_, fun hnotC ξ_max hmax hlt ↦ ?_⟩
  · rcases (mem_scalarizedDomain_iff S e c C).mp hC with ⟨x₀, hx₀S, hcx₀, lam, hlam, hopt₀⟩
    have hslice : x₀ ∈ optSliceSet S e c C := mem_optSliceSet_of_isScalarizedOpt hopt₀ hcx₀
    have hsupp : ∀ᵐ x ∂Measure.dirac x₀, x ∈ optSliceSet S e c C := by
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.mpr hslice
    exact ⟨x₀, hslice, isSensingOptimalDist_of_mem_scalarizedDomain
      hC Measure.dirac.isProbabilityMeasure hsupp⟩
  · rcases (mem_scalarizedDomain_iff S e c ξ_max).mp hmax.1 with
      ⟨x_max, hx_max_S, hcx_max, lam, hlam, hopt_max⟩
    obtain ⟨x_unc, hx_unc_S, hopt_unc, hmax_unc⟩ :=
      exists_isGreatest_scalarizedDomain_of_isCompact hS hSne he hc
    have hξ_eq : ξ_max = c x_unc := hmax.unique hmax_unc
    have hslice_unc : x_unc ∈ optSliceSet S e c ξ_max :=
      mem_optSliceSet_of_isScalarizedOpt hopt_unc hξ_eq.symm
    have hsupp : ∀ᵐ x ∂Measure.dirac x_unc, x ∈ optSliceSet S e c (c x_unc) := by
      rw [ae_dirac_eq]
      exact Filter.eventually_pure.mpr (hξ_eq ▸ hslice_unc)
    exact ⟨x_unc, hslice_unc, isSensingOptimalDist_of_ge_max_scalarizedDomain hopt_unc
      (hξ_eq ▸ hle) Measure.dirac.isProbabilityMeasure hsupp⟩
  · obtain ⟨lam, mu, hmu, hupper, ⟨μ_opt, hopt_opt, hval_opt, x₁, x₂, hx₁S, hx₂S, hsupp_opt⟩,
      hnec⟩ := exists_dual_line_and_isSensingOptimalDist_of_isCompact hS he hc hSlater
    have h_line : IsSupportingLine (paretoFrontFn S e c) (scalarizedDomain S e c) C lam mu := by
      refine (isSupportingLine_iff _ _ _ _ _).mpr ⟨hmu, ?_, ?_⟩
      · intro ξ hξ
        rcases (mem_scalarizedDomain_iff S e c ξ).mp hξ with ⟨x, hxS, rfl, _, _, hopt⟩
        rw [paretoFrontFn_eq_of_isScalarizedOpt hopt]
        exact hupper x hxS
      · obtain ⟨_, hcomp_opt, hae_opt⟩ := hnec μ_opt hopt_opt
        obtain ⟨hprob_opt, _, _, hc_opt, hcost_opt⟩ :=
          (isSensingCostFeasible_iff S e c C μ_opt).mp
            ((isSensingOptimalDist_iff S e c C μ_opt).mp hopt_opt).1
        have h_lower : ∃ ξ₁ ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c)
            lam mu, ξ₁ ≤ C := by
          by_contra hnot
          push Not at hnot
          have hae_gt : ∀ᵐ x ∂μ_opt, C < c x := hae_opt.mono fun x hx ↦ hnot (c x) hx.2.2.1
          have hae_nn : (0 : X → ℝ) ≤ᵐ[μ_opt] fun x ↦ c x - C :=
            hae_gt.mono fun _ hx ↦ (sub_pos.mpr hx).le
          have hint_sub : Integrable (fun x ↦ c x - C) μ_opt := hc_opt.sub (integrable_const C)
          have hint_le : (∫ x, (c x - C) ∂μ_opt) ≤ 0 := by
            change (∫ x, (c x - (fun _ ↦ C) x) ∂μ_opt) ≤ 0
            rw [integral_sub hc_opt (integrable_const C), integral_const,
              probReal_univ, one_smul]
            rw [expectedResourceCost_def] at hcost_opt
            linarith
          have hint_zero : (∫ x, (c x - C) ∂μ_opt) = 0 :=
            le_antisymm hint_le (integral_nonneg_of_ae hae_nn)
          have hae_zero : (fun x ↦ c x - C) =ᵐ[μ_opt] 0 :=
            (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_sub).mp hint_zero
          obtain ⟨x, hx_gt, hx_zero⟩ := (hae_gt.and hae_zero).exists
          simp only [Pi.zero_apply] at hx_zero
          linarith
        have h_upper : ∃ ξ₂ ∈ tangentContactSet (paretoFrontFn S e c) (scalarizedDomain S e c)
            lam mu, C ≤ ξ₂ := by
          rcases eq_or_lt_of_le hmu with rfl | hmu_pos
          · obtain ⟨x_unc, hx_unc_S, hopt_unc, hmax_unc⟩ :=
              exists_isGreatest_scalarizedDomain_of_isCompact hS hSne he hc
            have hξ_eq : c x_unc = ξ_max := hmax_unc.unique hmax
            obtain ⟨y, hyS, hy_neg, _, _⟩ := hae_opt.exists
            have hy_eq : e y = -lam := by linarith
            have h_unc_le : e x_unc ≤ e y := by
              have h := ((isScalarizedOpt_iff S e c 0 x_unc).mp hopt_unc).2 y hyS
              rw [scalarizedObj_def, scalarizedObj_def, zero_mul, zero_mul, add_zero, add_zero] at h
              exact h
            have h_unc_up : -e x_unc ≤ lam := by
              simpa only [zero_mul, add_zero] using hupper x_unc hx_unc_S
            have h_unc_eq : -paretoFrontFn S e c (c x_unc) = lam + 0 * c x_unc := by
              rw [paretoFrontFn_eq_of_isScalarizedOpt hopt_unc, zero_mul, add_zero]
              linarith
            exact ⟨c x_unc, (mem_tangentContactSet_iff _ _ _ _ _).mpr ⟨hmax_unc.1, h_unc_eq⟩,
              (hξ_eq ▸ hlt).le⟩
          · have hcost_eq : expectedResourceCost c μ_opt = C := by
              rcases mul_eq_zero.mp hcomp_opt with h0 | hsub0
              · exact absurd h0 hmu_pos.ne'
              · exact sub_eq_zero.mp hsub0
            by_contra hnot
            push Not at hnot
            have hae_lt : ∀ᵐ x ∂μ_opt, c x < C := hae_opt.mono fun x hx ↦ hnot (c x) hx.2.2.1
            have hae_nn : (0 : X → ℝ) ≤ᵐ[μ_opt] fun x ↦ C - c x :=
              hae_lt.mono fun _ hx ↦ (sub_pos.mpr hx).le
            have hint_sub : Integrable (fun x ↦ C - c x) μ_opt := (integrable_const C).sub hc_opt
            have hint_eq : (∫ x, (C - c x) ∂μ_opt) = 0 := by
              change (∫ x, ((fun _ ↦ C) x - c x) ∂μ_opt) = 0
              rw [integral_sub (integrable_const C) hc_opt, integral_const,
                probReal_univ, one_smul]
              rw [expectedResourceCost_def] at hcost_eq
              linarith
            have hae_zero : (fun x ↦ C - c x) =ᵐ[μ_opt] 0 :=
              (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_sub).mp hint_eq
            obtain ⟨x, hx_lt, hx_zero⟩ := (hae_lt.and hae_zero).exists
            simp only [Pi.zero_apply] at hx_zero
            linarith
        rcases h_lower with ⟨ξ₁, hξ₁, h₁C⟩
        rcases h_upper with ⟨ξ₂, hξ₂, hC₂⟩
        exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, h₁C, hC₂⟩
    exact ⟨lam, mu, hmu, hupper, h_line, ⟨μ_opt, hopt_opt, x₁, x₂, hx₁S, hx₂S, hsupp_opt⟩, hnec⟩

/-- **Proposition 1 Conditional Disintegration on Compact Domains (Eqs. (7)--(8), lines
120--131)**: on a standard Borel space under `IsCompact S`, `ContinuousOn e S`, `ContinuousOn c S`,
`Measurable c`, and Slater regularity `∃ x ∈ S, c x < C`, EVERY sensing-optimal distribution `μ'`
reconstructs as `condInputKernel c μ' ∘ₘ (μ'.map c) = μ'` with conditional fibers supported a.e.
on $\mathcal{S}_{\mathrm{opt}}(S, e, c, \xi)$. -/
theorem proposition_1_disintegration_of_isCompact [StandardBorelSpace X] [Nonempty X]
    {S : Set X} {e c : X → ℝ} {C : ℝ} (hS : IsCompact S)
    (he : ContinuousOn e S) (hc : ContinuousOn c S) (hc_meas : Measurable c)
    (hSlater : ∃ x ∈ S, c x < C) {μ' : Measure X} [IsProbabilityMeasure μ']
    (hopt' : IsSensingOptimalDist S e c C μ') :
    condInputKernel c μ' ∘ₘ (μ'.map c) = μ' ∧
      ∀ᵐ ξ ∂(μ'.map c), ∀ᵐ x ∂(condInputKernel c μ' ξ), x ∈ optSliceSet S e c ξ := by
  obtain ⟨_, _, _, _, _, hnec⟩ :=
    exists_dual_line_and_isSensingOptimalDist_of_isCompact hS he hc hSlater
  have hsupp : ∀ᵐ x ∂μ', x ∈ optSliceSet S e c (c x) :=
    (hnec μ' hopt').2.2.mono fun _ hx ↦ hx.2.2.2
  exact ⟨condInputKernel_comp_map hc_meas μ',
    ae_condInputKernel_mem_optSliceSet hc_meas hsupp⟩

end CompactExistenceProposition1

end Papers.arxiv_2308_14336
