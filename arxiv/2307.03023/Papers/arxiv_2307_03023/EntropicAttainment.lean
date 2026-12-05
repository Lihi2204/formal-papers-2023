module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v1,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03023.SchroedingerIteration

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.TietzeExtension
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence

/-!
# Entropic Strong Duality, Plan Uniqueness, and Schrödinger Potentials

This module completes the Section 2 entropic multi-marginal optimal transport theory from Nenna
and Pegon (2024, `arXiv:2307.03023v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Primal attainment and uniqueness (`existsUnique_isMinOn_motEps`, `\label{MEOTpb}`)**:
  for `0 < ε` and compactly supported marginals with `c` continuous on `Set.univ.pi K`, `(MOT_ε)`
  attains its minimum at a unique multi-marginal coupling `γ_ε`.
* **Existence and continuous representatives of Schrödinger potentials (`\label{eq:structure}`,
  `\label{eq:veps-rewritten}`, `\label{eq:Ssystem}`)**: Sinkhorn softmin iteration
  (`Papers.«arxiv-2307.03023».SchroedingerIteration`) yields bounded continuous Schrödinger
  potentials `φ` (`exists_continuous_isSchroedingerPotential`) solving the Schrödinger system
  everywhere on `K i`, attaining `(MD_ε)` and `(MD_ε')`, and generating `γ_ε`.
* **Strong entropic duality (`entropicDual_eq_motEps`, `entropicDualLSE_eq_motEps`)**:
  `entropicDual c ε μ = entropicDualLSE c ε μ = motEps c ε μ`.
* **A.e.-uniqueness up to additive constants & continuous representatives**:
  `exists_ae_eq_const_sum_zero_of_ae_sum_eq_zero`,
  `exists_ae_eq_add_const_of_isSchroedingerPotential`,
  `exists_ae_eq_add_const_of_entropicDualLSE_eq`,
  `exists_ae_eq_add_const_of_entropicDual_eq`, and
  `exists_continuous_ae_eq_of_isSchroedingerPotential`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2307_03023

/-! ### KL Divergence Pushforward Invariance & Compact-Subtype Reduction -/

section KLInvarianceAndSubtype

/-- Relative entropy is invariant under pushforward by a `MeasurableEmbedding`. -/
theorem klDiv_map_measurableEmbedding {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {e : α → β} (he : MeasurableEmbedding e) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map e) (ν.map e) = InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le (μ := μ) (ν := ν) he.measurable) ?_
  rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf_meas ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  let g : β → ℝ := Function.extend e f (fun _ ↦ 0)
  have hg_meas : Measurable g := he.measurable_extend hf_meas measurable_const
  have hge : ∀ a : α, g (e a) = f a := he.injective.extend_apply f (fun _ ↦ 0)
  have hg_bdd : ∃ C', ∀ b : β, |g b| ≤ C' := by
    refine ⟨max C 0, fun b ↦ ?_⟩
    by_cases hb : b ∈ Set.range e
    · rcases hb with ⟨a, rfl⟩
      rw [hge a]
      exact (hC a).trans (le_max_left C 0)
    · simp [g, Function.extend_apply' _ _ _ hb]
  have hint1 : ∫ b, g b ∂(μ.map e) = ∫ a, f a ∂μ := by
    rw [he.integral_map]
    simp_rw [hge]
  have hint2 : ∫ b, (Real.exp (g b) - 1) ∂(ν.map e) = ∫ a, (Real.exp (f a) - 1) ∂ν := by
    rw [he.integral_map]
    simp_rw [hge]
  rw [← hint1, ← hint2,
    TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one (μ := μ.map e) (ν := ν.map e)]
  exact le_iSup_of_le g (le_iSup_of_le hg_meas (le_iSup_of_le hg_bdd le_rfl))

private abbrev compEmb {ι : Type*} {X : ι → Type*} (K : ∀ i, Set (X i)) :
    (∀ i, K i) → (∀ i, X i) :=
  fun y i ↦ (y i : X i)

private theorem range_compEmb {ι : Type*} {X : ι → Type*} (K : ∀ i, Set (X i)) :
    Set.range (compEmb K) = Set.univ.pi K := by
  ext x
  simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun ⟨y, hy⟩ i ↦ hy ▸ (y i).2, fun hx ↦ ⟨fun i ↦ ⟨x i, hx i⟩, rfl⟩⟩

private theorem continuous_comp_compEmb {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {K : ∀ i, Set (X i)} {c : (∀ i, X i) → ℝ}
    (hc : ContinuousOn c (Set.univ.pi K)) :
    Continuous (c ∘ compEmb K) :=
  (continuousOn_iff_continuous_domRestrict.1 hc).comp
    ((continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk
      fun y i _ ↦ (y i).2)

private theorem spliceCoord_self' {m : ℕ} {X : Fin m → Type*} (i : Fin m) (x_i : X i)
    (y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1) :
    spliceCoord i x_i y_minus i = x_i :=
  dite_eq_left (rfl : i = i)

private theorem spliceCoord_of_ne' {m : ℕ} {X : Fin m → Type*} {i j : Fin m} (hji : j ≠ i)
    (x_i : X i) (y_minus : ∀ k : {k : Fin m // k ≠ i}, X k.1) :
    spliceCoord i x_i y_minus j = y_minus ⟨j, hji⟩ :=
  dite_eq_right hji

private theorem measurable_spliceCoord_fix {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] (i : Fin m) (x_i : X i) :
    Measurable (fun x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
      spliceCoord i x_i x_minus) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    have : (fun x_minus : ∀ k : {k : Fin m // k ≠ j}, X k.1 ↦
        spliceCoord j x_i x_minus j) = fun _ ↦ x_i :=
      funext fun _ ↦ spliceCoord_self' j x_i _
    rw [this]; exact measurable_const
  · have : (fun x_minus : ∀ k : {k : Fin m // k ≠ i}, X k.1 ↦
        spliceCoord i x_i x_minus j) = fun x_minus ↦ x_minus ⟨j, hji⟩ :=
      funext fun x_minus ↦ spliceCoord_of_ne' hji x_i x_minus
    rw [this]; exact measurable_pi_apply (⟨j, hji⟩ : {k : Fin m // k ≠ i})

private theorem measurableEmbedding_compEmb {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) :
    MeasurableEmbedding (compEmb K) := by
  have : Countable ι := Finite.to_countable
  have hinj : Function.Injective (compEmb K) :=
    fun _ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i)
  have hrange : Set.range (compEmb K) = Set.univ.pi K := range_compEmb K
  have hrange_meas : MeasurableSet (Set.univ.pi K) :=
    MeasurableSet.univ_pi fun i ↦ (hK i).measurableSet
  have hle : (inferInstance : MeasurableSpace (∀ i, K i)) ≤
      MeasurableSpace.comap (compEmb K) inferInstance := by
    refine iSup_le fun i s hs ↦ ?_
    rcases hs with ⟨A, hA, rfl⟩
    have hA_img : MeasurableSet ((Subtype.val : K i → X i) '' A) :=
      (MeasurableEmbedding.subtype_coe (hK i).measurableSet).measurableSet_image.2 hA
    refine ⟨Function.eval i ⁻¹' ((Subtype.val : K i → X i) '' A),
      measurable_pi_apply i hA_img, ?_⟩
    ext y
    simp only [Set.mem_preimage]
    change ((y i : X i) ∈ (Subtype.val : K i → X i) '' A) ↔ y i ∈ A
    exact Subtype.val_injective.mem_set_image
  exact ⟨hinj, Measurable.of_eval fun i ↦
    continuous_subtype_val.measurable.comp (measurable_pi_apply i), fun s hs ↦ by
      rcases hle s hs with ⟨t, ht, hts⟩
      rw [← hts, Set.image_preimage_eq_inter_range, hrange]
      exact ht.inter hrange_meas⟩

private theorem map_comap_eq_self {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (K : Set X) (hK : IsCompact K)
    (hμK : μ Kᶜ = 0) :
    (μ.comap (Subtype.val : K → X)).map Subtype.val = μ := by
  rw [map_comap_subtype_coe hK.measurableSet, Measure.restrict_eq_self_of_ae_mem hμK]

private theorem isProb_comap {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (K : Set X) (hK : IsCompact K) (hμK : μ Kᶜ = 0) :
    IsProbabilityMeasure (μ.comap (Subtype.val : K → X)) where
  measure_univ := by
    have h1 : ((μ.comap (Subtype.val : K → X)).map Subtype.val) Set.univ = 1 := by
      rw [map_comap_eq_self K hK hμK, measure_univ]
    rwa [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ] at h1

private theorem isMultiCoupling_map_compEmb {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    (hμK : ∀ i, μ i (K i)ᶜ = 0) {γK : Measure (∀ i, K i)}
    (hγK : TauCeti.Measure.IsMultiCoupling γK fun i ↦ (μ i).comap (Subtype.val : K i → X i)) :
    TauCeti.Measure.IsMultiCoupling (γK.map (compEmb K)) μ := by
  refine ⟨fun i ↦ ?_⟩
  rw [Measure.map_map (measurable_pi_apply i) (measurableEmbedding_compEmb hK).measurable,
    show Function.eval i ∘ compEmb K = (Subtype.val : K i → X i) ∘ Function.eval i from rfl,
    ← Measure.map_map continuous_subtype_val.measurable (measurable_pi_apply i),
    hγK.marginal_eq i, map_comap_eq_self (K i) (hK i) (hμK i)]

private theorem map_pi_comap {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    (Measure.pi fun i ↦ (μ i).comap (Subtype.val : K i → X i)).map (compEmb K) =
      Measure.pi μ := by
  have : ∀ i, IsProbabilityMeasure ((μ i).comap (Subtype.val : K i → X i)) :=
    fun i ↦ isProb_comap (K i) (hK i) (hμK i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurableEmbedding_compEmb hK).measurable (MeasurableSet.univ_pi hs),
    show compEmb K ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ (Subtype.val : K i → X i) ⁻¹' s i) by ext y; rfl,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply continuous_subtype_val.measurable (hs i),
    map_comap_eq_self (K i) (hK i) (hμK i)]

private theorem isMultiCoupling_comap {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    (hμK : ∀ i, μ i (K i)ᶜ = 0) {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    (γ.comap (compEmb K)).map (compEmb K) = γ ∧
      TauCeti.Measure.IsMultiCoupling (γ.comap (compEmb K))
        (fun i ↦ (μ i).comap (Subtype.val : K i → X i)) := by
  have hemb := measurableEmbedding_compEmb hK
  have hγK : γ (Set.univ.pi K)ᶜ = 0 :=
    measure_compl_univ_pi_eq_zero_of_isMultiCoupling hγ (fun i ↦ (hK i).measurableSet) hμK
  have hmap : (γ.comap (compEmb K)).map (compEmb K) = γ := by
    rw [hemb.map_comap, range_compEmb, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hγK)]
  refine ⟨hmap, ⟨fun i ↦ (MeasurableEmbedding.subtype_coe (hK i).measurableSet).map_injective ?_⟩⟩
  rw [Measure.map_map continuous_subtype_val.measurable (measurable_pi_apply i),
    show (Subtype.val : K i → X i) ∘ Function.eval i = Function.eval i ∘ compEmb K from rfl,
    ← Measure.map_map (measurable_pi_apply i) hemb.measurable,
    hmap, hγ.marginal_eq i, map_comap_eq_self (K i) (hK i) (hμK i)]

end KLInvarianceAndSubtype

/-! ### Existence and Uniqueness of the Optimal Entropic Plan -/

section PrimalEntropicAttainment

private theorem lowerSemicontinuous_ennreal_const_mul {α : Type*} [TopologicalSpace α]
    {a : ℝ≥0∞} (ha : a ≠ ⊤) {f : α → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ a * f x) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using lowerSemicontinuous_const
  · intro x b hb
    have hlt : b / a < f x := by
      rwa [ENNReal.div_lt_iff (Or.inl ha0) (Or.inl ha), mul_comm]
    refine (hf x (b / a) hlt).mono fun y hy ↦ ?_
    change b / a < f y at hy
    change b < a * f y
    rwa [ENNReal.div_lt_iff (Or.inl ha0) (Or.inl ha), mul_comm] at hy

/-- Uniqueness of the optimal entropic plan solving `(MOT_ε)` (`\label{MEOTpb}`):
any two minimizers with finite entropy agree as measures. -/
theorem eq_of_isMinOn_motEps {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {γ₁ γ₂ : Measure (∀ i, X i)}
    (hγ₁ : TauCeti.Measure.IsMultiCoupling γ₁ μ)
    (hkl₁ : InformationTheory.klDiv γ₁ (Measure.pi μ) ≠ ⊤)
    (hmin₁ : ∫ x, c x ∂γ₁ + ε * (InformationTheory.klDiv γ₁ (Measure.pi μ)).toReal =
      motEps c ε μ)
    (hγ₂ : TauCeti.Measure.IsMultiCoupling γ₂ μ)
    (hkl₂ : InformationTheory.klDiv γ₂ (Measure.pi μ) ≠ ⊤)
    (hmin₂ : ∫ x, c x ∂γ₂ + ε * (InformationTheory.klDiv γ₂ (Measure.pi μ)).toReal =
      motEps c ε μ) :
    γ₁ = γ₂ := by
  by_contra hne
  have h1 : IsProbabilityMeasure γ₁ := hγ₁.isProbabilityMeasure 0
  have h2 : IsProbabilityMeasure γ₂ := hγ₂.isProbabilityMeasure 0
  have hc₁ : Integrable c γ₁ := integrable_of_continuousOn_support hK hμK hc hγ₁
  have hc₂ : Integrable c γ₂ := integrable_of_continuousOn_support hK hμK hc hγ₂
  let a : ℝ≥0 := 2⁻¹
  have ha0 : 0 < a := by norm_num [a]
  have ha_sum : a + a = 1 := by norm_num [a]
  let γm : Measure (∀ i, X i) := a • γ₁ + a • γ₂
  have hγm : TauCeti.Measure.IsMultiCoupling γm μ := by
    refine ⟨fun i ↦ ?_⟩
    rw [show γm = a • γ₁ + a • γ₂ from rfl,
      Measure.map_add (a • γ₁) (a • γ₂) (measurable_pi_apply i),
      Measure.map_smul a (measurable_pi_apply i).aemeasurable,
      Measure.map_smul a (measurable_pi_apply i).aemeasurable,
      hγ₁.marginal_eq i, hγ₂.marginal_eq i, ← add_smul, ha_sum, one_smul]
  have hkl_lt : InformationTheory.klDiv γm (Measure.pi μ) <
      (a : ℝ≥0∞) * InformationTheory.klDiv γ₁ (Measure.pi μ) +
        (a : ℝ≥0∞) * InformationTheory.klDiv γ₂ (Measure.pi μ) :=
    TauCeti.klDiv_smul_add_smul_lt ha0 ha0 ha_sum hkl₁ hkl₂ hne
  have hrhs_ne1 : (a : ℝ≥0∞) * InformationTheory.klDiv γ₁ (Measure.pi μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₁
  have hrhs_ne2 : (a : ℝ≥0∞) * InformationTheory.klDiv γ₂ (Measure.pi μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₂
  have hrhs_ne : (a : ℝ≥0∞) * InformationTheory.klDiv γ₁ (Measure.pi μ) +
      (a : ℝ≥0∞) * InformationTheory.klDiv γ₂ (Measure.pi μ) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hrhs_ne1, hrhs_ne2⟩
  have hkl_m_ne : InformationTheory.klDiv γm (Measure.pi μ) ≠ ⊤ :=
    ne_top_of_lt (lt_trans hkl_lt hrhs_ne.lt_top)
  have hkl_real_lt : (InformationTheory.klDiv γm (Measure.pi μ)).toReal <
      (2⁻¹ : ℝ) * (InformationTheory.klDiv γ₁ (Measure.pi μ)).toReal +
        (2⁻¹ : ℝ) * (InformationTheory.klDiv γ₂ (Measure.pi μ)).toReal := by
    have hto := ENNReal.toReal_strict_mono hrhs_ne hkl_lt
    rw [ENNReal.toReal_add hrhs_ne1 hrhs_ne2, ENNReal.toReal_mul, ENNReal.toReal_mul] at hto
    simpa [a] using hto
  have hint_m : ∫ x, c x ∂γm = (2⁻¹ : ℝ) * ∫ x, c x ∂γ₁ + (2⁻¹ : ℝ) * ∫ x, c x ∂γ₂ := by
    change ∫ x, c x ∂(((a : ℝ≥0∞) • γ₁) + ((a : ℝ≥0∞) • γ₂)) = _
    rw [integral_add_measure (hc₁.smul_measure ENNReal.coe_ne_top)
        (hc₂.smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure]
    simp [a, smul_eq_mul]
  have hle := motEps_le_of_isMultiCoupling_of_continuousOn hK hμK hc hε.le hγm hkl_m_ne
  rw [hint_m] at hle
  nlinarith

/-- Existence of an optimal entropic plan solving `(MOT_ε)` (`\label{MEOTpb}`) when `0 < ε` and
`c` is continuous on compact marginal supports `Set.univ.pi K`. -/
theorem exists_isMinOn_motEps {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ_ε : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ_ε μ ∧
      Integrable c γ_ε ∧
      InformationTheory.klDiv γ_ε (Measure.pi μ) ≠ ⊤ ∧
      ∫ x, c x ∂γ_ε + ε * (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal = motEps c ε μ := by
  let _ : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (hK i)
  have : ∀ i, SecondCountableTopology (K i) := fun i ↦ inferInstance
  have : ∀ i, IsProbabilityMeasure ((μ i).comap (Subtype.val : K i → X i)) :=
    fun i ↦ isProb_comap (K i) (hK i) (hμK i)
  let emb := compEmb K
  have hemb := measurableEmbedding_compEmb hK
  let ν : ∀ i, Measure (K i) := fun i ↦ (μ i).comap (Subtype.val : K i → X i)
  let νp : ∀ i, ProbabilityMeasure (K i) := fun i ↦ ⟨ν i, inferInstance⟩
  let cK : (∀ i, K i) → ℝ := c ∘ emb
  have hcK : Continuous cK := continuous_comp_compEmb hc
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcK.continuousOn
  let M : ℝ := max 0 B
  have hcKM_nn : ∀ y, 0 ≤ cK y + M := fun y ↦ by
    have hBy : |cK y| ≤ B := by simpa [Real.norm_eq_abs] using hB y (Set.mem_univ y)
    linarith [neg_abs_le (cK y), le_max_right 0 B]
  let cB : BoundedContinuousFunction (∀ i, K i) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun y ↦ cK y + M, hcK.add continuous_const⟩
  let νProd : ProbabilityMeasure (∀ i, K i) := ProbabilityMeasure.pi νp
  have hνProd_eq : (νProd : Measure (∀ i, K i)) = Measure.pi ν := by
    rw [ProbabilityMeasure.toMeasure_pi]
    rfl
  let F : ProbabilityMeasure (∀ i, K i) → ℝ≥0∞ := fun π ↦
    ENNReal.ofReal (∫ y, cB y ∂(π : Measure (∀ i, K i))) +
      ENNReal.ofReal ε * InformationTheory.klDiv (π : Measure (∀ i, K i))
        (νProd : Measure (∀ i, K i))
  have hF_lsc : LowerSemicontinuous F := by
    have hc1 : Continuous fun π : ProbabilityMeasure (∀ i, K i) ↦
        ENNReal.ofReal (∫ y, cB y ∂(π : Measure (∀ i, K i))) :=
      ENNReal.continuous_ofReal.comp
        (MeasureTheory.ProbabilityMeasure.continuous_integral_boundedContinuousFunction cB)
    have hkl_lsc : LowerSemicontinuous fun π : ProbabilityMeasure (∀ i, K i) ↦
        InformationTheory.klDiv (π : Measure (∀ i, K i)) (νProd : Measure (∀ i, K i)) :=
      TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
        (continuous_id.prodMk (continuous_const (y := νProd)))
    exact hc1.lowerSemicontinuous.add
      (lowerSemicontinuous_ennreal_const_mul ENNReal.ofReal_ne_top hkl_lsc)
  let S : Set (ProbabilityMeasure (∀ i, K i)) :=
    {π | TauCeti.Measure.IsMultiCoupling (π : Measure (∀ i, K i)) ν}
  have hpi_mem : νProd ∈ S := by
    change TauCeti.Measure.IsMultiCoupling (νProd : Measure (∀ i, K i)) ν
    rw [hνProd_eq]
    exact TauCeti.Measure.isMultiCoupling_pi ν
  have hS_ne : S.Nonempty := ⟨νProd, hpi_mem⟩
  have hS_comp : IsCompact S := by
    have htight : ∀ i, IsTightMeasureSet {(νp i : Measure (K i))} := fun i ↦
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun _ _ ↦
        ⟨Set.univ, isCompact_univ, by simp⟩
    exact TauCeti.isCompact_setOfPred_isMultiCoupling htight
  obtain ⟨π₀, hπ₀S, hπ₀_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hS_ne hS_comp (hF_lsc.lowerSemicontinuousOn S)
  have hπ₀_coup : TauCeti.Measure.IsMultiCoupling (π₀ : Measure (∀ i, K i)) ν := hπ₀S
  have hpi_fin : F νProd < ⊤ := by
    dsimp only [F]
    have hkl0 : InformationTheory.klDiv
        (νProd : Measure (∀ i, K i)) (νProd : Measure (∀ i, K i)) = 0 := by simp
    rw [hkl0, mul_zero, add_zero]
    exact ENNReal.ofReal_lt_top
  have hF_lt_top : F π₀ < ⊤ := (hπ₀_min hpi_mem).trans_lt hpi_fin
  have hkl_π₀_ne :
      InformationTheory.klDiv (π₀ : Measure (∀ i, K i)) (Measure.pi ν) ≠ ⊤ := by
    intro htop
    have hprod_top : ENNReal.ofReal ε *
        InformationTheory.klDiv (π₀ : Measure (∀ i, K i)) (νProd : Measure (∀ i, K i)) = ⊤ := by
      rw [hνProd_eq, htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hε).ne']
    have : F π₀ = ⊤ := by simp [F, hprod_top]
    exact hF_lt_top.ne this
  let γ_ε : Measure (∀ i, X i) := (π₀ : Measure (∀ i, K i)).map emb
  have hγ_ε : TauCeti.Measure.IsMultiCoupling γ_ε μ := isMultiCoupling_map_compEmb hK hμK hπ₀_coup
  have hkl_γ_eq : InformationTheory.klDiv γ_ε (Measure.pi μ) =
      InformationTheory.klDiv (π₀ : Measure (∀ i, K i)) (Measure.pi ν) := by
    rw [← map_pi_comap hK hμK]
    exact klDiv_map_measurableEmbedding hemb (π₀ : Measure (∀ i, K i)) (Measure.pi ν)
  have hkl_γ_ne : InformationTheory.klDiv γ_ε (Measure.pi μ) ≠ ⊤ := by rwa [hkl_γ_eq]
  have hint_c : Integrable c γ_ε := integrable_of_continuousOn_support hK hμK hc hγ_ε
  refine ⟨γ_ε, hγ_ε, hint_c, hkl_γ_ne, le_antisymm ?_ ?_⟩
  · rw [motEps_of_pos hε]
    refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ, TauCeti.Measure.isMultiCoupling_pi μ,
      integrable_of_continuousOn_support hK hμK hc (TauCeti.Measure.isMultiCoupling_pi μ),
      by simp, by simp⟩ ?_
    rintro _ ⟨γ, hγ, hintγ, hklγ, rfl⟩
    obtain ⟨hγ_map, hγ_comap⟩ := isMultiCoupling_comap hK hμK hγ
    have : IsProbabilityMeasure (γ.comap emb) := hγ_comap.isProbabilityMeasure 0
    let π : ProbabilityMeasure (∀ i, K i) := ⟨γ.comap emb, inferInstance⟩
    have hkl_π_eq : InformationTheory.klDiv (π : Measure (∀ i, K i)) (Measure.pi ν) =
        InformationTheory.klDiv γ (Measure.pi μ) := by
      have h1 := klDiv_map_measurableEmbedding hemb (π : Measure (∀ i, K i)) (Measure.pi ν)
      change InformationTheory.klDiv (Measure.map emb (γ.comap emb))
          (Measure.map emb (Measure.pi ν)) =
        InformationTheory.klDiv (π : Measure (∀ i, K i)) (Measure.pi ν) at h1
      rw [hγ_map, map_pi_comap hK hμK] at h1
      exact h1.symm
    have hF_le : F π₀ ≤ F π := hπ₀_min hγ_comap
    have hcB_π₀ : ∫ y, cB y ∂(π₀ : Measure (∀ i, K i)) = ∫ x, c x ∂γ_ε + M := by
      have hint_K : Integrable cK (π₀ : Measure (∀ i, K i)) := hemb.integrable_map_iff.1 hint_c
      have hsub : ∫ y, cB y ∂(π₀ : Measure (∀ i, K i)) =
          ∫ y, cK y ∂(π₀ : Measure (∀ i, K i)) + M := by
        simpa [cB] using integral_add hint_K (integrable_const M)
      have hmap_eq : ∫ x, c x ∂γ_ε = ∫ y, cK y ∂(π₀ : Measure (∀ i, K i)) := by
        change ∫ x, c x ∂(Measure.map emb (π₀ : Measure (∀ i, K i))) = _
        exact hemb.integral_map c
      rw [hsub, hmap_eq]
    have hcB_π : ∫ y, cB y ∂(π : Measure (∀ i, K i)) = ∫ x, c x ∂γ + M := by
      have hsub : ∫ y, cB y ∂(π : Measure (∀ i, K i)) =
          ∫ y, cK y ∂(π : Measure (∀ i, K i)) + M := by
        have hint_K : Integrable cK (π : Measure (∀ i, K i)) := by
          refine hemb.integrable_map_iff.1 ?_
          change Integrable c ((γ.comap emb).map emb)
          rwa [hγ_map]
        simpa [cB] using integral_add hint_K (integrable_const M)
      have hmap_eq : ∫ x, c x ∂γ = ∫ y, cK y ∂(π : Measure (∀ i, K i)) := by
        have := hemb.integral_map c (μ := (π : Measure (∀ i, K i)))
        change ∫ y, c y ∂((γ.comap emb).map emb) = ∫ y, cK y ∂(π : Measure (∀ i, K i)) at this
        rwa [hγ_map] at this
      rw [hsub, hmap_eq]
    have hcB_nn0 : 0 ≤ ∫ x, c x ∂γ_ε + M := by
      have : 0 ≤ ∫ y, cB y ∂(π₀ : Measure (∀ i, K i)) := integral_nonneg fun y ↦ hcKM_nn y
      linarith
    have hcB_nn1 : 0 ≤ ∫ x, c x ∂γ + M := by
      have : 0 ≤ ∫ y, cB y ∂(π : Measure (∀ i, K i)) := integral_nonneg fun y ↦ hcKM_nn y
      linarith
    have hF₀_eq : F π₀ = ENNReal.ofReal (∫ x, c x ∂γ_ε + M +
        ε * (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal) := by
      calc F π₀
          = ENNReal.ofReal (∫ x, c x ∂γ_ε + M) +
              ENNReal.ofReal ε * InformationTheory.klDiv γ_ε (Measure.pi μ) := by
            dsimp only [F]; rw [hνProd_eq, hcB_π₀, hkl_γ_eq]
        _ = ENNReal.ofReal (∫ x, c x ∂γ_ε + M) +
              ENNReal.ofReal ε *
                ENNReal.ofReal (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal := by
            rw [ENNReal.ofReal_toReal hkl_γ_ne]
        _ = ENNReal.ofReal (∫ x, c x ∂γ_ε + M) +
              ENNReal.ofReal (ε * (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal) := by
            rw [ENNReal.ofReal_mul hε.le]
        _ = ENNReal.ofReal (∫ x, c x ∂γ_ε + M +
              ε * (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal) := by
            rw [ENNReal.ofReal_add hcB_nn0 (mul_nonneg hε.le ENNReal.toReal_nonneg)]
    have hF_eq : F π = ENNReal.ofReal (∫ x, c x ∂γ + M +
        ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal) := by
      calc F π
          = ENNReal.ofReal (∫ x, c x ∂γ + M) +
              ENNReal.ofReal ε * InformationTheory.klDiv γ (Measure.pi μ) := by
            dsimp only [F]; rw [hνProd_eq, hcB_π, hkl_π_eq]
        _ = ENNReal.ofReal (∫ x, c x ∂γ + M) +
              ENNReal.ofReal ε *
                ENNReal.ofReal (InformationTheory.klDiv γ (Measure.pi μ)).toReal := by
            rw [ENNReal.ofReal_toReal hklγ]
        _ = ENNReal.ofReal (∫ x, c x ∂γ + M) +
              ENNReal.ofReal (ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal) := by
            rw [ENNReal.ofReal_mul hε.le]
        _ = ENNReal.ofReal (∫ x, c x ∂γ + M +
              ε * (InformationTheory.klDiv γ (Measure.pi μ)).toReal) := by
            rw [ENNReal.ofReal_add hcB_nn1 (mul_nonneg hε.le ENNReal.toReal_nonneg)]
    rw [hF₀_eq, hF_eq, ENNReal.ofReal_le_ofReal_iff (add_nonneg hcB_nn1
      (mul_nonneg hε.le ENNReal.toReal_nonneg))] at hF_le
    linarith
  · exact motEps_le_of_isMultiCoupling_of_continuousOn hK hμK hc hε.le hγ_ε hkl_γ_ne

/-- Existence and uniqueness (`∃!`) of the optimal entropic plan solving `(MOT_ε)`
(`\label{MEOTpb}`). -/
theorem existsUnique_isMinOn_motEps {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃! γ_ε : Measure (∀ i, X i),
      TauCeti.Measure.IsMultiCoupling γ_ε μ ∧
      Integrable c γ_ε ∧
      InformationTheory.klDiv γ_ε (Measure.pi μ) ≠ ⊤ ∧
      ∫ x, c x ∂γ_ε + ε * (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal = motEps c ε μ := by
  obtain ⟨γ_ε, hγ, hcγ, hkl, hmin⟩ := exists_isMinOn_motEps hK hμK hc hε
  exact ⟨γ_ε, ⟨hγ, hcγ, hkl, hmin⟩, fun γ' ⟨hγ', _, hkl', hmin'⟩ ↦
    eq_of_isMinOn_motEps hK hμK hc hε hγ' hkl' hmin' hγ hkl hmin⟩

end PrimalEntropicAttainment

/-! ### Continuous Schrödinger Potentials & Strong Entropic Duality -/

section StrongDuality

private theorem integrable_exp_gibbs_of_continuousOn {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    {C : Fin m → ℝ} (hC : ∀ i x, |φ i x| ≤ C i) :
    Integrable (fun x ↦ Real.exp ((∑ i, φ i (x i) - c x) / ε)) (Measure.pi μ) := by
  obtain ⟨c_m, B, hc_m_meas, -, hc_m_bdd, -, hc_m_ae⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  have hm : Measurable (fun x : ∀ i, X i ↦ Real.exp ((∑ i, φ i (x i) - c_m x) / ε)) := by
    refine Real.measurable_exp.comp (Measurable.div_const (Measurable.sub ?_ hc_m_meas) ε)
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (hφm i).comp (measurable_pi_apply i)
  have hint_m : Integrable (fun x ↦ Real.exp ((∑ i, φ i (x i) - c_m x) / ε)) (Measure.pi μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable
      (Real.exp ((∑ i, C i + B) / ε)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hε.le)
    have hsum : ∑ i, φ i (x i) ≤ ∑ i, C i :=
      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hC i (x i))
    linarith [neg_abs_le (c_m x), hc_m_bdd x]
  exact hint_m.congr (hc_m_ae.mono fun x hx ↦ by simp [hx])

private theorem integral_exp_gibbs_eq_one_of_schr {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    {C : Fin m → ℝ} (hC : ∀ i x, |φ i x| ≤ C i)
    (hschr : IsSchroedingerPotential c ε μ φ) :
    ∫ x, Real.exp ((∑ i, φ i (x i) - c x) / ε) ∂Measure.pi μ = 1 := by
  obtain ⟨c_m, B, hc_m_meas, -, hc_m_bdd, -, hc_m_ae⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  let ρm : (∀ i, X i) → ℝ := fun x ↦ Real.exp ((∑ i, φ i (x i) - c_m x) / ε)
  have hρm_meas : Measurable ρm := by
    refine Real.measurable_exp.comp (Measurable.div_const (Measurable.sub ?_ hc_m_meas) ε)
    exact Finset.measurable_sum Finset.univ fun i _ ↦ (hφm i).comp (measurable_pi_apply i)
  have hρm_int : Integrable ρm (Measure.pi μ) := by
    refine Integrable.of_bound hρm_meas.aestronglyMeasurable
      (Real.exp ((∑ i, C i + B) / ε)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hε.le)
    have hsum : ∑ i, φ i (x i) ≤ ∑ i, C i :=
      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hC i (x i))
    linarith [neg_abs_le (c_m x), hc_m_bdd x]
  have : IsProbabilityMeasure (gibbsPlan c ε μ φ) := hschr.isProbabilityMeasure 0
  have h1 : (gibbsPlan c ε μ φ Set.univ).toReal = 1 := by simp
  rw [gibbsPlan_eq_of_ae_cost_eq hc_m_ae.symm φ, gibbsPlan_def,
    withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hρm_int
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (Real.exp_pos _).le)] at h1
  have hcongr : ρm =ᵐ[Measure.pi μ] fun x ↦ Real.exp ((∑ i, φ i (x i) - c x) / ε) :=
    hc_m_ae.mono fun x hx ↦ by simp [ρm, hx]
  rwa [integral_congr_ae hcongr] at h1

private theorem bddAbove_entropicDualLSE_of_continuousOn {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) {ε : ℝ} (hε : 0 < ε) :
    BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ, (∀ i, Continuous (φ i)) ∧
      (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ v = entropicDualLSEValue c ε μ φ} := by
  refine ⟨∫ x, c x ∂Measure.pi μ, ?_⟩
  rintro _ ⟨φ, hφc, hC, rfl⟩
  choose C hCb using hC
  have hφ_int : ∀ i, Integrable (φ i) (μ i) := fun i ↦
    Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hCb i))
  have hexp : Integrable (fun x ↦ Real.exp ((∑ i, φ i (x i) - c x) / ε)) (Measure.pi μ) :=
    integrable_exp_gibbs_of_continuousOn hK hμK hc hε (fun i ↦ (hφc i).measurable) hCb
  have hc_pi : Integrable c (Measure.pi μ) :=
    integrable_of_continuousOn_support hK hμK hc (TauCeti.Measure.isMultiCoupling_pi μ)
  have hkl0 : InformationTheory.klDiv (Measure.pi μ) (Measure.pi μ) ≠ ⊤ := by simp
  have hle := entropicDualLSEValue_le_of_isMultiCoupling hε hφ_int hexp
    (TauCeti.Measure.isMultiCoupling_pi μ) hc_pi hkl0
  rw [InformationTheory.klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero] at hle
  exact hle

private theorem schroedinger_eval_on_compact {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ : ∀ i, X i →ᵇ ℝ} {ψ : ∀ i, K i →ᵇ ℝ} (hφ_ext : ∀ i (y : K i), φ i y.1 = ψ i y)
    (hψ_sys : ∀ i (y_i : K i), ψ i y_i =
      softminFun (c ∘ compEmb K) ε (fun j ↦ (μ j).comap (Subtype.val : K j → X j)) ψ i y_i)
    (i : Fin m) {x_i : X i} (hx_i : x_i ∈ K i) :
    φ i x_i = -ε * Real.log
      (∫ x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (x_minus j) -
          c (spliceCoord i x_i x_minus)) / ε)
        ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1) := by
  let _ : ∀ j, CompactSpace (K j) := fun j ↦ isCompact_iff_compactSpace.mp (hK j)
  have : ∀ j, SecondCountableTopology (K j) := fun j ↦ inferInstance
  let K_minus : ∀ j : {j : Fin m // j ≠ i}, Set (X j.1) := fun j ↦ K j.1
  let emb_m := compEmb K_minus
  have hemb_m := measurableEmbedding_compEmb (fun j : {j : Fin m // j ≠ i} ↦ hK j.1)
  have hpi_m :
      (Measure.pi fun j : {j : Fin m // j ≠ i} ↦
        (μ j.1).comap (Subtype.val : K j.1 → X j.1)).map emb_m =
        Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1 :=
    map_pi_comap (fun j : {j : Fin m // j ≠ i} ↦ hK j.1)
      (fun j : {j : Fin m // j ≠ i} ↦ hμK j.1)
  obtain ⟨c_m, B, hc_m_meas, -, hc_m_bdd, hc_m_eq, _⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  have hsp_meas : Measurable (fun x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
      spliceCoord i x_i x_minus) := measurable_spliceCoord_fix i x_i
  let g_m : (∀ j : {j : Fin m // j ≠ i}, X j.1) → ℝ := fun x_minus ↦
    Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (x_minus j) -
      c_m (spliceCoord i x_i x_minus)) / ε)
  have hg_m_meas : Measurable g_m := by
    refine Real.measurable_exp.comp (Measurable.div_const (Measurable.sub ?_
      (hc_m_meas.comp hsp_meas)) ε)
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (φ j.1).continuous.measurable.comp (measurable_pi_apply j)
  let μ_minus : Measure (∀ j : {j : Fin m // j ≠ i}, X j.1) := Measure.pi fun j ↦ μ j.1
  have hpiK_m : μ_minus (Set.univ.pi fun j : {j : Fin m // j ≠ i} ↦ K j.1)ᶜ = 0 := by
    have hmeas : MeasurableSet (Set.univ.pi fun j : {j : Fin m // j ≠ i} ↦ K j.1) :=
      MeasurableSet.univ_pi fun j ↦ (hK j.1).measurableSet
    refine (MeasureTheory.prob_compl_eq_zero_iff hmeas).2 ?_
    dsimp only [μ_minus]
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun j _ ↦
      (MeasureTheory.prob_compl_eq_zero_iff (hK j.1).measurableSet).1 (hμK j.1)
  have hae_gm : (fun x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
      Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (x_minus j) -
        c (spliceCoord i x_i x_minus)) / ε)) =ᵐ[μ_minus] g_m := by
    filter_upwards [ae_iff.2 hpiK_m] with x_minus hx_minus
    have hspK : spliceCoord i x_i x_minus ∈ Set.univ.pi K := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; rwa [spliceCoord_self']
      · rw [spliceCoord_of_ne' hji]; exact hx_minus ⟨j, hji⟩ (Set.mem_univ _)
    simp [g_m, hc_m_eq _ hspK]
  have hg_m_int : Integrable g_m μ_minus := by
    refine Integrable.of_bound hg_m_meas.aestronglyMeasurable
      (Real.exp ((∑ j : {j : Fin m // j ≠ i}, ‖φ j.1‖ + B) / ε)) (ae_of_all _ fun x_minus ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hε.le)
    have hsum : ∑ j : {j : Fin m // j ≠ i}, φ j.1 (x_minus j) ≤
        ∑ j : {j : Fin m // j ≠ i}, ‖φ j.1‖ :=
      Finset.sum_le_sum fun j _ ↦
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (φ j.1).norm_coe_le_norm _)
    linarith [neg_abs_le (c_m (spliceCoord i x_i x_minus)), hc_m_bdd (spliceCoord i x_i x_minus)]
  have hsp_emb : ∀ y_minus : ∀ j : {j : Fin m // j ≠ i}, K j.1,
      spliceCoord i x_i (emb_m y_minus) = compEmb K (spliceCoord i ⟨x_i, hx_i⟩ y_minus) := by
    intro y_minus
    ext j
    by_cases hji : j = i
    · subst hji
      rw [spliceCoord_self']
      exact congrArg Subtype.val
        (spliceCoord_self' (X := fun k ↦ K k) j ⟨x_i, hx_i⟩ y_minus).symm
    · rw [spliceCoord_of_ne' hji]
      exact congrArg Subtype.val
        (spliceCoord_of_ne' (X := fun k ↦ K k) hji ⟨x_i, hx_i⟩ y_minus).symm
  have hint_eq :
      ∫ x_minus, Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (x_minus j) -
        c (spliceCoord i x_i x_minus)) / ε) ∂μ_minus =
      ∫ y_minus : ∀ j : {j : Fin m // j ≠ i}, K j.1,
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, ψ j.1 (y_minus j) -
          (c ∘ compEmb K) (spliceCoord i ⟨x_i, hx_i⟩ y_minus)) / ε)
        ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ (μ j.1).comap (Subtype.val : K j.1 → X j.1) := by
    rw [integral_congr_ae hae_gm]
    change ∫ x_minus, g_m x_minus ∂μ_minus = _
    dsimp only [μ_minus]
    rw [← hpi_m, hemb_m.integral_map]
    refine integral_congr_ae (ae_of_all _ fun y_minus ↦ ?_)
    have hspK : spliceCoord i x_i (emb_m y_minus) ∈ Set.univ.pi K := by
      rw [hsp_emb]
      exact range_compEmb K ▸ Set.mem_range_self _
    have hsum_eq : ∑ j : {j : Fin m // j ≠ i}, φ j.1 (emb_m y_minus j) =
        ∑ j : {j : Fin m // j ≠ i}, ψ j.1 (y_minus j) :=
      Finset.sum_congr rfl fun j _ ↦ hφ_ext j.1 (y_minus j)
    dsimp only [g_m]
    rw [hc_m_eq _ hspK, hsum_eq, hsp_emb]
    rfl
  rw [hint_eq, hφ_ext i ⟨x_i, hx_i⟩, hψ_sys i ⟨x_i, hx_i⟩, softminFun_def]

/-- Existence of bounded continuous Schrödinger potentials (`\label{eq:structure}`,
`\label{eq:veps-rewritten}`, `\label{eq:Ssystem}`): when `0 < ε` and `c` is continuous on compact
marginal supports `Set.univ.pi K`, there exists `φ : ∀ i, X i →ᵇ ℝ` satisfying
`IsSchroedingerPotential c ε μ`, attaining `(MD_ε)` and `(MD_ε')` at `motEps c ε μ`, and solving
the Schrödinger system at every `x_i ∈ K i`. -/
theorem exists_continuous_isSchroedingerPotential {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ∀ i, X i →ᵇ ℝ,
      IsSchroedingerPotential c ε μ (fun i x ↦ φ i x) ∧
      dualValue μ (fun i x ↦ φ i x) = motEps c ε μ ∧
      entropicDualValue c ε μ (fun i x ↦ φ i x) = motEps c ε μ ∧
      entropicDualLSEValue c ε μ (fun i x ↦ φ i x) = motEps c ε μ ∧
      (∀ i : Fin m, ∀ x_i ∈ K i,
        φ i x_i = -ε * Real.log
          (∫ x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
            Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ j.1 (x_minus j) -
              c (spliceCoord i x_i x_minus)) / ε)
            ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1)) := by
  let _ : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (hK i)
  have : ∀ i, SecondCountableTopology (K i) := fun i ↦ inferInstance
  have : ∀ i, IsProbabilityMeasure ((μ i).comap (Subtype.val : K i → X i)) :=
    fun i ↦ isProb_comap (K i) (hK i) (hμK i)
  let emb := compEmb K
  have hemb := measurableEmbedding_compEmb hK
  let ν : ∀ i, Measure (K i) := fun i ↦ (μ i).comap (Subtype.val : K i → X i)
  let cK : (∀ i, K i) → ℝ := c ∘ emb
  have hcK : Continuous cK := continuous_comp_compEmb hc
  obtain ⟨ψ, hψ_schr, hψ_sys⟩ := exists_schroedingerPotential_compact hcK hε ν
  have hφ_ex : ∀ i, ∃ f : X i →ᵇ ℝ, ∀ y : K i, f y.1 = ψ i y := fun i ↦ by
    obtain ⟨f, -, hf_eq⟩ := (ψ i).exists_extension_norm_eq_of_isClosedEmbedding
      (hK i).isClosed.isClosedEmbedding_subtypeVal
    exact ⟨f, fun y ↦ congrFun hf_eq y⟩
  choose φ hφ_ext using hφ_ex
  obtain ⟨c_m, -, hc_m_meas, -, -, hc_m_eq, hc_m_ae⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  let ρm : (∀ i, X i) → ℝ := fun x ↦ Real.exp ((∑ i, φ i (x i) - c_m x) / ε)
  have hρm_meas : Measurable ρm := by
    refine Real.measurable_exp.comp (Measurable.div_const (Measurable.sub ?_ hc_m_meas) ε)
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (φ i).continuous.measurable.comp (measurable_pi_apply i)
  have hgibbs_map :
      gibbsPlan c ε μ (fun i x ↦ φ i x) =
        (gibbsPlan cK ε ν (fun i y ↦ ψ i y)).map emb := by
    rw [gibbsPlan_eq_of_ae_cost_eq hc_m_ae.symm]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hemb.measurable hA, gibbsPlan_def, gibbsPlan_def,
      withDensity_apply _ (hemb.measurable hA), withDensity_apply _ hA, ← map_pi_comap hK hμK,
      setLIntegral_map (f := fun x ↦ ENNReal.ofReal (ρm x)) hA
        (ENNReal.measurable_ofReal.comp hρm_meas) hemb.measurable]
    refine setLIntegral_congr_fun (hemb.measurable hA) fun y _ ↦ ?_
    have hcK_eq : c_m (emb y) = cK y := hc_m_eq (emb y) (range_compEmb K ▸ Set.mem_range_self y)
    have hsum_eq : ∑ i, φ i (emb y i) = ∑ i, ψ i (y i) :=
      Finset.sum_congr rfl fun i _ ↦ hφ_ext i (y i)
    change ENNReal.ofReal (Real.exp ((∑ i, φ i (emb y i) - c_m (emb y)) / ε)) =
      ENNReal.ofReal (Real.exp ((∑ i, ψ i (y i) - cK y) / ε))
    rw [hcK_eq, hsum_eq]
  have hschr : IsSchroedingerPotential c ε μ (fun i x ↦ φ i x) := by
    rw [isSchroedingerPotential_iff, hgibbs_map]
    exact isMultiCoupling_map_compEmb hK hμK hψ_schr
  have hφ_bdd : ∀ i x, |(φ i x : ℝ)| ≤ ‖φ i‖ := fun i x ↦ by
    simpa [Real.norm_eq_abs] using (φ i).norm_coe_le_norm x
  have hopt := isSchroedingerPotential_optimality_of_continuousOn hK hμK hc hε
    (fun i ↦ (φ i).continuous.measurable) hschr
  have hZ1 : ∫ x, Real.exp ((∑ i, φ i (x i) - c x) / ε) ∂Measure.pi μ = 1 :=
    integral_exp_gibbs_eq_one_of_schr hK hμK hc hε (fun i ↦ (φ i).continuous.measurable)
      hφ_bdd hschr
  have hdual : entropicDualValue c ε μ (fun i x ↦ φ i x) = motEps c ε μ := by
    rw [entropicDualValue_def, hZ1, mul_one, ← dualValue_def, ← hopt.2.2.2]
    ring
  have hlse : entropicDualLSEValue c ε μ (fun i x ↦ φ i x) = motEps c ε μ := by
    rw [entropicDualLSEValue_def, hZ1, Real.log_one, mul_zero, sub_zero, ← dualValue_def,
      ← hopt.2.2.2]
  refine ⟨φ, hschr, hopt.2.2.2.symm, hdual, hlse, fun i x_i hx_i ↦ ?_⟩
  exact schroedinger_eval_on_compact hK hμK hc hε hφ_ext hψ_sys i hx_i

/-- **Strong entropic duality** for `(MD_ε')` (`\label{pb:dual_meot_lse}`):
`entropicDualLSE c ε μ = motEps c ε μ`. -/
theorem entropicDualLSE_eq_motEps {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε) :
    entropicDualLSE c ε μ = motEps c ε μ := by
  refine le_antisymm (entropicDualLSE_le_motEps_of_continuousOn hK hμK hc hε) ?_
  obtain ⟨φ, _, _, _, hlse, _⟩ := exists_continuous_isSchroedingerPotential hK hμK hc hε
  rw [← hlse, entropicDualLSE_def]
  exact le_csSup (bddAbove_entropicDualLSE_of_continuousOn hK hμK hc hε)
    ⟨fun i x ↦ φ i x, fun i ↦ (φ i).continuous,
      fun i ↦ ⟨‖φ i‖, fun x ↦ by simpa [Real.norm_eq_abs] using (φ i).norm_coe_le_norm x⟩, rfl⟩

/-- **Strong entropic duality** for `(MD_ε)` (`\label{pb:dual_meot}`):
`entropicDual c ε μ = motEps c ε μ`. -/
theorem entropicDual_eq_motEps {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε) :
    entropicDual c ε μ = motEps c ε μ :=
  (entropicDual_eq_entropicDualLSE_of_continuousOn hK hμK hc hε).trans
    (entropicDualLSE_eq_motEps hK hμK hc hε)

/-- Any Borel measurable Schrödinger potential tuple `φ` generates the unique optimal entropic
plan solving `(MOT_ε)` (`\label{eq:structure}`). -/
theorem gibbsPlan_eq_of_isSchroedingerPotential {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    (hschr : IsSchroedingerPotential c ε μ φ)
    {γ_ε : Measure (∀ i, X i)} (hγ_ε : TauCeti.Measure.IsMultiCoupling γ_ε μ)
    (hkl_ε : InformationTheory.klDiv γ_ε (Measure.pi μ) ≠ ⊤)
    (hmin_ε : ∫ x, c x ∂γ_ε + ε * (InformationTheory.klDiv γ_ε (Measure.pi μ)).toReal =
      motEps c ε μ) :
    gibbsPlan c ε μ φ = γ_ε := by
  obtain ⟨_, hkl_g, hobj_g, hmot_g⟩ :=
    isSchroedingerPotential_optimality_of_continuousOn hK hμK hc hε hφm hschr
  exact eq_of_isMinOn_motEps hK hμK hc hε hschr hkl_g (hobj_g.trans hmot_g.symm)
    hγ_ε hkl_ε hmin_ε

end StrongDuality

/-! ### A.e.-Uniqueness up to Additive Constants & Continuous Representatives -/

section UniquenessAndRegularity

private def spliceMeas {m : ℕ} (X : Fin m → Type*) [∀ i, MeasurableSpace (X i)] (i : Fin m) :
    X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) ≃ᵐ ∀ j : Fin m, X j :=
  let _ : Unique (Subtype (· = i)) :=
    { default := ⟨i, rfl⟩
      uniq := fun ⟨_, hk⟩ ↦ Subtype.ext hk }
  ((MeasurableEquiv.piUnique (fun x : Subtype (· = i) ↦ X x.1)).symm.prodCongr
    (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.piEquivPiSubtypeProd X (fun j ↦ j = i)).symm

private theorem spliceMeas_apply {m : ℕ} {X : Fin m → Type*} [∀ i, MeasurableSpace (X i)]
    (i : Fin m) (x_i : X i) (y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1) :
    spliceMeas X i (x_i, y_minus) = spliceCoord i x_i y_minus := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [spliceMeas, spliceCoord_self', MeasurableEquiv.prodCongr,
      MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.piUnique, uniqueElim]
  · simp [spliceMeas, spliceCoord_of_ne' hji, MeasurableEquiv.prodCongr,
      MeasurableEquiv.piEquivPiSubtypeProd, hji]

private theorem measurePreserving_spliceMeas {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin m) :
    MeasurePreserving (spliceMeas X i)
      ((μ i).prod (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1))
      (Measure.pi μ) := by
  let _ : Unique (Subtype (· = i)) :=
    { default := ⟨i, rfl⟩
      uniq := fun ⟨_, hk⟩ ↦ Subtype.ext hk }
  have hmp1 := measurePreserving_piEquivPiSubtypeProd μ (fun j ↦ j = i)
  have hmp2 := measurePreserving_piUnique (fun x : Subtype (· = i) ↦ μ x.1)
  have hpi_eq : @Measure.pi (Subtype (· = i)) (fun x ↦ X x.1)
      (Fintype.subtypeEq i) _ (fun x ↦ μ x.1) =
      @Measure.pi (Subtype (· = i)) (fun x ↦ X x.1)
      (Subtype.fintype _) _ (fun x ↦ μ x.1) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hpi_eq] at hmp2
  exact hmp1.symm.comp (hmp2.symm.prod
    (MeasurePreserving.id (Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1)))

private theorem sum_spliceCoord_eq {m : ℕ} {X : Fin m → Type*} (f : ∀ i, X i → ℝ)
    (i : Fin m) (x_i : X i) (y_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1) :
    ∑ j : Fin m, f j (spliceCoord i x_i y_minus j) =
      f i x_i + ∑ j : {j : Fin m // j ≠ i}, f j.1 (y_minus j) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), spliceCoord_self']
  congr 1
  rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (fun _ ↦ by simp)
    (fun j ↦ f j (spliceCoord i x_i y_minus j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spliceCoord_of_ne' j.2]

/-- If a sum of measurable coordinate functions `∑ i, f i (x i)` vanishes `(Measure.pi μ)`-a.e.,
then there exist constants `a : Fin m → ℝ` summing to `0` with `f i =ᵐ[μ i] fun _ ↦ a i` for
every `i`. -/
theorem exists_ae_eq_const_sum_zero_of_ae_sum_eq_zero {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] {f : ∀ i, X i → ℝ}
    (hsum : ∀ᵐ x ∂Measure.pi μ, ∑ i, f i (x i) = 0) :
    ∃ a : Fin m → ℝ, ∑ i, a i = 0 ∧ ∀ i, f i =ᵐ[μ i] fun _ ↦ a i := by
  have ha_ex : ∀ i : Fin m, ∃ a_i : ℝ, f i =ᵐ[μ i] fun _ ↦ a_i := by
    intro i
    let μ_minus : Measure (∀ j : {j : Fin m // j ≠ i}, X j.1) := Measure.pi fun j ↦ μ j.1
    have hmp := measurePreserving_spliceMeas μ i
    have hae_prod : ∀ᵐ q ∂((μ i).prod μ_minus),
        f i q.1 + ∑ j : {j : Fin m // j ≠ i}, f j.1 (q.2 j) = 0 := by
      filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hsum] with q hq
      change ∑ j, f j (spliceMeas X i q j) = 0 at hq
      rwa [spliceMeas_apply, sum_spliceCoord_eq] at hq
    have hae_swap : ∀ᵐ q ∂(μ_minus.prod (μ i)),
        f i q.2 + ∑ j : {j : Fin m // j ≠ i}, f j.1 (q.1 j) = 0 := by
      have hsw := (Measure.measurePreserving_swap (μ := μ_minus) (ν := μ i))
      filter_upwards [hsw.quasiMeasurePreserving.ae_eq_comp hae_prod] with q hq
      exact hq
    have hae_fib : ∀ᵐ y_minus ∂μ_minus, ∀ᵐ x_i ∂μ i,
        f i x_i + ∑ j : {j : Fin m // j ≠ i}, f j.1 (y_minus j) = 0 :=
      Measure.ae_ae_of_ae_prod hae_swap
    obtain ⟨y₀, hy₀⟩ := hae_fib.exists
    refine ⟨-(∑ j : {j : Fin m // j ≠ i}, f j.1 (y₀ j)), ?_⟩
    filter_upwards [hy₀] with x_i hx_i
    linarith
  choose a ha using ha_ex
  have hae_all : ∀ᵐ x ∂Measure.pi μ, ∀ i, f i (x i) = a i := by
    rw [ae_all_iff]
    intro i
    have hqm : QuasiMeasurePreserving (Function.eval i : (∀ j, X j) → X i) (Measure.pi μ)
        (μ i) :=
      ⟨(measurable_pi_apply i).aemeasurable,
        by rw [(TauCeti.Measure.isMultiCoupling_pi μ).marginal_eq i]⟩
    exact hqm.ae_eq_comp (ha i)
  obtain ⟨x₀, hx₀_sum, hx₀_all⟩ := (hsum.and hae_all).exists
  have hsum_a : ∑ i, a i = 0 := by
    rw [← Finset.sum_congr rfl fun i _ ↦ hx₀_all i]
    exact hx₀_sum
  exact ⟨a, hsum_a, ha⟩

/-- A.e.-uniqueness of Schrödinger potentials (`\label{eq:structure}`): any two Borel measurable
Schrödinger potential tuples agree `μ i`-almost everywhere up to additive constants summing to
zero. -/
theorem exists_ae_eq_add_const_of_isSchroedingerPotential {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ₁ φ₂ : ∀ i, X i → ℝ} (hφ₁m : ∀ i, Measurable (φ₁ i)) (hφ₂m : ∀ i, Measurable (φ₂ i))
    (hschr₁ : IsSchroedingerPotential c ε μ φ₁)
    (hschr₂ : IsSchroedingerPotential c ε μ φ₂) :
    ∃ a : Fin m → ℝ, ∑ i, a i = 0 ∧ ∀ i, ∀ᵐ x ∂μ i, φ₁ i x = φ₂ i x + a i := by
  obtain ⟨γ_ε, hγ_ε, -, hkl_ε, hmin_ε⟩ := exists_isMinOn_motEps hK hμK hc hε
  have hg1 := gibbsPlan_eq_of_isSchroedingerPotential hK hμK hc hε hφ₁m hschr₁
    hγ_ε hkl_ε hmin_ε
  have hg2 := gibbsPlan_eq_of_isSchroedingerPotential hK hμK hc hε hφ₂m hschr₂
    hγ_ε hkl_ε hmin_ε
  obtain ⟨c_m, -, hc_m_meas, -, -, -, hc_m_ae⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  have hwd_eq :
      (Measure.pi μ).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp ((∑ i, φ₁ i (x i) - c_m x) / ε))) =
      (Measure.pi μ).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp ((∑ i, φ₂ i (x i) - c_m x) / ε))) := by
    rw [← gibbsPlan_def, ← gibbsPlan_def, ← gibbsPlan_eq_of_ae_cost_eq hc_m_ae.symm φ₁,
      ← gibbsPlan_eq_of_ae_cost_eq hc_m_ae.symm φ₂, hg1, hg2]
  have hm₁ : Measurable (fun x : ∀ i, X i ↦
      ENNReal.ofReal (Real.exp ((∑ i, φ₁ i (x i) - c_m x) / ε))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Measurable.sub (Finset.measurable_sum Finset.univ fun i _ ↦
        (hφ₁m i).comp (measurable_pi_apply i)) hc_m_meas).div_const ε))
  have hm₂ : Measurable (fun x : ∀ i, X i ↦
      ENNReal.ofReal (Real.exp ((∑ i, φ₂ i (x i) - c_m x) / ε))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Measurable.sub (Finset.measurable_sum Finset.univ fun i _ ↦
        (hφ₂m i).comp (measurable_pi_apply i)) hc_m_meas).div_const ε))
  have hae_dens := (withDensity_eq_iff_of_sigmaFinite hm₁.aemeasurable hm₂.aemeasurable).1 hwd_eq
  have hae_sum : ∀ᵐ x ∂Measure.pi μ, ∑ i, (φ₁ i (x i) - φ₂ i (x i)) = 0 := by
    filter_upwards [hae_dens] with x hx
    have hto := congr_arg ENNReal.toReal hx
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    have harg := Real.exp_injective hto
    have hsub : (∑ i, φ₁ i (x i) - c_m x) - (∑ i, φ₂ i (x i) - c_m x) = 0 := by
      have : ((∑ i, φ₁ i (x i) - c_m x) - (∑ i, φ₂ i (x i) - c_m x)) / ε = 0 := by
        rw [sub_div, harg, sub_self]
      exact (div_eq_zero_iff.1 this).resolve_right hε.ne'
    rw [Finset.sum_sub_distrib]
    linarith
  obtain ⟨a, ha_sum, ha⟩ := exists_ae_eq_const_sum_zero_of_ae_sum_eq_zero
    (f := fun i x ↦ φ₁ i x - φ₂ i x) hae_sum
  refine ⟨a, ha_sum, fun i ↦ (ha i).mono fun x hx ↦ ?_⟩
  linarith

/-- A.e.-uniqueness of bounded measurable `(MD_ε')` dual maximizers (`\label{pb:dual_meot_lse}`):
any bounded measurable maximizer `ψ` with `entropicDualLSEValue c ε μ ψ = motEps c ε μ` agrees
`μ i`-a.e. with any Borel measurable Schrödinger potential `φ₀` up to additive constants. -/
theorem exists_ae_eq_add_const_of_entropicDualLSE_eq {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ₀ ψ : ∀ i, X i → ℝ} (hφ₀m : ∀ i, Measurable (φ₀ i)) (hψm : ∀ i, Measurable (ψ i))
    {C₁ : Fin m → ℝ} (hC₁ : ∀ i x, |ψ i x| ≤ C₁ i)
    (hschr : IsSchroedingerPotential c ε μ φ₀)
    (hmax : entropicDualLSEValue c ε μ ψ = motEps c ε μ) :
    ∃ a : Fin m → ℝ, ∀ i, ∀ᵐ x ∂μ i, ψ i x = φ₀ i x + a i := by
  obtain ⟨φ₀', C₀, hφ₀'m, hC₀, hφ₀'ae⟩ :=
    exists_bounded_ae_eq_of_isSchroedingerPotential hK hμK hc hε hφ₀m hschr
  have hschr' : IsSchroedingerPotential c ε μ φ₀' := by
    rwa [isSchroedingerPotential_iff, gibbsPlan_eq_of_ae_coord_eq hφ₀'ae]
  let Z : ℝ := ∫ x, Real.exp ((∑ i, ψ i (x i) - c x) / ε) ∂Measure.pi μ
  have hZ_int : Integrable (fun x ↦ Real.exp ((∑ i, ψ i (x i) - c x) / ε)) (Measure.pi μ) :=
    integrable_exp_gibbs_of_continuousOn hK hμK hc hε hψm hC₁
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hZ_int]
    have hsupp : Function.support (fun x ↦ Real.exp ((∑ i, ψ i (x i) - c x) / ε)) = Set.univ := by
      ext x; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  let s : ℝ := -(ε * Real.log Z) / (m : ℝ)
  have hsum_s : ∑ _ : Fin m, s = -(ε * Real.log Z) := by
    simp [s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_ne]
  let ψn : ∀ i, X i → ℝ := fun i x ↦ ψ i x + s
  have hψn_m : ∀ i, Measurable (ψn i) := fun i ↦ (hψm i).add measurable_const
  have hψn_bdd : ∀ i x, |ψn i x| ≤ C₁ i + |s| := fun i x ↦ by
    have := abs_add_le (ψ i x) s
    linarith [hC₁ i x]
  have hψ_int : ∀ i, Integrable (ψ i) (μ i) := fun i ↦
    Integrable.of_bound (hψm i).aestronglyMeasurable (C₁ i) (ae_of_all _ (hC₁ i))
  have hψn_int : ∀ i, Integrable (ψn i) (μ i) := fun i ↦
    (hψ_int i).add (integrable_const _)
  have hφ₀'_int : ∀ i, Integrable (φ₀' i) (μ i) := fun i ↦
    Integrable.of_bound (hφ₀'m i).aestronglyMeasurable (C₀ i) (ae_of_all _ (hC₀ i))
  have hZn1 : ∫ x, Real.exp ((∑ i, ψn i (x i) - c x) / ε) ∂Measure.pi μ = 1 := by
    have hfac : (fun x : ∀ i, X i ↦ Real.exp ((∑ i, ψn i (x i) - c x) / ε)) =
        fun x ↦ Z⁻¹ * Real.exp ((∑ i, ψ i (x i) - c x) / ε) := by
      ext x
      have harg : (∑ i, ψn i (x i) - c x) / ε =
          -Real.log Z + (∑ i, ψ i (x i) - c x) / ε := by
        simp only [ψn, Finset.sum_add_distrib, hsum_s]
        field_simp [hε.ne']
        ring
      rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hZ_pos]
    rw [hfac, integral_const_mul]
    change Z⁻¹ * Z = 1
    exact inv_mul_cancel₀ hZ_pos.ne'
  have hψn_val : dualValue μ ψn = dualValue μ φ₀' := by
    have hopt := isSchroedingerPotential_optimality_of_continuousOn hK hμK hc hε hφ₀'m hschr'
    have hlse_n : entropicDualLSEValue c ε μ ψn = entropicDualLSEValue c ε μ ψ :=
      entropicDualLSEValue_add_const hε hψ_int hZ_int (fun _ ↦ s)
    rw [entropicDualLSEValue_def, hZn1, Real.log_one, mul_zero, sub_zero, ← dualValue_def] at hlse_n
    linarith [hopt.2.2.2]
  obtain ⟨c_m, B, hc_m_meas, -, hc_m_bdd, -, hc_m_ae⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  let ρ₀ : (∀ i, X i) → ℝ := fun x ↦ Real.exp ((∑ i, φ₀' i (x i) - c_m x) / ε)
  have hρ₀_meas : Measurable ρ₀ :=
    Real.measurable_exp.comp ((Measurable.sub
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hφ₀'m i).comp (measurable_pi_apply i))
      hc_m_meas).div_const ε)
  let γ₀ := gibbsPlan c ε μ φ₀'
  have hγ₀_def : γ₀ = (Measure.pi μ).withDensity (fun x ↦ ENNReal.ofReal (ρ₀ x)) :=
    gibbsPlan_eq_of_ae_cost_eq hc_m_ae.symm φ₀'
  have hγ₀_prob : IsProbabilityMeasure γ₀ := hschr'.isProbabilityMeasure 0
  let g : (∀ i, X i) → ℝ := fun x ↦ (∑ i, φ₀' i (x i) - ∑ i, ψn i (x i)) / ε
  have hg_meas : Measurable g :=
    (Measurable.sub
      (Finset.measurable_sum Finset.univ fun i _ ↦ (hφ₀'m i).comp (measurable_pi_apply i))
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (hψn_m i).comp (measurable_pi_apply i))).div_const ε
  have hg_bdd : ∀ x, |g x| ≤ (∑ i, C₀ i + ∑ i, (C₁ i + |s|)) / ε := fun x ↦ by
    dsimp only [g]
    rw [abs_div, abs_of_pos hε]
    refine div_le_div_of_nonneg_right ?_ hε.le
    calc |∑ i, φ₀' i (x i) - ∑ i, ψn i (x i)|
        ≤ |∑ i, φ₀' i (x i)| + |∑ i, ψn i (x i)| := abs_sub _ _
      _ ≤ ∑ i, |φ₀' i (x i)| + ∑ i, |ψn i (x i)| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, C₀ i + ∑ i, (C₁ i + |s|) :=
          add_le_add (Finset.sum_le_sum fun i _ ↦ hC₀ i (x i))
            (Finset.sum_le_sum fun i _ ↦ hψn_bdd i (x i))
  have hg_int : Integrable g γ₀ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable _ (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hg_bdd x)
  have hexpg_int : Integrable (fun x ↦ Real.exp (-g x)) γ₀ :=
    Integrable.of_bound (Real.measurable_exp.comp hg_meas.neg).aestronglyMeasurable
      (Real.exp ((∑ i, C₀ i + ∑ i, (C₁ i + |s|)) / ε)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((neg_le_abs (g x)).trans (hg_bdd x)))
  have hexpg_eq : ∫ x, Real.exp (-g x) ∂γ₀ = 1 := by
    rw [hγ₀_def, integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (ρ₀ x))
      (ENNReal.measurable_ofReal.comp hρ₀_meas) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr :
        (fun x : ∀ i, X i ↦ (ENNReal.ofReal (ρ₀ x)).toReal • Real.exp (-g x)) =ᵐ[Measure.pi μ]
          fun x ↦ Real.exp ((∑ i, ψn i (x i) - c x) / ε) := by
      filter_upwards [hc_m_ae] with x hx
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
      dsimp only [ρ₀, g]
      rw [hx, ← Real.exp_add]
      congr 1; ring
    rw [integral_congr_ae hcongr, hZn1]
  have hg_int_zero : ∫ x, g x ∂γ₀ = 0 := by
    have hcomp0 : ∀ i, Integrable (fun x : ∀ j, X j ↦ φ₀' i (x i)) γ₀ := fun i ↦
      Integrable.of_bound ((hφ₀'m i).comp (measurable_pi_apply i)).aestronglyMeasurable (C₀ i)
        (ae_of_all _ fun x ↦ hC₀ i (x i))
    have hcomp1 : ∀ i, Integrable (fun x : ∀ j, X j ↦ ψn i (x i)) γ₀ := fun i ↦
      Integrable.of_bound ((hψn_m i).comp (measurable_pi_apply i)).aestronglyMeasurable
        (C₁ i + |s|) (ae_of_all _ fun x ↦ hψn_bdd i (x i))
    have hsum0 : ∫ x, (∑ i, φ₀' i (x i)) ∂γ₀ = dualValue μ φ₀' := by
      rw [integral_finsetSum _ fun i _ ↦ hcomp0 i, dualValue_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact hschr'.integral_comp_eval i (hφ₀'_int i).aestronglyMeasurable
    have hsum1 : ∫ x, (∑ i, ψn i (x i)) ∂γ₀ = dualValue μ ψn := by
      rw [integral_finsetSum _ fun i _ ↦ hcomp1 i, dualValue_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact hschr'.integral_comp_eval i (hψn_int i).aestronglyMeasurable
    change ∫ x, (∑ i, φ₀' i (x i) - ∑ i, ψn i (x i)) / ε ∂γ₀ = 0
    rw [integral_div, integral_sub (integrable_finsetSum _ fun i _ ↦ hcomp0 i)
      (integrable_finsetSum _ fun i _ ↦ hcomp1 i), hsum0, hsum1, hψn_val, sub_self, zero_div]
  have hgap_int_zero : ∫ x, (Real.exp (-g x) - 1 + g x) ∂γ₀ = 0 := by
    have hsub : Integrable (fun x ↦ Real.exp (-g x) - 1) γ₀ := hexpg_int.sub (integrable_const 1)
    rw [integral_add (f := fun x ↦ Real.exp (-g x) - 1) (g := g) hsub hg_int,
      integral_sub (f := fun x ↦ Real.exp (-g x)) (g := fun _ ↦ (1 : ℝ))
        hexpg_int (integrable_const 1),
      hexpg_eq, hg_int_zero, integral_const]
    simp
  have hfn_int : Integrable (fun x ↦ Real.exp (-g x) - 1 + g x) γ₀ :=
    (hexpg_int.sub (integrable_const 1)).add hg_int
  have hae_γ₀ : ∀ᵐ x ∂γ₀, g x = 0 := by
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun x ↦ by
      change (0 : ℝ) ≤ Real.exp (-g x) - 1 + g x
      linarith [Real.add_one_le_exp (-g x)]) hfn_int).1 hgap_int_zero
    filter_upwards [hae0] with x hx
    by_contra hne
    have hlt := Real.add_one_lt_exp (neg_ne_zero.2 hne)
    change Real.exp (-g x) - 1 + g x = 0 at hx
    linarith
  have hac_rev : Measure.pi μ ≪ γ₀ := by
    rw [hγ₀_def]
    exact MeasureTheory.withDensity_absolutelyContinuous'
      (ENNReal.measurable_ofReal.comp hρ₀_meas).aemeasurable
      (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
  have hae_sum : ∀ᵐ x ∂Measure.pi μ, ∑ i, (ψn i (x i) - φ₀' i (x i)) = 0 := by
    filter_upwards [hac_rev hae_γ₀] with x hx
    have hsub0 : ∑ i, φ₀' i (x i) - ∑ i, ψn i (x i) = 0 :=
      (div_eq_zero_iff.1 hx).resolve_right hε.ne'
    rw [Finset.sum_sub_distrib]
    linarith
  obtain ⟨a, -, ha⟩ := exists_ae_eq_const_sum_zero_of_ae_sum_eq_zero
    (f := fun i x ↦ ψn i x - φ₀' i x) hae_sum
  refine ⟨fun i ↦ a i - s, fun i ↦ ?_⟩
  filter_upwards [ha i, hφ₀'ae i] with x hx hpx
  dsimp only [ψn] at hx
  linarith

/-- A.e.-uniqueness of bounded measurable `(MD_ε)` dual maximizers (`\label{pb:dual_meot}`):
any bounded measurable maximizer `ψ` with `entropicDualValue c ε μ ψ = motEps c ε μ` agrees
`μ i`-a.e. with any Borel measurable Schrödinger potential `φ₀` up to additive constants summing to
zero. -/
theorem exists_ae_eq_add_const_of_entropicDual_eq {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ₀ ψ : ∀ i, X i → ℝ} (hφ₀m : ∀ i, Measurable (φ₀ i)) (hψm : ∀ i, Measurable (ψ i))
    {C₁ : Fin m → ℝ} (hC₁ : ∀ i x, |ψ i x| ≤ C₁ i)
    (hschr : IsSchroedingerPotential c ε μ φ₀)
    (hmax : entropicDualValue c ε μ ψ = motEps c ε μ) :
    ∃ a : Fin m → ℝ, ∑ i, a i = 0 ∧ ∀ i, ∀ᵐ x ∂μ i, ψ i x = φ₀ i x + a i := by
  let Z : ℝ := ∫ x, Real.exp ((∑ i, ψ i (x i) - c x) / ε) ∂Measure.pi μ
  have hZ_int : Integrable (fun x ↦ Real.exp ((∑ i, ψ i (x i) - c x) / ε)) (Measure.pi μ) :=
    integrable_exp_gibbs_of_continuousOn hK hμK hc hε hψm hC₁
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hZ_int]
    have hsupp : Function.support (fun x ↦ Real.exp ((∑ i, ψ i (x i) - c x) / ε)) = Set.univ := by
      ext x; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hlse_le : entropicDualLSEValue c ε μ ψ ≤ motEps c ε μ := by
    have hψ_int : ∀ i, Integrable (ψ i) (μ i) := fun i ↦
      Integrable.of_bound (hψm i).aestronglyMeasurable (C₁ i) (ae_of_all _ (hC₁ i))
    have hpi_int : Integrable c (Measure.pi μ) :=
      integrable_of_continuousOn_support hK hμK hc (TauCeti.Measure.isMultiCoupling_pi μ)
    rw [motEps_of_pos hε]
    refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ,
      TauCeti.Measure.isMultiCoupling_pi μ, hpi_int, by simp, by simp⟩ ?_
    rintro _ ⟨γ, hγ, hcγ, hkl, rfl⟩
    exact entropicDualLSEValue_le_of_isMultiCoupling hε hψ_int hZ_int hγ hcγ hkl
  have hlog_eq : Real.log Z = Z - 1 := by
    have hle1 : Real.log Z ≤ Z - 1 := Real.log_le_sub_one_of_pos hZ_pos
    have hdiff : entropicDualValue c ε μ ψ - entropicDualLSEValue c ε μ ψ =
        ε * (Real.log Z - (Z - 1)) := by
      rw [entropicDualValue_def, entropicDualLSEValue_def]
      change ε + ∑ i, ∫ x, ψ i x ∂μ i - ε * Z - (∑ i, ∫ x, ψ i x ∂μ i - ε * Real.log Z) = _
      ring
    have hge0 : ε * (Real.log Z - (Z - 1)) ≥ 0 := by linarith
    have hge : Z - 1 ≤ Real.log Z := by
      by_contra hlt
      have hneg : Real.log Z - (Z - 1) < 0 := by linarith
      have : ε * (Real.log Z - (Z - 1)) < 0 := mul_neg_of_pos_of_neg hε hneg
      linarith
    exact le_antisymm hle1 hge
  have hZ1 : Z = 1 := by
    by_contra hne
    have hlog_ne : Real.log Z ≠ 0 := by
      intro h0
      exact hne (by simpa [h0] using (Real.exp_log hZ_pos).symm)
    have hlt := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hZ_pos] at hlt
    linarith
  have hψn_lse : entropicDualLSEValue c ε μ ψ = motEps c ε μ := by
    rw [← hmax, entropicDualValue_def, entropicDualLSEValue_def]
    change ∑ i, ∫ x, ψ i x ∂μ i - ε * Real.log Z = ε + ∑ i, ∫ x, ψ i x ∂μ i - ε * Z
    rw [hZ1, Real.log_one, mul_zero, mul_one]
    ring
  obtain ⟨a, ha⟩ :=
    exists_ae_eq_add_const_of_entropicDualLSE_eq hK hμK hc hε hφ₀m hψm hC₁ hschr hψn_lse
  obtain ⟨φ₀', C₀, hφ₀'m, hC₀, hφ₀'ae⟩ :=
    exists_bounded_ae_eq_of_isSchroedingerPotential hK hμK hc hε hφ₀m hschr
  have hφ₀_int : ∀ i, Integrable (φ₀ i) (μ i) := fun i ↦
    (Integrable.of_bound (hφ₀'m i).aestronglyMeasurable (C₀ i) (ae_of_all _ (hC₀ i))).congr
      (hφ₀'ae i)
  have hψ_int : ∀ i, Integrable (ψ i) (μ i) := fun i ↦
    Integrable.of_bound (hψm i).aestronglyMeasurable (C₁ i) (ae_of_all _ (hC₁ i))
  have hopt := isSchroedingerPotential_optimality_of_continuousOn hK hμK hc hε hφ₀m hschr
  have hdual_eq : dualValue μ ψ = dualValue μ φ₀ := by
    have h1 : entropicDualLSEValue c ε μ ψ = dualValue μ ψ := by
      rw [entropicDualLSEValue_def, ← dualValue_def]
      change dualValue μ ψ - ε * Real.log Z = dualValue μ ψ
      rw [hZ1, Real.log_one, mul_zero, sub_zero]
    linarith [hopt.2.2.2]
  have hsum_a : ∑ i, a i = 0 := by
    have hcongr : ∀ i, ∫ x, ψ i x ∂μ i = ∫ x, φ₀ i x ∂μ i + a i := fun i ↦ by
      rw [integral_congr_ae (ha i), integral_add (hφ₀_int i) (integrable_const _), integral_const]
      simp
    rw [dualValue_def, dualValue_def] at hdual_eq
    simp_rw [hcongr, Finset.sum_add_distrib] at hdual_eq
    linarith
  exact ⟨a, hsum_a, ha⟩

/-- Every Borel measurable Schrödinger potential tuple `φ` admits a bounded continuous
representative `φ_c : ∀ i, X i →ᵇ ℝ` agreeing `μ i`-almost everywhere on each coordinate,
satisfying `IsSchroedingerPotential c ε μ`, and solving the Schrödinger system pointwise on every
`K i`. -/
theorem exists_continuous_ae_eq_of_isSchroedingerPotential {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K))
    {ε : ℝ} (hε : 0 < ε)
    {φ : ∀ i, X i → ℝ} (hφm : ∀ i, Measurable (φ i))
    (hschr : IsSchroedingerPotential c ε μ φ) :
    ∃ φ_c : ∀ i, X i →ᵇ ℝ,
      IsSchroedingerPotential c ε μ (fun i x ↦ φ_c i x) ∧
      (∀ i, φ i =ᵐ[μ i] fun x ↦ φ_c i x) ∧
      (∀ i : Fin m, ∀ x_i ∈ K i,
        φ_c i x_i = -ε * Real.log
          (∫ x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
            Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ_c j.1 (x_minus j) -
              c (spliceCoord i x_i x_minus)) / ε)
            ∂Measure.pi fun j : {j : Fin m // j ≠ i} ↦ μ j.1)) := by
  obtain ⟨φ₀, hschr₀, -, -, -, hsys₀⟩ :=
    exists_continuous_isSchroedingerPotential hK hμK hc hε
  obtain ⟨a, ha_sum, ha_ae⟩ := exists_ae_eq_add_const_of_isSchroedingerPotential hK hμK hc hε
    hφm (fun i ↦ (φ₀ i).continuous.measurable) hschr hschr₀
  let φ_c : ∀ i, X i →ᵇ ℝ := fun i ↦ φ₀ i + BoundedContinuousFunction.const (X i) (a i)
  have hgibbs_eq : gibbsPlan c ε μ (fun i x ↦ φ_c i x) = gibbsPlan c ε μ (fun i x ↦ φ₀ i x) := by
    simp only [gibbsPlan_def]
    congr 2; ext x
    have hsum_eq : ∑ i, φ_c i (x i) = ∑ i, φ₀ i (x i) := by
      simp only [φ_c, FunLike.coe_add, Pi.add_apply, BoundedContinuousFunction.const_apply,
        Finset.sum_add_distrib, ha_sum, add_zero]
    rw [hsum_eq]
  have hschr_c : IsSchroedingerPotential c ε μ (fun i x ↦ φ_c i x) := by
    rwa [isSchroedingerPotential_iff, hgibbs_eq]
  refine ⟨φ_c, hschr_c, ha_ae, fun i x_i hx_i ↦ ?_⟩
  let μ_minus : Measure (∀ j : {j : Fin m // j ≠ i}, X j.1) := Measure.pi fun j ↦ μ j.1
  let I₀ : ℝ := ∫ x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
    Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ₀ j.1 (x_minus j) -
      c (spliceCoord i x_i x_minus)) / ε) ∂μ_minus
  obtain ⟨c_m, B, hc_m_meas, -, hc_m_bdd, hc_m_eq, _⟩ :=
    exists_measurable_ae_eq_of_continuousOn hK hμK hc
  have hpiK_m : μ_minus (Set.univ.pi fun j : {j : Fin m // j ≠ i} ↦ K j.1)ᶜ = 0 := by
    have hmeas : MeasurableSet (Set.univ.pi fun j : {j : Fin m // j ≠ i} ↦ K j.1) :=
      MeasurableSet.univ_pi fun j ↦ (hK j.1).measurableSet
    refine (MeasureTheory.prob_compl_eq_zero_iff hmeas).2 ?_
    dsimp only [μ_minus]
    rw [Measure.pi_pi]
    exact Finset.prod_eq_one fun j _ ↦
      (MeasureTheory.prob_compl_eq_zero_iff (hK j.1).measurableSet).1 (hμK j.1)
  have hsp_meas : Measurable (fun x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
      spliceCoord i x_i x_minus) := measurable_spliceCoord_fix i x_i
  have hI₀_int : Integrable (fun x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
      Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ₀ j.1 (x_minus j) -
        c (spliceCoord i x_i x_minus)) / ε)) μ_minus := by
    let g₀ : (∀ j : {j : Fin m // j ≠ i}, X j.1) → ℝ := fun x_minus ↦
      Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ₀ j.1 (x_minus j) -
        c_m (spliceCoord i x_i x_minus)) / ε)
    have hg₀_meas : Measurable g₀ := Real.measurable_exp.comp
      ((Measurable.sub (Finset.measurable_sum Finset.univ fun j _ ↦
        (φ₀ j.1).continuous.measurable.comp (measurable_pi_apply j))
        (hc_m_meas.comp hsp_meas)).div_const ε)
    have hg₀_int : Integrable g₀ μ_minus :=
      Integrable.of_bound hg₀_meas.aestronglyMeasurable
        (Real.exp ((∑ j : {j : Fin m // j ≠ i}, ‖φ₀ j.1‖ + B) / ε)) (ae_of_all _ fun x_minus ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hε.le)
          have hsum : ∑ j : {j : Fin m // j ≠ i}, φ₀ j.1 (x_minus j) ≤
              ∑ j : {j : Fin m // j ≠ i}, ‖φ₀ j.1‖ :=
            Finset.sum_le_sum fun j _ ↦
              (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (φ₀ j.1).norm_coe_le_norm _)
          linarith [neg_abs_le (c_m (spliceCoord i x_i x_minus)),
            hc_m_bdd (spliceCoord i x_i x_minus)])
    refine hg₀_int.congr ((ae_iff.2 hpiK_m).mono fun x_minus hx_minus ↦ ?_)
    have hspK : spliceCoord i x_i x_minus ∈ Set.univ.pi K := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; rwa [spliceCoord_self']
      · rw [spliceCoord_of_ne' hji]; exact hx_minus ⟨j, hji⟩ (Set.mem_univ _)
    simp [g₀, hc_m_eq _ hspK]
  have hI₀_pos : 0 < I₀ := by
    dsimp only [I₀]
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hI₀_int]
    have hsupp : Function.support (fun x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1 ↦
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ₀ j.1 (x_minus j) -
          c (spliceCoord i x_i x_minus)) / ε)) = Set.univ := by
      ext x_minus; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have ha_sub : ∑ j : {j : Fin m // j ≠ i}, a j.1 = -a i := by
    have h1 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
    rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun j ↦ j ≠ i) (fun _ ↦ by simp) a] at h1
    linarith
  have hI_eq :
      (∫ x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ_c j.1 (x_minus j) -
          c (spliceCoord i x_i x_minus)) / ε) ∂μ_minus) =
      Real.exp (-a i / ε) * I₀ := by
    have hfac : ∀ x_minus : ∀ j : {j : Fin m // j ≠ i}, X j.1,
        Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ_c j.1 (x_minus j) -
          c (spliceCoord i x_i x_minus)) / ε) =
        Real.exp (-a i / ε) * Real.exp ((∑ j : {j : Fin m // j ≠ i}, φ₀ j.1 (x_minus j) -
          c (spliceCoord i x_i x_minus)) / ε) := fun x_minus ↦ by
      have hsum_eq : ∑ j : {j : Fin m // j ≠ i}, φ_c j.1 (x_minus j) =
          ∑ j : {j : Fin m // j ≠ i}, φ₀ j.1 (x_minus j) + (-a i) := by
        simp only [φ_c, FunLike.coe_add, Pi.add_apply, BoundedContinuousFunction.const_apply,
          Finset.sum_add_distrib, ha_sub]
      rw [hsum_eq, ← Real.exp_add]
      congr 1; ring
    simp_rw [hfac, integral_const_mul]
    rfl
  rw [hI_eq, Real.log_mul (Real.exp_pos _).ne' hI₀_pos.ne', Real.log_exp]
  have h0 := hsys₀ i x_i hx_i
  change φ₀ i x_i + a i = _
  rw [h0]
  change -ε * Real.log I₀ + a i = -ε * (-a i / ε + Real.log I₀)
  field_simp [hε.ne']
  ring

end UniquenessAndRegularity

end Papers.arxiv_2307_03023
