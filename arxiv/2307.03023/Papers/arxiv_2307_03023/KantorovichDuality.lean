module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v3,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2307_03023.MultiMarginalOT

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# Strong Multi-Marginal Kantorovich Duality and Continuous $c$-Conjugate Potentials

This module formalizes strong Kantorovich duality (`motDual_compact_eq_motZero`,
`motDual_eq_motZero`) and existence of continuous $c$-conjugate Kantorovich potentials
(`IsCConjugate`, `exists_compact_cConjugate_potentials`, `exists_cConjugate_potentials_eq_motZero`)
from Section 2 of Nenna and Pegon (2024), formalized under standard Lean axioms.

## Main Definitions & Theorems

* `Papers.«arxiv-2307.03023».IsCConjugate`: multi-marginal $c$-conjugacy of Kantorovich
  potentials.
* `Papers.«arxiv-2307.03023».motDual_compact_eq_motZero`,
  `Papers.«arxiv-2307.03023».motDual_eq_motZero`: strong Kantorovich duality on compact
  and compactly supported spaces.
* `Papers.«arxiv-2307.03023».exists_cConjugate_potentials_eq_motZero`: existence of continuous
  $c$-conjugate potentials attaining `motZero`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction CompactlySupported

namespace Papers.arxiv_2307_03023

section Helpers

private theorem exists_abs_bound_of_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {f : Y → ℝ} (hf : Continuous f) : ∃ B, ∀ y, |f y| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨B, fun y ↦ by simpa using hB y (Set.mem_univ y)⟩

private theorem continuous_integrable_of_compactSpace {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem map_comap_subtype_eq_of_null_compl {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (K : Set X)
    (hK : IsCompact K) (hμK : μ Kᶜ = 0) :
    (μ.comap (Subtype.val : K → X)).map Subtype.val = μ := by
  rw [map_comap_subtype_coe hK.measurableSet, Measure.restrict_eq_self_of_ae_mem hμK]

private theorem isProbabilityMeasure_comap_subtype {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (K : Set X) (hK : IsCompact K) (hμK : μ Kᶜ = 0) :
    IsProbabilityMeasure (μ.comap (Subtype.val : K → X)) where
  measure_univ := by
    have h1 : ((μ.comap (Subtype.val : K → X)).map Subtype.val) Set.univ = 1 := by
      rw [map_comap_subtype_eq_of_null_compl K hK hμK, measure_univ]
    rwa [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ] at h1

private def subtypePiEmb {m : ℕ} {X : Fin m → Type*} (K : ∀ i, Set (X i))
    (y : ∀ i, K i) (i : Fin m) : X i :=
  (y i : X i)

private theorem continuous_subtypePiEmb {m : ℕ} {X : Fin m → Type*}
    [∀ i, TopologicalSpace (X i)] (K : ∀ i, Set (X i)) :
    Continuous (subtypePiEmb K) :=
  continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)

private theorem range_subtypePiEmb {m : ℕ} {X : Fin m → Type*} (K : ∀ i, Set (X i)) :
    Set.range (subtypePiEmb K) = Set.univ.pi K := by
  ext x
  simp only [Set.mem_range, Set.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun ⟨y, hy⟩ i ↦ hy ▸ (y i).2, fun hx ↦ ⟨fun i ↦ ⟨x i, hx i⟩, rfl⟩⟩

private theorem measurableEmbedding_subtypePiEmb {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) :
    MeasurableEmbedding (subtypePiEmb K) where
  injective _ _ h := funext fun i ↦ Subtype.ext (congr_fun h i)
  measurable := Measurable.of_eval fun i ↦
    continuous_subtype_val.measurable.comp (measurable_pi_apply i)
  measurableSet_image' := by
    let C : Set (Set (∀ i, K i)) :=
      {S | ∃ t : ∀ i, Set (K i), (∀ i, MeasurableSet (t i)) ∧ S = Set.univ.pi t}
    have hpi_sys : IsPiSystem C := by
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ -
      refine ⟨fun i ↦ t₁ i ∩ t₂ i, fun i ↦ (ht₁ i).inter (ht₂ i), ?_⟩
      ext y; simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_inter_iff]
      exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    have hgen : (inferInstance : MeasurableSpace (∀ i, K i)) = MeasurableSpace.generateFrom C := by
      refine le_antisymm (iSup_le fun i s hs ↦ ?_)
        (MeasurableSpace.generateFrom_le fun S hS ↦ by
          rcases hS with ⟨t, ht, rfl⟩; exact MeasurableSet.univ_pi ht)
      rcases hs with ⟨A, hA, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨Function.update (fun _ ↦ Set.univ) i A,
        fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using hA
          · simp [hji], ?_⟩
      ext y; simp only [Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun hy j ↦ ?_, fun h ↦ by simpa using h i⟩
      by_cases hji : j = i
      · subst hji; simpa using hy
      · simp [hji]
    intro s hs
    refine MeasurableSpace.induction_on_inter hgen hpi_sys (by simp) ?_ ?_ ?_ s hs
    · rintro _ ⟨t, ht, rfl⟩
      have himg : subtypePiEmb K '' Set.univ.pi t =
          Set.univ.pi (fun i ↦ (Subtype.val : K i → X i) '' t i) := by
        ext x; simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
        constructor
        · rintro ⟨y, hy, rfl⟩ i; exact ⟨y i, hy i, rfl⟩
        · intro hx; choose y hy1 hy2 using hx; exact ⟨y, hy1, funext hy2⟩
      rw [himg]
      exact MeasurableSet.univ_pi fun i ↦
        (MeasurableEmbedding.subtype_coe (hK i).measurableSet).measurableSet_image.2 (ht i)
    · intro t _ ih
      have hinj : Function.Injective (subtypePiEmb K) :=
        fun _ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i)
      rw [Set.image_compl_eq_range_sdiff_image hinj, range_subtypePiEmb]
      exact (MeasurableSet.univ_pi fun i ↦ (hK i).measurableSet).diff ih
    · intro f _ _ ih; rw [Set.image_iUnion]; exact MeasurableSet.iUnion ih

private theorem isMultiCoupling_compl_univ_pi_eq_zero {m : ℕ} {X : Fin m → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {γ : Measure (∀ i, X i)}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) {K : ∀ i, Set (X i)}
    (hKm : ∀ i, MeasurableSet (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    γ (Set.univ.pi K)ᶜ = 0 := by
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ i, Function.eval i ⁻¹' (K i)ᶜ := fun x hx ↦ by
    simpa only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall,
      Set.mem_iUnion, Set.mem_preimage] using hx
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  rw [← Measure.map_apply (measurable_pi_apply i) (hKm i).compl, hγ.marginal_eq i]
  exact hμK i

private theorem isMultiCoupling_map_subtypePiEmb {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i))
    (hμK : ∀ i, μ i (K i)ᶜ = 0) {γK : Measure (∀ i, K i)}
    (hγK : TauCeti.Measure.IsMultiCoupling γK fun i ↦ (μ i).comap (Subtype.val : K i → X i)) :
    TauCeti.Measure.IsMultiCoupling (γK.map (subtypePiEmb K)) μ := by
  refine ⟨fun i ↦ ?_⟩
  rw [Measure.map_map (measurable_pi_apply i) (measurableEmbedding_subtypePiEmb hK).measurable,
    show Function.eval i ∘ subtypePiEmb K = (Subtype.val : K i → X i) ∘ Function.eval i from rfl,
    ← Measure.map_map continuous_subtype_val.measurable (measurable_pi_apply i),
    hγK.marginal_eq i, map_comap_subtype_eq_of_null_compl (K i) (hK i) (hμK i)]

private theorem map_pi_comap_subtype {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0) :
    (Measure.pi fun i ↦ (μ i).comap (Subtype.val : K i → X i)).map (subtypePiEmb K) =
      Measure.pi μ := by
  have : ∀ i, IsProbabilityMeasure ((μ i).comap (Subtype.val : K i → X i)) :=
    fun i ↦ isProbabilityMeasure_comap_subtype (K i) (hK i) (hμK i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurableEmbedding_subtypePiEmb hK).measurable (MeasurableSet.univ_pi hs),
    show subtypePiEmb K ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i ↦ (Subtype.val : K i → X i) ⁻¹' s i) by ext y; simp [subtypePiEmb],
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply continuous_subtype_val.measurable (hs i),
    map_comap_subtype_eq_of_null_compl (K i) (hK i) (hμK i)]


private theorem motZero_comap_subtype_eq {m : ℕ} {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x) :
    motZero (c ∘ subtypePiEmb K) (fun i ↦ (μ i).comap (Subtype.val : K i → X i)) =
      motZero c μ := by
  have : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (hK i)
  have : ∀ i, IsProbabilityMeasure ((μ i).comap (Subtype.val : K i → X i)) :=
    fun i ↦ isProbabilityMeasure_comap_subtype (K i) (hK i) (hμK i)
  let ν : ∀ i, Measure (K i) := fun i ↦ (μ i).comap (Subtype.val : K i → X i)
  let emb := subtypePiEmb K
  have hemb_meas := measurableEmbedding_subtypePiEmb hK
  let cK : (∀ i, K i) → ℝ := c ∘ emb
  have hcK : Continuous cK := hc.comp (continuous_subtypePiEmb K)
  obtain ⟨M, hM⟩ := exists_abs_bound_of_continuous hcK
  have hint_pi_ν : Integrable cK (Measure.pi ν) :=
    Integrable.of_bound hcK.aestronglyMeasurable (max 0 M) (ae_of_all _ fun y ↦ by
      change |c (emb y)| ≤ max 0 M
      rw [abs_of_nonneg (hc0 (emb y))]
      exact ((le_abs_self _).trans (hM y)).trans (le_max_right 0 M))
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨∫ x, c x ∂Measure.pi μ, Measure.pi μ,
      TauCeti.Measure.isMultiCoupling_pi μ,
      by rw [← map_pi_comap_subtype hK hμK]; exact hemb_meas.integrable_map_iff.2 hint_pi_ν,
      rfl⟩ ?_
    rintro v ⟨γ', hγ', hintγ', rfl⟩
    have hγ'K := isMultiCoupling_compl_univ_pi_eq_zero hγ' (fun i ↦ (hK i).measurableSet) hμK
    let γ'K : Measure (∀ i, K i) := γ'.comap emb
    have hγ'K_map : γ'K.map emb = γ' := by
      rw [hemb_meas.map_comap, range_subtypePiEmb,
        Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hγ'K)]
    have hγ'K_coup : TauCeti.Measure.IsMultiCoupling γ'K ν := by
      refine ⟨fun i ↦ (MeasurableEmbedding.subtype_coe (hK i).measurableSet).map_injective ?_⟩
      rw [Measure.map_map continuous_subtype_val.measurable (measurable_pi_apply i),
        show (Subtype.val : K i → X i) ∘ Function.eval i = Function.eval i ∘ emb from rfl,
        ← Measure.map_map (measurable_pi_apply i) hemb_meas.measurable,
        hγ'K_map, hγ'.marginal_eq i, map_comap_subtype_eq_of_null_compl (K i) (hK i) (hμK i)]
    calc motZero cK ν ≤ ∫ y, cK y ∂γ'K := motZero_le_integral (fun y ↦ hc0 (emb y))
          hγ'K_coup (hemb_meas.integrable_map_iff.1 (by rwa [hγ'K_map]))
      _ = ∫ x, c x ∂γ' := by rw [← hγ'K_map, hemb_meas.integral_map c]; rfl
  · refine le_csInf ⟨∫ y, cK y ∂Measure.pi ν, Measure.pi ν,
      TauCeti.Measure.isMultiCoupling_pi ν, hint_pi_ν, rfl⟩ ?_
    rintro v ⟨γK, hγK, hintK, rfl⟩
    calc motZero c μ ≤ ∫ x, c x ∂(γK.map emb) := motZero_le_integral hc0
          (isMultiCoupling_map_subtypePiEmb hK hμK hγK) (hemb_meas.integrable_map_iff.2 hintK)
      _ = ∫ y, cK y ∂γK := hemb_meas.integral_map c


private theorem bddAbove_motDual_set {m : ℕ} {X : Fin m → Type*}
    [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)]
    {c : (∀ i, X i) → ℝ} {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hint_pi : Integrable c (Measure.pi μ)) :
    BddAbove {v : ℝ | ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
      IsDualFeasible c φ ∧ v = dualValue μ φ} := by
  refine ⟨∫ x, c x ∂Measure.pi μ, ?_⟩
  rintro v ⟨φ, hφc, hC_ex, hfeas, rfl⟩
  choose C hC using hC_ex
  exact dualValue_le_integral_of_isMultiCoupling hfeas
    (fun i ↦ Integrable.of_bound (hφc i).aestronglyMeasurable (C i) (ae_of_all _ (hC i)))
    (TauCeti.Measure.isMultiCoupling_pi μ) hint_pi

end Helpers

/-! ### Strong Kantorovich Duality and $c$-Conjugate Potentials -/

section StrongDuality

private def mkBCF {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ z, |f z| ≤ B) : Z →ᵇ ℝ :=
  ⟨⟨f, hf⟩, 2 * max 0 B, fun z₁ z₂ ↦ by
    rw [Real.dist_eq]
    have h1 : |f z₁| ≤ max 0 B := (hB z₁).trans (le_max_right _ _)
    have h2 : |f z₂| ≤ max 0 B := (hB z₂).trans (le_max_right _ _)
    linarith [abs_sub_le (f z₁) 0 (f z₂),
      show |f z₁ - 0| ≤ max 0 B by simpa using h1,
      show |0 - f z₂| ≤ max 0 B by simpa [abs_sub_comm] using h2]⟩

private theorem dualValue_le_motDual_of_isCompact {m : ℕ} {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, OpensMeasurableSpace (Y i)]
    {ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (ν i)]
    {cY : (∀ i, Y i) → ℝ} (hint_pi : Integrable cY (Measure.pi ν))
    {φ : ∀ i, Y i → ℝ} (hφc : ∀ i, Continuous (φ i)) (hfeas : IsDualFeasible cY φ) :
    dualValue ν φ ≤ motDual cY ν :=
  le_csSup (bddAbove_motDual_set hint_pi)
    ⟨φ, hφc, fun i ↦ exists_abs_bound_of_continuous (hφc i), hfeas, rfl⟩

/-- Strong Kantorovich duality on compact metric spaces via Hahn–Banach separation and
Riesz–Markov–Kakutani representation. -/
theorem motDual_compact_eq_motZero {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (ν i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) (hcY0 : ∀ y, 0 ≤ cY y) :
    motDual cY ν = motZero cY ν := by
  obtain ⟨M_c, hMc⟩ := exists_abs_bound_of_continuous hcY
  have hint_pi : Integrable cY (Measure.pi ν) :=
    Integrable.of_bound hcY.aestronglyMeasurable M_c (ae_of_all _ hMc)
  refine le_antisymm (motDual_le_motZero hcY0 hint_pi) ?_
  refine le_of_forall_gt_imp_ge_of_dense fun α hα ↦ ?_
  let E := C(∀ i, Y i, ℝ)
  let sumPot : (∀ i, C(Y i, ℝ)) → E := fun φ ↦
    ⟨fun x ↦ ∑ i, φ i (x i),
      continuous_finsetSum Finset.univ fun i _ ↦ (φ i).continuous.comp (continuous_apply i)⟩
  let U : Set E := {u : E | ∀ x, 0 < u x}
  let W : Set E := {g : E | ∃ (φ : ∀ i, C(Y i, ℝ)) (u : E),
    u ∈ U ∧ α ≤ dualValue ν (fun i y ↦ φ i y) ∧ g = sumPot φ + u}
  have hYne : ∀ i, Nonempty (Y i) := fun i ↦ ⟨(Measure.nonempty_of_neZero (μ := ν i)).some⟩
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro u hu
    obtain ⟨x₀, -, hx₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty u.continuous.continuousOn
    refine ⟨u x₀ / 2, half_pos (hu x₀), fun v hv x ↦ ?_⟩
    have hx₀x : u x₀ ≤ u x := hx₀ (Set.mem_univ x)
    have hdist : dist (v x) (u x) < u x₀ / 2 :=
      lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) hv
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hW_open : IsOpen W := by
    have hW_eq : W = ⋃ (φ : ∀ i, C(Y i, ℝ)) (_ : α ≤ dualValue ν (fun i y ↦ φ i y)),
        (Homeomorph.addLeft (sumPot φ)) '' U := by
      ext g
      simp only [W, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Homeomorph.coe_addLeft,
        exists_prop]
      constructor
      · rintro ⟨φ, u, hu, hval, rfl⟩; exact ⟨φ, hval, u, hu, rfl⟩
      · rintro ⟨φ, hval, u, hu, rfl⟩; exact ⟨φ, u, hu, hval, rfl⟩
    rw [hW_eq]
    exact isOpen_iUnion fun φ ↦ isOpen_iUnion fun _ ↦
      (Homeomorph.addLeft (sumPot φ)).isOpenMap U hU_open
  have hW_conv : Convex ℝ W := by
    rintro g₁ ⟨φ₁, u₁, hu₁, hv₁, rfl⟩ g₂ ⟨φ₂, u₂, hu₂, hv₂, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a • φ₁ i + b • φ₂ i, a • u₁ + b • u₂, fun x ↦ ?_, ?_, ?_⟩
    · dsimp only [E]
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using hu₂ x
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hu₁ x)) (mul_nonneg hb (hu₂ x).le)
    · rw [dualValue_def]
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have hlin : ∀ i, ∫ y, a * φ₁ i y + b * φ₂ i y ∂ν i =
          a * ∫ y, φ₁ i y ∂ν i + b * ∫ y, φ₂ i y ∂ν i := fun i ↦ by
        rw [integral_add ((continuous_integrable_of_compactSpace (φ₁ i).continuous).const_mul a)
            ((continuous_integrable_of_compactSpace (φ₂ i).continuous).const_mul b),
          integral_const_mul, integral_const_mul]
      simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc α = (a + b) * α := by rw [hab, one_mul]
        _ = a * α + b * α := add_mul a b α
        _ ≤ a * dualValue ν (fun i y ↦ φ₁ i y) + b * dualValue ν (fun i y ↦ φ₂ i y) :=
            add_le_add (mul_le_mul_of_nonneg_left hv₁ ha) (mul_le_mul_of_nonneg_left hv₂ hb)
    · ext x; simp [E, sumPot, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  let cE : E := ⟨cY, hcY⟩
  have hcY_notMem : cE ∉ W := by
    rintro ⟨φ, u, hu, hval, heq⟩
    have hfeas : IsDualFeasible cY (fun i y ↦ φ i y) := fun x ↦ by
      have hx : cY x = ∑ i, φ i (x i) + u x := congr_arg (fun f : E ↦ f x) heq
      linarith [hu x]
    linarith [dualValue_le_motDual_of_isCompact hint_pi (fun i ↦ (φ i).continuous) hfeas]
  obtain ⟨Λ, hΛW⟩ := geometric_hahn_banach_open_point hW_conv hW_open hcY_notMem
  let φ₀ : ∀ i, C(Y i, ℝ) := fun i ↦ if i = 0 then ContinuousMap.const (Y i) α else 0
  have hφ₀_val : dualValue ν (fun i y ↦ φ₀ i y) = α := by
    rw [dualValue_def]
    dsimp only [φ₀]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
      Finset.sum_eq_zero (fun i hi ↦ by simp [(Finset.mem_erase.1 hi).1]), add_zero]
    simp
  let D : ℝ := Λ cE - Λ (sumPot φ₀) - Λ 1
  have hΛ_nonpos : ∀ f : E, (∀ x, 0 ≤ f x) → Λ f ≤ 0 := by
    intro f hf
    by_contra hpos
    push Not at hpos
    let s : ℝ := (|D| + 1) / Λ f
    have hs : 0 < s := div_pos (by positivity) hpos
    have hu_s : s • f + 1 ∈ U := fun x ↦ by
      dsimp only [E]
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_one,
        Pi.one_apply, smul_eq_mul]
      linarith [mul_nonneg hs.le (hf x)]
    have hlt := hΛW _ ⟨φ₀, s • f + 1, hu_s, hφ₀_val.ge, rfl⟩
    rw [map_add, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
    dsimp only [D] at hlt
    linarith [le_abs_self (Λ cE - Λ (sumPot φ₀) - Λ 1)]
  have hΛ_ker : ∀ φ : ∀ i, C(Y i, ℝ),
      dualValue ν (fun i y ↦ φ i y) = 0 → Λ (sumPot φ) = 0 := by
    intro φ hφ0
    by_contra hne
    let r : ℝ := (|D| + 1) / Λ (sumPot φ)
    let φ_r : ∀ i, C(Y i, ℝ) := fun i ↦ φ₀ i + r • φ i
    have hφr_val : dualValue ν (fun i y ↦ φ_r i y) = α := by
      rw [dualValue_def]
      simp only [φ_r, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have hlin : ∀ i, ∫ y, φ₀ i y + r * φ i y ∂ν i =
          ∫ y, φ₀ i y ∂ν i + r * ∫ y, φ i y ∂ν i := fun i ↦ by
        rw [integral_add (continuous_integrable_of_compactSpace (φ₀ i).continuous)
            ((continuous_integrable_of_compactSpace (φ i).continuous).const_mul r),
          integral_const_mul]
      simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
      change dualValue ν (fun i y ↦ φ₀ i y) + r * dualValue ν (fun i y ↦ φ i y) = α
      rw [hφ₀_val, hφ0, mul_zero, add_zero]
    have hlt := hΛW _ ⟨φ_r, 1, fun _ ↦ zero_lt_one, hφr_val.ge, rfl⟩
    have hsum_r : sumPot φ_r = sumPot φ₀ + r • sumPot φ := by
      ext x; simp [E, sumPot, φ_r, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_r, map_add, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    dsimp only [D] at hlt
    linarith [le_abs_self (Λ cE - Λ (sumPot φ₀) - Λ 1)]
  have hΛ1_pos : 0 < -Λ 1 := by
    have hnonneg : 0 ≤ -Λ 1 := neg_nonneg.2 (hΛ_nonpos 1 fun _ ↦ zero_le_one)
    rcases hnonneg.eq_or_lt with h0 | hpos
    · have h1_zero : Λ 1 = 0 := neg_eq_zero.1 h0.symm
      have hΛ_all_zero : ∀ f : E, Λ f = 0 := fun f ↦ by
        have hlo : 0 ≤ Λ f := by
          have := hΛ_nonpos (‖f‖ • (1 : E) - f) fun x ↦ by
            dsimp only [E]
            simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply,
              ContinuousMap.coe_one, Pi.one_apply, smul_eq_mul, mul_one, sub_nonneg]
            exact (le_abs_self (f x)).trans (ContinuousMap.norm_coe_le_norm f x)
          rw [map_sub, map_smul, h1_zero, smul_zero, zero_sub] at this; linarith
        have hup : Λ f ≤ 0 := by
          have := hΛ_nonpos (f + ‖f‖ • (1 : E)) fun x ↦ by
            dsimp only [E]
            simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
              ContinuousMap.coe_one, Pi.one_apply, smul_eq_mul, mul_one]
            have hfx : |f x| ≤ ‖f‖ := Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm f x
            linarith [neg_abs_le (f x), hfx]
          rwa [map_add, map_smul, h1_zero, smul_zero, add_zero] at this
        linarith
      have hlt := hΛW (sumPot φ₀ + 1) ⟨φ₀, 1, fun _ ↦ zero_lt_one, hφ₀_val.ge, rfl⟩
      rw [hΛ_all_zero, hΛ_all_zero] at hlt; linarith
    · exact hpos
  let c₀ : ℝ := (-Λ 1)⁻¹
  have hc₀ : 0 < c₀ := inv_pos.2 hΛ1_pos
  let M : C_c(∀ i, Y i, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ c₀ * (-Λ f.toContinuousMap)
      map_add' := fun f g ↦ by
        change c₀ * (-Λ (f.toContinuousMap + g.toContinuousMap)) =
          c₀ * (-Λ f.toContinuousMap) + c₀ * (-Λ g.toContinuousMap)
        rw [map_add]; ring
      map_smul' := fun r f ↦ by
        change c₀ * (-Λ (r • f.toContinuousMap)) = r • (c₀ * (-Λ f.toContinuousMap))
        rw [map_smul, smul_eq_mul, smul_eq_mul]; ring
      monotone' := fun f g hfg ↦ by
        change c₀ * (-Λ f.toContinuousMap) ≤ c₀ * (-Λ g.toContinuousMap)
        refine mul_le_mul_of_nonneg_left ?_ hc₀.le
        have := hΛ_nonpos (g.toContinuousMap - f.toContinuousMap) fun x ↦ sub_nonneg.2 (hfg x)
        rw [map_sub] at this; linarith }
  let γ : Measure (∀ i, Y i) := RealRMK.rieszMeasure M
  have hγ_coup : TauCeti.Measure.IsMultiCoupling γ ν := by
    refine ⟨fun i ↦ Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_⟩
    change ∫ y, g.toContinuousMap y ∂(γ.map (Function.eval i)) = ∫ y, g y ∂ν i
    rw [integral_map (measurable_pi_apply i).aemeasurable
      g.toContinuousMap.continuous.aestronglyMeasurable]
    let g_comp : C_c(∀ j, Y j, ℝ) :=
      ⟨g.toContinuousMap.comp (ContinuousMap.eval i), HasCompactSupport.of_compactSpace _⟩
    change ∫ x, g_comp x ∂γ = ∫ y, g y ∂ν i
    rw [RealRMK.integral_rieszMeasure M g_comp]
    let g_mean : ℝ := ∫ y, g y ∂ν i
    let φ_diff : ∀ j, C(Y j, ℝ) := fun j ↦
      if h : j = i then h ▸ (g.toContinuousMap - ContinuousMap.const (Y i) g_mean) else 0
    have hφ_diff_val : dualValue ν (fun j y ↦ φ_diff j y) = 0 := by
      rw [dualValue_def]
      dsimp only [φ_diff]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Finset.sum_eq_zero (fun j hj ↦ by simp [(Finset.mem_erase.1 hj).1]), add_zero,
        dite_eq_left rfl]
      change ∫ y, (g y - g_mean) ∂ν i = 0
      rw [integral_sub g.integrable (integrable_const g_mean), integral_const]; simp [g_mean]
    have hsum_diff : sumPot φ_diff =
        g.toContinuousMap.comp (ContinuousMap.eval i) - g_mean • (1 : E) := by
      ext x
      dsimp only [E, sumPot, φ_diff, ContinuousMap.coe_mk, ContinuousMap.sub_apply,
        ContinuousMap.comp_apply, ContinuousMap.eval_apply, ContinuousMap.smul_apply,
        ContinuousMap.coe_one, Pi.one_apply, smul_eq_mul, mul_one]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Finset.sum_eq_zero (fun j hj ↦ by simp [(Finset.mem_erase.1 hj).1]), add_zero,
        dite_eq_left rfl]
      simp
    have hΛ_diff : Λ (sumPot φ_diff) = 0 := hΛ_ker φ_diff hφ_diff_val
    rw [hsum_diff, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hΛ_diff
    change c₀ * (-Λ (g.toContinuousMap.comp (ContinuousMap.eval i))) = g_mean
    rw [hΛ_diff]
    calc c₀ * (-(g_mean * Λ 1)) = g_mean * (c₀ * (-Λ 1)) := by ring
      _ = g_mean := by rw [show c₀ * (-Λ 1) = 1 from inv_mul_cancel₀ hΛ1_pos.ne', mul_one]
  have hint_cY_γ : Integrable cY γ := continuous_integrable_of_compactSpace hcY
  have hγ_cost : ∫ x, cY x ∂γ ≤ α := by
    let c_cc : C_c(∀ i, Y i, ℝ) := ⟨cE, HasCompactSupport.of_compactSpace cE⟩
    change ∫ x, c_cc x ∂γ ≤ α
    rw [RealRMK.integral_rieszMeasure M c_cc]
    have hΛ_le : -Λ cE ≤ -Λ (sumPot φ₀) := by
      refine le_of_forall_pos_le_add fun s hs ↦ ?_
      have hs' : 0 < s * c₀ := mul_pos hs hc₀
      have hlt := hΛW _ ⟨φ₀, (s * c₀) • (1 : E), fun _ ↦ by dsimp only [E]; simpa using hs',
        hφ₀_val.ge, rfl⟩
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have hsc : s * c₀ * (-Λ 1) = s := by
        calc s * c₀ * (-Λ 1) = s * (c₀ * (-Λ 1)) := by ring
          _ = s := by rw [show c₀ * (-Λ 1) = 1 from inv_mul_cancel₀ hΛ1_pos.ne', mul_one]
      linarith
    have hM_φ₀ : c₀ * (-Λ (sumPot φ₀)) = α := by
      have hsum₀ : sumPot φ₀ = α • (1 : E) := by
        ext x
        dsimp only [E, sumPot, φ₀, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          ContinuousMap.coe_one, Pi.one_apply, smul_eq_mul, mul_one]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))]
        have htail : ∑ i ∈ Finset.univ.erase (0 : Fin m),
            (if i = 0 then ContinuousMap.const (Y i) α else (0 : C(Y i, ℝ))) (x i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_erase.1 hi).1]
        rw [htail, add_zero]; simp
      rw [hsum₀, map_smul, smul_eq_mul]
      calc c₀ * (-(α * Λ 1)) = α * (c₀ * (-Λ 1)) := by ring
        _ = α := by rw [show c₀ * (-Λ 1) = 1 from inv_mul_cancel₀ hΛ1_pos.ne', mul_one]
    exact (mul_le_mul_of_nonneg_left hΛ_le hc₀.le).trans_eq hM_φ₀
  exact (motZero_le_integral hcY0 hγ_coup hint_cY_γ).trans hγ_cost

/-- Multi-marginal $c$-conjugacy on compact sets `K : ∀ i, Set (X i)` (`\label{c_conjugate}`). -/
def IsCConjugate {m : ℕ} {X : Fin m → Type*} (c : (∀ i, X i) → ℝ)
    (K : ∀ i, Set (X i)) (φ : ∀ i, X i → ℝ) : Prop :=
  ∀ i : Fin m, ∀ x ∈ K i,
    φ i x = sInf {v : ℝ | ∃ y : ∀ j, X j,
      (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧
      v = c y - ∑ j ∈ Finset.univ.erase i, φ j (y j)}

private def cTransformStep {m : ℕ} {Y : Fin m → Type*} (cY : (∀ i, Y i) → ℝ)
    (φ : ∀ i, Y i → ℝ) (i : Fin m) (x : Y i) : ℝ :=
  sInf {v : ℝ | ∃ y : ∀ j, Y j, y i = x ∧ v = cY y - ∑ j ∈ Finset.univ.erase i, φ j (y j)}

private def cUpdate {m : ℕ} {Y : Fin m → Type*} (cY : (∀ i, Y i) → ℝ)
    (φ : ∀ i, Y i → ℝ) (i : Fin m) : ∀ j, Y j → ℝ :=
  Function.update φ i (cTransformStep cY φ i)

private def cSweep {m : ℕ} {Y : Fin m → Type*} (cY : (∀ i, Y i) → ℝ)
    (φ : ∀ i, Y i → ℝ) : ∀ j, Y j → ℝ :=
  (List.finRange m).foldl (cUpdate cY) φ

private theorem cTransformStep_bddBelow {m : ℕ} {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY)
    {φ : ∀ i, Y i → ℝ} (hφ : ∀ i, Continuous (φ i)) (i : Fin m) (x : Y i) :
    BddBelow {v : ℝ | ∃ y : ∀ j, Y j,
      y i = x ∧ v = cY y - ∑ j ∈ Finset.univ.erase i, φ j (y j)} := by
  let g : (∀ j, Y j) → ℝ := fun y ↦ cY y - ∑ j ∈ Finset.univ.erase i, φ j (y j)
  obtain ⟨B, hB⟩ := exists_abs_bound_of_continuous
    (hcY.sub (continuous_finsetSum _ fun j _ ↦ (hφ j).comp (continuous_apply j)))
  exact ⟨-B, by rintro v ⟨y, -, rfl⟩; linarith [neg_abs_le (g y), show |g y| ≤ B from hB y]⟩

private theorem cTransformStep_nonempty {m : ℕ} {Y : Fin m → Type*}
    [∀ i, Nonempty (Y i)] (cY : (∀ i, Y i) → ℝ) (φ : ∀ i, Y i → ℝ) (i : Fin m) (x : Y i) :
    {v : ℝ | ∃ y : ∀ j, Y j,
      y i = x ∧ v = cY y - ∑ j ∈ Finset.univ.erase i, φ j (y j)}.Nonempty := by
  let y₀ : ∀ j, Y j := Function.update (fun j ↦ Classical.arbitrary (Y j)) i x
  exact ⟨cY y₀ - ∑ j ∈ Finset.univ.erase i, φ j (y₀ j), y₀, Function.update_self i x _, rfl⟩

private theorem cTransformStep_antitone {m : ℕ} {Y : Fin m → Type*}
    [∀ i, Nonempty (Y i)] [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY)
    {φ₁ φ₂ : ∀ i, Y i → ℝ} (hφ₂ : ∀ i, Continuous (φ₂ i))
    (hle : ∀ j x, φ₁ j x ≤ φ₂ j x) (i : Fin m) (x : Y i) :
    cTransformStep cY φ₂ i x ≤ cTransformStep cY φ₁ i x := by
  refine le_csInf (cTransformStep_nonempty cY φ₁ i x) ?_
  rintro v ⟨y, hyi, rfl⟩
  exact (csInf_le (cTransformStep_bddBelow hcY hφ₂ i x) ⟨y, hyi, rfl⟩).trans
    (sub_le_sub_left (Finset.sum_le_sum fun j _ ↦ hle j (y j)) _)

private theorem cTransformStep_osc_le {m : ℕ} {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, Nonempty (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {Mc : ℝ} (hMc : ∀ y, |cY y| ≤ Mc)
    {φ : ∀ i, Y i → ℝ} (hφ : ∀ i, Continuous (φ i)) (i : Fin m) (x₁ x₂ : Y i) :
    |cTransformStep cY φ i x₁ - cTransformStep cY φ i x₂| ≤ 2 * Mc := by
  have hstep : ∀ a b : Y i,
      cTransformStep cY φ i a ≤ cTransformStep cY φ i b + 2 * Mc := fun a b ↦ by
    refine sub_le_iff_le_add.1 (le_csInf (cTransformStep_nonempty cY φ i b) ?_)
    rintro v ⟨y, -, rfl⟩
    let y' : ∀ j, Y j := Function.update y i a
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, φ j (y' j) =
        ∑ j ∈ Finset.univ.erase i, φ j (y j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [y', (Finset.mem_erase.1 hj).1]
    have hle1 : cTransformStep cY φ i a ≤ cY y' - ∑ j ∈ Finset.univ.erase i, φ j (y' j) :=
      csInf_le (cTransformStep_bddBelow hcY hφ i a) ⟨y', Function.update_self i a y, rfl⟩
    linarith [(le_abs_self (cY y')).trans (hMc y'), neg_abs_le (cY y), hMc y]
  rw [abs_le]; exact ⟨by linarith [hstep x₂ x₁], by linarith [hstep x₁ x₂]⟩

private theorem cTransformStep_modulus {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, Nonempty (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY)
    {φ : ∀ i, Y i → ℝ} (hφ : ∀ i, Continuous (φ i))
    {ε δ : ℝ} (hδ : 0 < δ)
    (hcδ : ∀ y₁ y₂ : ∀ j, Y j, dist y₁ y₂ < δ → dist (cY y₁) (cY y₂) ≤ ε)
    (i : Fin m) {x₁ x₂ : Y i} (hx : dist x₁ x₂ < δ) :
    dist (cTransformStep cY φ i x₁) (cTransformStep cY φ i x₂) ≤ ε := by
  have hstep : ∀ a b : Y i, dist a b < δ →
      cTransformStep cY φ i a ≤ cTransformStep cY φ i b + ε := fun a b hab ↦ by
    refine sub_le_iff_le_add.1 (le_csInf (cTransformStep_nonempty cY φ i b) ?_)
    rintro v ⟨y, hyb, rfl⟩
    let y' : ∀ j, Y j := Function.update y i a
    have hdist_y : dist y' y < δ := (dist_pi_lt_iff hδ).2 fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [y', hyb] using hab
      · simp [y', hji, hδ]
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, φ j (y' j) =
        ∑ j ∈ Finset.univ.erase i, φ j (y j) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [y', (Finset.mem_erase.1 hj).1]
    have hle1 : cTransformStep cY φ i a ≤ cY y' - ∑ j ∈ Finset.univ.erase i, φ j (y' j) :=
      csInf_le (cTransformStep_bddBelow hcY hφ i a) ⟨y', Function.update_self i a y, rfl⟩
    have hc_diff : cY y' - cY y ≤ ε :=
      (le_abs_self _).trans (Real.dist_eq (cY y') (cY y) ▸ hcδ y' y hdist_y)
    linarith
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hstep x₂ x₁ (dist_comm x₁ x₂ ▸ hx)], by linarith [hstep x₁ x₂ hx]⟩

private theorem cTransformStep_continuous {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, Nonempty (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY)
    {φ : ∀ i, Y i → ℝ} (hφ : ∀ i, Continuous (φ i)) (i : Fin m) :
    Continuous (cTransformStep cY φ i) := by
  rw [Metric.continuous_iff]; intro x ε hε
  obtain ⟨δ, hδ, hcδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hcY) (ε / 2) (half_pos hε)
  exact ⟨δ, hδ, fun x' hx' ↦ lt_of_le_of_lt (cTransformStep_modulus hcY hφ hδ
    (fun y₁ y₂ hy ↦ (hcδ hy).le) i hx') (half_lt_self hε)⟩

private theorem cUpdate_feasible {m : ℕ} {Y : Fin m → Type*}
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY)
    {φ : ∀ i, Y i → ℝ} (hφ : ∀ i, Continuous (φ i)) (i : Fin m) :
    IsDualFeasible cY (cUpdate cY φ i) := by
  intro y
  have hsum : ∑ j, cUpdate cY φ i j (y j) =
      cTransformStep cY φ i (y i) + ∑ j ∈ Finset.univ.erase i, φ j (y j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [cUpdate, Function.update_self]
    exact congr_arg _ (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.1 hj).1])
  rw [hsum]
  have hle : cTransformStep cY φ i (y i) ≤ cY y - ∑ j ∈ Finset.univ.erase i, φ j (y j) :=
    csInf_le (cTransformStep_bddBelow hcY hφ i (y i)) ⟨y, rfl, rfl⟩
  linarith

private theorem le_cUpdate_of_isDualFeasible {m : ℕ} {Y : Fin m → Type*}
    [∀ i, Nonempty (Y i)] {cY : (∀ i, Y i) → ℝ}
    {φ : ∀ i, Y i → ℝ} (hfeas : IsDualFeasible cY φ) (i : Fin m) (j : Fin m) (x : Y j) :
    φ j x ≤ cUpdate cY φ i j x := by
  by_cases hji : j = i
  · subst hji; simp only [cUpdate, Function.update_self, cTransformStep]
    refine le_csInf (cTransformStep_nonempty cY φ j x) ?_
    rintro v ⟨y, hyj, rfl⟩
    have hsum := hfeas y
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hyj] at hsum; linarith
  · simp [cUpdate, hji]

private theorem foldl_cUpdate_props {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, Nonempty (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {Mc : ℝ} (hMc : ∀ y, |cY y| ≤ Mc)
    {ε δ : ℝ} (hδ : 0 < δ)
    (hcδ : ∀ y₁ y₂ : ∀ j, Y j, dist y₁ y₂ < δ → dist (cY y₁) (cY y₂) ≤ ε) :
    ∀ (l : List (Fin m)) (φ : ∀ i, Y i → ℝ),
      (∀ i, Continuous (φ i)) → IsDualFeasible cY φ →
      (∀ i, Continuous (l.foldl (cUpdate cY) φ i)) ∧
      IsDualFeasible cY (l.foldl (cUpdate cY) φ) ∧
      (∀ i x, φ i x ≤ l.foldl (cUpdate cY) φ i x) ∧
      (∀ i ∈ l, ∀ x₁ x₂ : Y i,
        |l.foldl (cUpdate cY) φ i x₁ - l.foldl (cUpdate cY) φ i x₂| ≤ 2 * Mc) ∧
      (∀ i ∈ l, ∀ x₁ x₂ : Y i, dist x₁ x₂ < δ →
        dist (l.foldl (cUpdate cY) φ i x₁) (l.foldl (cUpdate cY) φ i x₂) ≤ ε)
  | [], φ, hφc, hfeas => ⟨hφc, hfeas, fun _ _ ↦ le_rfl,
      fun _ hi ↦ absurd hi List.not_mem_nil, fun _ hi ↦ absurd hi List.not_mem_nil⟩
  | k :: ks, φ, hφc, hfeas => by
    have hφ'c : ∀ i, Continuous (cUpdate cY φ k i) := fun i ↦ by
      by_cases hik : i = k
      · subst hik; simpa [cUpdate] using cTransformStep_continuous hcY hφc i
      · simpa [cUpdate, hik] using hφc i
    have hfeas' : IsDualFeasible cY (cUpdate cY φ k) := cUpdate_feasible hcY hφc k
    obtain ⟨hc_ks, hfeas_ks, hmono_ks, hosc_ks, hmod_ks⟩ :=
      foldl_cUpdate_props hcY hMc hδ hcδ ks (cUpdate cY φ k) hφ'c hfeas'
    have hnot_upd : ∀ (i : Fin m) (l' : List (Fin m)) (ψ : ∀ j, Y j → ℝ),
        i ∉ l' → l'.foldl (cUpdate cY) ψ i = ψ i := by
      intro i l'; induction l' with
      | nil => intro _ _; rfl
      | cons a as iha =>
        intro ψ hnot
        rw [List.foldl_cons, iha _ fun h ↦ hnot (List.mem_cons_of_mem a h)]
        have hne : i ≠ a := fun h ↦ hnot (h ▸ List.mem_cons_self ..)
        simp [cUpdate, hne]
    refine ⟨hc_ks, hfeas_ks,
      fun i x ↦ (le_cUpdate_of_isDualFeasible hfeas k i x).trans (hmono_ks i x),
      fun i hi x₁ x₂ ↦ ?_, fun i hi x₁ x₂ hx ↦ ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hiks
      · rw [List.foldl_cons]
        by_cases hik_mem : i ∈ ks
        · exact hosc_ks i hik_mem x₁ x₂
        · rw [hnot_upd i ks (cUpdate cY φ i) hik_mem]
          simpa [cUpdate] using cTransformStep_osc_le hcY hMc hφc i x₁ x₂
      · exact hosc_ks i hiks x₁ x₂
    · rcases List.mem_cons.1 hi with rfl | hiks
      · rw [List.foldl_cons]
        by_cases hik_mem : i ∈ ks
        · exact hmod_ks i hik_mem x₁ x₂ hx
        · rw [hnot_upd i ks (cUpdate cY φ i) hik_mem]
          simpa [cUpdate] using cTransformStep_modulus hcY hφc hδ hcδ i hx
      · exact hmod_ks i hiks x₁ x₂ hx

private theorem foldl_cUpdate_ge_cTransformStep {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, Nonempty (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {Mc : ℝ} (hMc : ∀ y, |cY y| ≤ Mc)
    {φ_hi : ∀ i, Y i → ℝ} (hφ_hi_c : ∀ i, Continuous (φ_hi i)) :
    ∀ (l : List (Fin m)) (ψ : ∀ i, Y i → ℝ),
      (∀ i, Continuous (ψ i)) → IsDualFeasible cY ψ →
      (∀ i x, l.foldl (cUpdate cY) ψ i x ≤ φ_hi i x) →
      ∀ i ∈ l, ∀ x : Y i, cTransformStep cY φ_hi i x ≤ l.foldl (cUpdate cY) ψ i x
  | [], _, _, _, _, _, hi, _ => absurd hi List.not_mem_nil
  | k :: ks, ψ, hψc, hfeas, hle_top, i, hi, x => by
    have hψ'c : ∀ j, Continuous (cUpdate cY ψ k j) := fun j ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa [cUpdate] using cTransformStep_continuous hcY hψc j
      · simpa [cUpdate, hjk] using hψc j
    have hfeas' : IsDualFeasible cY (cUpdate cY ψ k) := cUpdate_feasible hcY hψc k
    obtain ⟨-, -, hmono_ks, -, -⟩ := foldl_cUpdate_props hcY hMc (ε := 2 * Mc) (δ := 1) zero_lt_one
      (fun y₁ y₂ _ ↦ by rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hMc y₁, hMc y₂]))
      ks (cUpdate cY ψ k) hψ'c hfeas'
    rcases List.mem_cons.1 hi with rfl | hiks
    · have hψ_le_hi : ∀ j z, ψ j z ≤ φ_hi j z := fun j z ↦
        ((le_cUpdate_of_isDualFeasible hfeas i j z).trans (hmono_ks j z)).trans (hle_top j z)
      exact (cTransformStep_antitone hcY hφ_hi_c hψ_le_hi i x).trans
        (by simpa [cUpdate] using hmono_ks i x)
    · exact foldl_cUpdate_ge_cTransformStep hcY hMc hφ_hi_c ks (cUpdate cY ψ k)
        hψ'c hfeas' hle_top i hiks x

private theorem cSweep_props {m : ℕ} {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)] [∀ i, Nonempty (Y i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) {Mc : ℝ} (hMc : ∀ y, |cY y| ≤ Mc)
    {φ : ∀ i, Y i → ℝ} (hφc : ∀ i, Continuous (φ i)) (hfeas : IsDualFeasible cY φ) :
    (∀ i, Continuous (cSweep cY φ i)) ∧
    IsDualFeasible cY (cSweep cY φ) ∧
    (∀ i x, φ i x ≤ cSweep cY φ i x) ∧
    (∀ i, ∀ x₁ x₂ : Y i, |cSweep cY φ i x₁ - cSweep cY φ i x₂| ≤ 2 * Mc) ∧
    (∀ {ε δ : ℝ}, 0 < δ →
      (∀ y₁ y₂ : ∀ j, Y j, dist y₁ y₂ < δ → dist (cY y₁) (cY y₂) ≤ ε) →
      ∀ i, ∀ x₁ x₂ : Y i, dist x₁ x₂ < δ →
        dist (cSweep cY φ i x₁) (cSweep cY φ i x₂) ≤ ε) := by
  obtain ⟨hc1, hf1, hm1, hosc1, _⟩ := foldl_cUpdate_props hcY hMc (ε := 2 * Mc) (δ := 1)
    zero_lt_one
    (fun y₁ y₂ _ ↦ by rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hMc y₁, hMc y₂]))
    (List.finRange m) φ hφc hfeas
  refine ⟨hc1, hf1, hm1, fun i ↦ hosc1 i (List.mem_finRange i), fun hδ hcδ i ↦ ?_⟩
  exact (foldl_cUpdate_props hcY hMc hδ hcδ (List.finRange m) φ hφc hfeas).2.2.2.2 i
    (List.mem_finRange i)

/-- Existence of continuous $c$-conjugate Kantorovich potentials on compact metric spaces. -/
theorem exists_compact_cConjugate_potentials {m : ℕ} [NeZero m] {Y : Fin m → Type*}
    [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    {ν : ∀ i, Measure (Y i)} [∀ i, IsProbabilityMeasure (ν i)]
    {cY : (∀ i, Y i) → ℝ} (hcY : Continuous cY) (hcY0 : ∀ y, 0 ≤ cY y) :
    ∃ φ : ∀ i, Y i → ℝ,
      (∀ i, Continuous (φ i)) ∧ IsDualFeasible cY φ ∧
      IsCConjugate cY (fun _ ↦ Set.univ) φ ∧
      dualValue ν φ = motZero cY ν := by
  have hYne : ∀ i, Nonempty (Y i) := fun i ↦ ⟨(Measure.nonempty_of_neZero (μ := ν i)).some⟩
  let x₀ : ∀ i, Y i := fun i ↦ Classical.arbitrary (Y i)
  obtain ⟨Mc, hMc_abs⟩ := exists_abs_bound_of_continuous hcY
  have hMc0 : 0 ≤ Mc := (abs_nonneg (cY x₀)).trans (hMc_abs x₀)
  have hint_pi : Integrable cY (Measure.pi ν) :=
    Integrable.of_bound hcY.aestronglyMeasurable Mc (ae_of_all _ hMc_abs)
  have hduality : motDual cY ν = motZero cY ν := motDual_compact_eq_motZero hcY hcY0
  have huc : UniformContinuous cY := CompactSpace.uniformContinuous_of_continuous hcY
  have hex_seq : ∀ n : ℕ, ∃ ψ : ∀ i, Y i → ℝ,
      (∀ i, Continuous (ψ i)) ∧ IsDualFeasible cY ψ ∧
      motZero cY ν - 1 / ((n : ℝ) + 1) ≤ dualValue ν ψ ∧
      (∀ i : Fin m, i ≠ 0 → ψ i (x₀ i) = 0) ∧
      (∀ i, ∀ x₁ x₂ : Y i, |ψ i x₁ - ψ i x₂| ≤ 2 * Mc) ∧
      (∀ {ε δ : ℝ}, 0 < δ →
        (∀ y₁ y₂ : ∀ j, Y j, dist y₁ y₂ < δ → dist (cY y₁) (cY y₂) ≤ ε) →
        ∀ i, ∀ x₁ x₂ : Y i, dist x₁ x₂ < δ → dist (ψ i x₁) (ψ i x₂) ≤ ε) := by
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hnonempty : {v : ℝ | ∃ φ : ∀ i, Y i → ℝ,
        (∀ i, Continuous (φ i)) ∧ (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧
        IsDualFeasible cY φ ∧ v = dualValue ν φ}.Nonempty :=
      ⟨0, fun _ _ ↦ 0, fun _ ↦ continuous_const, fun _ ↦ ⟨0, fun _ ↦ by simp⟩,
        fun y ↦ by simpa using hcY0 y, by rw [dualValue_def]; simp⟩
    have hlt_sup : motZero cY ν - 1 / ((n : ℝ) + 1) < motDual cY ν := by linarith [hduality]
    obtain ⟨v, ⟨φ, hφc, _, hfeas, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hnonempty hlt_sup
    let φ₁ := cSweep cY φ
    obtain ⟨hφ₁c, hfeas₁, hmono₁, hosc₁, hmod₁⟩ := cSweep_props hcY hMc_abs hφc hfeas
    let ψ : ∀ i, Y i → ℝ := fun i x ↦
      if i = 0 then φ₁ i x + ∑ j ∈ Finset.univ.erase 0, φ₁ j (x₀ j)
      else φ₁ i x - φ₁ i (x₀ i)
    have hψ_sum : ∀ y : ∀ i, Y i, ∑ i, ψ i (y i) = ∑ i, φ₁ i (y i) := fun y ↦ by
      simp only [ψ]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ φ₁ i (y i)) (Finset.mem_univ (0 : Fin m))]
      simp only [↓reduceIte]
      have htail : ∑ i ∈ Finset.univ.erase (0 : Fin m),
          (if i = 0 then φ₁ i (y i) + ∑ j ∈ Finset.univ.erase 0, φ₁ j (x₀ j)
           else φ₁ i (y i) - φ₁ i (x₀ i)) =
          ∑ i ∈ Finset.univ.erase (0 : Fin m), (φ₁ i (y i) - φ₁ i (x₀ i)) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.1 hi).1]
      rw [htail, Finset.sum_sub_distrib]; ring
    have hψ_val : dualValue ν ψ = dualValue ν φ₁ := by
      rw [dualValue_def, dualValue_def]
      dsimp only [ψ, φ₁]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
        ← Finset.add_sum_erase Finset.univ (fun i ↦ ∫ y, cSweep cY φ i y ∂ν i)
          (Finset.mem_univ (0 : Fin m))]
      simp only [↓reduceIte, integral_add (continuous_integrable_of_compactSpace (hφ₁c 0))
        (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
      have htail : ∑ i ∈ Finset.univ.erase (0 : Fin m),
          ∫ y, (if i = 0 then cSweep cY φ i y + ∑ j ∈ Finset.univ.erase 0, cSweep cY φ j (x₀ j)
                else cSweep cY φ i y - cSweep cY φ i (x₀ i)) ∂ν i =
          ∑ i ∈ Finset.univ.erase (0 : Fin m),
            (∫ y, cSweep cY φ i y ∂ν i - cSweep cY φ i (x₀ i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
        simp only [hi0, ↓reduceIte, integral_sub (continuous_integrable_of_compactSpace (hφ₁c i))
          (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [htail, Finset.sum_sub_distrib]; ring
    have hval_ge : dualValue ν φ ≤ dualValue ν φ₁ :=
      Finset.sum_le_sum fun i _ ↦ integral_mono (continuous_integrable_of_compactSpace (hφc i))
        (continuous_integrable_of_compactSpace (hφ₁c i)) (hmono₁ i)
    refine ⟨ψ, fun i ↦ ?_, fun y ↦ by rw [hψ_sum]; exact hfeas₁ y, by linarith,
      fun i hi ↦ by simp [ψ, hi], fun i x₁ x₂ ↦ ?_, fun hδ hcδ i x₁ x₂ hx ↦ ?_⟩
    · by_cases hi : i = 0 <;> simp only [ψ, hi, ↓reduceIte]
      · exact (hφ₁c i).add continuous_const
      · exact (hφ₁c i).sub continuous_const
    · by_cases hi : i = 0 <;> simp only [ψ, hi, ↓reduceIte,
        add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] <;> exact hosc₁ i x₁ x₂
    · by_cases hi : i = 0 <;> simp only [ψ, hi, ↓reduceIte, Real.dist_eq,
        add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] <;>
        exact Real.dist_eq _ _ ▸ hmod₁ hδ hcδ i x₁ x₂ hx
  choose ψ_seq hψ_cont hψ_feas hψ_val hψ_anchor hψ_osc hψ_mod using hex_seq
  let B_unif : ℝ := 1 + (2 * (m : ℝ) + 4) * Mc
  have hB_unif0 : 0 ≤ B_unif := by positivity
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hψ_bdd : ∀ n i (x : Y i), |ψ_seq n i x| ≤ B_unif := by
    intro n i x
    by_cases hi : i = 0
    · subst hi
      have htop : ψ_seq n 0 x ≤ Mc := by
        have h := hψ_feas n (Function.update x₀ 0 x)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m)),
          Function.update_self] at h
        have htail : ∑ j ∈ Finset.univ.erase (0 : Fin m),
            ψ_seq n j (Function.update x₀ 0 x j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
          simp [Function.update_of_ne hj0, hψ_anchor n j hj0]
        rw [htail, add_zero] at h
        exact h.trans ((le_abs_self _).trans (hMc_abs _))
      have hbot : -B_unif ≤ ψ_seq n 0 x := by
        have hval := hψ_val n
        have hm0 : 0 ≤ motZero cY ν := motZero_nonneg hcY0 ν
        have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have htail_le : ∑ j ∈ Finset.univ.erase (0 : Fin m), ∫ y, ψ_seq n j y ∂ν j ≤
            (m : ℝ) * (2 * Mc) := by
          calc ∑ j ∈ Finset.univ.erase (0 : Fin m), ∫ y, ψ_seq n j y ∂ν j
              ≤ ∑ _ ∈ Finset.univ.erase (0 : Fin m), (2 * Mc) := Finset.sum_le_sum fun j hj ↦ by
                have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
                have hle_j : ∀ y, ψ_seq n j y ≤ 2 * Mc := fun y ↦ by
                  have := hψ_osc n j y (x₀ j); rw [hψ_anchor n j hj0, sub_zero] at this
                  exact (le_abs_self _).trans this
                exact (integral_mono (continuous_integrable_of_compactSpace (hψ_cont n j))
                  (integrable_const _) hle_j).trans_eq (by simp)
            _ ≤ (m : ℝ) * (2 * Mc) := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hcard : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 (Nat.sub_le m 1)
                nlinarith
        have hint0_ge : -1 - (m : ℝ) * (2 * Mc) ≤ ∫ y, ψ_seq n 0 y ∂ν 0 := by
          rw [dualValue_def] at hval
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin m))] at hval
          linarith
        have hint0_le : ∫ y, ψ_seq n 0 y ∂ν 0 ≤ ψ_seq n 0 x + 2 * Mc := by
          calc ∫ y, ψ_seq n 0 y ∂ν 0 ≤ ∫ _, (ψ_seq n 0 x + 2 * Mc) ∂ν 0 :=
                integral_mono (continuous_integrable_of_compactSpace (hψ_cont n 0))
                  (integrable_const _)
                  fun y ↦ by have := (le_abs_self _).trans (hψ_osc n 0 y x); linarith
            _ = ψ_seq n 0 x + 2 * Mc := by simp
        dsimp [B_unif]; nlinarith
      exact abs_le.2 ⟨hbot, htop.trans (by dsimp [B_unif]; nlinarith)⟩
    · have hosc := hψ_osc n i x (x₀ i); rw [hψ_anchor n i hi, sub_zero] at hosc
      exact hosc.trans (by dsimp [B_unif]; nlinarith)
  let bcf_seq : ℕ → ∀ i, Y i →ᵇ ℝ := fun n i ↦ mkBCF (hψ_cont n i) (hψ_bdd n i)
  let A : ∀ i, Set (Y i →ᵇ ℝ) := fun i ↦ Set.range (fun n ↦ bcf_seq n i)
  have hA_comp : IsCompact (Set.univ.pi fun i ↦ closure (A i)) := by
    refine isCompact_univ_pi fun i ↦ BoundedContinuousFunction.arzela_ascoli
      (Set.Icc (-B_unif) B_unif) isCompact_Icc (A i)
      (by rintro _ x ⟨n, rfl⟩; exact abs_le.1 (hψ_bdd n i x)) (fun x ↦ ?_)
    rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hcδ⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
    exact ⟨δ, hδ, by
      rintro x' hx' ⟨_, n, rfl⟩
      exact lt_of_le_of_lt (hψ_mod n hδ (fun y₁ y₂ hy ↦ (hcδ hy).le) i x x'
        (dist_comm x' x ▸ hx')) (half_lt_self hε)⟩
  obtain ⟨φ_lim_bcf, -, ns, hns_mono, hns_tendsto⟩ :=
    hA_comp.tendsto_subseq (x := bcf_seq) (fun n i _ ↦ subset_closure ⟨n, rfl⟩)
  let φ_star : ∀ i, Y i → ℝ := fun i x ↦ φ_lim_bcf i x
  have hφ_star_cont : ∀ i, Continuous (φ_star i) := fun i ↦ (φ_lim_bcf i).continuous
  have hφ_star_pt : ∀ i x, Tendsto (fun k ↦ ψ_seq (ns k) i x) atTop (𝓝 (φ_star i x)) := fun i x ↦
    ((continuous_eval_const x).tendsto (φ_lim_bcf i)).comp (tendsto_pi_nhds.1 hns_tendsto i)
  have hφ_star_feas : IsDualFeasible cY φ_star := fun y ↦ le_of_tendsto_of_tendsto'
    (tendsto_finsetSum Finset.univ fun i _ ↦ hφ_star_pt i (y i))
    tendsto_const_nhds fun k ↦ hψ_feas (ns k) y
  have hφ_star_val : dualValue ν φ_star = motZero cY ν := by
    refine le_antisymm
      ((dualValue_le_motDual_of_isCompact hint_pi hφ_star_cont hφ_star_feas).trans hduality.le) ?_
    have hcont_int : ∀ i, Continuous (fun f : Y i →ᵇ ℝ ↦ ∫ y, f y ∂ν i) := fun i ↦ by
      rw [Metric.continuous_iff]; intro f ε hε
      refine ⟨ε, hε, fun g hfg ↦ ?_⟩
      rw [Real.dist_eq, ← integral_sub (continuous_integrable_of_compactSpace g.continuous)
        (continuous_integrable_of_compactSpace f.continuous)]
      calc ‖∫ y, (g y - f y) ∂ν i‖ ≤ ∫ y, ‖g y - f y‖ ∂ν i := norm_integral_le_integral_norm _
        _ ≤ ∫ _, dist g f ∂ν i := integral_mono
            (continuous_integrable_of_compactSpace (g.continuous.sub f.continuous).norm)
            (integrable_const _) fun y ↦ by
              rw [Real.norm_eq_abs, ← Real.dist_eq]
              exact BoundedContinuousFunction.dist_coe_le_dist y
        _ < ε := by simpa using hfg
    have ht_val : Tendsto (fun k ↦ dualValue ν (ψ_seq (ns k))) atTop (𝓝 (dualValue ν φ_star)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦
        ((hcont_int i).tendsto (φ_lim_bcf i)).comp (tendsto_pi_nhds.1 hns_tendsto i)
    have ht_lo : Tendsto (fun k ↦ motZero cY ν - 1 / ((ns k : ℝ) + 1)) atTop
        (𝓝 (motZero cY ν)) := by
      simpa using tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_natCast_atTop_atTop.comp hns_mono.tendsto_atTop))
    exact le_of_tendsto_of_tendsto' ht_lo ht_val fun k ↦ hψ_val (ns k)
  let iterSweep : ℕ → ∀ i, Y i → ℝ := Nat.rec φ_star fun _ prev ↦ cSweep cY prev
  have hiter_props : ∀ n,
      (∀ i, Continuous (iterSweep n i)) ∧
      IsDualFeasible cY (iterSweep n) ∧
      (∀ i x, iterSweep n i x ≤ iterSweep (n + 1) i x) := by
    intro n; induction n with
    | zero =>
      obtain ⟨-, -, hm1, -, -⟩ := cSweep_props hcY hMc_abs hφ_star_cont hφ_star_feas
      exact ⟨hφ_star_cont, hφ_star_feas, hm1⟩
    | succ n ih =>
      obtain ⟨hc1, hf1, -, -, -⟩ := cSweep_props hcY hMc_abs ih.1 ih.2.1
      obtain ⟨-, -, hm2, -, -⟩ := cSweep_props hcY hMc_abs hc1 hf1
      exact ⟨hc1, hf1, hm2⟩
  have hiter_mono : ∀ i x, Monotone (fun n ↦ iterSweep n i x) := fun i x ↦
    monotone_nat_of_le_succ fun n ↦ (hiter_props n).2.2 i x
  let B_top : ℝ := Mc + ∑ j : Fin m, |φ_star j (x₀ j)|
  have hiter_bdd : ∀ n i (x : Y i), iterSweep n i x ≤ B_top := by
    intro n i x
    have hfeas := (hiter_props n).2.1 (Function.update x₀ i x)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self] at hfeas
    have htail_ge : -∑ j : Fin m, |φ_star j (x₀ j)| ≤
        ∑ j ∈ Finset.univ.erase i, iterSweep n j (Function.update x₀ i x j) := by
      calc -∑ j : Fin m, |φ_star j (x₀ j)|
          ≤ -∑ j ∈ Finset.univ.erase i, |φ_star j (x₀ j)| := neg_le_neg
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ ↦ abs_nonneg _)
        _ = ∑ j ∈ Finset.univ.erase i, -|φ_star j (x₀ j)| := by rw [Finset.sum_neg_distrib]
        _ ≤ ∑ j ∈ Finset.univ.erase i, iterSweep n j (Function.update x₀ i x j) :=
            Finset.sum_le_sum fun j hj ↦ by
              rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
              exact (neg_abs_le (φ_star j (x₀ j))).trans (hiter_mono j (x₀ j) (Nat.zero_le n))
    have hc_le : cY (Function.update x₀ i x) ≤ Mc := (le_abs_self _).trans (hMc_abs _)
    dsimp [B_top]; linarith
  let φ_inf : ∀ i, Y i → ℝ := fun i x ↦ ⨆ n : ℕ, iterSweep n i x
  have hiter_bddAbove : ∀ i x, BddAbove (Set.range fun n : ℕ ↦ iterSweep n i x) := fun i x ↦
    ⟨B_top, by rintro _ ⟨n, rfl⟩; exact hiter_bdd n i x⟩
  have hφ_inf_tendsto : ∀ i x, Tendsto (fun n ↦ iterSweep n i x) atTop (𝓝 (φ_inf i x)) :=
    fun i x ↦ tendsto_atTop_ciSup (hiter_mono i x) (hiter_bddAbove i x)
  have hφ_inf_cont : ∀ i, Continuous (φ_inf i) := by
    intro i; rw [Metric.continuous_iff]; intro x ε hε
    obtain ⟨δ, hδ, hcδ⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x' hx' ↦ ?_⟩
    have hstep : ∀ n : ℕ, |iterSweep (n + 1) i x' - iterSweep (n + 1) i x| ≤ ε / 2 := fun n ↦ by
      have hm := (cSweep_props hcY hMc_abs (hiter_props n).1 (hiter_props n).2.1).2.2.2.2
        hδ (fun y₁ y₂ hy ↦ (hcδ hy).le) i x' x hx'
      simpa [iterSweep, Real.dist_eq] using hm
    have hlim_sub : Tendsto (fun n ↦ iterSweep (n + 1) i x' - iterSweep (n + 1) i x) atTop
        (𝓝 (φ_inf i x' - φ_inf i x)) :=
      ((hφ_inf_tendsto i x').comp (tendsto_add_atTop_nat 1)).sub
        ((hφ_inf_tendsto i x).comp (tendsto_add_atTop_nat 1))
    have habs_le : |φ_inf i x' - φ_inf i x| ≤ ε / 2 :=
      le_of_tendsto' (continuous_abs.continuousAt.tendsto.comp hlim_sub) hstep
    rw [Real.dist_eq]; linarith
  have hφ_inf_feas : IsDualFeasible cY φ_inf := fun y ↦ le_of_tendsto_of_tendsto'
    (tendsto_finsetSum Finset.univ fun i _ ↦ hφ_inf_tendsto i (y i))
    tendsto_const_nhds fun n ↦ (hiter_props n).2.1 y
  have hφ_inf_ge : ∀ i x, φ_star i x ≤ φ_inf i x := fun i x ↦ le_ciSup (hiter_bddAbove i x) 0
  have hstep_le_φ_inf : ∀ i x, cTransformStep cY φ_inf i x ≤ φ_inf i x := fun i x ↦
    (foldl_cUpdate_ge_cTransformStep hcY hMc_abs hφ_inf_cont (List.finRange m) φ_star
      hφ_star_cont hφ_star_feas (fun j z ↦ le_ciSup (hiter_bddAbove j z) 1) i
      (List.mem_finRange i) x).trans (le_ciSup (hiter_bddAbove i x) 1)
  have hφ_inf_conj : IsCConjugate cY (fun _ ↦ Set.univ) φ_inf := by
    intro i x _
    have hfix : cTransformStep cY φ_inf i x = φ_inf i x :=
      le_antisymm (hstep_le_φ_inf i x)
        (by simpa [cUpdate] using le_cUpdate_of_isDualFeasible hφ_inf_feas i i x)
    have hset : {v : ℝ | ∃ y : ∀ j, Y j,
        y i = x ∧ v = cY y - ∑ j ∈ Finset.univ.erase i, φ_inf j (y j)} =
        {v : ℝ | ∃ y : ∀ j, Y j, (∀ j, j ≠ i → y j ∈ Set.univ) ∧ y i = x ∧
          v = cY y - ∑ j ∈ Finset.univ.erase i, φ_inf j (y j)} := by ext v; simp
    rw [← hfix, cTransformStep, hset]
  have hφ_inf_val : dualValue ν φ_inf = motZero cY ν := by
    refine le_antisymm
      ((dualValue_le_motDual_of_isCompact hint_pi hφ_inf_cont hφ_inf_feas).trans hduality.le) ?_
    rw [← hφ_star_val]
    exact Finset.sum_le_sum fun i _ ↦ integral_mono
      (continuous_integrable_of_compactSpace (hφ_star_cont i))
      (continuous_integrable_of_compactSpace (hφ_inf_cont i)) (hφ_inf_ge i)
  exact ⟨φ_inf, hφ_inf_cont, hφ_inf_feas, hφ_inf_conj, hφ_inf_val⟩

/-- Existence of continuous $c$-conjugate Kantorovich potentials `(φ i)` on compact sets
`K i` (`support (μ i) ⊆ K i`), extended continuously to all of `X i` and attaining
`dualValue μ φ = motZero c μ` (`\label{c_conjugate}`). -/
theorem exists_cConjugate_potentials_eq_motZero {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x) :
    ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧
      (∀ x ∈ Set.univ.pi K, ∑ i, φ i (x i) ≤ c x) ∧
      IsCConjugate c K φ ∧
      dualValue μ φ = motZero c μ := by
  have : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (hK i)
  have : ∀ i, IsProbabilityMeasure ((μ i).comap (Subtype.val : K i → X i)) :=
    fun i ↦ isProbabilityMeasure_comap_subtype (K i) (hK i) (hμK i)
  let ν : ∀ i, Measure (K i) := fun i ↦ (μ i).comap (Subtype.val : K i → X i)
  have hKne : ∀ i, Nonempty (K i) := fun i ↦ ⟨(Measure.nonempty_of_neZero (μ := ν i)).some⟩
  let emb := subtypePiEmb K
  let cK : (∀ i, K i) → ℝ := c ∘ emb
  have hcK : Continuous cK := hc.comp (continuous_subtypePiEmb K)
  obtain ⟨φK, hφKc, hφKfeas, hφKconj, hφKval⟩ :=
    exists_compact_cConjugate_potentials (ν := ν) hcK (fun y ↦ hc0 (emb y))
  let φ : ∀ i, X i → ℝ := fun i x ↦
    sInf {v : ℝ | ∃ yK : ∀ j, K j,
      v = c (Function.update (emb yK) i x) - ∑ j ∈ Finset.univ.erase i, φK j (yK j)}
  have hφ_on_K : ∀ (j : Fin m) (z : K j), φ j (z : X j) = φK j z := by
    intro j z
    have hset : {v : ℝ | ∃ yK : ∀ k, K k,
        v = c (Function.update (emb yK) j (z : X j)) -
          ∑ k ∈ Finset.univ.erase j, φK k (yK k)} =
        {v : ℝ | ∃ yK : ∀ k, K k,
          yK j = z ∧ v = cK yK - ∑ k ∈ Finset.univ.erase j, φK k (yK k)} := by
      ext v
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨yK, rfl⟩
        refine ⟨Function.update yK j z, Function.update_self j z yK, ?_⟩
        have hupd : emb (Function.update yK j z) = Function.update (emb yK) j (z : X j) := by
          ext k; by_cases hkj : k = j
          · subst hkj; simp [emb, subtypePiEmb]
          · simp [emb, subtypePiEmb, hkj]
        rw [show cK (Function.update yK j z) = c (emb (Function.update yK j z)) from rfl, hupd]
        exact congr_arg _ (Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.1 hk).1])
      · rintro ⟨yK, hyj, rfl⟩
        refine ⟨yK, ?_⟩
        have hupd : Function.update (emb yK) j (z : X j) = emb yK := by
          ext k; by_cases hkj : k = j
          · subst hkj; simp [emb, subtypePiEmb, hyj]
          · simp [hkj]
        dsimp only [cK, Function.comp_apply]; rw [hupd]
    dsimp only [φ]; rw [hset]
    simpa [IsCConjugate] using (hφKconj j z (Set.mem_univ z)).symm
  have hφ_set_eq : ∀ i x,
      {v : ℝ | ∃ y : ∀ j, X j,
        (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧
        v = c y - ∑ j ∈ Finset.univ.erase i, φ j (y j)} =
      {v : ℝ | ∃ yK : ∀ j, K j,
        v = c (Function.update (emb yK) i x) - ∑ j ∈ Finset.univ.erase i, φK j (yK j)} := by
    intro i x; ext v; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hyK, hyi, rfl⟩
      let yK : ∀ j, K j := fun j ↦
        if hji : j = i then Classical.arbitrary (K j) else ⟨y j, hyK j hji⟩
      refine ⟨yK, ?_⟩
      have hupd : Function.update (emb yK) i x = y := by
        ext j; by_cases hji : j = i
        · subst hji; simp [hyi]
        · simp [yK, emb, subtypePiEmb, hji]
      rw [hupd]
      exact congr_arg _ (Finset.sum_congr rfl fun j hj ↦ by
        have hji : j ≠ i := (Finset.mem_erase.1 hj).1
        rw [show y j = ((⟨y j, hyK j hji⟩ : K j) : X j) from rfl, hφ_on_K j ⟨y j, hyK j hji⟩]
        simp [yK, hji])
    · rintro ⟨yK, rfl⟩
      refine ⟨Function.update (emb yK) i x, fun j hji ↦ ?_, Function.update_self i x _, ?_⟩
      · simp [emb, subtypePiEmb, hji, (yK j).2]
      · exact congr_arg _ (Finset.sum_congr rfl fun j hj ↦ by
          have hji : j ≠ i := (Finset.mem_erase.1 hj).1
          simp [emb, subtypePiEmb, hji, hφ_on_K j (yK j)])
  have hφ_cont : ∀ i, Continuous (φ i) := by
    intro i; rw [Metric.continuous_iff]; intro x₀ ε hε
    let F : X i × (∀ j, K j) → ℝ := fun p ↦
      c (Function.update (emb p.2) i p.1) - ∑ j ∈ Finset.univ.erase i, φK j (p.2 j)
    have hF_cont : Continuous F := (hc.comp (continuous_pi fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using continuous_fst
      · simp only [Function.update_of_ne hji]
        exact continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))).sub
      (continuous_finsetSum _ fun j _ ↦
        (hφKc j).comp ((continuous_apply j).comp continuous_snd))
    have htube : ∀ yK : ∀ j, K j, ∃ δy > 0,
        ∀ p : X i × (∀ j, K j), dist p (x₀, yK) < δy → |F p - F (x₀, yK)| < ε / 8 := fun yK ↦ by
      obtain ⟨δy, hδy, hFy⟩ := Metric.continuous_iff.1 hF_cont (x₀, yK) (ε / 8) (by linarith)
      exact ⟨δy, hδy, fun p hp ↦ by simpa [Real.dist_eq] using hFy p hp⟩
    choose δy hδy_pos hFy using htube
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun yK : ∀ j, K j ↦ Metric.ball yK (δy yK / 2)) (fun _ ↦ Metric.isOpen_ball)
      (fun yK _ ↦ Set.mem_iUnion.2 ⟨yK, Metric.mem_ball_self (half_pos (hδy_pos yK))⟩)
    have hs_ne : s.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
      simpa using hs (Set.mem_univ (fun j ↦ Classical.arbitrary (K j)))
    let δ : ℝ := s.inf' hs_ne (fun yK ↦ δy yK / 2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hs_ne).2 fun yK _ ↦ half_pos (hδy_pos yK)
    have hbdd : ∀ z : X i, BddBelow {v : ℝ | ∃ yK : ∀ j, K j, v = F (z, yK)} := fun z ↦ by
      obtain ⟨B, hB⟩ := exists_abs_bound_of_continuous (hF_cont.comp (Continuous.prodMk_right z))
      exact ⟨-B, by
        rintro v ⟨yK, rfl⟩
        linarith [neg_abs_le (F (z, yK)), show |F (z, yK)| ≤ B from hB yK]⟩
    have hstep : ∀ a b : X i, dist a x₀ < δ → dist b x₀ < δ → φ i a ≤ φ i b + ε / 2 := by
      intro a b ha hb
      refine sub_le_iff_le_add.1 (le_csInf
        ⟨F (b, fun j ↦ Classical.arbitrary (K j)), ⟨fun j ↦ Classical.arbitrary (K j), rfl⟩⟩ ?_)
      rintro v ⟨yK, rfl⟩
      obtain ⟨y₀, hy₀s, hy₀b⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ yK))
      have hδy₀ : δ ≤ δy y₀ / 2 := Finset.inf'_le _ hy₀s
      have hdist_pt : ∀ z : X i, dist z x₀ < δ → dist (z, yK) (x₀, y₀) < δy y₀ := fun z hz ↦ by
        rw [Prod.dist_eq]
        exact max_lt (hz.trans_le (by linarith [hδy_pos y₀]))
          ((Metric.mem_ball.1 hy₀b).trans (by linarith [hδy_pos y₀]))
      have hFa := abs_lt.1 (hFy y₀ (a, yK) (hdist_pt a ha))
      have hFb := abs_lt.1 (hFy y₀ (b, yK) (hdist_pt b hb))
      have hle_a : φ i a ≤ F (a, yK) := csInf_le (hbdd a) ⟨yK, rfl⟩
      linarith
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h0 : dist x₀ x₀ < δ := by simpa using hδ
    exact ⟨by linarith [hstep x₀ x h0 hx], by linarith [hstep x x₀ hx h0]⟩
  refine ⟨φ, hφ_cont, ?_, ?_, ?_⟩
  · intro x hx
    have hxK : ∀ i, x i ∈ K i := fun i ↦ hx i (Set.mem_univ i)
    rw [Finset.sum_congr rfl fun i _ ↦ hφ_on_K i ⟨x i, hxK i⟩]
    exact hφKfeas (fun i ↦ ⟨x i, hxK i⟩)
  · intro i x _; dsimp only [φ]; rw [hφ_set_eq i x]
  · have hsum_eq : dualValue μ φ = dualValue ν φK := Finset.sum_congr rfl fun i _ ↦ by
      rw [← map_comap_subtype_eq_of_null_compl (K i) (hK i) (hμK i),
        integral_map continuous_subtype_val.measurable.aemeasurable
          (hφ_cont i).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun z ↦ hφ_on_K i z)
    rw [hsum_eq, hφKval]
    exact motZero_comap_subtype_eq hK hμK hc hc0

private theorem generalized_tube_lemma_pi :
    ∀ {m : ℕ} {X : Fin m → Type*} [∀ i, TopologicalSpace (X i)]
      {K : ∀ i, Set (X i)} (_ : ∀ i, IsCompact (K i))
      {V : Set (∀ i, X i)} (_ : IsOpen V) (_ : Set.univ.pi K ⊆ V),
      ∃ W : ∀ i, Set (X i), (∀ i, IsOpen (W i)) ∧ (∀ i, K i ⊆ W i) ∧ Set.univ.pi W ⊆ V
  | 0, _, _, _, _, V, _, hKV =>
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun x _ ↦ by
      convert hKV (fun i _ ↦ Fin.elim0 i)⟩
  | n + 1, X, _, K, hK, V, hV, hKV => by
    let e : (∀ i : Fin (n + 1), X i) ≃ₜ X 0 × (∀ j : Fin n, X j.succ) :=
      { toFun := fun x ↦ (x 0, fun j ↦ x j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_apply 0).prodMk
          (continuous_pi fun j ↦ continuous_apply j.succ)
        continuous_invFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    let V' : Set (X 0 × (∀ j : Fin n, X j.succ)) := e.symm ⁻¹' V
    have hV' : IsOpen V' := hV.preimage e.symm.continuous
    have hprod_sub : K 0 ×ˢ Set.univ.pi (fun j : Fin n ↦ K j.succ) ⊆ V' := by
      rintro ⟨x₀, xs⟩ ⟨hx₀, hxs⟩
      exact hKV fun i _ ↦ Fin.cases hx₀ (fun j ↦ hxs j (Set.mem_univ j)) i
    obtain ⟨W₀, Ws, hW₀, hWs, hKW₀, hKWs, hWprod⟩ :=
      generalized_tube_lemma (hK 0) (isCompact_univ_pi fun j ↦ hK j.succ) hV' hprod_sub
    obtain ⟨W_tail, hW_tail_open, hKW_tail, hW_tail_sub⟩ :=
      generalized_tube_lemma_pi (fun j : Fin n ↦ hK j.succ) hWs hKWs
    refine ⟨Fin.cons W₀ W_tail, Fin.cases hW₀ hW_tail_open, Fin.cases hKW₀ hKW_tail, ?_⟩
    intro x hx
    have hmem : (x 0, fun j : Fin n ↦ x j.succ) ∈ W₀ ×ˢ Set.univ.pi W_tail :=
      ⟨by simpa using hx 0 (Set.mem_univ 0),
        fun j _ ↦ by simpa using hx j.succ (Set.mem_univ j.succ)⟩
    have hmem' : e.symm (x 0, fun j : Fin n ↦ x j.succ) ∈ V := hWprod ⟨hmem.1, hW_tail_sub hmem.2⟩
    have hsymm : e.symm (x 0, fun j : Fin n ↦ x j.succ) = x :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rwa [hsymm] at hmem'

/-- Strong Kantorovich duality `motDual c μ = motZero c μ` when each `μ i` is supported on
a compact set `K i`. -/
theorem motDual_eq_motZero {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : Continuous c) (hc0 : ∀ x, 0 ≤ c x)
    (hint_pi : Integrable c (Measure.pi μ)) :
    motDual c μ = motZero c μ := by
  refine le_antisymm (motDual_le_motZero hc0 hint_pi) ?_
  have : ∀ i, CompactSpace (K i) := fun i ↦ isCompact_iff_compactSpace.mp (hK i)
  have : ∀ i, IsProbabilityMeasure ((μ i).comap (Subtype.val : K i → X i)) :=
    fun i ↦ isProbabilityMeasure_comap_subtype (K i) (hK i) (hμK i)
  let ν : ∀ i, Measure (K i) := fun i ↦ (μ i).comap (Subtype.val : K i → X i)
  let emb := subtypePiEmb K
  let cK : (∀ i, K i) → ℝ := c ∘ emb
  have hcK : Continuous cK := hc.comp (continuous_subtypePiEmb K)
  obtain ⟨φK, hφKc, hφKfeas, -, hφKval⟩ :=
    exists_compact_cConjugate_potentials (ν := ν) hcK (fun y ↦ hc0 (emb y))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hext_i : ∀ i : Fin m, ∃ ψ : X i →ᵇ ℝ, ∀ z : K i, ψ (z : X i) = φK i z := fun i ↦ by
    obtain ⟨B, hB⟩ := exists_abs_bound_of_continuous (hφKc i)
    obtain ⟨ψ, -, hψ⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
      (mkBCF (hφKc i) hB) (hK i).isClosed.isClosedEmbedding_subtypeVal
    exact ⟨ψ, fun z ↦ congr_fun hψ z⟩
  choose ψ hψ_eq using hext_i
  let V : Set (∀ i, X i) := {x | ∑ i, ψ i (x i) < c x + η}
  have hV_open : IsOpen V := isOpen_lt
    (continuous_finsetSum Finset.univ fun i _ ↦ (ψ i).continuous.comp (continuous_apply i))
    (hc.add continuous_const)
  have hKV : Set.univ.pi K ⊆ V := fun x hx ↦ by
    change ∑ i, ψ i (x i) < c x + η
    have hxK : ∀ i, x i ∈ K i := fun i ↦ hx i (Set.mem_univ i)
    rw [Finset.sum_congr rfl fun i _ ↦ hψ_eq i ⟨x i, hxK i⟩]
    have hfeasK := hφKfeas (fun i ↦ ⟨x i, hxK i⟩)
    dsimp [cK, emb, subtypePiEmb] at hfeasK
    exact hfeasK.trans_lt (lt_add_of_pos_right _ hη)
  obtain ⟨W, hW_open, hKW, hW_sub⟩ := generalized_tube_lemma_pi hK hV_open hKV
  let R : ℝ := max 1 (∑ i : Fin m, ‖ψ i‖)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_ge : ∀ i (x : X i), |ψ i x| ≤ R := fun i x ↦
    (Real.norm_eq_abs _ ▸ (ψ i).norm_coe_le_norm x).trans
      ((Finset.single_le_sum (fun j _ ↦ norm_nonneg (ψ j)) (Finset.mem_univ i)).trans
        (le_max_right _ _))
  let B_low : ℝ := -(m : ℝ) * R - η - 1
  choose χ hχ_Wc hχ_K hχ_range using fun i : Fin m ↦
    exists_continuous_zero_one_of_isClosed (hW_open i).isClosed_compl (hK i).isClosed
      (Set.disjoint_compl_left_iff_subset.2 (fun x hx ↦ hKW i hx))
  let φ_η : ∀ i, X i → ℝ := fun i x ↦
    χ i x * (ψ i x - η / (m : ℝ)) + (1 - χ i x) * B_low
  have hφ_η_cont : ∀ i, Continuous (φ_η i) := fun i ↦
    ((χ i).continuous.mul ((ψ i).continuous.sub continuous_const)).add
      ((continuous_const.sub (χ i).continuous).mul continuous_const)
  have hφ_η_bdd : ∀ i, ∃ C, ∀ x, |φ_η i x| ≤ C := fun i ↦ by
    refine ⟨R + η / (m : ℝ) + |B_low|, fun x ↦ ?_⟩
    have h0 := (hχ_range i x).1; have h1 := (hχ_range i x).2
    have h2 : |ψ i x - η / (m : ℝ)| ≤ R + η / (m : ℝ) := by
      have := abs_sub_le (ψ i x) 0 (η / (m : ℝ))
      rw [sub_zero, zero_sub, abs_neg, abs_of_pos (div_pos hη hm_pos)] at this
      linarith [hR_ge i x]
    calc |φ_η i x| ≤ |χ i x * (ψ i x - η / (m : ℝ))| + |(1 - χ i x) * B_low| := abs_add_le _ _
      _ = χ i x * |ψ i x - η / (m : ℝ)| + (1 - χ i x) * |B_low| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
      _ ≤ 1 * (R + η / (m : ℝ)) + 1 * |B_low| := by gcongr; linarith
      _ = R + η / (m : ℝ) + |B_low| := by ring
  have hφ_η_feas : IsDualFeasible c φ_η := by
    intro x
    have hm1_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (NeZero.pos m)
    have hR0 : 0 ≤ R := zero_le_one.trans hR1
    have hR_le_mR : R ≤ (m : ℝ) * R := le_mul_of_one_le_left hR0 hm1_ge
    by_cases hxW : x ∈ Set.univ.pi W
    · have hle_i : ∀ i, φ_η i (x i) ≤ ψ i (x i) - η / (m : ℝ) := fun i ↦ by
        have h0 := (hχ_range i (x i)).1; have h1 := (hχ_range i (x i)).2
        have hpsi_lo : -R ≤ ψ i (x i) := by
          linarith [neg_abs_le (ψ i (x i)), hR_ge i (x i)]
        have hdiff : B_low ≤ ψ i (x i) - η / (m : ℝ) := by
          have hdiv_le : η / (m : ℝ) ≤ η := div_le_self hη.le hm1_ge
          simp only [B_low, neg_mul]; linarith [hR_le_mR, hpsi_lo]
        dsimp [φ_η]; nlinarith
      have hsum_le : ∑ i, φ_η i (x i) ≤ ∑ i, (ψ i (x i) - η / (m : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ hle_i i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne'] at hsum_le
      have hV : ∑ i, ψ i (x i) < c x + η := hW_sub hxW
      linarith
    · simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hxW
      obtain ⟨i₀, hi₀⟩ := hxW
      have hval_i₀ : φ_η i₀ (x i₀) = B_low := by simp [φ_η, hχ_Wc i₀ hi₀]
      have hle_all : ∀ j, φ_η j (x j) ≤ R := fun j ↦ by
        have h0 := (hχ_range j (x j)).1; have h1 := (hχ_range j (x j)).2
        have htop1 : ψ j (x j) - η / (m : ℝ) ≤ R := by
          linarith [(le_abs_self (ψ j (x j))).trans (hR_ge j (x j)), div_nonneg hη.le hm_pos.le]
        have htop2 : B_low ≤ R := by dsimp [B_low]; linarith
        dsimp [φ_η]; nlinarith
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hval_i₀]
      have htail : ∑ j ∈ Finset.univ.erase i₀, φ_η j (x j) ≤ ((m - 1 : ℕ) : ℝ) * R :=
        (Finset.sum_le_sum fun j _ ↦ hle_all j).trans (by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)])
      have hm1 : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos m)), Nat.cast_one]
      have hneg : B_low + ((m - 1 : ℕ) : ℝ) * R ≤ 0 := by dsimp [B_low]; nlinarith
      linarith [hc0 x]
  have hval_eq : dualValue μ φ_η = motZero c μ - η := by
    have hsum_eq : dualValue μ φ_η = dualValue ν φK - η := by
      rw [dualValue_def, dualValue_def]
      have hterm : ∀ i : Fin m, ∫ x, φ_η i x ∂μ i = ∫ z, φK i z ∂ν i - η / (m : ℝ) := fun i ↦ by
        conv_lhs => rw [← map_comap_subtype_eq_of_null_compl (K i) (hK i) (hμK i)]
        rw [integral_map continuous_subtype_val.measurable.aemeasurable
          (hφ_η_cont i).aestronglyMeasurable]
        have hae : (fun z : K i ↦ φ_η i (z : X i)) = fun z : K i ↦ φK i z - η / (m : ℝ) := by
          ext z; simp [φ_η, hχ_K i z.2, hψ_eq i z]
        rw [hae, integral_sub (continuous_integrable_of_compactSpace (hφKc i))
          (integrable_const _), integral_const]
        simp; rfl
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hm_pos.ne']
    rw [hsum_eq, hφKval, motZero_comap_subtype_eq hK hμK hc hc0]
  have hle_sSup : dualValue μ φ_η ≤ motDual c μ :=
    le_csSup (bddAbove_motDual_set hint_pi) ⟨φ_η, hφ_η_cont, hφ_η_bdd, hφ_η_feas, rfl⟩
  linarith

/-- Existence of continuous $c$-conjugate Kantorovich potentials `(φ i)` on compact sets `K i`
(`μ i (K i)ᶜ = 0`) attaining `dualValue μ φ = motZero c μ`, requiring only
`ContinuousOn c (Set.univ.pi K)` without global continuity or nonnegativity. -/
theorem exists_cConjugate_potentials_eq_motZero_of_continuousOn {m : ℕ} [NeZero m]
    {X : Fin m → Type*} [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)] {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) :
    ∃ φ : ∀ i, X i → ℝ,
      (∀ i, Continuous (φ i)) ∧
      (∀ x ∈ Set.univ.pi K, ∑ i, φ i (x i) ≤ c x) ∧
      IsCConjugate c K φ ∧
      dualValue μ φ = motZero c μ := by
  obtain ⟨c_ext, M, -, hc_ext, hc_ext0, -, hceq⟩ :=
    exists_continuous_nonneg_extension_of_continuousOn hK hc
  obtain ⟨φ_ext, hφ_cont, hφ_feas, hφ_conj, hφ_val⟩ :=
    exists_cConjugate_potentials_eq_motZero hK hμK hc_ext hc_ext0
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  let s : ℝ := M / (m : ℝ)
  let φ : ∀ i, X i → ℝ := fun i x ↦ φ_ext i x - s
  have hsum_s : ∑ _ : Fin m, s = M := by
    simp [s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm_ne]
  refine ⟨φ, fun i ↦ (hφ_cont i).sub continuous_const, fun x hx ↦ ?_, fun i x hx ↦ ?_, ?_⟩
  · simp only [φ, Finset.sum_sub_distrib, hsum_s]
    linarith [hφ_feas x hx, hceq x hx]
  · have hsum_s_erase : ∑ j ∈ Finset.univ.erase i, s = M - s := by
      have h1 := Finset.add_sum_erase Finset.univ (fun _ : Fin m ↦ s) (Finset.mem_univ i)
      linarith [hsum_s]
    have hset : {v : ℝ | ∃ y : ∀ j, X j, (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧
          v = c y - ∑ j ∈ Finset.univ.erase i, φ j (y j)} =
        (fun w ↦ w - s) '' {v : ℝ | ∃ y : ∀ j, X j, (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧
          v = c_ext y - ∑ j ∈ Finset.univ.erase i, φ_ext j (y j)} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨y, hyK, hyi, rfl⟩
        have hy_pi : y ∈ Set.univ.pi K := fun j _ ↦
          if hji : j = i then hji ▸ hyi ▸ hx else hyK j hji
        refine ⟨c_ext y - ∑ j ∈ Finset.univ.erase i, φ_ext j (y j), ⟨y, hyK, hyi, rfl⟩, ?_⟩
        simp only [φ, Finset.sum_sub_distrib, hsum_s_erase, hceq y hy_pi]
        ring
      · rintro ⟨w, ⟨y, hyK, hyi, rfl⟩, rfl⟩
        have hy_pi : y ∈ Set.univ.pi K := fun j _ ↦
          if hji : j = i then hji ▸ hyi ▸ hx else hyK j hji
        refine ⟨y, hyK, hyi, ?_⟩
        simp only [φ, Finset.sum_sub_distrib, hsum_s_erase, hceq y hy_pi]
        ring
    have hne_ext : {v : ℝ | ∃ y : ∀ j, X j, (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧
        v = c_ext y - ∑ j ∈ Finset.univ.erase i, φ_ext j (y j)}.Nonempty := by
      have hK_ne : ∀ j, (K j).Nonempty := fun j ↦ by
        by_contra hne
        have hsub : (K j)ᶜ = Set.univ := by
          ext z; exact ⟨fun _ ↦ Set.mem_univ z, fun _ hz ↦ hne ⟨z, hz⟩⟩
        have hμj := hμK j
        rw [hsub, measure_univ] at hμj
        exact one_ne_zero hμj
      choose yK hyK using hK_ne
      let y0 : ∀ j, X j := Function.update yK i x
      refine ⟨_, y0, fun j hji ↦ ?_, Function.update_self i x yK, rfl⟩
      simpa [y0, Function.update_of_ne hji] using hyK j
    have hbdd_ext : BddBelow {v : ℝ | ∃ y : ∀ j, X j, (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧
        v = c_ext y - ∑ j ∈ Finset.univ.erase i, φ_ext j (y j)} := by
      have : ∀ j, CompactSpace (K j) := fun j ↦ isCompact_iff_compactSpace.mp (hK j)
      let F : (∀ j, K j) → ℝ := fun yK ↦
        c_ext (Function.update (subtypePiEmb K yK) i x) -
          ∑ j ∈ Finset.univ.erase i, φ_ext j ((yK j : X j))
      have hF_cont : Continuous F :=
        (hc_ext.comp (continuous_pi fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using continuous_const
          · simp only [Function.update_of_ne hji]
            exact continuous_subtype_val.comp ((continuous_apply j).comp continuous_id))).sub
          (continuous_finsetSum _ fun j _ ↦
            (hφ_cont j).comp (continuous_subtype_val.comp (continuous_apply j)))
      obtain ⟨B, hB⟩ := exists_abs_bound_of_continuous hF_cont
      refine ⟨-B, ?_⟩
      rintro v ⟨y, hyK, hyi, rfl⟩
      let yK : ∀ j, K j := fun j ↦
        if hji : j = i then hji ▸ ⟨x, hx⟩ else ⟨y j, hyK j hji⟩
      have hupd : Function.update (subtypePiEmb K yK) i x = y := by
        ext j; by_cases hji : j = i
        · subst hji; simp [hyi]
        · simp [yK, subtypePiEmb, hji]
      have hsum_eq : ∑ j ∈ Finset.univ.erase i, φ_ext j ((yK j : X j)) =
          ∑ j ∈ Finset.univ.erase i, φ_ext j (y j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hji : j ≠ i := (Finset.mem_erase.1 hj).1
          simp [yK, hji]
      have hv_eq : c_ext y - ∑ j ∈ Finset.univ.erase i, φ_ext j (y j) = F yK := by
        dsimp only [F]; rw [hupd, hsum_eq]
      rw [hv_eq]
      linarith [neg_abs_le (F yK), hB yK]
    set T : Set ℝ := {v : ℝ | ∃ y : ∀ j, X j, (∀ j, j ≠ i → y j ∈ K j) ∧ y i = x ∧
      v = c_ext y - ∑ j ∈ Finset.univ.erase i, φ_ext j (y j)}
    have hbdd_im : BddBelow ((fun w ↦ w - s) '' T) := by
      obtain ⟨b, hb⟩ := hbdd_ext
      exact ⟨b - s, by rintro _ ⟨w, hw, rfl⟩; exact sub_le_sub_right (hb hw) s⟩
    have hinf_sub : sInf ((fun w ↦ w - s) '' T) = sInf T - s := by
      refine le_antisymm ?_ ?_
      · refine sub_le_iff_le_add.1 (le_csInf hne_ext fun w hw ↦ ?_)
        linarith [show sInf ((fun w ↦ w - s) '' T) ≤ w - s from csInf_le hbdd_im ⟨w, hw, rfl⟩]
      · refine le_csInf (hne_ext.image _) ?_
        rintro _ ⟨w, hw, rfl⟩
        exact sub_le_sub_right (csInf_le hbdd_ext hw) s
    change φ_ext i x - s = sInf _
    rw [hset, hinf_sub, ← hφ_conj i x hx]
  · have hval : dualValue μ φ = dualValue μ φ_ext - M := by
      rw [dualValue_def, dualValue_def]
      have hterm : ∀ i, ∫ x, (φ_ext i x - s) ∂μ i = ∫ x, φ_ext i x ∂μ i - s := fun i ↦ by
        have hcomp : Continuous (φ_ext i) := hφ_cont i
        have hint : Integrable (φ_ext i) (μ i) := by
          obtain ⟨B, hB⟩ := (hK i).exists_bound_of_continuousOn hcomp.continuousOn
          rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (hμK i))]
          refine Integrable.of_bound hcomp.aestronglyMeasurable (max 0 B) ?_
          exact (ae_restrict_mem (hK i).measurableSet).mono fun x hx ↦
            ((by simpa [Real.norm_eq_abs] using hB x hx : |φ_ext i x| ≤ B)).trans
              (le_max_right 0 B)
        rw [integral_sub hint (integrable_const _), integral_const]
        simp [s]
      simp only [φ, hterm, Finset.sum_sub_distrib, hsum_s]
    have hmot_eq : motZero c_ext μ = motZero c μ + M := by
      rw [eqOn_motZero (fun i ↦ (hK i).measurableSet) hμK hceq,
        motZero_add_const_of_continuousOn hK hμK hc M]
    linarith

/-- Subset strong Kantorovich duality `motDualOn c K μ = motZero c μ` when each `μ i` is
supported on a compact set `K i` and `c` is continuous on `Set.univ.pi K` (without global
continuity or nonnegativity). -/
theorem motDualOn_eq_motZero_of_continuousOn {m : ℕ} [NeZero m] {X : Fin m → Type*}
    [∀ i, MetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) (hμK : ∀ i, μ i (K i)ᶜ = 0)
    {c : (∀ i, X i) → ℝ} (hc : ContinuousOn c (Set.univ.pi K)) :
    motDualOn c K μ = motZero c μ := by
  obtain ⟨B, hB⟩ := (isCompact_univ_pi hK).exists_bound_of_continuousOn hc
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  let c₀ : ℝ := -(B / (m : ℝ))
  have hfeas₀ : IsDualFeasibleOn c K (fun _ _ ↦ c₀) := fun x hx ↦ by
    have hBx : |c x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
    simp only [c₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_neg, mul_div_cancel₀ _ hm_pos.ne']
    linarith [neg_abs_le (c x)]
  have hle : motDualOn c K μ ≤ motZero c μ :=
    motDualOn_le_motZero hK (fun _ _ hx ↦ hx) hμK hc
      ⟨fun _ _ ↦ c₀, fun _ ↦ continuous_const, fun _ ↦ ⟨|c₀|, fun _ ↦ le_rfl⟩, hfeas₀⟩
  obtain ⟨φ, hφ_cont, hφ_feas, -, hφ_val⟩ :=
    exists_cConjugate_potentials_eq_motZero_of_continuousOn hK hμK hc
  have hbdd_i : ∀ i, ∃ B_i : ℝ, ∀ z : K i, |φ i (z : X i)| ≤ B_i := fun i ↦ by
    have : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i)
    exact exists_abs_bound_of_continuous ((hφ_cont i).comp continuous_subtype_val)
  choose B_i hB_i using hbdd_i
  have hext_i : ∀ i : Fin m, ∃ ψ : X i →ᵇ ℝ, ∀ z : K i, ψ (z : X i) = φ i (z : X i) := fun i ↦ by
    have hcontK : Continuous (fun z : K i ↦ φ i (z : X i)) :=
      (hφ_cont i).comp continuous_subtype_val
    obtain ⟨ψ, -, hψ⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding
      (mkBCF hcontK (hB_i i)) (hK i).isClosed.isClosedEmbedding_subtypeVal
    exact ⟨ψ, fun z ↦ congr_fun hψ z⟩
  choose ψ hψ_eq using hext_i
  have hψ_feas : IsDualFeasibleOn c K (fun i x ↦ ψ i x) := fun x hx ↦ by
    have hxK : ∀ i, x i ∈ K i := fun i ↦ hx i (Set.mem_univ i)
    rw [Finset.sum_congr rfl fun i _ ↦ hψ_eq i ⟨x i, hxK i⟩]
    exact hφ_feas x hx
  have hψ_val : dualValue μ (fun i x ↦ ψ i x) = motZero c μ := by
    rw [← hφ_val, dualValue_def, dualValue_def]
    refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
    exact (ae_iff.2 (hμK i)).mono fun y hy ↦ hψ_eq i ⟨y, hy⟩
  have hge : motZero c μ ≤ motDualOn c K μ := by
    rw [← hψ_val]
    exact le_csSup (bddAbove_motDualOn_of_continuousOn hK (fun _ _ hx ↦ hx) hμK hc)
      ⟨fun i x ↦ ψ i x, fun i ↦ (ψ i).continuous,
        fun i ↦ ⟨‖ψ i‖, fun x ↦ by simpa [Real.norm_eq_abs] using (ψ i).norm_coe_le_norm x⟩,
        hψ_feas, rfl⟩
  exact le_antisymm hle hge

end StrongDuality

end Papers.arxiv_2307_03023
