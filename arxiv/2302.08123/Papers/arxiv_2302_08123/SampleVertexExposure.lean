module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v1,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.HypergraphonSample
public import Papers.arxiv_2302_08123.Concentration
public import Papers.arxiv_2302_08123.HypergraphonCodegree

import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Exposure Concentration for Random Hypergraphon Samples

This module establishes bounded-difference Azuma–Hoeffding concentration inequalities on the
hypergraphon sample space `SampleSpace k n` (both unconditionally and conditioned on the root
coordinates `x_{r(L)}` of an `ℓ`-subset `L ⊆ Fin n`) for Section 4 (`Lemma 7`) and Section 5 of
Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`).

## Main declarations

* `Papers.arxiv_2302_08123.sample_vertex_exposure_lower`
* `Papers.arxiv_2302_08123.sample_vertex_exposure_upper`
* `Papers.arxiv_2302_08123.sample_link_subDegree_lower`
* `Papers.arxiv_2302_08123.sample_link_subDegree_upper`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 4 (lines 601–641), Proof of Lemma 7.
  - Section 5 (lines 653–656): minimum `ℓ`-degree sample concentration.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.UniformHypergraph
  UniformHypergraphon
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_08123

section GlobalVertexExposure

private noncomputable def projTagged {α ι : Type*} [Fintype α]
    (tag : α → ι) : (ι → (Fin (Fintype.card α) → ℝ)) → (α → ℝ) :=
  fun z a ↦ z (tag a) (Fintype.equivFin α a)

private noncomputable def uniformCubeMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ unitIntervalMeasure

private instance instIsProbabilityMeasureUniformCube (m : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure m) := by
  dsimp only [uniformCubeMeasure]
  infer_instance

private lemma measurePreserving_projTagged {α ι : Type*} [Fintype α] [Fintype ι]
    (tag : α → ι) :
    MeasurePreserving (projTagged tag)
      (Measure.pi fun _ : ι ↦ uniformCubeMeasure (Fintype.card α))
      (Measure.pi fun _ : α ↦ unitIntervalMeasure) := by
  classical
  have hmeas : Measurable (projTagged tag) :=
    measurable_pi_iff.mpr fun a ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let emb : α ↪ ι × Fin (Fintype.card α) :=
    { toFun := fun a ↦ (tag a, Fintype.equivFin α a)
      inj' := fun a₁ a₂ h ↦ (Fintype.equivFin α).injective (Prod.mk.inj h).2 }
  let fiberSet (i : ι) : Set (Fin (Fintype.card α) → ℝ) :=
    Set.univ.pi fun u : Fin (Fintype.card α) ↦
      if h : ∃ a : α, emb a = (i, u) then s (Classical.choose h) else Set.univ
  have hpre : projTagged tag ⁻¹' Set.univ.pi s = Set.univ.pi fiberSet := by
    ext z
    simp only [projTagged, fiberSet, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hz i u
      split_ifs with h
      · have hspec := Prod.mk.inj (Classical.choose_spec h)
        have hi : tag (Classical.choose h) = i := hspec.1
        have hu : Fintype.equivFin α (Classical.choose h) = u := hspec.2
        have hz' := hz (Classical.choose h)
        rwa [hi, hu] at hz'
      · trivial
    · intro hz a
      have ha := hz (tag a) (Fintype.equivFin α a)
      have hex : ∃ a' : α, emb a' = (tag a, Fintype.equivFin α a) := ⟨a, rfl⟩
      simp only [hex, ↓reduceDIte] at ha
      have hch : Classical.choose hex = a := emb.injective (Classical.choose_spec hex)
      rwa [hch] at ha
  rw [hpre, Measure.pi_pi _ fiberSet]
  have hfib_val : ∀ i : ι,
      uniformCubeMeasure (Fintype.card α) (fiberSet i) =
        ∏ a ∈ Finset.univ.filter (fun a : α ↦ tag a = i), unitIntervalMeasure (s a) := by
    intro i
    dsimp only [uniformCubeMeasure, fiberSet]
    rw [Measure.pi_pi]
    let imgI : Finset (Fin (Fintype.card α)) :=
      (Finset.univ.filter (fun a : α ↦ tag a = i)).image (Fintype.equivFin α)
    rw [← Finset.prod_subset (Finset.subset_univ imgI)]
    · rw [Finset.prod_image fun a _ b _ h ↦ (Fintype.equivFin α).injective h]
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have htag : tag a = i := (Finset.mem_filter.mp ha).2
      have hex : ∃ a' : α, emb a' = (i, Fintype.equivFin α a) :=
        ⟨a, Prod.ext htag rfl⟩
      have hch : Classical.choose hex = a :=
        emb.injective ((Classical.choose_spec hex).trans (Prod.ext htag.symm rfl))
      simp [hex, hch]
    · intro u _ hnot
      have hnot' : ¬ ∃ a : α, emb a = (i, u) := by
        rintro ⟨a, ha⟩
        have h1 := Prod.mk.inj ha
        apply hnot
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1.1⟩, h1.2⟩
      simp [hnot']
  simp_rw [hfib_val]
  rw [← Finset.prod_biUnion]
  · congr 1
    ext a
    simp
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)

/-- **Tagged product lower-tail Azuma–Hoeffding concentration**: for any finite index type `α`
partitioned by `tag : α → ι` into `Fintype.card ι` groups, if changing coordinates `x a` with
`tag a = i` changes `g x` by at most `B`, then `ℙ[g x ≤ 𝔼[g] - t] ≤ exp(-2 t^2 / (|ι| B^2))`. -/
theorem pi_tagged_exposure_lower {α ι : Type*} [Fintype α] [Fintype ι]
    (tag : α → ι) (g : (α → ℝ) → ℝ) (hg : Measurable g) (B : ℝ)
    (hbd : ∀ (i : ι) (x x' : α → ℝ), (∀ a, tag a ≠ i → x a = x' a) → |g x - g x'| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : α ↦ unitIntervalMeasure).real
        {x | g x ≤ (∫ y, g y ∂Measure.pi fun _ : α ↦ unitIntervalMeasure) - t} ≤
      Real.exp (-2 * t ^ 2 / ((Fintype.card ι : ℝ) * B ^ 2)) := by
  have hmp := measurePreserving_projTagged tag
  let μPi := Measure.pi fun _ : α ↦ unitIntervalMeasure
  let μBig := Measure.pi fun _ : ι ↦ uniformCubeMeasure (Fintype.card α)
  let f : (ι → (Fin (Fintype.card α) → ℝ)) → ℝ := fun z ↦ g (projTagged tag z)
  have hf_meas : Measurable f := hg.comp hmp.measurable
  have hf_bd : ∀ (i : ι) (z z' : ι → (Fin (Fintype.card α) → ℝ)),
      (∀ l, l ≠ i → z l = z' l) → |f z - f z'| ≤ B := by
    intro i z z' hdiff
    refine hbd i (projTagged tag z) (projTagged tag z') fun a ha ↦ ?_
    dsimp only [projTagged]
    rw [hdiff (tag a) ha]
  have hint_eq : (∫ z, f z ∂μBig) = ∫ y, g y ∂μPi := by
    dsimp only [μPi, μBig]
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)]
  have hmeas_eq :
      μPi.real {x | g x ≤ (∫ y, g y ∂μPi) - t} =
      μBig.real {z | f z ≤ (∫ y, f y ∂μBig) - t} := by
    rw [← hint_eq]
    dsimp only [μPi, μBig]
    rw [← hmp.map_eq]
    dsimp only [Measure.real]
    rw [Measure.map_apply hmp.measurable (measurableSet_le hg measurable_const)]
    rfl
  rw [hmeas_eq]
  have haz := azuma_bounded_diff_lower (uniformCubeMeasure (Fintype.card α)) f hf_meas
    (fun _ : ι ↦ B) hf_bd ht
  have hsum : (∑ _i : ι, B ^ 2) = (Fintype.card ι : ℝ) * B ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rwa [hsum] at haz

/-- **Tagged product upper-tail Azuma–Hoeffding concentration**. -/
theorem pi_tagged_exposure_upper {α ι : Type*} [Fintype α] [Fintype ι]
    (tag : α → ι) (g : (α → ℝ) → ℝ) (hg : Measurable g) (B : ℝ)
    (hbd : ∀ (i : ι) (x x' : α → ℝ), (∀ a, tag a ≠ i → x a = x' a) → |g x - g x'| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : α ↦ unitIntervalMeasure).real
        {x | (∫ y, g y ∂Measure.pi fun _ : α ↦ unitIntervalMeasure) + t ≤ g x} ≤
      Real.exp (-2 * t ^ 2 / ((Fintype.card ι : ℝ) * B ^ 2)) := by
  have hmp := measurePreserving_projTagged tag
  let μPi := Measure.pi fun _ : α ↦ unitIntervalMeasure
  let μBig := Measure.pi fun _ : ι ↦ uniformCubeMeasure (Fintype.card α)
  let f : (ι → (Fin (Fintype.card α) → ℝ)) → ℝ := fun z ↦ g (projTagged tag z)
  have hf_meas : Measurable f := hg.comp hmp.measurable
  have hf_bd : ∀ (i : ι) (z z' : ι → (Fin (Fintype.card α) → ℝ)),
      (∀ l, l ≠ i → z l = z' l) → |f z - f z'| ≤ B := by
    intro i z z' hdiff
    refine hbd i (projTagged tag z) (projTagged tag z') fun a ha ↦ ?_
    dsimp only [projTagged]
    rw [hdiff (tag a) ha]
  have hint_eq : (∫ z, f z ∂μBig) = ∫ y, g y ∂μPi := by
    dsimp only [μPi, μBig]
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)]
  have hmeas_eq :
      μPi.real {x | (∫ y, g y ∂μPi) + t ≤ g x} =
      μBig.real {z | (∫ y, f y ∂μBig) + t ≤ f z} := by
    rw [← hint_eq]
    dsimp only [μPi, μBig]
    rw [← hmp.map_eq]
    dsimp only [Measure.real]
    rw [Measure.map_apply hmp.measurable (measurableSet_le measurable_const hg)]
    rfl
  rw [hmeas_eq]
  have haz := azuma_bounded_diff_upper (uniformCubeMeasure (Fintype.card α)) f hf_meas
    (fun _ : ι ↦ B) hf_bd ht
  have hsum : (∑ _i : ι, B ^ 2) = (Fintype.card ι : ℝ) * B ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rwa [hsum] at haz

/-- **Global vertex-exposure lower-tail concentration on `SampleSpace k n`**. -/
theorem sample_vertex_exposure_lower {k n : ℕ}
    (g : SampleSpace k n → ℝ) (hg : Measurable g) (B : ℝ)
    (hbd : ∀ (i : Fin n) (ω ω' : SampleSpace k n),
      (∀ S : BoundedSubIdx (Fin n) k, S.1.max' (Finset.card_pos.mp S.2.1) ≠ i → ω S = ω' S) →
      |g ω - g ω'| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure k n).real {ω | g ω ≤ (∫ y, g y ∂sampleMeasure k n) - t} ≤
      Real.exp (-2 * t ^ 2 / ((n : ℝ) * B ^ 2)) := by
  simpa [sampleMeasure_def, Fintype.card_fin] using
    pi_tagged_exposure_lower (fun S : BoundedSubIdx (Fin n) k ↦ S.1.max' (Finset.card_pos.mp S.2.1))
      g hg B hbd ht

/-- **Global vertex-exposure upper-tail concentration on `SampleSpace k n`**. -/
theorem sample_vertex_exposure_upper {k n : ℕ}
    (g : SampleSpace k n → ℝ) (hg : Measurable g) (B : ℝ)
    (hbd : ∀ (i : Fin n) (ω ω' : SampleSpace k n),
      (∀ S : BoundedSubIdx (Fin n) k, S.1.max' (Finset.card_pos.mp S.2.1) ≠ i → ω S = ω' S) →
      |g ω - g ω'| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure k n).real {ω | (∫ y, g y ∂sampleMeasure k n) + t ≤ g ω} ≤
      Real.exp (-2 * t ^ 2 / ((n : ℝ) * B ^ 2)) := by
  simpa [sampleMeasure_def, Fintype.card_fin] using
    pi_tagged_exposure_upper (fun S : BoundedSubIdx (Fin n) k ↦ S.1.max' (Finset.card_pos.mp S.2.1))
      g hg B hbd ht

end GlobalVertexExposure

section LinkVertexExposure

/-- Extract the root vector `x_{r(L)} ∈ [0,1]^{r([ℓ])}` from `ω : SampleSpace k n` along an
ordered embedding `φ : Fin ℓ ↪ Fin n`. -/
def restrictRootCoord {k n ℓ : ℕ} (hℓk : ℓ ≤ k) (φ : Fin ℓ ↪ Fin n)
    (ω : SampleSpace k n) : BoundedSubIdx (Fin ℓ) ℓ → ℝ :=
  fun T ↦ ω ⟨T.1.map φ, by simp [T.2.1], (Finset.card_map φ).trans_le (T.2.2.trans hℓk)⟩

/-- Definitional unfolding of `restrictRootCoord`. -/
lemma restrictRootCoord_apply {k n ℓ : ℕ} (hℓk : ℓ ≤ k) (φ : Fin ℓ ↪ Fin n)
    (ω : SampleSpace k n) (T : BoundedSubIdx (Fin ℓ) ℓ) :
    restrictRootCoord hℓk φ ω T =
      ω ⟨T.1.map φ, by simp [T.2.1], (Finset.card_map φ).trans_le (T.2.2.trans hℓk)⟩ := rfl

lemma measurable_restrictRootCoord {k n ℓ : ℕ} (hℓk : ℓ ≤ k) (φ : Fin ℓ ↪ Fin n) :
    Measurable (restrictRootCoord (k := k) (n := n) hℓk φ) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private abbrev RootSubIdx (k n : ℕ) (L : Finset (Fin n)) : Type :=
  {S : BoundedSubIdx (Fin n) k // S.1 ⊆ L}

private abbrev NonRootSubIdx (k n : ℕ) (L : Finset (Fin n)) : Type :=
  {S : BoundedSubIdx (Fin n) k // ¬ (S.1 ⊆ L)}

private def mergeRootNonRoot {k n : ℕ} (L : Finset (Fin n))
    (xL : RootSubIdx k n L → ℝ) (yL : NonRootSubIdx k n L → ℝ) : SampleSpace k n :=
  fun S ↦ if hS : S.1 ⊆ L then xL ⟨S, hS⟩ else yL ⟨S, hS⟩

private lemma measurePreserving_mergeRootNonRoot {k n : ℕ} (L : Finset (Fin n)) :
    MeasurePreserving (fun p : (RootSubIdx k n L → ℝ) × (NonRootSubIdx k n L → ℝ) ↦
        mergeRootNonRoot L p.1 p.2)
      ((Measure.pi fun _ : RootSubIdx k n L ↦ unitIntervalMeasure).prod
        (Measure.pi fun _ : NonRootSubIdx k n L ↦ unitIntervalMeasure))
      (sampleMeasure k n) := by
  classical
  have hmeas : Measurable (fun p : (RootSubIdx k n L → ℝ) × (NonRootSubIdx k n L → ℝ) ↦
      mergeRootNonRoot L p.1 p.2) :=
    measurable_pi_iff.mpr fun S ↦ by
      dsimp only [mergeRootNonRoot]
      split_ifs with hS
      · exact (measurable_pi_apply (⟨S, hS⟩ : RootSubIdx k n L)).comp measurable_fst
      · exact (measurable_pi_apply (⟨S, hS⟩ : NonRootSubIdx k n L)).comp measurable_snd
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let s₁ : RootSubIdx k n L → Set ℝ := fun S ↦ s S.1
  let s₂ : NonRootSubIdx k n L → Set ℝ := fun S ↦ s S.1
  have hpre :
      (fun p : (RootSubIdx k n L → ℝ) × (NonRootSubIdx k n L → ℝ) ↦
        mergeRootNonRoot L p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
    ext ⟨xL, yL⟩
    simp only [mergeRootNonRoot, s₁, s₂, Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun S ↦ ?_, fun S ↦ ?_⟩
      · have hS := h S.1
        simp only [S.2, ↓reduceDIte] at hS
        exact hS
      · have hS := h S.1
        simp only [S.2, ↓reduceDIte] at hS
        exact hS
    · rintro ⟨hx, hy⟩ S
      split_ifs with hS
      · exact hx ⟨S, hS⟩
      · exact hy ⟨S, hS⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi _ s₁, Measure.pi_pi _ s₂]
  conv_rhs =>
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun S : BoundedSubIdx (Fin n) k ↦ S.1 ⊆ L)]
  congr 1
  · refine Finset.prod_bij (fun S _ ↦ S.1)
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · refine Finset.prod_bij (fun S _ ↦ S.1)
      (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

lemma measurable_subDegree_sampleHypergraph {k n : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k)
    (L : Finset (Fin n)) :
    Measurable (fun ω : SampleSpace k n ↦ (subDegree (sampleHypergraph W hk n ω) L : ℝ)) := by
  classical
  have heq : (fun ω : SampleSpace k n ↦ (subDegree (sampleHypergraph W hk n ω) L : ℝ)) =
      fun ω ↦ ∑ e ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        if L ⊆ e ∧ e ∈ (sampleHypergraph W hk n ω).edges then (1 : ℝ) else 0 := by
    funext ω
    rw [subDegree_def]
    have hsum : (#((sampleHypergraph W hk n ω).edges.filter (L ⊆ ·)) : ℝ) =
        ∑ e ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          if L ⊆ e ∧ e ∈ (sampleHypergraph W hk n ω).edges then (1 : ℝ) else 0 := by
      symm
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h3, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(sampleHypergraph W hk n ω).edge_card e h1, h2, h1⟩⟩
    exact hsum
  rw [heq]
  refine Finset.measurable_fun_sum _ fun e he ↦ ?_
  have hek : #e = k := (Finset.mem_powersetCard.mp he).2
  by_cases hLe : L ⊆ e
  · have hmeas_ev :
        MeasurableSet {ω : SampleSpace k n | e ∈ (sampleHypergraph W hk n ω).edges} := by
      have heq_ev : {ω : SampleSpace k n | e ∈ (sampleHypergraph W hk n ω).edges} =
          {ω : SampleSpace k n |
            ω ⟨e, by omega, by omega⟩ < W.edgeEval e hek (fun B ↦ ω ⟨B.1, B.2.1, by omega⟩)} := by
        ext ω
        exact mem_edges_sampleHypergraph_iff W hk n ω e hek
      rw [heq_ev]
      exact measurableSet_lt (measurable_pi_apply _)
        ((W.measurable_edgeEval e hek).comp (measurable_pi_iff.mpr fun B ↦ measurable_pi_apply _))
    have hfun : (fun ω : SampleSpace k n ↦
          if L ⊆ e ∧ e ∈ (sampleHypergraph W hk n ω).edges then (1 : ℝ) else 0) =
        {ω : SampleSpace k n | e ∈ (sampleHypergraph W hk n ω).edges}.indicator (fun _ ↦ 1) := by
      funext ω
      simp [hLe, Set.indicator_apply]
    rw [hfun]
    exact measurable_const.indicator hmeas_ev
  · simp [hLe]

private def rootCoordOfSub {k n ℓ : ℕ} (hℓk : ℓ ≤ k) (L : Finset (Fin n)) (φ : Fin ℓ ↪ Fin n)
    (hφ : ∀ j : Fin ℓ, φ j ∈ L) (xL : RootSubIdx k n L → ℝ) :
    BoundedSubIdx (Fin ℓ) ℓ → ℝ := fun T ↦
  xL ⟨⟨T.1.map φ, by simp [T.2.1], (Finset.card_map φ).trans_le (T.2.2.trans hℓk)⟩,
    fun u hu ↦ by
      rcases Finset.mem_map.mp hu with ⟨j, _, rfl⟩
      exact hφ j⟩

private lemma integral_fiber_subDegree_sampleHypergraph {k n ℓ : ℕ} (hℓk : ℓ < k)
    (W : Hypergraphon k) (φ : Fin ℓ ↪ Fin n) (xL : RootSubIdx k n (Finset.univ.image φ) → ℝ) :
    let L := Finset.univ.image φ
    let νL := Measure.pi fun _ : NonRootSubIdx k n L ↦ unitIntervalMeasure
    let xOf : BoundedSubIdx (Fin ℓ) ℓ → ℝ :=
      rootCoordOfSub hℓk.le L φ (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) xL
    (∫ yL, (subDegree (sampleHypergraph W (by omega) n (mergeRootNonRoot L xL yL)) L : ℝ) ∂νL) =
      hypergraphonSubDegree k ℓ W xOf * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) := by
  classical
  intro L νL xOf
  have hk : 1 ≤ k := by omega
  let supSets : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter (L ⊆ ·)
  have hL_card : #L = ℓ := by
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
  have hsup_card : #supSets = (n - ℓ).choose (k - ℓ) := by
    have hbij : #supSets = #((Finset.univ \ L).powersetCard (k - ℓ)) := by
      refine Finset.card_bij (fun e _ ↦ e \ L)
        (fun e he ↦ ?_)
        (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
        (fun B hB ↦ ?_)
      · obtain ⟨hek_mem, hLe⟩ := Finset.mem_filter.mp he
        have hek : #e = k := (Finset.mem_powersetCard.mp hek_mem).2
        refine Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ e) le_rfl, ?_⟩
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hLe, hek, hL_card]
      · obtain ⟨_, hLe₁⟩ := Finset.mem_filter.mp he₁
        obtain ⟨_, hLe₂⟩ := Finset.mem_filter.mp he₂
        calc e₁ = (e₁ \ L) ∪ L := (Finset.sdiff_union_of_subset hLe₁).symm
          _ = (e₂ \ L) ∪ L := by rw [hEq]
          _ = e₂ := Finset.sdiff_union_of_subset hLe₂
      · obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB
        have hdisj : Disjoint B L :=
          Finset.disjoint_left.mpr fun v hvB hvL ↦ (Finset.mem_sdiff.mp (hB_sub hvB)).2 hvL
        refine ⟨B ∪ L, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
        rw [Finset.card_union_of_disjoint hdisj, hB_card, hL_card, Nat.sub_add_cancel hℓk.le]
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, hL_card]
  have hsum_fn : ∀ yL : NonRootSubIdx k n L → ℝ,
      (subDegree (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)) L : ℝ) =
      ∑ e ∈ supSets, if e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges then
        (1 : ℝ) else 0 := by
    intro yL
    rw [subDegree_def]
    symm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    simp only [supSets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun ⟨⟨_, hLe⟩, he_mem⟩ ↦ ⟨he_mem, hLe⟩,
      fun ⟨he_mem, hLe⟩ ↦ ⟨⟨(sampleHypergraph W hk n _).edge_card e he_mem, hLe⟩, he_mem⟩⟩
  simp_rw [hsum_fn]
  have hint_term : ∀ e ∈ supSets,
      Integrable (fun yL : NonRootSubIdx k n L → ℝ ↦
        if e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges then
          (1 : ℝ) else 0) νL := by
    intro e _
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun yL ↦ by split_ifs <;> simp)
    have hmeas_m : Measurable (fun yL : NonRootSubIdx k n L → ℝ ↦ mergeRootNonRoot L xL yL) :=
      measurable_pi_iff.mpr fun S ↦ by
        dsimp only [mergeRootNonRoot]
        split_ifs with hS
        · exact measurable_const
        · exact measurable_pi_apply (⟨S, hS⟩ : NonRootSubIdx k n L)
    have hmeas_ev : MeasurableSet
        {yL : NonRootSubIdx k n L → ℝ |
          e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges} := by
      have heq_ev :
          {yL : NonRootSubIdx k n L → ℝ |
            e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges} =
          (fun yL ↦ mergeRootNonRoot L xL yL) ⁻¹'
            {ω : SampleSpace k n | e ∈ (sampleHypergraph W hk n ω).edges} := rfl
      rw [heq_ev]
      exact hmeas_m (measurableSet_sampleHypergraph W hk n (fun G ↦ e ∈ G.edges))
    have hfun : (fun yL : NonRootSubIdx k n L → ℝ ↦
          if e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges then (1 : ℝ) else 0) =
        {yL : NonRootSubIdx k n L → ℝ |
          e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges}.indicator
          (fun _ ↦ 1) := by
      funext yL
      simp [Set.indicator_apply]
    rw [hfun]
    exact (measurable_const.indicator hmeas_ev).aestronglyMeasurable
  rw [integral_finsetSum _ hint_term]
  have heach_e : ∀ e ∈ supSets,
      (∫ yL : NonRootSubIdx k n L → ℝ,
        (if e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges then
          (1 : ℝ) else 0) ∂νL) =
      hypergraphonSubDegree k ℓ W xOf := by
    intro e he
    obtain ⟨hek_mem, hLe⟩ := Finset.mem_filter.mp he
    have hek : #e = k := (Finset.mem_powersetCard.mp hek_mem).2
    have he_notL : ¬ (e ⊆ L) := fun hsub ↦ by
      have hcard_le := Finset.card_le_card hsub
      omega
    let E₀ : NonRootSubIdx k n L := ⟨⟨e, by omega, by omega⟩, he_notL⟩
    -- Separate coordinate `E₀` (threshold `W.edgeEval e hek ...`) from remaining coordinates
    let restIdx := {S : NonRootSubIdx k n L // S ≠ E₀}
    let μRest := Measure.pi fun _ : restIdx ↦ unitIntervalMeasure
    let splitE : (NonRootSubIdx k n L → ℝ) ≃ ℝ × (restIdx → ℝ) :=
      { toFun := fun yL ↦ (yL E₀, fun R ↦ yL R.1)
        invFun := fun p S ↦ if hS : S = E₀ then p.1 else p.2 ⟨S, hS⟩
        left_inv := fun yL ↦ by funext S; by_cases hS : S = E₀ <;> simp [hS]
        right_inv := fun p ↦ Prod.ext (by simp) (funext fun R ↦ by simp [R.2]) }
    let splitEM : (NonRootSubIdx k n L → ℝ) ≃ᵐ ℝ × (restIdx → ℝ) :=
      { toEquiv := splitE
        measurable_toFun := (measurable_pi_apply E₀).prodMk
          (measurable_pi_iff.mpr fun R ↦ measurable_pi_apply R.1)
        measurable_invFun := measurable_pi_iff.mpr fun S ↦ by
          change Measurable fun p : ℝ × (restIdx → ℝ) ↦
            if hS : S = E₀ then p.1 else p.2 ⟨S, hS⟩
          split_ifs
          · exact measurable_fst
          · exact (measurable_pi_apply _).comp measurable_snd }
    have hmpE_symm : MeasurePreserving splitEM.symm (unitIntervalMeasure.prod μRest) νL := by
      refine ⟨splitEM.symm.measurable, ?_⟩
      symm
      refine Measure.pi_eq fun s _ ↦ ?_
      rw [Measure.map_apply splitEM.symm.measurable (MeasurableSet.univ_pi ‹_›)]
      have hpre : splitEM.symm ⁻¹' Set.univ.pi s =
          (s E₀) ×ˢ (Set.univ.pi fun R : restIdx ↦ s R.1) := by
        ext ⟨x₀, r⟩
        change splitE.symm (x₀, r) ∈ Set.univ.pi s ↔ _
        simp only [splitE, Equiv.coe_fn_symm_mk, Set.mem_univ_pi, Set.mem_prod]
        constructor
        · intro h
          refine ⟨by simpa using h E₀, fun R ↦ by simpa [R.2] using h R.1⟩
        · rintro ⟨h0, hR⟩ S
          split_ifs with hS
          · exact hS ▸ h0
          · exact hR ⟨S, hS⟩
      dsimp only [νL, μRest]
      rw [hpre, Measure.prod_prod]
      simp only [Measure.pi_pi]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun S : NonRootSubIdx k n L ↦ unitIntervalMeasure (s S)) (Finset.mem_univ E₀)]
      congr 1
      exact Finset.prod_bij (fun R _ ↦ R.1)
        (fun R _ ↦ Finset.mem_erase.mpr ⟨R.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun S hS ↦ ⟨⟨S, (Finset.mem_erase.mp hS).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hmpE : MeasurePreserving splitE νL (unitIntervalMeasure.prod μRest) := hmpE_symm.symm
    let thresh (r : restIdx → ℝ) : ℝ :=
      W.edgeEval e hek fun B ↦
        if hBL : B.1 ⊆ L then xL ⟨⟨B.1, B.2.1, by have := B.2.2; omega⟩, hBL⟩
        else r ⟨⟨⟨B.1, B.2.1, by have := B.2.2; omega⟩, hBL⟩, by
          intro hEq
          have hcard := congrArg (fun S : NonRootSubIdx k n L ↦ #S.1.1) hEq
          change #B.1 = #e at hcard
          rw [hek] at hcard
          have := B.2.2
          omega⟩
    have h_ind_eq : ∀ yL : NonRootSubIdx k n L → ℝ,
        (if e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges then (1 : ℝ) else 0) =
        if (splitE yL).1 < thresh (splitE yL).2 then (1 : ℝ) else 0 := by
      intro yL
      have hmem_iff := mem_edges_sampleHypergraph_iff W hk n (mergeRootNonRoot L xL yL) e hek
      have hy0 : mergeRootNonRoot L xL yL ⟨e, by omega, by omega⟩ = (splitE yL).1 := by
        dsimp only [mergeRootNonRoot, splitE]
        simp only [he_notL, ↓reduceDIte]
        rfl
      have hthr_eq :
          W.edgeEval e hek (fun B ↦ mergeRootNonRoot L xL yL ⟨B.1, B.2.1, by omega⟩) =
          thresh (splitE yL).2 := by
        dsimp only [thresh]
        rw [Hypergraphon.edgeEval_def, Hypergraphon.edgeEval_def]
        congr 1
      rw [← hy0, ← hthr_eq]
      by_cases hm : e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges
      · simp [hm, hmem_iff.mp hm]
      · simp [hm, mt hmem_iff.mpr hm]
    simp_rw [h_ind_eq]
    have hthr_meas : Measurable thresh :=
      (W.measurable_edgeEval e hek).comp (measurable_pi_iff.mpr fun B ↦ by
        split_ifs with hBL
        · exact measurable_const
        · exact measurable_pi_apply _)
    have hint_prod : Integrable
        (fun p : ℝ × (restIdx → ℝ) ↦ if p.1 < thresh p.2 then (1 : ℝ) else 0)
        (unitIntervalMeasure.prod μRest) := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun p ↦ by split_ifs <;> simp)
      have hmeas_set : MeasurableSet {p : ℝ × (restIdx → ℝ) | p.1 < thresh p.2} :=
        measurableSet_lt measurable_fst (hthr_meas.comp measurable_snd)
      have hfun : (fun p : ℝ × (restIdx → ℝ) ↦ if p.1 < thresh p.2 then (1 : ℝ) else 0) =
          {p : ℝ × (restIdx → ℝ) | p.1 < thresh p.2}.indicator (fun _ ↦ 1) := by
        funext p; simp [Set.indicator_apply]
      rw [hfun]
      exact (measurable_const.indicator hmeas_set).aestronglyMeasurable
    have hmap_int :
        (∫ p : ℝ × (restIdx → ℝ), (if p.1 < thresh p.2 then (1 : ℝ) else 0)
          ∂(unitIntervalMeasure.prod μRest)) =
        ∫ yL : NonRootSubIdx k n L → ℝ, if (splitE yL).1 < thresh (splitE yL).2 then (1 : ℝ) else 0
          ∂νL := by
      rw [← hmpE.map_eq, integral_map hmpE.measurable.aemeasurable
        (hmpE.map_eq.symm ▸ hint_prod.aestronglyMeasurable)]
    rw [← hmap_int, MeasureTheory.integral_prod_symm _ hint_prod]
    have hinner : ∀ r : restIdx → ℝ,
        (∫ t : ℝ, (if t < thresh r then (1 : ℝ) else 0) ∂unitIntervalMeasure) = thresh r := by
      intro r
      have h0 : 0 ≤ thresh r := (W.edgeEval_mem_Icc e hek _).1
      have h1 : thresh r ≤ 1 := (W.edgeEval_mem_Icc e hek _).2
      have hfun : (fun t : ℝ ↦ if t < thresh r then (1 : ℝ) else 0) =
          (Set.Iio (thresh r)).indicator (fun _ ↦ 1) := by
        funext t; simp [Set.indicator_apply]
      have hset : Set.Iio (thresh r) ∩ Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) (thresh r) := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
        exact ⟨fun ⟨ht, ht0, _⟩ ↦ ⟨ht0, ht⟩, fun ⟨ht0, ht⟩ ↦ ⟨ht, ht0, ht.trans_le h1⟩⟩
      rw [hfun, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Iio, hset,
        Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
      ring
    simp_rw [hinner]
    -- Re-index `thresh r` via bijection `ψ : Fin k ≃ e` extending `φ : Fin ℓ ↪ e`
    have hsdiff_card : #(e \ L) = k - ℓ := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hLe, hek, hL_card]
    let eqDiff : Fin (k - ℓ) ≃ (e \ L : Finset (Fin n)) :=
      (Fintype.equivFinOfCardEq ((Fintype.card_coe (e \ L)).trans hsdiff_card)).symm
    let ψ : Fin k ≃ e :=
      { toFun := fun i ↦
          if hi : i.1 < ℓ then ⟨φ ⟨i.1, hi⟩, hLe (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
          else ⟨(eqDiff ⟨i.1 - ℓ, by omega⟩).1,
            (Finset.mem_sdiff.mp (eqDiff ⟨i.1 - ℓ, by omega⟩).2).1⟩
        invFun := fun v ↦
          if hv : v.1 ∈ L then
            ⟨(Classical.choose (Finset.mem_image.mp hv)).1,
              by have := (Classical.choose (Finset.mem_image.mp hv)).2; omega⟩
          else
            ⟨ℓ + (eqDiff.symm ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).1, by
              have := (eqDiff.symm ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).2; omega⟩
        left_inv := fun i ↦ by
          dsimp only
          split_ifs with hi hv hv
          · apply Fin.ext
            exact congrArg (Fin.val : Fin ℓ → ℕ)
              (φ.injective (Classical.choose_spec (Finset.mem_image.mp hv)).2)
          · exfalso
            exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exfalso
            exact (Finset.mem_sdiff.mp (eqDiff ⟨i.1 - ℓ, by omega⟩).2).2 hv
          · apply Fin.ext
            dsimp only
            have hlt : i.1 - ℓ < k - ℓ := by omega
            have hsymm : ∀ hmem : (eqDiff ⟨i.1 - ℓ, hlt⟩).1 ∈ e \ L,
                eqDiff.symm ⟨(eqDiff ⟨i.1 - ℓ, hlt⟩).1, hmem⟩ = ⟨i.1 - ℓ, hlt⟩ :=
              fun _ ↦ (Equiv.symm_apply_eq eqDiff).mpr (Subtype.ext rfl)
            rw [hsymm]
            dsimp only
            omega
        right_inv := fun v ↦ by
          dsimp only
          split_ifs with hv hi hi
          · exact Subtype.ext (Classical.choose_spec (Finset.mem_image.mp hv)).2
          · exfalso
            dsimp only at hi
            exact hi (Classical.choose (Finset.mem_image.mp hv)).2
          · exfalso
            dsimp only at hi
            omega
          · apply Subtype.ext
            simp }
    have hthr_ψ : ∀ r : restIdx → ℝ,
        thresh r = W.toFun (restrictEdge e ψ (fun B ↦
          if hBL : B.1 ⊆ L then xL ⟨⟨B.1, B.2.1, by have := B.2.2; omega⟩, hBL⟩
          else r ⟨⟨⟨B.1, B.2.1, by have := B.2.2; omega⟩, hBL⟩, by
            intro hEq
            have hcard := congrArg (fun S : NonRootSubIdx k n L ↦ #S.1.1) hEq
            change #B.1 = #e at hcard
            rw [hek] at hcard
            have := B.2.2
            omega⟩)) := fun r ↦ by
      dsimp only [thresh]
      rw [W.edgeEval_eq_of_equiv e hek ψ]
    simp_rw [hthr_ψ]
    -- Project `restIdx → ℝ` onto `ProperSubIdx k → ℝ` (outside `embedRootIdx hℓk`)
    let nonRootK := {A : ProperSubIdx k //
      ¬ ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedRootIdx hℓk T = A}
    let embK : nonRootK ↪ restIdx :=
      { toFun := fun A ↦
          ⟨⟨⟨A.1.1.map (ψ.toEmbedding.trans (Function.Embedding.subtype _)),
              by simp [A.1.2.1], by have := A.1.2.2; simp; omega⟩,
            by
              intro hsub
              apply A.2
              have hA_lt : ∀ i ∈ A.1.1, i.1 < ℓ := by
                intro i hi
                have hmem : (ψ i).1 ∈ L := hsub (Finset.mem_map_of_mem _ hi)
                by_contra hge
                dsimp only [ψ, Equiv.coe_fn_mk] at hmem
                simp only [hge, ↓reduceDIte] at hmem
                exact (Finset.mem_sdiff.mp (eqDiff ⟨i.1 - ℓ, by omega⟩).2).2 hmem
              let Tset : Finset (Fin ℓ) :=
                Finset.univ.filter fun j : Fin ℓ ↦ ⟨j.1, by omega⟩ ∈ A.1.1
              have hTmap : Tset.map ⟨Fin.castLE hℓk.le, Fin.castLE_injective hℓk.le⟩ = A.1.1 := by
                ext i
                simp only [Tset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨j, hj, rfl⟩; exact hj
                · intro hi
                  exact ⟨⟨i.1, hA_lt i hi⟩, by convert hi, Fin.ext rfl⟩
              have hTcard : #Tset = #A.1.1 := by rw [← hTmap, Finset.card_map]
              refine ⟨⟨Tset, by rw [hTcard]; exact A.1.2.1,
                (Finset.card_le_univ Tset).trans_eq (Fintype.card_fin ℓ)⟩,
                Subtype.ext hTmap⟩⟩,
          by
            intro hEq
            have hcard := congrArg (fun S : NonRootSubIdx k n L ↦ #S.1.1) hEq
            change #(A.1.1.map _) = #e at hcard
            rw [Finset.card_map, hek] at hcard
            have := A.1.2.2
            omega⟩
        inj' := fun A₁ A₂ hEq ↦ by
          apply Subtype.ext
          apply Subtype.ext
          have h1 := congrArg (fun R : restIdx ↦ R.1.1.1) hEq
          exact Finset.map_injective (ψ.toEmbedding.trans (Function.Embedding.subtype _)) h1 }
    let μNonRootK := Measure.pi fun _ : nonRootK ↦ unitIntervalMeasure
    let projK : (restIdx → ℝ) → (nonRootK → ℝ) := fun r A ↦ r (embK A)
    have hmpK : MeasurePreserving projK μRest μNonRootK :=
      measurePreserving_pi_comp_emb unitIntervalMeasure embK.injective
    let mergeK (u : nonRootK → ℝ) : ProperSubIdx k → ℝ := fun A ↦
      if h : ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedRootIdx hℓk T = A then xOf (Classical.choose h)
      else u ⟨A, h⟩
    have h_edge_eq : ∀ r : restIdx → ℝ,
        restrictEdge e ψ (fun B ↦
          if hBL : B.1 ⊆ L then xL ⟨⟨B.1, B.2.1, by have := B.2.2; omega⟩, hBL⟩
          else r ⟨⟨⟨B.1, B.2.1, by have := B.2.2; omega⟩, hBL⟩, by
            intro hEq
            have hcard := congrArg (fun S : NonRootSubIdx k n L ↦ #S.1.1) hEq
            change #B.1 = #e at hcard
            rw [hek] at hcard
            have := B.2.2
            omega⟩) =
        mergeK (projK r) := by
      intro r
      ext A
      dsimp only [restrictEdge_apply, mergeK, projK]
      have hex_iff :
          (∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedRootIdx hℓk T = A) ↔
          (A.1.map (ψ.toEmbedding.trans (Function.Embedding.subtype _))) ⊆ L := by
        constructor
        · rintro ⟨T, rfl⟩ u hu
          rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
          rw [embedRootIdx_def] at hi
          rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
          change (ψ (Fin.castLE hℓk.le j)).1 ∈ L
          dsimp only [ψ, Equiv.coe_fn_mk]
          simp only [Fin.val_castLE, j.2, ↓reduceDIte]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        · intro hsub
          have hA_lt : ∀ i ∈ A.1, i.1 < ℓ := by
            intro i hi
            have hmem : (ψ i).1 ∈ L := hsub (Finset.mem_map_of_mem _ hi)
            by_contra hge
            dsimp only [ψ, Equiv.coe_fn_mk] at hmem
            simp only [hge, ↓reduceDIte] at hmem
            exact (Finset.mem_sdiff.mp (eqDiff ⟨i.1 - ℓ, by omega⟩).2).2 hmem
          let Tset : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ ↦ ⟨j.1, by omega⟩ ∈ A.1
          have hTmap : Tset.map ⟨Fin.castLE hℓk.le, Fin.castLE_injective hℓk.le⟩ = A.1 := by
            ext i
            simp only [Tset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hi
              exact ⟨⟨i.1, hA_lt i hi⟩, by convert hi, Fin.ext rfl⟩
          have hTcard : #Tset = #A.1 := by rw [← hTmap, Finset.card_map]
          exact ⟨⟨Tset, by rw [hTcard]; exact A.2.1,
            (Finset.card_le_univ Tset).trans_eq (Fintype.card_fin ℓ)⟩,
            Subtype.ext hTmap⟩
      by_cases hex : ∃ T : BoundedSubIdx (Fin ℓ) ℓ, embedRootIdx hℓk T = A
      · have hBL := hex_iff.mp hex
        simp only [hex, hBL, ↓reduceDIte]
        dsimp only [xOf]
        congr 1
        apply Subtype.ext
        apply Subtype.ext
        dsimp only
        have hspec := congrArg (fun S : ProperSubIdx k ↦ S.1) (Classical.choose_spec hex)
        rw [← hspec]
        ext v
        simp only [embedRootIdx_def, Finset.mem_map, Function.Embedding.coeFn_mk,
          Function.Embedding.trans_apply, ψ, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
          simp only [Fin.val_castLE, j.2, ↓reduceDIte]
          exact ⟨j, hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          refine ⟨Fin.castLE hℓk.le j, ⟨j, hj, rfl⟩, ?_⟩
          simp only [Fin.val_castLE, j.2, ↓reduceDIte]
          rfl
      · have hnotL : ¬ (A.1.map (ψ.toEmbedding.trans (Function.Embedding.subtype _))) ⊆ L :=
          fun h ↦ hex (hex_iff.mpr h)
        simp only [hex, hnotL, ↓reduceDIte]
        rfl
    simp_rw [h_edge_eq]
    have hW_meas : Measurable (fun u : nonRootK → ℝ ↦ W.toFun (mergeK u)) :=
      W.measurable_toFun.comp (measurable_pi_iff.mpr fun A ↦ by
        dsimp only [mergeK]; split_ifs with h
        · exact measurable_const
        · exact measurable_pi_apply _)
    have hmapK_int :
        (∫ u : nonRootK → ℝ, W.toFun (mergeK u) ∂μNonRootK) =
        ∫ r : restIdx → ℝ, W.toFun (mergeK (projK r)) ∂μRest := by
      rw [← hmpK.map_eq, integral_map hmpK.measurable.aemeasurable
        (hmpK.map_eq.symm ▸ hW_meas.aestronglyMeasurable)]
    rw [← hmapK_int]
    -- Compare `∫ u, W.toFun (mergeK u) ∂μNonRootK` with `hypergraphonSubDegree k ℓ W xOf`
    rw [hypergraphonSubDegree_def]
    simp only [hℓk, ↓reduceDIte]
    let projAll : (ProperSubIdx k → ℝ) → (nonRootK → ℝ) := fun y A ↦ y A.1
    have hmpAll : MeasurePreserving projAll (edgeCubeMeasure k) μNonRootK :=
      measurePreserving_pi_comp_emb unitIntervalMeasure Subtype.val_injective
    have hmerge_eq : ∀ y : ProperSubIdx k → ℝ,
        W.toFun (mergeRootCoord hℓk xOf y) = W.toFun (mergeK (projAll y)) := fun y ↦ by
      congr 1
    simp_rw [hmerge_eq]
    rw [← hmpAll.map_eq, integral_map hmpAll.measurable.aemeasurable
      (hmpAll.map_eq.symm ▸ hW_meas.aestronglyMeasurable)]
  rw [Finset.sum_congr rfl heach_e, Finset.sum_const, hsup_card, nsmul_eq_mul, mul_comm]

private lemma sampleMeasure_link_event_eq_prod {k n ℓ : ℕ} (hℓk : ℓ < k)
    (W : Hypergraphon k) (φ : Fin ℓ ↪ Fin n)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let L := Finset.univ.image φ
    let μL := Measure.pi fun _ : RootSubIdx k n L ↦ unitIntervalMeasure
    let νL := Measure.pi fun _ : NonRootSubIdx k n L ↦ unitIntervalMeasure
    let xOf : (RootSubIdx k n L → ℝ) → BoundedSubIdx (Fin ℓ) ℓ → ℝ :=
      rootCoordOfSub hℓk.le L φ (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    let BadSet : Set ((RootSubIdx k n L → ℝ) × (NonRootSubIdx k n L → ℝ)) :=
      {p | hypergraphonSubDegree k ℓ W (xOf p.1) ∈ A ∧
        (subDegree (sampleHypergraph W (by omega) n (mergeRootNonRoot L p.1 p.2)) L : ℝ) ∈ B}
    MeasurableSet BadSet ∧
    (sampleMeasure k n).real
        {ω : SampleSpace k n |
          hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ∈ A ∧
          (subDegree (sampleHypergraph W (by omega) n ω) L : ℝ) ∈ B} =
      (μL.prod νL).real BadSet := by
  intro L μL νL xOf BadSet
  have hk : 1 ≤ k := by omega
  have hmp := measurePreserving_mergeRootNonRoot (k := k) (n := n) L
  have hm1 : Measurable (fun p : (RootSubIdx k n L → ℝ) × (NonRootSubIdx k n L → ℝ) ↦
      hypergraphonSubDegree k ℓ W (xOf p.1)) :=
    (measurable_hypergraphonSubDegree k ℓ W).comp
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).comp measurable_fst)
  have hm2 : Measurable (fun p : (RootSubIdx k n L → ℝ) × (NonRootSubIdx k n L → ℝ) ↦
      (subDegree (sampleHypergraph W hk n (mergeRootNonRoot L p.1 p.2)) L : ℝ)) :=
    (measurable_subDegree_sampleHypergraph W hk L).comp hmp.measurable
  have hBad_meas : MeasurableSet BadSet := (hm1 hA).inter (hm2 hB)
  have hpre :
      (fun p ↦ mergeRootNonRoot L p.1 p.2) ⁻¹'
        {ω : SampleSpace k n |
          hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ∈ A ∧
          (subDegree (sampleHypergraph W hk n ω) L : ℝ) ∈ B} =
      BadSet := by
    ext ⟨xL, yL⟩
    have hsub_all : ∀ T : BoundedSubIdx (Fin ℓ) ℓ, (T.1.map φ) ⊆ L := fun T u hu ↦ by
      rcases Finset.mem_map.mp hu with ⟨j, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hx_eq : restrictRootCoord hℓk.le φ (mergeRootNonRoot L xL yL) = xOf xL := by
      ext T
      rw [restrictRootCoord_apply, mergeRootNonRoot]
      simp only [hsub_all T, ↓reduceDIte]
      rfl
    simp only [BadSet, Set.mem_preimage, Set.mem_ofPred_eq, hx_eq]
  refine ⟨hBad_meas, ?_⟩
  dsimp only [μL, νL]
  rw [← hmp.map_eq]
  dsimp only [Measure.real]
  have hset_meas : MeasurableSet
      {ω : SampleSpace k n |
        hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ∈ A ∧
        (subDegree (sampleHypergraph W hk n ω) L : ℝ) ∈ B} :=
    (((measurable_hypergraphonSubDegree k ℓ W).comp
      (measurable_restrictRootCoord hℓk.le φ)) hA).inter
      ((measurable_subDegree_sampleHypergraph W hk L) hB)
  rw [Measure.map_apply hmp.measurable hset_meas, hpre]

/-- **Conditional link degree lower-tail concentration**: for `0 ≤ ℓ < k`, `W : Hypergraphon k`,
and an ordered embedding `φ : Fin ℓ ↪ Fin n` of `L := range φ`, the probability under
`sampleMeasure k n` that `deg_W(x_{r(L)}) ≥ δ` and
`deg_L(𝔾(n, W)) ≤ (δ - η) · (n - ℓ).choose (k - ℓ)` is at most
`exp(-2 η^2 (n - ℓ) / (k - ℓ)^2)` (for `0 < η` and `k ≤ n`). -/
theorem sample_link_subDegree_lower {k n ℓ : ℕ} (hℓk : ℓ < k) (hkn : k ≤ n)
    (W : Hypergraphon k) (φ : Fin ℓ ↪ Fin n) {δ η : ℝ} (hη : 0 < η) :
    let L := Finset.univ.image φ
    (sampleMeasure k n).real
        {ω | δ ≤ hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ∧
          (subDegree (sampleHypergraph W (by omega) n ω) L : ℝ) ≤
            (δ - η) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)} ≤
      Real.exp (-2 * η ^ 2 * ((n - ℓ : ℕ) : ℝ) / (((k - ℓ : ℕ) : ℝ) ^ 2)) := by
  classical
  intro L
  have hk : 1 ≤ k := by omega
  let μL := Measure.pi fun _ : RootSubIdx k n L ↦ unitIntervalMeasure
  let νL := Measure.pi fun _ : NonRootSubIdx k n L ↦ unitIntervalMeasure
  let xOf (xL : RootSubIdx k n L → ℝ) : BoundedSubIdx (Fin ℓ) ℓ → ℝ :=
    rootCoordOfSub hℓk.le L φ (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) xL
  let BadSet : Set ((RootSubIdx k n L → ℝ) × (NonRootSubIdx k n L → ℝ)) :=
    {p | δ ≤ hypergraphonSubDegree k ℓ W (xOf p.1) ∧
      (subDegree (sampleHypergraph W hk n (mergeRootNonRoot L p.1 p.2)) L : ℝ) ≤
        (δ - η) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)}
  obtain ⟨hBad_meas, hmeas_eq⟩ := sampleMeasure_link_event_eq_prod hℓk W φ
    (A := Set.Ici δ) (B := Set.Iic ((δ - η) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)))
    measurableSet_Ici measurableSet_Iic
  simp only [Set.mem_Ici, Set.mem_Iic] at hBad_meas hmeas_eq
  rw [hmeas_eq]
  -- Bound each fiber `νL {yL | (xL, yL) ∈ BadSet}` by `ENNReal.ofReal (exp(-2 η^2 (n-ℓ)/(k-ℓ)^2))`
  let rate : ℝ := Real.exp (-2 * η ^ 2 * ((n - ℓ : ℕ) : ℝ) / (((k - ℓ : ℕ) : ℝ) ^ 2))
  have hL_card : #L = ℓ := by
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
  have hfiber : ∀ xL : RootSubIdx k n L → ℝ,
      νL {yL | (xL, yL) ∈ BadSet} ≤ ENNReal.ofReal rate := by
    intro xL
    by_cases hxδ : δ ≤ hypergraphonSubDegree k ℓ W (xOf xL)
    · let tag : NonRootSubIdx k n L → {v : Fin n // v ∉ L} := fun S ↦
        ⟨(S.1.1 \ L).max' (Finset.sdiff_nonempty.mpr S.2),
          (Finset.mem_sdiff.mp (Finset.max'_mem _ _)).2⟩
      let g : (NonRootSubIdx k n L → ℝ) → ℝ := fun yL ↦
        (subDegree (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)) L : ℝ)
      have hg_meas : Measurable g :=
        (measurable_subDegree_sampleHypergraph W hk L).comp
          (measurable_pi_iff.mpr fun S ↦ by
            dsimp only [mergeRootNonRoot]; split_ifs with hS
            · exact measurable_const
            · exact measurable_pi_apply (⟨S, hS⟩ : NonRootSubIdx k n L))
      let B : ℝ := (((n - ℓ - 1).choose (k - ℓ - 1) : ℕ) : ℝ)
      have hbd : ∀ (v : {v : Fin n // v ∉ L}) (yL yL' : NonRootSubIdx k n L → ℝ),
          (∀ S : NonRootSubIdx k n L, tag S ≠ v → yL S = yL' S) → |g yL - g yL'| ≤ B := by
        intro v yL yL' hdiff
        -- Changing only `S` with `tag S = v` changes only edges `e ⊇ L ∪ {v}` (at most `B`)
        let affected : Finset (Finset (Fin n)) :=
          ((Finset.univ \ (L ∪ {v.1})).powersetCard (k - ℓ - 1)).image (fun T ↦ T ∪ (L ∪ {v.1}))
        have haff_card : #affected ≤ (n - ℓ - 1).choose (k - ℓ - 1) := by
          refine (Finset.card_image_le).trans ?_
          rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, Fintype.card_fin,
            Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr v.2),
            Finset.card_singleton, hL_card]
          have : n - (ℓ + 1) = n - ℓ - 1 := by omega
          rw [this]
        have hsame_outside : ∀ e : Finset (Fin n), L ⊆ e → e ∉ affected →
            (e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges ↔
             e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL')).edges) := by
          intro e hLe hnot_aff
          by_cases hek : #e = k
          · have hv_not_e : v.1 ∉ e := by
              intro hve
              apply hnot_aff
              refine Finset.mem_image.mpr ⟨e \ (L ∪ {v.1}), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
                Finset.sdiff_union_of_subset
                  (Finset.union_subset hLe (Finset.singleton_subset_iff.mpr hve))⟩
              · intro u hu
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hu).2⟩
              · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
                    (Finset.union_subset hLe (Finset.singleton_subset_iff.mpr hve)),
                  hek, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr v.2),
                  Finset.card_singleton, hL_card]
                omega
            have hcoord_eq : ∀ S : BoundedSubIdx (Fin n) k, S.1 ⊆ e →
                mergeRootNonRoot L xL yL S = mergeRootNonRoot L xL yL' S := by
              intro S hSe
              dsimp only [mergeRootNonRoot]
              split_ifs with hSL
              · rfl
              · refine hdiff ⟨S, hSL⟩ fun htag ↦ ?_
                have hmax := Finset.max'_mem (S.1 \ L) (Finset.sdiff_nonempty.mpr hSL)
                have hval : (S.1 \ L).max' (Finset.sdiff_nonempty.mpr hSL) = v.1 :=
                  congrArg Subtype.val htag
                rw [hval] at hmax
                exact hv_not_e (hSe (Finset.mem_sdiff.mp hmax).1)
            rw [mem_edges_sampleHypergraph_iff W hk n _ e hek,
              mem_edges_sampleHypergraph_iff W hk n _ e hek]
            rw [hcoord_eq ⟨e, by omega, by omega⟩ le_rfl]
            have hedge_eq :
                W.edgeEval e hek (fun B ↦ mergeRootNonRoot L xL yL ⟨B.1, B.2.1, by omega⟩) =
                W.edgeEval e hek (fun B ↦ mergeRootNonRoot L xL yL' ⟨B.1, B.2.1, by omega⟩) := by
              rw [Hypergraphon.edgeEval_def, Hypergraphon.edgeEval_def]
              congr 1
              ext S
              dsimp only [restrictEdge_apply]
              exact hcoord_eq _ fun u hu ↦ by
                rcases Finset.mem_map.mp hu with ⟨_, _, rfl⟩
                exact Subtype.coe_prop _
            rw [hedge_eq]
          · constructor
            · intro h; exact absurd ((sampleHypergraph W hk n _).edge_card e h) hek
            · intro h; exact absurd ((sampleHypergraph W hk n _).edge_card e h) hek
        dsimp only [g]
        rw [subDegree_def, subDegree_def]
        let E₁ := (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges.filter (L ⊆ ·)
        let E₂ := (sampleHypergraph W hk n (mergeRootNonRoot L xL yL')).edges.filter (L ⊆ ·)
        have hsub1 : E₁ \ E₂ ⊆ affected := fun e he ↦ by
          obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
          obtain ⟨he1m, hLe⟩ := Finset.mem_filter.mp he1
          by_contra hnot
          exact he2 (Finset.mem_filter.mpr ⟨(hsame_outside e hLe hnot).mp he1m, hLe⟩)
        have hsub2 : E₂ \ E₁ ⊆ affected := fun e he ↦ by
          obtain ⟨he2, he1⟩ := Finset.mem_sdiff.mp he
          obtain ⟨he2m, hLe⟩ := Finset.mem_filter.mp he2
          by_contra hnot
          exact he1 (Finset.mem_filter.mpr ⟨(hsame_outside e hLe hnot).mpr he2m, hLe⟩)
        have hcard_diff : |(#E₁ : ℝ) - (#E₂ : ℝ)| ≤ (#affected : ℝ) := by
          have hc1 : #E₁ ≤ #E₂ + #affected := by
            calc #E₁ ≤ #(E₂ ∪ (E₁ \ E₂)) := Finset.card_le_card (fun e he ↦ by
                    by_cases h : e ∈ E₂ <;> simp [h, he])
              _ ≤ #E₂ + #(E₁ \ E₂) := Finset.card_union_le _ _
              _ ≤ #E₂ + #affected := Nat.add_le_add_left (Finset.card_le_card hsub1) _
          have hc2 : #E₂ ≤ #E₁ + #affected := by
            calc #E₂ ≤ #(E₁ ∪ (E₂ \ E₁)) := Finset.card_le_card (fun e he ↦ by
                    by_cases h : e ∈ E₁ <;> simp [h, he])
              _ ≤ #E₁ + #(E₂ \ E₁) := Finset.card_union_le _ _
              _ ≤ #E₁ + #affected := Nat.add_le_add_left (Finset.card_le_card hsub2) _
          rw [abs_le]
          constructor <;>
            linarith [show (#E₁ : ℝ) ≤ (#E₂ : ℝ) + (#affected : ℝ) by exact_mod_cast hc1,
              show (#E₂ : ℝ) ≤ (#E₁ : ℝ) + (#affected : ℝ) by exact_mod_cast hc2]
        dsimp only [B]
        exact hcard_diff.trans (by exact_mod_cast haff_card)
      let t : ℝ := η * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)
      have ht_nonneg : 0 ≤ t := by dsimp only [t]; positivity
      have hint_val : (∫ yL, g yL ∂νL) =
          hypergraphonSubDegree k ℓ W (xOf xL) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) :=
        integral_fiber_subDegree_sampleHypergraph hℓk W φ xL
      have hsub_tail : {yL | (xL, yL) ∈ BadSet} ⊆ {yL | g yL ≤ (∫ y, g y ∂νL) - t} := by
        intro yL hyL
        simp only [BadSet, Set.mem_ofPred_eq] at hyL ⊢
        rw [hint_val]
        dsimp only [g, t]
        have hch_nonneg : (0 : ℝ) ≤ (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) := by positivity
        nlinarith [hyL.2, hxδ]
      have haz := pi_tagged_exposure_lower tag g hg_meas B hbd ht_nonneg
      have hcard_compl : Fintype.card {v : Fin n // v ∉ L} = n - ℓ := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hL_card]
      -- Simplify `-2 * t^2 / ((n - ℓ) * B^2) = -2 * η^2 * (n - ℓ) / (k - ℓ)^2`
      have hexp_eq : -2 * t ^ 2 / ((Fintype.card {v : Fin n // v ∉ L} : ℝ) * B ^ 2) =
          -2 * η ^ 2 * ((n - ℓ : ℕ) : ℝ) / (((k - ℓ : ℕ) : ℝ) ^ 2) := by
        rw [hcard_compl]
        have hchoose_id :
            (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) * (((k - ℓ : ℕ) : ℝ)) =
            ((n - ℓ : ℕ) : ℝ) * (((n - ℓ - 1).choose (k - ℓ - 1) : ℕ) : ℝ) := by
          have hcm := Nat.choose_mul (n := n - ℓ) (k := k - ℓ) (s := 1) (by omega)
          simp only [Nat.choose_one_right] at hcm
          exact_mod_cast hcm
        have hnl_pos : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - ℓ by omega)
        have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - ℓ by omega)
        have hB_pos : (0 : ℝ) < B := by
          dsimp only [B]; exact_mod_cast Nat.choose_pos (by omega)
        dsimp only [t]
        rw [show (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) =
            ((n - ℓ : ℕ) : ℝ) * B / ((k - ℓ : ℕ) : ℝ) by
          rw [eq_div_iff hkl_pos.ne']
          exact hchoose_id]
        field_simp [hnl_pos.ne', hkl_pos.ne', hB_pos.ne']
      have h1 : νL.real {yL | (xL, yL) ∈ BadSet} ≤ rate := by
        refine (measureReal_mono hsub_tail (measure_ne_top _ _)).trans ?_
        rwa [hexp_eq] at haz
      have h2 := ENNReal.ofReal_le_ofReal h1
      rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h2
    · have hemp : {yL | (xL, yL) ∈ BadSet} = ∅ := by
        ext yL; simp [BadSet, hxδ]
      simp [hemp]
  -- Integrate fiber bound over `μL` using `Measure.prod_apply`
  dsimp only [Measure.real]
  rw [Measure.prod_apply hBad_meas]
  have hlint_le : (∫⁻ xL, νL (Prod.mk xL ⁻¹' BadSet) ∂μL) ≤ ENNReal.ofReal rate := by
    calc (∫⁻ xL, νL (Prod.mk xL ⁻¹' BadSet) ∂μL)
        ≤ ∫⁻ _xL, ENNReal.ofReal rate ∂μL :=
          lintegral_mono fun xL ↦ hfiber xL
      _ = ENNReal.ofReal rate := by simp [μL]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans ?_
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- **Conditional link degree upper-tail concentration**: for `0 ≤ ℓ < k`, `W : Hypergraphon k`,
and an ordered embedding `φ : Fin ℓ ↪ Fin n` of `L := range φ`, the probability under
`sampleMeasure k n` that `deg_W(x_{r(L)}) ≤ δ` and
`(δ + η) · (n - ℓ).choose (k - ℓ) ≤ deg_L(𝔾(n, W))` is at most
`exp(-2 η^2 (n - ℓ) / (k - ℓ)^2)` (for `0 < η` and `k ≤ n`). -/
theorem sample_link_subDegree_upper {k n ℓ : ℕ} (hℓk : ℓ < k) (hkn : k ≤ n)
    (W : Hypergraphon k) (φ : Fin ℓ ↪ Fin n) {δ η : ℝ} (hη : 0 < η) :
    let L := Finset.univ.image φ
    (sampleMeasure k n).real
        {ω | hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) ≤ δ ∧
          (δ + η) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) ≤
            (subDegree (sampleHypergraph W (by omega) n ω) L : ℝ)} ≤
      Real.exp (-2 * η ^ 2 * ((n - ℓ : ℕ) : ℝ) / (((k - ℓ : ℕ) : ℝ) ^ 2)) := by
  classical
  intro L
  have hk : 1 ≤ k := by omega
  let μL := Measure.pi fun _ : RootSubIdx k n L ↦ unitIntervalMeasure
  let νL := Measure.pi fun _ : NonRootSubIdx k n L ↦ unitIntervalMeasure
  let xOf (xL : RootSubIdx k n L → ℝ) : BoundedSubIdx (Fin ℓ) ℓ → ℝ :=
    rootCoordOfSub hℓk.le L φ (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) xL
  let BadSet : Set ((RootSubIdx k n L → ℝ) × (NonRootSubIdx k n L → ℝ)) :=
    {p | hypergraphonSubDegree k ℓ W (xOf p.1) ≤ δ ∧
      (δ + η) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) ≤
        (subDegree (sampleHypergraph W hk n (mergeRootNonRoot L p.1 p.2)) L : ℝ)}
  obtain ⟨hBad_meas, hmeas_eq⟩ := sampleMeasure_link_event_eq_prod hℓk W φ
    (A := Set.Iic δ) (B := Set.Ici ((δ + η) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)))
    measurableSet_Iic measurableSet_Ici
  simp only [Set.mem_Iic, Set.mem_Ici] at hBad_meas hmeas_eq
  rw [hmeas_eq]
  let rate : ℝ := Real.exp (-2 * η ^ 2 * ((n - ℓ : ℕ) : ℝ) / (((k - ℓ : ℕ) : ℝ) ^ 2))
  have hL_card : #L = ℓ := by
    rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
  have hfiber : ∀ xL : RootSubIdx k n L → ℝ,
      νL {yL | (xL, yL) ∈ BadSet} ≤ ENNReal.ofReal rate := by
    intro xL
    by_cases hxδ : hypergraphonSubDegree k ℓ W (xOf xL) ≤ δ
    · let tag : NonRootSubIdx k n L → {v : Fin n // v ∉ L} := fun S ↦
        ⟨(S.1.1 \ L).max' (Finset.sdiff_nonempty.mpr S.2),
          (Finset.mem_sdiff.mp (Finset.max'_mem _ _)).2⟩
      let g : (NonRootSubIdx k n L → ℝ) → ℝ := fun yL ↦
        (subDegree (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)) L : ℝ)
      have hg_meas : Measurable g :=
        (measurable_subDegree_sampleHypergraph W hk L).comp
          (measurable_pi_iff.mpr fun S ↦ by
            dsimp only [mergeRootNonRoot]; split_ifs with hS
            · exact measurable_const
            · exact measurable_pi_apply (⟨S, hS⟩ : NonRootSubIdx k n L))
      let B : ℝ := (((n - ℓ - 1).choose (k - ℓ - 1) : ℕ) : ℝ)
      have hbd : ∀ (v : {v : Fin n // v ∉ L}) (yL yL' : NonRootSubIdx k n L → ℝ),
          (∀ S : NonRootSubIdx k n L, tag S ≠ v → yL S = yL' S) → |g yL - g yL'| ≤ B := by
        intro v yL yL' hdiff
        let affected : Finset (Finset (Fin n)) :=
          ((Finset.univ \ (L ∪ {v.1})).powersetCard (k - ℓ - 1)).image (fun T ↦ T ∪ (L ∪ {v.1}))
        have haff_card : #affected ≤ (n - ℓ - 1).choose (k - ℓ - 1) := by
          refine (Finset.card_image_le).trans ?_
          rw [Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, Fintype.card_fin,
            Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr v.2),
            Finset.card_singleton, hL_card]
          have : n - (ℓ + 1) = n - ℓ - 1 := by omega
          rw [this]
        have hsame_outside : ∀ e : Finset (Fin n), L ⊆ e → e ∉ affected →
            (e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges ↔
             e ∈ (sampleHypergraph W hk n (mergeRootNonRoot L xL yL')).edges) := by
          intro e hLe hnot_aff
          by_cases hek : #e = k
          · have hv_not_e : v.1 ∉ e := by
              intro hve
              apply hnot_aff
              refine Finset.mem_image.mpr ⟨e \ (L ∪ {v.1}), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
                Finset.sdiff_union_of_subset
                  (Finset.union_subset hLe (Finset.singleton_subset_iff.mpr hve))⟩
              · intro u hu
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hu).2⟩
              · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
                    (Finset.union_subset hLe (Finset.singleton_subset_iff.mpr hve)),
                  hek, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr v.2),
                  Finset.card_singleton, hL_card]
                omega
            have hcoord_eq : ∀ S : BoundedSubIdx (Fin n) k, S.1 ⊆ e →
                mergeRootNonRoot L xL yL S = mergeRootNonRoot L xL yL' S := by
              intro S hSe
              dsimp only [mergeRootNonRoot]
              split_ifs with hSL
              · rfl
              · refine hdiff ⟨S, hSL⟩ fun htag ↦ ?_
                have hmax := Finset.max'_mem (S.1 \ L) (Finset.sdiff_nonempty.mpr hSL)
                have hval : (S.1 \ L).max' (Finset.sdiff_nonempty.mpr hSL) = v.1 :=
                  congrArg Subtype.val htag
                rw [hval] at hmax
                exact hv_not_e (hSe (Finset.mem_sdiff.mp hmax).1)
            rw [mem_edges_sampleHypergraph_iff W hk n _ e hek,
              mem_edges_sampleHypergraph_iff W hk n _ e hek]
            rw [hcoord_eq ⟨e, by omega, by omega⟩ le_rfl]
            have hedge_eq :
                W.edgeEval e hek (fun B ↦ mergeRootNonRoot L xL yL ⟨B.1, B.2.1, by omega⟩) =
                W.edgeEval e hek (fun B ↦ mergeRootNonRoot L xL yL' ⟨B.1, B.2.1, by omega⟩) := by
              rw [Hypergraphon.edgeEval_def, Hypergraphon.edgeEval_def]
              congr 1
              ext S
              dsimp only [restrictEdge_apply]
              exact hcoord_eq _ fun u hu ↦ by
                rcases Finset.mem_map.mp hu with ⟨_, _, rfl⟩
                exact Subtype.coe_prop _
            rw [hedge_eq]
          · constructor
            · intro h; exact absurd ((sampleHypergraph W hk n _).edge_card e h) hek
            · intro h; exact absurd ((sampleHypergraph W hk n _).edge_card e h) hek
        dsimp only [g]
        rw [subDegree_def, subDegree_def]
        let E₁ := (sampleHypergraph W hk n (mergeRootNonRoot L xL yL)).edges.filter (L ⊆ ·)
        let E₂ := (sampleHypergraph W hk n (mergeRootNonRoot L xL yL')).edges.filter (L ⊆ ·)
        have hsub1 : E₁ \ E₂ ⊆ affected := fun e he ↦ by
          obtain ⟨he1, he2⟩ := Finset.mem_sdiff.mp he
          obtain ⟨he1m, hLe⟩ := Finset.mem_filter.mp he1
          by_contra hnot
          exact he2 (Finset.mem_filter.mpr ⟨(hsame_outside e hLe hnot).mp he1m, hLe⟩)
        have hsub2 : E₂ \ E₁ ⊆ affected := fun e he ↦ by
          obtain ⟨he2, he1⟩ := Finset.mem_sdiff.mp he
          obtain ⟨he2m, hLe⟩ := Finset.mem_filter.mp he2
          by_contra hnot
          exact he1 (Finset.mem_filter.mpr ⟨(hsame_outside e hLe hnot).mpr he2m, hLe⟩)
        have hcard_diff : |(#E₁ : ℝ) - (#E₂ : ℝ)| ≤ (#affected : ℝ) := by
          have hc1 : #E₁ ≤ #E₂ + #affected := by
            calc #E₁ ≤ #(E₂ ∪ (E₁ \ E₂)) := Finset.card_le_card (fun e he ↦ by
                    by_cases h : e ∈ E₂ <;> simp [h, he])
              _ ≤ #E₂ + #(E₁ \ E₂) := Finset.card_union_le _ _
              _ ≤ #E₂ + #affected := Nat.add_le_add_left (Finset.card_le_card hsub1) _
          have hc2 : #E₂ ≤ #E₁ + #affected := by
            calc #E₂ ≤ #(E₁ ∪ (E₂ \ E₁)) := Finset.card_le_card (fun e he ↦ by
                    by_cases h : e ∈ E₁ <;> simp [h, he])
              _ ≤ #E₁ + #(E₂ \ E₁) := Finset.card_union_le _ _
              _ ≤ #E₁ + #affected := Nat.add_le_add_left (Finset.card_le_card hsub2) _
          rw [abs_le]
          constructor <;>
            linarith [show (#E₁ : ℝ) ≤ (#E₂ : ℝ) + (#affected : ℝ) by exact_mod_cast hc1,
              show (#E₂ : ℝ) ≤ (#E₁ : ℝ) + (#affected : ℝ) by exact_mod_cast hc2]
        dsimp only [B]
        exact hcard_diff.trans (by exact_mod_cast haff_card)
      let t : ℝ := η * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)
      have ht_nonneg : 0 ≤ t := by dsimp only [t]; positivity
      have hint_val : (∫ yL, g yL ∂νL) =
          hypergraphonSubDegree k ℓ W (xOf xL) * (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) :=
        integral_fiber_subDegree_sampleHypergraph hℓk W φ xL
      have hsub_tail : {yL | (xL, yL) ∈ BadSet} ⊆ {yL | (∫ y, g y ∂νL) + t ≤ g yL} := by
        intro yL hyL
        simp only [BadSet, Set.mem_ofPred_eq] at hyL ⊢
        rw [hint_val]
        dsimp only [g, t]
        have hch_nonneg : (0 : ℝ) ≤ (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) := by positivity
        nlinarith [hyL.2, hxδ]
      have haz := pi_tagged_exposure_upper tag g hg_meas B hbd ht_nonneg
      have hcard_compl : Fintype.card {v : Fin n // v ∉ L} = n - ℓ := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hL_card]
      have hexp_eq : -2 * t ^ 2 / ((Fintype.card {v : Fin n // v ∉ L} : ℝ) * B ^ 2) =
          -2 * η ^ 2 * ((n - ℓ : ℕ) : ℝ) / (((k - ℓ : ℕ) : ℝ) ^ 2) := by
        rw [hcard_compl]
        have hchoose_id :
            (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) * (((k - ℓ : ℕ) : ℝ)) =
            ((n - ℓ : ℕ) : ℝ) * (((n - ℓ - 1).choose (k - ℓ - 1) : ℕ) : ℝ) := by
          have hcm := Nat.choose_mul (n := n - ℓ) (k := k - ℓ) (s := 1) (by omega)
          simp only [Nat.choose_one_right] at hcm
          exact_mod_cast hcm
        have hnl_pos : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - ℓ by omega)
        have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - ℓ by omega)
        have hB_pos : (0 : ℝ) < B := by
          dsimp only [B]; exact_mod_cast Nat.choose_pos (by omega)
        dsimp only [t]
        rw [show (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) =
            ((n - ℓ : ℕ) : ℝ) * B / ((k - ℓ : ℕ) : ℝ) by
          rw [eq_div_iff hkl_pos.ne']
          exact hchoose_id]
        field_simp [hnl_pos.ne', hkl_pos.ne', hB_pos.ne']
      have h1 : νL.real {yL | (xL, yL) ∈ BadSet} ≤ rate := by
        refine (measureReal_mono hsub_tail (measure_ne_top _ _)).trans ?_
        rwa [hexp_eq] at haz
      have h2 := ENNReal.ofReal_le_ofReal h1
      rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h2
    · have hemp : {yL | (xL, yL) ∈ BadSet} = ∅ := by
        ext yL; simp [BadSet, hxδ]
      simp [hemp]
  dsimp only [Measure.real]
  rw [Measure.prod_apply hBad_meas]
  have hlint_le : (∫⁻ xL, νL (Prod.mk xL ⁻¹' BadSet) ∂μL) ≤ ENNReal.ofReal rate := by
    calc (∫⁻ xL, νL (Prod.mk xL ⁻¹' BadSet) ∂μL)
        ≤ ∫⁻ _xL, ENNReal.ofReal rate ∂μL :=
          lintegral_mono fun xL ↦ hfiber xL
      _ = ENNReal.ofReal rate := by simp [μL]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans ?_
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]

/-- If the hypergraphon root coordinate `x_{r(L)}` has zero `ℓ`-degree `deg_W(x_{r(L)}) = 0`,
then the sample link degree `deg_L(𝔾(n, W))` is almost surely `0`. -/
theorem prob_hypergraphonSubDegree_eq_zero_and_pos_subDegree {k n ℓ : ℕ} (hℓk : ℓ < k)
    (W : Hypergraphon k) (φ : Fin ℓ ↪ Fin n) :
    let L := Finset.univ.image φ
    (sampleMeasure k n).real
        {ω : SampleSpace k n |
          hypergraphonSubDegree k ℓ W (restrictRootCoord hℓk.le φ ω) = 0 ∧
          0 < subDegree (sampleHypergraph W (by omega) n ω) L} = 0 := by
  classical
  intro L
  obtain ⟨hNullProd_meas, hmeas_eq⟩ := sampleMeasure_link_event_eq_prod hℓk W φ
    (A := {(0 : ℝ)}) (B := Set.Ioi (0 : ℝ)) (measurableSet_singleton 0) measurableSet_Ioi
  simp only [Set.mem_singleton_iff, Set.mem_Ioi, Nat.cast_pos] at hNullProd_meas hmeas_eq
  rw [hmeas_eq]
  have hfib_zero : ∀ xL : RootSubIdx k n L → ℝ,
      (Measure.pi fun _ : NonRootSubIdx k n L ↦ unitIntervalMeasure)
        (Prod.mk xL ⁻¹'
          {p | hypergraphonSubDegree k ℓ W (rootCoordOfSub hℓk.le L φ
              (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) p.1) = 0 ∧
            0 < subDegree (sampleHypergraph W (by omega) n
              (mergeRootNonRoot L p.1 p.2)) L}) = 0 := by
    intro xL
    by_cases hx0 : hypergraphonSubDegree k ℓ W (rootCoordOfSub hℓk.le L φ
        (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) xL) = 0
    · have hint_fib := integral_fiber_subDegree_sampleHypergraph hℓk W φ xL
      dsimp only at hint_fib
      rw [hx0, zero_mul] at hint_fib
      have hae_fib := (integral_eq_zero_iff_of_nonneg
        (fun _ ↦ Nat.cast_nonneg _)
        (Integrable.of_bound
          ((measurable_subDegree_sampleHypergraph W (by omega) L).comp
            (measurable_pi_iff.mpr fun S ↦ by
              dsimp only [mergeRootNonRoot]; split_ifs with hS
              · exact measurable_const
              · exact measurable_pi_apply (⟨S, hS⟩ : NonRootSubIdx k n L))).aestronglyMeasurable
          (((n - #L).choose (k - #L) : ℕ) : ℝ)
          (Eventually.of_forall fun yL ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have h1 : subDegree (sampleHypergraph W (by omega) n (mergeRootNonRoot L xL yL)) L ≤
                (n - #L).choose (k - #L) := by
              simpa [Fintype.card_fin] using subDegree_le_choose _ L
            exact_mod_cast h1))).mp hint_fib
      change ∀ᵐ yL ∂(Measure.pi fun _ : NonRootSubIdx k n L ↦ unitIntervalMeasure),
          (subDegree (sampleHypergraph W (by omega) n
            (mergeRootNonRoot L xL yL)) L : ℝ) = 0 at hae_fib
      rw [ae_iff] at hae_fib
      refine measure_mono_null (fun yL hyL ↦ ?_) hae_fib
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hyL
      exact Nat.cast_ne_zero.mpr hyL.2.ne'
    · have hemp : Prod.mk xL ⁻¹'
          {p | hypergraphonSubDegree k ℓ W (rootCoordOfSub hℓk.le L φ
              (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) p.1) = 0 ∧
            0 < subDegree (sampleHypergraph W (by omega) n
              (mergeRootNonRoot L p.1 p.2)) L} = ∅ := by
        ext yL; simp [hx0]
      rw [hemp, measure_empty]
  dsimp only [Measure.real]
  rw [Measure.prod_apply hNullProd_meas]
  rw [lintegral_congr hfib_zero, lintegral_zero, ENNReal.toReal_zero]

end LinkVertexExposure

end Papers.arxiv_2302_08123
