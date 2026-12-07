module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Pieter Hart, "Many subalgebras of
   $\mathcal{P}(\omega)/\mathit{fin}$", arXiv:2303.08491 (v4), https://arxiv.org/abs/2303.08491,
   DOI: https://doi.org/10.1016/j.topol.2025.109280. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08491.DoubleArrow

import Mathlib.Analysis.Real.Cardinality

/-!
# Projections, Quotient Maps, Embeddings, and Realizations on Split Double-Arrow Spaces

This module develops the continuous maps and concrete realizations on
`Papers.arxiv_2303_08491.SplitDoubleArrow X` ($\mathbb{A}_X$) from Section 2 of Klaas Pieter
Hart, *Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$* (`arXiv:2303.08491v4`):

1. **First-coordinate projection and uncountability (`SplitDoubleArrow.proj`)**: continuous
   monotone surjection onto `unitInterval`, uncountability (`not_countable_univ`), and rational
   open-interval neighborhood refinement at unsplit points
   (`exists_ratIooUnitInterval_Ioo_subset_of_mem_nhds`).
2. **Monotone quotient surjections (`SplitDoubleArrow.mapOfSubset`)**: for `hXY : X ⊆ Y`, the
   continuous monotone surjection `C(SplitDoubleArrow X, SplitDoubleArrow Y)` collapsing newly
   unsplit fibers to `(x, false)`, satisfying `mapOfSubset_id` and commuting triangles
   `mapOfSubset_comp`.
3. **Subspace embeddings of unsplit subsets (`SplitDoubleArrow.embedOfSubset`)**: for
   `hAX : A ⊆ X \ {0, 1}`, `C(A, SplitDoubleArrow X)` sending `a ↦ (a.1, false)` is a topological
   embedding (`isEmbedding_embedOfSubset`), with dense range whenever `Dense A`.
4. **Concrete realizations**: `SplitDoubleArrow ∅` ($\mathbb{A}$) is compact, separable,
   zero-dimensional, perfect, and non-discrete, while
   `SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1) ≃ₜ unitInterval` (`unitIntervalHomeomorph`,
   $\mathbb{A}_{(0, 1)} \cong [0, 1]$) is connected and not zero-dimensional.

## Main declarations

- `Papers.arxiv_2303_08491.SplitDoubleArrow.proj`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.proj_surjective`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.proj_monotone`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.not_countable_univ`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.exists_ratIooUnitInterval_Ioo_subset_of_mem_nhds`.
- `Papers.arxiv_2303_08491.SplitDoubleArrow.mapOfSubset`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.mapOfSubset_surjective`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.mapOfSubset_monotone`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.isQuotientMap_mapOfSubset`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.mapOfSubset_id`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.mapOfSubset_comp`.
- `Papers.arxiv_2303_08491.SplitDoubleArrow.embedOfSubset`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.isEmbedding_embedOfSubset`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.proj_embedOfSubset`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.denseRange_embedOfSubset`.
- `Papers.arxiv_2303_08491.SplitDoubleArrow.unitIntervalOrderIso`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.unitIntervalHomeomorph`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.perfectSpace_empty`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.zeroDimensionalSpace_empty`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.not_discreteTopology_empty`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.connectedSpace_Ioo`,
  `Papers.arxiv_2303_08491.SplitDoubleArrow.not_zeroDimensionalSpace_Ioo`.

## Source correspondence

Formalizes Section 2 ("The spaces", lines 169–215) of Klaas Pieter Hart,
*Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$*, `arXiv:2303.08491v4`
(`many-subalgebras.tex`):

- Lines 169–178: perfection and zero-dimensionality of `SplitDoubleArrow ∅`, and homeomorphism
  `SplitDoubleArrow (Set.Ioo 0 1) ≃ₜ unitInterval`.
- Lines 179–185, 196–199: `SplitDoubleArrow.mapOfSubset`, surjectivity, monotonicity, identity,
  and commuting triangles `mapOfSubset_comp`.
- Lines 206–215: `SplitDoubleArrow.embedOfSubset`, `SplitDoubleArrow.isEmbedding_embedOfSubset`,
  and `SplitDoubleArrow.proj`.
-/

public section

namespace Papers.arxiv_2303_08491

open Filter Function OrderDual Set TopologicalSpace Topology

private instance instOrderTopologyUnitIntervalMaps : OrderTopology unitInterval :=
  orderTopology_of_ordConnected

namespace SplitDoubleArrow

/-! ### 1. Canonical first-coordinate projection and uncountability -/

section Projection

private lemma fst_monotone (X : Set unitInterval) : Monotone (fst : SplitDoubleArrow X → _) :=
  fun _ _ hpq ↦ (le_iff.mp hpq).elim le_of_lt fun h ↦ h.1.le

private lemma fst_surjective (X : Set unitInterval) :
    Function.Surjective (fst : SplitDoubleArrow X → unitInterval) := by
  intro x
  by_cases hx : x = 0
  · exact ⟨⊥, hx.symm⟩
  · exact ⟨lower X hx, rfl⟩

/-- The canonical continuous projection `SplitDoubleArrow X → unitInterval` sending `(x, i)` to
`x`. -/
@[expose] noncomputable def proj (X : Set unitInterval) : C(SplitDoubleArrow X, unitInterval) where
  toFun := fst
  continuous_toFun := by exact (fst_monotone X).continuous_of_surjective (fst_surjective X)

/-- Definitional formula for `SplitDoubleArrow.proj`. -/
theorem proj_def (X : Set unitInterval) :
    (proj X : SplitDoubleArrow X → unitInterval) = fst := rfl
/-- Pointwise evaluation of `SplitDoubleArrow.proj`. -/
@[simp, grind =] theorem proj_apply (X : Set unitInterval) (p : SplitDoubleArrow X) :
    proj X p = p.fst := rfl
/-- `SplitDoubleArrow.proj X` is surjective onto `unitInterval`. -/
theorem proj_surjective (X : Set unitInterval) : Function.Surjective (proj X) := fst_surjective X
/-- `SplitDoubleArrow.proj X` is monotone. -/
theorem proj_monotone (X : Set unitInterval) : Monotone (proj X) := fst_monotone X
/-- `SplitDoubleArrow.proj X` is a topological quotient map. -/
theorem isQuotientMap_proj (X : Set unitInterval) : Topology.IsQuotientMap (proj X) :=
  (proj X).continuous.isClosedMap.isQuotientMap (proj X).continuous (proj_surjective X)

/-- `SplitDoubleArrow X` is uncountable for every `X : Set unitInterval`. -/
theorem not_countable_univ (X : Set unitInterval) :
    ¬ (Set.univ : Set (SplitDoubleArrow X)).Countable := by
  intro h
  have hI : (Set.Icc (0 : ℝ) 1).Countable := by
    have hrange : (Subtype.val : unitInterval → ℝ) '' (proj X '' Set.univ) = Set.Icc 0 1 := by
      rw [Set.image_univ, Set.range_eq_univ.mpr (proj_surjective X), Subtype.coe_image_univ]
    exact hrange ▸ (h.image (proj X)).image Subtype.val
  exact zero_lt_one.not_ge (Cardinal.Real.Icc_countable_iff.mp hI)

/-- At any unsplit point `p : SplitDoubleArrow X` with `p.fst ∈ X \ {0, 1}`, every neighborhood
`U ∈ 𝓝 p` contains `proj X ⁻¹' Set.Ioo r₁ r₂` for rational interior points `r₁ < p.fst < r₂`. -/
theorem exists_ratIooUnitInterval_Ioo_subset_of_mem_nhds {X : Set unitInterval}
    {p : SplitDoubleArrow X} (hpX : p.fst ∈ X \ {0, 1})
    {U : Set (SplitDoubleArrow X)} (hU : U ∈ 𝓝 p) :
    ∃ r₁ ∈ ratIooUnitInterval, ∃ r₂ ∈ ratIooUnitInterval,
      p.fst ∈ Set.Ioo r₁ r₂ ∧ proj X ⁻¹' Set.Ioo r₁ r₂ ⊆ U := by
  have hp0 : (0 : unitInterval) < p.fst :=
    unitInterval.pos_iff_ne_zero.mpr fun h0 ↦ hpX.2 (Or.inl h0)
  have hp1 : p.fst < (1 : unitInterval) :=
    unitInterval.lt_one_iff_ne_one.mpr fun h1 ↦ hpX.2 (Or.inr h1)
  have hpsnd : p.snd = false := snd_eq_false_of_fst_mem hpX
  obtain ⟨l, u, ⟨hlp, hpu⟩, hluU⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' (a := p) ⟨⊥, lt_iff.mpr (Or.inl hp0)⟩
      ⟨⊤, lt_iff.mpr (Or.inl hp1)⟩).mp hU
  have hlfst : l.fst < p.fst := fst_lt_of_lt_of_snd_eq_false hlp hpsnd
  have hufst : p.fst < u.fst := by
    rcases lt_iff.mp hpu with hlt | ⟨heq, hlt⟩
    · exact hlt
    · exact absurd ((Bool.lt_iff.mp hlt).2.symm.trans (snd_eq_false_of_fst_mem (heq ▸ hpX)))
        Bool.false_ne_true.symm
  obtain ⟨r₁, hr₁Q, hr₁Ioo⟩ := exists_mem_ratIooUnitInterval_Ioo hlfst
  obtain ⟨r₂, hr₂Q, hr₂Ioo⟩ := exists_mem_ratIooUnitInterval_Ioo hufst
  exact ⟨r₁, hr₁Q, r₂, hr₂Q, ⟨hr₁Ioo.2, hr₂Ioo.1⟩, fun _ hq ↦
    hluU ⟨lt_iff.mpr (Or.inl (hr₁Ioo.1.trans hq.1)), lt_iff.mpr (Or.inl (hq.2.trans hr₂Ioo.2))⟩⟩

end Projection

/-! ### 2. Monotone quotient maps for inclusions $X \subseteq Y$ -/

section MapOfSubset

private lemma continuous_mapOfSubsetAux {X Y : Set unitInterval} (hXY : X ⊆ Y)
    (f : SplitDoubleArrow X → SplitDoubleArrow Y)
    (hf_fst : ∀ p, (f p).fst = p.fst)
    (hf_mem : ∀ p, p.fst ∈ Y \ {0, 1} → (f p).snd = false)
    (hf_notMem : ∀ p, p.fst ∉ Y \ {0, 1} → (f p).snd = p.snd) :
    Continuous f := by
  rw [OrderTopology.continuous_iff]
  intro q
  constructor
  · cases hqs : q.snd
    · have hq0 : q.fst ≠ 0 := fst_ne_zero_of_snd_eq_false hqs
      by_cases hqY : q.fst ∈ Y \ {0, 1}
      · by_cases hqX : q.fst ∈ X \ {0, 1}
        · refine (?_ : f ⁻¹' Set.Ioi q = Set.Ioi (lower X hq0)) ▸ isOpen_Ioi
          ext p; rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioi, lt_iff, lt_iff, hf_fst,
            fst_lower, snd_lower, hqs]
          by_cases hp : q.fst = p.fst
          · rw [hp, hf_mem p (hp ▸ hqY), snd_eq_false_of_fst_mem (hp ▸ hqX)]
          · simp [hp]
        · have hq1 : q.fst ≠ 1 := fun h1 ↦ hqY.2 (Or.inr h1)
          refine (?_ : f ⁻¹' Set.Ioi q = Set.Ioi (upper X hq1 hqX)) ▸ isOpen_Ioi
          ext p; rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioi, lt_iff, lt_iff, hf_fst,
            fst_upper, snd_upper, hqs]
          by_cases hp : q.fst = p.fst
          · rw [hp, hf_mem p (hp ▸ hqY)]; cases p.snd <;> simp
          · simp [hp]
      · refine (?_ : f ⁻¹' Set.Ioi q = Set.Ioi (lower X hq0)) ▸ isOpen_Ioi
        ext p; rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioi, lt_iff, lt_iff, hf_fst,
          fst_lower, snd_lower, hqs]
        by_cases hp : q.fst = p.fst
        · rw [hp, hf_notMem p (hp ▸ hqY)]
        · simp [hp]
    · have hq1 : q.fst ≠ 1 := fst_ne_one_of_snd_eq_true hqs
      have hqY : q.fst ∉ Y \ {0, 1} := fst_notMem_of_snd_eq_true hqs
      refine (?_ : f ⁻¹' Set.Ioi q = Set.Ioi (upper X hq1 fun hx ↦ hqY ⟨hXY hx.1, hx.2⟩)) ▸
        isOpen_Ioi
      ext p; rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioi, lt_iff, lt_iff, hf_fst,
        fst_upper, snd_upper, hqs]
      cases (f p).snd <;> cases p.snd <;> simp
  · cases hqs : q.snd
    · refine (?_ : f ⁻¹' Set.Iio q = Set.Iio (lower X (fst_ne_zero_of_snd_eq_false hqs))) ▸
        isOpen_Iio
      ext p; rw [Set.mem_preimage, Set.mem_Iio, Set.mem_Iio, lt_iff, lt_iff, hf_fst,
        fst_lower, snd_lower, hqs]
      cases (f p).snd <;> cases p.snd <;> simp
    · have hq1 : q.fst ≠ 1 := fst_ne_one_of_snd_eq_true hqs
      have hqY : q.fst ∉ Y \ {0, 1} := fst_notMem_of_snd_eq_true hqs
      refine (?_ : f ⁻¹' Set.Iio q = Set.Iio (upper X hq1 fun hx ↦ hqY ⟨hXY hx.1, hx.2⟩)) ▸
        isOpen_Iio
      ext p; rw [Set.mem_preimage, Set.mem_Iio, Set.mem_Iio, lt_iff, lt_iff, hf_fst,
        fst_upper, snd_upper, hqs]
      by_cases hp : p.fst = q.fst
      · rw [hp, hf_notMem p (hp.symm ▸ hqY)]
      · simp [hp]

/-- The natural continuous monotone surjection `SplitDoubleArrow X → SplitDoubleArrow Y` induced
by an inclusion `hXY : X ⊆ Y`, collapsing `(x, i)` to `(x, false)` for `x ∈ Y \ {0, 1}` and
acting as the identity elsewhere. -/
noncomputable def mapOfSubset {X Y : Set unitInterval} (hXY : X ⊆ Y) :
    C(SplitDoubleArrow X, SplitDoubleArrow Y) where
  toFun p :=
    mk p.fst (@ite _ (p.fst ∈ Y \ {0, 1}) (Classical.propDecidable _) false p.snd)
      (by
        split_ifs with hy
        · exact fun h ↦ hy.2 (Or.inl (congrArg (fun q ↦ (ofLex q).1) h))
        · exact p.2.1)
      (by
        split_ifs with hy
        · exact fun h ↦ Bool.false_ne_true (congrArg (fun q ↦ (ofLex q).2) h)
        · exact p.2.2.1)
      (fun _ ↦ by split_ifs; rfl)
  continuous_toFun := by
    exact continuous_mapOfSubsetAux hXY _ (fun _ ↦ rfl)
      (fun _ _ ↦ by rw [snd_mk]; split_ifs; rfl)
      (fun _ _ ↦ by rw [snd_mk]; split_ifs; rfl)

/-- Definitional formula for `SplitDoubleArrow.mapOfSubset` on underlying coordinates. -/
theorem mapOfSubset_def {X Y : Set unitInterval} (hXY : X ⊆ Y) (p : SplitDoubleArrow X) :
    (mapOfSubset hXY p).1 =
      toLex (p.fst, @ite _ (p.fst ∈ Y \ {0, 1}) (Classical.propDecidable _) false p.snd) := by rfl
/-- Coordinate evaluation of `SplitDoubleArrow.mapOfSubset`. -/
theorem mapOfSubset_apply {X Y : Set unitInterval} (hXY : X ⊆ Y) (p : SplitDoubleArrow X) :
    (mapOfSubset hXY p).fst = p.fst ∧
      (mapOfSubset hXY p).snd =
        @ite _ (p.fst ∈ Y \ {0, 1}) (Classical.propDecidable _) false p.snd := by exact ⟨rfl, rfl⟩
/-- First coordinate of `SplitDoubleArrow.mapOfSubset hXY p`. -/
@[simp, grind =] theorem fst_mapOfSubset {X Y : Set unitInterval} (hXY : X ⊆ Y)
    (p : SplitDoubleArrow X) : (mapOfSubset hXY p).fst = p.fst := by rfl

/-- Second coordinate of `SplitDoubleArrow.mapOfSubset hXY p` when `p.fst ∈ Y \ {0, 1}`. -/
@[simp, grind =] theorem snd_mapOfSubset_of_mem {X Y : Set unitInterval} (hXY : X ⊆ Y)
    {p : SplitDoubleArrow X} (hp : p.fst ∈ Y \ {0, 1}) : (mapOfSubset hXY p).snd = false := by
  rw [(mapOfSubset_apply hXY p).2]; split_ifs; rfl
/-- Second coordinate of `SplitDoubleArrow.mapOfSubset hXY p` when `p.fst ∉ Y \ {0, 1}`. -/
@[simp, grind =] theorem snd_mapOfSubset_of_notMem {X Y : Set unitInterval} (hXY : X ⊆ Y)
    {p : SplitDoubleArrow X} (hp : p.fst ∉ Y \ {0, 1}) : (mapOfSubset hXY p).snd = p.snd := by
  rw [(mapOfSubset_apply hXY p).2]; split_ifs; rfl
/-- Compatibility of `SplitDoubleArrow.mapOfSubset` with `SplitDoubleArrow.proj`. -/
@[simp, grind =] theorem proj_comp_mapOfSubset {X Y : Set unitInterval} (hXY : X ⊆ Y) :
    (proj Y).comp (mapOfSubset hXY) = proj X := ContinuousMap.ext fun _ ↦ rfl

/-- `SplitDoubleArrow.mapOfSubset hXY` is surjective whenever `X ⊆ Y`. -/
theorem mapOfSubset_surjective {X Y : Set unitInterval} (hXY : X ⊆ Y) :
    Function.Surjective (mapOfSubset hXY) := by
  intro q
  let p : SplitDoubleArrow X := ⟨q.1, q.2.1, q.2.2.1, fun hx ↦ q.2.2.2 ⟨hXY hx.1, hx.2⟩⟩
  refine ⟨p, ext rfl ?_⟩
  by_cases hqY : q.fst ∈ Y \ {0, 1}
  · rw [snd_mapOfSubset_of_mem hXY hqY, snd_eq_false_of_fst_mem hqY]
  · exact snd_mapOfSubset_of_notMem hXY hqY

/-- `SplitDoubleArrow.mapOfSubset hXY` is monotone whenever `X ⊆ Y`. -/
theorem mapOfSubset_monotone {X Y : Set unitInterval} (hXY : X ⊆ Y) :
    Monotone (mapOfSubset hXY) := by
  intro p q hpq
  rw [le_iff, fst_mapOfSubset, fst_mapOfSubset]
  rcases le_iff.mp hpq with hlt | ⟨heq, hle⟩
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    by_cases hpY : p.fst ∈ Y \ {0, 1}
    · rw [snd_mapOfSubset_of_mem hXY hpY, snd_mapOfSubset_of_mem hXY (heq ▸ hpY)]
    · rw [snd_mapOfSubset_of_notMem hXY hpY, snd_mapOfSubset_of_notMem hXY (heq ▸ hpY)]
      exact hle

/-- `SplitDoubleArrow.mapOfSubset hXY` is a topological quotient map. -/
theorem isQuotientMap_mapOfSubset {X Y : Set unitInterval} (hXY : X ⊆ Y) :
    Topology.IsQuotientMap (mapOfSubset hXY) :=
  (mapOfSubset hXY).continuous.isClosedMap.isQuotientMap (mapOfSubset hXY).continuous
    (mapOfSubset_surjective hXY)

/-- Functorial identity law for `SplitDoubleArrow.mapOfSubset`. -/
@[simp, grind =] theorem mapOfSubset_id {X : Set unitInterval} :
    mapOfSubset (Subset.rfl : X ⊆ X) = ContinuousMap.id (SplitDoubleArrow X) := by
  refine ContinuousMap.ext fun p ↦ ext rfl ?_
  by_cases hp : p.fst ∈ X \ {0, 1}
  · exact (snd_mapOfSubset_of_mem Subset.rfl hp).trans (snd_eq_false_of_fst_mem hp).symm
  · exact snd_mapOfSubset_of_notMem Subset.rfl hp

/-- Functorial composition law (commuting triangles) for `SplitDoubleArrow.mapOfSubset`. -/
theorem mapOfSubset_comp {X Y Z : Set unitInterval} (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) :
    mapOfSubset (hXY.trans hYZ) = (mapOfSubset hYZ).comp (mapOfSubset hXY) := by
  refine ContinuousMap.ext fun p ↦ ext rfl ?_
  by_cases hpZ : p.fst ∈ Z \ {0, 1}
  · have hpZ' : (mapOfSubset hXY p).fst ∈ Z \ {0, 1} := hpZ
    rw [snd_mapOfSubset_of_mem (hXY.trans hYZ) hpZ, ContinuousMap.comp_apply,
      snd_mapOfSubset_of_mem hYZ hpZ']
  · have hpY : p.fst ∉ Y \ {0, 1} := fun hy ↦ hpZ ⟨hYZ hy.1, hy.2⟩
    have hpZ' : (mapOfSubset hXY p).fst ∉ Z \ {0, 1} := hpZ
    rw [snd_mapOfSubset_of_notMem (hXY.trans hYZ) hpZ, ContinuousMap.comp_apply,
      snd_mapOfSubset_of_notMem hYZ hpZ', snd_mapOfSubset_of_notMem hXY hpY]

end MapOfSubset

/-! ### 3. Subspace embedding of unsplit subsets $A \subseteq X \setminus \{0, 1\}$ -/

section EmbedOfSubset

/-- The canonical continuous inclusion `C(A, SplitDoubleArrow X)` of an unsplit subset
`A ⊆ X \ {0, 1}`, sending `a ↦ (a.1, false)`. -/
@[expose] def embedOfSubset {X A : Set unitInterval} (hAX : A ⊆ X \ {0, 1}) :
    C(A, SplitDoubleArrow X) where
  toFun a := lower X (fun h0 ↦ (hAX a.2).2 (Or.inl h0))
  continuous_toFun := by
    rw [OrderTopology.continuous_iff]
    intro q
    constructor
    · have hpre : (fun a : A ↦ lower X (fun h0 ↦ (hAX a.2).2 (Or.inl h0))) ⁻¹' Set.Ioi q =
          Subtype.val ⁻¹' Set.Ioi q.fst := by ext a; simp
      exact hpre ▸ isOpen_Ioi.preimage continuous_subtype_val
    · have hpre : (fun a : A ↦ lower X (fun h0 ↦ (hAX a.2).2 (Or.inl h0))) ⁻¹' Set.Iio q =
          Subtype.val ⁻¹' Set.Iio q.fst := by
        ext a
        simp only [Set.mem_preimage, Set.mem_Iio, lt_iff, fst_lower, snd_lower]
        refine ⟨fun h ↦ h.elim id fun ⟨heq, hlt⟩ ↦ ?_, Or.inl⟩
        exact absurd ((Bool.lt_iff.mp hlt).2.symm.trans (snd_eq_false_of_fst_mem (heq ▸ hAX a.2)))
          Bool.false_ne_true.symm
      exact hpre ▸ isOpen_Iio.preimage continuous_subtype_val

/-- Definitional formula for `SplitDoubleArrow.embedOfSubset`. -/
theorem embedOfSubset_def {X A : Set unitInterval} (hAX : A ⊆ X \ {0, 1}) (a : A) :
    embedOfSubset hAX a = lower X (fun h0 ↦ (hAX a.2).2 (Or.inl h0)) := rfl
/-- First coordinate of `SplitDoubleArrow.embedOfSubset hAX a`. -/
@[simp, grind =] theorem fst_embedOfSubset {X A : Set unitInterval} (hAX : A ⊆ X \ {0, 1})
    (a : A) : (embedOfSubset hAX a).fst = a.1 := rfl
/-- Second coordinate of `SplitDoubleArrow.embedOfSubset hAX a`. -/
@[simp, grind =] theorem snd_embedOfSubset {X A : Set unitInterval} (hAX : A ⊆ X \ {0, 1})
    (a : A) : (embedOfSubset hAX a).snd = false := rfl
/-- `SplitDoubleArrow.proj X` is a left inverse to `SplitDoubleArrow.embedOfSubset hAX` up to
subtype coercion. -/
theorem proj_embedOfSubset {X A : Set unitInterval} (hAX : A ⊆ X \ {0, 1}) (a : A) :
    proj X (embedOfSubset hAX a) = a.1 := rfl

/-- Whenever `A ⊆ X \ {0, 1}`, `SplitDoubleArrow.embedOfSubset hAX` is a topological embedding:
the subspace topology inherited from `SplitDoubleArrow X` agrees with that inherited from
`unitInterval`. -/
theorem isEmbedding_embedOfSubset {X A : Set unitInterval} (hAX : A ⊆ X \ {0, 1}) :
    Topology.IsEmbedding (embedOfSubset hAX) :=
  Topology.IsEmbedding.of_comp (embedOfSubset hAX).continuous (proj X).continuous
    Topology.IsEmbedding.subtypeVal

/-- Whenever `A ⊆ X \ {0, 1}` is dense in `unitInterval`, `SplitDoubleArrow.embedOfSubset hAX`
has dense range in `SplitDoubleArrow X`. -/
theorem denseRange_embedOfSubset {X A : Set unitInterval} (hAX : A ⊆ X \ {0, 1})
    (hAd : Dense A) : DenseRange (embedOfSubset hAX) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hUo ⟨p, hpU⟩
  obtain ⟨a, b, hab, hsub⟩ := exists_Ioo_lower_subset_nhds p (hUo.mem_nhds hpU)
  obtain ⟨r, -, hrIoo⟩ := exists_mem_ratIooUnitInterval_Ioo hab
  obtain ⟨x, hxIoo, hxA⟩ := hAd.inter_open_nonempty (Set.Ioo a b) isOpen_Ioo ⟨r, hrIoo⟩
  exact ⟨embedOfSubset hAX ⟨x, hxA⟩, (hsub hxIoo).2, ⟨x, hxA⟩, rfl⟩

end EmbedOfSubset

/-! ### 4. Concrete realizations $\mathbb{A}_\emptyset$ and $\mathbb{A}_{(0, 1)} \cong [0, 1]$ -/

section ConcreteRealizations

private lemma dense_compl_empty_inter_Ioo :
    Dense ((∅ : Set unitInterval)ᶜ ∩ Set.Ioo (0 : unitInterval) 1) :=
  dense_ratIooUnitInterval.mono fun _ hx ↦ ⟨Set.notMem_empty _, ratIooUnitInterval_subset_Ioo hx⟩

/-- The classical Alexandroff double-arrow space `SplitDoubleArrow ∅` is totally disconnected. -/
instance instTotallyDisconnectedSpaceEmpty : TotallyDisconnectedSpace (SplitDoubleArrow ∅) :=
  totallyDisconnectedSpace_of_dense_compl dense_compl_empty_inter_Ioo
/-- The classical Alexandroff double-arrow space `SplitDoubleArrow ∅` is zero-dimensional. -/
instance instZeroDimensionalSpaceEmpty : ZeroDimensionalSpace (SplitDoubleArrow ∅) :=
  zeroDimensionalSpace_of_dense_compl dense_compl_empty_inter_Ioo

/-- Positive witness: the classical Alexandroff double-arrow space `SplitDoubleArrow ∅` is
perfect (has no isolated points). -/
theorem perfectSpace_empty : PerfectSpace (SplitDoubleArrow ∅) := inferInstance
/-- Positive witness: `SplitDoubleArrow ∅` is compact. -/
theorem compactSpace_empty : CompactSpace (SplitDoubleArrow ∅) := inferInstance
/-- Positive witness: `SplitDoubleArrow ∅` is separable. -/
theorem separableSpace_empty : SeparableSpace (SplitDoubleArrow ∅) := inferInstance
/-- Positive witness: `SplitDoubleArrow ∅` is zero-dimensional. -/
theorem zeroDimensionalSpace_empty : ZeroDimensionalSpace (SplitDoubleArrow ∅) := inferInstance
/-- Negative witness: `SplitDoubleArrow ∅` is not discrete. -/
theorem not_discreteTopology_empty : ¬ DiscreteTopology (SplitDoubleArrow ∅) :=
  not_discreteTopology ∅

private lemma eq_of_fst_eq_Ioo {p q : SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)}
    (h : p.fst = q.fst) : p = q := by
  refine ext h ?_
  by_cases h0 : p.fst = 0
  · rw [snd_eq_true_of_fst_eq_zero h0, snd_eq_true_of_fst_eq_zero (h ▸ h0)]
  · by_cases h1 : p.fst = 1
    · rw [snd_eq_false_of_fst_eq_one h1, snd_eq_false_of_fst_eq_one (h ▸ h1)]
    · have hpIoo : p.fst ∈ Set.Ioo (0 : unitInterval) 1 \ {0, 1} :=
        ⟨⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩,
          by simp [h0, h1]⟩
      rw [snd_eq_false_of_fst_mem hpIoo, snd_eq_false_of_fst_mem (h ▸ hpIoo)]

/-- Order isomorphism `SplitDoubleArrow (Set.Ioo 0 1) ≃o unitInterval`, witnessing that leaving no
interior point split recovers the linearly ordered unit interval $[0, 1]$. -/
noncomputable def unitIntervalOrderIso :
    SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1) ≃o unitInterval where
  toFun := fst
  invFun x :=
    @dite _ (x = 0) (Classical.propDecidable _)
      (fun _ ↦ ⊥) (fun hx ↦ lower (Set.Ioo (0 : unitInterval) 1) hx)
  left_inv p := by
    classical
    apply eq_of_fst_eq_Ioo
    by_cases hp : p.fst = 0 <;> simp [hp]
  right_inv x := by
    classical
    by_cases hx : x = 0 <;> simp [hx]
  map_rel_iff' {p q} := by
    exact ⟨fun hpq ↦ hpq.lt_or_eq.elim (fun hlt ↦ le_iff.mpr (Or.inl hlt))
      (fun heq ↦ (eq_of_fst_eq_Ioo heq).le), fun hpq ↦ fst_monotone _ hpq⟩

/-- Forward evaluation of `SplitDoubleArrow.unitIntervalOrderIso`. -/
@[simp, grind =] theorem unitIntervalOrderIso_apply
    (p : SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)) :
    unitIntervalOrderIso p = p.fst := by rfl
/-- First coordinate of `SplitDoubleArrow.unitIntervalOrderIso.symm x`. -/
@[simp, grind =] theorem fst_unitIntervalOrderIso_symm_apply (x : unitInterval) :
    (unitIntervalOrderIso.symm x).fst = x := unitIntervalOrderIso.apply_symm_apply x

/-- Homeomorphism `SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1) ≃ₜ unitInterval`
($\mathbb{A}_{(0, 1)} \cong [0, 1]$). -/
noncomputable def unitIntervalHomeomorph :
    SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1) ≃ₜ unitInterval :=
  unitIntervalOrderIso.toHomeomorph
/-- Definitional relation between `unitIntervalHomeomorph` and `unitIntervalOrderIso`. -/
theorem unitIntervalHomeomorph_def :
    unitIntervalHomeomorph = unitIntervalOrderIso.toHomeomorph := by rfl
/-- Forward evaluation of `SplitDoubleArrow.unitIntervalHomeomorph`. -/
@[simp, grind =] theorem unitIntervalHomeomorph_apply
    (p : SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)) :
    unitIntervalHomeomorph p = p.fst := by rfl
/-- First coordinate of `SplitDoubleArrow.unitIntervalHomeomorph.symm x`. -/
@[simp, grind =] theorem fst_unitIntervalHomeomorph_symm_apply (x : unitInterval) :
    (unitIntervalHomeomorph.symm x).fst = x := unitIntervalHomeomorph.apply_symm_apply x

/-- `SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)` is connected. -/
instance instConnectedSpaceIoo :
    ConnectedSpace (SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)) :=
  unitIntervalHomeomorph.symm.surjective.connectedSpace unitIntervalHomeomorph.symm.continuous
/-- Positive witness: `SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)` is connected. -/
theorem connectedSpace_Ioo : ConnectedSpace (SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)) :=
  inferInstance
/-- Negative witness: `SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)` is not totally
disconnected. -/
theorem not_totallyDisconnectedSpace_Ioo :
    ¬ TotallyDisconnectedSpace (SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)) := fun _ ↦
  not_subsingleton (SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1))
    subsingleton_of_preconnected_totallyDisconnected
/-- Negative witness: `SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)` is not zero-dimensional. -/
theorem not_zeroDimensionalSpace_Ioo :
    ¬ ZeroDimensionalSpace (SplitDoubleArrow (Set.Ioo (0 : unitInterval) 1)) := fun _ ↦
  not_totallyDisconnectedSpace_Ioo inferInstance

end ConcreteRealizations

end SplitDoubleArrow

end Papers.arxiv_2303_08491
