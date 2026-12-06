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

public import Papers.arxiv_2303_08491.BernsteinFamily
public import Papers.arxiv_2303_08491.DoubleArrowMaps

/-!
# Supports, Compact Zero-Dimensional Spaces $K_X$, and Non-Surjectivity

This module formalizes the family $\{K_X : X \subseteq \mathfrak{c}\}$ of compact
zero-dimensional spaces with commuting continuous surjections
$\{h_{X, Y} : X \subseteq Y \subseteq \mathfrak{c}\}$ and proves the non-existence of continuous
surjections $K_X \to K_Y$ whenever $X \not\subseteq Y$, from Sections 2 and 4 of Klaas Pieter
Hart, *Many subalgebras of $\mathcal{P}(\omega)/\mathit{fin}$* (`arXiv:2303.08491v4`):

1. **Supports $S_X$ (`Papers.arxiv_2303_08491.familySupport`)**: for every
   `X : Set Cardinal.continuum.{0}.ord.ToType`, the subset
   $S_X = (\mathbb{Q} \cap (0, 1)) \cup \bigcup_{\alpha \in X} A_\alpha \subseteq (0, 1)$,
   monotonicity under set inclusion, disjointness from $A_\alpha \cup V$ whenever $\alpha \notin X$,
   and density of $S_X^\complement \cap (0, 1)$ in $[0, 1]$ (witnessed by $V$).
2. **Compact zero-dimensional spaces $K_X = \mathbb{A}_{S_X}$ and commuting surjections
   (`FamilySpace`, `familyQuotientMap`)**: each `FamilySpace X` inherits compactness,
   separability, Hausdorffness, perfection, total disconnectedness, and zero-dimensionality from
   `SplitDoubleArrow`, while inclusions `hXY : X ⊆ Y` induce continuous monotone quotient
   surjections `familyQuotientMap hXY : C(FamilySpace X, FamilySpace Y)` satisfying
   `familyQuotientMap_id` and commuting triangles `familyQuotientMap_comp`.
3. **Countable-range theorem (`countable_range_continuousMap_doubleArrow`)**: if
   $X, Y \subseteq (0, 1)$ satisfy $\mathbb{Q} \cap (0, 1) \subseteq X$, $A_\alpha \subseteq X$,
   and $Y \cap (A_\alpha \cup V) = \emptyset$, then every continuous map
   $s : \mathbb{A}_X \to \mathbb{A}_Y$ has countable range.
4. **Non-existence of continuous surjections and separation witnesses**: for
   `X Y : Set Cardinal.continuum.{0}.ord.ToType` with `¬ X ⊆ Y`, every continuous map
   `C(FamilySpace X, FamilySpace Y)` has countable range, so no continuous surjection exists;
   consequently, a continuous surjection `FamilySpace X → FamilySpace Y` exists if and only if
   `X ⊆ Y`, witnessed concretely by `∅` and `{α}`.

## Main declarations

- `Papers.arxiv_2303_08491.familySupport`,
  `Papers.arxiv_2303_08491.familySupport_subset_Ioo`,
  `Papers.arxiv_2303_08491.ratIooUnitInterval_subset_familySupport`,
  `Papers.arxiv_2303_08491.bernsteinFamilyA_subset_familySupport`,
  `Papers.arxiv_2303_08491.familySupport_mono`,
  `Papers.arxiv_2303_08491.disjoint_familySupport_bernsteinFamilyA_union_V`,
  `Papers.arxiv_2303_08491.dense_compl_familySupport_inter_Ioo`.
- `Papers.arxiv_2303_08491.FamilySpace`,
  `Papers.arxiv_2303_08491.totallyDisconnectedSpace_familySpace`,
  `Papers.arxiv_2303_08491.zeroDimensionalSpace_familySpace`,
  `Papers.arxiv_2303_08491.familyQuotientMap`,
  `Papers.arxiv_2303_08491.familyQuotientMap_surjective`,
  `Papers.arxiv_2303_08491.familyQuotientMap_monotone`,
  `Papers.arxiv_2303_08491.isQuotientMap_familyQuotientMap`,
  `Papers.arxiv_2303_08491.familyQuotientMap_id`,
  `Papers.arxiv_2303_08491.familyQuotientMap_comp`.
- `Papers.arxiv_2303_08491.countable_range_continuousMap_doubleArrow`,
  `Papers.arxiv_2303_08491.countable_range_continuousMap_familySpace`,
  `Papers.arxiv_2303_08491.not_exists_continuous_surjective_familySpace`,
  `Papers.arxiv_2303_08491.exists_continuous_surjective_familySpace_iff`,
  `Papers.arxiv_2303_08491.exists_familySpace_surjection_separation`.

## Source correspondence

- `many-subalgebras.tex` (`arXiv:2303.08491v4`):
  - Section 2, lines 187--205 ($S_X$, $K_X = \mathbb{A}_{S_X}$, and commuting surjections
    $h_{X, Y}$): `familySupport`, `FamilySpace`, `totallyDisconnectedSpace_familySpace`,
    `zeroDimensionalSpace_familySpace`, `familyQuotientMap`, `familyQuotientMap_surjective`,
    `familyQuotientMap_id`, `familyQuotientMap_comp`.
  - Section 4, lines 348--433 (Lemma 4.1):
    `countable_range_continuousMap_doubleArrow`.
  - Section 4, lines 344--346 and 435--442 (non-existence of continuous surjections
    $K_X \to K_Y$ for $X \not\subseteq Y$):
    `countable_range_continuousMap_familySpace`, `not_exists_continuous_surjective_familySpace`,
    `exists_continuous_surjective_familySpace_iff`, and witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2303_08491

open Descriptive Filter Function Set TopologicalSpace Topology

/-! ### 1. Supports $S_X$ in $(0, 1)$ -/

/-- The support subset $S_X = (\mathbb{Q} \cap (0, 1)) \cup \bigcup_{\alpha \in X} A_\alpha$
inside `(0, 1)` associated with `X : Set Cardinal.continuum.{0}.ord.ToType`. -/
noncomputable def familySupport (X : Set Cardinal.continuum.{0}.ord.ToType) : Set unitInterval :=
  ratIooUnitInterval ∪ ⋃ α ∈ X, bernsteinFamilyA α

/-- Definitional formula for `familySupport`. -/
theorem familySupport_def (X : Set Cardinal.continuum.{0}.ord.ToType) :
    familySupport X = ratIooUnitInterval ∪ ⋃ α ∈ X, bernsteinFamilyA α := rfl

/-- Membership characterization for `familySupport`. -/
@[simp, grind =]
theorem mem_familySupport_iff {X : Set Cardinal.continuum.{0}.ord.ToType} {x : unitInterval} :
    x ∈ familySupport X ↔
      x ∈ ratIooUnitInterval ∨ ∃ α ∈ X, x ∈ bernsteinFamilyA α := by
  simp only [familySupport_def, Set.mem_union, Set.mem_iUnion, exists_prop]

/-- Every point of `familySupport X` lies in `Set.Ioo (0 : unitInterval) 1`. -/
theorem familySupport_subset_Ioo (X : Set Cardinal.continuum.{0}.ord.ToType) :
    familySupport X ⊆ Set.Ioo (0 : unitInterval) 1 := by
  rintro x hx
  rcases mem_familySupport_iff.mp hx with hxQ | ⟨α, -, hxA⟩
  · exact ratIooUnitInterval_subset_Ioo hxQ
  · exact bernsteinFamilyA_subset_Ioo α hxA

/-- The rational interior points `ratIooUnitInterval` are contained in `familySupport X`. -/
theorem ratIooUnitInterval_subset_familySupport (X : Set Cardinal.continuum.{0}.ord.ToType) :
    ratIooUnitInterval ⊆ familySupport X :=
  Set.subset_union_left

/-- Whenever `α ∈ X`, the Bernstein set `bernsteinFamilyA α` is contained in `familySupport X`. -/
theorem bernsteinFamilyA_subset_familySupport {X : Set Cardinal.continuum.{0}.ord.ToType}
    {α : Cardinal.continuum.{0}.ord.ToType} (hα : α ∈ X) :
    bernsteinFamilyA α ⊆ familySupport X :=
  (Set.subset_biUnion_of_mem hα).trans Set.subset_union_right

/-- Monotonicity of `familySupport` with respect to set inclusion. -/
theorem familySupport_mono {X Y : Set Cardinal.continuum.{0}.ord.ToType} (hXY : X ⊆ Y) :
    familySupport X ⊆ familySupport Y :=
  Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left hXY)

/-- Whenever `α ∉ X`, `familySupport X` is disjoint from `bernsteinFamilyA α ∪ bernsteinFamilyV`. -/
theorem disjoint_familySupport_bernsteinFamilyA_union_V
    {X : Set Cardinal.continuum.{0}.ord.ToType}
    {α : Cardinal.continuum.{0}.ord.ToType} (hα : α ∉ X) :
    Disjoint (familySupport X) (bernsteinFamilyA α ∪ bernsteinFamilyV) := by
  rw [Set.disjoint_left]
  rintro x hxS (hxA | hxV)
  · rcases mem_familySupport_iff.mp hxS with hxQ | ⟨β, hβX, hxB⟩
    · exact Set.disjoint_left.mp (disjoint_bernsteinFamilyA_rat α) hxA hxQ.2.2
    · exact Set.disjoint_left.mp
        (pairwise_disjoint_bernsteinFamilyA (ne_of_mem_of_not_mem hβX hα)) hxB hxA
  · rcases mem_familySupport_iff.mp hxS with hxQ | ⟨β, -, hxB⟩
    · exact Set.disjoint_left.mp disjoint_bernsteinFamilyV_rat hxV hxQ.2.2
    · exact Set.disjoint_left.mp (disjoint_bernsteinFamilyV_bernsteinFamilyA β) hxV hxB

/-- The complement of `familySupport X` in `(0, 1)` is dense in `unitInterval`, since it contains
the dense Bernstein set `bernsteinFamilyV`. -/
theorem dense_compl_familySupport_inter_Ioo (X : Set Cardinal.continuum.{0}.ord.ToType) :
    Dense ((familySupport X)ᶜ ∩ Set.Ioo (0 : unitInterval) 1) := by
  refine dense_bernsteinFamilyV.mono fun x hxV ↦ ⟨fun hxS ↦ ?_,
    bernsteinFamilyV_subset_Ioo hxV⟩
  rcases mem_familySupport_iff.mp hxS with hxQ | ⟨α, -, hxA⟩
  · exact Set.disjoint_left.mp disjoint_bernsteinFamilyV_rat hxV hxQ.2.2
  · exact Set.disjoint_left.mp (disjoint_bernsteinFamilyV_bernsteinFamilyA α) hxV hxA

/-! ### 2. Compact zero-dimensional spaces $K_X$ and commuting quotient maps -/

/-- The compact zero-dimensional space $K_X = \mathbb{A}_{S_X}$ associated with a subset
`X : Set Cardinal.continuum.{0}.ord.ToType`. -/
abbrev FamilySpace (X : Set Cardinal.continuum.{0}.ord.ToType) : Type :=
  SplitDoubleArrow (familySupport X)

/-- Definitional formula for `FamilySpace`. -/
theorem familySpace_def (X : Set Cardinal.continuum.{0}.ord.ToType) :
    FamilySpace X = SplitDoubleArrow (familySupport X) := rfl

/-- Every `FamilySpace X` is totally disconnected. -/
instance instTotallyDisconnectedSpaceFamilySpace
    (X : Set Cardinal.continuum.{0}.ord.ToType) :
    TotallyDisconnectedSpace (FamilySpace X) :=
  SplitDoubleArrow.totallyDisconnectedSpace_of_dense_compl (dense_compl_familySupport_inter_Ioo X)

/-- Every `FamilySpace X` is zero-dimensional. -/
instance instZeroDimensionalSpaceFamilySpace
    (X : Set Cardinal.continuum.{0}.ord.ToType) :
    ZeroDimensionalSpace (FamilySpace X) :=
  SplitDoubleArrow.zeroDimensionalSpace_of_dense_compl (dense_compl_familySupport_inter_Ioo X)

/-- Every `FamilySpace X` is totally disconnected. -/
theorem totallyDisconnectedSpace_familySpace (X : Set Cardinal.continuum.{0}.ord.ToType) :
    TotallyDisconnectedSpace (FamilySpace X) :=
  inferInstance

/-- Every `FamilySpace X` is zero-dimensional. -/
theorem zeroDimensionalSpace_familySpace (X : Set Cardinal.continuum.{0}.ord.ToType) :
    ZeroDimensionalSpace (FamilySpace X) :=
  inferInstance

/-- The natural continuous monotone surjection `h_{X, Y} : FamilySpace X → FamilySpace Y`
induced by an inclusion `hXY : X ⊆ Y`. -/
noncomputable def familyQuotientMap {X Y : Set Cardinal.continuum.{0}.ord.ToType} (hXY : X ⊆ Y) :
    C(FamilySpace X, FamilySpace Y) :=
  SplitDoubleArrow.mapOfSubset (familySupport_mono hXY)

/-- Definitional formula for `familyQuotientMap`. -/
theorem familyQuotientMap_def {X Y : Set Cardinal.continuum.{0}.ord.ToType} (hXY : X ⊆ Y) :
    familyQuotientMap hXY = SplitDoubleArrow.mapOfSubset (familySupport_mono hXY) := rfl

/-- Pointwise evaluation of `familyQuotientMap`. -/
@[simp, grind =]
theorem familyQuotientMap_apply {X Y : Set Cardinal.continuum.{0}.ord.ToType} (hXY : X ⊆ Y)
    (p : FamilySpace X) :
    familyQuotientMap hXY p = SplitDoubleArrow.mapOfSubset (familySupport_mono hXY) p := rfl

/-- `familyQuotientMap hXY` is surjective whenever `X ⊆ Y`. -/
theorem familyQuotientMap_surjective {X Y : Set Cardinal.continuum.{0}.ord.ToType} (hXY : X ⊆ Y) :
    Function.Surjective (familyQuotientMap hXY) :=
  SplitDoubleArrow.mapOfSubset_surjective (familySupport_mono hXY)

/-- `familyQuotientMap hXY` is monotone whenever `X ⊆ Y`. -/
theorem familyQuotientMap_monotone {X Y : Set Cardinal.continuum.{0}.ord.ToType} (hXY : X ⊆ Y) :
    Monotone (familyQuotientMap hXY) :=
  SplitDoubleArrow.mapOfSubset_monotone (familySupport_mono hXY)

/-- `familyQuotientMap hXY` is a topological quotient map whenever `X ⊆ Y`. -/
theorem isQuotientMap_familyQuotientMap {X Y : Set Cardinal.continuum.{0}.ord.ToType}
    (hXY : X ⊆ Y) : Topology.IsQuotientMap (familyQuotientMap hXY) :=
  SplitDoubleArrow.isQuotientMap_mapOfSubset (familySupport_mono hXY)

/-- Functorial identity law `h_{X, X} = id` for `familyQuotientMap`. -/
@[simp, grind =]
theorem familyQuotientMap_id (X : Set Cardinal.continuum.{0}.ord.ToType) :
    familyQuotientMap (Subset.rfl : X ⊆ X) = ContinuousMap.id (FamilySpace X) :=
  SplitDoubleArrow.mapOfSubset_id

/-- Functorial composition law (commuting triangles `h_{X, Z} = h_{Y, Z} ∘ h_{X, Y}`) for
`familyQuotientMap`. -/
theorem familyQuotientMap_comp {X Y Z : Set Cardinal.continuum.{0}.ord.ToType}
    (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) :
    familyQuotientMap (hXY.trans hYZ) = (familyQuotientMap hYZ).comp (familyQuotientMap hXY) :=
  SplitDoubleArrow.mapOfSubset_comp (familySupport_mono hXY) (familySupport_mono hYZ)

/-! ### 3. Countable range of continuous maps $\mathbb{A}_X \to \mathbb{A}_Y$ -/

private lemma sdiff_endpoints_eq_self_of_subset_Ioo {S : Set unitInterval}
    (hS : S ⊆ Set.Ioo (0 : unitInterval) 1) : S \ {0, 1} = S := by
  ext x
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
  rintro (rfl | rfl)
  · exact (hS hx).1.ne rfl
  · exact (hS hx).2.ne rfl

private lemma Ioo_lower_eq_preimage_proj_Ioo {X : Set unitInterval}
    (hQ : ratIooUnitInterval ⊆ X) {r₁ r₂ : unitInterval}
    (hr₁ : r₁ ∈ ratIooUnitInterval) (hr₂ : r₂ ∈ ratIooUnitInterval) :
    Set.Ioo (SplitDoubleArrow.lower X hr₁.1) (SplitDoubleArrow.lower X hr₂.1) =
      SplitDoubleArrow.proj X ⁻¹' Set.Ioo r₁ r₂ := by
  ext z
  simp only [Set.mem_Ioo, Set.mem_preimage, SplitDoubleArrow.proj_apply,
    SplitDoubleArrow.lt_iff, SplitDoubleArrow.fst_lower, SplitDoubleArrow.snd_lower]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases h1 with hlt | ⟨heq, hlt⟩
      · exact hlt
      · have hz := SplitDoubleArrow.snd_eq_false_of_fst_mem
          (heq ▸ mem_diff_endpoints_of_mem_ratIooUnitInterval hQ hr₁)
        exact absurd (hz ▸ hlt) not_lt_bot
    · rcases h2 with hlt | ⟨-, hlt⟩
      · exact hlt
      · exact absurd hlt not_lt_bot
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl h1, Or.inl h2⟩

private lemma tendsto_embedOfSubset_of_dense {X A : Set unitInterval}
    (hAX : A ⊆ X \ {0, 1}) (hAd : Dense A) (p : SplitDoubleArrow X) :
    ∃ F : Filter A, F.NeBot ∧
      Tendsto (Subtype.val : A → unitInterval) F (𝓝 p.fst) ∧
      Tendsto (SplitDoubleArrow.embedOfSubset hAX) F (𝓝 p) := by
  let _ : OrderTopology unitInterval := orderTopology_of_ordConnected
  cases hs : p.snd
  · have hp0 : (0 : unitInterval) < p.fst :=
      unitInterval.pos_iff_ne_zero.mpr (SplitDoubleArrow.fst_ne_zero_of_snd_eq_false hs)
    refine ⟨comap (Subtype.val : A → unitInterval) (𝓝[Set.Iio p.fst] p.fst), ?_,
      tendsto_comap.mono_right nhdsWithin_le_nhds, ?_⟩
    · rw [comap_neBot_iff]
      intro S hS
      obtain ⟨U, hUo, hpU, hUS⟩ := mem_nhdsWithin.mp hS
      obtain ⟨l, hlp, hlU⟩ := exists_Ioc_subset_of_mem_nhds (hUo.mem_nhds hpU) ⟨0, hp0⟩
      obtain ⟨r, -, hrIoo⟩ := exists_mem_ratIooUnitInterval_Ioo hlp
      obtain ⟨a, haIoo, haA⟩ := hAd.inter_open_nonempty (Set.Ioo l p.fst) isOpen_Ioo ⟨r, hrIoo⟩
      exact ⟨⟨a, haA⟩, hUS ⟨hlU ⟨haIoo.1, haIoo.2.le⟩, haIoo.2⟩⟩
    · intro W hW
      obtain ⟨l, hlp, hlW⟩ :=
        exists_Ioc_subset_of_mem_nhds hW ⟨⊥, SplitDoubleArrow.lt_iff.mpr (Or.inl hp0)⟩
      have hlfst : l.fst < p.fst := by
        rcases SplitDoubleArrow.lt_iff.mp hlp with hlt | ⟨-, hlt⟩
        · exact hlt
        · exact absurd ((Bool.lt_iff.mp hlt).2.symm.trans hs) Bool.false_ne_true.symm
      refine mem_comap.mpr ⟨Set.Ioo l.fst p.fst,
        inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hlfst)) self_mem_nhdsWithin, fun a ha ↦ ?_⟩
      exact hlW ⟨SplitDoubleArrow.lt_iff.mpr (Or.inl ha.1),
        SplitDoubleArrow.le_iff.mpr (Or.inl ha.2)⟩
  · have hp1 : p.fst < (1 : unitInterval) :=
      unitInterval.lt_one_iff_ne_one.mpr (SplitDoubleArrow.fst_ne_one_of_snd_eq_true hs)
    refine ⟨comap (Subtype.val : A → unitInterval) (𝓝[Set.Ioi p.fst] p.fst), ?_,
      tendsto_comap.mono_right nhdsWithin_le_nhds, ?_⟩
    · rw [comap_neBot_iff]
      intro S hS
      obtain ⟨U, hUo, hpU, hUS⟩ := mem_nhdsWithin.mp hS
      obtain ⟨u, hpu, huU⟩ := exists_Ico_subset_of_mem_nhds (hUo.mem_nhds hpU) ⟨1, hp1⟩
      obtain ⟨r, -, hrIoo⟩ := exists_mem_ratIooUnitInterval_Ioo hpu
      obtain ⟨a, haIoo, haA⟩ := hAd.inter_open_nonempty (Set.Ioo p.fst u) isOpen_Ioo ⟨r, hrIoo⟩
      exact ⟨⟨a, haA⟩, hUS ⟨huU ⟨haIoo.1.le, haIoo.2⟩, haIoo.1⟩⟩
    · intro W hW
      obtain ⟨u, hpu, huW⟩ :=
        exists_Ico_subset_of_mem_nhds hW ⟨⊤, SplitDoubleArrow.lt_iff.mpr (Or.inl hp1)⟩
      have hufst : p.fst < u.fst := by
        rcases SplitDoubleArrow.lt_iff.mp hpu with hlt | ⟨-, hlt⟩
        · exact hlt
        · exact absurd ((Bool.lt_iff.mp hlt).1.symm.trans hs) Bool.false_ne_true
      refine mem_comap.mpr ⟨Set.Ioo p.fst u.fst,
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hufst)), fun a ha ↦ ?_⟩
      exact huW ⟨SplitDoubleArrow.le_iff.mpr (Or.inl ha.1),
        SplitDoubleArrow.lt_iff.mpr (Or.inl ha.2)⟩

private lemma countable_of_embed_fst_injOn
    {X Y A : Set unitInterval}
    (hY_Ioo : Y ⊆ Set.Ioo (0 : unitInterval) 1) (hQ : ratIooUnitInterval ⊆ X)
    (hAX : A ⊆ X \ {0, 1}) (s : C(SplitDoubleArrow X, SplitDoubleArrow Y))
    {T : Set unitInterval} (hTA : T ⊆ A)
    (φ : A → unitInterval)
    (hφ_inj : ∀ a₁ a₂ : A, a₁.1 ∈ T → a₂.1 ∈ T → φ a₁ = φ a₂ → a₁ = a₂)
    (b : Bool)
    (hφ_fst : ∀ a : A, a.1 ∈ T → (s (SplitDoubleArrow.embedOfSubset hAX a)).fst = φ a)
    (hφ_snd : ∀ a : A, a.1 ∈ T → (s (SplitDoubleArrow.embedOfSubset hAX a)).snd = b)
    (hφ_notMem : ∀ a : A, a.1 ∈ T → φ a ∉ Y)
    (hφ_ne0 : ∀ a : A, a.1 ∈ T → φ a ≠ 0)
    (hφ_ne1 : ∀ a : A, a.1 ∈ T → φ a ≠ 1) :
    T.Countable := by
  classical
  let ι := SplitDoubleArrow.embedOfSubset hAX
  have hex : ∀ a : {a : A // a.1 ∈ T},
      ∃ r₁ ∈ ratIooUnitInterval, ∃ r₂ ∈ ratIooUnitInterval,
        a.1.1 ∈ Set.Ioo r₁ r₂ ∧
        ∀ y : {y : A // y.1 ∈ T}, y.1.1 ∈ Set.Ioo r₁ r₂ →
          (b = false → φ y.1 ≤ φ a.1) ∧ (b = true → φ a.1 ≤ φ y.1) := by
    intro a
    let p := s (ι a.1)
    have hp_fst : p.fst = φ a.1 := hφ_fst a.1 a.2
    have hp_snd : p.snd = b := hφ_snd a.1 a.2
    have hp0 : p.fst ≠ 0 := hp_fst ▸ hφ_ne0 a.1 a.2
    have hp1 : p.fst ≠ 1 := hp_fst ▸ hφ_ne1 a.1 a.2
    have hpY : p.fst ∉ Y \ {0, 1} := by
      rw [sdiff_endpoints_eq_self_of_subset_Ioo hY_Ioo, hp_fst]
      exact hφ_notMem a.1 a.2
    have hU_ex : ∃ U : Set (SplitDoubleArrow Y), IsOpen U ∧ p ∈ U ∧
        ∀ q ∈ U, (b = false → q.fst ≤ φ a.1) ∧ (b = true → φ a.1 ≤ q.fst) := by
      cases hb : b
      · refine ⟨Set.Iic (SplitDoubleArrow.lower Y hp0),
          (SplitDoubleArrow.isClopen_Iic_lower hp0 hp1 hpY).isOpen,
          (SplitDoubleArrow.eq_lower_of_snd_eq_false (hp_snd.trans hb)).le,
          fun q hq ↦ ⟨fun _ ↦ ?_, fun ht ↦ absurd ht Bool.false_ne_true⟩⟩
        simpa only [SplitDoubleArrow.proj_apply, SplitDoubleArrow.fst_lower, hp_fst] using
          SplitDoubleArrow.proj_monotone Y hq
      · refine ⟨Set.Ici (SplitDoubleArrow.upper Y hp1 hpY),
          (SplitDoubleArrow.isClopen_Ici_upper hp0 hp1 hpY).isOpen,
          (SplitDoubleArrow.eq_upper_of_snd_eq_true (hp_snd.trans hb)).symm.le,
          fun q hq ↦ ⟨fun hf ↦ absurd hf Bool.false_ne_true.symm, fun _ ↦ ?_⟩⟩
        simpa only [SplitDoubleArrow.proj_apply, SplitDoubleArrow.fst_upper, hp_fst] using
          SplitDoubleArrow.proj_monotone Y hq
    obtain ⟨U, hUo, hpU, hU_bound⟩ := hU_ex
    have hnhds : s ⁻¹' U ∈ 𝓝 (ι a.1) :=
      s.continuous.continuousAt.preimage_mem_nhds (hUo.mem_nhds hpU)
    obtain ⟨r₁, hr₁Q, r₂, hr₂Q, haIoo, hsub⟩ :=
      SplitDoubleArrow.exists_ratIooUnitInterval_Ioo_subset_of_mem_nhds
        (p := ι a.1) (hAX a.1.2) hnhds
    rw [← Ioo_lower_eq_preimage_proj_Ioo hQ hr₁Q hr₂Q] at hsub
    refine ⟨r₁, hr₁Q, r₂, hr₂Q, haIoo, fun y hyIoo ↦ ?_⟩
    have hy_mem : ι y.1 ∈
        Set.Ioo (SplitDoubleArrow.lower X hr₁Q.1) (SplitDoubleArrow.lower X hr₂Q.1) := by
      rw [Ioo_lower_eq_preimage_proj_Ioo hQ hr₁Q hr₂Q]
      exact hyIoo
    have hres := hU_bound (s (ι y.1)) (hsub hy_mem)
    rw [hφ_fst y.1 y.2] at hres
    exact hres
  let r₁ := fun a : {a : A // a.1 ∈ T} ↦ (hex a).choose
  let r₂ := fun a : {a : A // a.1 ∈ T} ↦ (hex a).choose_spec.2.choose
  let q : {a : A // a.1 ∈ T} → ratIooUnitInterval × ratIooUnitInterval :=
    fun a ↦ (⟨r₁ a, (hex a).choose_spec.1⟩, ⟨r₂ a, (hex a).choose_spec.2.choose_spec.1⟩)
  have hq_inj : Function.Injective q := by
    intro a₁ a₂ heq
    have hr₁ : r₁ a₁ = r₁ a₂ :=
      congrArg (fun p : ratIooUnitInterval × ratIooUnitInterval ↦ p.1.1) heq
    have hr₂ : r₂ a₁ = r₂ a₂ :=
      congrArg (fun p : ratIooUnitInterval × ratIooUnitInterval ↦ p.2.1) heq
    have ha₁_Ioo : a₁.1.1 ∈ Set.Ioo (r₁ a₂) (r₂ a₂) := by
      rw [← hr₁, ← hr₂]
      exact (hex a₁).choose_spec.2.choose_spec.2.1
    have ha₂_Ioo : a₂.1.1 ∈ Set.Ioo (r₁ a₁) (r₂ a₁) := by
      rw [hr₁, hr₂]
      exact (hex a₂).choose_spec.2.choose_spec.2.1
    have h₁₂ := (hex a₁).choose_spec.2.choose_spec.2.2 a₂ ha₂_Ioo
    have h₂₁ := (hex a₂).choose_spec.2.choose_spec.2.2 a₁ ha₁_Ioo
    have hφ_eq : φ a₁.1 = φ a₂.1 := by
      cases hb : b
      · exact le_antisymm (h₂₁.1 hb) (h₁₂.1 hb)
      · exact le_antisymm (h₁₂.2 hb) (h₂₁.2 hb)
    exact Subtype.ext (hφ_inj a₁.1 a₂.1 a₁.2 a₂.2 hφ_eq)
  have : Countable ratIooUnitInterval := countable_ratIooUnitInterval.to_subtype
  have : Countable {a : A // a.1 ∈ T} := hq_inj.countable
  let toSub : T → {a : A // a.1 ∈ T} := fun x ↦ ⟨⟨x.1, hTA x.2⟩, x.2⟩
  have htoSub_inj : Function.Injective toSub :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : {a : A // a.1 ∈ T} ↦ z.1.1) h)
  exact Set.countable_coe_iff.mp htoSub_inj.countable

private lemma countable_bool_split {α : Type*} (S : Set α) (p : S → Bool)
    (h : ∀ b : Bool, {x : α | ∃ hx : x ∈ S, p ⟨x, hx⟩ = b}.Countable) : S.Countable := by
  have hunion : S = {x : α | ∃ hx : x ∈ S, p ⟨x, hx⟩ = false} ∪
      {x : α | ∃ hx : x ∈ S, p ⟨x, hx⟩ = true} := by
    ext x
    exact ⟨fun hx ↦ by
      cases hb : p ⟨x, hx⟩
      · exact Or.inl ⟨hx, hb⟩
      · exact Or.inr ⟨hx, hb⟩,
      fun hx ↦ hx.elim (fun ⟨hx, _⟩ ↦ hx) (fun ⟨hx, _⟩ ↦ hx)⟩
  exact hunion ▸ (h false).union (h true)

/-- **Countable-Range Theorem**: if $X, Y \subseteq (0, 1)$ satisfy
$\mathbb{Q} \cap (0, 1) \subseteq X$, $A_\alpha \subseteq X$, and
$Y \cap (A_\alpha \cup V) = \emptyset$, then every continuous map
`s : C(SplitDoubleArrow X, SplitDoubleArrow Y)` has countable range. -/
theorem countable_range_continuousMap_doubleArrow
    {X Y : Set unitInterval}
    (hX_Ioo : X ⊆ Set.Ioo (0 : unitInterval) 1)
    (hY_Ioo : Y ⊆ Set.Ioo (0 : unitInterval) 1)
    (hQ : ratIooUnitInterval ⊆ X)
    (α : Cardinal.continuum.{0}.ord.ToType)
    (hA : bernsteinFamilyA α ⊆ X)
    (hY_disj : Disjoint Y (bernsteinFamilyA α ∪ bernsteinFamilyV))
    (s : C(SplitDoubleArrow X, SplitDoubleArrow Y)) :
    (Set.range s).Countable := by
  classical
  let A := bernsteinFamilyA α
  have hAX : A ⊆ X \ {0, 1} := by
    rw [sdiff_endpoints_eq_self_of_subset_Ioo hX_Ioo]
    exact hA
  let ι := SplitDoubleArrow.embedOfSubset hAX
  let g : C(A, unitInterval) := (SplitDoubleArrow.proj Y).comp (s.comp ι)
  obtain ⟨f, hf_dom, hf_eq⟩ :=
    exists_cocountableIntervalMap_of_isBernsteinSet (isBernsteinSet_bernsteinFamilyA α) g
  have hs_fst : ∀ (p : SplitDoubleArrow X) (hp : p.fst ∈ f.dom),
      (s p).fst = f.apply p.fst hp := by
    intro p hp
    obtain ⟨F, hFne, hF_val, hF_emb⟩ :=
      tendsto_embedOfSubset_of_dense hAX (dense_bernsteinFamilyA α) p
    have hsF : Tendsto (fun a : A ↦ (s (ι a)).fst) F (𝓝 (s p).fst) :=
      ((SplitDoubleArrow.proj Y).continuous.comp s.continuous).continuousAt.tendsto.comp hF_emb
    have hF_dom : Tendsto (fun a : A ↦ (⟨a.1, hf_dom a.2⟩ : f.dom)) F (𝓝 ⟨p.fst, hp⟩) :=
      tendsto_subtype_rng.mpr hF_val
    have hfF : Tendsto (fun a : A ↦ f.apply a.1 (hf_dom a.2)) F (𝓝 (f.apply p.fst hp)) :=
      f.toContinuousMap.continuous.continuousAt.tendsto.comp hF_dom
    have heq_fun : (fun a : A ↦ (s (ι a)).fst) = fun a : A ↦ f.apply a.1 (hf_dom a.2) := by
      funext a
      exact (hf_eq a.1 a.2 (hf_dom a.2)).symm
    rw [heq_fun] at hsF
    exact tendsto_nhds_unique hsF hfF
  have hEA_cnt : (f.E ∩ A).Countable := by
    refine countable_bool_split (f.E ∩ A) (fun x ↦ (s (ι ⟨x.1, x.2.2⟩)).snd) fun b ↦ ?_
    refine countable_of_embed_fst_injOn hY_Ioo hQ hAX s
      (fun _ hx ↦ hx.1.2) Subtype.val (fun _ _ _ _ h ↦ Subtype.ext h) b ?_ ?_ ?_ ?_ ?_
    · intro a ha
      have hfx : f.apply a.1 (hf_dom a.2) = a.1 :=
        (f.mem_E_iff_of_mem_dom (hf_dom a.2)).mp ha.1.1
      exact (hs_fst (ι a) (hf_dom a.2)).trans hfx
    · intro a ha
      exact ha.2
    · intro a _ haY
      exact Set.disjoint_left.mp hY_disj haY (Or.inl a.2)
    · intro a _
      exact (bernsteinFamilyA_subset_Ioo α a.2).1.ne'
    · intro a _
      exact (bernsteinFamilyA_subset_Ioo α a.2).2.ne
  have hE_cnt : f.E.Countable :=
    countable_E_of_countable_inter (isBernsteinSet_bernsteinFamilyA α) hEA_cnt
  let CV : Set unitInterval :=
    {x : unitInterval | x ∈ f.chosenSection ∩ A ∧
      ∃ hx : x ∈ f.dom, f.apply x hx ∈ bernsteinFamilyV}
  have hCV_cnt : CV.Countable := by
    have hgaV : ∀ a : A, a.1 ∈ CV → g a ∈ bernsteinFamilyV := by
      intro a ha
      obtain ⟨_, hx_dom, hxV⟩ := ha
      rwa [← hf_eq a.1 a.2 hx_dom]
    refine countable_bool_split CV (fun x ↦ (s (ι ⟨x.1, x.2.1.2⟩)).snd) fun b ↦ ?_
    refine countable_of_embed_fst_injOn hY_Ioo hQ hAX s
      (fun _ hx ↦ hx.1.1.2) g ?_ b ?_ ?_ ?_ ?_ ?_
    · intro a₁ a₂ ha₁ ha₂ heq
      have h₁ : f.apply a₁.1 (hf_dom a₁.2) = g a₁ := hf_eq a₁.1 a₁.2 (hf_dom a₁.2)
      have h₂ : f.apply a₂.1 (hf_dom a₂.2) = g a₂ := hf_eq a₂.1 a₂.2 (hf_dom a₂.2)
      exact Subtype.ext <| f.eq_of_mem_chosenSection_of_apply_eq
        ha₁.1.1.1 ha₂.1.1.1 (hf_dom a₁.2) (hf_dom a₂.2) (h₁.trans (heq.trans h₂.symm))
    · intro a _
      rfl
    · intro a ha
      exact ha.2
    · intro a ha haY
      exact Set.disjoint_left.mp hY_disj haY (Or.inr (hgaV a ha.1))
    · intro a ha
      exact (bernsteinFamilyV_subset_Ioo (hgaV a ha.1)).1.ne'
    · intro a ha
      exact (bernsteinFamilyV_subset_Ioo (hgaV a ha.1)).2.ne
  have himgV_cnt :
      (f.image (f.chosenSection ∩ A) ∩ bernsteinFamilyV).Countable := by
    have hpre_cnt : (((↑) : f.dom → unitInterval) ⁻¹' CV).Countable :=
      hCV_cnt.preimage Subtype.val_injective
    refine (hpre_cnt.image f.toContinuousMap).mono ?_
    rintro y ⟨⟨x, hxCA, hxdom, hfx⟩, hyV⟩
    exact ⟨⟨x, hxdom⟩, ⟨hxCA, hxdom, hfx.symm ▸ hyV⟩, hfx⟩
  have himgS_cnt : f.imageS.Countable :=
    countable_imageS_of_countable_inter_bernsteinFamilyV α himgV_cnt
  have hrange_sub : Set.range s ⊆
      (SplitDoubleArrow.fst ⁻¹' (f.E ∪ f.imageS)) ∪
        s '' (SplitDoubleArrow.fst ⁻¹' f.domᶜ) := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : p.fst ∈ f.dom
    · refine Or.inl ?_
      rw [Set.mem_preimage, hs_fst p hp, ← f.image_dom_eq_E_union_imageS]
      exact ⟨p.fst, hp, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  have h1 : (SplitDoubleArrow.fst (X := Y) ⁻¹' (f.E ∪ f.imageS)).Countable :=
    SplitDoubleArrow.countable_preimage_fst (hE_cnt.union himgS_cnt)
  have h2 : (s '' (SplitDoubleArrow.fst (X := X) ⁻¹' f.domᶜ)).Countable :=
    (SplitDoubleArrow.countable_preimage_fst f.compl_countable).image s
  exact (h1.union h2).mono hrange_sub

/-! ### 4. Non-existence of continuous surjections $K_X \to K_Y$ -/

/-- If `¬ X ⊆ Y`, every continuous map `s : C(FamilySpace X, FamilySpace Y)` has countable
range. -/
theorem countable_range_continuousMap_familySpace
    {X Y : Set Cardinal.continuum.{0}.ord.ToType} (hXY : ¬ X ⊆ Y)
    (s : C(FamilySpace X, FamilySpace Y)) :
    (Set.range s).Countable := by
  obtain ⟨α, hαX, hαY⟩ := Set.not_subset.mp hXY
  exact countable_range_continuousMap_doubleArrow
    (familySupport_subset_Ioo X) (familySupport_subset_Ioo Y)
    (ratIooUnitInterval_subset_familySupport X) α
    (bernsteinFamilyA_subset_familySupport hαX)
    (disjoint_familySupport_bernsteinFamilyA_union_V hαY) s

/-- If `¬ X ⊆ Y`, there is no continuous surjection `FamilySpace X → FamilySpace Y`. -/
theorem not_exists_continuous_surjective_familySpace
    {X Y : Set Cardinal.continuum.{0}.ord.ToType} (hXY : ¬ X ⊆ Y) :
    ¬ ∃ s : C(FamilySpace X, FamilySpace Y), Function.Surjective s := by
  rintro ⟨s, hs⟩
  have huniv : (Set.univ : Set (FamilySpace Y)).Countable := by
    rw [← hs.range_eq]
    exact countable_range_continuousMap_familySpace hXY s
  exact SplitDoubleArrow.not_countable_univ (familySupport Y) huniv

/-- There exists a continuous surjection `FamilySpace X → FamilySpace Y` if and only if
`X ⊆ Y`. -/
theorem exists_continuous_surjective_familySpace_iff
    {X Y : Set Cardinal.continuum.{0}.ord.ToType} :
    (∃ s : C(FamilySpace X, FamilySpace Y), Function.Surjective s) ↔ X ⊆ Y :=
  ⟨fun hex ↦ by_contra fun hXY ↦ not_exists_continuous_surjective_familySpace hXY hex,
    fun hXY ↦ ⟨familyQuotientMap hXY, familyQuotientMap_surjective hXY⟩⟩

/-- Positive separation witness: for every `α`, there exists a continuous surjection
`FamilySpace ∅ → FamilySpace {α}`. -/
theorem exists_continuous_surjective_familySpace_empty_singleton
    (α : Cardinal.continuum.{0}.ord.ToType) :
    ∃ s : C(FamilySpace ∅, FamilySpace {α}), Function.Surjective s :=
  ⟨familyQuotientMap (Set.empty_subset {α}), familyQuotientMap_surjective (Set.empty_subset {α})⟩

/-- Negative separation witness: for every `α`, there is no continuous surjection
`FamilySpace {α} → FamilySpace ∅`. -/
theorem not_exists_continuous_surjective_familySpace_singleton_empty
    (α : Cardinal.continuum.{0}.ord.ToType) :
    ¬ ∃ s : C(FamilySpace {α}, FamilySpace ∅), Function.Surjective s :=
  not_exists_continuous_surjective_familySpace (fun h ↦ Set.notMem_empty α (h rfl))

/-- Combined separation witness: there exist `X Y : Set Cardinal.continuum.{0}.ord.ToType` such
that `FamilySpace X` admits a continuous surjection onto `FamilySpace Y` while `FamilySpace Y`
admits no continuous surjection onto `FamilySpace X`. -/
theorem exists_familySpace_surjection_separation :
    ∃ X Y : Set Cardinal.continuum.{0}.ord.ToType,
      (∃ s : C(FamilySpace X, FamilySpace Y), Function.Surjective s) ∧
      ¬ ∃ t : C(FamilySpace Y, FamilySpace X), Function.Surjective t := by
  have hne : Nonempty Cardinal.continuum.{0}.ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact Cardinal.continuum_ne_zero
  obtain ⟨α⟩ := hne
  exact ⟨∅, {α},
    exists_continuous_surjective_familySpace_empty_singleton α,
    not_exists_continuous_surjective_familySpace_singleton_empty α⟩

end Papers.arxiv_2303_08491
