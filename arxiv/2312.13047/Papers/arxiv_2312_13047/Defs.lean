module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.Connected.TopologicalArc
public import PaperLib.Topology.SelectionPrinciples.Covers
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.ConnectedComponents

/-!
# Shared Definitions for Kline--Moore Spaces and Cantorvals (`arXiv:2312.13047`)

This module defines the topological, metric, and order-theoretic concepts studied in
Wojciech Bielas, Mateusz Kula, and Szymon Plewik, *On compact subsets of the reals*
(`arXiv:2312.13047v1`), together with their definitional APIs and basic structural lemmas
(all inside `Papers.«arxiv-2312.13047»`):

- **Kline--Moore arc-component condition $(\star)$ and modified thickenings (Sections 1--2)**:
  `HasArcOpenComponents`, `bStar`, `clopenBallFamily`, `IsBaseForComponents`, `IsSetPartition`,
  and `IsClopenCore`.
- **Gaps, intervals, Cantorvals, and `L`/`R`-Cantorvals (Section 3)**:
  `IsGapOf`, `IsIntervalOf`, `gapsOf`, `intervalsOf`, `IsCantorval`, `cantorGapStage`,
  `modelCantorval`, `IsLCantorval`, `IsRCantorval`, and `IsSpecialLCantorval`.
- **Free endpoints, orientations, inappropriate gaps, and `ε`-corrections (Section 3)**:
  `IsFreeEndpoint`, `IsLeftOriented`, `IsInappropriateGap`, `IsSegmentLike`, and
  `IsGapCorrection`.
- **Component space `(C_X, T_X)` and free-endpoint-free locus `Z_X` (Section 4)**:
  `ComponentSpace`, `clopenBasicSet`, `componentSpaceHomeomorph`, and `noFreeEndpointComponents`.

## Main declarations

- `HasArcOpenComponents`: condition $(\star)$ on a topological space $X$.
- `bStar`, `clopenBallFamily`, `IsBaseForComponents`, `IsClopenCore`: modified
  $\varepsilon$-neighborhoods $B^*(Y, \varepsilon)$, clopen families $\mathcal{B}_n$, component
  bases, and clopen cores.
- `IsGapOf`, `IsIntervalOf`, `gapsOf`, `intervalsOf`: $Y$-gaps ($\mathcal{A}_Y$) and
  $Y$-intervals ($\mathcal{B}_Y$).
- `IsCantorval`, `cantorGapStage`, `modelCantorval`, `IsLCantorval`, `IsRCantorval`,
  `IsSpecialLCantorval`: symmetric Cantorvals, the model Cantorval, and `L`/`R`/special
  `L`-Cantorvals.
- `IsFreeEndpoint`, `IsLeftOriented`, `IsInappropriateGap`, `IsSegmentLike`,
  `IsGapCorrection`: free endpoints, left-orientation, inappropriate gaps, segment-like clopen
  sets, and gap corrections.
- `ComponentSpace`, `clopenBasicSet`, `componentSpaceHomeomorph`, `noFreeEndpointComponents`:
  component space $(\mathcal{C}_X, \mathcal{T}_X)$ and invariant subspace $\mathcal{Z}_X$.

## Source correspondence

- `main.tex` (`arXiv:2312.13047v1`):
  - Section 1, lines 103--123: `HasArcOpenComponents`, `bStar`, `IsGapOf`, `IsIntervalOf`.
  - Section 2, lines 147--151, 185, 233--235: `clopenBallFamily`, `IsBaseForComponents`,
    `IsSetPartition`, `IsClopenCore`.
  - Section 3, lines 301--334, 380--383, 420: `IsCantorval`, `cantorGapStage`, `modelCantorval`,
    `IsLCantorval`, `IsRCantorval`, `IsFreeEndpoint`, `IsLeftOriented`, `IsInappropriateGap`,
    `IsSegmentLike`, `IsGapCorrection`, `gapsOf`, `intervalsOf`, `IsSpecialLCantorval`.
  - Section 4, lines 472--479: `ComponentSpace`, `clopenBasicSet`, `componentSpaceHomeomorph`,
    `noFreeEndpointComponents`.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Condition $(\star)$, $B^*(Y, \varepsilon)$, $\mathcal{B}_n$, and clopen cores -/

section KlineMooreDefs

variable {X : Type*}

/-- A topological space $X$ satisfies the Kline--Moore condition $(\star)$ if every nontrivial
connected component $S$ of $X$ is a topological arc between its two endpoints $a, b$ whose open
arc interior $S \setminus \{a, b\}$ is open in $X$. -/
def HasArcOpenComponents (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, (connectedComponent x).Nontrivial →
    IsArcSubset (connectedComponent x) ∧ IsOpen (arcOpenInterior (connectedComponent x))

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».HasArcOpenComponents`. -/
lemma hasArcOpenComponents_def (X : Type*) [TopologicalSpace X] :
    HasArcOpenComponents X =
      (∀ x : X, (connectedComponent x).Nontrivial →
        IsArcSubset (connectedComponent x) ∧ IsOpen (arcOpenInterior (connectedComponent x))) :=
  rfl

/-- Characterization of `Papers.«arxiv-2312.13047».HasArcOpenComponents`. -/
@[simp, grind =]
lemma hasArcOpenComponents_iff [TopologicalSpace X] :
    HasArcOpenComponents X ↔
      ∀ x : X, (connectedComponent x).Nontrivial →
        IsArcSubset (connectedComponent x) ∧ IsOpen (arcOpenInterior (connectedComponent x)) :=
  Iff.rfl

/-- Equivalent formulation of `HasArcOpenComponents` quantifying over connected components via
`IsArcBetween S a b` and openness of $S \setminus \{a, b\}$. -/
theorem hasArcOpenComponents_iff_exists_isArcBetween [TopologicalSpace X] :
    HasArcOpenComponents X ↔
      ∀ x : X, (connectedComponent x).Nontrivial →
        ∃ a b : X, IsArcBetween (connectedComponent x) a b ∧
          IsOpen (connectedComponent x \ {a, b}) := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨harc, hopen⟩ := h x hx
    obtain ⟨a, b, -, hab, hend⟩ := harc.exists_isArcBetween
    exact ⟨a, b, hab, by rwa [arcOpenInterior_def, hend] at hopen⟩
  · obtain ⟨a, b, hab, hopen⟩ := h x hx
    exact ⟨hab.isArcSubset, by rwa [arcOpenInterior_def, hab.subEndPoints_eq]⟩

/-- Transport of `HasArcOpenComponents` along a homeomorphism. -/
theorem HasArcOpenComponents.of_homeomorph {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : HasArcOpenComponents X) (e : X ≃ₜ Y) : HasArcOpenComponents Y := by
  rw [hasArcOpenComponents_iff_exists_isArcBetween] at hX ⊢
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  have hcomp : connectedComponent (e x) = e '' connectedComponent x :=
    (e.image_connectedComponent x).symm
  have hx_nt : (connectedComponent x).Nontrivial := by
    rw [hcomp] at hy
    obtain ⟨u, ⟨p, hp, rfl⟩, v, ⟨q, hq, rfl⟩, huv⟩ := hy
    exact ⟨p, hp, q, hq, fun hpq ↦ huv (congrArg e hpq)⟩
  obtain ⟨a, b, hab, hopen⟩ := hX x hx_nt
  refine ⟨e a, e b, hcomp ▸ hab.image_of_isEmbedding e.isEmbedding, ?_⟩
  have hdiff : connectedComponent (e x) \ {e a, e b} = e '' (connectedComponent x \ {a, b}) := by
    rw [hcomp, ← image_pair, ← image_sdiff e.injective]
  rw [hdiff]
  exact e.isOpenMap _ hopen

/-- Homeomorphisms preserve and reflect `HasArcOpenComponents`. -/
theorem homeomorph_hasArcOpenComponents_iff {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : HasArcOpenComponents X ↔ HasArcOpenComponents Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

/-- Every compact subset $K \subseteq \mathbb{R}$ (viewed as a subspace `↥K`) satisfies the
Kline--Moore arc-component condition $(\star)$. -/
theorem hasArcOpenComponents_of_isCompact_real {K : Set ℝ} (hK : IsCompact K) :
    HasArcOpenComponents ↥K := by
  rw [hasArcOpenComponents_iff_exists_isArcBetween]
  intro x hx
  let S : Set ℝ := Subtype.val '' connectedComponent x
  have hS_eq : S = connectedComponentIn K x.1 := (connectedComponentIn_eq_image x.2).symm
  have hS_sub : S ⊆ K := hS_eq ▸ connectedComponentIn_subset K x.1
  have hS_closed : IsClosed S := hS_eq ▸ hK.isClosed.connectedComponentIn
  have hS_comp : IsCompact S := hK.of_isClosed_subset hS_closed hS_sub
  have hS_conn : IsConnected S :=
    isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  have haS : sInf S ∈ S := hS_comp.sInf_mem hS_conn.nonempty
  have hbS : sSup S ∈ S := hS_comp.sSup_mem hS_conn.nonempty
  set a : ℝ := sInf S
  set b : ℝ := sSup S
  have hS_Icc : S = Icc a b := by
    refine Subset.antisymm (fun z hz ↦ ⟨?_, ?_⟩) (fun z hz ↦ ?_)
    · exact csInf_le hS_comp.bddBelow hz
    · exact le_csSup hS_comp.bddAbove hz
    · exact hS_conn.isPreconnected.ordConnected.out haS hbS hz
  have hab : a < b := by
    obtain ⟨u, hu, v, hv, huv⟩ := hx
    have huS : u.1 ∈ Icc a b := hS_Icc ▸ mem_image_of_mem Subtype.val hu
    have hvS : v.1 ∈ Icc a b := hS_Icc ▸ mem_image_of_mem Subtype.val hv
    exact lt_of_le_of_ne (huS.1.trans huS.2) fun heq ↦
      huv (Subtype.ext (le_antisymm (huS.2.trans (heq ▸ hvS.1)) (hvS.2.trans (heq ▸ huS.1))))
  have haK : a ∈ K := hS_sub haS
  have hbK : b ∈ K := hS_sub hbS
  have hcomp_Icc : connectedComponent x = Icc (⟨a, haK⟩ : ↥K) ⟨b, hbK⟩ := by
    ext z
    have hz_iff : z ∈ connectedComponent x ↔ z.1 ∈ S :=
      ⟨mem_image_of_mem Subtype.val, fun ⟨w, hw, hwz⟩ ↦ Subtype.ext hwz ▸ hw⟩
    rw [hz_iff, hS_Icc]
    rfl
  let f : unitInterval → ↥K := fun t ↦
    ⟨((iccHomeomorphUnitInterval hab).symm t : ℝ),
      hS_sub (hS_Icc.symm ▸ ((iccHomeomorphUnitInterval hab).symm t).2)⟩
  have hf_emb : Topology.IsEmbedding f := by
    have hcont : Continuous f := Continuous.subtype_mk
      (continuous_subtype_val.comp (iccHomeomorphUnitInterval hab).symm.continuous) _
    have hinj : Injective f := fun s t hst ↦
      (iccHomeomorphUnitInterval hab).symm.injective
        (Subtype.ext (congrArg (Subtype.val : ↥K → ℝ) hst))
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  have hf_rng : range f = connectedComponent x := by
    rw [hcomp_Icc]
    ext z
    simp only [f, mem_range, mem_Icc]
    refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ ⟨((iccHomeomorphUnitInterval hab).symm t).2.1,
      ((iccHomeomorphUnitInterval hab).symm t).2.2⟩, fun ⟨hza, hzb⟩ ↦ ?_⟩
    exact ⟨iccHomeomorphUnitInterval hab ⟨z.1, hza, hzb⟩, by ext; simp⟩
  refine ⟨⟨a, haK⟩, ⟨b, hbK⟩, ⟨f, hf_emb, hf_rng, by ext; simp [f], by ext; simp [f]⟩, ?_⟩
  have hdiff : connectedComponent x \ {⟨a, haK⟩, ⟨b, hbK⟩} = Subtype.val ⁻¹' Ioo a b := by
    rw [hcomp_Icc]
    ext z
    simp only [Set.mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff,
      mem_preimage, mem_Ioo, not_or]
    exact ⟨fun ⟨⟨h1, h2⟩, hne1, hne2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne1), lt_of_le_of_ne h2 hne2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2.le⟩, h1.ne', h2.ne⟩⟩
  rw [hdiff]
  exact isOpen_Ioo.preimage continuous_subtype_val

/-- The modified $\varepsilon$-neighborhood $B^*(Y, \varepsilon) = \mathrm{int}_X Y \cup
B(Y \setminus \mathrm{int}_X Y, \varepsilon)$ in a metric space $X$. -/
def bStar [PseudoMetricSpace X] (Y : Set X) (ε : ℝ) : Set X :=
  interior Y ∪ Metric.thickening ε (Y \ interior Y)

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».bStar`. -/
lemma bStar_def [PseudoMetricSpace X] (Y : Set X) (ε : ℝ) :
    bStar Y ε = interior Y ∪ Metric.thickening ε (Y \ interior Y) := rfl

/-- Pointwise membership characterization of `Papers.«arxiv-2312.13047».bStar`. -/
@[simp, grind =]
lemma mem_bStar_iff [PseudoMetricSpace X] {Y : Set X} {ε : ℝ} {x : X} :
    x ∈ bStar Y ε ↔ x ∈ interior Y ∨ x ∈ Metric.thickening ε (Y \ interior Y) := Iff.rfl

/-- Every modified neighborhood $B^*(Y, \varepsilon)$ is open. -/
lemma isOpen_bStar [PseudoMetricSpace X] (Y : Set X) (ε : ℝ) : IsOpen (bStar Y ε) :=
  isOpen_interior.union Metric.isOpen_thickening

/-- For $\varepsilon > 0$, $Y \subseteq B^*(Y, \varepsilon)$. -/
lemma subset_bStar [PseudoMetricSpace X] {Y : Set X} {ε : ℝ} (hε : 0 < ε) :
    Y ⊆ bStar Y ε := fun x hx ↦ by
  by_cases hxi : x ∈ interior Y
  · exact Or.inl hxi
  · exact Or.inr (Metric.self_subset_thickening hε _ ⟨hx, hxi⟩)

/-- For $\varepsilon > 0$, $B^*(Y, \varepsilon) \subseteq B(Y, \varepsilon)$. -/
lemma bStar_subset_thickening [PseudoMetricSpace X] {Y : Set X} {ε : ℝ} (hε : 0 < ε) :
    bStar Y ε ⊆ Metric.thickening ε Y :=
  union_subset (interior_subset.trans (Metric.self_subset_thickening hε Y))
    (Metric.thickening_subset_of_subset ε sdiff_subset)

/-- Monotonicity of `bStar` in the radius parameter $\varepsilon$. -/
lemma bStar_mono [PseudoMetricSpace X] (Y : Set X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    bStar Y ε₁ ⊆ bStar Y ε₂ :=
  union_subset_union_right _ (Metric.thickening_mono hε _)

/-- The clopen ball family $\mathcal{B}_n(X)$ consisting of all clopen subsets $V \subseteq X$
such that $S \subseteq V \subseteq B^*(S, 1 / n)$ for some connected component $S$ of $X$. -/
def clopenBallFamily (X : Type*) [PseudoMetricSpace X] (n : ℕ) : Set (Set X) :=
  {V : Set X | IsClopen V ∧
    ∃ x : X, connectedComponent x ⊆ V ∧ V ⊆ bStar (connectedComponent x) (1 / (n : ℝ))}

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».clopenBallFamily`. -/
lemma clopenBallFamily_def (X : Type*) [PseudoMetricSpace X] (n : ℕ) :
    clopenBallFamily X n =
      {V : Set X | IsClopen V ∧
        ∃ x : X, connectedComponent x ⊆ V ∧ V ⊆ bStar (connectedComponent x) (1 / (n : ℝ))} :=
  rfl

/-- Membership characterization of `Papers.«arxiv-2312.13047».clopenBallFamily`. -/
@[simp, grind =]
lemma mem_clopenBallFamily_iff [PseudoMetricSpace X] {n : ℕ} {V : Set X} :
    V ∈ clopenBallFamily X n ↔
      IsClopen V ∧
        ∃ x : X, connectedComponent x ⊆ V ∧ V ⊆ bStar (connectedComponent x) (1 / (n : ℝ)) :=
  Iff.rfl

/-- A family $\mathcal{B}$ of clopen subsets of $X$ is a *base for components* if every element of
$\mathcal{B}$ is clopen and every connected component of $X$ is the intersection of a subfamily
contained in $\mathcal{B}$. -/
def IsBaseForComponents [TopologicalSpace X] (B : Set (Set X)) : Prop :=
  (∀ V ∈ B, IsClopen V) ∧
    ∀ x : X, ∃ F ⊆ B, connectedComponent x = ⋂₀ F

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsBaseForComponents`. -/
lemma isBaseForComponents_def [TopologicalSpace X] (B : Set (Set X)) :
    IsBaseForComponents B =
      ((∀ V ∈ B, IsClopen V) ∧ ∀ x : X, ∃ F ⊆ B, connectedComponent x = ⋂₀ F) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsBaseForComponents`. -/
@[simp, grind =]
lemma isBaseForComponents_iff [TopologicalSpace X] {B : Set (Set X)} :
    IsBaseForComponents B ↔
      (∀ V ∈ B, IsClopen V) ∧ ∀ x : X, ∃ F ⊆ B, connectedComponent x = ⋂₀ F := Iff.rfl

/-- A family $\mathcal{P}$ of subsets of $X$ is a *set partition* of $Y \subseteq X$ if
$\bigcup \mathcal{P} = Y$ and $\mathcal{P}$ consists of nonempty pairwise disjoint sets. -/
def IsSetPartition (P : Set (Set X)) (Y : Set X) : Prop :=
  ⋃₀ P = Y ∧ (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsSetPartition`. -/
lemma isSetPartition_def (P : Set (Set X)) (Y : Set X) :
    IsSetPartition P Y = (⋃₀ P = Y ∧ (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsSetPartition`. -/
@[simp, grind =]
lemma isSetPartition_iff {P : Set (Set X)} {Y : Set X} :
    IsSetPartition P Y ↔ ⋃₀ P = Y ∧ (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id := Iff.rfl

/-- A family $\mathcal{P}$ of subsets of $X$ partitions `Set.univ` in the sense of `IsSetPartition`
if and only if it is a partition of $X$ in the sense of `Setoid.IsPartition`. -/
theorem isSetPartition_univ_iff {P : Set (Set X)} :
    IsSetPartition P Set.univ ↔ Setoid.IsPartition P :=
  ⟨fun ⟨huniv, hne, hdisj⟩ ↦ hdisj.isPartition_of_exists_of_ne_empty
      (fun x ↦ mem_sUnion.mp (huniv.symm ▸ mem_univ x))
      (fun hemp ↦ not_nonempty_empty (hne ∅ hemp)),
    fun h ↦ ⟨h.sUnion_eq_univ, fun _ hA ↦ Setoid.nonempty_of_mem_partition h hA,
      h.pairwiseDisjoint⟩⟩

/-- An arc $S \subseteq W$ is a *core* of a clopen subset $W \subseteq X$ if $S$ is a nontrivial
connected component of $X$, $S$ is an arc between endpoints $a, b$ with $S \setminus \{a, b\}$
open in $X$, and $S \subseteq W \subseteq B^*(S, \frac{1}{2} d(a, b))$. -/
def IsClopenCore [PseudoMetricSpace X] (W S : Set X) : Prop :=
  IsClopen W ∧ (∃ x : X, S = connectedComponent x) ∧
    ∃ a b : X, IsArcBetween S a b ∧ IsOpen (S \ {a, b}) ∧
      S ⊆ W ∧ W ⊆ bStar S (dist a b / 2)

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsClopenCore`. -/
lemma isClopenCore_def [PseudoMetricSpace X] (W S : Set X) :
    IsClopenCore W S =
      (IsClopen W ∧ (∃ x : X, S = connectedComponent x) ∧
        ∃ a b : X, IsArcBetween S a b ∧ IsOpen (S \ {a, b}) ∧
          S ⊆ W ∧ W ⊆ bStar S (dist a b / 2)) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsClopenCore`. -/
@[simp, grind =]
lemma isClopenCore_iff [PseudoMetricSpace X] {W S : Set X} :
    IsClopenCore W S ↔
      IsClopen W ∧ (∃ x : X, S = connectedComponent x) ∧
        ∃ a b : X, IsArcBetween S a b ∧ IsOpen (S \ {a, b}) ∧
          S ⊆ W ∧ W ⊆ bStar S (dist a b / 2) := Iff.rfl

end KlineMooreDefs

/-! ### Gaps, intervals, Cantorvals, `L`/`R`-Cantorvals, and special `L`-Cantorvals -/

section CantorvalDefs

/-- A subset $G \subseteq \mathbb{R}$ is a *$Y$-gap* if $G$ is a connected component of
$\mathbb{R} \setminus Y$ (`∃ x ∉ Y, G = connectedComponentIn Yᶜ x`). -/
def IsGapOf (Y G : Set ℝ) : Prop :=
  ∃ x ∈ Yᶜ, G = connectedComponentIn Yᶜ x

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsGapOf`. -/
lemma isGapOf_def (Y G : Set ℝ) :
    IsGapOf Y G = (∃ x ∈ Yᶜ, G = connectedComponentIn Yᶜ x) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsGapOf`. -/
@[simp, grind =]
lemma isGapOf_iff {Y G : Set ℝ} :
    IsGapOf Y G ↔ ∃ x ∈ Yᶜ, G = connectedComponentIn Yᶜ x := Iff.rfl

/-- A subset $I \subseteq \mathbb{R}$ is a *$Y$-interval* if $I$ is a nontrivial connected
component of $Y$ (`(∃ x ∈ Y, I = connectedComponentIn Y x) ∧ I.Nontrivial`). -/
def IsIntervalOf (Y I : Set ℝ) : Prop :=
  (∃ x ∈ Y, I = connectedComponentIn Y x) ∧ I.Nontrivial

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsIntervalOf`. -/
lemma isIntervalOf_def (Y I : Set ℝ) :
    IsIntervalOf Y I = ((∃ x ∈ Y, I = connectedComponentIn Y x) ∧ I.Nontrivial) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsIntervalOf`. -/
@[simp, grind =]
lemma isIntervalOf_iff {Y I : Set ℝ} :
    IsIntervalOf Y I ↔ (∃ x ∈ Y, I = connectedComponentIn Y x) ∧ I.Nontrivial := Iff.rfl

/-- The family $\mathcal{A}_X$ of all $X$-gaps. -/
def gapsOf (X : Set ℝ) : Set (Set ℝ) :=
  {G : Set ℝ | IsGapOf X G}

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».gapsOf`. -/
lemma gapsOf_def (X : Set ℝ) : gapsOf X = {G : Set ℝ | IsGapOf X G} := rfl

/-- Membership in `gapsOf X` is equivalent to `IsGapOf X`. -/
@[simp, grind =]
lemma mem_gapsOf_iff {X G : Set ℝ} : G ∈ gapsOf X ↔ IsGapOf X G := Iff.rfl

/-- The family $\mathcal{B}_X$ of all $X$-intervals. -/
def intervalsOf (X : Set ℝ) : Set (Set ℝ) :=
  {I : Set ℝ | IsIntervalOf X I}

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».intervalsOf`. -/
lemma intervalsOf_def (X : Set ℝ) : intervalsOf X = {I : Set ℝ | IsIntervalOf X I} := rfl

/-- Membership in `intervalsOf X` is equivalent to `IsIntervalOf X`. -/
@[simp, grind =]
lemma mem_intervalsOf_iff {X I : Set ℝ} : I ∈ intervalsOf X ↔ IsIntervalOf X I := Iff.rfl

/-- The set of points belonging to trivial (singleton) connected components of $K \subseteq
\mathbb{R}$. -/
def trivialComponentPoints (K : Set ℝ) : Set ℝ :=
  {x ∈ K | connectedComponentIn K x = {x}}

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».trivialComponentPoints`. -/
lemma trivialComponentPoints_def (K : Set ℝ) :
    trivialComponentPoints K = {x ∈ K | connectedComponentIn K x = {x}} := rfl

/-- Membership characterization of `Papers.«arxiv-2312.13047».trivialComponentPoints`. -/
@[simp, grind =]
lemma mem_trivialComponentPoints_iff {K : Set ℝ} {x : ℝ} :
    x ∈ trivialComponentPoints K ↔ x ∈ K ∧ connectedComponentIn K x = {x} := Iff.rfl

/-- A subset $K \subseteq \mathbb{R}$ is a *Cantorval* (symmetric / M-Cantorval) if $K$ is
nonempty, compact, equal to the closure of its interior in $\mathbb{R}$, and every endpoint of
every nontrivial connected component of $K$ is an accumulation point of the trivial components of
$K$. -/
def IsCantorval (K : Set ℝ) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ closure (interior K) = K ∧
    ∀ I ∈ intervalsOf K, ∀ e ∈ frontier I, AccPt e (𝓟 (trivialComponentPoints K))

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsCantorval`. -/
lemma isCantorval_def (K : Set ℝ) :
    IsCantorval K =
      (K.Nonempty ∧ IsCompact K ∧ closure (interior K) = K ∧
        ∀ I ∈ intervalsOf K, ∀ e ∈ frontier I, AccPt e (𝓟 (trivialComponentPoints K))) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsCantorval`. -/
@[simp, grind =]
lemma isCantorval_iff {K : Set ℝ} :
    IsCantorval K ↔
      K.Nonempty ∧ IsCompact K ∧ closure (interior K) = K ∧
        ∀ I ∈ intervalsOf K, ∀ e ∈ frontier I, AccPt e (𝓟 (trivialComponentPoints K)) := Iff.rfl

/-- Stage-$n$ open intervals $G_n$ removed in the ternary Cantor construction ($G_0 = \emptyset$,
$G_1 = (1/3, 2/3)$, $G_{n+2} = \frac{1}{3} G_{n+1} \cup (\frac{1}{3} G_{n+1} + \frac{2}{3})$). -/
noncomputable def cantorGapStage : ℕ → Set ℝ
  | 0 => ∅
  | 1 => Ioo (1 / 3 : ℝ) (2 / 3)
  | n + 2 =>
      (fun x : ℝ ↦ x / 3) '' cantorGapStage (n + 1) ∪
        (fun x : ℝ ↦ (2 + x) / 3) '' cantorGapStage (n + 1)

/-- Stage $0$ of `cantorGapStage` is empty. -/
@[simp, grind =]
lemma cantorGapStage_zero : cantorGapStage 0 = ∅ := rfl

/-- Stage $1$ of `cantorGapStage` is $(1/3, 2/3)$. -/
@[simp, grind =]
lemma cantorGapStage_one : cantorGapStage 1 = Ioo (1 / 3 : ℝ) (2 / 3) := rfl

/-- Recursive step for `cantorGapStage (n + 2)`. -/
@[simp, grind =]
lemma cantorGapStage_add_two (n : ℕ) :
    cantorGapStage (n + 2) =
      (fun x : ℝ ↦ x / 3) '' cantorGapStage (n + 1) ∪
        (fun x : ℝ ↦ (2 + x) / 3) '' cantorGapStage (n + 1) := rfl

/-- The *model Cantorval* $C = [0, 1] \setminus \bigcup_{k \ge 1} G_{2k}$, obtained from $[0, 1]$
by removing the even-stage open middle-third families $G_{2k}$ ($k \ge 1$; note $G_0 = \emptyset$,
so $\bigcup_{k \in \mathbb{N}} G_{2k} = \bigcup_{k \ge 1} G_{2k}$). -/
noncomputable def modelCantorval : Set ℝ :=
  Icc 0 1 \ ⋃ k : ℕ, cantorGapStage (2 * k)

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».modelCantorval`. -/
lemma modelCantorval_def :
    modelCantorval = Icc 0 1 \ ⋃ k : ℕ, cantorGapStage (2 * k) := rfl

/-- Membership characterization of `Papers.«arxiv-2312.13047».modelCantorval`. -/
@[simp, grind =]
lemma mem_modelCantorval_iff {x : ℝ} :
    x ∈ modelCantorval ↔ x ∈ Icc (0 : ℝ) 1 ∧ ∀ k : ℕ, x ∉ cantorGapStage (2 * k) := by
  simp [modelCantorval]

/-- A bounded $X$-gap $G = (a, b)$ (or right-bounded gap $(-\infty, b)$) has an $X$-interval
adjacent on its right when `sSup G` is the left endpoint `sInf I` of an $X$-interval $I$; and a
left-bounded gap $(a, b)$ (or $(a, +\infty)$) is accumulated on the left by infinitely many
$X$-intervals and $X$-gaps when every $(a - \delta, a)$ ($\delta > 0$) contains an $X$-interval
and an $X$-gap. For a nonempty compact $X \subseteq \mathbb{R}$, the bounded $X$-gaps are open
intervals $(a, b)$ with $a, b \in X$, the unique left-unbounded gap is $(-\infty, \min X)$, and the
unique right-unbounded gap is $(\max X, +\infty)$:
- $(-\infty, \min X)$ has right endpoint $\min X$ (requiring an $X$-interval adjacent on the right,
  so $\min X$ is the left endpoint of an $X$-interval) and no finite left endpoint;
- $(\max X, +\infty)$ has left endpoint $\max X$ (requiring accumulation on the left by infinitely
  many $X$-intervals and $X$-gaps) and no finite right endpoint;
- every bounded gap $(a, b)$ has both $b$ adjacent to an $X$-interval on its right and $a$
  accumulated on the left by infinitely many $X$-intervals and $X$-gaps. -/
def IsLCantorval (X : Set ℝ) : Prop :=
  X.Nonempty ∧ IsCompact X ∧
    (∀ G ∈ gapsOf X, BddAbove G → ∃ I ∈ intervalsOf X, sSup G ∈ I) ∧
    (∀ G ∈ gapsOf X, BddBelow G →
      ∀ δ > 0, (∃ I ∈ intervalsOf X, I ⊆ Ioo (sInf G - δ) (sInf G)) ∧
        (∃ H ∈ gapsOf X, H ⊆ Ioo (sInf G - δ) (sInf G)))

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsLCantorval`. -/
lemma isLCantorval_def (X : Set ℝ) :
    IsLCantorval X =
      (X.Nonempty ∧ IsCompact X ∧
        (∀ G ∈ gapsOf X, BddAbove G → ∃ I ∈ intervalsOf X, sSup G ∈ I) ∧
        (∀ G ∈ gapsOf X, BddBelow G →
          ∀ δ > 0, (∃ I ∈ intervalsOf X, I ⊆ Ioo (sInf G - δ) (sInf G)) ∧
            (∃ H ∈ gapsOf X, H ⊆ Ioo (sInf G - δ) (sInf G)))) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsLCantorval`. -/
@[simp, grind =]
lemma isLCantorval_iff {X : Set ℝ} :
    IsLCantorval X ↔
      X.Nonempty ∧ IsCompact X ∧
        (∀ G ∈ gapsOf X, BddAbove G → ∃ I ∈ intervalsOf X, sSup G ∈ I) ∧
        (∀ G ∈ gapsOf X, BddBelow G →
          ∀ δ > 0, (∃ I ∈ intervalsOf X, I ⊆ Ioo (sInf G - δ) (sInf G)) ∧
            (∃ H ∈ gapsOf X, H ⊆ Ioo (sInf G - δ) (sInf G))) := Iff.rfl

/-- Mirror notion: a subset $X \subseteq \mathbb{R}$ is an *$R$-Cantorval* if $X$ is nonempty,
compact, every left-bounded $X$-gap has an $X$-interval adjacent on its left, and every
right-bounded $X$-gap is accumulated on the right by infinitely many $X$-intervals and $X$-gaps. -/
def IsRCantorval (X : Set ℝ) : Prop :=
  X.Nonempty ∧ IsCompact X ∧
    (∀ G ∈ gapsOf X, BddBelow G → ∃ I ∈ intervalsOf X, sInf G ∈ I) ∧
    (∀ G ∈ gapsOf X, BddAbove G →
      ∀ δ > 0, (∃ I ∈ intervalsOf X, I ⊆ Ioo (sSup G) (sSup G + δ)) ∧
        (∃ H ∈ gapsOf X, H ⊆ Ioo (sSup G) (sSup G + δ)))

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsRCantorval`. -/
lemma isRCantorval_def (X : Set ℝ) :
    IsRCantorval X =
      (X.Nonempty ∧ IsCompact X ∧
        (∀ G ∈ gapsOf X, BddBelow G → ∃ I ∈ intervalsOf X, sInf G ∈ I) ∧
        (∀ G ∈ gapsOf X, BddAbove G →
          ∀ δ > 0, (∃ I ∈ intervalsOf X, I ⊆ Ioo (sSup G) (sSup G + δ)) ∧
            (∃ H ∈ gapsOf X, H ⊆ Ioo (sSup G) (sSup G + δ)))) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsRCantorval`. -/
@[simp, grind =]
lemma isRCantorval_iff {X : Set ℝ} :
    IsRCantorval X ↔
      X.Nonempty ∧ IsCompact X ∧
        (∀ G ∈ gapsOf X, BddBelow G → ∃ I ∈ intervalsOf X, sInf G ∈ I) ∧
        (∀ G ∈ gapsOf X, BddAbove G →
          ∀ δ > 0, (∃ I ∈ intervalsOf X, I ⊆ Ioo (sSup G) (sSup G + δ)) ∧
            (∃ H ∈ gapsOf X, H ⊆ Ioo (sSup G) (sSup G + δ))) := Iff.rfl

end CantorvalDefs

/-! ### Free endpoints, left-orientation, inappropriate gaps, and gap corrections -/

section FreeEndpointAndCorrectionDefs

/-- An endpoint $e$ of a nontrivial connected component $I$ of a topological space $X$ is *free* if
$X$ satisfies condition $(\star)$, $e \in \mathrm{subEndPoints}\, I$, and $e \in \mathrm{int}_X I$.
-/
def IsFreeEndpoint {X : Type*} [TopologicalSpace X] (I : Set X) (e : X) : Prop :=
  HasArcOpenComponents X ∧ (∃ x : X, I = connectedComponent x) ∧ I.Nontrivial ∧
    e ∈ subEndPoints I ∧ e ∈ interior I

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsFreeEndpoint`. -/
lemma isFreeEndpoint_def {X : Type*} [TopologicalSpace X] (I : Set X) (e : X) :
    IsFreeEndpoint I e =
      (HasArcOpenComponents X ∧ (∃ x : X, I = connectedComponent x) ∧ I.Nontrivial ∧
        e ∈ subEndPoints I ∧ e ∈ interior I) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsFreeEndpoint`. -/
@[simp, grind =]
lemma isFreeEndpoint_iff {X : Type*} [TopologicalSpace X] {I : Set X} {e : X} :
    IsFreeEndpoint I e ↔
      HasArcOpenComponents X ∧ (∃ x : X, I = connectedComponent x) ∧ I.Nontrivial ∧
        e ∈ subEndPoints I ∧ e ∈ interior I := Iff.rfl

/-- For a subset $X \subseteq \mathbb{R}$, an endpoint $e \in X$ of an $X$-interval $I$ is *free in
$X$* if the corresponding point `⟨e, he⟩ : ↥X` is a free endpoint of `Subtype.val ⁻¹' I` in `↥X`. -/
def IsRealFreeEndpoint (X I : Set ℝ) (e : ℝ) : Prop :=
  ∃ he : e ∈ X, IsFreeEndpoint (X := ↥X) (Subtype.val ⁻¹' I) ⟨e, he⟩

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsRealFreeEndpoint`. -/
lemma isRealFreeEndpoint_def (X I : Set ℝ) (e : ℝ) :
    IsRealFreeEndpoint X I e =
      ∃ he : e ∈ X, IsFreeEndpoint (X := ↥X) (Subtype.val ⁻¹' I) ⟨e, he⟩ := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsRealFreeEndpoint`. -/
@[simp, grind =]
lemma isRealFreeEndpoint_iff {X I : Set ℝ} {e : ℝ} :
    IsRealFreeEndpoint X I e ↔
      ∃ he : e ∈ X, IsFreeEndpoint (X := ↥X) (Subtype.val ⁻¹' I) ⟨e, he⟩ := Iff.rfl

/-- A subset $X \subseteq \mathbb{R}$ is *left-oriented* if every $X$-interval $I$ having a unique
free endpoint has its left endpoint `sInf I` free. -/
def IsLeftOriented (X : Set ℝ) : Prop :=
  ∀ I ∈ intervalsOf X, (∃! e : ℝ, IsRealFreeEndpoint X I e) → IsRealFreeEndpoint X I (sInf I)

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsLeftOriented`. -/
lemma isLeftOriented_def (X : Set ℝ) :
    IsLeftOriented X =
      (∀ I ∈ intervalsOf X,
        (∃! e : ℝ, IsRealFreeEndpoint X I e) → IsRealFreeEndpoint X I (sInf I)) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsLeftOriented`. -/
@[simp, grind =]
lemma isLeftOriented_iff {X : Set ℝ} :
    IsLeftOriented X ↔
      ∀ I ∈ intervalsOf X,
        (∃! e : ℝ, IsRealFreeEndpoint X I e) → IsRealFreeEndpoint X I (sInf I) := Iff.rfl

/-- The set of free left endpoints `sInf I` of $X$-intervals $I \in \mathcal{B}_X$. -/
def freeLeftEndpoints (X : Set ℝ) : Set ℝ :=
  {e : ℝ | ∃ I ∈ intervalsOf X, e = sInf I ∧ IsRealFreeEndpoint X I e}

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».freeLeftEndpoints`. -/
lemma freeLeftEndpoints_def (X : Set ℝ) :
    freeLeftEndpoints X =
      {e : ℝ | ∃ I ∈ intervalsOf X, e = sInf I ∧ IsRealFreeEndpoint X I e} := rfl

/-- Membership characterization of `Papers.«arxiv-2312.13047».freeLeftEndpoints`. -/
@[simp, grind =]
lemma mem_freeLeftEndpoints_iff {X : Set ℝ} {e : ℝ} :
    e ∈ freeLeftEndpoints X ↔ ∃ I ∈ intervalsOf X, e = sInf I ∧ IsRealFreeEndpoint X I e :=
  Iff.rfl

/-- A bounded open interval $(a, b)$ is an *inappropriate $X$-gap* if $a < b$, $Ioo a b \in
\mathrm{gapsOf}\, X$, and $b$ is an accumulation point of free left endpoints of $X$-intervals. -/
def IsInappropriateGap (X : Set ℝ) (a b : ℝ) : Prop :=
  a < b ∧ Ioo a b ∈ gapsOf X ∧ AccPt b (𝓟 (freeLeftEndpoints X))

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsInappropriateGap`. -/
lemma isInappropriateGap_def (X : Set ℝ) (a b : ℝ) :
    IsInappropriateGap X a b =
      (a < b ∧ Ioo a b ∈ gapsOf X ∧ AccPt b (𝓟 (freeLeftEndpoints X))) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsInappropriateGap`. -/
@[simp, grind =]
lemma isInappropriateGap_iff {X : Set ℝ} {a b : ℝ} :
    IsInappropriateGap X a b ↔
      a < b ∧ Ioo a b ∈ gapsOf X ∧ AccPt b (𝓟 (freeLeftEndpoints X)) := Iff.rfl

/-- An $L$-Cantorval $X \subseteq \mathbb{R}$ is *special* if every $X$-interval $I \in
\mathcal{B}_X$ has its left endpoint `sInf I` free in $X$. -/
def IsSpecialLCantorval (X : Set ℝ) : Prop :=
  IsLCantorval X ∧ ∀ I ∈ intervalsOf X, IsRealFreeEndpoint X I (sInf I)

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsSpecialLCantorval`. -/
lemma isSpecialLCantorval_def (X : Set ℝ) :
    IsSpecialLCantorval X =
      (IsLCantorval X ∧ ∀ I ∈ intervalsOf X, IsRealFreeEndpoint X I (sInf I)) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsSpecialLCantorval`. -/
@[simp, grind =]
lemma isSpecialLCantorval_iff {X : Set ℝ} :
    IsSpecialLCantorval X ↔
      IsLCantorval X ∧ ∀ I ∈ intervalsOf X, IsRealFreeEndpoint X I (sInf I) := Iff.rfl

/-- A subset $W \subseteq \mathbb{R}$ is *segment-like with respect to $X$* if $W \subseteq X$ is
nonempty, clopen in the subspace `↥X`, of the form $W = X \cap [c, d]$ for some $c \le d$, and its
minimum `sInf W` belongs to an $X$-interval. -/
def IsSegmentLike (X W : Set ℝ) : Prop :=
  W.Nonempty ∧ W ⊆ X ∧ IsClopen (Subtype.val ⁻¹' W : Set ↥X) ∧
    (∃ c d : ℝ, c ≤ d ∧ W = X ∩ Icc c d) ∧
    ∃ I ∈ intervalsOf X, sInf W ∈ I

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsSegmentLike`. -/
lemma isSegmentLike_def (X W : Set ℝ) :
    IsSegmentLike X W =
      (W.Nonempty ∧ W ⊆ X ∧ IsClopen (Subtype.val ⁻¹' W : Set ↥X) ∧
        (∃ c d : ℝ, c ≤ d ∧ W = X ∩ Icc c d) ∧
        ∃ I ∈ intervalsOf X, sInf W ∈ I) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsSegmentLike`. -/
@[simp, grind =]
lemma isSegmentLike_iff {X W : Set ℝ} :
    IsSegmentLike X W ↔
      W.Nonempty ∧ W ⊆ X ∧ IsClopen (Subtype.val ⁻¹' W : Set ↥X) ∧
        (∃ c d : ℝ, c ≤ d ∧ W = X ∩ Icc c d) ∧
        ∃ I ∈ intervalsOf X, sInf W ∈ I := Iff.rfl

/-- For a compact subset $X \subseteq \mathbb{R}$, an inappropriate $X$-gap $(a, b)$, and
$\varepsilon > 0$, a map $f : \mathbb{R} \to \mathbb{R}$ (evaluated on $X$) together with a
sequence $V : \mathbb{N} \to \mathrm{Set}\, \mathbb{R}$ is a *correction of $(a, b)$ with respect
to $\varepsilon$* if:
1. each $V_k$ ($k \ge 0$) is segment-like with respect to $X$ (hence nonempty and clopen in $X$);
2. $\bigcup_{k \ge 0} V_k = X \cap (b, b + \eta)$ for some $0 < \eta < \min(b - a, \varepsilon)$;
3. $\max V_{k+1} < \min V_k$ for all $k \ge 0$;
4. on $X$, $f(x) = x - (\max V_k + \min V_k - 2b)$ for $x \in V_k$ with $k > 0$, and $f(x) = x$ for
   $x \in X \setminus \bigcup_{k > 0} V_k$ (in particular $f(x) = x$ on $V_0$, so $(b, \min V_0)$
   becomes an $f[X]$-gap and $[\min V_0, +\infty) \cap X$ remains pointwise fixed). -/
def IsGapCorrection (X : Set ℝ) (a b ε : ℝ) (f : ℝ → ℝ) (V : ℕ → Set ℝ) : Prop :=
  IsCompact X ∧ IsInappropriateGap X a b ∧ 0 < ε ∧
    (∀ k : ℕ, IsSegmentLike X (V k)) ∧
    (∃ η : ℝ, 0 < η ∧ η < min (b - a) ε ∧ (⋃ k : ℕ, V k) = X ∩ Ioo b (b + η)) ∧
    (∀ k : ℕ, sSup (V (k + 1)) < sInf (V k)) ∧
    (∀ k : ℕ, 0 < k → ∀ x ∈ V k, f x = x - (sSup (V k) + sInf (V k) - 2 * b)) ∧
    (∀ x ∈ X \ ⋃ k > 0, V k, f x = x)

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».IsGapCorrection`. -/
lemma isGapCorrection_def (X : Set ℝ) (a b ε : ℝ) (f : ℝ → ℝ) (V : ℕ → Set ℝ) :
    IsGapCorrection X a b ε f V =
      (IsCompact X ∧ IsInappropriateGap X a b ∧ 0 < ε ∧
        (∀ k : ℕ, IsSegmentLike X (V k)) ∧
        (∃ η : ℝ, 0 < η ∧ η < min (b - a) ε ∧ (⋃ k : ℕ, V k) = X ∩ Ioo b (b + η)) ∧
        (∀ k : ℕ, sSup (V (k + 1)) < sInf (V k)) ∧
        (∀ k : ℕ, 0 < k → ∀ x ∈ V k, f x = x - (sSup (V k) + sInf (V k) - 2 * b)) ∧
        (∀ x ∈ X \ ⋃ k > 0, V k, f x = x)) := rfl

/-- Characterization of `Papers.«arxiv-2312.13047».IsGapCorrection`. -/
@[simp, grind =]
lemma isGapCorrection_iff {X : Set ℝ} {a b ε : ℝ} {f : ℝ → ℝ} {V : ℕ → Set ℝ} :
    IsGapCorrection X a b ε f V ↔
      IsCompact X ∧ IsInappropriateGap X a b ∧ 0 < ε ∧
        (∀ k : ℕ, IsSegmentLike X (V k)) ∧
        (∃ η : ℝ, 0 < η ∧ η < min (b - a) ε ∧ (⋃ k : ℕ, V k) = X ∩ Ioo b (b + η)) ∧
        (∀ k : ℕ, sSup (V (k + 1)) < sInf (V k)) ∧
        (∀ k : ℕ, 0 < k → ∀ x ∈ V k, f x = x - (sSup (V k) + sInf (V k) - 2 * b)) ∧
        (∀ x ∈ X \ ⋃ k > 0, V k, f x = x) := Iff.rfl

end FreeEndpointAndCorrectionDefs

/-! ### Component space `(C_X, T_X)` and `Z_X` (Section 4) -/

/-- The component space $\mathcal{C}_X$ of a topological space $X$, defined as a one-field wrapper
around `ConnectedComponents X` so it carries the topology $\mathcal{T}_X$ generated by
$\{V^* \mid V \text{ is clopen in } X\}$ without conflicting with the quotient topology instance on
`ConnectedComponents X`. -/
structure ComponentSpace (X : Type*) [TopologicalSpace X] where
  /-- The underlying connected component in `ConnectedComponents X`. -/
  raw : ConnectedComponents X

section ComponentSpaceDefs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- For a subset $V \subseteq X$, the basic component-space subset
$V^* = \{C \in \mathcal{C}_X \mid C \subseteq V\}$ of `ConnectedComponents X`. -/
def clopenBasicSet (V : Set X) : Set (ConnectedComponents X) :=
  {C : ConnectedComponents X | (ConnectedComponents.mk : X → ConnectedComponents X) ⁻¹' {C} ⊆ V}

/-- Definitional unfolding of `Papers.«arxiv-2312.13047».clopenBasicSet`. -/
lemma clopenBasicSet_def (V : Set X) :
    clopenBasicSet V =
      {C : ConnectedComponents X |
        (ConnectedComponents.mk : X → ConnectedComponents X) ⁻¹' {C} ⊆ V} := rfl

/-- Membership characterization of `Papers.«arxiv-2312.13047».clopenBasicSet`. -/
@[simp, grind =]
lemma mem_clopenBasicSet_iff {V : Set X} {C : ConnectedComponents X} :
    C ∈ clopenBasicSet V ↔
      (ConnectedComponents.mk : X → ConnectedComponents X) ⁻¹' {C} ⊆ V := Iff.rfl

/-- Evaluation of `clopenBasicSet` at `ConnectedComponents.mk x`. -/
lemma mk_mem_clopenBasicSet_iff {V : Set X} {x : X} :
    ConnectedComponents.mk x ∈ clopenBasicSet V ↔ connectedComponent x ⊆ V := by
  have hpre :
      (ConnectedComponents.mk : X → ConnectedComponents X) ⁻¹' {ConnectedComponents.mk x} =
        connectedComponent x := by
    ext y
    exact ConnectedComponents.coe_eq_coe'
  simp [clopenBasicSet, hpre]

/-- Construct a point of `ComponentSpace X` from a point `x : X` via its connected component. -/
def ComponentSpace.ofPoint (x : X) : ComponentSpace X :=
  ⟨ConnectedComponents.mk x⟩

/-- Underlying subset $C \subseteq X$ of a component `C : ComponentSpace X`. -/
def ComponentSpace.toSet (C : ComponentSpace X) : Set X :=
  (ConnectedComponents.mk : X → ConnectedComponents X) ⁻¹' {C.raw}

/-- Definitional unfolding of `ComponentSpace.toSet`. -/
lemma ComponentSpace.toSet_def (C : ComponentSpace X) :
    C.toSet = (ConnectedComponents.mk : X → ConnectedComponents X) ⁻¹' {C.raw} := rfl

/-- `ComponentSpace.toSet` on `ComponentSpace.ofPoint x` is `connectedComponent x`. -/
@[simp, grind =]
lemma ComponentSpace.toSet_ofPoint (x : X) :
    (ComponentSpace.ofPoint x).toSet = connectedComponent x := by
  ext y
  exact ConnectedComponents.coe_eq_coe'

/-- Surjectivity of `ComponentSpace.ofPoint`. -/
lemma ComponentSpace.surjective_ofPoint :
    Surjective (ComponentSpace.ofPoint : X → ComponentSpace X) := by
  rintro ⟨c⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨x, rfl⟩

/-- Every `C : ComponentSpace X` has `C.toSet` nonempty and equal to `connectedComponent x` for
some `x : X`. -/
lemma ComponentSpace.exists_eq_connectedComponent (C : ComponentSpace X) :
    ∃ x : X, C.toSet = connectedComponent x := by
  obtain ⟨x, rfl⟩ := ComponentSpace.surjective_ofPoint C
  exact ⟨x, ComponentSpace.toSet_ofPoint x⟩

/-- Equality of `ComponentSpace.ofPoint x` and `ComponentSpace.ofPoint y`. -/
@[simp, grind =]
lemma ComponentSpace.ofPoint_eq_ofPoint_iff {x y : X} :
    ComponentSpace.ofPoint x = ComponentSpace.ofPoint y ↔
      connectedComponent x = connectedComponent y := by
  simp [ComponentSpace.ofPoint, ConnectedComponents.coe_eq_coe]

/-- Extensionality of `ComponentSpace X` via `toSet`. -/
@[ext]
lemma ComponentSpace.ext {C₁ C₂ : ComponentSpace X} (h : C₁.toSet = C₂.toSet) : C₁ = C₂ := by
  obtain ⟨x₁, rfl⟩ := ComponentSpace.surjective_ofPoint C₁
  obtain ⟨x₂, rfl⟩ := ComponentSpace.surjective_ofPoint C₂
  rw [ComponentSpace.toSet_ofPoint, ComponentSpace.toSet_ofPoint] at h
  exact ComponentSpace.ofPoint_eq_ofPoint_iff.mpr h

/-- Injectivity of `ComponentSpace.toSet`. -/
lemma ComponentSpace.toSet_injective :
    Injective (ComponentSpace.toSet : ComponentSpace X → Set X) :=
  fun _ _ ↦ ComponentSpace.ext

/-- For $V \subseteq X$, $V^* \subseteq \mathcal{C}_X$ is `{C : ComponentSpace X | C.toSet ⊆ V}`.
-/
def ComponentSpace.basicOpen (V : Set X) : Set (ComponentSpace X) :=
  {C : ComponentSpace X | C.toSet ⊆ V}

/-- Definitional unfolding of `ComponentSpace.basicOpen`. -/
lemma ComponentSpace.basicOpen_def (V : Set X) :
    ComponentSpace.basicOpen V = {C : ComponentSpace X | C.toSet ⊆ V} := rfl

/-- Membership characterization of `ComponentSpace.basicOpen`. -/
@[simp, grind =]
lemma ComponentSpace.mem_basicOpen_iff {V : Set X} {C : ComponentSpace X} :
    C ∈ ComponentSpace.basicOpen V ↔ C.toSet ⊆ V := Iff.rfl

variable (X) in
/-- The topology $\mathcal{T}_X$ on `ComponentSpace X` generated by the clopen basic sets
$\{V^* \mid V \text{ is clopen in } X\}$. -/
instance ComponentSpace.instTopologicalSpace :
    TopologicalSpace (ComponentSpace X) :=
  TopologicalSpace.generateFrom
    {U : Set (ComponentSpace X) | ∃ V : Set X, IsClopen V ∧ U = ComponentSpace.basicOpen V}

/-- The family $\{V^* \mid V \text{ clopen in } X\}$ forms a topological basis for $\mathcal{T}_X$
on `ComponentSpace X`. -/
theorem ComponentSpace.isTopologicalBasis_clopen :
    IsTopologicalBasis
      {U : Set (ComponentSpace X) | ∃ V : Set X, IsClopen V ∧ U = ComponentSpace.basicOpen V} := by
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨V₁, hV₁, rfl⟩ _ ⟨V₂, hV₂, rfl⟩ C hC
    refine ⟨ComponentSpace.basicOpen (V₁ ∩ V₂), ⟨V₁ ∩ V₂, hV₁.inter hV₂, rfl⟩, ?_, ?_⟩
    · exact subset_inter hC.1 hC.2
    · intro D hD; exact ⟨hD.trans inter_subset_left, hD.trans inter_subset_right⟩
  · refine eq_univ_iff_forall.mpr fun C ↦ ?_
    exact ⟨ComponentSpace.basicOpen univ, ⟨univ, isClopen_univ, rfl⟩, subset_univ _⟩

/-- Every clopen subset $V \subseteq X$ induces an open basic set $V^*$ in `ComponentSpace X`. -/
lemma ComponentSpace.isOpen_basicOpen {V : Set X} (hV : IsClopen V) :
    IsOpen (ComponentSpace.basicOpen V) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, hV, rfl⟩

/-- If $V \subseteq X$ is clopen, the complement of $V^*$ in `ComponentSpace X` is $(V^c)^*$,
so $V^*$ is clopen in `ComponentSpace X`. -/
lemma ComponentSpace.compl_basicOpen_of_isClopen {V : Set X} (hV : IsClopen V) :
    (ComponentSpace.basicOpen V)ᶜ = ComponentSpace.basicOpen Vᶜ := by
  ext C
  obtain ⟨x, rfl⟩ := ComponentSpace.surjective_ofPoint C
  simp only [mem_compl_iff, ComponentSpace.mem_basicOpen_iff, ComponentSpace.toSet_ofPoint]
  refine ⟨fun hnot ↦ ?_,
    fun hsub hsubV ↦ hsub mem_connectedComponent (hsubV mem_connectedComponent)⟩
  rcases disjoint_or_subset_of_isClopen isPreconnected_connectedComponent hV with hdisj | hsub
  · exact hdisj.subset_compl_right
  · exact absurd hsub hnot

/-- Every clopen subset $V \subseteq X$ induces a clopen subset $V^*$ of `ComponentSpace X`. -/
lemma ComponentSpace.isClopen_basicOpen {V : Set X} (hV : IsClopen V) :
    IsClopen (ComponentSpace.basicOpen V) := by
  refine ⟨?_, ComponentSpace.isOpen_basicOpen hV⟩
  rw [← isOpen_compl_iff, ComponentSpace.compl_basicOpen_of_isClopen hV]
  exact ComponentSpace.isOpen_basicOpen hV.compl

/-- Continuity of the canonical projection `ComponentSpace.ofPoint : X → ComponentSpace X`. -/
lemma ComponentSpace.continuous_ofPoint :
    Continuous (ComponentSpace.ofPoint : X → ComponentSpace X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨V, hV, rfl⟩
  have hpre :
      (ComponentSpace.ofPoint : X → ComponentSpace X) ⁻¹' ComponentSpace.basicOpen V = V := by
    ext x
    simp only [mem_preimage, ComponentSpace.mem_basicOpen_iff, ComponentSpace.toSet_ofPoint]
    exact ⟨fun h ↦ h mem_connectedComponent, hV.connectedComponent_subset⟩
  rw [hpre]
  exact hV.isOpen

/-- Induced homeomorphism $F : \mathcal{C}_X \simeq_t \mathcal{C}_Y$ sending $C \mapsto f[C]$ for
a homeomorphism $f : X \simeq_t Y$. -/
def componentSpaceHomeomorph (f : X ≃ₜ Y) : ComponentSpace X ≃ₜ ComponentSpace Y where
  toFun C := ⟨Continuous.connectedComponentsMap f.continuous C.raw⟩
  invFun C := ⟨Continuous.connectedComponentsMap f.symm.continuous C.raw⟩
  left_inv C := by
    obtain ⟨x, rfl⟩ := ComponentSpace.surjective_ofPoint C
    exact congrArg ComponentSpace.ofPoint (f.symm_apply_apply x)
  right_inv C := by
    obtain ⟨y, rfl⟩ := ComponentSpace.surjective_ofPoint C
    exact congrArg ComponentSpace.ofPoint (f.apply_symm_apply y)
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨W, hW, rfl⟩
    have hpre :
        (fun C : ComponentSpace X ↦
            (⟨Continuous.connectedComponentsMap f.continuous C.raw⟩ : ComponentSpace Y)) ⁻¹'
          ComponentSpace.basicOpen W =
          ComponentSpace.basicOpen (f ⁻¹' W) := by
      ext C
      obtain ⟨x, rfl⟩ := ComponentSpace.surjective_ofPoint C
      change (ComponentSpace.ofPoint (f x)).toSet ⊆ W ↔ (ComponentSpace.ofPoint x).toSet ⊆ f ⁻¹' W
      rw [ComponentSpace.toSet_ofPoint, ComponentSpace.toSet_ofPoint, ← f.image_connectedComponent,
        image_subset_iff]
    rw [hpre]
    exact ComponentSpace.isOpen_basicOpen (hW.preimage f.continuous)
  continuous_invFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨V, hV, rfl⟩
    have hpre :
        (fun C : ComponentSpace Y ↦
            (⟨Continuous.connectedComponentsMap f.symm.continuous C.raw⟩ : ComponentSpace X)) ⁻¹'
          ComponentSpace.basicOpen V =
          ComponentSpace.basicOpen (f.symm ⁻¹' V) := by
      ext C
      obtain ⟨y, rfl⟩ := ComponentSpace.surjective_ofPoint C
      change (ComponentSpace.ofPoint (f.symm y)).toSet ⊆ V ↔
        (ComponentSpace.ofPoint y).toSet ⊆ f.symm ⁻¹' V
      rw [ComponentSpace.toSet_ofPoint, ComponentSpace.toSet_ofPoint,
        ← f.symm.image_connectedComponent, image_subset_iff]
    rw [hpre]
    exact ComponentSpace.isOpen_basicOpen (hV.preimage f.symm.continuous)

/-- Under `componentSpaceHomeomorph f`, the underlying set of $F(C)$ is $f '' C$. -/
@[simp, grind =]
lemma toSet_componentSpaceHomeomorph (f : X ≃ₜ Y) (C : ComponentSpace X) :
    (componentSpaceHomeomorph f C).toSet = f '' C.toSet := by
  obtain ⟨x, rfl⟩ := ComponentSpace.surjective_ofPoint C
  change (ComponentSpace.ofPoint (f x)).toSet = f '' (ComponentSpace.ofPoint x).toSet
  rw [ComponentSpace.toSet_ofPoint, ComponentSpace.toSet_ofPoint, f.image_connectedComponent]

/-- Under `componentSpaceHomeomorph f`, $F[V^*] = (f[V])^*$. -/
theorem image_basicOpen_componentSpaceHomeomorph (f : X ≃ₜ Y) (V : Set X) :
    componentSpaceHomeomorph f '' ComponentSpace.basicOpen V =
      ComponentSpace.basicOpen (f '' V) := by
  ext D
  obtain ⟨C, rfl⟩ := (componentSpaceHomeomorph f).surjective D
  simp [image_subset_image_iff f.injective]

variable (X) in
/-- The subset $\mathcal{Z}_X = \{C \in \mathcal{C}_X \mid C \text{ has no free endpoint}\}$ of
`ComponentSpace X`, consisting of all nontrivial components ($X$-intervals) of $X$ that have no
free endpoint. -/
def noFreeEndpointComponents : Set (ComponentSpace X) :=
  {C : ComponentSpace X | C.toSet.Nontrivial ∧ ¬ ∃ e : X, IsFreeEndpoint C.toSet e}

variable (X) in
/-- Definitional unfolding of `Papers.«arxiv-2312.13047».noFreeEndpointComponents`. -/
lemma noFreeEndpointComponents_def :
    noFreeEndpointComponents X =
      {C : ComponentSpace X | C.toSet.Nontrivial ∧ ¬ ∃ e : X, IsFreeEndpoint C.toSet e} := rfl

/-- Membership characterization of `Papers.«arxiv-2312.13047».noFreeEndpointComponents`. -/
@[simp, grind =]
lemma mem_noFreeEndpointComponents_iff {C : ComponentSpace X} :
    C ∈ noFreeEndpointComponents X ↔
      C.toSet.Nontrivial ∧ ¬ ∃ e : X, IsFreeEndpoint C.toSet e := Iff.rfl

end ComponentSpaceDefs

end Papers.arxiv_2312_13047

end
