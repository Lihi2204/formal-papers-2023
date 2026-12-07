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

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import PaperLib.SetTheory.Descriptive.TotallyImperfect
import Mathlib.Analysis.Real.Cardinality
import TauCeti.SetTheory.Descriptive.PerfectSet

/-!
# Co-Countable Continuous Maps on `[0, 1]` and Analytic Regularity

This module formalizes the family $\mathcal{F}$ of continuous maps defined on co-countable subsets
of the closed unit interval $[0, 1]$ (`unitInterval`) and their descriptive-set-theoretic and
Bernstein countability properties from Sections 3 and 4 of Klaas Pieter Hart, *Many subalgebras of
$\mathcal{P}(\omega)/\mathit{fin}$* (`arXiv:2303.08491v4`):

1. **Co-countable partial continuous maps (`Papers.arxiv_2303_08491.CocountableIntervalMap`)**:
   pairs `(dom, f)` consisting of a co-countable subset `dom ⊆ unitInterval` and a continuous map
   `toContinuousMap : C(dom, unitInterval)`, together with pointwise evaluation `apply`,
   extensionality, the moved-point locus `S`, fixed-point locus `E`, moved-image set `imageS`, and
   subset-image operation `image`.
2. **Polish and analytic regularity**: $G_\delta$ and `PolishSpace` structure on `f.dom`, `f.S`,
   and `f.E`; openness of `S` and closedness of `E` inside `f.dom`; analyticity of `f.imageS`,
   `f.S`, and `f.E`; the Souslin dichotomy `f.imageS.Countable ∨ #f.imageS = 𝔠`; topological
   Cantor embeddings (`Topology.IsEmbedding`) into `f.dom` and uncountable `f.S`, `f.E`, and
   `f.imageS`; the closed-subset characterization of Bernstein sets; and countability of `f.E`,
   `f.imageS`, and general analytic subsets whenever their intersection with a Bernstein set is
   countable.

## Main declarations

- `Papers.arxiv_2303_08491.CocountableIntervalMap`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.apply`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.ext`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.S`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.E`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.imageS`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.image`.
- `Papers.arxiv_2303_08491.CocountableIntervalMap.isGδ_dom`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.instPolishSpaceDom`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.isOpen_S_in_dom`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.isClosed_E_in_dom`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.instPolishSpaceS`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.instPolishSpaceE`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.analyticSet_imageS`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.analyticSet_S`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.analyticSet_E`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.countable_or_mk_eq_continuum_imageS`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.exists_nat_bool_injection_of_not_countable_E`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.exists_nat_bool_embedding_of_not_countable_dom`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.exists_nat_bool_embedding_of_not_countable_S`,
  `Papers.arxiv_2303_08491.CocountableIntervalMap.exists_nat_bool_embedding_of_not_countable_E`.
- Cantor-space embedding for `imageS` and Bernstein closed-subset characterization:
  `CocountableIntervalMap.exists_nat_bool_embedding_of_not_countable_imageS`,
  `Papers.arxiv_2303_08491.isBernsteinSet_iff_forall_isClosed_countable`,
  `Papers.arxiv_2303_08491.countable_of_analyticSet_of_countable_inter`,
  `Papers.arxiv_2303_08491.countable_E_of_countable_inter`,
  `Papers.arxiv_2303_08491.countable_imageS_of_countable_inter`.

## Source correspondence

- `many-subalgebras.tex` (`arXiv:2303.08491v4`):
  - Section 1.2, lines 141--148 (Bernstein sets and closed subsets):
    `isBernsteinSet_iff_forall_isClosed_countable`.
  - Section 3, lines 228--233 ($\mathcal{F}$, $S(f)$, $E(f)$):
    `CocountableIntervalMap`, `CocountableIntervalMap.S`, `CocountableIntervalMap.E`,
    `CocountableIntervalMap.imageS`.
  - Section 3, lines 237--249 (Polish domains/loci, analytic image $f[S(f)]$, Cantor dichotomy,
    and Bernstein countability test): `CocountableIntervalMap.isGδ_dom`,
    `CocountableIntervalMap.instPolishSpaceDom`, `CocountableIntervalMap.instPolishSpaceS`,
    `CocountableIntervalMap.instPolishSpaceE`, `CocountableIntervalMap.analyticSet_imageS`,
    `CocountableIntervalMap.analyticSet_S`, `CocountableIntervalMap.analyticSet_E`,
    `CocountableIntervalMap.countable_or_mk_eq_continuum_imageS`,
    `CocountableIntervalMap.exists_nat_bool_embedding_of_not_countable_dom`,
    `CocountableIntervalMap.exists_nat_bool_embedding_of_not_countable_S`,
    `CocountableIntervalMap.exists_nat_bool_embedding_of_not_countable_E`,
    `CocountableIntervalMap.exists_nat_bool_embedding_of_not_countable_imageS`,
    `countable_E_of_countable_inter`, `countable_imageS_of_countable_inter`.
  - Section 4, lines 405--406 and 428--430 (Lemma 4.1, countability of $E(f)$ and
    $f[S(f)]$): `countable_E_of_countable_inter`,
    `CocountableIntervalMap.countable_imageS_of_mk_ne_continuum`.
-/

public section

namespace Papers.arxiv_2303_08491

open Descriptive Function MeasureTheory Set TopologicalSpace
open scoped Cardinal Topology

/-- The closed unit interval `[0, 1]` is a Polish space as a closed subset of `ℝ`. -/
scoped instance instPolishSpaceUnitInterval : PolishSpace unitInterval :=
  isClosed_Icc.polishSpace

/-! ### 1. Co-countable partial continuous maps on `[0, 1]` -/

/-- An element of the family $\mathcal{F}$: a co-countable subset `dom ⊆ unitInterval` equipped
with a continuous map `toContinuousMap : C(dom, unitInterval)`. -/
structure CocountableIntervalMap : Type where
  /-- The co-countable domain $\mathrm{dom}(f) \subseteq [0, 1]$. -/
  dom : Set unitInterval
  /-- Countability of the complement $(\mathrm{dom}(f))^\complement$ in $[0, 1]$. -/
  compl_countable : domᶜ.Countable
  /-- The continuous map $\mathrm{dom}(f) \to [0, 1]$. -/
  toContinuousMap : C(dom, unitInterval)

namespace CocountableIntervalMap

/-- Pointwise evaluation of `f : CocountableIntervalMap` at `x ∈ f.dom`. -/
@[expose] def apply (f : CocountableIntervalMap) (x : unitInterval) (hx : x ∈ f.dom) :
    unitInterval :=
  f.toContinuousMap ⟨x, hx⟩

/-- Definitional unfolding of `CocountableIntervalMap.apply`. -/
lemma apply_def (f : CocountableIntervalMap) (x : unitInterval) (hx : x ∈ f.dom) :
    f.apply x hx = f.toContinuousMap ⟨x, hx⟩ :=
  rfl

@[simp, grind =]
lemma apply_mk (dom : Set unitInterval) (hc : domᶜ.Countable) (g : C(dom, unitInterval))
    (x : unitInterval) (hx : x ∈ dom) :
    (mk dom hc g).apply x hx = g ⟨x, hx⟩ :=
  rfl

lemma toContinuousMap_eq_apply (f : CocountableIntervalMap) (x : f.dom) :
    f.toContinuousMap x = f.apply x.1 x.2 :=
  rfl

/-- Extensionality for `CocountableIntervalMap`: two maps are equal when their domains coincide and
their pointwise values agree at every point of the common domain. -/
@[ext]
theorem ext {f g : CocountableIntervalMap} (hdom : f.dom = g.dom)
    (happly : ∀ (x : unitInterval) (hxf : x ∈ f.dom) (hxg : x ∈ g.dom),
      f.apply x hxf = g.apply x hxg) : f = g := by
  cases f with | mk df hcf tf =>
  cases g with | mk dg hcg tg =>
  subst hdom
  congr
  exact ContinuousMap.ext fun ⟨x, hx⟩ ↦ happly x hx hx

/-- The moved-point locus $S(f) = \{x \in \mathrm{dom}(f) \mid f(x) \ne x\}$. -/
@[expose] def S (f : CocountableIntervalMap) : Set unitInterval :=
  {x : unitInterval | ∃ hx : x ∈ f.dom, f.apply x hx ≠ x}

/-- Definitional unfolding of `CocountableIntervalMap.S`. -/
lemma S_def (f : CocountableIntervalMap) :
    f.S = {x : unitInterval | ∃ hx : x ∈ f.dom, f.apply x hx ≠ x} :=
  rfl

/-- The fixed-point locus $E(f) = \{x \in \mathrm{dom}(f) \mid f(x) = x\}$. -/
@[expose] def E (f : CocountableIntervalMap) : Set unitInterval :=
  {x : unitInterval | ∃ hx : x ∈ f.dom, f.apply x hx = x}

/-- Definitional unfolding of `CocountableIntervalMap.E`. -/
lemma E_def (f : CocountableIntervalMap) :
    f.E = {x : unitInterval | ∃ hx : x ∈ f.dom, f.apply x hx = x} :=
  rfl

/-- The image $f[S(f)]$ of the moved-point locus $S(f)$ under $f$. -/
@[expose] def imageS (f : CocountableIntervalMap) : Set unitInterval :=
  {y : unitInterval | ∃ x : unitInterval, ∃ hx : x ∈ f.dom, f.apply x hx ≠ x ∧ f.apply x hx = y}

/-- Definitional unfolding of `CocountableIntervalMap.imageS`. -/
lemma imageS_def (f : CocountableIntervalMap) :
    f.imageS =
      {y : unitInterval | ∃ x : unitInterval, ∃ hx : x ∈ f.dom,
        f.apply x hx ≠ x ∧ f.apply x hx = y} :=
  rfl

/-- The image $f[T \cap \mathrm{dom}(f)]$ of an arbitrary subset $T \subseteq [0, 1]$ under $f$. -/
@[expose] def image (f : CocountableIntervalMap) (T : Set unitInterval) : Set unitInterval :=
  {y : unitInterval | ∃ x ∈ T, ∃ hx : x ∈ f.dom, f.apply x hx = y}

/-- Definitional unfolding of `CocountableIntervalMap.image`. -/
lemma image_def (f : CocountableIntervalMap) (T : Set unitInterval) :
    f.image T = {y : unitInterval | ∃ x ∈ T, ∃ hx : x ∈ f.dom, f.apply x hx = y} :=
  rfl

@[simp, grind =]
theorem mem_S_iff {f : CocountableIntervalMap} {x : unitInterval} :
    x ∈ f.S ↔ ∃ hx : x ∈ f.dom, f.apply x hx ≠ x :=
  Iff.rfl

@[simp, grind =]
theorem mem_E_iff {f : CocountableIntervalMap} {x : unitInterval} :
    x ∈ f.E ↔ ∃ hx : x ∈ f.dom, f.apply x hx = x :=
  Iff.rfl

@[simp, grind =]
theorem mem_imageS_iff {f : CocountableIntervalMap} {y : unitInterval} :
    y ∈ f.imageS ↔
      ∃ x : unitInterval, ∃ hx : x ∈ f.dom, f.apply x hx ≠ x ∧ f.apply x hx = y :=
  Iff.rfl

@[simp, grind =]
theorem mem_image_iff {f : CocountableIntervalMap} {T : Set unitInterval} {y : unitInterval} :
    y ∈ f.image T ↔ ∃ x ∈ T, ∃ hx : x ∈ f.dom, f.apply x hx = y :=
  Iff.rfl

theorem mem_S_iff_of_mem_dom {f : CocountableIntervalMap} {x : unitInterval} (hx : x ∈ f.dom) :
    x ∈ f.S ↔ f.apply x hx ≠ x :=
  ⟨fun ⟨_, hne⟩ ↦ hne, fun hne ↦ ⟨hx, hne⟩⟩

theorem mem_E_iff_of_mem_dom {f : CocountableIntervalMap} {x : unitInterval} (hx : x ∈ f.dom) :
    x ∈ f.E ↔ f.apply x hx = x :=
  ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ ⟨hx, heq⟩⟩

/-- Every point of $S(f)$ belongs to $\mathrm{dom}(f)$. -/
theorem S_subset_dom (f : CocountableIntervalMap) : f.S ⊆ f.dom :=
  fun _ ⟨hx, _⟩ ↦ hx

/-- Every point of $E(f)$ belongs to $\mathrm{dom}(f)$. -/
theorem E_subset_dom (f : CocountableIntervalMap) : f.E ⊆ f.dom :=
  fun _ ⟨hx, _⟩ ↦ hx

/-- The moved-point and fixed-point loci partition $\mathrm{dom}(f)$. -/
@[simp, grind =]
theorem S_union_E (f : CocountableIntervalMap) : f.S ∪ f.E = f.dom := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · by_cases heq : f.apply x hx = x
    · exact Or.inr ⟨hx, heq⟩
    · exact Or.inl ⟨hx, heq⟩

@[simp, grind =]
theorem E_union_S (f : CocountableIntervalMap) : f.E ∪ f.S = f.dom := by
  rw [union_comm, f.S_union_E]

/-- The moved-point locus $S(f)$ and fixed-point locus $E(f)$ are disjoint. -/
theorem disjoint_S_E (f : CocountableIntervalMap) : Disjoint f.S f.E := by
  rw [Set.disjoint_left]
  rintro x ⟨_, hne⟩ ⟨_, heq⟩
  exact hne heq

/-- $E(f) = \mathrm{dom}(f) \setminus S(f)$. -/
theorem E_eq_dom_diff_S (f : CocountableIntervalMap) : f.E = f.dom \ f.S := by
  ext x
  simp only [mem_E_iff, mem_sdiff, mem_S_iff, not_exists]
  exact ⟨fun ⟨hx, heq⟩ ↦ ⟨hx, fun _ hne ↦ hne heq⟩,
    fun ⟨hx, hnot⟩ ↦ ⟨hx, not_ne_iff.mp (hnot hx)⟩⟩

/-- $S(f) = \mathrm{dom}(f) \setminus E(f)$. -/
theorem S_eq_dom_diff_E (f : CocountableIntervalMap) : f.S = f.dom \ f.E := by
  ext x
  simp only [mem_S_iff, mem_sdiff, mem_E_iff, not_exists]
  exact ⟨fun ⟨hx, hne⟩ ↦ ⟨hx, fun _ heq ↦ hne heq⟩, fun ⟨hx, hnot⟩ ↦ ⟨hx, hnot hx⟩⟩

@[simp, grind =]
theorem image_S (f : CocountableIntervalMap) : f.image f.S = f.imageS := by
  ext y
  simp only [mem_image_iff, mem_S_iff, mem_imageS_iff]
  exact ⟨fun ⟨x, ⟨hx, hne⟩, _, hy⟩ ↦ ⟨x, hx, hne, hy⟩,
    fun ⟨x, hx, hne, hy⟩ ↦ ⟨x, ⟨hx, hne⟩, hx, hy⟩⟩

@[simp, grind =]
theorem image_E (f : CocountableIntervalMap) : f.image f.E = f.E := by
  ext y
  simp only [mem_image_iff, mem_E_iff]
  refine ⟨?_, fun ⟨hy, heq⟩ ↦ ⟨y, ⟨hy, heq⟩, hy, heq⟩⟩
  rintro ⟨x, ⟨hx, heq⟩, _, rfl⟩
  rw [heq]
  exact ⟨hx, heq⟩

/-- Monotonicity of `CocountableIntervalMap.image` with respect to set inclusion. -/
theorem image_mono {f : CocountableIntervalMap} {T₁ T₂ : Set unitInterval} (h : T₁ ⊆ T₂) :
    f.image T₁ ⊆ f.image T₂ :=
  fun _ ⟨x, hx, hdom, hy⟩ ↦ ⟨x, h hx, hdom, hy⟩

@[simp, grind =]
theorem image_union (f : CocountableIntervalMap) (T₁ T₂ : Set unitInterval) :
    f.image (T₁ ∪ T₂) = f.image T₁ ∪ f.image T₂ := by
  ext y
  simp only [mem_image_iff, mem_union]
  exact ⟨fun ⟨x, hx, hdom, hy⟩ ↦ hx.elim (fun h₁ ↦ Or.inl ⟨x, h₁, hdom, hy⟩)
      (fun h₂ ↦ Or.inr ⟨x, h₂, hdom, hy⟩),
    fun h ↦ h.elim (fun ⟨x, h₁, hdom, hy⟩ ↦ ⟨x, Or.inl h₁, hdom, hy⟩)
      (fun ⟨x, h₂, hdom, hy⟩ ↦ ⟨x, Or.inr h₂, hdom, hy⟩)⟩

/-- The full range $f[\mathrm{dom}(f)]$ equals $E(f) \cup f[S(f)]$. -/
theorem image_dom_eq_E_union_imageS (f : CocountableIntervalMap) :
    f.image f.dom = f.E ∪ f.imageS := by
  rw [← f.E_union_S, f.image_union, f.image_E, f.image_S]

/-- The range of `f.toContinuousMap` coincides with `f.image f.dom`. -/
theorem range_toContinuousMap_eq_image_dom (f : CocountableIntervalMap) :
    Set.range f.toContinuousMap = f.image f.dom := by
  ext y
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, z.2, hz⟩, fun ⟨x, _, hx, hy⟩ ↦ ⟨⟨x, hx⟩, hy⟩⟩

/-- Every co-countable domain `f.dom` in `unitInterval` is uncountable. -/
theorem not_countable_dom (f : CocountableIntervalMap) : ¬ f.dom.Countable := by
  intro hcnt
  have huniv : (univ : Set unitInterval).Countable := by
    rw [← union_compl_self f.dom]
    exact hcnt.union f.compl_countable
  have hle : #unitInterval ≤ ℵ₀ := by
    simpa using huniv.le_aleph0
  rw [Cardinal.mk_unitInterval] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-! ### 2. Descriptive set theory of `dom(f)`, `S(f)`, `E(f)`, and `f[S(f)]` -/

/-- The co-countable domain `f.dom` is a $G_\delta$ subset of `unitInterval`. -/
theorem isGδ_dom (f : CocountableIntervalMap) : IsGδ f.dom := by
  let C : Set unitInterval := f.domᶜ
  have : Countable C := f.compl_countable.to_subtype
  have heq : f.dom = ⋂ x : C, ({x.1} : Set unitInterval)ᶜ := by
    ext y
    simp only [C, mem_iInter, mem_compl_iff, mem_singleton_iff]
    refine ⟨fun hy ⟨z, hz⟩ hzy ↦ ?_, fun h ↦ by_contra fun hy ↦ h ⟨y, hy⟩ rfl⟩
    dsimp only at hzy
    exact hz (hzy ▸ hy)
  rw [heq]
  exact IsGδ.iInter_of_isOpen fun _ ↦ isClosed_singleton.isOpen_compl

/-- The domain `f.dom` is a Polish space in the subspace topology. -/
instance instPolishSpaceDom (f : CocountableIntervalMap) : PolishSpace f.dom :=
  f.isGδ_dom.polishSpace

/-- The moved-point locus `S(f)` is open in `f.dom`. -/
theorem isOpen_S_in_dom (f : CocountableIntervalMap) :
    IsOpen (((↑) : f.dom → unitInterval) ⁻¹' f.S) := by
  have heq : (((↑) : f.dom → unitInterval) ⁻¹' f.S) =
      {z : f.dom | f.toContinuousMap z ≠ z.1} := by
    ext z
    exact f.mem_S_iff_of_mem_dom z.2
  rw [heq]
  exact isOpen_ne_fun f.toContinuousMap.continuous continuous_subtype_val

/-- The fixed-point locus `E(f)` is closed in `f.dom`. -/
theorem isClosed_E_in_dom (f : CocountableIntervalMap) :
    IsClosed (((↑) : f.dom → unitInterval) ⁻¹' f.E) := by
  have heq : (((↑) : f.dom → unitInterval) ⁻¹' f.E) =
      {z : f.dom | f.toContinuousMap z = z.1} := by
    ext z
    exact f.mem_E_iff_of_mem_dom z.2
  rw [heq]
  exact isClosed_eq f.toContinuousMap.continuous continuous_subtype_val

/-- The moved-point locus `S(f)` is a $G_\delta$ subset of `unitInterval`. -/
theorem isGδ_S (f : CocountableIntervalMap) : IsGδ f.S := by
  obtain ⟨U, hUo, hUS⟩ := isOpen_induced_iff.mp f.isOpen_S_in_dom
  have heq : f.S = f.dom ∩ U := by
    ext x
    refine ⟨fun hx ↦ ⟨f.S_subset_dom hx, ?_⟩, fun ⟨hxdom, hxU⟩ ↦ ?_⟩
    · have hx' : (⟨x, f.S_subset_dom hx⟩ : f.dom) ∈ ((↑) : f.dom → unitInterval) ⁻¹' f.S := hx
      rwa [← hUS] at hx'
    · have hx' : (⟨x, hxdom⟩ : f.dom) ∈ ((↑) : f.dom → unitInterval) ⁻¹' U := hxU
      rwa [hUS] at hx'
  rw [heq]
  exact f.isGδ_dom.inter hUo.isGδ

/-- The fixed-point locus `E(f)` is a $G_\delta$ subset of `unitInterval`. -/
theorem isGδ_E (f : CocountableIntervalMap) : IsGδ f.E := by
  obtain ⟨F, hFc, hFE⟩ := isClosed_induced_iff.mp f.isClosed_E_in_dom
  have heq : f.E = f.dom ∩ F := by
    ext x
    refine ⟨fun hx ↦ ⟨f.E_subset_dom hx, ?_⟩, fun ⟨hxdom, hxF⟩ ↦ ?_⟩
    · have hx' : (⟨x, f.E_subset_dom hx⟩ : f.dom) ∈ ((↑) : f.dom → unitInterval) ⁻¹' f.E := hx
      rwa [← hFE] at hx'
    · have hx' : (⟨x, hxdom⟩ : f.dom) ∈ ((↑) : f.dom → unitInterval) ⁻¹' F := hxF
      rwa [hFE] at hx'
  rw [heq]
  exact f.isGδ_dom.inter hFc.isGδ

/-- The moved-point locus `S(f)` is a Polish space in the subspace topology. -/
instance instPolishSpaceS (f : CocountableIntervalMap) : PolishSpace f.S :=
  f.isGδ_S.polishSpace

/-- The fixed-point locus `E(f)` is a Polish space in the subspace topology. -/
instance instPolishSpaceE (f : CocountableIntervalMap) : PolishSpace f.E :=
  f.isGδ_E.polishSpace

/-- The moved-point image `f[S(f)]` is an analytic subset of `unitInterval`. -/
theorem analyticSet_imageS (f : CocountableIntervalMap) : AnalyticSet f.imageS := by
  let g : f.S → unitInterval := fun x ↦ f.toContinuousMap ⟨x.1, f.S_subset_dom x.2⟩
  have hg : Continuous g :=
    f.toContinuousMap.continuous.comp (continuous_inclusion f.S_subset_dom)
  have heq : f.imageS = Set.range g := by
    ext y
    refine ⟨fun ⟨x, hx, hne, hy⟩ ↦ ⟨⟨x, hx, hne⟩, hy⟩,
      fun ⟨⟨x, hx, hne⟩, hy⟩ ↦ ⟨x, hx, hne, hy⟩⟩
  rw [heq]
  exact analyticSet_range_of_polishSpace hg

/-- The moved-point locus `S(f)` is an analytic subset of `unitInterval`. -/
theorem analyticSet_S (f : CocountableIntervalMap) : AnalyticSet f.S := by
  rw [← Subtype.range_val (s := f.S)]
  exact analyticSet_range_of_polishSpace continuous_subtype_val

/-- The fixed-point locus `E(f)` is an analytic subset of `unitInterval`. -/
theorem analyticSet_E (f : CocountableIntervalMap) : AnalyticSet f.E := by
  rw [← Subtype.range_val (s := f.E)]
  exact analyticSet_range_of_polishSpace continuous_subtype_val

/-- By Souslin's perfect-set theorem, `f[S(f)]` is either countable or of cardinality `𝔠`. -/
theorem countable_or_mk_eq_continuum_imageS (f : CocountableIntervalMap) :
    f.imageS.Countable ∨ #f.imageS = 𝔠 := by
  by_cases hcnt : f.imageS.Countable
  · exact Or.inl hcnt
  · exact Or.inr (f.analyticSet_imageS.mk_eq_continuum_of_not_countable hcnt)

/-- Characterization of when `f[S(f)]` has cardinality `𝔠` versus being countable. -/
theorem mk_imageS_eq_continuum_iff (f : CocountableIntervalMap) :
    #f.imageS = 𝔠 ↔ ¬ f.imageS.Countable := by
  refine ⟨fun h hcnt ↦ ?_, fun hnc ↦ f.analyticSet_imageS.mk_eq_continuum_of_not_countable hnc⟩
  have hle : #f.imageS ≤ ℵ₀ := hcnt.le_aleph0
  rw [h] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- If `f[S(f)]` does not have cardinality `𝔠`, then `f[S(f)]` is countable. -/
theorem countable_imageS_of_mk_ne_continuum {f : CocountableIntervalMap}
    (hne : #f.imageS ≠ 𝔠) : f.imageS.Countable := by
  rcases f.countable_or_mk_eq_continuum_imageS with hcnt | hcard
  · exact hcnt
  · exact (hne hcard).elim

/-- If `E(f)` is uncountable, it contains the range of a continuous injection from Cantor space
`ℕ → Bool`. -/
theorem exists_nat_bool_injection_of_not_countable_E {f : CocountableIntervalMap}
    (hunc : ¬ f.E.Countable) :
    ∃ c : (ℕ → Bool) → unitInterval,
      Set.range c ⊆ f.E ∧ Continuous c ∧ Injective c :=
  f.analyticSet_E.exists_nat_bool_injection_of_not_countable hunc

/-- If `f[S(f)]` is uncountable, it contains the range of a continuous injection from Cantor space
`ℕ → Bool`. -/
theorem exists_nat_bool_injection_of_not_countable_imageS {f : CocountableIntervalMap}
    (hunc : ¬ f.imageS.Countable) :
    ∃ c : (ℕ → Bool) → unitInterval,
      Set.range c ⊆ f.imageS ∧ Continuous c ∧ Injective c :=
  f.analyticSet_imageS.exists_nat_bool_injection_of_not_countable hunc

private lemma exists_nat_bool_embedding_of_analyticSet {X : Type*} [TopologicalSpace X]
    [T2Space X] {A : Set X} (hA : AnalyticSet A) (hunc : ¬ A.Countable) :
    ∃ c : (ℕ → Bool) → X, Set.range c ⊆ A ∧ Topology.IsEmbedding c := by
  obtain ⟨c, hcA, hc_cont, hc_inj⟩ := hA.exists_nat_bool_injection_of_not_countable hunc
  exact ⟨c, hcA, (hc_cont.isClosedEmbedding hc_inj).isEmbedding⟩

/-- Since `dom(f)` is an uncountable analytic subset of `unitInterval`, it contains a
topological copy of Cantor space `ℕ → Bool`. -/
theorem exists_nat_bool_embedding_of_not_countable_dom (f : CocountableIntervalMap) :
    ∃ c : (ℕ → Bool) → unitInterval,
      Set.range c ⊆ f.dom ∧ Topology.IsEmbedding c := by
  have hdom : AnalyticSet f.dom := by
    rw [← Subtype.range_val (s := f.dom)]
    exact analyticSet_range_of_polishSpace continuous_subtype_val
  exact exists_nat_bool_embedding_of_analyticSet hdom f.not_countable_dom

/-- If `S(f)` is uncountable, it contains a topological copy of Cantor space `ℕ → Bool`. -/
theorem exists_nat_bool_embedding_of_not_countable_S {f : CocountableIntervalMap}
    (hunc : ¬ f.S.Countable) :
    ∃ c : (ℕ → Bool) → unitInterval,
      Set.range c ⊆ f.S ∧ Topology.IsEmbedding c :=
  exists_nat_bool_embedding_of_analyticSet f.analyticSet_S hunc

/-- If `E(f)` is uncountable, it contains a topological copy of Cantor space `ℕ → Bool`. -/
theorem exists_nat_bool_embedding_of_not_countable_E {f : CocountableIntervalMap}
    (hunc : ¬ f.E.Countable) :
    ∃ c : (ℕ → Bool) → unitInterval,
      Set.range c ⊆ f.E ∧ Topology.IsEmbedding c :=
  exists_nat_bool_embedding_of_analyticSet f.analyticSet_E hunc

/-- If `f[S(f)]` is uncountable, it contains a topological copy of Cantor space `ℕ → Bool`. -/
theorem exists_nat_bool_embedding_of_not_countable_imageS {f : CocountableIntervalMap}
    (hunc : ¬ f.imageS.Countable) :
    ∃ c : (ℕ → Bool) → unitInterval,
      Set.range c ⊆ f.imageS ∧ Topology.IsEmbedding c :=
  exists_nat_bool_embedding_of_analyticSet f.analyticSet_imageS hunc

end CocountableIntervalMap

private lemma perfect_range_of_continuous_injective_nat_bool {X : Type*} [TopologicalSpace X]
    [T2Space X] {c : (ℕ → Bool) → X} (hcont : Continuous c) (hinj : Injective c) :
    Perfect (Set.range c) := by
  refine ⟨(isCompact_range hcont).isClosed, preperfect_iff_nhds.mpr ?_⟩
  rintro _ ⟨w, rfl⟩ U hU
  let wSeq : ℕ → ℕ → Bool := fun n ↦ Function.update w n (!w n)
  have h_tendsto : Filter.Tendsto wSeq Filter.atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr fun k ↦ tendsto_atTop_of_eventually_const (i₀ := k + 1)
      fun n (hn : k + 1 ≤ n) ↦ Function.update_of_ne (f := w) (Nat.ne_of_gt hn).symm (!w n)
  obtain ⟨n, hnU⟩ := ((hcont.tendsto w).comp h_tendsto).eventually hU |>.exists
  refine ⟨c (wSeq n), ⟨hnU, mem_range_self (wSeq n)⟩, hinj.ne fun h ↦ ?_⟩
  have h_coord : wSeq n n = w n := congrFun h n
  simp [wSeq] at h_coord

/-- A subset `B` of a topological space `X` is a Bernstein set if and only if every closed subset
of `X` contained in `B` or in `Bᶜ` is countable. -/
theorem isBernsteinSet_iff_forall_isClosed_countable {X : Type*} [TopologicalSpace X]
    {B : Set X} :
    IsBernsteinSet B ↔
      (∀ F : Set X, IsClosed F → F ⊆ B → F.Countable) ∧
        (∀ F : Set X, IsClosed F → F ⊆ Bᶜ → F.Countable) := by
  refine ⟨fun hB ↦ ⟨fun F hF hFB ↦ hB.countable_of_isClosed_of_subset hF hFB,
    fun F hF hFBc ↦ hB.compl.countable_of_isClosed_of_subset hF hFBc⟩,
    fun ⟨hsubB, hsubBc⟩ F hF hunc ↦ ⟨?_, ?_⟩⟩
  · by_contra hne
    exact hunc (hsubBc F hF fun x hxF hxB ↦ hne ⟨x, hxF, hxB⟩)
  · by_contra hne
    exact hunc (hsubB F hF fun x hxF ↦ by_contra fun hxBc ↦ hne ⟨x, hxF, hxBc⟩)

/-- In a complete metric space, any analytic set whose intersection with a Bernstein set is
countable is itself countable. -/
theorem countable_of_analyticSet_of_countable_inter {X : Type*} [MetricSpace X]
    [CompleteSpace X] {B A : Set X} (hB : IsBernsteinSet B) (hA : AnalyticSet A)
    (hcnt : (A ∩ B).Countable) : A.Countable := by
  by_contra hunc
  obtain ⟨c, hcA, hc_cont, hc_inj⟩ := hA.exists_nat_bool_injection_of_not_countable hunc
  have hperf : Perfect (Set.range c) :=
    perfect_range_of_continuous_injective_nat_bool hc_cont hc_inj
  obtain ⟨P, hdisj, hP⟩ :=
    hperf.exists_disjoint_family_isCompact_perfect_nonempty (range_nonempty c)
  choose x hx using fun z : ℕ → Bool ↦ hB.inter_perfect_nonempty (hP z).2.1 (hP z).2.2.1
  have hx_mem (z : ℕ → Bool) : x z ∈ A ∩ B :=
    ⟨hcA ((hP z).2.2.2 (hx z).1), (hx z).2⟩
  have hx_inj : Injective x := fun z₁ z₂ heq ↦ by
    by_contra hz
    exact Set.disjoint_left.mp (hdisj hz) (hx z₁).1 (heq ▸ (hx z₂).1)
  have hrange_cnt : (Set.range x).Countable :=
    hcnt.mono (range_subset_iff.mpr hx_mem)
  have huniv_cnt : (univ : Set (ℕ → Bool)).Countable :=
    (mapsTo_image x univ).countable_of_injOn hx_inj.injOn (by simpa using hrange_cnt)
  have hle : #(ℕ → Bool) ≤ ℵ₀ := by
    simpa using huniv_cnt.le_aleph0
  simp only [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_uzero,
    Cardinal.two_power_aleph0] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- If `B ⊆ unitInterval` is a Bernstein set and `f.E ∩ B` is countable, then `f.E` is
countable. -/
theorem countable_E_of_countable_inter {B : Set unitInterval}
    (hB : IsBernsteinSet B) {f : CocountableIntervalMap} (hcnt : (f.E ∩ B).Countable) :
    f.E.Countable :=
  countable_of_analyticSet_of_countable_inter hB f.analyticSet_E hcnt

/-- If `B ⊆ unitInterval` is a Bernstein set and `f.imageS ∩ B` is countable, then `f.imageS` is
countable. -/
theorem countable_imageS_of_countable_inter {B : Set unitInterval}
    (hB : IsBernsteinSet B) {f : CocountableIntervalMap} (hcnt : (f.imageS ∩ B).Countable) :
    f.imageS.Countable :=
  countable_of_analyticSet_of_countable_inter hB f.analyticSet_imageS hcnt

end Papers.arxiv_2303_08491
