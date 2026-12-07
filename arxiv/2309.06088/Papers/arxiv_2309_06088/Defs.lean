module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups",
arXiv:2309.06088 (v2), https://arxiv.org/abs/2309.06088v2. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Syndetic Sets, Precompact Open Sets, and Asymptotic Uniform Upper Densities

This module formalizes the foundational definitions and basic properties from Szilárd Gy. Révész,
"Kahane's upper density and syndetic sets in LCA groups" (`arXiv:2309.06088`):

- Compactly syndetic subsets (`Papers.arxiv_2309_06088.IsCompactAddSyndetic`) in topological
  additive structures,
  together with pointwise-sum, union-of-translates, and discrete-group characterizations bridging
  to `Set.IsAddSyndeticSet`.
- The family $\mathcal{B}_0$ of nonempty open sets with compact closure
  (`Papers.arxiv_2309_06088.IsPrecompactOpen`),
  its closure under translations, negation, and compact/precompact sums, and positivity/finiteness
  of measures on $\mathcal{B}_0$ and compact translates thereof.
- The generalized asymptotic uniform upper density $\overline{D}(\nu)$
  (`Papers.arxiv_2309_06088.auud`) and
  its set and counting-measure specializations (`Papers.arxiv_2309_06088.auudSet`,
  `Papers.arxiv_2309_06088.auudCount`).
- The finite-set asymptotic uniform upper density $\overline{\Delta}(\nu)$
  (`Papers.arxiv_2309_06088.finAuud`) and its set and counting-measure specializations
  (`Papers.arxiv_2309_06088.finAuudSet`, `Papers.arxiv_2309_06088.finAuudCount`).
- Comparison between $\overline{D}$ and $\overline{\Delta}$, monotonicity, translation invariance,
  level-set characterizations, and finite subadditivity of $\overline{D}$.

## Main declarations

- `Papers.arxiv_2309_06088.IsCompactAddSyndetic`: compactly syndetic subset predicate in a
  topological additive type.
- `Papers.arxiv_2309_06088.isCompactAddSyndetic_iff_exists_isCompact_add_eq_univ`,
  `Papers.arxiv_2309_06088.isCompactAddSyndetic_iff_exists_isCompact_iUnion_vadd`,
  `Papers.arxiv_2309_06088.isCompactAddSyndetic_of_isAddSyndeticSet`,
  `Papers.arxiv_2309_06088.isCompactAddSyndetic_iff_isAddSyndeticSet_of_discreteTopology`:
  characterizations and
  bridge to discrete additive syndeticity.
- `Papers.arxiv_2309_06088.IsPrecompactOpen`: nonempty open sets with compact closure
  ($\mathcal{B}_0$).
- `Papers.arxiv_2309_06088.auud`, `Papers.arxiv_2309_06088.auudSet`,
  `Papers.arxiv_2309_06088.auudCount`: compact-set a.u.u.d.
  $\overline{D}(\nu)$, $\overline{D}(A)$, and $\overline{D}^{\#}(S)$.
- `Papers.arxiv_2309_06088.finAuud`, `Papers.arxiv_2309_06088.finAuudSet`,
  `Papers.arxiv_2309_06088.finAuudCount`: finite-set
  a.u.u.d. $\overline{\Delta}(\nu)$, $\overline{\Delta}(A)$, and $\overline{\Delta}^{\#}(S)$.
- `Papers.arxiv_2309_06088.auud_le_finAuud`,
  `Papers.arxiv_2309_06088.finAuud_eq_auud_of_discreteTopology`:
  comparison between $\overline{D}$ and $\overline{\Delta}$ and equality on discrete groups.
- `Papers.arxiv_2309_06088.auud_add_le`, `Papers.arxiv_2309_06088.auud_sum_le`,
  `Papers.arxiv_2309_06088.auud_restrict_biUnion_le`,
  `Papers.arxiv_2309_06088.auudSet_biUnion_le`,
  `Papers.arxiv_2309_06088.auudCount_biUnion_le`: finite subadditivity of $\overline{D}$.

## Source correspondence

- `main.tex` (`arXiv:2309.06088`):
  - Section 1 / Section 6 (syndetic sets): `Papers.arxiv_2309_06088.IsCompactAddSyndetic`,
    `Papers.arxiv_2309_06088.isCompactAddSyndetic_iff_exists_isCompact_add_eq_univ`,
    `Papers.arxiv_2309_06088.isCompactAddSyndetic_iff_exists_isCompact_iUnion_vadd`.
  - Section 4 (family $\mathcal{B}_0$): `Papers.arxiv_2309_06088.IsPrecompactOpen` and its
    topological and measure API.
  - `Definition 2` (`def:compactdensity`), `Eq. (7)` (`CLdensity`):
    `Papers.arxiv_2309_06088.auud`, `Papers.arxiv_2309_06088.auudSet`,
    `Papers.arxiv_2309_06088.auudCount`.
  - `Definition 3` (`finitedensity`), `Eq. (12)` (`FLdensity`):
    `Papers.arxiv_2309_06088.finAuud`, `Papers.arxiv_2309_06088.finAuudSet`,
    `Papers.arxiv_2309_06088.finAuudCount`.
  - `Proposition 2` (`prop:densitycompari`), `Eq. (13)` (`Fd-equivalance-gen`):
    `Papers.arxiv_2309_06088.auud_le_finAuud`,
    `Papers.arxiv_2309_06088.finAuud_eq_auud_of_discreteTopology`.
  - `Lemma 6` (`l:subadditivity`): `Papers.arxiv_2309_06088.auud_add_le`,
    `Papers.arxiv_2309_06088.auud_sum_le`,
    `Papers.arxiv_2309_06088.auud_restrict_biUnion_le`,
    `Papers.arxiv_2309_06088.auudSet_biUnion_le`,
    `Papers.arxiv_2309_06088.auudCount_biUnion_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_06088

open Set MeasureTheory
open scoped ENNReal Pointwise Topology

/-! ### Syndetic sets in topological additive structures -/

section CompactAddSyndeticBasic

variable {G : Type*} [Add G] [TopologicalSpace G]

/-- A subset $S \subseteq G$ of a topological additive magma is compactly syndetic if there exists
a compact subset $K \subseteq G$ such that for every $g \in G$ there exists $k \in K$ with
$g + k \in S$. -/
@[expose] def IsCompactAddSyndetic (S : Set G) : Prop :=
  ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ k ∈ K, g + k ∈ S

/-- Definitional unfolding of `Papers.arxiv_2309_06088.IsCompactAddSyndetic`. -/
lemma isCompactAddSyndetic_def (S : Set G) :
    IsCompactAddSyndetic S = (∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ k ∈ K, g + k ∈ S) := rfl

/-- Characterization of `Papers.arxiv_2309_06088.IsCompactAddSyndetic` by its defining compact
covering condition. -/
@[simp, grind =]
lemma isCompactAddSyndetic_iff {S : Set G} :
    IsCompactAddSyndetic S ↔ ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ k ∈ K, g + k ∈ S := Iff.rfl

/-- Any superset of a compactly syndetic subset is compactly syndetic. -/
theorem IsCompactAddSyndetic.mono {S T : Set G} (hS : IsCompactAddSyndetic S) (hST : S ⊆ T) :
    IsCompactAddSyndetic T :=
  let ⟨K, hK, hcov⟩ := hS
  ⟨K, hK, fun g ↦ let ⟨k, hk, hgk⟩ := hcov g; ⟨k, hk, hST hgk⟩⟩

/-- In a nonempty topological additive magma, the universal set `Set.univ` is compactly syndetic. -/
theorem isCompactAddSyndetic_univ [Nonempty G] : IsCompactAddSyndetic (Set.univ : Set G) :=
  let ⟨g₀⟩ := ‹Nonempty G›
  ⟨{g₀}, isCompact_singleton, fun _ ↦ ⟨g₀, Set.mem_singleton g₀, Set.mem_univ _⟩⟩

/-- In a nonempty topological additive magma, the empty set is not compactly syndetic. -/
theorem not_isCompactAddSyndetic_empty [Nonempty G] : ¬ IsCompactAddSyndetic (∅ : Set G) :=
  let ⟨g₀⟩ := ‹Nonempty G›
  fun ⟨_, _, hcov⟩ ↦ let ⟨_, _, hmem⟩ := hcov g₀; hmem

end CompactAddSyndeticBasic

section CompactAddSyndeticGroupNoTop

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- In an additive abelian group with a topology, a subset $S \subseteq G$ is compactly syndetic
if and only if $\bigcup_{k \in K} (-k +ᵥ S) = G$ for some compact subset $K \subseteq G$. -/
theorem isCompactAddSyndetic_iff_exists_isCompact_iUnion_vadd {S : Set G} :
    IsCompactAddSyndetic S ↔ ∃ K : Set G, IsCompact K ∧ (⋃ k ∈ K, (-k +ᵥ S)) = Set.univ := by
  rw [isCompactAddSyndetic_iff]
  refine exists_congr fun K ↦ and_congr_right fun _ ↦ ?_
  rw [Set.eq_univ_iff_forall]
  refine forall_congr' fun g ↦ ?_
  simp only [Set.mem_iUnion, exists_prop, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg,
    vadd_eq_add, add_comm]

/-- Every discretely additively syndetic subset (`Set.IsAddSyndeticSet`) of an additive abelian
group with a topology is compactly syndetic (`Papers.arxiv_2309_06088.IsCompactAddSyndetic`). -/
theorem isCompactAddSyndetic_of_isAddSyndeticSet {S : Set G} (hS : IsAddSyndeticSet S) :
    IsCompactAddSyndetic S := by
  obtain ⟨F, hF⟩ := isAddSyndeticSet_iff.mp hS
  refine ⟨F, F.finite_toSet.isCompact, fun g ↦ ?_⟩
  obtain ⟨t, ht, htg⟩ := hF g
  exact ⟨t, ht, by rwa [add_comm]⟩

/-- On a discrete additive abelian group, compact syndeticity coincides with discrete additive
syndeticity (`Set.IsAddSyndeticSet`). -/
theorem isCompactAddSyndetic_iff_isAddSyndeticSet_of_discreteTopology [DiscreteTopology G]
    {S : Set G} : IsCompactAddSyndetic S ↔ IsAddSyndeticSet S := by
  refine ⟨fun hS ↦ ?_, isCompactAddSyndetic_of_isAddSyndeticSet⟩
  obtain ⟨K, hK, hcov⟩ := isCompactAddSyndetic_iff.mp hS
  have hfin : K.Finite := hK.finite_of_discrete
  refine isAddSyndeticSet_iff.mpr ⟨hfin.toFinset, fun g ↦ ?_⟩
  obtain ⟨k, hk, hgk⟩ := hcov g
  exact ⟨k, hfin.mem_toFinset.mpr hk, by rwa [add_comm]⟩

end CompactAddSyndeticGroupNoTop

section CompactAddSyndeticGroup

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- In a topological additive abelian group $G$, a subset $S \subseteq G$ is compactly syndetic if
and only if there exists a compact set $K \subseteq G$ with $S + K = G$. -/
theorem isCompactAddSyndetic_iff_exists_isCompact_add_eq_univ {S : Set G} :
    IsCompactAddSyndetic S ↔ ∃ K : Set G, IsCompact K ∧ S + K = Set.univ := by
  constructor
  · rintro ⟨K, hK, hcov⟩
    refine ⟨-K, hK.neg, Set.eq_univ_iff_forall.mpr fun g ↦ ?_⟩
    obtain ⟨k, hk, hgk⟩ := hcov g
    exact ⟨g + k, hgk, -k, Set.neg_mem_neg.mpr hk, add_neg_cancel_right g k⟩
  · rintro ⟨K, hK, hsum⟩
    refine ⟨-K, hK.neg, fun g ↦ ?_⟩
    have hg : g ∈ S + K := by rw [hsum]; exact Set.mem_univ g
    obtain ⟨s, hs, k, hk, hsk⟩ := Set.mem_add.mp hg
    refine ⟨-k, Set.neg_mem_neg.mpr hk, ?_⟩
    have hEq : g + -k = s := by rw [← hsk, add_neg_cancel_right]
    rw [hEq]
    exact hs

/-- If finitely many translates of $S$ cover a topological additive abelian group $G$, i.e.,
$S + F = G$ for some finite set $F$, then $S$ is compactly syndetic. -/
theorem isCompactAddSyndetic_of_exists_finset_add_eq_univ {S : Set G}
    (h : ∃ F : Finset G, S + (F : Set G) = Set.univ) : IsCompactAddSyndetic S := by
  obtain ⟨F, hF⟩ := h
  exact isCompactAddSyndetic_iff_exists_isCompact_add_eq_univ.mpr ⟨F, F.finite_toSet.isCompact, hF⟩

end CompactAddSyndeticGroup

/-! ### The family $\mathcal{B}_0$ of nonempty precompact open sets -/

section PrecompactOpenBasic

variable {G : Type*} [TopologicalSpace G]

/-- A subset $V \subseteq G$ belongs to the family $\mathcal{B}_0$ of precompact open sets if it is
open, nonempty, and has compact closure. -/
@[expose] def IsPrecompactOpen (V : Set G) : Prop :=
  IsOpen V ∧ V.Nonempty ∧ IsCompact (closure V)

/-- Definitional unfolding of `Papers.arxiv_2309_06088.IsPrecompactOpen`. -/
lemma isPrecompactOpen_def (V : Set G) :
    IsPrecompactOpen V = (IsOpen V ∧ V.Nonempty ∧ IsCompact (closure V)) := rfl

/-- Characterization of `Papers.arxiv_2309_06088.IsPrecompactOpen` by openness, nonemptiness,
and compact closure. -/
@[simp, grind =]
lemma isPrecompactOpen_iff {V : Set G} :
    IsPrecompactOpen V ↔ IsOpen V ∧ V.Nonempty ∧ IsCompact (closure V) := Iff.rfl

/-- A precompact open set is open. -/
lemma IsPrecompactOpen.isOpen {V : Set G} (hV : IsPrecompactOpen V) : IsOpen V := hV.1

/-- A precompact open set is nonempty. -/
lemma IsPrecompactOpen.nonempty {V : Set G} (hV : IsPrecompactOpen V) : V.Nonempty := hV.2.1

/-- A precompact open set has compact closure. -/
lemma IsPrecompactOpen.isCompact_closure {V : Set G} (hV : IsPrecompactOpen V) :
    IsCompact (closure V) := hV.2.2

/-- Every precompact open set is Borel measurable. -/
lemma IsPrecompactOpen.measurableSet [MeasurableSpace G] [BorelSpace G] {V : Set G}
    (hV : IsPrecompactOpen V) : MeasurableSet V :=
  hV.isOpen.measurableSet

/-- Every precompact open set has positive measure under an open-positive measure. -/
lemma IsPrecompactOpen.measure_pos [MeasurableSpace G] {μ : MeasureTheory.Measure G}
    [μ.IsOpenPosMeasure] {V : Set G} (hV : IsPrecompactOpen V) : 0 < μ V :=
  hV.isOpen.measure_pos μ hV.nonempty

/-- Every precompact open set has finite measure under a measure finite on compact sets. -/
lemma IsPrecompactOpen.measure_lt_top [MeasurableSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] {V : Set G} (hV : IsPrecompactOpen V) :
    μ V < ⊤ :=
  lt_of_le_of_lt (MeasureTheory.measure_mono subset_closure) hV.isCompact_closure.measure_lt_top

/-- Every precompact open set has nonzero measure under an open-positive measure. -/
lemma IsPrecompactOpen.measure_ne_zero [MeasurableSpace G] {μ : MeasureTheory.Measure G}
    [μ.IsOpenPosMeasure] {V : Set G} (hV : IsPrecompactOpen V) : μ V ≠ 0 :=
  hV.measure_pos.ne'

/-- Every precompact open set has measure different from $\infty$ under a measure finite on
compact sets. -/
lemma IsPrecompactOpen.measure_ne_top [MeasurableSpace G] {μ : MeasureTheory.Measure G}
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] {V : Set G} (hV : IsPrecompactOpen V) :
    μ V ≠ ⊤ :=
  hV.measure_lt_top.ne

/-- In a weakly locally compact Hausdorff space, every point has a precompact open neighborhood. -/
theorem exists_isPrecompactOpen_mem_nhds [WeaklyLocallyCompactSpace G] [T2Space G] (x : G) :
    ∃ V : Set G, IsPrecompactOpen V ∧ x ∈ V := by
  obtain ⟨K, hKc, hKmem⟩ := exists_compact_mem_nhds x
  obtain ⟨V, hVK, hVo, hxV⟩ := mem_nhds_iff.mp hKmem
  refine ⟨V, ⟨hVo, ⟨x, hxV⟩, ?_⟩, hxV⟩
  exact hKc.of_isClosed_subset isClosed_closure (closure_minimal hVK hKc.isClosed)

end PrecompactOpenBasic

section PrecompactOpenGroup

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

/-- Translates of a precompact open set are precompact open. -/
theorem IsPrecompactOpen.vadd {V : Set G} (hV : IsPrecompactOpen V) (x : G) :
    IsPrecompactOpen (x +ᵥ V) := by
  refine ⟨hV.isOpen.vadd x, hV.nonempty.vadd_set, ?_⟩
  have hcl : closure (x +ᵥ V) = x +ᵥ closure V :=
    (Homeomorph.addLeft x).image_closure V |>.symm
  rw [hcl]
  exact hV.isCompact_closure.vadd x

/-- The negation of a precompact open set is precompact open. -/
theorem IsPrecompactOpen.neg {V : Set G} (hV : IsPrecompactOpen V) : IsPrecompactOpen (-V) := by
  refine ⟨hV.isOpen.neg, hV.nonempty.neg, ?_⟩
  rw [← neg_closure]
  exact hV.isCompact_closure.neg

/-- In a Hausdorff topological additive abelian group, the Minkowski sum of a nonempty compact set
on the left and a precompact open set on the right is precompact open. -/
theorem IsPrecompactOpen.add_isCompact_left [T2Space G] {C V : Set G} (hC : IsCompact C)
    (hCne : C.Nonempty) (hV : IsPrecompactOpen V) : IsPrecompactOpen (C + V) := by
  refine ⟨hV.isOpen.add_left, hCne.add hV.nonempty, ?_⟩
  have hKc : IsCompact (C + closure V) := hC.add hV.isCompact_closure
  have hsub : closure (C + V) ⊆ C + closure V :=
    closure_minimal (Set.add_subset_add_left subset_closure) hKc.isClosed
  exact hKc.of_isClosed_subset isClosed_closure hsub

/-- In a Hausdorff topological additive abelian group, the Minkowski sum of a precompact open set
on the left and a nonempty compact set on the right is precompact open. -/
theorem IsPrecompactOpen.add_isCompact_right [T2Space G] {V C : Set G} (hV : IsPrecompactOpen V)
    (hC : IsCompact C) (hCne : C.Nonempty) : IsPrecompactOpen (V + C) := by
  rw [add_comm]
  exact hV.add_isCompact_left hC hCne

/-- In a Hausdorff topological additive abelian group, the sum of two precompact open sets is
precompact open. -/
theorem IsPrecompactOpen.add [T2Space G] {V W : Set G} (hV : IsPrecompactOpen V)
    (hW : IsPrecompactOpen W) : IsPrecompactOpen (V + W) := by
  refine ⟨hW.isOpen.add_left, hV.nonempty.add hW.nonempty, ?_⟩
  have hKc : IsCompact (closure V + closure W) := hV.isCompact_closure.add hW.isCompact_closure
  have hsub : closure (V + W) ⊆ closure V + closure W :=
    closure_minimal (Set.add_subset_add subset_closure subset_closure) hKc.isClosed
  exact hKc.of_isClosed_subset isClosed_closure hsub

/-- In a Hausdorff topological additive abelian group, the difference of two precompact open sets
is precompact open. -/
theorem IsPrecompactOpen.sub [T2Space G] {V W : Set G} (hV : IsPrecompactOpen V)
    (hW : IsPrecompactOpen W) : IsPrecompactOpen (V - W) := by
  rw [sub_eq_add_neg]
  exact hV.add hW.neg

/-- For a nonempty compact set $C$ and a precompact open set $V$, the sum $C + V$ has positive
measure under an open-positive measure. -/
lemma IsPrecompactOpen.measure_add_pos [T2Space G] [MeasurableSpace G] {μ : MeasureTheory.Measure G}
    [μ.IsOpenPosMeasure] {C V : Set G} (hC : IsCompact C) (hCne : C.Nonempty)
    (hV : IsPrecompactOpen V) : 0 < μ (C + V) :=
  (hV.add_isCompact_left hC hCne).measure_pos

/-- For a nonempty compact set $C$ and a precompact open set $V$, the sum $C + V$ has finite
measure under a measure finite on compact sets. -/
lemma IsPrecompactOpen.measure_add_lt_top [T2Space G] [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [MeasureTheory.IsFiniteMeasureOnCompacts μ] {C V : Set G}
    (hC : IsCompact C) (hCne : C.Nonempty) (hV : IsPrecompactOpen V) : μ (C + V) < ⊤ :=
  (hV.add_isCompact_left hC hCne).measure_lt_top

/-- For a nonempty compact set $C$ and a precompact open set $V$, the sum $C + V$ has nonzero
measure under an open-positive measure. -/
lemma IsPrecompactOpen.measure_add_ne_zero [T2Space G] [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [μ.IsOpenPosMeasure] {C V : Set G} (hC : IsCompact C)
    (hCne : C.Nonempty) (hV : IsPrecompactOpen V) : μ (C + V) ≠ 0 :=
  (hV.measure_add_pos hC hCne).ne'

/-- For a nonempty compact set $C$ and a precompact open set $V$, the sum $C + V$ has measure
different from $\infty$ under a measure finite on compact sets. -/
lemma IsPrecompactOpen.measure_add_ne_top [T2Space G] [MeasurableSpace G]
    {μ : MeasureTheory.Measure G} [MeasureTheory.IsFiniteMeasureOnCompacts μ] {C V : Set G}
    (hC : IsCompact C) (hCne : C.Nonempty) (hV : IsPrecompactOpen V) : μ (C + V) ≠ ⊤ :=
  (hV.measure_add_lt_top hC hCne).ne

end PrecompactOpenGroup

/-! ### Generalized asymptotic uniform upper densities $\overline{D}$ and $\overline{\Delta}$ -/

section DensityDefs

variable {G : Type*} [Add G] [TopologicalSpace G] [MeasurableSpace G]

/-- The generalized asymptotic uniform upper density $\overline{D}(\nu)$ of a measure $\nu$ with
respect to a reference measure $\mu$:
$$\overline{D}(\nu) := \inf_{\substack{C \Subset G \\ C \neq \emptyset}}
  \sup_{V \in \mathcal{B}_0} \frac{\nu(V)}{\mu(C + V)}.$$ -/
@[expose] noncomputable def auud (μ ν : Measure G) : ℝ≥0∞ :=
  ⨅ (C : Set G) (_ : IsCompact C) (_ : C.Nonempty),
    ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (C + V)

/-- The asymptotic uniform upper density $\overline{D}(A) := \overline{D}(\mu|_A)$ of a subset
$A \subseteq G$ with respect to the restriction of $\mu$ to $A$. -/
@[expose] noncomputable def auudSet (μ : Measure G) (A : Set G) : ℝ≥0∞ :=
  auud μ (μ.restrict A)

/-- The counting-measure asymptotic uniform upper density
$\overline{D}^{\#}(S) := \overline{D}(\#|_{S})$ of a subset $S \subseteq G$ with respect to the
reference measure $\mu$. -/
@[expose] noncomputable def auudCount (μ : Measure G) (S : Set G) : ℝ≥0∞ :=
  auud μ (Measure.count.restrict S)

/-- The finite-set asymptotic uniform upper density $\overline{\Delta}(\nu)$ of a measure $\nu$
with respect to a reference measure $\mu$:
$$\overline{\Delta}(\nu) := \inf_{\substack{F \subseteq G \text{ finite} \\ F \neq \emptyset}}
  \sup_{V \in \mathcal{B}_0} \frac{\nu(V)}{\mu(F + V)}.$$ -/
@[expose] noncomputable def finAuud (μ ν : Measure G) : ℝ≥0∞ :=
  ⨅ (F : Finset G) (_ : F.Nonempty),
    ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ ((F : Set G) + V)

/-- The finite-set asymptotic uniform upper density
$\overline{\Delta}(A) := \overline{\Delta}(\mu|_A)$ of a subset $A \subseteq G$. -/
@[expose] noncomputable def finAuudSet (μ : Measure G) (A : Set G) : ℝ≥0∞ :=
  finAuud μ (μ.restrict A)

/-- The finite-set counting-measure asymptotic uniform upper density
$\overline{\Delta}^{\#}(S) := \overline{\Delta}(\#|_{S})$ of a subset $S \subseteq G$. -/
@[expose] noncomputable def finAuudCount (μ : Measure G) (S : Set G) : ℝ≥0∞ :=
  finAuud μ (Measure.count.restrict S)

/-- Definitional unfolding of `Papers.arxiv_2309_06088.auud`. -/
lemma auud_def (μ ν : Measure G) :
    auud μ ν = ⨅ (C : Set G) (_ : IsCompact C) (_ : C.Nonempty),
      ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (C + V) := rfl

/-- Definitional unfolding of `Papers.arxiv_2309_06088.auudSet`. -/
lemma auudSet_def (μ : Measure G) (A : Set G) :
    auudSet μ A = auud μ (μ.restrict A) := rfl

/-- Definitional unfolding of `Papers.arxiv_2309_06088.auudCount`. -/
lemma auudCount_def (μ : Measure G) (S : Set G) :
    auudCount μ S = auud μ (Measure.count.restrict S) := rfl

/-- Definitional unfolding of `Papers.arxiv_2309_06088.finAuud`. -/
lemma finAuud_def (μ ν : Measure G) :
    finAuud μ ν = ⨅ (F : Finset G) (_ : F.Nonempty),
      ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ ((F : Set G) + V) := rfl

/-- Definitional unfolding of `Papers.arxiv_2309_06088.finAuudSet`. -/
lemma finAuudSet_def (μ : Measure G) (A : Set G) :
    finAuudSet μ A = finAuud μ (μ.restrict A) := rfl

/-- Definitional unfolding of `Papers.arxiv_2309_06088.finAuudCount`. -/
lemma finAuudCount_def (μ : Measure G) (S : Set G) :
    finAuudCount μ S = finAuud μ (Measure.count.restrict S) := rfl

/-- Dropping the nonemptiness constraint on compact sets $C \Subset G$ in the infimum defining
`Papers.arxiv_2309_06088.auud` leaves the value unchanged whenever $G$ is nonempty. -/
theorem auud_eq_iInf_isCompact [Nonempty G] (μ ν : Measure G) :
    auud μ ν =
      ⨅ (C : Set G) (_ : IsCompact C),
        ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (C + V) := by
  rw [auud_def]
  apply le_antisymm
  · refine le_iInf fun C ↦ le_iInf fun hC ↦ ?_
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · by_cases hzero : ∀ V : Set G, IsPrecompactOpen V → ν V = 0
      · have hle : ∀ C' : Set G, IsCompact C' → C'.Nonempty →
            (⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (C' + V)) = 0 := by
          intro C' _ _
          simp only [ENNReal.iSup_eq_zero]
          intro V hV
          simp [hzero V hV]
        obtain ⟨g₀⟩ := ‹Nonempty G›
        calc
          (⨅ (C : Set G) (_ : IsCompact C) (_ : C.Nonempty),
              ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (C + V))
            ≤ ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ ({g₀} + V) :=
            iInf_le_of_le {g₀} (iInf_le_of_le isCompact_singleton
              (iInf_le _ (Set.singleton_nonempty g₀)))
          _ = 0 := hle {g₀} isCompact_singleton (Set.singleton_nonempty g₀)
          _ ≤ ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (∅ + V) := zero_le
      · push Not at hzero
        obtain ⟨V, hV, hνV⟩ := hzero
        have htop : (⨆ (W : Set G) (_ : IsPrecompactOpen W), ν W / μ (∅ + W)) = ⊤ := by
          refine top_unique ?_
          calc
            ⊤ = ν V / μ (∅ + V) := by
              rw [Set.empty_add, measure_empty, ENNReal.div_zero hνV]
            _ ≤ ⨆ (W : Set G) (_ : IsPrecompactOpen W), ν W / μ (∅ + W) :=
              le_iSup_of_le V (le_iSup (fun _ : IsPrecompactOpen V ↦ ν V / μ (∅ + V)) hV)
        rw [htop]
        exact le_top
    · exact iInf_le_of_le C (iInf_le_of_le hC (iInf_le _ hCne))
  · exact le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun _ ↦
      iInf_le_of_le C (iInf_le _ hC)

/-- Equivalence of `Papers.arxiv_2309_06088.finAuud` with the infimum over nonempty finite sets
`F : Set G`. -/
theorem finAuud_eq_iInf_finite (μ ν : Measure G) :
    finAuud μ ν =
      ⨅ (F : Set G) (_ : F.Finite) (_ : F.Nonempty),
        ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (F + V) := by
  rw [finAuud_def]
  apply le_antisymm
  · refine le_iInf fun F ↦ le_iInf fun hF ↦ le_iInf fun hFne ↦ ?_
    have hne : hF.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := hFne
      exact ⟨x, hF.mem_toFinset.mpr hx⟩
    have hcoe : (hF.toFinset : Set G) = F := hF.coe_toFinset
    calc
      (⨅ (s : Finset G) (_ : s.Nonempty),
          ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ ((s : Set G) + V))
        ≤ ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ ((hF.toFinset : Set G) + V) :=
        iInf_le_of_le hF.toFinset (iInf_le _ hne)
      _ = ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (F + V) := by rw [hcoe]
  · refine le_iInf fun F ↦ le_iInf fun hFne ↦ ?_
    exact iInf_le_of_le (F : Set G) (iInf_le_of_le F.finite_toSet
      (iInf_le _ (Finset.coe_nonempty.mpr hFne)))

/-- Dropping the nonemptiness constraint on finite sets in `Papers.arxiv_2309_06088.finAuud`
leaves the value
unchanged whenever $G$ is nonempty. -/
theorem finAuud_eq_iInf_finset [Nonempty G] (μ ν : Measure G) :
    finAuud μ ν =
      ⨅ (F : Finset G),
        ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ ((F : Set G) + V) := by
  rw [finAuud_def]
  apply le_antisymm
  · refine le_iInf fun F ↦ ?_
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · by_cases hzero : ∀ V : Set G, IsPrecompactOpen V → ν V = 0
      · obtain ⟨g₀⟩ := ‹Nonempty G›
        calc
          (⨅ (F : Finset G) (_ : F.Nonempty),
              ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ ((F : Set G) + V))
            ≤ ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (({g₀} : Finset G) + V) :=
            iInf_le_of_le {g₀} (iInf_le _ (Finset.singleton_nonempty g₀))
          _ = 0 := by
            simp only [ENNReal.iSup_eq_zero]
            intro V hV
            simp [hzero V hV]
          _ ≤ ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (((∅ : Finset G) : Set G) + V) :=
            zero_le
      · push Not at hzero
        obtain ⟨V, hV, hνV⟩ := hzero
        have htop :
            (⨆ (W : Set G) (_ : IsPrecompactOpen W),
              ν W / μ (((∅ : Finset G) : Set G) + W)) = ⊤ := by
          refine top_unique ?_
          calc
            ⊤ = ν V / μ (((∅ : Finset G) : Set G) + V) := by
              rw [Finset.coe_empty, Set.empty_add, measure_empty, ENNReal.div_zero hνV]
            _ ≤ ⨆ (W : Set G) (_ : IsPrecompactOpen W),
                  ν W / μ (((∅ : Finset G) : Set G) + W) :=
              le_iSup_of_le V
                (le_iSup (fun _ : IsPrecompactOpen V ↦
                  ν V / μ (((∅ : Finset G) : Set G) + V)) hV)
        rw [htop]
        exact le_top
    · exact iInf_le_of_le F (iInf_le _ hFne)
  · exact le_iInf fun F ↦ le_iInf fun _ ↦ iInf_le _ F

/-- Dropping the nonemptiness constraint on finite subsets `F : Set G` in
`Papers.arxiv_2309_06088.finAuud`
leaves the value unchanged whenever $G$ is nonempty. -/
theorem finAuud_eq_iInf_finite_all [Nonempty G] (μ ν : Measure G) :
    finAuud μ ν =
      ⨅ (F : Set G) (_ : F.Finite),
        ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (F + V) := by
  rw [finAuud_eq_iInf_finset]
  apply le_antisymm
  · refine le_iInf fun F ↦ le_iInf fun hF ↦ ?_
    have hcoe : (hF.toFinset : Set G) = F := hF.coe_toFinset
    simpa only [hcoe] using
      iInf_le (fun s : Finset G ↦
        ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ ((s : Set G) + V)) hF.toFinset
  · exact le_iInf fun F ↦ iInf_le_of_le (F : Set G) (iInf_le _ F.finite_toSet)

/-! ### Comparison between $\overline{D}$ and $\overline{\Delta}$ -/

/-- Because every finite set is compact, the compact-set asymptotic uniform upper density is
bounded above by the finite-set asymptotic uniform upper density:
$\overline{D}(\nu) \le \overline{\Delta}(\nu)$. -/
theorem auud_le_finAuud (μ ν : Measure G) : auud μ ν ≤ finAuud μ ν := by
  rw [auud_def, finAuud_def]
  exact le_iInf fun F ↦ le_iInf fun hFne ↦
    iInf_le_of_le (F : Set G) (iInf_le_of_le F.finite_toSet.isCompact
      (iInf_le _ (Finset.coe_nonempty.mpr hFne)))

/-- For any subset $A \subseteq G$, $\overline{D}(A) \le \overline{\Delta}(A)$. -/
theorem auudSet_le_finAuudSet (μ : Measure G) (A : Set G) :
    auudSet μ A ≤ finAuudSet μ A :=
  auud_le_finAuud μ (μ.restrict A)

/-- For any subset $S \subseteq G$, $\overline{D}^{\#}(S) \le \overline{\Delta}^{\#}(S)$. -/
theorem auudCount_le_finAuudCount (μ : Measure G) (S : Set G) :
    auudCount μ S ≤ finAuudCount μ S :=
  auud_le_finAuud μ (Measure.count.restrict S)

/-- On a discrete topological space, compact subsets are exactly finite subsets, so
$\overline{\Delta}(\nu) = \overline{D}(\nu)$. -/
theorem finAuud_eq_auud_of_discreteTopology [DiscreteTopology G] (μ ν : Measure G) :
    finAuud μ ν = auud μ ν := by
  apply le_antisymm
  · rw [finAuud_eq_iInf_finite, auud_def]
    exact le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hCne ↦
      iInf_le_of_le C (iInf_le_of_le hC.finite_of_discrete (iInf_le _ hCne))
  · exact auud_le_finAuud μ ν

/-- On a discrete topological space, $\overline{\Delta}(A) = \overline{D}(A)$ for every subset
$A \subseteq G$. -/
theorem finAuudSet_eq_auudSet_of_discreteTopology [DiscreteTopology G] (μ : Measure G)
    (A : Set G) : finAuudSet μ A = auudSet μ A :=
  finAuud_eq_auud_of_discreteTopology μ (μ.restrict A)

/-- On a discrete topological space, $\overline{\Delta}^{\#}(S) = \overline{D}^{\#}(S)$ for every
subset $S \subseteq G$. -/
theorem finAuudCount_eq_auudCount_of_discreteTopology [DiscreteTopology G] (μ : Measure G)
    (S : Set G) : finAuudCount μ S = auudCount μ S :=
  finAuud_eq_auud_of_discreteTopology μ (Measure.count.restrict S)

/-! ### Monotonicity, zero values, and level-set characterizations -/

/-- `Papers.arxiv_2309_06088.auud` is monotone in the measured measure $\nu$. -/
theorem auud_mono {μ ν₁ ν₂ : Measure G} (h : ν₁ ≤ ν₂) : auud μ ν₁ ≤ auud μ ν₂ := by
  rw [auud_def, auud_def]
  exact iInf_mono fun C ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    iSup_mono fun V ↦ iSup_mono fun _ ↦ ENNReal.div_le_div_right (h V) _

/-- `Papers.arxiv_2309_06088.finAuud` is monotone in the measured measure $\nu$. -/
theorem finAuud_mono {μ ν₁ ν₂ : Measure G} (h : ν₁ ≤ ν₂) : finAuud μ ν₁ ≤ finAuud μ ν₂ := by
  rw [finAuud_def, finAuud_def]
  exact iInf_mono fun F ↦ iInf_mono fun _ ↦
    iSup_mono fun V ↦ iSup_mono fun _ ↦ ENNReal.div_le_div_right (h V) _

/-- `Papers.arxiv_2309_06088.auudSet` is monotone under set inclusion. -/
theorem auudSet_mono (μ : Measure G) {A B : Set G} (h : A ⊆ B) :
    auudSet μ A ≤ auudSet μ B :=
  auud_mono (Measure.restrict_mono h le_rfl)

/-- `Papers.arxiv_2309_06088.finAuudSet` is monotone under set inclusion. -/
theorem finAuudSet_mono (μ : Measure G) {A B : Set G} (h : A ⊆ B) :
    finAuudSet μ A ≤ finAuudSet μ B :=
  finAuud_mono (Measure.restrict_mono h le_rfl)

/-- `Papers.arxiv_2309_06088.auudCount` is monotone under set inclusion. -/
theorem auudCount_mono (μ : Measure G) {S T : Set G} (h : S ⊆ T) :
    auudCount μ S ≤ auudCount μ T :=
  auud_mono (Measure.restrict_mono h le_rfl)

/-- `Papers.arxiv_2309_06088.finAuudCount` is monotone under set inclusion. -/
theorem finAuudCount_mono (μ : Measure G) {S T : Set G} (h : S ⊆ T) :
    finAuudCount μ S ≤ finAuudCount μ T :=
  finAuud_mono (Measure.restrict_mono h le_rfl)

/-- In a nonempty topological additive magma, the zero measure has $\overline{D}(0) = 0$. -/
@[simp]
theorem auud_zero [Nonempty G] (μ : Measure G) : auud μ 0 = 0 := by
  rw [auud_def]
  obtain ⟨g₀⟩ := ‹Nonempty G›
  refine le_antisymm ?_ zero_le
  refine iInf_le_of_le {g₀} (iInf_le_of_le isCompact_singleton
    (iInf_le_of_le (Set.singleton_nonempty g₀) ?_))
  simp

/-- In a nonempty topological additive magma, the zero measure has $\overline{\Delta}(0) = 0$. -/
@[simp]
theorem finAuud_zero [Nonempty G] (μ : Measure G) : finAuud μ 0 = 0 := by
  rw [finAuud_def]
  obtain ⟨g₀⟩ := ‹Nonempty G›
  refine le_antisymm ?_ zero_le
  refine iInf_le_of_le {g₀} (iInf_le_of_le (Finset.singleton_nonempty g₀) ?_)
  simp

/-- In a nonempty topological additive magma, $\overline{D}(\emptyset) = 0$. -/
@[simp]
theorem auudSet_empty [Nonempty G] (μ : Measure G) : auudSet μ ∅ = 0 := by
  rw [auudSet_def, Measure.restrict_empty, auud_zero]

/-- In a nonempty topological additive magma, $\overline{\Delta}(\emptyset) = 0$. -/
@[simp]
theorem finAuudSet_empty [Nonempty G] (μ : Measure G) : finAuudSet μ ∅ = 0 := by
  rw [finAuudSet_def, Measure.restrict_empty, finAuud_zero]

/-- In a nonempty topological additive magma, $\overline{D}^{\#}(\emptyset) = 0$. -/
@[simp]
theorem auudCount_empty [Nonempty G] (μ : Measure G) : auudCount μ ∅ = 0 := by
  rw [auudCount_def, Measure.restrict_empty, auud_zero]

/-- In a nonempty topological additive magma, $\overline{\Delta}^{\#}(\emptyset) = 0$. -/
@[simp]
theorem finAuudCount_empty [Nonempty G] (μ : Measure G) : finAuudCount μ ∅ = 0 := by
  rw [finAuudCount_def, Measure.restrict_empty, finAuud_zero]

/-- Upper bound criterion for `Papers.arxiv_2309_06088.auud`: if a nonempty compact set $C$
witnesses
$\nu(V) / \mu(C + V) \le c$ for every $V \in \mathcal{B}_0$, then $\overline{D}(\nu) \le c$. -/
theorem auud_le_of_isCompact_nonempty {μ ν : Measure G} {C : Set G} {c : ℝ≥0∞}
    (hC : IsCompact C) (hCne : C.Nonempty)
    (h : ∀ V : Set G, IsPrecompactOpen V → ν V / μ (C + V) ≤ c) :
    auud μ ν ≤ c := by
  rw [auud_def]
  exact iInf_le_of_le C (iInf_le_of_le hC (iInf_le_of_le hCne
    (iSup_le fun V ↦ iSup_le (h V))))

/-- Lower bound criterion for `Papers.arxiv_2309_06088.auud`: if for every nonempty compact set
$C$ we have
$c \le \sup_{V \in \mathcal{B}_0} \nu(V) / \mu(C + V)$, then $c \le \overline{D}(\nu)$. -/
theorem le_auud_of_forall_isCompact_nonempty {μ ν : Measure G} {c : ℝ≥0∞}
    (h : ∀ C : Set G, IsCompact C → C.Nonempty →
      c ≤ ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (C + V)) :
    c ≤ auud μ ν := by
  rw [auud_def]
  exact le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf (h C hC)

/-- If $\overline{D}(\nu) < c$, then there exists a nonempty compact set $C \Subset G$ such that
$\nu(V) / \mu(C + V) \le c$ for every $V \in \mathcal{B}_0$. -/
theorem exists_isCompact_nonempty_forall_le_of_auud_lt {μ ν : Measure G} {c : ℝ≥0∞}
    (h : auud μ ν < c) :
    ∃ C : Set G, IsCompact C ∧ C.Nonempty ∧
      ∀ V : Set G, IsPrecompactOpen V → ν V / μ (C + V) ≤ c := by
  rw [auud_def, iInf_lt_iff] at h
  obtain ⟨C, h⟩ := h
  rw [iInf_lt_iff] at h
  obtain ⟨hC, h⟩ := h
  rw [iInf_lt_iff] at h
  obtain ⟨hCne, h⟩ := h
  refine ⟨C, hC, hCne, fun V hV ↦ ?_⟩
  exact le_trans (le_iSup_of_le V (le_iSup (fun _ : IsPrecompactOpen V ↦ ν V / μ (C + V)) hV))
    h.le

/-- If $\tau < \overline{D}(\nu)$, then for every nonempty compact set $C \Subset G$ there exists
$V \in \mathcal{B}_0$ with $\tau \cdot \mu(C + V) < \nu(V)$. -/
theorem exists_isPrecompactOpen_mul_lt_of_lt_auud {μ ν : Measure G} {τ : ℝ≥0∞}
    (hτ : τ < auud μ ν) {C : Set G} (hC : IsCompact C) (hCne : C.Nonempty) :
    ∃ V : Set G, IsPrecompactOpen V ∧ τ * μ (C + V) < ν V := by
  have hsup : τ < ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (C + V) := by
    refine lt_of_lt_of_le hτ ?_
    rw [auud_def]
    exact iInf_le_of_le C (iInf_le_of_le hC (iInf_le _ hCne))
  rw [lt_iSup_iff] at hsup
  obtain ⟨V, hsup⟩ := hsup
  rw [lt_iSup_iff] at hsup
  obtain ⟨hV, hdiv⟩ := hsup
  refine ⟨V, hV, ?_⟩
  by_cases hμ0 : μ (C + V) = 0
  · rw [hμ0, mul_zero]
    by_contra h0
    have hν0 : ν V = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hν0, ENNReal.zero_div] at hdiv
    exact not_lt_zero hdiv
  · by_cases hμtop : μ (C + V) = ⊤
    · rw [hμtop, ENNReal.div_top] at hdiv
      exact (not_lt_zero hdiv).elim
    · rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hμ0) (Or.inl hμtop)] at hdiv

/-- If $\tau < \overline{\Delta}(\nu)$, then for every nonempty finite set $F \subseteq G$ there
exists $V \in \mathcal{B}_0$ with $\tau \cdot \mu(F + V) < \nu(V)$. -/
theorem exists_isPrecompactOpen_mul_lt_of_lt_finAuud {μ ν : Measure G} {τ : ℝ≥0∞}
    (hτ : τ < finAuud μ ν) {F : Finset G} (hFne : F.Nonempty) :
    ∃ V : Set G, IsPrecompactOpen V ∧ τ * μ ((F : Set G) + V) < ν V := by
  have hsup : τ < ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ ((F : Set G) + V) := by
    refine lt_of_lt_of_le hτ ?_
    rw [finAuud_def]
    exact iInf_le_of_le F (iInf_le _ hFne)
  rw [lt_iSup_iff] at hsup
  obtain ⟨V, hsup⟩ := hsup
  rw [lt_iSup_iff] at hsup
  obtain ⟨hV, hdiv⟩ := hsup
  refine ⟨V, hV, ?_⟩
  by_cases hμ0 : μ ((F : Set G) + V) = 0
  · rw [hμ0, mul_zero]
    by_contra h0
    have hν0 : ν V = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hν0, ENNReal.zero_div] at hdiv
    exact not_lt_zero hdiv
  · by_cases hμtop : μ ((F : Set G) + V) = ⊤
    · rw [hμtop, ENNReal.div_top] at hdiv
      exact (not_lt_zero hdiv).elim
    · rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hμ0) (Or.inl hμtop)] at hdiv

end DensityDefs

/-! ### Bounds, translation invariance, and subadditivity on topological abelian groups -/

section DensitySelfBounds

variable {G : Type*} [AddZeroClass G] [TopologicalSpace G] [MeasurableSpace G]

/-- The finite-set density of $\mu$ with respect to itself satisfies
$\overline{\Delta}(\mu) \le 1$. -/
theorem finAuud_self_le_one (μ : Measure G) :
    finAuud μ μ ≤ 1 := by
  rw [finAuud_def]
  refine iInf_le_of_le {0} (iInf_le_of_le (Finset.singleton_nonempty 0) ?_)
  refine iSup_le fun V ↦ iSup_le fun _ ↦ ?_
  have hzero : (({0} : Finset G) : Set G) + V = V := by
    ext x
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩
      have ha0 : a = 0 := Finset.mem_singleton.mp ha
      simpa [ha0] using hv
    · intro hx
      exact ⟨0, Finset.mem_singleton_self 0, x, hx, zero_add x⟩
  rw [hzero]
  exact ENNReal.div_self_le_one

/-- The compact-set density of $\mu$ with respect to itself satisfies
$\overline{D}(\mu) \le 1$. -/
theorem auud_self_le_one (μ : Measure G) :
    auud μ μ ≤ 1 :=
  (auud_le_finAuud μ μ).trans (finAuud_self_le_one μ)

/-- For any subset $A \subseteq G$, $\overline{\Delta}(A) \le 1$. -/
theorem finAuudSet_le_one (μ : Measure G) (A : Set G) :
    finAuudSet μ A ≤ 1 :=
  (finAuud_mono Measure.restrict_le_self).trans (finAuud_self_le_one μ)

/-- For any subset $A \subseteq G$, $\overline{D}(A) \le 1$. -/
theorem auudSet_le_one (μ : Measure G) (A : Set G) :
    auudSet μ A ≤ 1 :=
  (auudSet_le_finAuudSet μ A).trans (finAuudSet_le_one μ A)

end DensitySelfBounds

section DensityGroup

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Under a left-invariant measure $\mu$ on a topological additive abelian group, for any nonempty
subset $C$ we have $\mu(V) \le \mu(C + V)$ for every $V$. -/
private lemma measure_le_measure_add_left {μ : Measure G} [μ.IsAddLeftInvariant]
    {C V : Set G} (hCne : C.Nonempty) : μ V ≤ μ (C + V) := by
  obtain ⟨c, hc⟩ := hCne
  have hsub : c +ᵥ V ⊆ C + V := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨c, hc, v, hv, rfl⟩
  calc
    μ V = μ (c +ᵥ V) := (measure_vadd μ c V).symm
    _ ≤ μ (C + V) := measure_mono hsub

/-- Translation invariance of the supremum over $\mathcal{B}_0$ when pushing $\nu$ forward by
$(x + \cdot)$. -/
private lemma iSup_map_add_left_div_eq {μ ν : Measure G} [μ.IsAddLeftInvariant] (x : G)
    (C : Set G) :
    (⨆ (V : Set G) (_ : IsPrecompactOpen V),
      (Measure.map (x + ·) ν) V / μ (C + V)) =
      ⨆ (V : Set G) (_ : IsPrecompactOpen V), ν V / μ (C + V) := by
  have hmeas : Measurable (x + · : G → G) := (continuous_const_add x).measurable
  apply le_antisymm
  · refine iSup_le fun V ↦ iSup_le fun hV ↦ ?_
    rw [Measure.map_apply hmeas hV.measurableSet]
    have hpre : (x + ·) ⁻¹' V = (-x) +ᵥ V := by
      ext y
      simp only [Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    rw [hpre]
    have hCV : μ (C + (-x +ᵥ V)) = μ (C + V) := by
      rw [add_comm C (-x +ᵥ V), vadd_add_assoc, add_comm V C, measure_vadd]
    rw [← hCV]
    exact le_iSup_of_le (-x +ᵥ V)
      (le_iSup (fun _ : IsPrecompactOpen (-x +ᵥ V) ↦ ν (-x +ᵥ V) / μ (C + (-x +ᵥ V)))
        (hV.vadd (-x)))
  · refine iSup_le fun V ↦ iSup_le fun hV ↦ ?_
    have hVx : IsPrecompactOpen (x +ᵥ V) := hV.vadd x
    have hmap : (Measure.map (x + ·) ν) (x +ᵥ V) = ν V := by
      rw [Measure.map_apply hmeas hVx.measurableSet]
      congr 1
      ext y
      simp only [Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        neg_add_cancel_left]
    have hCV : μ (C + (x +ᵥ V)) = μ (C + V) := by
      rw [add_comm C (x +ᵥ V), vadd_add_assoc, add_comm V C, measure_vadd]
    rw [← hmap, ← hCV]
    exact le_iSup_of_le (x +ᵥ V)
      (le_iSup
        (fun _ : IsPrecompactOpen (x +ᵥ V) ↦
          (Measure.map (x + ·) ν) (x +ᵥ V) / μ (C + (x +ᵥ V))) hVx)

/-- Translation invariance of $\overline{D}(\nu)$ under pushing $\nu$ forward by translation
$g \mapsto x + g$. -/
theorem auud_vadd_eq (μ ν : Measure G) [μ.IsAddLeftInvariant] (x : G) :
    auud μ (Measure.map (x + ·) ν) = auud μ ν := by
  simp only [auud_def, iSup_map_add_left_div_eq]

/-- Translation invariance of $\overline{\Delta}(\nu)$ under pushing $\nu$ forward by translation
$g \mapsto x + g$. -/
theorem finAuud_vadd_eq (μ ν : Measure G) [μ.IsAddLeftInvariant] (x : G) :
    finAuud μ (Measure.map (x + ·) ν) = finAuud μ ν := by
  simp only [finAuud_def, iSup_map_add_left_div_eq]

/-- Pushing $\nu|_A$ forward by $(x + \cdot)$ equals $\nu|_{x +ᵥ A}$ whenever $\nu$ is
left-invariant. -/
private lemma map_add_left_restrict_eq {ν : Measure G} [ν.IsAddLeftInvariant] (x : G)
    (A : Set G) :
    Measure.map (x + ·) (ν.restrict A) = ν.restrict (x +ᵥ A) := by
  have hmeas : Measurable (x + · : G → G) := (continuous_const_add x).measurable
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hpre : (x + ·) ⁻¹' s = -x +ᵥ s := by
    ext y
    simp only [Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
  rw [hpre]
  calc
    ν ((-x +ᵥ s) ∩ A) = ν (x +ᵥ ((-x +ᵥ s) ∩ A)) := (measure_vadd ν x _).symm
    _ = ν (s ∩ (x +ᵥ A)) := by rw [Set.vadd_set_inter, vadd_neg_vadd]

/-- Translation invariance of $\overline{D}(A)$ for subsets $A \subseteq G$. -/
theorem auudSet_vadd (μ : Measure G) [μ.IsAddLeftInvariant] (x : G) (A : Set G) :
    auudSet μ (x +ᵥ A) = auudSet μ A := by
  rw [auudSet_def, ← map_add_left_restrict_eq x A, auud_vadd_eq, auudSet_def]

/-- Translation invariance of $\overline{\Delta}(A)$ for subsets $A \subseteq G$. -/
theorem finAuudSet_vadd (μ : Measure G) [μ.IsAddLeftInvariant] (x : G) (A : Set G) :
    finAuudSet μ (x +ᵥ A) = finAuudSet μ A := by
  rw [finAuudSet_def, ← map_add_left_restrict_eq x A, finAuud_vadd_eq, finAuudSet_def]

/-- Translation invariance of $\overline{D}^{\#}(S)$ for subsets $S \subseteq G$. -/
theorem auudCount_vadd (μ : Measure G) [μ.IsAddLeftInvariant] (x : G) (S : Set G) :
    auudCount μ (x +ᵥ S) = auudCount μ S := by
  have hcount : (Measure.count : Measure G).IsAddLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    have hmeas : Measurable (g + · : G → G) := (continuous_const_add g).measurable
    ext s hs
    rw [Measure.map_apply hmeas hs, Measure.count_apply (hs.preimage hmeas), Measure.count_apply hs]
    have hbij : Function.Bijective (g + · : G → G) := (Equiv.addLeft g).bijective
    rw [← hbij.injective.encard_image, Set.image_preimage_eq s hbij.surjective]
  rw [auudCount_def, ← map_add_left_restrict_eq (ν := Measure.count) x S, auud_vadd_eq,
    auudCount_def]

/-! ### Finite subadditivity of $\overline{D}$ -/

/-- Binary subadditivity of $\overline{D}$: for any two measures $\nu_1, \nu_2$,
$\overline{D}(\nu_1 + \nu_2) \le \overline{D}(\nu_1) + \overline{D}(\nu_2)$. -/
theorem auud_add_le (μ ν₁ ν₂ : Measure G) [μ.IsAddLeftInvariant] :
    auud μ (ν₁ + ν₂) ≤ auud μ ν₁ + auud μ ν₂ := by
  rw [auud_def, auud_def, auud_def]
  rw [ENNReal.iInf_add]
  refine le_iInf fun C₁ ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hC₁ ↦ ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hC₁ne ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun C₂ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hC₂ ↦ ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hC₂ne ↦ ?_
  refine iInf_le_of_le (C₁ + C₂)
    (iInf_le_of_le (hC₁.add hC₂) (iInf_le_of_le (hC₁ne.add hC₂ne) ?_))
  refine iSup_le fun V ↦ iSup_le fun hV ↦ ?_
  rw [add_apply, ENNReal.add_div]
  have h1 : μ (C₁ + V) ≤ μ (C₁ + C₂ + V) := by
    rw [add_assoc, add_comm C₂ V, ← add_assoc, add_comm (C₁ + V) C₂]
    exact measure_le_measure_add_left hC₂ne
  have h2 : μ (C₂ + V) ≤ μ (C₁ + C₂ + V) := by
    rw [add_assoc]
    exact measure_le_measure_add_left hC₁ne
  refine add_le_add ?_ ?_
  · exact le_trans (ENNReal.div_le_div_left h1 _)
      (le_iSup_of_le V (le_iSup (fun _ : IsPrecompactOpen V ↦ ν₁ V / μ (C₁ + V)) hV))
  · exact le_trans (ENNReal.div_le_div_left h2 _)
      (le_iSup_of_le V (le_iSup (fun _ : IsPrecompactOpen V ↦ ν₂ V / μ (C₂ + V)) hV))

/-- Finite subadditivity of $\overline{D}$ over finite sums of measures:
$\overline{D}\!\left(\sum_{i \in s} \nu_i\right) \le \sum_{i \in s} \overline{D}(\nu_i)$. -/
theorem auud_sum_le {ι : Type*} (μ : Measure G) (s : Finset ι) (ν : ι → Measure G)
    [μ.IsAddLeftInvariant] :
    auud μ (∑ i ∈ s, ν i) ≤ ∑ i ∈ s, auud μ (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, auud_zero, le_rfl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (auud_add_le μ (ν a) (∑ i ∈ s, ν i)).trans (add_le_add le_rfl ih)

/-- Finite subadditivity of $\overline{D}(\nu|_A)$ over finite unions of sets:
$\overline{D}\!\left(\nu|_{\bigcup_{i \in s} A_i}\right) \le
\sum_{i \in s} \overline{D}(\nu|_{A_i})$. -/
theorem auud_restrict_biUnion_le {ι : Type*} (μ ν : Measure G) (s : Finset ι) (A : ι → Set G)
    [μ.IsAddLeftInvariant] :
    auud μ (ν.restrict (⋃ i ∈ s, A i)) ≤ ∑ i ∈ s, auud μ (ν.restrict (A i)) := by
  have hsum_apply : ∀ (u : Finset ι) (t : Set G),
      (∑ i ∈ u, ν.restrict (A i)) t = ∑ i ∈ u, (ν.restrict (A i)) t := by
    classical
    intro u t
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  have hle : ν.restrict (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, ν.restrict (A i) := by
    refine Measure.le_iff.mpr fun t ht ↦ ?_
    rw [Measure.restrict_apply ht, hsum_apply]
    have hEq : t ∩ ⋃ i ∈ s, A i = ⋃ i ∈ s, t ∩ A i := Set.inter_iUnion₂ t (fun i _ ↦ A i)
    rw [hEq]
    calc
      ν (⋃ i ∈ s, t ∩ A i) ≤ ∑ i ∈ s, ν (t ∩ A i) := measure_biUnion_finset_le s (fun i ↦ t ∩ A i)
      _ = ∑ i ∈ s, (ν.restrict (A i)) t := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Measure.restrict_apply ht]
  exact (auud_mono hle).trans (auud_sum_le μ s (fun i ↦ ν.restrict (A i)))

/-- Finite subadditivity of $\overline{D}(A)$ over finite unions of sets:
$\overline{D}\!\left(\bigcup_{i \in s} A_i\right) \le \sum_{i \in s} \overline{D}(A_i)$. -/
theorem auudSet_biUnion_le {ι : Type*} (μ : Measure G) (s : Finset ι) (A : ι → Set G)
    [μ.IsAddLeftInvariant] :
    auudSet μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, auudSet μ (A i) :=
  auud_restrict_biUnion_le μ μ s A

/-- Finite subadditivity of $\overline{D}^{\#}(S)$ over finite unions of sets:
$\overline{D}^{\#}\!\left(\bigcup_{i \in s} S_i\right) \le
\sum_{i \in s} \overline{D}^{\#}(S_i)$. -/
theorem auudCount_biUnion_le {ι : Type*} (μ : Measure G) (s : Finset ι) (S : ι → Set G)
    [μ.IsAddLeftInvariant] :
    auudCount μ (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, auudCount μ (S i) :=
  auud_restrict_biUnion_le μ Measure.count s S

end DensityGroup

end Papers.arxiv_2309_06088
