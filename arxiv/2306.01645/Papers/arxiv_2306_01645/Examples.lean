module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea I. Luppi, Eckehard Olbrich, Conor
   Finn, Laura E. Suárez, Fernando E. Rosas, Pedro A. M. Mediano, Jürgen Jost, "Quantifying
   synergy and redundancy in multiplex networks", arXiv:2306.01645 (v1),
   https://arxiv.org/abs/2306.01645. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2306_01645.Decomposition
import Mathlib.Tactic.NormNum

/-!
# Path-Length Prevalence Proportions, Toy Multiplex Networks, and Lattice Benchmarks

This module formalizes the shortest-path prevalence proportions, the concrete seven-vertex
multiplex network example, and finite redundancy-lattice benchmarks of Luppi et al.,
*Quantifying synergy and redundancy in multiplex networks* (`arXiv:2306.01645v1`):

- **Global and path-length-stratified prevalence proportions**: partition of distinct reachable
  ordered vertex pairs on $G_1 \sqcup G_2$ into the four active shortest-path modes
  (`reachableDistinctPairs`, `modePairs`, `modeProportion`), hop-length stratification at length
  $l \in \mathbb{N}$ (`lengthPairs`, `modeLengthPairs`, `modeLengthProportion`), unit-interval
  bounds, sum-to-one identities, and the vanishing of length-$1$ synergistic prevalence.
- **Seven-vertex multiplex benchmark networks** (`toyNet1`, `toyNet2` on `Fin 7` with vertices
  `0 = A, 1 = B, 2 = C, 3 = D, 4 = E, 5 = F, 6 = G`): connectivity, edge counts, exact shortest
  path distances and Partial Network Decomposition atom values across all qualitative regimes, and
  joint strict positivity of all four global decomposition components and mode proportions.
- **Finite redundancy-lattice benchmarks**: exact cardinality formula for `RedundancyLattice ι`
  recovering the reduced Dedekind numbers $1$, $4$, and $18$ for $N = 1, 2, 3$ layers, explicit
  enumeration of the four-element diamond lattice on `Fin 2`, and non-chain pairwise-synergy
  antichains on `Fin 3`.

## Main declarations

- `Papers.arxiv_2306_01645.reachableDistinctPairs`, `Papers.arxiv_2306_01645.modePairs`,
  `Papers.arxiv_2306_01645.modeProportion`: global shortest-path mode subsets and prevalence
  proportions, with `sum_modeProportion_eq_one`.
- `Papers.arxiv_2306_01645.lengthPairs`, `Papers.arxiv_2306_01645.modeLengthPairs`,
  `Papers.arxiv_2306_01645.modeLengthProportion`: path-length-stratified mode subsets and
  prevalence proportions, with `sum_modeLengthProportion_eq_one` and
  `sum_modeLengthProportion_one_nonSynergistic`.
- `Papers.arxiv_2306_01645.toyNet1`, `Papers.arxiv_2306_01645.toyNet2`: connected seven-vertex
  simple graphs realizing unique, multi-hop redundant, and synergistic shortest paths and joint
  positivity (`toyNet_all_global_atoms_pos`).
- `Papers.arxiv_2306_01645.card_redundancyLattice_fin_one`,
  `Papers.arxiv_2306_01645.card_redundancyLattice_fin_two`,
  `Papers.arxiv_2306_01645.card_redundancyLattice_fin_three`: exact cardinalities $1$, $4$, and
  $18$ of `RedundancyLattice (Fin N)` for $N = 1, 2, 3$, together with three-layer multiplex
  benchmark `threeLayerNet` demonstrating strictly positive three-way synergy at `⊤` and
  pairwise-synergy atom at `threeLayerPairwise`.

## Source correspondence

- `arXiv_version_UPDATED.tex` (`arXiv:2306.01645v1`):
  - Results, Conceptualising synergy and redundancy of networks (lines 140–156), and Footnotes 2–3:
    `reachableDistinctPairs`, `modePairs`, `modeProportion`, `sum_modeProportion_eq_one`,
    `lengthPairs`, `modeLengthPairs`, `modeLengthProportion`, `sum_modeLengthProportion_eq_one`,
    `modeLengthProportion_one_synergistic_eq_zero`, `sum_modeLengthProportion_one_nonSynergistic`.
  - Figure 1 (`\label{fig_ToyNets}`,
    `Figures/Figure0_ToyNetworks.png`): `toyNet1`, `toyNet2`,
    Panel (A) unique-to-layer-1 pair `(D, E) = (3, 4)` (`toyNet_panelA_atoms`), Panel (B)
    unique-to-layer-2 pair `(A, C) = (0, 2)` (`toyNet_panelB_atoms`), multi-hop length-2 redundant
    pair `(F, G) = (5, 6)` (`toyNet_redundant_F_G_atoms`) alongside Panel (C) pair `(A, G) = (0, 6)`
    (`toyNet_panelC_pair_A_G`), Panel (D) synergistic pair `(A, F) = (0, 5)`
    (`toyNet_panelD_atoms`), and `toyNet_all_global_atoms_pos`.
  - Materials and Methods, General framework of Partial Network Decomposition (lines 407–452):
    `card_redundancyLattice_fin_one`, `card_redundancyLattice_fin_two`,
    `card_redundancyLattice_fin_three`, `fin2_redundancyLattice_meet_join`, `threeLayerPairwise`,
    `threeLayerNet`, `threeLayerNet_top_synergy_pos`.

## Formalization Notes

- In Figure 1(C) (`\label{fig_ToyNets}`, `Figures/Figure0_ToyNetworks.png`), the highlighted path
  between `A` (`0`) and `G` (`6`) in Network 1 (`A–B–C–D–G`) has hop length $4$ whereas the
  highlighted path in Network 2 (`A–B–D–G`) and in the joint network has hop length $3$; under the
  paper's shortest-path classification rule, `(A, G)` therefore has mode `.uniqueSecond`
  (`toyNet_panelC_pair_A_G`) rather than `.redundant`. On the exact same drawn networks
  `(toyNet1, toyNet2)`, the non-adjacent pair `(F, G) = (5, 6)` has shortest paths `F–D–G` in
  Network 1, `F–E–G` in Network 2, and length $2$ in `toyNet1 ⊔ toyNet2`, providing an exact
  length-$2$ `.redundant` witness with distinct intermediate vertices
  (`toyNet_redundant_F_G_atoms`).
-/

public section

namespace Papers.arxiv_2306_01645

open SimpleGraph Finset

section PrevalenceProportions

variable {V : Type*} [Fintype V]

/-- Ordered pairs of distinct vertices `(u, v)` that are mutually reachable in `G`. -/
noncomputable def reachableDistinctPairs (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun ω ↦ ω.1 ≠ ω.2 ∧ G.Reachable ω.1 ω.2

/-- Membership in `reachableDistinctPairs G` holds iff the endpoints are distinct and reachable. -/
@[simp] theorem mem_reachableDistinctPairs_iff {G : SimpleGraph V} {ω : V × V} :
    ω ∈ reachableDistinctPairs G ↔ ω.1 ≠ ω.2 ∧ G.Reachable ω.1 ω.2 := by
  classical
  simp [reachableDistinctPairs]

/-- Ordered pairs of distinct vertices reachable in `G₁ ⊔ G₂` whose dominant two-layer shortest-path
mode equals `m`. -/
noncomputable def modePairs (G₁ G₂ : SimpleGraph V) (m : TwoLayerMode) : Finset (V × V) :=
  (reachableDistinctPairs (G₁ ⊔ G₂)).filter fun ω ↦ classifyTwoLayerPair G₁ G₂ ω.1 ω.2 = m

/-- Definitional unfolding of `modePairs`. -/
lemma modePairs_def (G₁ G₂ : SimpleGraph V) (m : TwoLayerMode) :
    modePairs G₁ G₂ m =
      (reachableDistinctPairs (G₁ ⊔ G₂)).filter
        fun ω ↦ classifyTwoLayerPair G₁ G₂ ω.1 ω.2 = m := by
  rfl

/-- Membership characterization for `modePairs`. -/
@[simp] theorem mem_modePairs_iff {G₁ G₂ : SimpleGraph V} {m : TwoLayerMode} {ω : V × V} :
    ω ∈ modePairs G₁ G₂ m ↔
      ω ∈ reachableDistinctPairs (G₁ ⊔ G₂) ∧ classifyTwoLayerPair G₁ G₂ ω.1 ω.2 = m := by
  rw [modePairs_def, Finset.mem_filter]

/-- Every `modePairs` subset is contained in `reachableDistinctPairs (G₁ ⊔ G₂)`. -/
theorem modePairs_subset_reachableDistinctPairs (G₁ G₂ : SimpleGraph V) (m : TwoLayerMode) :
    modePairs G₁ G₂ m ⊆ reachableDistinctPairs (G₁ ⊔ G₂) := by
  rw [modePairs_def]
  exact Finset.filter_subset _ _

/-- No distinct pair reachable in `G₁ ⊔ G₂` is classified as `disconnected`. -/
@[simp] theorem modePairs_disconnected_eq_empty (G₁ G₂ : SimpleGraph V) :
    modePairs G₁ G₂ .disconnected = ∅ := by
  ext ω
  simp only [mem_modePairs_iff, mem_reachableDistinctPairs_iff,
    classifyTwoLayerPair_eq_disconnected_iff, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hne, hr⟩ (heq | hnr)
  · exact hne heq
  · exact hnr hr

private lemma active_mode_union_filter [DecidableEq V] {G₁ G₂ : SimpleGraph V} {S : Finset (V × V)}
    (hS : S ⊆ reachableDistinctPairs (G₁ ⊔ G₂)) :
    let f (m : TwoLayerMode) := S.filter fun ω ↦ classifyTwoLayerPair G₁ G₂ ω.1 ω.2 = m
    f .synergistic ∪ f .uniqueFirst ∪ f .uniqueSecond ∪ f .redundant = S := by
  intro f
  ext ω
  simp only [f, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · intro hω
    obtain ⟨hne, hr⟩ := mem_reachableDistinctPairs_iff.mp (hS hω)
    have hnd : classifyTwoLayerPair G₁ G₂ ω.1 ω.2 ≠ .disconnected := fun hd ↦
      ((classifyTwoLayerPair_eq_disconnected_iff G₁ G₂ ω.1 ω.2).mp hd).elim hne fun hnr ↦ hnr hr
    cases hc : classifyTwoLayerPair G₁ G₂ ω.1 ω.2 with
    | synergistic => exact Or.inl (Or.inl (Or.inl ⟨hω, rfl⟩))
    | uniqueFirst => exact Or.inl (Or.inl (Or.inr ⟨hω, rfl⟩))
    | uniqueSecond => exact Or.inl (Or.inr ⟨hω, rfl⟩)
    | redundant => exact Or.inr ⟨hω, rfl⟩
    | disconnected => exact False.elim (hnd hc)

private lemma active_mode_sum_card_filter {G₁ G₂ : SimpleGraph V} {S : Finset (V × V)}
    (hS : S ⊆ reachableDistinctPairs (G₁ ⊔ G₂)) :
    let f (m : TwoLayerMode) := S.filter fun ω ↦ classifyTwoLayerPair G₁ G₂ ω.1 ω.2 = m
    (f .synergistic).card + (f .uniqueFirst).card +
      (f .uniqueSecond).card + (f .redundant).card = S.card := by
  classical
  intro f
  have hdisj : ∀ {m₁ m₂ : TwoLayerMode}, m₁ ≠ m₂ → Disjoint (f m₁) (f m₂) := fun hne ↦
    Finset.disjoint_left.mpr fun ω h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hd12 : Disjoint (f .synergistic) (f .uniqueFirst) := hdisj (by decide)
  have hd123 : Disjoint (f .synergistic ∪ f .uniqueFirst) (f .uniqueSecond) :=
    Finset.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩
  have hd1234 : Disjoint (f .synergistic ∪ f .uniqueFirst ∪ f .uniqueSecond) (f .redundant) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩, hdisj (by decide)⟩
  have hunion : f .synergistic ∪ f .uniqueFirst ∪ f .uniqueSecond ∪ f .redundant = S :=
    active_mode_union_filter hS
  rw [← hunion, Finset.card_union_of_disjoint hd1234,
    Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]

omit [Fintype V] in
private lemma card_div_mem_Icc {A B : Finset (V × V)} (hAB : A ⊆ B) :
    ((A.card : ℝ) / (B.card : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hne.card_pos)).mpr
      (Nat.cast_le.mpr (Finset.card_le_card hAB))

/-- Distinct `TwoLayerMode` tags yield disjoint subsets of vertex pairs. -/
theorem disjoint_modePairs {G₁ G₂ : SimpleGraph V} {m₁ m₂ : TwoLayerMode} (hne : m₁ ≠ m₂) :
    Disjoint (modePairs G₁ G₂ m₁) (modePairs G₁ G₂ m₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_modePairs_iff.mp h₁).2.symm.trans (mem_modePairs_iff.mp h₂).2)

/-- The four active shortest-path modes partition `reachableDistinctPairs (G₁ ⊔ G₂)`. -/
theorem union_active_modePairs_eq [DecidableEq V] (G₁ G₂ : SimpleGraph V) :
    modePairs G₁ G₂ .synergistic ∪ modePairs G₁ G₂ .uniqueFirst ∪
      modePairs G₁ G₂ .uniqueSecond ∪ modePairs G₁ G₂ .redundant =
        reachableDistinctPairs (G₁ ⊔ G₂) := by
  simp only [modePairs_def]
  exact active_mode_union_filter Finset.Subset.rfl

/-- Cardinality partition of `reachableDistinctPairs (G₁ ⊔ G₂)` across the four active modes. -/
theorem sum_card_active_modePairs (G₁ G₂ : SimpleGraph V) :
    (modePairs G₁ G₂ .synergistic).card + (modePairs G₁ G₂ .uniqueFirst).card +
      (modePairs G₁ G₂ .uniqueSecond).card + (modePairs G₁ G₂ .redundant).card =
        (reachableDistinctPairs (G₁ ⊔ G₂)).card := by
  simp only [modePairs_def]
  exact active_mode_sum_card_filter Finset.Subset.rfl

/-- Global prevalence proportion of shortest-path mode `m` among all distinct reachable pairs in
`G₁ ⊔ G₂`. -/
noncomputable def modeProportion (G₁ G₂ : SimpleGraph V) (m : TwoLayerMode) : ℝ :=
  ((modePairs G₁ G₂ m).card : ℝ) / ((reachableDistinctPairs (G₁ ⊔ G₂)).card : ℝ)

/-- Definitional unfolding of `modeProportion`. -/
lemma modeProportion_def (G₁ G₂ : SimpleGraph V) (m : TwoLayerMode) :
    modeProportion G₁ G₂ m =
      ((modePairs G₁ G₂ m).card : ℝ) / ((reachableDistinctPairs (G₁ ⊔ G₂)).card : ℝ) := by
  rfl

/-- Every global mode prevalence proportion lies in `[0, 1]`. -/
theorem modeProportion_mem_Icc (G₁ G₂ : SimpleGraph V) (m : TwoLayerMode) :
    modeProportion G₁ G₂ m ∈ Set.Icc (0 : ℝ) 1 := by
  rw [modeProportion_def]
  exact card_div_mem_Icc (modePairs_subset_reachableDistinctPairs G₁ G₂ m)

/-- Whenever `G₁ ⊔ G₂` has at least one reachable pair of distinct vertices, the four active
shortest-path prevalence proportions sum to `1`. -/
theorem sum_modeProportion_eq_one {G₁ G₂ : SimpleGraph V}
    (hne : (reachableDistinctPairs (G₁ ⊔ G₂)).Nonempty) :
    modeProportion G₁ G₂ .synergistic + modeProportion G₁ G₂ .uniqueFirst +
      modeProportion G₁ G₂ .uniqueSecond + modeProportion G₁ G₂ .redundant = 1 := by
  simp only [modeProportion_def, ← add_div]
  have hsum : ((modePairs G₁ G₂ .synergistic).card : ℝ) +
      ((modePairs G₁ G₂ .uniqueFirst).card : ℝ) + ((modePairs G₁ G₂ .uniqueSecond).card : ℝ) +
      ((modePairs G₁ G₂ .redundant).card : ℝ) = ((reachableDistinctPairs (G₁ ⊔ G₂)).card : ℝ) := by
    exact_mod_cast sum_card_active_modePairs G₁ G₂
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne))]

/-- Ordered pairs of distinct reachable vertices in `G` at shortest-path hop length `l`. -/
noncomputable def lengthPairs (G : SimpleGraph V) (l : ℕ) : Finset (V × V) :=
  (reachableDistinctPairs G).filter fun ω ↦ G.dist ω.1 ω.2 = l

/-- Definitional unfolding of `lengthPairs`. -/
lemma lengthPairs_def (G : SimpleGraph V) (l : ℕ) :
    lengthPairs G l = (reachableDistinctPairs G).filter fun ω ↦ G.dist ω.1 ω.2 = l := by
  rfl

/-- Membership characterization for `lengthPairs`. -/
@[simp] theorem mem_lengthPairs_iff {G : SimpleGraph V} {l : ℕ} {ω : V × V} :
    ω ∈ lengthPairs G l ↔
      (ω.1 ≠ ω.2 ∧ G.Reachable ω.1 ω.2) ∧ G.dist ω.1 ω.2 = l := by
  simp [lengthPairs_def]

/-- Hop length `0` contains no distinct reachable vertex pairs. -/
@[simp] theorem lengthPairs_zero_eq_empty (G : SimpleGraph V) : lengthPairs G 0 = ∅ := by
  ext ω
  simp only [mem_lengthPairs_iff, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨hne, hr⟩ hd
  exact (hr.pos_dist_of_ne hne).ne' hd

/-- Hop length `1` pairs in `G` are precisely the adjacent ordered vertex pairs of `G`. -/
theorem mem_lengthPairs_one_iff {G : SimpleGraph V} {ω : V × V} :
    ω ∈ lengthPairs G 1 ↔ G.Adj ω.1 ω.2 := by
  rw [mem_lengthPairs_iff, G.dist_eq_one_iff_adj]
  exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨⟨hadj.ne, hadj.reachable⟩, hadj⟩⟩

/-- Path-length-stratified subset of distinct reachable pairs at hop length `l` in `G₁ ⊔ G₂`
having mode `m`. -/
noncomputable def modeLengthPairs (G₁ G₂ : SimpleGraph V) (l : ℕ) (m : TwoLayerMode) :
    Finset (V × V) :=
  (lengthPairs (G₁ ⊔ G₂) l).filter fun ω ↦ classifyTwoLayerPair G₁ G₂ ω.1 ω.2 = m

/-- Definitional unfolding of `modeLengthPairs`. -/
lemma modeLengthPairs_def (G₁ G₂ : SimpleGraph V) (l : ℕ) (m : TwoLayerMode) :
    modeLengthPairs G₁ G₂ l m =
      (lengthPairs (G₁ ⊔ G₂) l).filter fun ω ↦ classifyTwoLayerPair G₁ G₂ ω.1 ω.2 = m := by
  rfl

/-- Membership characterization for `modeLengthPairs`. -/
@[simp] theorem mem_modeLengthPairs_iff {G₁ G₂ : SimpleGraph V} {l : ℕ} {m : TwoLayerMode}
    {ω : V × V} :
    ω ∈ modeLengthPairs G₁ G₂ l m ↔
      ω ∈ lengthPairs (G₁ ⊔ G₂) l ∧ classifyTwoLayerPair G₁ G₂ ω.1 ω.2 = m := by
  rw [modeLengthPairs_def, Finset.mem_filter]

/-- Distinct modes are disjoint within each hop-length stratum `l`. -/
theorem disjoint_modeLengthPairs {G₁ G₂ : SimpleGraph V} {l : ℕ} {m₁ m₂ : TwoLayerMode}
    (hne : m₁ ≠ m₂) :
    Disjoint (modeLengthPairs G₁ G₂ l m₁) (modeLengthPairs G₁ G₂ l m₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_modeLengthPairs_iff.mp h₁).2.symm.trans (mem_modeLengthPairs_iff.mp h₂).2)

/-- For every hop length `l`, the four active modes partition `lengthPairs (G₁ ⊔ G₂) l`. -/
theorem union_active_modeLengthPairs_eq [DecidableEq V] (G₁ G₂ : SimpleGraph V) (l : ℕ) :
    modeLengthPairs G₁ G₂ l .synergistic ∪ modeLengthPairs G₁ G₂ l .uniqueFirst ∪
      modeLengthPairs G₁ G₂ l .uniqueSecond ∪ modeLengthPairs G₁ G₂ l .redundant =
        lengthPairs (G₁ ⊔ G₂) l := by
  have hsub : lengthPairs (G₁ ⊔ G₂) l ⊆ reachableDistinctPairs (G₁ ⊔ G₂) := by
    rw [lengthPairs_def]; exact Finset.filter_subset _ _
  simp only [modeLengthPairs_def]
  exact active_mode_union_filter hsub

/-- Cardinality decomposition of `lengthPairs (G₁ ⊔ G₂) l` across the four active modes. -/
theorem sum_card_active_modeLengthPairs (G₁ G₂ : SimpleGraph V) (l : ℕ) :
    (modeLengthPairs G₁ G₂ l .synergistic).card + (modeLengthPairs G₁ G₂ l .uniqueFirst).card +
      (modeLengthPairs G₁ G₂ l .uniqueSecond).card + (modeLengthPairs G₁ G₂ l .redundant).card =
        (lengthPairs (G₁ ⊔ G₂) l).card := by
  have hsub : lengthPairs (G₁ ⊔ G₂) l ⊆ reachableDistinctPairs (G₁ ⊔ G₂) := by
    rw [lengthPairs_def]; exact Finset.filter_subset _ _
  simp only [modeLengthPairs_def]
  exact active_mode_sum_card_filter hsub

/-- Path-length-stratified prevalence proportion of mode `m` among shortest paths of hop length `l`
in `G₁ ⊔ G₂`. -/
noncomputable def modeLengthProportion (G₁ G₂ : SimpleGraph V) (l : ℕ) (m : TwoLayerMode) : ℝ :=
  ((modeLengthPairs G₁ G₂ l m).card : ℝ) / ((lengthPairs (G₁ ⊔ G₂) l).card : ℝ)

/-- Definitional unfolding of `modeLengthProportion`. -/
lemma modeLengthProportion_def (G₁ G₂ : SimpleGraph V) (l : ℕ) (m : TwoLayerMode) :
    modeLengthProportion G₁ G₂ l m =
      ((modeLengthPairs G₁ G₂ l m).card : ℝ) / ((lengthPairs (G₁ ⊔ G₂) l).card : ℝ) := by
  rfl

/-- Every path-length-stratified mode proportion lies in `[0, 1]`. -/
theorem modeLengthProportion_mem_Icc (G₁ G₂ : SimpleGraph V) (l : ℕ) (m : TwoLayerMode) :
    modeLengthProportion G₁ G₂ l m ∈ Set.Icc (0 : ℝ) 1 := by
  rw [modeLengthProportion_def]
  exact card_div_mem_Icc (by rw [modeLengthPairs_def]; exact Finset.filter_subset _ _)

/-- Whenever `G₁ ⊔ G₂` admits at least one shortest path of hop length `l`, the four
path-length-stratified mode proportions at length `l` sum to `1`. -/
theorem sum_modeLengthProportion_eq_one {G₁ G₂ : SimpleGraph V} {l : ℕ}
    (hne : (lengthPairs (G₁ ⊔ G₂) l).Nonempty) :
    modeLengthProportion G₁ G₂ l .synergistic + modeLengthProportion G₁ G₂ l .uniqueFirst +
      modeLengthProportion G₁ G₂ l .uniqueSecond + modeLengthProportion G₁ G₂ l .redundant = 1 := by
  simp only [modeLengthProportion_def, ← add_div]
  have hsum : ((modeLengthPairs G₁ G₂ l .synergistic).card : ℝ) +
      ((modeLengthPairs G₁ G₂ l .uniqueFirst).card : ℝ) +
      ((modeLengthPairs G₁ G₂ l .uniqueSecond).card : ℝ) +
      ((modeLengthPairs G₁ G₂ l .redundant).card : ℝ) =
      ((lengthPairs (G₁ ⊔ G₂) l).card : ℝ) := by
    exact_mod_cast sum_card_active_modeLengthPairs G₁ G₂ l
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne))]

/-- Shortest paths of hop length `1` (direct edges) are never synergistic. -/
@[simp] theorem modeLengthPairs_one_synergistic_eq_empty (G₁ G₂ : SimpleGraph V) :
    modeLengthPairs G₁ G₂ 1 .synergistic = ∅ := by
  ext ω
  simp only [mem_modeLengthPairs_iff, mem_lengthPairs_one_iff, Finset.notMem_empty, iff_false,
    not_and]
  exact fun hadj ↦ (not_synergistic_of_adj hadj).2

/-- At hop length `1`, the synergistic prevalence proportion vanishes identically. -/
@[simp] theorem modeLengthProportion_one_synergistic_eq_zero (G₁ G₂ : SimpleGraph V) :
    modeLengthProportion G₁ G₂ 1 .synergistic = 0 := by
  simp [modeLengthProportion_def]

/-- Whenever `G₁ ⊔ G₂` contains at least one edge, the unique and redundant proportions at hop
length `1` account for `100%` of length-`1` shortest paths. -/
theorem sum_modeLengthProportion_one_nonSynergistic {G₁ G₂ : SimpleGraph V}
    (hne : (lengthPairs (G₁ ⊔ G₂) 1).Nonempty) :
    modeLengthProportion G₁ G₂ 1 .uniqueFirst + modeLengthProportion G₁ G₂ 1 .uniqueSecond +
      modeLengthProportion G₁ G₂ 1 .redundant = 1 := by
  simpa using sum_modeLengthProportion_eq_one hne

end PrevalenceProportions

section ToyMultiplexNetworks

private def reachableWithin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → Fin n → Fin n → Bool
  | 0, u, v => u == v
  | k + 1, u, v =>
      reachableWithin G k u v ||
        (List.finRange n).any fun w ↦ decide (G.Adj u w) && reachableWithin G k w v

private lemma reachableWithin_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (u : Fin n), reachableWithin G k u u = true
  | 0, _ => by simp [reachableWithin]
  | k + 1, u => by simp [reachableWithin, reachableWithin_self G k u]

private lemma reachableWithin_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (k : ℕ) {u v : Fin n}, reachableWithin G k u v = true ↔ ∃ p : G.Walk u v, p.length ≤ k
  | 0, u, v => by
    simp only [reachableWithin, beq_iff_eq]
    constructor
    · rintro rfl; exact ⟨Walk.nil, le_rfl⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | k + 1, u, v => by
    simp only [reachableWithin, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h0 | ⟨w, hadj, hw⟩)
      · obtain ⟨p, hp⟩ := (reachableWithin_eq_true_iff G k).mp h0
        exact ⟨p, hp.trans (Nat.le_succ k)⟩
      · obtain ⟨q, hq⟩ := (reachableWithin_eq_true_iff G k).mp hw
        exact ⟨Walk.cons hadj q, Nat.succ_le_succ hq⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl (reachableWithin_self G k u)
      | @cons _ w _ hadj q =>
        exact Or.inr ⟨w, hadj,
          (reachableWithin_eq_true_iff G k).mpr ⟨q, Nat.le_of_succ_le_succ hp⟩⟩

private lemma dist_eq_succ_of_reachableWithin {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {u v : Fin n} (k : ℕ)
    (ht : reachableWithin G (k + 1) u v = true) (hf : reachableWithin G k u v = false) :
    G.dist u v = k + 1 := by
  obtain ⟨p, hp⟩ := (reachableWithin_eq_true_iff G (k + 1)).mp ht
  have hle : G.dist u v ≤ k + 1 := (SimpleGraph.dist_le p).trans hp
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hgt : ¬G.dist u v ≤ k := by
    intro hle_k
    have htrue : reachableWithin G k u v = true :=
      (reachableWithin_eq_true_iff G k).mpr ⟨q, hq ▸ hle_k⟩
    rw [hf] at htrue
    exact Bool.noConfusion htrue
  omega

/-- Undirected edge predicate for the first seven-vertex toy multiplex layer (`0 = A, 1 = B, 2 = C,
3 = D, 4 = E, 5 = F, 6 = G`). -/
def toyNet1Adj (u v : Fin 7) : Bool :=
  let a := min u v
  let b := max u v
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
    (a == 3 && b == 4) || (a == 3 && b == 5) || (a == 3 && b == 6) || (a == 4 && b == 5)

/-- Undirected edge predicate for the second seven-vertex toy multiplex layer (`0 = A, 1 = B,
2 = C, 3 = D, 4 = E, 5 = F, 6 = G`). -/
def toyNet2Adj (u v : Fin 7) : Bool :=
  let a := min u v
  let b := max u v
  (a == 0 && b == 1) || (a == 0 && b == 2) || (a == 1 && b == 3) ||
    (a == 3 && b == 6) || (a == 4 && b == 5) || (a == 4 && b == 6)

/-- First layer of the seven-vertex multiplex benchmark network on `Fin 7`. -/
def toyNet1 : SimpleGraph (Fin 7) where
  Adj u v := toyNet1Adj u v = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Decidable adjacency instance for `toyNet1`. -/
instance instDecidableRelToyNet1Adj : DecidableRel toyNet1.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (toyNet1Adj u v = true))

/-- Second layer of the seven-vertex multiplex benchmark network on `Fin 7`. -/
def toyNet2 : SimpleGraph (Fin 7) where
  Adj u v := toyNet2Adj u v = true
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Decidable adjacency instance for `toyNet2`. -/
instance instDecidableRelToyNet2Adj : DecidableRel toyNet2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (toyNet2Adj u v = true))

/-- Decidable adjacency instance for `toyNet1 ⊔ toyNet2`. -/
local instance instDecidableRelToyNetSupAdj : DecidableRel (toyNet1 ⊔ toyNet2).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (toyNet1.Adj u v ∨ toyNet2.Adj u v))

/-- `toyNet1` is a connected seven-vertex graph with no isolated vertices. -/
theorem toyNet1_connected : toyNet1.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  have hw : ∀ x : Fin 7, reachableWithin toyNet1 4 0 x = true := by decide
  obtain ⟨p, _⟩ := (reachableWithin_eq_true_iff toyNet1 4).mp (hw w)
  exact p.reachable

/-- `toyNet2` is a connected seven-vertex graph with no isolated vertices. -/
theorem toyNet2_connected : toyNet2.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  have hw : ∀ x : Fin 7, reachableWithin toyNet2 5 0 x = true := by decide
  obtain ⟨p, _⟩ := (reachableWithin_eq_true_iff toyNet2 5).mp (hw w)
  exact p.reachable

/-- `toyNet1` has `7` undirected edges, `toyNet2` has `6` undirected edges, and their union has
`10` undirected edges. -/
theorem toyNet_edgeFinset_cards :
    toyNet1.edgeFinset.card = 7 ∧
      toyNet2.edgeFinset.card = 6 ∧
      (toyNet1 ⊔ toyNet2).edgeFinset.card = 10 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [SimpleGraph.edgeFinset_sup]
  decide

private lemma twoLayerAtoms_of_dists {V : Type*} {G₁ G₂ : SimpleGraph V} {u v : V}
    {d₁ d₂ d₁₂ : ℕ} (hd₁ : G₁.dist u v = d₁) (hd₂ : G₂.dist u v = d₂)
    (hd₁₂ : (G₁ ⊔ G₂).dist u v = d₁₂) :
    twoLayerRedundancy G₁ G₂ u v = min ((d₁ : ℝ)⁻¹) ((d₂ : ℝ)⁻¹) ∧
      twoLayerUnique₁ G₁ G₂ u v = (d₁ : ℝ)⁻¹ - min ((d₁ : ℝ)⁻¹) ((d₂ : ℝ)⁻¹) ∧
      twoLayerUnique₂ G₁ G₂ u v = (d₂ : ℝ)⁻¹ - min ((d₁ : ℝ)⁻¹) ((d₂ : ℝ)⁻¹) ∧
      twoLayerSynergy G₁ G₂ u v = (d₁₂ : ℝ)⁻¹ - max ((d₁ : ℝ)⁻¹) ((d₂ : ℝ)⁻¹) := by
  simp [twoLayerRedundancy_def, twoLayerUnique₁_def, twoLayerUnique₂_def,
    twoLayerSynergy_eq_sub_max, pairEfficiency_def, hd₁, hd₂, hd₁₂]

/-- Unique-to-first-layer benchmark on vertex pair `(3, 4)` (`D, E`): hop distance is `1` in
`toyNet1`, `2` in `toyNet2`, and `1` in `toyNet1 ⊔ toyNet2`, yielding mode `.uniqueFirst` with
`u₁ = 1 / 2`, `r = 1 / 2`, and `u₂ = s = 0`. -/
theorem toyNet_panelA_atoms :
    toyNet1.dist 3 4 = 1 ∧ toyNet2.dist 3 4 = 2 ∧ (toyNet1 ⊔ toyNet2).dist 3 4 = 1 ∧
      classifyTwoLayerPair toyNet1 toyNet2 3 4 = .uniqueFirst ∧
      twoLayerRedundancy toyNet1 toyNet2 3 4 = 1 / 2 ∧
      twoLayerUnique₁ toyNet1 toyNet2 3 4 = 1 / 2 ∧
      twoLayerUnique₂ toyNet1 toyNet2 3 4 = 0 ∧
      twoLayerSynergy toyNet1 toyNet2 3 4 = 0 := by
  have hd1 := dist_eq_succ_of_reachableWithin toyNet1 (u := 3) (v := 4) 0 (by decide) (by decide)
  have hd2 := dist_eq_succ_of_reachableWithin toyNet2 (u := 3) (v := 4) 1 (by decide) (by decide)
  have hd12 := dist_eq_succ_of_reachableWithin (toyNet1 ⊔ toyNet2) (u := 3) (v := 4) 0
    (by decide) (by decide)
  obtain ⟨hr, hu1, hu2, hs⟩ := twoLayerAtoms_of_dists hd1 hd2 hd12
  exact ⟨hd1, hd2, hd12, (classifyTwoLayerPair_eq_uniqueFirst_iff_atoms (by decide)).mpr
    ⟨by rw [hu1]; norm_num, by rw [hs]; norm_num⟩,
    by rw [hr]; norm_num, by rw [hu1]; norm_num, by rw [hu2]; norm_num, by rw [hs]; norm_num⟩

/-- Unique-to-second-layer benchmark on vertex pair `(0, 2)` (`A, C`): hop distance is `2` in
`toyNet1`, `1` in `toyNet2`, and `1` in `toyNet1 ⊔ toyNet2`, yielding mode `.uniqueSecond` with
`u₂ = 1 / 2`, `r = 1 / 2`, and `u₁ = s = 0`. -/
theorem toyNet_panelB_atoms :
    toyNet1.dist 0 2 = 2 ∧ toyNet2.dist 0 2 = 1 ∧ (toyNet1 ⊔ toyNet2).dist 0 2 = 1 ∧
      classifyTwoLayerPair toyNet1 toyNet2 0 2 = .uniqueSecond ∧
      twoLayerRedundancy toyNet1 toyNet2 0 2 = 1 / 2 ∧
      twoLayerUnique₁ toyNet1 toyNet2 0 2 = 0 ∧
      twoLayerUnique₂ toyNet1 toyNet2 0 2 = 1 / 2 ∧
      twoLayerSynergy toyNet1 toyNet2 0 2 = 0 := by
  have hd1 := dist_eq_succ_of_reachableWithin toyNet1 (u := 0) (v := 2) 1 (by decide) (by decide)
  have hd2 := dist_eq_succ_of_reachableWithin toyNet2 (u := 0) (v := 2) 0 (by decide) (by decide)
  have hd12 := dist_eq_succ_of_reachableWithin (toyNet1 ⊔ toyNet2) (u := 0) (v := 2) 0
    (by decide) (by decide)
  obtain ⟨hr, hu1, hu2, hs⟩ := twoLayerAtoms_of_dists hd1 hd2 hd12
  exact ⟨hd1, hd2, hd12, (classifyTwoLayerPair_eq_uniqueSecond_iff_atoms (by decide)).mpr
    ⟨by rw [hu2]; norm_num, by rw [hs]; norm_num⟩,
    by rw [hr]; norm_num, by rw [hu1]; norm_num, by rw [hu2]; norm_num, by rw [hs]; norm_num⟩

/-- Multi-hop redundant benchmark on non-adjacent vertex pair `(5, 6)` (`F, G`): shortest paths in
`toyNet1` (`5–3–6`), `toyNet2` (`5–4–6`), and `toyNet1 ⊔ toyNet2` all have hop length `2` through
distinct intermediate vertices, yielding mode `.redundant` with `r = 1 / 2` and `u₁ = u₂ = s = 0`.
-/
theorem toyNet_redundant_F_G_atoms :
    toyNet1.dist 5 6 = 2 ∧ toyNet2.dist 5 6 = 2 ∧ (toyNet1 ⊔ toyNet2).dist 5 6 = 2 ∧
      classifyTwoLayerPair toyNet1 toyNet2 5 6 = .redundant ∧
      twoLayerRedundancy toyNet1 toyNet2 5 6 = 1 / 2 ∧
      twoLayerUnique₁ toyNet1 toyNet2 5 6 = 0 ∧
      twoLayerUnique₂ toyNet1 toyNet2 5 6 = 0 ∧
      twoLayerSynergy toyNet1 toyNet2 5 6 = 0 := by
  have hd1 := dist_eq_succ_of_reachableWithin toyNet1 (u := 5) (v := 6) 1 (by decide) (by decide)
  have hd2 := dist_eq_succ_of_reachableWithin toyNet2 (u := 5) (v := 6) 1 (by decide) (by decide)
  have hd12 := dist_eq_succ_of_reachableWithin (toyNet1 ⊔ toyNet2) (u := 5) (v := 6) 1
    (by decide) (by decide)
  obtain ⟨hr, hu1, hu2, hs⟩ := twoLayerAtoms_of_dists hd1 hd2 hd12
  exact ⟨hd1, hd2, hd12, (classifyTwoLayerPair_eq_redundant_iff_atoms (by decide)).mpr
    ⟨by rw [hr]; norm_num, by rw [hs]; norm_num, by rw [hu1]; norm_num, by rw [hu2]; norm_num⟩,
    by rw [hr]; norm_num, by rw [hu1]; norm_num, by rw [hu2]; norm_num, by rw [hs]; norm_num⟩

/-- Exact shortest-path evaluation on vertex pair `(0, 6)` (`A, G`): hop distance is `4` in
`toyNet1` and `3` in both `toyNet2` and `toyNet1 ⊔ toyNet2`, so its classification is
`.uniqueSecond`. -/
theorem toyNet_panelC_pair_A_G :
    toyNet1.dist 0 6 = 4 ∧ toyNet2.dist 0 6 = 3 ∧ (toyNet1 ⊔ toyNet2).dist 0 6 = 3 ∧
      classifyTwoLayerPair toyNet1 toyNet2 0 6 = .uniqueSecond := by
  have hd1 := dist_eq_succ_of_reachableWithin toyNet1 (u := 0) (v := 6) 3 (by decide) (by decide)
  have hd2 := dist_eq_succ_of_reachableWithin toyNet2 (u := 0) (v := 6) 2 (by decide) (by decide)
  have hd12 := dist_eq_succ_of_reachableWithin (toyNet1 ⊔ toyNet2) (u := 0) (v := 6) 2
    (by decide) (by decide)
  obtain ⟨_, _, hu2, hs⟩ := twoLayerAtoms_of_dists hd1 hd2 hd12
  exact ⟨hd1, hd2, hd12, (classifyTwoLayerPair_eq_uniqueSecond_iff_atoms (by decide)).mpr
    ⟨by rw [hu2]; norm_num, by rw [hs]; norm_num⟩⟩

/-- Synergistic benchmark on vertex pair `(0, 5)` (`A, F`): hop distance is `4` in `toyNet1`
(`0–1–2–3–5`), `5` in `toyNet2` (`0–1–3–6–4–5`), and `3` in `toyNet1 ⊔ toyNet2` (`0–2–3–5`),
exhibiting simultaneous positive synergy (`1 / 12`), unique layer-1 gain (`1 / 20`), and redundancy
(`1 / 5`) with dominant character `.synergistic`. -/
theorem toyNet_panelD_atoms :
    toyNet1.dist 0 5 = 4 ∧ toyNet2.dist 0 5 = 5 ∧ (toyNet1 ⊔ toyNet2).dist 0 5 = 3 ∧
      classifyTwoLayerPair toyNet1 toyNet2 0 5 = .synergistic ∧
      twoLayerRedundancy toyNet1 toyNet2 0 5 = 1 / 5 ∧
      twoLayerUnique₁ toyNet1 toyNet2 0 5 = 1 / 20 ∧
      twoLayerUnique₂ toyNet1 toyNet2 0 5 = 0 ∧
      twoLayerSynergy toyNet1 toyNet2 0 5 = 1 / 12 := by
  have hd1 := dist_eq_succ_of_reachableWithin toyNet1 (u := 0) (v := 5) 3 (by decide) (by decide)
  have hd2 := dist_eq_succ_of_reachableWithin toyNet2 (u := 0) (v := 5) 4 (by decide) (by decide)
  have hd12 := dist_eq_succ_of_reachableWithin (toyNet1 ⊔ toyNet2) (u := 0) (v := 5) 2
    (by decide) (by decide)
  obtain ⟨hr, hu1, hu2, hs⟩ := twoLayerAtoms_of_dists hd1 hd2 hd12
  exact ⟨hd1, hd2, hd12, (classifyTwoLayerPair_eq_synergistic_iff_pos (by decide)).mpr
    (by rw [hs]; norm_num),
    by rw [hr]; norm_num, by rw [hu1]; norm_num, by rw [hu2]; norm_num, by rw [hs]; norm_num⟩

private lemma expectedUtility_pos_of_witness {h : Fin 7 × Fin 7 → ℝ} (hh : ∀ ω, 0 ≤ h ω)
    {ω₀ : Fin 7 × Fin 7} (hne : ω₀.1 ≠ ω₀.2) (hpos : 0 < h ω₀) :
    0 < expectedUtility (uniformDistinctPairWeight (Fin 7)) h := by
  have hw_pos : 0 < uniformDistinctPairWeight (Fin 7) ω₀ := by
    change 0 < if ω₀.1 = ω₀.2 then 0
      else ((Fintype.card (Fin 7) * (Fintype.card (Fin 7) - 1) : ℕ) : ℝ)⁻¹
    split_ifs with heq
    · exact False.elim (hne heq)
    · norm_num
  rw [expectedUtility_def]
  exact Finset.sum_pos'
    (fun ω _ ↦ mul_nonneg (uniformDistinctPairWeight_nonneg (Fin 7) ω) (hh ω))
    ⟨ω₀, Finset.mem_univ ω₀, mul_pos hw_pos hpos⟩

/-- **Joint non-vacuity on `(toyNet1, toyNet2)`**: all four global efficiency decomposition terms
`globalRedundancy`, `globalUnique₁`, `globalUnique₂`, and `globalSynergy` are simultaneously
strictly positive. -/
theorem toyNet_all_global_atoms_pos :
    0 < globalRedundancy toyNet1 toyNet2 ∧
      0 < globalUnique₁ toyNet1 toyNet2 ∧
      0 < globalUnique₂ toyNet1 toyNet2 ∧
      0 < globalSynergy toyNet1 toyNet2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [globalRedundancy_def]
    exact expectedUtility_pos_of_witness (fun ω ↦ twoLayerRedundancy_nonneg toyNet1 toyNet2 ω.1 ω.2)
      (ω₀ := (5, 6)) (by decide) (by rw [toyNet_redundant_F_G_atoms.2.2.2.2.1]; norm_num)
  · rw [globalUnique₁_def]
    exact expectedUtility_pos_of_witness (fun ω ↦ twoLayerUnique₁_nonneg toyNet1 toyNet2 ω.1 ω.2)
      (ω₀ := (3, 4)) (by decide) (by rw [toyNet_panelA_atoms.2.2.2.2.2.1]; norm_num)
  · rw [globalUnique₂_def]
    exact expectedUtility_pos_of_witness (fun ω ↦ twoLayerUnique₂_nonneg toyNet1 toyNet2 ω.1 ω.2)
      (ω₀ := (0, 2)) (by decide) (by rw [toyNet_panelB_atoms.2.2.2.2.2.2.1]; norm_num)
  · rw [globalSynergy_def]
    exact expectedUtility_pos_of_witness (fun ω ↦ twoLayerSynergy_nonneg toyNet1 toyNet2 ω.1 ω.2)
      (ω₀ := (0, 5)) (by decide) (by rw [toyNet_panelD_atoms.2.2.2.2.2.2.2]; norm_num)

private lemma toyNet_modeProportion_pos_of_witness {m : TwoLayerMode} {u v : Fin 7}
    (hne : u ≠ v) (hm : classifyTwoLayerPair toyNet1 toyNet2 u v = m) :
    0 < modeProportion toyNet1 toyNet2 m := by
  rw [modeProportion_def]
  have hreach : (u, v) ∈ reachableDistinctPairs (toyNet1 ⊔ toyNet2) :=
    mem_reachableDistinctPairs_iff.mpr ⟨hne, (toyNet1_connected u v).mono le_sup_left⟩
  have hmode : (u, v) ∈ modePairs toyNet1 toyNet2 m := mem_modePairs_iff.mpr ⟨hreach, hm⟩
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(u, v), hmode⟩))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(u, v), hreach⟩))

/-- All four active shortest-path prevalence proportions are simultaneously strictly positive on
`(toyNet1, toyNet2)`. -/
theorem toyNet_all_modeProportions_pos :
    0 < modeProportion toyNet1 toyNet2 .synergistic ∧
      0 < modeProportion toyNet1 toyNet2 .uniqueFirst ∧
      0 < modeProportion toyNet1 toyNet2 .uniqueSecond ∧
      0 < modeProportion toyNet1 toyNet2 .redundant :=
  ⟨toyNet_modeProportion_pos_of_witness (u := 0) (v := 5) (by decide) toyNet_panelD_atoms.2.2.2.1,
    toyNet_modeProportion_pos_of_witness (u := 3) (v := 4) (by decide) toyNet_panelA_atoms.2.2.2.1,
    toyNet_modeProportion_pos_of_witness (u := 0) (v := 2) (by decide) toyNet_panelB_atoms.2.2.2.1,
    toyNet_modeProportion_pos_of_witness (u := 5) (v := 6) (by decide)
      toyNet_redundant_F_G_atoms.2.2.2.1⟩

/-- Multi-scale prevalence contrast on `(toyNet1, toyNet2)`: synergistic prevalence vanishes at hop
length `1` (`modeLengthProportion = 0`) while becoming strictly positive at hop length `3`. -/
theorem toyNet_multiscale_synergy_contrast :
    modeLengthProportion toyNet1 toyNet2 1 .synergistic = 0 ∧
      0 < modeLengthProportion toyNet1 toyNet2 3 .synergistic := by
  refine ⟨modeLengthProportion_one_synergistic_eq_zero toyNet1 toyNet2, ?_⟩
  rw [modeLengthProportion_def]
  have hmem_len : ((0 : Fin 7), (5 : Fin 7)) ∈ lengthPairs (toyNet1 ⊔ toyNet2) 3 :=
    mem_lengthPairs_iff.mpr
      ⟨⟨by decide, (toyNet1_connected 0 5).mono le_sup_left⟩, toyNet_panelD_atoms.2.2.1⟩
  have hmem_mode : ((0 : Fin 7), (5 : Fin 7)) ∈
      modeLengthPairs toyNet1 toyNet2 3 .synergistic :=
    mem_modeLengthPairs_iff.mpr ⟨hmem_len, toyNet_panelD_atoms.2.2.2.1⟩
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(0, 5), hmem_mode⟩))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(0, 5), hmem_len⟩))

end ToyMultiplexNetworks

section RedundancyLatticeBenchmarks

/-- Computable collection of nonempty antichains of nonempty subsets of `ι`, used to evaluate
`Fintype.card (RedundancyLattice ι)` for small layer counts. -/
def validSourceAntichains (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Finset (Finset (Finset ι)) :=
  (((Finset.univ : Finset (Finset ι)).filter Finset.Nonempty).powerset).filter
    fun s ↦ s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ⊆ b → a = b

/-- Exact cardinality of `RedundancyLattice ι` in terms of `validSourceAntichains ι`. -/
theorem card_redundancyLattice (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] :
    Fintype.card (RedundancyLattice ι) = (validSourceAntichains ι).card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun α ↦
        ⟨α.carrier.image Subtype.val, by
          simp only [validSourceAntichains, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, α.nonempty.image _, ?_⟩
          · intro a ha
            rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
          · intro a ha b hb hab
            rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
            rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
            by_contra hne
            exact α.isAntichain hx hy (fun hxy ↦ hne (congrArg Subtype.val hxy)) hab⟩
      invFun := fun s ↦
        have hs := Finset.mem_filter.mp s.2
        have hsub : ∀ a ∈ s.1, a.Nonempty := fun a ha ↦
          (Finset.mem_filter.mp (Finset.mem_powerset.mp hs.1 ha)).2
        { carrier := s.1.attach.image fun x ↦ ⟨x.1, hsub x.1 x.2⟩
          nonempty' := (Finset.attach_nonempty_iff.mpr hs.2.1).image _
          isAntichain' := by
            intro x hx y hy hne hxy
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
            exact hne (Subtype.ext (hs.2.2 a.1 a.2 b.1 b.2 hxy)) }
      left_inv := fun α ↦ by
        apply RedundancyLattice.ext
        intro x
        rw [← RedundancyLattice.mem_carrier_iff, ← RedundancyLattice.mem_carrier_iff]
        dsimp only
        rw [Finset.mem_image]
        constructor
        · rintro ⟨a, _, hax⟩
          rcases Finset.mem_image.mp a.2 with ⟨y, hy, hy_eq⟩
          have hyx : y = x := Subtype.ext (hy_eq.trans (congrArg Subtype.val hax))
          exact hyx ▸ hy
        · intro hx
          have hmem : x.1 ∈ α.carrier.image Subtype.val := Finset.mem_image_of_mem Subtype.val hx
          exact ⟨⟨x.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      right_inv := fun s ↦ by
        apply Subtype.ext
        dsimp only
        apply Finset.ext
        intro a
        rw [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hx with ⟨b, _, hbx⟩
          exact (congrArg Subtype.val hbx) ▸ b.2
        · intro ha
          have hs := Finset.mem_filter.mp s.2
          have hne_a := (Finset.mem_filter.mp (Finset.mem_powerset.mp hs.1 ha)).2
          refine ⟨⟨a, hne_a⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩ }

/-- For `N = 1` layer, the redundancy lattice has cardinality `1`. -/
theorem card_redundancyLattice_fin_one : Fintype.card (RedundancyLattice (Fin 1)) = 1 := by
  rw [card_redundancyLattice]; decide

/-- For `N = 2` layers, the redundancy lattice has cardinality `4` (the four antichains
`{{0}, {1}}`, `{{0}}`, `{{1}}`, and `{{0, 1}}`). -/
theorem card_redundancyLattice_fin_two : Fintype.card (RedundancyLattice (Fin 2)) = 4 := by
  rw [card_redundancyLattice]; decide

/-- For `N = 3` layers, the redundancy lattice has cardinality `18` (the third reduced Dedekind
number $M'(3) = 20 - 2 = 18$). -/
theorem card_redundancyLattice_fin_three : Fintype.card (RedundancyLattice (Fin 3)) = 18 := by
  rw [card_redundancyLattice]; decide

/-- Meet and join of the two incomparable singleton-layer atoms `fin2FirstAtom` (`{{0}}`) and
`fin2SecondAtom` (`{{1}}`) in `RedundancyLattice (Fin 2)`. -/
theorem fin2_redundancyLattice_meet_join :
    fin2FirstAtom ⊓ fin2SecondAtom = ⊥ ∧
      fin2FirstAtom ⊔ fin2SecondAtom = ⊤ := by
  obtain ⟨hlt0, ht0, _, _, hn01, hn10⟩ := fin2_redundancyLattice_order
  refine ⟨?_, ?_⟩
  · have hmem := Finset.mem_univ (fin2FirstAtom ⊓ fin2SecondAtom)
    rw [univ_redundancyLattice_fin2] at hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact h
    rcases Finset.mem_insert.mp h with h | h
    · exact False.elim (hn01 (inf_eq_left.mp h))
    rcases Finset.mem_insert.mp h with h | h
    · exact False.elim (hn10 (inf_eq_right.mp h))
    · rw [Finset.mem_singleton] at h
      have hle : (⊤ : RedundancyLattice (Fin 2)) ≤ fin2FirstAtom := h ▸ inf_le_left
      exact False.elim (ht0.not_ge hle)
  · have hmem := Finset.mem_univ (fin2FirstAtom ⊔ fin2SecondAtom)
    rw [univ_redundancyLattice_fin2] at hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · have hle : fin2FirstAtom ≤ (⊥ : RedundancyLattice (Fin 2)) := h ▸ le_sup_left
      exact False.elim (hlt0.not_ge hle)
    rcases Finset.mem_insert.mp h with h | h
    · exact False.elim (hn10 (sup_eq_left.mp h))
    rcases Finset.mem_insert.mp h with h | h
    · exact False.elim (hn01 (sup_eq_right.mp h))
    · exact Finset.mem_singleton.mp h

private def pair01Fin3 : {a : Finset (Fin 3) // a.Nonempty} := ⟨{0, 1}, by decide⟩
private def pair02Fin3 : {a : Finset (Fin 3) // a.Nonempty} := ⟨{0, 2}, by decide⟩
private def pair12Fin3 : {a : Finset (Fin 3) // a.Nonempty} := ⟨{1, 2}, by decide⟩

/-- Three-element pairwise-synergy antichain `{{0, 1}, {0, 2}, {1, 2}}` in
`RedundancyLattice (Fin 3)`, sitting strictly between `⊥` and `⊤`. -/
def threeLayerPairwise : RedundancyLattice (Fin 3) where
  carrier := {pair01Fin3, pair02Fin3, pair12Fin3}
  nonempty' := by simp
  isAntichain' := by
    intro x hx y hy hne hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals
      first
      | exact hne rfl
      | (revert hxy; decide)

/-- `threeLayerPairwise` has cardinality `3` and lies strictly between `⊥` and `⊤` in
`RedundancyLattice (Fin 3)`. -/
theorem threeLayerPairwise_bounds :
    threeLayerPairwise.carrier.card = 3 ∧
      (⊥ : RedundancyLattice (Fin 3)) < threeLayerPairwise ∧
      threeLayerPairwise < (⊤ : RedundancyLattice (Fin 3)) := by
  have hcard : threeLayerPairwise.carrier.card = 3 := by
    change ({pair01Fin3, pair02Fin3, pair12Fin3} : Finset _).card = 3
    decide
  refine ⟨hcard, lt_of_le_of_ne bot_le fun h ↦ ?_, lt_of_le_of_ne le_top fun h ↦ ?_⟩
  · have hm : (⟨{0}, Finset.singleton_nonempty 0⟩ : {a : Finset (Fin 3) // a.Nonempty}) ∈
        (⊥ : RedundancyLattice (Fin 3)).carrier :=
      Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    rw [h] at hm
    have hm' : (⟨{0}, Finset.singleton_nonempty 0⟩ : {a : Finset (Fin 3) // a.Nonempty}) ∈
        ({pair01Fin3, pair02Fin3, pair12Fin3} : Finset _) := hm
    revert hm'; decide
  · have hcTop : (⊤ : RedundancyLattice (Fin 3)).carrier.card = 1 := by simp
    rw [h] at hcard
    omega

/-- Three-layer multiplex benchmark `threeLayerNet : Fin 3 → SimpleGraph (Fin 4)` in which layer
`0` contains edge `{0, 1}`, layer `1` contains edge `{1, 2}`, and layer `2` contains edge `{2, 3}`,
so reaching `3` from `0` requires all three layers simultaneously. -/
def threeLayerNet : Fin 3 → SimpleGraph (Fin 4)
  | 0 => SimpleGraph.fromRel (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
  | 1 => SimpleGraph.fromRel (fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
  | 2 => SimpleGraph.fromRel (fun u v ↦ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))

private lemma layerUnion_adj_iff {ι V : Type*} {G : ι → SimpleGraph V} {a : Finset ι} {u v : V} :
    (layerUnion G a).Adj u v ↔ ∃ i ∈ a, (G i).Adj u v := by
  classical
  rw [layerUnion_def]
  induction a using Finset.induction_on with
  | empty => simp
  | insert j s _ ih => simp [Finset.sup_insert, ih]

/-- Genuine three-layer (`N = 3`) higher-order synergy benchmark: in `threeLayerNet`, vertices `0`
and `3` are disconnected in every proper subset of layers ($f_\cap^\beta(0, 3) = 0$ for all
$\beta < \top$), while connected at hop distance `3` in the full three-layer union, so the top
three-way synergy atom `pairAtom threeLayerNet ⊤ 0 3` equals `1 / 3 > 0` and `⊤` is the unique
dominant character of `(0, 3)`. -/
theorem threeLayerNet_top_synergy_pos :
    pairAtom threeLayerNet ⊤ 0 3 = 1 / 3 ∧
      0 < globalNetworkAtom threeLayerNet ⊤ ∧
      (∀ α : RedundancyLattice (Fin 3), IsDominantCharacter threeLayerNet 0 3 α ↔ α = ⊤) := by
  have hnot_reach_proper : ∀ a : Finset (Fin 3), a ≠ Finset.univ →
      ¬(layerUnion threeLayerNet a).Reachable 0 3 := by
    intro a ha hr
    have hnot_all : ¬((0 : Fin 3) ∈ a ∧ (1 : Fin 3) ∈ a ∧ (2 : Fin 3) ∈ a) := by
      rintro ⟨h0, h1, h2⟩
      apply ha
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    obtain ⟨p⟩ := hr
    have hall : ∀ {u v : Fin 4}, (layerUnion threeLayerNet a).Walk u v →
        ((0 : Fin 3) ∉ a → (u = 0 → v = 0)) ∧
        ((1 : Fin 3) ∉ a → (u ≤ 1 → v ≤ 1)) ∧
        ((2 : Fin 3) ∉ a → (u ≤ 2 → v ≤ 2)) := by
      intro u v w
      induction w with
      | nil => exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩
      | @cons x y z hadj rest ih =>
        obtain ⟨i, hia, hadji⟩ := layerUnion_adj_iff.mp hadj
        refine ⟨fun h0 hx0 ↦ ih.1 h0 ?_, fun h1 hx1 ↦ ih.2.1 h1 ?_, fun h2 hx2 ↦ ih.2.2 h2 ?_⟩
        · subst hx0
          fin_cases i
          · exact False.elim (h0 hia)
          · simp [threeLayerNet, SimpleGraph.fromRel_adj] at hadji
          · simp [threeLayerNet, SimpleGraph.fromRel_adj] at hadji
        · fin_cases i
          · simp only [threeLayerNet, SimpleGraph.fromRel_adj] at hadji
            omega
          · exact False.elim (h1 hia)
          · simp only [threeLayerNet, SimpleGraph.fromRel_adj] at hadji
            omega
        · fin_cases i
          · simp only [threeLayerNet, SimpleGraph.fromRel_adj] at hadji
            omega
          · simp only [threeLayerNet, SimpleGraph.fromRel_adj] at hadji
            omega
          · exact False.elim (h2 hia)
    have hp := hall p
    by_cases h0 : (0 : Fin 3) ∈ a
    · by_cases h1 : (1 : Fin 3) ∈ a
      · have h2 : (2 : Fin 3) ∉ a := fun h2 ↦ hnot_all ⟨h0, h1, h2⟩
        have hle := hp.2.2 h2 (by decide)
        revert hle; decide
      · have hle := hp.2.1 h1 (by decide)
        revert hle; decide
    · have heq := hp.1 h0 rfl
      revert heq; decide
  have hred_lt_top : ∀ β : RedundancyLattice (Fin 3), β < ⊤ →
      pairRedundancy threeLayerNet β 0 3 = 0 := by
    intro β hβ
    obtain ⟨b, hb⟩ := β.nonempty
    have hb_ne : b.1 ≠ Finset.univ := by
      intro huniv
      apply hβ.ne
      apply RedundancyLattice.ext
      intro t
      rw [← RedundancyLattice.mem_carrier_iff, ← RedundancyLattice.mem_carrier_iff,
        RedundancyLattice.carrier_top, Finset.mem_singleton]
      have hb_eq : b = ⟨Finset.univ, Finset.univ_nonempty⟩ := Subtype.ext huniv
      constructor
      · intro ht
        have htb_le : t ≤ b := show t.1 ⊆ b.1 from huniv ▸ Finset.subset_univ t.1
        have htb : t = b := by
          by_contra hne
          exact β.isAntichain ht hb hne htb_le
        exact htb.trans hb_eq
      · rintro rfl
        exact hb_eq ▸ hb
    apply le_antisymm _ (pairRedundancy_nonneg threeLayerNet β 0 3)
    have hle := Finset.inf'_le
      (fun a : {s : Finset (Fin 3) // s.Nonempty} ↦
        pairEfficiency (layerUnion threeLayerNet a.1) 0 3) hb
    rwa [pairEfficiency_of_not_reachable (hnot_reach_proper b.1 hb_ne)] at hle
  have hatom_lt_top : ∀ β : RedundancyLattice (Fin 3), β < ⊤ →
      pairAtom threeLayerNet β 0 3 = 0 := by
    intro β hβ
    apply le_antisymm _ (pairAtom_nonneg threeLayerNet β 0 3)
    have hsum := sum_Iic_pairAtom threeLayerNet β 0 3
    rw [hred_lt_top β hβ] at hsum
    have hle := Finset.single_le_sum (fun γ _ ↦ pairAtom_nonneg threeLayerNet γ 0 3)
      (Finset.mem_Iic.mpr (le_refl β))
    linarith
  have hdist_univ : (layerUnion threeLayerNet Finset.univ).dist 0 3 = 3 := by
    have hadj01 : (layerUnion threeLayerNet Finset.univ).Adj 0 1 :=
      layerUnion_adj_iff.mpr
        ⟨0, Finset.mem_univ 0, by simp [threeLayerNet, SimpleGraph.fromRel_adj]⟩
    have hadj12 : (layerUnion threeLayerNet Finset.univ).Adj 1 2 :=
      layerUnion_adj_iff.mpr
        ⟨1, Finset.mem_univ 1, by simp [threeLayerNet, SimpleGraph.fromRel_adj]⟩
    have hadj23 : (layerUnion threeLayerNet Finset.univ).Adj 2 3 :=
      layerUnion_adj_iff.mpr
        ⟨2, Finset.mem_univ 2, by simp [threeLayerNet, SimpleGraph.fromRel_adj]⟩
    let w3 : (layerUnion threeLayerNet Finset.univ).Walk 0 3 :=
      Walk.cons hadj01 (Walk.cons hadj12 (Walk.cons hadj23 Walk.nil))
    have hle3 : (layerUnion threeLayerNet Finset.univ).dist 0 3 ≤ 3 := SimpleGraph.dist_le w3
    have step_bound : ∀ {x y : Fin 4},
        (layerUnion threeLayerNet Finset.univ).Adj x y → (y : ℕ) ≤ (x : ℕ) + 1 := by
      intro x y hadj
      obtain ⟨i, _, hi⟩ := layerUnion_adj_iff.mp hadj
      fin_cases i <;> simp only [threeLayerNet, SimpleGraph.fromRel_adj] at hi <;> omega
    have hwalk_lb : ∀ {x y : Fin 4} (p : (layerUnion threeLayerNet Finset.univ).Walk x y),
        (y : ℕ) ≤ (x : ℕ) + p.length := by
      intro x y p
      induction p with
      | nil => simp
      | @cons a b c hadj q ih =>
        have hab := step_bound hadj
        simp only [Walk.length_cons]
        omega
    obtain ⟨q, hq⟩ := w3.reachable.exists_walk_length_eq_dist
    have hge3 : (3 : ℕ) ≤ 0 + q.length := hwalk_lb q
    omega
  have htop_atom : pairAtom threeLayerNet ⊤ 0 3 = 1 / 3 := by
    rw [pairAtom_eq_sub_sum_Iio, pairRedundancy_top, pairEfficiency_def, hdist_univ]
    have hzero : ∑ β ∈ Finset.Iio (⊤ : RedundancyLattice (Fin 3)),
        pairAtom threeLayerNet β 0 3 = 0 :=
      Finset.sum_eq_zero fun β hβ ↦ hatom_lt_top β (Finset.mem_Iio.mp hβ)
    rw [hzero]
    norm_num
  have hglob_pos : 0 < globalNetworkAtom threeLayerNet ⊤ := by
    rw [globalNetworkAtom_eq_expectedUtility, expectedUtility_def]
    have hw_pos : 0 < uniformDistinctPairWeight (Fin 4) (0, 3) := by
      change 0 < if ((0 : Fin 4), (3 : Fin 4)).1 = (0, 3).2 then 0
        else ((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) : ℕ) : ℝ)⁻¹
      norm_num
    exact Finset.sum_pos'
      (fun ω _ ↦ mul_nonneg (uniformDistinctPairWeight_nonneg (Fin 4) ω)
        (pairAtom_nonneg threeLayerNet ⊤ ω.1 ω.2))
      ⟨(0, 3), Finset.mem_univ _, mul_pos hw_pos (by rw [htop_atom]; norm_num)⟩
  refine ⟨htop_atom, hglob_pos, fun α ↦ ?_⟩
  constructor
  · intro hdom
    by_contra hne
    have hlt : α < ⊤ := lt_of_le_of_ne le_top hne
    have h0 := hatom_lt_top α hlt
    linarith [hdom.1]
  · rintro rfl
    exact ⟨by rw [htop_atom]; norm_num, fun β hlt ↦ absurd hlt (not_lt_of_ge le_top)⟩

end RedundancyLatticeBenchmarks

end Papers.arxiv_2306_01645
