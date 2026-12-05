module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Manoussakis, "Efficient maximal
   cliques enumeration in weakly closed graphs", arXiv:2303.02390,
   https://arxiv.org/abs/2303.02390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Core Definitions for `arXiv:2303.02390`

Core definitions and basic API for George Manoussakis, *"Efficient maximal cliques enumeration in
weakly closed graphs"* (`arXiv:2303.02390`), covering:

- Definition 1 (`main.tex:57-59`): `c`-closed graphs (`IsCClosed`) and the extremal maximal clique
  function `F(n, c)` (`maxMaximalCliquesCClosed`).
- Definition 2 (`main.tex:63-68`): `c`-bad pairs (`IsBadPair`) and weakly `c`-closed graphs
  (`IsWeaklyCClosedOrdering`, `IsWeaklyCClosed`).
- Recursive step subgraphs (`main.tex:140-143, 171-184`): non-neighbor sets `A_i`
  (`stepNonNeighbors`), wedge neighborhoods `N_H(u)` (`stepWedgeNeighbors`), both candidate
  interpretations of `G_{v_i}` (graph union `stepUnionGraph` and induced union `stepInducedGraph`),
  and valid vertex orderings `σ_c` (`IsValidSigmaC`).
- Algorithm 1 (`CClosedClique`, `main.tex:93-122`), the `DoubleScan` prefix-tree procedure
  (`main.tex:226-293`), its order-independent prefix/suffix idealization, and Algorithm 2
  (`CClosedClique2`, `main.tex:198-212`).

All results in this package are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_02390

/-! ### Definitions 1 and 2: `c`-Closed and Weakly `c`-Closed Graphs -/

section ClosureDefs

variable {V : Type*}

/-- Definition 1 (`main.tex:57-59`): a graph `G` is `c`-closed if every pair of distinct vertices
with at least `c` common neighbors is adjacent in `G`. -/
def IsCClosed (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → (c : ℕ∞) ≤ (G.commonNeighbors u v).encard → G.Adj u v

/-- Definition 2 (`main.tex:63-68`): a `c`-bad pair in `G` is a pair of distinct non-adjacent
vertices having at least `c` common neighbors. -/
def IsBadPair (G : SimpleGraph V) (c : ℕ) (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ (c : ℕ∞) ≤ (G.commonNeighbors u v).encard

/-- A graph is `c`-closed iff it has no `c`-bad pair. -/
theorem isCClosed_iff_no_badPair {G : SimpleGraph V} {c : ℕ} :
    IsCClosed G c ↔ ∀ u v, ¬ IsBadPair G c u v := by
  constructor
  · intro h u v ⟨hne, hna, hcn⟩
    exact hna (h hne hcn)
  · intro h u v hne hcn
    by_contra hna
    exact h u v ⟨hne, hna, hcn⟩

/-- `IsCClosed` is monotone in `c`. -/
theorem IsCClosed.mono {G : SimpleGraph V} {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (hG : IsCClosed G c₁) : IsCClosed G c₂ := fun _ _ hne hcn ↦
  hG hne (le_trans (Nat.cast_le.mpr hc) hcn)

/-- An induced subgraph of a `c`-closed graph is `c`-closed. -/
theorem IsCClosed.induce {G : SimpleGraph V} {c : ℕ} (hG : IsCClosed G c) (S : Set V) :
    IsCClosed (G.induce S) c := by
  intro u v hne hcn
  have hsub : Subtype.val '' ((G.induce S).commonNeighbors u v) ⊆ G.commonNeighbors u.1 v.1 := by
    rintro _ ⟨w, ⟨huw, hvw⟩, rfl⟩
    exact ⟨huw, hvw⟩
  have hle : ((G.induce S).commonNeighbors u v).encard ≤ (G.commonNeighbors u.1 v.1).encard := by
    calc ((G.induce S).commonNeighbors u v).encard
        = (Subtype.val '' ((G.induce S).commonNeighbors u v)).encard :=
          (Subtype.val_injective.encard_image _).symm
      _ ≤ (G.commonNeighbors u.1 v.1).encard := Set.encard_le_encard hsub
  exact hG (Subtype.coe_ne_coe.mpr hne) (le_trans hcn hle)

/-- The complete graph `⊤` is `c`-closed for every `c`. -/
theorem isCClosed_top (c : ℕ) : IsCClosed (⊤ : SimpleGraph V) c :=
  fun _ _ hne _ ↦ hne

/-- On a finite graph, `IsCClosed` matches the `commonNeighborCount` characterization from
`PaperLib.Combinatorics.SimpleGraph.ClusteringCoefficient`. -/
theorem isCClosed_iff_commonNeighborCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℕ) :
    IsCClosed G c ↔ ∀ ⦃u v : V⦄, u ≠ v → c ≤ G.commonNeighborCount u v → G.Adj u v := by
  have henc : ∀ u v : V, (G.commonNeighbors u v).encard = (G.commonNeighborCount u v : ℕ∞) := by
    intro u v
    rw [← SimpleGraph.coe_commonNeighborFinset G u v, Set.encard_coe_eq_coe_finsetCard,
      SimpleGraph.commonNeighborCount_def]
  constructor
  · intro h u v hne hcnt
    exact h hne (by rw [henc]; exact Nat.cast_le.mpr hcnt)
  · intro h u v hne hcnt
    exact h hne (Nat.cast_le.mp (by rwa [← henc]))

/-- On a finite graph, `IsBadPair` matches `commonNeighborCount`. -/
theorem isBadPair_iff_commonNeighborCount [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℕ) (u v : V) :
    IsBadPair G c u v ↔ u ≠ v ∧ ¬ G.Adj u v ∧ c ≤ G.commonNeighborCount u v := by
  have henc : (G.commonNeighbors u v).encard = (G.commonNeighborCount u v : ℕ∞) := by
    rw [← SimpleGraph.coe_commonNeighborFinset G u v, Set.encard_coe_eq_coe_finsetCard,
      SimpleGraph.commonNeighborCount_def]
  simp only [IsBadPair, henc, Nat.cast_le]

/-- Suffix vertex set `V_i = {v_i, v_{i+1}, ..., v_n}` (`main.tex:141`) for an ordering
`σ : Fin n ≃ V`. -/
def suffixSet {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) : Set V :=
  {v | i ≤ σ.symm v}

/-- Membership characterization for `suffixSet`. -/
theorem mem_suffixSet_iff {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) {v : V} :
    v ∈ suffixSet σ i ↔ i ≤ σ.symm v := Iff.rfl

/-- The `i`-th vertex `σ i` belongs to `suffixSet σ i`. -/
theorem mem_suffixSet_self {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) :
    σ i ∈ suffixSet σ i := by
  simp [suffixSet]

/-- `σ j ∈ suffixSet σ i ↔ i ≤ j`. -/
theorem apply_mem_suffixSet_iff {n : ℕ} (σ : Fin n ≃ V) (i j : Fin n) :
    σ j ∈ suffixSet σ i ↔ i ≤ j := by
  simp [suffixSet]

/-- `suffixSet σ 0 = Set.univ` when `n > 0`. -/
theorem suffixSet_zero {n : ℕ} [NeZero n] (σ : Fin n ≃ V) :
    suffixSet σ 0 = Set.univ := by
  ext v
  simp [suffixSet]

/-- `suffixSet σ ⟨0, hn⟩ = Set.univ` for any proof `hn : 0 < n`. -/
theorem suffixSet_zero_mk {n : ℕ} (hn : 0 < n) (σ : Fin n ≃ V) :
    suffixSet σ ⟨0, hn⟩ = Set.univ := by
  ext v
  simp [suffixSet, Fin.le_def]

/-- `suffixSet σ i` as a `Finset V`. -/
def suffixFinset {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) : Finset V :=
  (Finset.univ.filter fun j : Fin n ↦ i ≤ j).map σ.toEmbedding

/-- Membership in `suffixFinset`. -/
theorem mem_suffixFinset_iff {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) {v : V} :
    v ∈ suffixFinset σ i ↔ v ∈ suffixSet σ i := by
  simp only [suffixFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding, suffixSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hij, rfl⟩
    simpa using hij
  · intro h
    exact ⟨σ.symm v, h, σ.apply_symm_apply v⟩

/-- Coercion of `suffixFinset` to `Set V`. -/
theorem coe_suffixFinset {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) :
    (suffixFinset σ i : Set V) = suffixSet σ i := by
  ext v
  exact mem_suffixFinset_iff σ i

/-- Definition 2 (`main.tex:63-68`): an ordering `σ : Fin n ≃ V` witnesses that `G` is weakly
`c`-closed if for every `i`, `σ i` is in no `c`-bad pair in `G[V_i]`. -/
def IsWeaklyCClosedOrdering (G : SimpleGraph V) (c : ℕ) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ (i : Fin n) (x : suffixSet σ i),
    ¬ IsBadPair (G.induce (suffixSet σ i)) c ⟨σ i, mem_suffixSet_self σ i⟩ x

/-- Definition 2 (`main.tex:63-68`): a graph `G` is weakly `c`-closed if there exists a vertex
ordering witnessing `IsWeaklyCClosedOrdering G c`. -/
def IsWeaklyCClosed (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ (n : ℕ) (σ : Fin n ≃ V), IsWeaklyCClosedOrdering G c σ

/-- Semantic characterization of `IsWeaklyCClosedOrdering` in terms of `G.commonNeighbors`. -/
theorem isWeaklyCClosedOrdering_iff_no_badPair {G : SimpleGraph V} {c : ℕ} {n : ℕ}
    {σ : Fin n ≃ V} :
    IsWeaklyCClosedOrdering G c σ ↔
      ∀ (i : Fin n) (x : suffixSet σ i),
        ¬ (⟨σ i, mem_suffixSet_self σ i⟩ ≠ x ∧
          ¬ G.Adj (σ i) x.1 ∧
          (c : ℕ∞) ≤ ((G.induce (suffixSet σ i)).commonNeighbors
            ⟨σ i, mem_suffixSet_self σ i⟩ x).encard) := Iff.rfl

/-- Semantic characterization of `IsWeaklyCClosed`. -/
theorem isWeaklyCClosed_iff_exists_ordering {G : SimpleGraph V} {c : ℕ} :
    IsWeaklyCClosed G c ↔ ∃ (n : ℕ) (σ : Fin n ≃ V), IsWeaklyCClosedOrdering G c σ := Iff.rfl

/-- Every ordering of a `c`-closed graph is a weakly `c`-closed ordering. -/
theorem IsCClosed.isWeaklyCClosedOrdering {G : SimpleGraph V} {c : ℕ} (hG : IsCClosed G c)
    {n : ℕ} (σ : Fin n ≃ V) : IsWeaklyCClosedOrdering G c σ := by
  intro i x
  exact isCClosed_iff_no_badPair.mp (hG.induce (suffixSet σ i)) _ _

/-- Every finite `c`-closed graph is weakly `c`-closed. -/
theorem IsCClosed.isWeaklyCClosed [Finite V] {G : SimpleGraph V} {c : ℕ} (hG : IsCClosed G c) :
    IsWeaklyCClosed G c := by
  have _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, (Fintype.equivFin V).symm, hG.isWeaklyCClosedOrdering _⟩

/-- `IsWeaklyCClosedOrdering` is monotone in `c`. -/
theorem IsWeaklyCClosedOrdering.mono {G : SimpleGraph V} {c₁ c₂ : ℕ} {n : ℕ} {σ : Fin n ≃ V}
    (hc : c₁ ≤ c₂) (h : IsWeaklyCClosedOrdering G c₁ σ) : IsWeaklyCClosedOrdering G c₂ σ := by
  intro i x ⟨hne, hna, hcn⟩
  exact h i x ⟨hne, hna, le_trans (Nat.cast_le.mpr hc) hcn⟩

/-- `IsWeaklyCClosed` is monotone in `c`. -/
theorem IsWeaklyCClosed.mono {G : SimpleGraph V} {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (h : IsWeaklyCClosed G c₁) : IsWeaklyCClosed G c₂ := by
  rcases h with ⟨n, σ, hσ⟩
  exact ⟨n, σ, hσ.mono hc⟩

end ClosureDefs

/-! ### Extremal Function `F(n, c)` (`main.tex:145-151`) -/

section ExtremalMaxCliques

/-- The maximum possible number of maximal cliques in a `c`-closed graph on `n` vertices, denoted
`F(n, c)` in `main.tex:145-146`. -/
noncomputable def maxMaximalCliquesCClosed (n c : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (G : SimpleGraph (Fin n)), IsCClosed G c ∧ G.maximalCliquesFinset.card = k}

/-- The set of maximal-clique counts of `c`-closed graphs on `Fin n` is nonempty. -/
theorem cClosed_cliqueCountSet_nonempty (n c : ℕ) :
    {k : ℕ | ∃ (G : SimpleGraph (Fin n)),
      IsCClosed G c ∧ G.maximalCliquesFinset.card = k}.Nonempty :=
  ⟨(⊤ : SimpleGraph (Fin n)).maximalCliquesFinset.card, ⊤, isCClosed_top c, rfl⟩

/-- The set of maximal-clique counts of `c`-closed graphs on `Fin n` is bounded above by `2 ^ n`. -/
theorem cClosed_cliqueCountSet_bddAbove (n c : ℕ) :
    BddAbove {k : ℕ | ∃ (G : SimpleGraph (Fin n)),
      IsCClosed G c ∧ G.maximalCliquesFinset.card = k} := by
  refine ⟨2 ^ n, ?_⟩
  rintro k ⟨G, -, rfl⟩
  calc G.maximalCliquesFinset.card
      ≤ (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ n := by simp

/-- Every `c`-closed graph on `Fin n` has at most `maxMaximalCliquesCClosed n c` maximal cliques. -/
theorem card_maximalCliquesFinset_le_maxMaximalCliquesCClosed {n c : ℕ}
    (G : SimpleGraph (Fin n)) (hG : IsCClosed G c) :
    G.maximalCliquesFinset.card ≤ maxMaximalCliquesCClosed n c :=
  le_csSup (cClosed_cliqueCountSet_bddAbove n c) ⟨G, hG, rfl⟩

/-- `maxMaximalCliquesCClosed n c ≤ B` iff every `c`-closed graph on `Fin n` has at most `B`
maximal cliques. -/
theorem maxMaximalCliquesCClosed_le_iff {n c B : ℕ} :
    maxMaximalCliquesCClosed n c ≤ B ↔
      ∀ (G : SimpleGraph (Fin n)), IsCClosed G c → G.maximalCliquesFinset.card ≤ B := by
  constructor
  · intro h G hG
    exact le_trans (card_maximalCliquesFinset_le_maxMaximalCliquesCClosed G hG) h
  · intro h
    refine csSup_le (cClosed_cliqueCountSet_nonempty n c) ?_
    rintro k ⟨G, hG, rfl⟩
    exact h G hG

/-- `maxMaximalCliquesCClosed n c` is attained by some `c`-closed graph on `Fin n`. -/
theorem exists_graph_card_eq_maxMaximalCliquesCClosed (n c : ℕ) :
    ∃ (G : SimpleGraph (Fin n)),
      IsCClosed G c ∧ G.maximalCliquesFinset.card = maxMaximalCliquesCClosed n c :=
  Nat.sSup_mem (cClosed_cliqueCountSet_nonempty n c) (cClosed_cliqueCountSet_bddAbove n c)

end ExtremalMaxCliques

/-! ### Recursive-Step Subgraphs `A_i`, `N_H(u)`, and `G_{v_i}` (`main.tex:140-143, 171-184`) -/

section StepSubgraphs

variable {V : Type*} {n : ℕ}

/-- Set `A_i = V_i \ (N(v_i) ∪ {v_i})` (`main.tex:142`): vertices strictly after `σ i` that are
non-adjacent to `σ i`. -/
def stepNonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) :
    Finset V :=
  (Finset.univ.filter fun j : Fin n ↦ i < j ∧ ¬ G.Adj (σ i) (σ j)).map σ.toEmbedding

/-- Membership characterization of `stepNonNeighbors`. -/
theorem mem_stepNonNeighbors_iff (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (i : Fin n) {u : V} :
    u ∈ stepNonNeighbors G σ i ↔ i < σ.symm u ∧ ¬ G.Adj (σ i) u := by
  simp only [stepNonNeighbors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, ⟨hij, hna⟩, rfl⟩
    simpa using And.intro hij hna
  · rintro ⟨hij, hna⟩
    exact ⟨σ.symm u, ⟨hij, by simpa using hna⟩, σ.apply_symm_apply u⟩

/-- Every `u ∈ stepNonNeighbors G σ i` lies in `suffixSet σ i` and is distinct from `σ i`. -/
theorem mem_suffixSet_of_mem_stepNonNeighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : Fin n ≃ V} {i : Fin n} {u : V} (hu : u ∈ stepNonNeighbors G σ i) :
    u ∈ suffixSet σ i ∧ u ≠ σ i ∧ ¬ G.Adj (σ i) u := by
  rw [mem_stepNonNeighbors_iff] at hu
  refine ⟨le_of_lt hu.1, ?_, hu.2⟩
  intro h
  subst h
  exact lt_irrefl i (by simpa using hu.1)

/-- Cardinality bound `|A_i| < n` (in fact `|A_i| ≤ n - 1 - i`). -/
theorem card_stepNonNeighbors_le (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (i : Fin n) : (stepNonNeighbors G σ i).card ≤ n := by
  calc (stepNonNeighbors G σ i).card
      = (Finset.univ.filter fun j : Fin n ↦ i < j ∧ ¬ G.Adj (σ i) (σ j)).card :=
        Finset.card_map _
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := Fintype.card_fin n

/-- Wedge neighborhood `N_H(u)` in `G[V_i]` (`main.tex:111-116, 171`): vertices in `V_i` that are
common neighbors of `σ i` and `u`. For `u ∈ A_i`, these are exactly the midpoints of induced
2-paths (wedges) `σ i - w - u` inside `G[V_i]`. -/
def stepWedgeNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n)
    (u : V) : Finset V :=
  (Finset.univ.filter fun j : Fin n ↦ i ≤ j ∧ G.Adj (σ i) (σ j) ∧ G.Adj u (σ j)).map
    σ.toEmbedding

/-- Membership characterization of `stepWedgeNeighbors`. -/
theorem mem_stepWedgeNeighbors_iff (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (i : Fin n) (u : V) {w : V} :
    w ∈ stepWedgeNeighbors G σ i u ↔ w ∈ suffixSet σ i ∧ G.Adj (σ i) w ∧ G.Adj u w := by
  simp only [stepWedgeNeighbors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding, suffixSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, ⟨hij, h1, h2⟩, rfl⟩
    simpa using And.intro hij (And.intro h1 h2)
  · rintro ⟨hij, h1, h2⟩
    exact ⟨σ.symm w, ⟨hij, by simpa using h1, by simpa using h2⟩, σ.apply_symm_apply w⟩

/-- Under a weakly `c`-closed ordering, every `u ∈ A_i` has `|N_H(u)| < c` (so `|N_H(u)| ≤ c - 1`).
-/
theorem card_stepWedgeNeighbors_lt {G : SimpleGraph V} [DecidableRel G.Adj] {c : ℕ}
    {σ : Fin n ≃ V} (hσ : IsWeaklyCClosedOrdering G c σ) (i : Fin n) {u : V}
    (hu : u ∈ stepNonNeighbors G σ i) : (stepWedgeNeighbors G σ i u).card < c := by
  have ⟨huS, hune, huna⟩ := mem_suffixSet_of_mem_stepNonNeighbors hu
  have hnb := hσ i ⟨u, huS⟩
  have hne : (⟨σ i, mem_suffixSet_self σ i⟩ : suffixSet σ i) ≠ ⟨u, huS⟩ := by
    intro heq
    exact hune (congrArg Subtype.val heq).symm
  have hna : ¬ (G.induce (suffixSet σ i)).Adj ⟨σ i, mem_suffixSet_self σ i⟩ ⟨u, huS⟩ := huna
  have hlt_enc : ((G.induce (suffixSet σ i)).commonNeighbors
      ⟨σ i, mem_suffixSet_self σ i⟩ ⟨u, huS⟩).encard < (c : ℕ∞) := by
    by_contra hge
    push Not at hge
    exact hnb ⟨hne, hna, hge⟩
  have himg : Subtype.val '' ((G.induce (suffixSet σ i)).commonNeighbors
      ⟨σ i, mem_suffixSet_self σ i⟩ ⟨u, huS⟩) = (stepWedgeNeighbors G σ i u : Set V) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_commonNeighbors, SimpleGraph.induce_adj,
      Finset.mem_coe, mem_stepWedgeNeighbors_iff]
    constructor
    · rintro ⟨⟨x, hxS⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨hxS, h1, h2⟩
    · rintro ⟨hwS, h1, h2⟩
      exact ⟨⟨w, hwS⟩, ⟨h1, h2⟩, rfl⟩
  have heq : ((G.induce (suffixSet σ i)).commonNeighbors
      ⟨σ i, mem_suffixSet_self σ i⟩ ⟨u, huS⟩).encard = ((stepWedgeNeighbors G σ i u).card : ℕ∞) :=
    by
      rw [← Subtype.val_injective.encard_image, himg, Set.encard_coe_eq_coe_finsetCard]
  rw [heq] at hlt_enc
  exact Nat.cast_lt.mp hlt_enc

/-- The vertex union `V(G_{v_i}) = ⋃_{u ∈ A_i} N_H(u)` (`main.tex:171`). -/
def stepVertexUnion [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (i : Fin n) : Finset V :=
  (stepNonNeighbors G σ i).biUnion (stepWedgeNeighbors G σ i)

/-- Membership in `stepVertexUnion`. -/
theorem mem_stepVertexUnion_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) (i : Fin n) {w : V} :
    w ∈ stepVertexUnion G σ i ↔
      ∃ u ∈ stepNonNeighbors G σ i, w ∈ stepWedgeNeighbors G σ i u := by
  simp [stepVertexUnion]

/-- Graph-union interpretation of `G_{v_i} = ⋃_{u ∈ A_i} G[N_H(u)]` (`main.tex:171`): vertices are
`stepVertexUnion G σ i`, and two vertices are adjacent iff they are adjacent in `G` and share some
`N_H(u)` for `u ∈ A_i`. -/
def stepUnionGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (i : Fin n) : SimpleGraph (stepVertexUnion G σ i : Set V) where
  Adj x y := G.Adj x.1 y.1 ∧
    ∃ u ∈ stepNonNeighbors G σ i,
      x.1 ∈ stepWedgeNeighbors G σ i u ∧ y.1 ∈ stepWedgeNeighbors G σ i u
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨u, hu, hx, hy⟩ := h.2; ⟨u, hu, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Induced-subgraph interpretation of `G_{v_i} = G[⋃_{u ∈ A_i} N_H(u)]`. -/
def stepInducedGraph [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (i : Fin n) : SimpleGraph (stepVertexUnion G σ i : Set V) :=
  G.induce (stepVertexUnion G σ i : Set V)

/-- Adjacency characterization of `stepUnionGraph`. -/
theorem stepUnionGraph_adj_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) (i : Fin n) (x y : (stepVertexUnion G σ i : Set V)) :
    (stepUnionGraph G σ i).Adj x y ↔
      G.Adj x.1 y.1 ∧
      ∃ u ∈ stepNonNeighbors G σ i,
        x.1 ∈ stepWedgeNeighbors G σ i u ∧ y.1 ∈ stepWedgeNeighbors G σ i u := Iff.rfl

/-- Adjacency characterization of `stepInducedGraph`. -/
theorem stepInducedGraph_adj_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) (i : Fin n) (x y : (stepVertexUnion G σ i : Set V)) :
    (stepInducedGraph G σ i).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Every edge of `stepUnionGraph` is an edge of `stepInducedGraph`. -/
theorem stepUnionGraph_le_stepInducedGraph [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) :
    stepUnionGraph G σ i ≤ stepInducedGraph G σ i :=
  fun _ _ h ↦ h.1

/-- Lifted maximal cliques of `G[N_H(u)]` as subsets of `V`. -/
noncomputable def wedgeMaximalCliques (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (i : Fin n) (u : V) : Finset (Finset V) :=
  let _ : Fintype (stepWedgeNeighbors G σ i u : Set V) := Finset.fintypeCoeSort _
  (G.induce (stepWedgeNeighbors G σ i u : Set V)).maximalCliquesFinset.map
    ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩

/-- Characterization of `K ∈ wedgeMaximalCliques G σ i u`: `K ⊆ N_H(u)`, `K` is a clique in `G`,
and no vertex of `N_H(u) \ K` is adjacent to all of `K`. -/
theorem mem_wedgeMaximalCliques_iff (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (i : Fin n) (u : V) {K : Finset V} :
    K ∈ wedgeMaximalCliques G σ i u ↔
      K ⊆ stepWedgeNeighbors G σ i u ∧
      G.IsClique (K : Set V) ∧
      ∀ w ∈ stepWedgeNeighbors G σ i u, w ∉ K → ∃ y ∈ K, ¬ G.Adj w y := by
  classical
  set S := stepWedgeNeighbors G σ i u
  have hmem : K ∈ wedgeMaximalCliques G σ i u ↔
      ∃ C : Finset (S : Set V),
        Maximal (G.induce (S : Set V)).IsClique (C : Set (S : Set V)) ∧
        C.map ⟨Subtype.val, Subtype.val_injective⟩ = K := by
    simp [wedgeMaximalCliques, SimpleGraph.mem_maximalCliquesFinset_iff, S]
  rw [hmem]
  constructor
  · rintro ⟨C, hCmax, rfl⟩
    rw [SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj] at hCmax
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
      exact hy
    · intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      exact hCmax.1 hx' hy' (fun h ↦ hxy (congrArg Subtype.val h))
    · intro w hwS hwK
      have hwC : (⟨w, hwS⟩ : (S : Set V)) ∉ (C : Set (S : Set V)) := by
        intro hwC
        exact hwK (Finset.mem_map.mpr ⟨⟨w, hwS⟩, hwC, rfl⟩)
      rcases hCmax.2 ⟨w, hwS⟩ hwC with ⟨y, hyC, hna⟩
      exact ⟨y.1, Finset.mem_map.mpr ⟨y, hyC, rfl⟩, hna⟩
  · rintro ⟨hsub, hcl, hmax⟩
    let C : Finset (S : Set V) := K.attach.map
      ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hmap : C.map ⟨Subtype.val, Subtype.val_injective⟩ = K := by
      ext x
      simp only [C, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
        exact ha
      · intro hx
        exact ⟨⟨x, hsub hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    refine ⟨C, ?_, hmap⟩
    rw [SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hxK : x.1 ∈ K := by
        rw [← hmap]
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      have hyK : y.1 ∈ K := by
        rw [← hmap]
        exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
      exact hcl hxK hyK (Subtype.coe_ne_coe.mpr hxy)
    · intro x hxC
      have hxK : x.1 ∉ K := by
        intro hxK
        exact hxC (Finset.mem_map.mpr ⟨⟨x.1, hxK⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
      rcases hmax x.1 x.2 hxK with ⟨y, hyK, hna⟩
      exact ⟨⟨y, hsub hyK⟩, Finset.mem_map.mpr ⟨⟨y, hyK⟩, Finset.mem_attach _ _, rfl⟩, hna⟩

/-- Cardinality of `wedgeMaximalCliques G σ i u` equals that of
`(G.induce (stepWedgeNeighbors G σ i u : Set V)).maximalCliquesFinset`. -/
theorem card_wedgeMaximalCliques (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (i : Fin n) (u : V) :
    (wedgeMaximalCliques G σ i u).card =
      let _ : Fintype (stepWedgeNeighbors G σ i u : Set V) := Finset.fintypeCoeSort _
      (G.induce (stepWedgeNeighbors G σ i u : Set V)).maximalCliquesFinset.card := by
  simp [wedgeMaximalCliques]

/-- Lifted maximal cliques of `stepUnionGraph G σ i` as subsets of `V`. -/
noncomputable def stepUnionMaximalCliques [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) : Finset (Finset V) :=
  let _ : Fintype (stepVertexUnion G σ i : Set V) := Finset.fintypeCoeSort _
  (stepUnionGraph G σ i).maximalCliquesFinset.map
    ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩

/-- Lifted maximal cliques of `stepInducedGraph G σ i` as subsets of `V`. -/
noncomputable def stepInducedMaximalCliques [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) : Finset (Finset V) :=
  let _ : Fintype (stepVertexUnion G σ i : Set V) := Finset.fintypeCoeSort _
  (stepInducedGraph G σ i).maximalCliquesFinset.map
    ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩, Finset.map_injective _⟩

/-- Cardinality of `stepUnionMaximalCliques G σ i` equals
`(stepUnionGraph G σ i).maximalCliquesFinset.card`. -/
theorem card_stepUnionMaximalCliques [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) :
    (stepUnionMaximalCliques G σ i).card =
      let _ : Fintype (stepVertexUnion G σ i : Set V) := Finset.fintypeCoeSort _
      (stepUnionGraph G σ i).maximalCliquesFinset.card := by
  simp [stepUnionMaximalCliques]

/-- Cardinality of `stepInducedMaximalCliques G σ i` equals
`(stepInducedGraph G σ i).maximalCliquesFinset.card`. -/
theorem card_stepInducedMaximalCliques [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) :
    (stepInducedMaximalCliques G σ i).card =
      let _ : Fintype (stepVertexUnion G σ i : Set V) := Finset.fintypeCoeSort _
      (stepInducedGraph G σ i).maximalCliquesFinset.card := by
  simp [stepInducedMaximalCliques]

/-- Every finite graph has at least one maximal clique, so
`1 ≤ (stepUnionMaximalCliques G σ i).card`. -/
theorem one_le_card_stepUnionMaximalCliques [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) :
    1 ≤ (stepUnionMaximalCliques G σ i).card := by
  rw [card_stepUnionMaximalCliques]
  let _ : Fintype (stepVertexUnion G σ i : Set V) := Finset.fintypeCoeSort _
  obtain ⟨C, hCM, _⟩ := SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique
    (G := stepUnionGraph G σ i) (S := ∅) (by simp)
  exact Finset.card_pos.mpr ⟨C, hCM⟩

/-- Every finite graph has at least one maximal clique, so
`1 ≤ (stepInducedMaximalCliques G σ i).card`. -/
theorem one_le_card_stepInducedMaximalCliques [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) :
    1 ≤ (stepInducedMaximalCliques G σ i).card := by
  rw [card_stepInducedMaximalCliques]
  let _ : Fintype (stepVertexUnion G σ i : Set V) := Finset.fintypeCoeSort _
  obtain ⟨C, hCM, _⟩ := SimpleGraph.exists_mem_maximalCliquesFinset_of_isClique
    (G := stepInducedGraph G σ i) (S := ∅) (by simp)
  exact Finset.card_pos.mpr ⟨C, hCM⟩

/-- When `stepUnionGraph G σ i = stepInducedGraph G σ i`, their lifted maximal cliques coincide. -/
theorem stepUnionMaximalCliques_eq_stepInducedMaximalCliques_of_eq [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : Fin n ≃ V} {i : Fin n}
    (h : stepUnionGraph G σ i = stepInducedGraph G σ i) :
    stepUnionMaximalCliques G σ i = stepInducedMaximalCliques G σ i := by
  simp [stepUnionMaximalCliques, stepInducedMaximalCliques, h]

/-- Characterization of `K ∈ stepInducedMaximalCliques G σ i`. -/
theorem mem_stepInducedMaximalCliques_iff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) {K : Finset V} :
    K ∈ stepInducedMaximalCliques G σ i ↔
      K ⊆ stepVertexUnion G σ i ∧
      G.IsClique (K : Set V) ∧
      ∀ w ∈ stepVertexUnion G σ i, w ∉ K → ∃ y ∈ K, ¬ G.Adj w y := by
  classical
  set S := stepVertexUnion G σ i
  have hmem : K ∈ stepInducedMaximalCliques G σ i ↔
      ∃ C : Finset (S : Set V),
        Maximal (G.induce (S : Set V)).IsClique (C : Set (S : Set V)) ∧
        C.map ⟨Subtype.val, Subtype.val_injective⟩ = K := by
    simp [stepInducedMaximalCliques, stepInducedGraph, SimpleGraph.mem_maximalCliquesFinset_iff, S]
  rw [hmem]
  constructor
  · rintro ⟨C, hCmax, rfl⟩
    rw [SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj] at hCmax
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
      exact hy
    · intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
      exact hCmax.1 hx' hy' (fun h ↦ hxy (congrArg Subtype.val h))
    · intro w hwS hwK
      have hwC : (⟨w, hwS⟩ : (S : Set V)) ∉ (C : Set (S : Set V)) := by
        intro hwC
        exact hwK (Finset.mem_map.mpr ⟨⟨w, hwS⟩, hwC, rfl⟩)
      rcases hCmax.2 ⟨w, hwS⟩ hwC with ⟨y, hyC, hna⟩
      exact ⟨y.1, Finset.mem_map.mpr ⟨y, hyC, rfl⟩, hna⟩
  · rintro ⟨hsub, hcl, hmax⟩
    let C : Finset (S : Set V) := K.attach.map
      ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hmap : C.map ⟨Subtype.val, Subtype.val_injective⟩ = K := by
      ext x
      simp only [C, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
        exact ha
      · intro hx
        exact ⟨⟨x, hsub hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    refine ⟨C, ?_, hmap⟩
    rw [SimpleGraph.maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hxK : x.1 ∈ K := by
        rw [← hmap]
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      have hyK : y.1 ∈ K := by
        rw [← hmap]
        exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
      exact hcl hxK hyK (Subtype.coe_ne_coe.mpr hxy)
    · intro x hxC
      have hxK : x.1 ∉ K := by
        intro hxK
        exact hxC (Finset.mem_map.mpr ⟨⟨x.1, hxK⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
      rcases hmax x.1 x.2 hxK with ⟨y, hyK, hna⟩
      exact ⟨⟨y, hsub hyK⟩, Finset.mem_map.mpr ⟨⟨y, hyK⟩, Finset.mem_attach _ _, rfl⟩, hna⟩

end StepSubgraphs

/-! ### Ordering `σ_c`, Prefix Trees, and the `DoubleScan` Procedure (`main.tex:183, 226-293`) -/

section DoubleScanDefs

variable {V : Type*} {n : ℕ}

/-- Given a bijection `ord : V ≃ Fin n`, `sortFinset ord K` lists the vertices of `K` in
increasing order of `ord`. -/
def sortFinset (ord : V ≃ Fin n) (K : Finset V) : List V :=
  ((K.map ord.toEmbedding).sort (· ≤ ·)).map ord.symm

/-- Reversing the vertex ordering `ord : V ≃ Fin n`. -/
def revOrd (ord : V ≃ Fin n) : V ≃ Fin n :=
  ord.trans Fin.revPerm

/-- Evaluation of `revOrd ord` at a vertex `x`. -/
theorem revOrd_apply (ord : V ≃ Fin n) (x : V) : revOrd ord x = Fin.rev (ord x) := by rfl

/-- Membership in `sortFinset ord K` is identical to membership in `K`. -/
theorem mem_sortFinset_iff (ord : V ≃ Fin n) (K : Finset V) {x : V} :
    x ∈ sortFinset ord K ↔ x ∈ K := by
  simp only [sortFinset, List.mem_map, Finset.mem_sort, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, ⟨y, hy, rfl⟩, hxy⟩
    rw [Equiv.symm_apply_apply] at hxy
    exact hxy ▸ hy
  · intro hx
    exact ⟨ord x, ⟨x, hx, rfl⟩, ord.symm_apply_apply x⟩

/-- `(sortFinset ord K).toFinset = K`. -/
theorem toFinset_sortFinset [DecidableEq V] (ord : V ≃ Fin n) (K : Finset V) :
    (sortFinset ord K).toFinset = K := by
  ext x
  rw [List.mem_toFinset, mem_sortFinset_iff]

/-- `sortFinset ord` is injective on `Finset V`. -/
theorem sortFinset_injective (ord : V ≃ Fin n) : Function.Injective (sortFinset ord) := by
  classical
  intro K₁ K₂ h
  rw [← toFinset_sortFinset ord K₁, ← toFinset_sortFinset ord K₂, h]

/-- `sortFinset ord K` has length `K.card`. -/
theorem length_sortFinset (ord : V ≃ Fin n) (K : Finset V) :
    (sortFinset ord K).length = K.card := by
  simp [sortFinset, Finset.length_sort]

/-- `sortFinset ord K` is strictly increasing under `ord`. -/
theorem pairwise_lt_sortFinset (ord : V ≃ Fin n) (K : Finset V) :
    (sortFinset ord K).Pairwise (fun x y ↦ ord x < ord y) := by
  have hp := Finset.pairwise_sort (K.map ord.toEmbedding) (· ≤ ·)
  have hnd := Finset.sort_nodup (K.map ord.toEmbedding) (· ≤ ·)
  have hlt : ((K.map ord.toEmbedding).sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.Nodup] at hnd
    rw [List.pairwise_iff_getElem] at hp hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hp i j hi hj hij) (hnd i j hi hj hij)
  rw [sortFinset, List.pairwise_map]
  exact hlt.imp (by intro a b hab; simpa using hab)

/-- Two lists that are permutations of each other and strictly increasing under an injective map
`f` are equal. -/
theorem list_eq_of_perm_of_pairwise_lt {α β : Type*} [LinearOrder β] {f : α → β}
    {l₁ l₂ : List α} (hperm : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (fun x y ↦ f x < f y))
    (h₂ : l₂.Pairwise (fun x y ↦ f x < f y)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.perm_nil.mp hperm.symm).symm
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd hperm.symm (by simp)
    | cons b t₂ =>
      have hab : a = b := by
        have ha_mem : a ∈ b :: t₂ := hperm.subset List.mem_cons_self
        have hb_mem : b ∈ a :: t₁ := hperm.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp ha_mem with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb'
          · rfl
          · have h1 := (List.pairwise_cons.mp h₁).1 b hb'
            have h2 := (List.pairwise_cons.mp h₂).1 a ha'
            exact absurd (lt_trans h1 h2) (lt_irrefl _)
      subst hab
      congr 1
      exact ih ((List.perm_cons a).mp hperm) (List.pairwise_cons.mp h₁).2
        (List.pairwise_cons.mp h₂).2

/-- Sorting by `revOrd ord` reverses `sortFinset ord K`. -/
theorem sortFinset_revOrd (ord : V ≃ Fin n) (K : Finset V) :
    sortFinset (revOrd ord) K = (sortFinset ord K).reverse := by
  have h1 : (sortFinset (revOrd ord) K).Pairwise (fun x y ↦ revOrd ord x < revOrd ord y) :=
    pairwise_lt_sortFinset (revOrd ord) K
  have h2 : (sortFinset ord K).reverse.Pairwise (fun x y ↦ revOrd ord x < revOrd ord y) := by
    rw [List.pairwise_reverse]
    exact (pairwise_lt_sortFinset ord K).imp (by
      intro a b hab
      simp only [revOrd, Equiv.trans_apply, Fin.revPerm_apply]
      exact Fin.rev_lt_rev.mpr hab)
  have hperm : (sortFinset (revOrd ord) K).Perm (sortFinset ord K).reverse := by
    have hnd1 : (sortFinset (revOrd ord) K).Nodup :=
      h1.imp (fun {a b} (h : revOrd ord a < revOrd ord b) (heq : a = b) ↦
        lt_irrefl _ (heq ▸ h))
    have hnd2 : (sortFinset ord K).reverse.Nodup :=
      h2.imp (fun {a b} (h : revOrd ord a < revOrd ord b) (heq : a = b) ↦
        lt_irrefl _ (heq ▸ h))
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    rw [List.mem_reverse, mem_sortFinset_iff, mem_sortFinset_iff]
  exact list_eq_of_perm_of_pairwise_lt hperm h1 h2

/-- Validity of `σ_c` (`main.tex:183`): given an ordering `us` of `A_i`, `ord : V ≃ Fin n` orders
`V(G_{v_i})` by placing `N_H(u_1)` first, then `N_H(u_2) \ N_H(u_1)`, and so on. -/
def IsValidSigmaC [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin n ≃ V)
    (i : Fin n) (us : List V) (ord : V ≃ Fin n) : Prop :=
  us.Nodup ∧ us.toFinset = stepNonNeighbors G σ i ∧
    ∀ x ∈ stepVertexUnion G σ i, ∀ y ∈ stepVertexUnion G σ i,
      us.findIdx (fun u ↦ decide (x ∈ stepWedgeNeighbors G σ i u)) <
        us.findIdx (fun u ↦ decide (y ∈ stepWedgeNeighbors G σ i u)) →
      ord x < ord y

/-- Characterization of `IsValidSigmaC`. -/
theorem isValidSigmaC_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : Fin n ≃ V} {i : Fin n} {us : List V} {ord : V ≃ Fin n} :
    IsValidSigmaC G σ i us ord ↔
      us.Nodup ∧ us.toFinset = stepNonNeighbors G σ i ∧
      ∀ x ∈ stepVertexUnion G σ i, ∀ y ∈ stepVertexUnion G σ i,
        us.findIdx (fun u ↦ decide (x ∈ stepWedgeNeighbors G σ i u)) <
          us.findIdx (fun u ↦ decide (y ∈ stepWedgeNeighbors G σ i u)) →
        ord x < ord y := Iff.rfl

/-- A word `w` is a leaf of a prefix tree storing word set `T` iff `w ∈ T` and no distinct word
in `T` has `w` as a prefix. -/
def isTrieLeaf (T : Finset (List V)) (w : List V) : Prop :=
  w ∈ T ∧ ∀ w' ∈ T, w <+: w' → w' = w

/-- Decidability of `isTrieLeaf`. -/
instance instDecidableIsTrieLeaf [DecidableEq V] (T : Finset (List V)) (w : List V) :
    Decidable (isTrieLeaf T w) :=
  inferInstanceAs (Decidable (w ∈ T ∧ ∀ w' ∈ T, w <+: w' → w' = w))

/-- The set of leaves of a prefix tree storing word set `T`. -/
def trieLeaves [DecidableEq V] (T : Finset (List V)) : Finset (List V) :=
  T.filter (fun w ↦ isTrieLeaf T w)

/-- Membership in `trieLeaves`. -/
theorem mem_trieLeaves_iff [DecidableEq V] (T : Finset (List V)) (w : List V) :
    w ∈ trieLeaves T ↔ isTrieLeaf T w := by
  rw [trieLeaves, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Single insertion step of `DoubleScan`'s first loop (`main.tex:245-252`): add `w` to `T` and
remove any proper prefix of `w` that is a leaf in `T`. -/
def trieInsertForward [DecidableEq V] (T : Finset (List V)) (w : List V) : Finset (List V) :=
  let T' := insert w T
  T'.filter (fun p ↦ ¬ (p <+: w ∧ p ≠ w ∧ isTrieLeaf T p))

/-- Single insertion step of `DoubleScan`'s second loop (`main.tex:260-268`): add `w` to `T_end`,
and record in `T_check` (reordered by `σ_c`, i.e., reversed) every proper prefix of `w` that was
a leaf of `T_end`. -/
def trieInsertReverse [DecidableEq V] (state : Finset (List V) × Finset (List V)) (w : List V) :
    Finset (List V) × Finset (List V) :=
  let Tend := state.1
  let Tcheck := state.2
  let flagged := (Tend.filter fun p ↦ p <+: w ∧ p ≠ w ∧ isTrieLeaf Tend p).image List.reverse
  (insert w Tend, Tcheck ∪ flagged)

/-- Exact stateful execution of `DoubleScan` (`main.tex:237-285`) given a per-subgraph clique list
family `cliquesOf : V → List (Finset V)`, ordering `us : List V` of `A_i`, and vertex ordering
`ord : V ≃ Fin n`. Returns the set of cliques corresponding to leaves of `T_start` (before
attaching `v_i` at Line 283). -/
def doubleScanExec [DecidableEq V] (cliquesOf : V → List (Finset V)) (us : List V)
    (ord : V ≃ Fin n) : Finset (Finset V) :=
  let forwardWords : List (List V) :=
    us.flatMap fun u ↦ (cliquesOf u).map (sortFinset ord)
  let reverseWords : List (List V) :=
    us.reverse.flatMap fun u ↦ (cliquesOf u).map (sortFinset (revOrd ord))
  let Tstart0 : Finset (List V) := forwardWords.foldl trieInsertForward ∅
  let (_, Tcheck) := reverseWords.foldl trieInsertReverse (∅, ∅)
  let TstartFinal : Finset (List V) := Tstart0 \ Tcheck
  (trieLeaves TstartFinal).image List.toFinset

/-- Semantic characterization of `doubleScanExec` as the leaves remaining in `T_start` after
removing `T_check`. -/
theorem doubleScanExec_eq_image_trieLeaves [DecidableEq V] (cliquesOf : V → List (Finset V))
    (us : List V) (ord : V ≃ Fin n) :
    doubleScanExec cliquesOf us ord =
      (trieLeaves
        ((us.flatMap fun u ↦ (cliquesOf u).map (sortFinset ord)).foldl trieInsertForward ∅ \
          ((us.reverse.flatMap fun u ↦ (cliquesOf u).map (sortFinset (revOrd ord))).foldl
            trieInsertReverse (∅, ∅)).2)).image List.toFinset := by
  rfl

/-- Exact `DoubleScan` output using the true maximal cliques of each `G[N_H(u)]` (`main.tex:243,
258`). -/
noncomputable def doubleScanCliques [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : Fin n ≃ V) (i : Fin n) (us : List V) (ord : V ≃ Fin n) : Finset (Finset V) :=
  doubleScanExec (fun u ↦ (wedgeMaximalCliques G σ i u).toList) us ord

/-- All candidate maximal cliques appearing across `G[N_H(u)]` for `u ∈ us`. -/
def candidateCliques [DecidableEq V] (cliquesOf : V → List (Finset V)) (us : List V) :
    Finset (Finset V) :=
  (us.flatMap cliquesOf).toFinset

/-- Idealized (order-independent) prefix/suffix filter: retains every candidate clique `K` whose
`ord`-word is NOT a proper prefix of any other candidate's `ord`-word AND whose `(revOrd ord)`-word
is NOT a proper prefix of any other candidate's `(revOrd ord)`-word. -/
def doubleScanIdealized [DecidableEq V] (cliquesOf : V → List (Finset V)) (us : List V)
    (ord : V ≃ Fin n) : Finset (Finset V) :=
  let C := candidateCliques cliquesOf us
  C.filter fun K ↦
    (∀ K' ∈ C, sortFinset ord K <+: sortFinset ord K' → K' = K) ∧
    (∀ K' ∈ C, sortFinset (revOrd ord) K <+: sortFinset (revOrd ord) K' → K' = K)

/-- Helper: if `w ∈ T ∨ w ∈ ws` and no element of `ws` strictly extends `w` as a
prefix, then `w ∈ ws.foldl trieInsertForward T`. -/
private lemma mem_foldl_trieInsertForward [DecidableEq V]
    (ws : List (List V)) (T : Finset (List V)) (w : List V)
    (hw_in : w ∈ T ∨ w ∈ ws)
    (hno : ∀ w' ∈ ws, w <+: w' → w' = w) :
    w ∈ ws.foldl trieInsertForward T := by
  induction ws generalizing T with
  | nil =>
    simpa using hw_in
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have hno_tl : ∀ w' ∈ tl, w <+: w' → w' = w :=
      fun w' hw' ↦ hno w' (List.mem_cons_of_mem a hw')
    rcases hw_in with hT | hmem
    · apply ih _ (Or.inl ?_) hno_tl
      simp only [trieInsertForward, Finset.mem_filter, Finset.mem_insert]
      exact ⟨Or.inr hT, fun ⟨hpref, hne, _⟩ ↦ hne (hno a List.mem_cons_self hpref).symm⟩
    · rcases List.mem_cons.mp hmem with rfl | htl
      · apply ih _ (Or.inl ?_) hno_tl
        simp [trieInsertForward]
      · exact ih _ (Or.inr htl) hno_tl

/-- Every element of `ws.foldl trieInsertForward T` comes from `T` or `ws`. -/
private lemma mem_of_mem_foldl_trieInsertForward [DecidableEq V]
    (ws : List (List V)) (T : Finset (List V)) (w : List V)
    (hw : w ∈ ws.foldl trieInsertForward T) : w ∈ T ∨ w ∈ ws := by
  induction ws generalizing T with
  | nil =>
    exact Or.inl hw
  | cons a tl ih =>
    simp only [List.foldl_cons] at hw
    rcases ih _ hw with h1 | h2
    · simp only [trieInsertForward, Finset.mem_filter, Finset.mem_insert] at h1
      rcases h1.1 with rfl | hT
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hT
    · exact Or.inr (List.mem_cons_of_mem a h2)

/-- Every element flagged into `Tcheck` by `foldl trieInsertReverse` is the reverse of a proper
prefix of some word in `ws`. -/
private lemma mem_foldl_trieInsertReverse_snd [DecidableEq V]
    (ws : List (List V)) (st : Finset (List V) × Finset (List V)) (w : List V)
    (hw : w ∈ (ws.foldl trieInsertReverse st).2) :
    w ∈ st.2 ∨ ∃ w' ∈ ws, w.reverse <+: w' ∧ w.reverse ≠ w' := by
  induction ws generalizing st with
  | nil =>
    exact Or.inl hw
  | cons a tl ih =>
    simp only [List.foldl_cons] at hw
    rcases ih _ hw with h1 | ⟨w', hw', hpref, hne⟩
    · simp only [trieInsertReverse, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at h1
      rcases h1 with hst | ⟨p, ⟨_, hpref, hne, _⟩, rfl⟩
      · exact Or.inl hst
      · right
        exact ⟨a, List.mem_cons_self, by simpa using hpref, by simpa using hne⟩
    · exact Or.inr ⟨w', List.mem_cons_of_mem a hw', hpref, hne⟩

/-- Every clique surviving the idealized order-independent prefix/suffix filter ALSO survives
the exact stateful `doubleScanExec` procedure. -/
theorem doubleScanIdealized_subset_doubleScanExec [DecidableEq V]
    (cliquesOf : V → List (Finset V)) (us : List V) (ord : V ≃ Fin n) :
    doubleScanIdealized cliquesOf us ord ⊆ doubleScanExec cliquesOf us ord := by
  intro K hK
  simp only [doubleScanIdealized, Finset.mem_filter] at hK
  rcases hK with ⟨hKC, hfwd, hrev⟩
  simp only [candidateCliques, List.mem_toFinset, List.mem_flatMap] at hKC
  rcases hKC with ⟨u, hu, hKu⟩
  let forwardWords := us.flatMap fun u ↦ (cliquesOf u).map (sortFinset ord)
  let reverseWords := us.reverse.flatMap fun u ↦ (cliquesOf u).map (sortFinset (revOrd ord))
  let Tstart0 := forwardWords.foldl trieInsertForward ∅
  let Tcheck := (reverseWords.foldl trieInsertReverse (∅, ∅)).2
  have hw_in_fwd : sortFinset ord K ∈ forwardWords :=
    List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨K, hKu, rfl⟩⟩
  have hno_fwd : ∀ w' ∈ forwardWords, sortFinset ord K <+: w' → w' = sortFinset ord K := by
    intro w' hw' hpref
    rcases List.mem_flatMap.mp hw' with ⟨u', hu', hw'u⟩
    rcases List.mem_map.mp hw'u with ⟨K', hK'u, rfl⟩
    have hK'C : K' ∈ candidateCliques cliquesOf us := by
      simp only [candidateCliques, List.mem_toFinset, List.mem_flatMap]
      exact ⟨u', hu', hK'u⟩
    rw [hfwd K' hK'C hpref]
  have hw_in_Tstart0 : sortFinset ord K ∈ Tstart0 :=
    mem_foldl_trieInsertForward forwardWords ∅ (sortFinset ord K) (Or.inr hw_in_fwd) hno_fwd
  have hw_not_Tcheck : sortFinset ord K ∉ Tcheck := by
    intro hmem
    rcases mem_foldl_trieInsertReverse_snd reverseWords (∅, ∅) (sortFinset ord K) hmem with
      h0 | ⟨w', hw', hpref, hne⟩
    · exact absurd h0 (Finset.notMem_empty _)
    · rcases List.mem_flatMap.mp hw' with ⟨u', hu', hw'u⟩
      rcases List.mem_map.mp hw'u with ⟨K', hK'u, rfl⟩
      have hK'C : K' ∈ candidateCliques cliquesOf us := by
        simp only [candidateCliques, List.mem_toFinset, List.mem_flatMap]
        exact ⟨u', List.mem_reverse.mp hu', hK'u⟩
      rw [← sortFinset_revOrd ord K] at hpref hne
      exact hne (congrArg (sortFinset (revOrd ord)) (hrev K' hK'C hpref).symm)
  have hw_leaf : isTrieLeaf (Tstart0 \ Tcheck) (sortFinset ord K) := by
    refine ⟨Finset.mem_sdiff.mpr ⟨hw_in_Tstart0, hw_not_Tcheck⟩, ?_⟩
    intro w' hw' hpref
    have hw'_T0 : w' ∈ Tstart0 := (Finset.mem_sdiff.mp hw').1
    rcases mem_of_mem_foldl_trieInsertForward forwardWords ∅ w' hw'_T0 with h0 | hw'_fwd
    · exact absurd h0 (Finset.notMem_empty _)
    · exact hno_fwd w' hw'_fwd hpref
  simp only [doubleScanExec, Finset.mem_image, mem_trieLeaves_iff]
  exact ⟨sortFinset ord K, hw_leaf, toFinset_sortFinset ord K⟩

/-- Membership characterization for `candidateCliques`. -/
theorem mem_candidateCliques_iff [DecidableEq V] (cliquesOf : V → List (Finset V)) (us : List V)
    {K : Finset V} :
    K ∈ candidateCliques cliquesOf us ↔ ∃ u ∈ us, K ∈ cliquesOf u := by
  simp [candidateCliques]

/-- Membership characterization for `doubleScanIdealized`. -/
theorem mem_doubleScanIdealized_iff [DecidableEq V] (cliquesOf : V → List (Finset V)) (us : List V)
    (ord : V ≃ Fin n) {K : Finset V} :
    K ∈ doubleScanIdealized cliquesOf us ord ↔
      K ∈ candidateCliques cliquesOf us ∧
      (∀ K' ∈ candidateCliques cliquesOf us, sortFinset ord K <+: sortFinset ord K' → K' = K) ∧
      (∀ K' ∈ candidateCliques cliquesOf us,
        sortFinset (revOrd ord) K <+: sortFinset (revOrd ord) K' → K' = K) := by
  simp [doubleScanIdealized]

/-- Every clique surviving `doubleScanIdealized` survives `doubleScanCliques`. -/
theorem doubleScanIdealized_subset_doubleScanCliques [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) (us : List V) (ord : V ≃ Fin n) :
    doubleScanIdealized (fun u ↦ (wedgeMaximalCliques G σ i u).toList) us ord ⊆
      doubleScanCliques G σ i us ord :=
  doubleScanIdealized_subset_doubleScanExec _ us ord

/-- Every clique emitted by `doubleScanExec` belongs to `candidateCliques`. -/
theorem doubleScanExec_subset_candidateCliques [DecidableEq V] (cliquesOf : V → List (Finset V))
    (us : List V) (ord : V ≃ Fin n) :
    doubleScanExec cliquesOf us ord ⊆ candidateCliques cliquesOf us := by
  intro K hK
  simp only [doubleScanExec, Finset.mem_image, mem_trieLeaves_iff] at hK
  rcases hK with ⟨w, hw, rfl⟩
  have hw_T0 := (Finset.mem_sdiff.mp hw.1).1
  rcases mem_of_mem_foldl_trieInsertForward _ ∅ w hw_T0 with h0 | hfwd
  · exact absurd h0 (Finset.notMem_empty _)
  · rcases List.mem_flatMap.mp hfwd with ⟨u, hu, hwu⟩
    rcases List.mem_map.mp hwu with ⟨K', hK'u, rfl⟩
    rw [toFinset_sortFinset, mem_candidateCliques_iff]
    exact ⟨u, hu, hK'u⟩

/-- Every clique emitted by `doubleScanCliques` belongs to `candidateCliques`. -/
theorem doubleScanCliques_subset_candidateCliques [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (σ : Fin n ≃ V) (i : Fin n) (us : List V) (ord : V ≃ Fin n) :
    doubleScanCliques G σ i us ord ⊆
      candidateCliques (fun u ↦ (wedgeMaximalCliques G σ i u).toList) us :=
  doubleScanExec_subset_candidateCliques _ us ord

/-- Each `trieInsertReverse` step increases the total `(length + 1)` sum of `T_check` by at most
`(w.length + 1) ^ 2`. -/
theorem trieInsertReverse_snd_sum_le [DecidableEq V]
    (st : Finset (List V) × Finset (List V)) (w : List V) :
    (trieInsertReverse st w).2.sum (fun x ↦ x.length + 1) ≤
      st.2.sum (fun x ↦ x.length + 1) + (w.length + 1) ^ 2 := by
  simp only [trieInsertReverse]
  set flagged := (st.1.filter fun p ↦ p <+: w ∧ p ≠ w ∧ isTrieLeaf st.1 p).image List.reverse
  have hsub_u : (st.2 ∪ flagged).sum (fun x ↦ x.length + 1) ≤
      st.2.sum (fun x ↦ x.length + 1) + flagged.sum (fun x ↦ x.length + 1) := by
    have h := Finset.sum_union_inter (s₁ := st.2) (s₂ := flagged)
      (f := fun x : List V ↦ x.length + 1)
    omega
  have hflag_card : flagged.card ≤ w.length + 1 := by
    have hinj_len : Set.InjOn List.length
        (st.1.filter fun p ↦ p <+: w ∧ p ≠ w ∧ isTrieLeaf st.1 p : Set (List V)) := by
      intro p₁ hp₁ p₂ hp₂ hleq
      have h1 : p₁ <+: w := (Finset.mem_filter.mp hp₁).2.1
      have h2 : p₂ <+: w := (Finset.mem_filter.mp hp₂).2.1
      rcases h1 with ⟨t₁, ht₁⟩
      rcases h2 with ⟨t₂, ht₂⟩
      have heq1 : w.take p₁.length = p₁ := by rw [← ht₁]; simp
      have heq2 : w.take p₂.length = p₂ := by rw [← ht₂]; simp
      rw [← heq1, ← heq2, hleq]
    have himg : ((st.1.filter fun p ↦ p <+: w ∧ p ≠ w ∧ isTrieLeaf st.1 p).image
        List.length) ⊆ Finset.range (w.length + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2.1.length_le)
    calc flagged.card
        ≤ (st.1.filter fun p ↦ p <+: w ∧ p ≠ w ∧ isTrieLeaf st.1 p).card := Finset.card_image_le
      _ = ((st.1.filter fun p ↦ p <+: w ∧ p ≠ w ∧ isTrieLeaf st.1 p).image List.length).card :=
          (Finset.card_image_of_injOn hinj_len).symm
      _ ≤ (Finset.range (w.length + 1)).card := Finset.card_le_card himg
      _ = w.length + 1 := Finset.card_range _
  have hflag_len : ∀ x ∈ flagged, x.length + 1 ≤ w.length + 1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    rw [List.length_reverse]
    exact Nat.succ_le_succ (Finset.mem_filter.mp hp).2.1.length_le
  have hflag_sum : flagged.sum (fun x ↦ x.length + 1) ≤ (w.length + 1) ^ 2 := by
    calc flagged.sum (fun x ↦ x.length + 1)
        ≤ flagged.sum (fun _ ↦ w.length + 1) := Finset.sum_le_sum hflag_len
      _ = flagged.card * (w.length + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (w.length + 1) * (w.length + 1) := Nat.mul_le_mul_right _ hflag_card
      _ = (w.length + 1) ^ 2 := by rw [pow_two]
  omega

end DoubleScanDefs

/-! ### Algorithm 1 (`CClosedClique`) and Algorithm 2 (`CClosedClique2`)
(`main.tex:93-122, 198-212`) -/

section Algorithms

variable {V : Type*}

/-- Recursive step of Algorithm 1 (`CClosedClique`, `main.tex:99-122`) on a finite graph ordered by
`σ : Fin n ≃ V`, computing the set of candidate cliques at suffix `k` (processing vertices from
`n - 1` down to `k`). -/
noncomputable def alg1SuffixCliques [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (σ : Fin n ≃ V) : ∀ k : ℕ, k < n → Finset (Finset V)
  | k, hk =>
    if hlast : k + 1 = n then
      {{σ ⟨k, hk⟩}}
    else
      have hkn : k + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt hk) hlast
      let Fprev := alg1SuffixCliques G σ (k + 1) hkn
      let v := σ ⟨k, hk⟩
      let Fext := Fprev.image fun K ↦
        if ∀ x ∈ K, G.Adj v x then insert v K else K
      let R := (stepNonNeighbors G σ ⟨k, hk⟩).biUnion fun u ↦
        (wedgeMaximalCliques G σ ⟨k, hk⟩ u).image (insert v)
      Fext ∪ R
termination_by k _ => n - k

/-- Base-case equation for `alg1SuffixCliques` when `k + 1 = n`. -/
theorem alg1SuffixCliques_last [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (σ : Fin n ≃ V) {k : ℕ} (hk : k < n) (hlast : k + 1 = n) :
    alg1SuffixCliques G σ k hk = {{σ ⟨k, hk⟩}} := by
  unfold alg1SuffixCliques
  simp [hlast]

/-- Recursive-step equation for `alg1SuffixCliques` when `k + 1 < n`. -/
theorem alg1SuffixCliques_step [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (σ : Fin n ≃ V) {k : ℕ} (hk : k < n) (hkn : k + 1 < n) :
    alg1SuffixCliques G σ k hk =
      ((alg1SuffixCliques G σ (k + 1) hkn).image fun K ↦
        if ∀ x ∈ K, G.Adj (σ ⟨k, hk⟩) x then insert (σ ⟨k, hk⟩) K else K) ∪
      ((stepNonNeighbors G σ ⟨k, hk⟩).biUnion fun u ↦
        (wedgeMaximalCliques G σ ⟨k, hk⟩ u).image (insert (σ ⟨k, hk⟩))) := by
  conv_lhs => unfold alg1SuffixCliques
  have hne : k + 1 ≠ n := Nat.ne_of_lt hkn
  simp only [hne, ↓reduceDIte]

/-- Output of Algorithm 1 (`CClosedClique`, `main.tex:99-122`) on a nonempty graph ordered by
`σ : Fin n ≃ V`. -/
noncomputable def alg1Cliques [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : 0 < n) (σ : Fin n ≃ V) : Finset (Finset V) :=
  alg1SuffixCliques G σ 0 hn

/-- `alg1Cliques` evaluates `alg1SuffixCliques` at index `0`. -/
theorem alg1Cliques_eq_suffixZero [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : 0 < n) (σ : Fin n ≃ V) :
    alg1Cliques G hn σ = alg1SuffixCliques G σ 0 hn := by rfl

/-- Generic recursive step of Algorithm 2 (`CClosedClique2`, `main.tex:198-212`), parameterized by
the subroutine `stepCliques i` used in place of `DoubleScan(H)` at Line 209 (which returns
cliques of `G_{v_i}` before Line 283 attaches `v_i`). -/
noncomputable def alg2SuffixCliques [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (σ : Fin n ≃ V) (stepCliques : Fin n → Finset (Finset V)) :
    ∀ k : ℕ, k < n → Finset (Finset V)
  | k, hk =>
    if hlast : k + 1 = n then
      {{σ ⟨k, hk⟩}}
    else
      have hkn : k + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt hk) hlast
      let Fprev := alg2SuffixCliques G σ stepCliques (k + 1) hkn
      let v := σ ⟨k, hk⟩
      let Fext := Fprev.image fun K ↦
        if ∀ x ∈ K, G.Adj v x then insert v K else K
      let R := (stepCliques ⟨k, hk⟩).image (insert v)
      Fext ∪ R
termination_by k _ => n - k

/-- Output of Algorithm 2 (`CClosedClique2`, `main.tex:198-212`) on a nonempty graph ordered by
`σ : Fin n ≃ V`, parameterized by `stepCliques` (e.g., `doubleScanCliques` or an exact oracle
`stepUnionMaximalCliques`). -/
noncomputable def alg2Cliques [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : 0 < n) (σ : Fin n ≃ V) (stepCliques : Fin n → Finset (Finset V)) :
    Finset (Finset V) :=
  alg2SuffixCliques G σ stepCliques 0 hn

/-- Every clique emitted by `stepCliques 0` (with `σ 0` attached) appears in `alg2Cliques` when
`2 ≤ n`. -/
theorem mem_alg2Cliques_of_stepZero [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : 2 ≤ n) (σ : Fin n ≃ V) (stepCliques : Fin n → Finset (Finset V))
    {K : Finset V} (hK : K ∈ stepCliques ⟨0, by omega⟩) :
    insert (σ ⟨0, by omega⟩) K ∈ alg2Cliques G (by omega) σ stepCliques := by
  unfold alg2Cliques alg2SuffixCliques
  have hne : (0 : ℕ) + 1 ≠ n := by omega
  simp only [hne, ↓reduceDIte, Finset.mem_union, Finset.mem_image]
  right
  exact ⟨K, hK, rfl⟩

end Algorithms

end Papers.arxiv_2303_02390
