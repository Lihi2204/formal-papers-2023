module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Pritam Chandra Pramanik, "A
   note on an application of discrete Morse theoretic techniques on the complex of disconnected
   graphs", arXiv:2305.08086, https://arxiv.org/abs/2305.08086, DOI:
   https://doi.org/10.1016/j.exco.2025.100174. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.DiscreteMorse.Basic
public import PaperLib.AlgebraicTopology.DiscreteMorse.FundamentalTheorem
public import Papers.arxiv_2305_08086.Complex
public import Papers.arxiv_2305_08086.IncreasingForest

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Construction of the Discrete Vector Field on the Complex of Disconnected Graphs

Formalizes Section 3 and Section 3.1 of Mondal and Pramanik (`arXiv:2305.08086`), translating the
vertex-by-vertex construction of Forman's discrete vector field $\mathscr{V}$ on $\mathcal{N}_n$
into `0`-indexed `Fin n` vertices (`0, ..., n - 1` corresponding to `1, ..., n`), proved under
standard Lean axioms.

## Indexing convention

- Stage $k = 2$ (`vfStage hn 2 _` = `vfTwo hn`, $\mathscr{V}_{12}$) pairs augmented faces $E$
  with $E + (0, 1)$ when in $\mathcal{N}_n$; `(∅, {edgeZeroOne}) ∈ vfTwo hn` makes `{edgeZeroOne}`
  critical via `DiscreteVectorField.IsCritical` clause (ii).
- Stage $k + 1$ ($2 \le k < n$, `vfStage hn (k + 1) _`, $\mathscr{V}_{k+1}$) extends stage $k$
  by pairing unpaired $E \in \mathcal{N}_n$ with $E + (u, \langle k, \_ \rangle)$ ($u < k$) when
  the latter is also in $\mathcal{N}_n$ and unpaired at stage $k$.
- Terminal field: `vf hn := vfStage hn n ⟨by omega, le_rfl⟩` ($\mathscr{V} = \mathscr{V}_n$).

## Main declarations

- `edgeZeroOne`, `vfTwo`, `not_isPaired_vfTwo_iff`, `not_isPaired_vfTwo_iff_of_mem`
- `inducedPrefixGraph`, `outerGraph`, `IsUnpairedStageSpec`, `isUnpairedStageSpec_two`,
  `isUnpairedStageSpec_succ_iff`
- `vfStage`, `vfStage_two`, `mem_vfStage_succ_iff`, `vfStage_mono`, `isPaired_vfStage_mono`,
  `not_isPaired_vfStage_iff`, `not_isPaired_vfStage_three_iff`
- `vf`, `not_isPaired_vf_iff`, `isCritical_vf_iff`, `card_critical_vf`,
  `homotopyEquiv_sphereBouquet_of_isGradient_vf`

## Source correspondence

- `main.tex`, Section 3 (L137--145) and Section 3.1 (L146--148).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08086

open Finset SimpleGraph PreAbstractSimplicialComplex DiscreteVectorField
open scoped ContinuousMap

/-! ### 1. The initial discrete vector field $\mathscr{V}_{12}$ -/

/-- The distinguished edge `(0, 1)` on `Fin n` (`2 ≤ n`), representing `(1, 2)` in 1-indexed
vertex labelling. -/
def edgeZeroOne {n : ℕ} (hn : 2 ≤ n) : GraphEdge n :=
  edgeMk ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])

/-- Definitional equation for `edgeZeroOne`. -/
theorem edgeZeroOne_def {n : ℕ} (hn : 2 ≤ n) :
    edgeZeroOne hn = edgeMk ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) := by
  rfl

@[simp, grind =]
theorem edgeZeroOne_val {n : ℕ} (hn : 2 ≤ n) :
    (edgeZeroOne hn).1 = s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)) :=
  edgeMk_val _ _ _

/-- The initial discrete vector field $\mathscr{V}_{12}$ on `disconnectedGraphComplex n` (`n ≥ 3`),
pairing augmented faces `E` not containing `edgeZeroOne` with `insert edgeZeroOne E` whenever the
latter belongs to `disconnectedGraphComplex n`. -/
def vfTwo {n : ℕ} (hn : 3 ≤ n) : (disconnectedGraphComplex n).DiscreteVectorField where
  pairs := {p | (disconnectedGraphComplex n).MemAug p.1 ∧
    edgeZeroOne (by omega) ∉ p.1 ∧
    p.2 = insert (edgeZeroOne (by omega)) p.1 ∧
    p.2 ∈ disconnectedGraphComplex n}
  fst_memAug _ _ h := h.1
  snd_memAug _ _ h := memAug_of_mem h.2.2.2
  ssubset_of_mem _ _ h := by
    rcases h with ⟨_, hnot, hins, _⟩; dsimp only at hnot hins
    rw [hins]; exact Finset.ssubset_insert hnot
  card_eq_succ _ _ h := by
    rcases h with ⟨_, hnot, hins, _⟩; dsimp only at hnot hins
    rw [hins, Finset.card_insert_of_notMem hnot]
  unique_mem α₁ β₁ α₂ β₂ h₁ h₂ hdisj := by
    rcases h₁ with ⟨_, hn1, hb1, _⟩; rcases h₂ with ⟨_, hn2, hb2, _⟩
    dsimp only at hn1 hb1 hn2 hb2; subst hb1 hb2
    rcases hdisj with rfl | h12 | h21 | heq
    · exact ⟨rfl, rfl⟩
    · exact absurd (h12 ▸ Finset.mem_insert_self _ _) hn1
    · exact absurd (h21.symm ▸ Finset.mem_insert_self _ _) hn2
    · have hα : α₁ = α₂ := by
        have heq' := congrArg (Finset.erase · (edgeZeroOne (by omega))) heq
        rw [Finset.erase_insert hn1, Finset.erase_insert hn2] at heq'
        exact heq'
      subst hα; exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem mem_vfTwo_iff {n : ℕ} (hn : 3 ≤ n) {p : Finset (GraphEdge n) × Finset (GraphEdge n)} :
    p ∈ vfTwo hn ↔ (disconnectedGraphComplex n).MemAug p.1 ∧
      edgeZeroOne (by omega) ∉ p.1 ∧
      p.2 = insert (edgeZeroOne (by omega)) p.1 ∧
      p.2 ∈ disconnectedGraphComplex n := Iff.rfl

/-- The empty `(-1)`-simplex is paired with `{edgeZeroOne}` in `vfTwo hn`, making `{edgeZeroOne}`
a critical `0`-simplex. -/
theorem empty_pair_mem_vfTwo {n : ℕ} (hn : 3 ≤ n) :
    (∅, {edgeZeroOne (by omega)}) ∈ vfTwo hn :=
  (mem_vfTwo_iff hn).mpr
    ⟨memAug_empty, Finset.notMem_empty _, rfl, singleton_mem_disconnectedGraphComplex hn _⟩

/-- An augmented face `E` is unpaired in `vfTwo hn` if and only if `graphOfEdges E` has two
connected components separating vertices `0` and `1`. -/
theorem not_isPaired_vfTwo_iff {n : ℕ} (hn : 3 ≤ n) {E : Finset (GraphEdge n)}
    (hE : (disconnectedGraphComplex n).MemAug E) :
    ¬ (vfTwo hn).IsPaired E ↔
      numComponents (graphOfEdges E) = 2 ∧
        ¬ (graphOfEdges E).Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let e₀ := edgeZeroOne (by omega : 2 ≤ n)
  let v₀ : Fin n := ⟨0, by omega⟩; let v₁ : Fin n := ⟨1, by omega⟩
  rw [isPaired_def, isTail_def, isHead_def]
  constructor
  · intro hnotp
    have hEne : E ≠ ∅ := fun hemp ↦ hnotp (Or.inl ⟨{e₀}, hemp ▸ empty_pair_mem_vfTwo hn⟩)
    have hEmem : E ∈ disconnectedGraphComplex n :=
      mem_of_memAug_of_nonempty hE (Finset.nonempty_iff_ne_empty.mpr hEne)
    have hdisc : ¬ (graphOfEdges E).Connected := (mem_disconnectedGraphComplex_iff.mp hEmem).2
    have he0_not : e₀ ∉ E := fun he0 ↦ hnotp (Or.inr ⟨E.erase e₀, (mem_vfTwo_iff hn).mpr
      ⟨memAug_of_subset hE (Finset.erase_subset _ _), Finset.notMem_erase _ _,
        (Finset.insert_erase he0).symm, hEmem⟩⟩)
    have hconn : (graphOfEdges (insert e₀ E)).Connected := by
      by_contra hnotc
      exact hnotp (Or.inl ⟨insert e₀ E, (mem_vfTwo_iff hn).mpr ⟨hE, he0_not, rfl,
        mem_disconnectedGraphComplex_iff.mpr ⟨Finset.insert_nonempty _ _, hnotc⟩⟩⟩)
    have hsup : graphOfEdges (insert e₀ E) = graphOfEdges E ⊔ edge v₀ v₁ := by
      simp only [e₀, edgeZeroOne_def]; exact graphOfEdges_insert E _
    rw [hsup, connected_sup_edge_iff hdisc v₀ v₁] at hconn; exact hconn
  · rintro ⟨hnum, h01⟩ (⟨β, hβ⟩ | ⟨α, hα⟩)
    · rw [mem_vfTwo_iff] at hβ; dsimp only at hβ
      have hdisc : ¬ (graphOfEdges β).Connected := (mem_disconnectedGraphComplex_iff.mp hβ.2.2.2).2
      have hsup : graphOfEdges β = graphOfEdges E ⊔ edge v₀ v₁ := by
        rw [hβ.2.2.1, edgeZeroOne_def]; exact graphOfEdges_insert E _
      have hnum1 : numComponents (graphOfEdges β) = 1 := by
        have := numComponents_sup_edge_of_not_reachable (G := graphOfEdges E) h01
        rw [← hsup] at this; omega
      exact hdisc ((connected_iff_numComponents_eq_one _).mpr hnum1)
    · rw [mem_vfTwo_iff] at hα; dsimp only at hα
      have he0 : e₀ ∈ E := hα.2.2.1 ▸ Finset.mem_insert_self _ _
      exact h01 ((graphOfEdges_adj_of_ne E (by simp [Fin.ext_iff])).mpr he0).reachable

/-- Characterization of graphs in `disconnectedGraphComplex n` that are unpaired in `vfTwo hn`. -/
theorem not_isPaired_vfTwo_iff_of_mem {n : ℕ} (hn : 3 ≤ n) {E : Finset (GraphEdge n)}
    (hE : E ∈ disconnectedGraphComplex n) :
    ¬ (vfTwo hn).IsPaired E ↔
      numComponents (graphOfEdges E) = 2 ∧
        ¬ (graphOfEdges E).Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ :=
  not_isPaired_vfTwo_iff hn (memAug_of_mem hE)

/-! ### 2. Prefix-induced graphs, outer graphs, and the stagewise invariant -/

/-- The induced subgraph of `G : SimpleGraph (Fin n)` on the prefix `{0, ..., k - 1}` (`k ≤ n`). -/
def inducedPrefixGraph {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin k) :=
  G.comap (Fin.castLE hk)

/-- Definitional equation for `inducedPrefixGraph`. -/
theorem inducedPrefixGraph_def {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n)) :
    inducedPrefixGraph hk G = G.comap (Fin.castLE hk) := by
  rfl

@[simp, grind =]
theorem inducedPrefixGraph_adj {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n))
    {u v : Fin k} :
    (inducedPrefixGraph hk G).Adj u v ↔ G.Adj (Fin.castLE hk u) (Fin.castLE hk v) := by
  rw [inducedPrefixGraph_def, SimpleGraph.comap_adj]

/-- The graph obtained from `G : SimpleGraph (Fin n)` by deleting every edge whose endpoints both
have label `< k`. -/
def outerGraph {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  G.deleteEdges {e : Sym2 (Fin n) | ∀ v ∈ e, v.val < k}

/-- Definitional equation for `outerGraph`. -/
theorem outerGraph_def {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) :
    outerGraph k G = G.deleteEdges {e : Sym2 (Fin n) | ∀ v ∈ e, v.val < k} := by
  rfl

@[simp, grind =]
theorem outerGraph_adj {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) {u v : Fin n} :
    (outerGraph k G).Adj u v ↔ G.Adj u v ∧ ¬ (u.val < k ∧ v.val < k) := by
  rw [outerGraph_def, deleteEdges_adj, Set.mem_ofPred_eq]
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]

/-- `outerGraph k G` is a subgraph of `G`. -/
theorem outerGraph_le {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : outerGraph k G ≤ G := by
  rw [outerGraph_def]; exact deleteEdges_le _

/-- Stagewise invariant characterizing graphs `G` on `Fin n` that are unpaired after stage `k`
(`2 ≤ k ≤ n`): `G` has two components separating `0` and `1`, its induced subgraph on
`{0, ..., k - 1}` is an increasing two-component forest, and distinct vertices `< k` are unreachable
in `outerGraph k G`. -/
def IsUnpairedStageSpec {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n)
    (G : SimpleGraph (Fin n)) : Prop :=
  numComponents G = 2 ∧ ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
    IsIncreasingTwoForest hk.1 (inducedPrefixGraph hk.2 G) ∧
    ∀ u v : Fin n, u.val < k → v.val < k → (outerGraph k G).Reachable u v → u = v

/-- Definitional equivalence for `IsUnpairedStageSpec`. -/
theorem isUnpairedStageSpec_iff {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n)
    (G : SimpleGraph (Fin n)) :
    IsUnpairedStageSpec k hk G ↔
      numComponents G = 2 ∧ ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        IsIncreasingTwoForest hk.1 (inducedPrefixGraph hk.2 G) ∧
        ∀ u v : Fin n, u.val < k → v.val < k → (outerGraph k G).Reachable u v → u = v := by
  rfl

private theorem fin_lt_two_eq {n : ℕ} (hn : 2 ≤ n) {x : Fin n} (hx : x.val < 2) :
    x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ :=
  if hx0 : x.val = 0 then Or.inl (Fin.ext hx0) else Or.inr (Fin.ext (by dsimp; omega))

private theorem reachable_zero_one_iff_of_lt_two {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    {u w : Fin n} (hu : u.val < 2) (hw : w.val < 2) (huw : u ≠ w) :
    G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ ↔ G.Reachable u w := by
  rcases fin_lt_two_eq hn hu with hu0 | hu1 <;> rcases fin_lt_two_eq hn hw with hw0 | hw1
  · exact absurd (hu0.trans hw0.symm) huw
  · rw [hu0, hw1]
  · rw [hu1, hw0]; exact ⟨Reachable.symm, Reachable.symm⟩
  · exact absurd (hu1.trans hw1.symm) huw

/-- Base case (`k = 2`) of `IsUnpairedStageSpec`: equivalent to having two connected components
separating `0` and `1`. -/
theorem isUnpairedStageSpec_two {n : ℕ} (hk : 2 ≤ 2 ∧ 2 ≤ n)
    (G : SimpleGraph (Fin n)) :
    IsUnpairedStageSpec 2 hk G ↔
      numComponents G = 2 ∧ ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [isUnpairedStageSpec_iff]
  refine ⟨fun ⟨h1, h2, _, _⟩ ↦ ⟨h1, h2⟩, fun ⟨hnum, h01⟩ ↦ ⟨hnum, h01, ?_, ?_⟩⟩
  · rw [isIncreasingTwoForest_iff_parent]
    exact ⟨fun hadj ↦ h01 ((inducedPrefixGraph_adj _ G).mp hadj).reachable, fun v hv ↦ by omega⟩
  · intro u v hu hv hreach; by_contra huv
    exact h01 ((reachable_zero_one_iff_of_lt_two (by omega) hu hv huv).mpr
      (hreach.mono (outerGraph_le 2 G)))

private theorem reachable_zero_or_one_of_numComponents_eq_two {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hnum : numComponents G = 2)
    (h01 : ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩) (w : Fin n) :
    G.Reachable ⟨0, by omega⟩ w ∨ G.Reachable ⟨1, by omega⟩ w := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let c0 := G.connectedComponentMk ⟨0, by omega⟩; let c1 := G.connectedComponentMk ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := fun h ↦ h01 (ConnectedComponent.eq.mp h)
  have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c0, c1} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← numComponents_def, hnum,
      Finset.card_pair hc01]
  have hmem : G.connectedComponentMk w ∈ ({c0, c1} : Finset G.ConnectedComponent) := by
    rw [← huniv]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton, c0, c1, ConnectedComponent.eq] at hmem
  exact hmem.imp Reachable.symm Reachable.symm

private theorem exists_prefix_reachable_of_walk {n : ℕ} (k : ℕ) {G : SimpleGraph (Fin n)}
    {x z : Fin n} (p : G.Walk x z) (hz : z.val < k) :
    ∃ u : Fin n, u.val < k ∧ (outerGraph k G).Reachable x u := by
  induction p with
  | nil => exact ⟨_, hz, Reachable.rfl⟩
  | @cons a b _ hab _ ih =>
    by_cases ha : a.val < k
    · exact ⟨a, ha, Reachable.rfl⟩
    · obtain ⟨u, hu, hbu⟩ := ih hz
      exact ⟨u, hu, ((outerGraph_adj k G).mpr ⟨hab, fun h ↦ ha h.1⟩).reachable.trans hbu⟩

private theorem exists_prefix_reachable_outerGraph {n : ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ n) {G : SimpleGraph (Fin n)}
    (hnum : numComponents G = 2) (h01 : ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩) (w : Fin n) :
    ∃ u : Fin n, u.val < k ∧ (outerGraph k G).Reachable u w := by
  rcases reachable_zero_or_one_of_numComponents_eq_two (by omega) hnum h01 w with hr | hr <;>
  · obtain ⟨p⟩ := hr.symm
    obtain ⟨u, hu, hwu⟩ := exists_prefix_reachable_of_walk k p (by dsimp; omega)
    exact ⟨u, hu, hwu.symm⟩

/-- If `G` satisfies `IsUnpairedStageSpec k hk G`, then every vertex `w : Fin n` reaches a
unique vertex `u` with `u.val < k` in `outerGraph k G`. -/
theorem exists_unique_outer_vertex_of_isUnpairedStageSpec {n : ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ n) {G : SimpleGraph (Fin n)} (hG : IsUnpairedStageSpec k hk G)
    (w : Fin n) :
    ∃! u : Fin n, u.val < k ∧ (outerGraph k G).Reachable u w := by
  rcases (isUnpairedStageSpec_iff k hk G).mp hG with ⟨hnum, h01, _, houter⟩
  obtain ⟨u, hu, hur⟩ := exists_prefix_reachable_outerGraph hk hnum h01 w
  exact ⟨u, ⟨hu, hur⟩, fun u' ⟨hu', hur'⟩ ↦ houter u' u hu' hu (hur'.trans hur.symm)⟩

private theorem inducedPrefixGraph_sup_edge {n k : ℕ} (hk : k ≤ n) (G : SimpleGraph (Fin n))
    {u vk : Fin n} (hvk : vk.val = k) :
    inducedPrefixGraph hk (G ⊔ edge u vk) = inducedPrefixGraph hk G := by
  ext a b; rw [inducedPrefixGraph_adj, inducedPrefixGraph_adj, sup_adj, edge_adj]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨⟨rfl, heq⟩ | ⟨heq, rfl⟩, -⟩)
  · exact h
  · have := b.isLt; have hv := congrArg Fin.val heq; simp only [Fin.val_castLE] at hv; omega
  · have := a.isLt; have hv := congrArg Fin.val heq; simp only [Fin.val_castLE] at hv; omega

private theorem inducedPrefixGraph_deleteEdges_of_val {n k : ℕ} (hk : k ≤ n)
    (G : SimpleGraph (Fin n)) {u vk : Fin n} (hvk : vk.val = k) :
    inducedPrefixGraph hk (G.deleteEdges {s(u, vk)}) = inducedPrefixGraph hk G := by
  ext a b
  rw [inducedPrefixGraph_adj, inducedPrefixGraph_adj, deleteEdges_adj, Set.mem_singleton_iff]
  refine ⟨And.left, fun h ↦ ⟨h, fun heq ↦ ?_⟩⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
  · have := b.isLt; have hv := congrArg Fin.val h2; simp only [Fin.val_castLE] at hv; omega
  · have := a.isLt; have hv := congrArg Fin.val h1; simp only [Fin.val_castLE] at hv; omega

private theorem outerGraph_sup_edge {n k : ℕ} (G : SimpleGraph (Fin n))
    {u vk : Fin n} (hvk : ¬ vk.val < k) :
    outerGraph k (G ⊔ edge u vk) = outerGraph k G ⊔ edge u vk := by
  ext a b; rw [outerGraph_adj, sup_adj, sup_adj, outerGraph_adj, edge_adj]
  refine ⟨fun ⟨h, hn⟩ ↦ h.imp (fun hG ↦ ⟨hG, hn⟩) id, ?_⟩
  rintro (⟨hG, hn⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
  · exact ⟨Or.inl hG, hn⟩
  · exact ⟨Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩, fun h ↦ hvk h.2⟩
  · exact ⟨Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne⟩, fun h ↦ hvk h.1⟩

private theorem outerGraph_deleteEdges_comm {n k : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    outerGraph k (G.deleteEdges {s(u, v)}) = (outerGraph k G).deleteEdges {s(u, v)} := by
  ext a b; rw [outerGraph_adj, deleteEdges_adj, deleteEdges_adj, outerGraph_adj]; tauto

private theorem isUnpairedStageSpec_sup_edge_of_outerReach {n : ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ n) {G : SimpleGraph (Fin n)} (hG : IsUnpairedStageSpec k hk G)
    {u vk : Fin n} (hvk : vk.val = k) (hur : (outerGraph k G).Reachable u vk) :
    IsUnpairedStageSpec k hk (G ⊔ edge u vk) := by
  rcases (isUnpairedStageSpec_iff k hk G).mp hG with ⟨hnum, h01, hfor, houter⟩
  have hGr : G.Reachable u vk := hur.mono (outerGraph_le k G)
  rw [isUnpairedStageSpec_iff]
  refine ⟨by rw [numComponents_sup_edge_of_reachable hGr, hnum],
    by rwa [reachable_sup_edge_of_reachable hGr],
    by rwa [inducedPrefixGraph_sup_edge hk.2 G hvk], fun a b ha hb hreach ↦ ?_⟩
  rw [outerGraph_sup_edge G (by omega), reachable_sup_edge_of_reachable hur] at hreach
  exact houter a b ha hb hreach

private theorem not_isUnpairedStageSpec_sup_edge_of_ne {n : ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ n) {G : SimpleGraph (Fin n)} {u₀ u vk : Fin n}
    (hu₀ : u₀.val < k) (hu : u.val < k) (hvk : vk.val = k)
    (hur : (outerGraph k G).Reachable u₀ vk) (hne : u ≠ u₀) :
    ¬ IsUnpairedStageSpec k hk (G ⊔ edge u vk) := by
  intro hG'
  rcases (isUnpairedStageSpec_iff k hk _).mp hG' with ⟨-, -, -, houter'⟩
  have hadj : (edge u vk).Adj u vk := by
    rw [edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, fun h ↦ absurd (congrArg Fin.val h) (by omega)⟩
  have hle : edge u vk ≤ outerGraph k (G ⊔ edge u vk) := by
    rw [outerGraph_sup_edge G (by omega)]; exact le_sup_right
  have h2 : (outerGraph k (G ⊔ edge u vk)).Reachable vk u₀ := by
    rw [outerGraph_sup_edge G (by omega)]; exact hur.symm.mono le_sup_left
  exact hne (houter' u u₀ hu hu₀ ((hle hadj).reachable.trans h2))

private theorem isUnpairedStageSpec_deleteEdges_of_reachable {n : ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ n) {G : SimpleGraph (Fin n)} (hG : IsUnpairedStageSpec k hk G)
    {u vk : Fin n} (hvk : vk.val = k)
    (hreach : ((outerGraph k G).deleteEdges {s(u, vk)}).Reachable u vk) :
    IsUnpairedStageSpec k hk (G.deleteEdges {s(u, vk)}) := by
  rcases (isUnpairedStageSpec_iff k hk G).mp hG with ⟨hnum, h01, hfor, houter⟩
  have hGr : (G.deleteEdges {s(u, vk)}).Reachable u vk := by
    have hle : outerGraph k (G.deleteEdges {s(u, vk)}) ≤ G.deleteEdges {s(u, vk)} :=
      outerGraph_le k _
    rw [outerGraph_deleteEdges_comm] at hle; exact hreach.mono hle
  rw [isUnpairedStageSpec_iff]
  refine ⟨by rw [numComponents_deleteEdges_of_reachable hGr, hnum],
    fun h ↦ h01 (h.mono (deleteEdges_le _)),
    by rwa [inducedPrefixGraph_deleteEdges_of_val hk.2 G hvk], fun a b ha hb hr ↦ ?_⟩
  rw [outerGraph_deleteEdges_comm] at hr; exact houter a b ha hb (hr.mono (deleteEdges_le _))

private theorem not_isUnpairedStageSpec_deleteEdges_of_not_reachable {n : ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ n) {G : SimpleGraph (Fin n)} (hG : IsUnpairedStageSpec k hk G)
    {u₀ vk : Fin n} (hu₀ : u₀.val < k) (_hvk : vk.val = k)
    (hur : (outerGraph k G).Reachable u₀ vk)
    (hnot : ¬ ((outerGraph k G).deleteEdges {s(u₀, vk)}).Reachable u₀ vk) :
    ¬ IsUnpairedStageSpec k hk (G.deleteEdges {s(u₀, vk)}) := by
  intro hG0
  have huniq := exists_unique_outer_vertex_of_isUnpairedStageSpec hk hG vk
  obtain ⟨w, ⟨hw, hwr⟩, _⟩ := exists_unique_outer_vertex_of_isUnpairedStageSpec hk hG0 vk
  rw [outerGraph_deleteEdges_comm] at hwr
  have hweq : w = u₀ := huniq.unique ⟨hw, hwr.mono (deleteEdges_le _)⟩ ⟨hu₀, hur⟩
  subst hweq; exact hnot hwr

private theorem unique_prefix_neighbor_of_outer {n : ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ n) {G : SimpleGraph (Fin n)} (hG : IsUnpairedStageSpec k hk G)
    {u₀ vk w : Fin n} (hu₀ : u₀.val < k) (_hvk : vk.val = k)
    (hur : (outerGraph k G).Reachable u₀ vk) (hw : w.val < k) (hadj : G.Adj w vk) :
    w = u₀ :=
  (exists_unique_outer_vertex_of_isUnpairedStageSpec hk hG vk).unique
    ⟨hw, ((outerGraph_adj k G).mpr ⟨hadj, fun h ↦ by omega⟩).reachable⟩ ⟨hu₀, hur⟩

private theorem outerGraph_succ_eq_deleteEdges {n k : ℕ} {G : SimpleGraph (Fin n)}
    {u vk : Fin n} (hu : u.val < k) (hvk : vk.val = k)
    (huniq : ∀ w : Fin n, w.val < k → G.Adj w vk → w = u) :
    outerGraph (k + 1) G = (outerGraph k G).deleteEdges {s(u, vk)} := by
  ext a b; rw [outerGraph_adj, deleteEdges_adj, outerGraph_adj, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hadj, hnot⟩
    refine ⟨⟨hadj, fun h ↦ hnot ⟨by omega, by omega⟩⟩, fun heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> apply hnot <;> omega
  · rintro ⟨⟨hadj, _⟩, hne⟩; refine ⟨hadj, fun ⟨ha, hb⟩ ↦ ?_⟩
    by_cases hak : a.val < k
    · have hbeq : b = vk := Fin.ext (by omega); subst hbeq
      have haeq := huniq a hak hadj; subst haeq; exact hne rfl
    · have haeq : a = vk := Fin.ext (by omega); subst haeq
      have hbk : b.val < k := by by_contra; exact hadj.ne (Fin.ext (by omega))
      have hbeq := huniq b hbk hadj.symm; subst hbeq; exact hne Sym2.eq_swap

private theorem isIncreasingTwoForest_prefix_pred {n k : ℕ} (hk : 2 ≤ k ∧ k + 1 ≤ n)
    {G : SimpleGraph (Fin n)} (h01 : ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩)
    (hfor : IsIncreasingTwoForest (by omega : 2 ≤ k + 1) (inducedPrefixGraph hk.2 G)) :
    IsIncreasingTwoForest hk.1 (inducedPrefixGraph (by omega : k ≤ n) G) := by
  have hpar := (isIncreasingTwoForest_iff_parent _ _).mp hfor
  rw [isIncreasingTwoForest_iff_parent]
  refine ⟨fun hadj ↦ h01 ((inducedPrefixGraph_adj _ G).mp hadj).reachable, fun v hv ↦ ?_⟩
  obtain ⟨u', ⟨hu'v', hu'_adj⟩, hu'_uniq⟩ := hpar.2 (Fin.castLE (by omega) v) hv
  refine ⟨⟨u'.val, lt_trans hu'v' v.isLt⟩, ⟨hu'v', (inducedPrefixGraph_adj _ G).mpr
    ((inducedPrefixGraph_adj _ G).mp hu'_adj)⟩, fun w ⟨hwv, hwadj⟩ ↦ ?_⟩
  have hweq := hu'_uniq (Fin.castLE (by omega) w)
    ⟨hwv, (inducedPrefixGraph_adj _ G).mpr ((inducedPrefixGraph_adj _ G).mp hwadj)⟩
  exact Fin.ext (by simpa using congrArg Fin.val hweq)

private theorem isIncreasingTwoForest_prefix_succ {n k : ℕ} (hk : 2 ≤ k ∧ k + 1 ≤ n)
    {G : SimpleGraph (Fin n)} (h01 : ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩)
    (hfor : IsIncreasingTwoForest hk.1 (inducedPrefixGraph (by omega : k ≤ n) G))
    {u : Fin n} (hu : u.val < k) (hadj : G.Adj u ⟨k, hk.2⟩)
    (huniq : ∀ w : Fin n, w.val < k → G.Adj w ⟨k, hk.2⟩ → w = u) :
    IsIncreasingTwoForest (by omega : 2 ≤ k + 1) (inducedPrefixGraph hk.2 G) := by
  have hpar := (isIncreasingTwoForest_iff_parent hk.1 _).mp hfor
  rw [isIncreasingTwoForest_iff_parent]
  refine ⟨fun hadj01 ↦ h01 ((inducedPrefixGraph_adj _ G).mp hadj01).reachable, fun v hv ↦ ?_⟩
  by_cases hvk_lt : v.val < k
  · obtain ⟨w₀, ⟨hw₀v, hw₀_adj⟩, hw₀_uniq⟩ := hpar.2 ⟨v.val, hvk_lt⟩ hv
    refine ⟨Fin.castLE (by omega) w₀, ⟨hw₀v, (inducedPrefixGraph_adj _ G).mpr
      ((inducedPrefixGraph_adj _ G).mp hw₀_adj)⟩, fun z ⟨hzv, hz_adj⟩ ↦ ?_⟩
    have hzeq := hw₀_uniq ⟨z.val, lt_trans hzv hvk_lt⟩
      ⟨hzv, (inducedPrefixGraph_adj _ G).mpr ((inducedPrefixGraph_adj _ G).mp hz_adj)⟩
    exact Fin.ext (by simpa using congrArg Fin.val hzeq)
  · have hveq : Fin.castLE hk.2 v = ⟨k, hk.2⟩ := Fin.ext (by simp only [Fin.val_castLE]; omega)
    refine ⟨⟨u.val, by omega⟩, ⟨by dsimp; omega, ?_⟩, fun w ⟨hwv, hwadj⟩ ↦ ?_⟩
    · rw [inducedPrefixGraph_adj, hveq]; exact hadj
    · rw [inducedPrefixGraph_adj, hveq] at hwadj
      have hweq := huniq (Fin.castLE hk.2 w) (by simp only [Fin.val_castLE]; omega) hwadj
      exact Fin.ext (by simpa using congrArg Fin.val hweq)

/-- Step characterization of `IsUnpairedStageSpec` from stage `k` to stage `k + 1`. -/
theorem isUnpairedStageSpec_succ_iff {n : ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ n) (hk' : 2 ≤ k + 1 ∧ k + 1 ≤ n) {G : SimpleGraph (Fin n)} :
    IsUnpairedStageSpec (k + 1) hk' G ↔
      IsUnpairedStageSpec k hk G ∧
        ∃ (u : Fin n), u.val < k ∧ G.Adj u ⟨k, hk'.2⟩ ∧
          ¬ ((outerGraph k G).deleteEdges {s(u, ⟨k, hk'.2⟩)}).Reachable u ⟨k, hk'.2⟩ := by
  let vk : Fin n := ⟨k, hk'.2⟩
  constructor
  · intro hG'
    rcases (isUnpairedStageSpec_iff (k + 1) hk' G).mp hG' with ⟨hnum, h01, hfor', houter'⟩
    have hpar' := (isIncreasingTwoForest_iff_parent hk'.1 (inducedPrefixGraph hk'.2 G)).mp hfor'
    have hfor := isIncreasingTwoForest_prefix_pred ⟨hk.1, hk'.2⟩ h01 hfor'
    obtain ⟨u', ⟨hu'k, hu'_adj⟩, hu'_uniq⟩ := hpar'.2 ⟨k, lt_add_one k⟩ (by dsimp; exact hk.1)
    let u : Fin n := ⟨u'.val, by omega⟩
    have hu_adj : G.Adj u vk := (inducedPrefixGraph_adj hk'.2 G).mp hu'_adj
    have huniq_u : ∀ w : Fin n, w.val < k → G.Adj w vk → w = u := fun w hw hwadj ↦ by
      have hweq := hu'_uniq ⟨w.val, by omega⟩ ⟨hw, (inducedPrefixGraph_adj hk'.2 G).mpr hwadj⟩
      exact Fin.ext (by simpa [u] using congrArg Fin.val hweq)
    have houter_eq : outerGraph (k + 1) G = (outerGraph k G).deleteEdges {s(u, vk)} :=
      outerGraph_succ_eq_deleteEdges hu'k rfl huniq_u
    have hadj_o : (outerGraph k G).Adj u vk :=
      (outerGraph_adj k G).mpr ⟨hu_adj, fun h ↦ by dsimp [vk] at h; omega⟩
    have hsup_o : outerGraph (k + 1) G ⊔ edge u vk = outerGraph k G := by
      rw [houter_eq]; ext a b; rw [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, adj_edge]
      refine ⟨?_, fun h ↦ if heq : s(a, b) = s(u, vk) then
        Or.inr ⟨heq.symm, h.ne⟩ else Or.inl ⟨h, heq⟩⟩
      rintro (⟨h, _⟩ | ⟨heq, _⟩)
      · exact h
      · rw [← mem_edgeSet, ← heq, mem_edgeSet]; exact hadj_o
    have houter : ∀ a b : Fin n, a.val < k → b.val < k →
        (outerGraph k G).Reachable a b → a = b := by
      intro a b ha hb hr; rw [← hsup_o, reachable_sup_edge_iff] at hr
      rcases hr with hab | ⟨_, hvb⟩ | ⟨hav, _⟩
      · exact houter' a b (by omega) (by omega) hab
      · exact absurd (congrArg Fin.val (houter' vk b (by dsimp [vk]; omega) (by omega) hvb))
          (by dsimp [vk]; omega)
      · exact absurd (congrArg Fin.val (houter' a vk (by omega) (by dsimp [vk]; omega) hav))
          (by dsimp [vk]; omega)
    have hnot_u : ¬ ((outerGraph k G).deleteEdges {s(u, vk)}).Reachable u vk := fun hr ↦
      absurd (congrArg Fin.val (houter' u vk (by dsimp [u]; omega) (by dsimp [vk]; omega)
        (houter_eq ▸ hr))) (by dsimp [vk, u]; omega)
    exact ⟨⟨hnum, h01, hfor, houter⟩, u, hu'k, hu_adj, hnot_u⟩
  · rintro ⟨hG, u, hu, hadj, hnot⟩
    rcases (isUnpairedStageSpec_iff k hk G).mp hG with ⟨hnum, h01, hfor, houter⟩
    have hadj_o : (outerGraph k G).Adj u vk :=
      (outerGraph_adj k G).mpr ⟨hadj, fun h ↦ by dsimp [vk] at h; omega⟩
    have huniq_u : ∀ w : Fin n, w.val < k → G.Adj w vk → w = u := fun w hw hwadj ↦
      unique_prefix_neighbor_of_outer hk hG hu rfl hadj_o.reachable hw hwadj
    have houter_eq : outerGraph (k + 1) G = (outerGraph k G).deleteEdges {s(u, vk)} :=
      outerGraph_succ_eq_deleteEdges hu rfl huniq_u
    refine ⟨hnum, h01, isIncreasingTwoForest_prefix_succ ⟨hk.1, hk'.2⟩ h01 hfor hu hadj huniq_u,
      fun a b ha hb hr ↦ ?_⟩
    rw [houter_eq] at hr; have hr_o : (outerGraph k G).Reachable a b := hr.mono (deleteEdges_le _)
    by_cases hak : a.val < k <;> by_cases hbk : b.val < k
    · exact houter a b hak hbk hr_o
    · have hbeq : b = vk := Fin.ext (by dsimp [vk]; omega); subst hbeq
      have haeq : a = u := houter a u hak hu (hr_o.trans hadj_o.reachable.symm)
      subst haeq; exact absurd hr hnot
    · have haeq : a = vk := Fin.ext (by dsimp [vk]; omega); subst haeq
      have hbeq : b = u := houter b u hbk hu (hr_o.symm.trans hadj_o.reachable.symm)
      subst hbeq; exact absurd hr.symm hnot
    · exact Fin.ext (by omega)

/-! ### 3. Inductive construction of $\mathscr{V}_k$ and unpaired-simplex characterization -/

private structure StageState {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) where
  vf : (disconnectedGraphComplex n).DiscreteVectorField
  unpaired_iff : ∀ E ∈ disconnectedGraphComplex n,
    ¬ vf.IsPaired E ↔ IsUnpairedStageSpec k hk (graphOfEdges E)

private theorem unique_prefix_of_insert_spec {n : ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ n) {α β : Finset (GraphEdge n)} {u₀ u vk : Fin n}
    (hu₀ : u₀.val < k) (hu : u.val < k) (hvk : vk.val = k) (hne : u ≠ vk)
    (hur : (outerGraph k (graphOfEdges α)).Reachable u₀ vk)
    (hsβ : IsUnpairedStageSpec k hk (graphOfEdges β)) (hins : β = insert (edgeMk u vk hne) α) :
    u = u₀ := by
  by_contra hne_u
  have hGβ : graphOfEdges β = graphOfEdges α ⊔ edge u vk :=
    hins ▸ graphOfEdges_insert α _
  exact not_isUnpairedStageSpec_sup_edge_of_ne hk hu₀ hu hvk hur hne_u (hGβ ▸ hsβ)

private theorem absurd_tail_eq_head_of_stage {n : ℕ} {k : ℕ}
    (hk : 2 ≤ k ∧ k ≤ n) {α₁ β₁ α₂ β₂ : Finset (GraphEdge n)} {u₁ u₂ vk : Fin n}
    (hu₁ : u₁.val < k) (hu₂ : u₂.val < k) (hvk : vk.val = k)
    (hne₁_vk : u₁ ≠ vk) (hne₂_vk : u₂ ≠ vk)
    (hsα₁ : IsUnpairedStageSpec k hk (graphOfEdges α₁))
    (hsβ₁ : IsUnpairedStageSpec k hk (graphOfEdges β₁))
    (hins₁ : β₁ = insert (edgeMk u₁ vk hne₁_vk) α₁) (hne₁ : edgeMk u₁ vk hne₁_vk ∉ α₁)
    (hins₂ : β₂ = insert (edgeMk u₂ vk hne₂_vk) α₂) (heq : α₁ = β₂) : False := by
  obtain ⟨u₀, ⟨hu₀, hur⟩, _⟩ := exists_unique_outer_vertex_of_isUnpairedStageSpec hk hsα₁ vk
  have hadj2 : (graphOfEdges α₁).Adj u₂ vk :=
    (graphOfEdges_adj_of_ne _ _).mpr (heq ▸ hins₂ ▸ Finset.mem_insert_self _ _)
  have h2eq := unique_prefix_neighbor_of_outer hk hsα₁ hu₀ hvk hur hu₂ hadj2
  have h1eq := unique_prefix_of_insert_spec hk hu₀ hu₁ hvk _ hur hsβ₁ hins₁
  have heeq : edgeMk u₁ vk hne₁_vk = edgeMk u₂ vk hne₂_vk := by subst h1eq; subst h2eq; rfl
  apply hne₁; rw [heeq, heq, hins₂]; exact Finset.mem_insert_self _ _

private def stepStageState {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n)
    (hk' : 2 ≤ k + 1 ∧ k + 1 ≤ n) (prev : StageState k hk) : StageState (k + 1) hk' where
  vf :=
    let vk : Fin n := ⟨k, hk'.2⟩
    { pairs := prev.vf.pairs ∪ {p | ∃ (u : Fin n) (_ : u.val < k),
        let e := edgeMk u vk (by simp [vk, Fin.ext_iff]; omega)
        p.1 ∈ disconnectedGraphComplex n ∧ ¬ prev.vf.IsPaired p.1 ∧
          e ∉ p.1 ∧ p.2 = insert e p.1 ∧
          p.2 ∈ disconnectedGraphComplex n ∧ ¬ prev.vf.IsPaired p.2}
      fst_memAug := fun _ _ h ↦ h.elim (fun hp ↦ prev.vf.fst_memAug hp)
        (fun ⟨_, _, hmem, _⟩ ↦ memAug_of_mem hmem)
      snd_memAug := fun _ _ h ↦ h.elim (fun hp ↦ prev.vf.snd_memAug hp)
        (fun ⟨_, _, _, _, _, _, hmem, _⟩ ↦ memAug_of_mem hmem)
      ssubset_of_mem := fun _ _ h ↦ by
        rcases h with hp | ⟨_, _, _, _, hnot, hins, _⟩
        · exact prev.vf.ssubset_of_mem hp
        · dsimp only at hnot hins; rw [hins]; exact Finset.ssubset_insert hnot
      card_eq_succ := fun _ _ h ↦ by
        rcases h with hp | ⟨_, _, _, _, hnot, hins, _⟩
        · exact prev.vf.card_eq_succ hp
        · dsimp only at hnot hins; rw [hins, Finset.card_insert_of_notMem hnot]
      unique_mem := by
        rintro α₁ β₁ α₂ β₂ h₁ h₂ hdisj
        rcases h₁ with hp1 | ⟨u₁, hu₁, hmemα₁, hnpα₁, hne₁, hins₁, hmemβ₁, hnpβ₁⟩
        · rcases h₂ with hp2 | ⟨_, _, _, hnpα₂, _, _, _, hnpβ₂⟩
          · exact prev.vf.unique_mem hp1 hp2 hdisj
          · exfalso; dsimp only at hnpα₂ hnpβ₂
            rw [isPaired_def, isTail_def, isHead_def] at hnpα₂ hnpβ₂
            rcases hdisj with rfl | rfl | rfl | rfl <;>
              (first | exact hnpα₂ (Or.inl ⟨β₁, hp1⟩) | exact hnpβ₂ (Or.inl ⟨β₁, hp1⟩) |
                exact hnpα₂ (Or.inr ⟨α₁, hp1⟩) | exact hnpβ₂ (Or.inr ⟨α₁, hp1⟩))
        · rcases h₂ with hp2 | ⟨u₂, hu₂, hmemα₂, hnpα₂, hne₂, hins₂, hmemβ₂, hnpβ₂⟩
          · exfalso; dsimp only at hnpα₁ hnpβ₁
            rw [isPaired_def, isTail_def, isHead_def] at hnpα₁ hnpβ₁
            rcases hdisj with rfl | rfl | rfl | rfl <;>
              (first | exact hnpα₁ (Or.inl ⟨β₂, hp2⟩) | exact hnpα₁ (Or.inr ⟨α₂, hp2⟩) |
                exact hnpβ₁ (Or.inl ⟨β₂, hp2⟩) | exact hnpβ₁ (Or.inr ⟨α₂, hp2⟩))
          · dsimp only at hmemα₁ hnpα₁ hne₁ hins₁ hmemβ₁ hnpβ₁ hmemα₂ hnpα₂ hne₂ hins₂ hmemβ₂ hnpβ₂
            have hsα₁ := (prev.unpaired_iff α₁ hmemα₁).mp hnpα₁
            have hsβ₁ := (prev.unpaired_iff β₁ hmemβ₁).mp hnpβ₁
            let e₁ := edgeMk u₁ vk (by simp [vk, Fin.ext_iff]; omega)
            let e₂ := edgeMk u₂ vk (by simp [vk, Fin.ext_iff]; omega)
            rcases hdisj with hαeq | h12 | h21 | hβeq
            · subst hαeq
              obtain ⟨u₀, ⟨hu₀, hur⟩, _⟩ :=
                exists_unique_outer_vertex_of_isUnpairedStageSpec hk hsα₁ vk
              have h1eq := unique_prefix_of_insert_spec hk hu₀ hu₁ rfl _ hur hsβ₁ hins₁
              have h2eq := unique_prefix_of_insert_spec hk hu₀ hu₂ rfl _ hur
                ((prev.unpaired_iff β₂ hmemβ₂).mp hnpβ₂) hins₂
              have heeq : e₁ = e₂ := by subst h1eq; subst h2eq; rfl
              exact ⟨rfl, by rw [hins₁, hins₂]; dsimp only [e₁, e₂] at heeq; rw [heeq]⟩
            · exact (absurd_tail_eq_head_of_stage hk hu₁ hu₂ rfl _ _
                hsα₁ hsβ₁ hins₁ hne₁ hins₂ h12).elim
            · exact (absurd_tail_eq_head_of_stage hk hu₂ hu₁ rfl _ _
                ((prev.unpaired_iff α₂ hmemα₂).mp hnpα₂)
                ((prev.unpaired_iff β₂ hmemβ₂).mp hnpβ₂) hins₂ hne₂ hins₁ h21.symm).elim
            · subst hβeq
              obtain ⟨u₀, ⟨hu₀, hur⟩, _⟩ :=
                exists_unique_outer_vertex_of_isUnpairedStageSpec hk hsβ₁ vk
              have h1eq := unique_prefix_neighbor_of_outer hk hsβ₁ hu₀ rfl hur hu₁
                ((graphOfEdges_adj_of_ne _ _).mpr (hins₁ ▸ Finset.mem_insert_self _ _))
              have h2eq := unique_prefix_neighbor_of_outer hk hsβ₁ hu₀ rfl hur hu₂
                ((graphOfEdges_adj_of_ne _ _).mpr (hins₂ ▸ Finset.mem_insert_self _ _))
              have heeq : e₁ = e₂ := by subst h1eq; subst h2eq; rfl
              have h1er : β₁.erase e₁ = α₁ := by rw [hins₁, Finset.erase_insert hne₁]
              have h2er : β₁.erase e₂ = α₂ := by rw [hins₂, Finset.erase_insert hne₂]
              exact ⟨by rw [← h1er, ← h2er, heeq], rfl⟩ }
  unpaired_iff := by
    intro E hE; let vk : Fin n := ⟨k, hk'.2⟩; let G := graphOfEdges E
    rw [isPaired_def, isTail_def, isHead_def]; constructor
    · intro hnotp
      have hnotp_prev : ¬ prev.vf.IsPaired E := by
        rw [isPaired_def, isTail_def, isHead_def]
        rintro (⟨β, hβ⟩ | ⟨α, hα⟩) <;>
          [exact hnotp (Or.inl ⟨β, Or.inl hβ⟩); exact hnotp (Or.inr ⟨α, Or.inl hα⟩)]
      have hspec : IsUnpairedStageSpec k hk G := (prev.unpaired_iff E hE).mp hnotp_prev
      obtain ⟨u₀, ⟨hu₀, hur⟩, _⟩ :=
        exists_unique_outer_vertex_of_isUnpairedStageSpec hk hspec vk
      let e₀ := edgeMk u₀ vk (by simp [vk, Fin.ext_iff]; omega)
      have hadj0 : G.Adj u₀ vk := by
        by_contra hnadj
        let E' := insert e₀ E
        have hspec' : IsUnpairedStageSpec k hk (graphOfEdges E') := by
          rw [show graphOfEdges E' = G ⊔ edge u₀ vk from graphOfEdges_insert E _]
          exact isUnpairedStageSpec_sup_edge_of_outerReach hk hspec rfl hur
        have hmem' : E' ∈ disconnectedGraphComplex n := mem_disconnectedGraphComplex_iff.mpr
          ⟨Finset.insert_nonempty _ _, by rw [connected_iff_numComponents_eq_one, hspec'.1]; omega⟩
        exact hnotp (Or.inl ⟨E', Or.inr ⟨u₀, hu₀, hE, hnotp_prev,
          fun hm ↦ hnadj ((graphOfEdges_adj_of_ne E _).mpr hm), rfl, hmem',
          (prev.unpaired_iff E' hmem').mpr hspec'⟩⟩)
      have hnot_reach : ¬ ((outerGraph k G).deleteEdges {s(u₀, vk)}).Reachable u₀ vk := by
        intro hr; let E₀ := E.erase e₀
        have hG0 : graphOfEdges E₀ = G.deleteEdges {s(u₀, vk)} := by
          simpa [E₀, G, e₀] using graphOfEdges_erase E e₀
        have hspec0 : IsUnpairedStageSpec k hk (graphOfEdges E₀) := by
          rw [hG0]; exact isUnpairedStageSpec_deleteEdges_of_reachable hk hspec rfl hr
        have hE0_ne : E₀.Nonempty := by
          have hle : outerGraph k (G.deleteEdges {s(u₀, vk)}) ≤ G.deleteEdges {s(u₀, vk)} :=
            outerGraph_le k _
          rw [outerGraph_deleteEdges_comm] at hle; obtain ⟨p⟩ := hr.mono hle
          cases p with
          | nil => exfalso; dsimp only [vk] at hu₀; omega
          | cons hadj _ =>
            rw [← hG0] at hadj
            exact ⟨edgeMk u₀ _ hadj.ne, (graphOfEdges_adj_of_ne E₀ hadj.ne).mp hadj⟩
        have hmem0 : E₀ ∈ disconnectedGraphComplex n := mem_disconnectedGraphComplex_iff.mpr
          ⟨hE0_ne, by rw [connected_iff_numComponents_eq_one, hspec0.1]; omega⟩
        have hins0 : E = insert e₀ E₀ :=
          (Finset.insert_erase ((graphOfEdges_adj_of_ne E _).mp hadj0)).symm
        exact hnotp (Or.inr ⟨E₀, Or.inr ⟨u₀, hu₀, hmem0, (prev.unpaired_iff E₀ hmem0).mpr hspec0,
          Finset.notMem_erase _ _, hins0, hE, hnotp_prev⟩⟩)
      exact (isUnpairedStageSpec_succ_iff hk hk').mpr ⟨hspec, u₀, hu₀, hadj0, hnot_reach⟩
    · intro hspec'
      obtain ⟨hspec, u, hu, hadj, hnot_reach⟩ := (isUnpairedStageSpec_succ_iff hk hk').mp hspec'
      have hnotp_prev : ¬ prev.vf.IsPaired E := (prev.unpaired_iff E hE).mpr hspec
      obtain ⟨u₀, ⟨hu₀, hur⟩, _⟩ :=
        exists_unique_outer_vertex_of_isUnpairedStageSpec hk hspec vk
      have hueq : u = u₀ := unique_prefix_neighbor_of_outer hk hspec hu₀ rfl hur hu hadj
      subst hueq
      rintro (⟨β, hp | ⟨u', hu', _, _, hne', hins, hmemβ, hnpβ⟩⟩ |
          ⟨α, hp | ⟨u', hu', hmemα, hnpα, hne', hins, _, _⟩⟩)
      · exact hnotp_prev (by rw [isPaired_def, isTail_def]; exact Or.inl ⟨β, hp⟩)
      · dsimp only at hne' hins hmemβ hnpβ
        have hu'eq := unique_prefix_of_insert_spec hk hu₀ hu' rfl _ hur
          ((prev.unpaired_iff β hmemβ).mp hnpβ) hins
        simp only [hu'eq] at hne'; exact hne' ((graphOfEdges_adj_of_ne E _).mp hadj)
      · exact hnotp_prev (by rw [isPaired_def, isHead_def]; exact Or.inr ⟨α, hp⟩)
      · dsimp only at hmemα hnpα hne' hins
        have hadj' : G.Adj u' vk :=
          (graphOfEdges_adj_of_ne E _).mpr (hins ▸ Finset.mem_insert_self _ _)
        have hu'eq := unique_prefix_neighbor_of_outer hk hspec hu₀ rfl hur hu' hadj'
        simp only [hu'eq] at hne' hins
        have hαeq : α = E.erase (edgeMk u vk (by simp [vk, Fin.ext_iff]; omega)) := by
          rw [hins, Finset.erase_insert hne']
        have hGα : graphOfEdges α = G.deleteEdges {s(u, vk)} := by
          rw [hαeq, graphOfEdges_erase, edgeMk_val]
        exact not_isUnpairedStageSpec_deleteEdges_of_not_reachable hk hspec hu₀ rfl hur
          hnot_reach (hGα ▸ (prev.unpaired_iff α hmemα).mp hnpα)

private def vfStageState {n : ℕ} (hn : 3 ≤ n) :
    ∀ (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n), StageState k hk
  | 0, hk => False.elim (by omega)
  | 1, hk => False.elim (by omega)
  | 2, hk =>
    { vf := vfTwo hn
      unpaired_iff := fun E hE ↦
        (not_isPaired_vfTwo_iff_of_mem hn hE).trans
          (isUnpairedStageSpec_two hk (graphOfEdges E)).symm }
  | k + 3, hk =>
    stepStageState (k + 2) ⟨by omega, by omega⟩ hk
      (vfStageState hn (k + 2) ⟨by omega, by omega⟩)

/-- The stagewise discrete vector field $\mathscr{V}_k$ on `disconnectedGraphComplex n` for
`2 ≤ k ≤ n`: `vfStage hn 2 _` is $\mathscr{V}_{12}$, and for `2 ≤ k`, `vfStage hn (k + 1) _`
extends stage `k` by pairing unpaired graphs via edges incident to vertex `⟨k, _⟩` (1-indexed
vertex `k + 1`). -/
def vfStage {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) :
    (disconnectedGraphComplex n).DiscreteVectorField :=
  (vfStageState hn k hk).vf

/-- At stage `k = 2`, `vfStage` equals `vfTwo` ($\mathscr{V}_{12}$). -/
@[simp]
theorem vfStage_two {n : ℕ} (hn : 3 ≤ n) (hk : 2 ≤ 2 ∧ 2 ≤ n) :
    vfStage hn 2 hk = vfTwo hn := by
  rfl

/-- Pair membership in `vfStage` at stage `k + 1`: either already present at stage `k`, or a new
pair inserting an edge `(u, ⟨k, _⟩)` (`u < k`) between two faces in `disconnectedGraphComplex n`
that were both unpaired at stage `k`. -/
theorem mem_vfStage_succ_iff {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 2 ≤ k ∧ k ≤ n)
    (hk' : 2 ≤ k + 1 ∧ k + 1 ≤ n) {p : Finset (GraphEdge n) × Finset (GraphEdge n)} :
    p ∈ vfStage hn (k + 1) hk' ↔
      p ∈ vfStage hn k hk ∨
        ∃ (u : Fin n) (_ : u.val < k),
          let e := edgeMk u ⟨k, hk'.2⟩ (by simp [Fin.ext_iff]; omega)
          p.1 ∈ disconnectedGraphComplex n ∧ ¬ (vfStage hn k hk).IsPaired p.1 ∧
            e ∉ p.1 ∧ p.2 = insert e p.1 ∧
            p.2 ∈ disconnectedGraphComplex n ∧ ¬ (vfStage hn k hk).IsPaired p.2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  rfl

/-- Pair membership in `vfStage` is monotone in the stage index `k`. -/
theorem vfStage_mono {n : ℕ} (hn : 3 ≤ n) {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁ ∧ k₁ ≤ n)
    (hk₂ : 2 ≤ k₂ ∧ k₂ ≤ n) (hle : k₁ ≤ k₂) {p : Finset (GraphEdge n) × Finset (GraphEdge n)}
    (hp : p ∈ vfStage hn k₁ hk₁) : p ∈ vfStage hn k₂ hk₂ := by
  refine @Nat.le_induction k₁ (fun m _ ↦ ∀ hm : 2 ≤ m ∧ m ≤ n, p ∈ vfStage hn m hm)
    (fun _ ↦ hp) (fun m hm ih hm' ↦ ?_) k₂ hle hk₂
  exact (mem_vfStage_succ_iff hn ⟨by omega, by omega⟩ hm').mpr (Or.inl (ih ⟨by omega, by omega⟩))

/-- Being paired in `vfStage` is monotone in the stage index `k`. -/
theorem isPaired_vfStage_mono {n : ℕ} (hn : 3 ≤ n) {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁ ∧ k₁ ≤ n)
    (hk₂ : 2 ≤ k₂ ∧ k₂ ≤ n) (hle : k₁ ≤ k₂) {E : Finset (GraphEdge n)}
    (hp : (vfStage hn k₁ hk₁).IsPaired E) : (vfStage hn k₂ hk₂).IsPaired E := by
  rw [isPaired_def, isTail_def, isHead_def] at hp ⊢
  exact hp.elim (fun ⟨β, hβ⟩ ↦ Or.inl ⟨β, vfStage_mono hn hk₁ hk₂ hle hβ⟩)
    (fun ⟨α, hα⟩ ↦ Or.inr ⟨α, vfStage_mono hn hk₁ hk₂ hle hα⟩)

/-- Exact characterization of faces `E ∈ disconnectedGraphComplex n` unpaired at stage `k`. -/
theorem not_isPaired_vfStage_iff {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 2 ≤ k ∧ k ≤ n)
    {E : Finset (GraphEdge n)} (hE : E ∈ disconnectedGraphComplex n) :
    ¬ (vfStage hn k hk).IsPaired E ↔ IsUnpairedStageSpec k hk (graphOfEdges E) :=
  (vfStageState hn k hk).unpaired_iff E hE

private theorem outerGraph_two_eq_of_not_reachable {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n)} (h01 : ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩) :
    outerGraph 2 G = G := by
  ext a b; rw [outerGraph_adj]
  refine ⟨And.left, fun hadj ↦ ⟨hadj, fun ⟨ha, hb⟩ ↦ ?_⟩⟩
  by_cases hab : a = b
  · exact hadj.ne hab
  · exact h01 ((reachable_zero_one_iff_of_lt_two (by omega) ha hb hab).mpr hadj.reachable)

private theorem not_isPaired_vfStage_three_branch {n : ℕ} (hn : 3 ≤ n)
    {E : Finset (GraphEdge n)} {u w : Fin n} (hu : u.val < 2) (hw : w.val < 2) (huw : u ≠ w)
    (huv2 : u ≠ ⟨2, by omega⟩) (hwv2 : w ≠ ⟨2, by omega⟩)
    (hspec2 : IsUnpairedStageSpec 2 ⟨le_rfl, by omega⟩ (graphOfEdges E))
    (hadj : (graphOfEdges E).Adj u ⟨2, by omega⟩)
    (hnot : ¬ ((outerGraph 2 (graphOfEdges E)).deleteEdges {s(u, ⟨2, by omega⟩)}).Reachable
      u ⟨2, by omega⟩) :
    let eu2 := edgeMk u ⟨2, by omega⟩ huv2
    eu2 ∈ E ∧ edgeMk w ⟨2, by omega⟩ hwv2 ∉ E ∧
      numComponents (graphOfEdges (E.erase eu2)) = 3 ∧
      ¬ (graphOfEdges (E.erase eu2)).Reachable u w ∧
      ¬ (graphOfEdges (E.erase eu2)).Reachable u ⟨2, by omega⟩ ∧
      ¬ (graphOfEdges (E.erase eu2)).Reachable w ⟨2, by omega⟩ := by
  dsimp only; let v2 : Fin n := ⟨2, by omega⟩
  let eu2 := edgeMk u v2 huv2; let G := graphOfEdges E
  obtain ⟨hnum, h01⟩ := (isUnpairedStageSpec_two ⟨le_rfl, by omega⟩ G).mp hspec2
  rw [outerGraph_two_eq_of_not_reachable hn h01] at hnot
  have hG0 : graphOfEdges (E.erase eu2) = G.deleteEdges {s(u, v2)} := by
    simpa [G, eu2] using graphOfEdges_erase E eu2
  have hnum3 : numComponents (graphOfEdges (E.erase eu2)) = 3 := by
    rw [hG0, ← numComponents_deleteEdges_of_not_reachable hadj hnot, hnum]
  have huw_not : ¬ G.Reachable u w := fun hr ↦
    h01 ((reachable_zero_one_iff_of_lt_two (by omega) hu hw huw).mpr hr)
  have huw' : ¬ (graphOfEdges (E.erase eu2)).Reachable u w := by
    rw [hG0]; exact fun h ↦ huw_not (h.mono (deleteEdges_le _))
  have huv' : ¬ (graphOfEdges (E.erase eu2)).Reachable u v2 := by rwa [hG0]
  have hwv' : ¬ (graphOfEdges (E.erase eu2)).Reachable w v2 := fun hr ↦ by
    rw [hG0] at hr; exact huw_not (hadj.reachable.trans (hr.mono (deleteEdges_le _)).symm)
  have hew2 : edgeMk w v2 hwv2 ∉ E := fun hmem ↦ hwv' (by
    have hadjw : (graphOfEdges (E.erase eu2)).Adj w v2 := by
      rw [hG0, deleteEdges_adj, Set.mem_singleton_iff]
      refine ⟨(graphOfEdges_adj_of_ne E _).mpr hmem, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact huw h1.symm; exact hwv2 h1]
    exact hadjw.reachable)
  exact ⟨(graphOfEdges_adj_of_ne E _).mp hadj, hew2, hnum3, huw', huv', hwv'⟩

private theorem not_isPaired_vfStage_three_rev {n : ℕ} (hn : 3 ≤ n)
    {E : Finset (GraphEdge n)} {u w : Fin n} (hu : u.val < 2) (hw : w.val < 2) (huw : u ≠ w)
    (huv2 : u ≠ ⟨2, by omega⟩) (heu2 : edgeMk u ⟨2, by omega⟩ huv2 ∈ E)
    (hnum3 : numComponents (graphOfEdges (E.erase (edgeMk u ⟨2, by omega⟩ huv2))) = 3)
    (huw' : ¬ (graphOfEdges (E.erase (edgeMk u ⟨2, by omega⟩ huv2))).Reachable u w)
    (huv' : ¬ (graphOfEdges (E.erase (edgeMk u ⟨2, by omega⟩ huv2))).Reachable u ⟨2, by omega⟩)
    (hwv' : ¬ (graphOfEdges (E.erase (edgeMk u ⟨2, by omega⟩ huv2))).Reachable w ⟨2, by omega⟩) :
    IsUnpairedStageSpec 2 ⟨le_rfl, by omega⟩ (graphOfEdges E) ∧
      (graphOfEdges E).Adj u ⟨2, by omega⟩ ∧
      ¬ ((outerGraph 2 (graphOfEdges E)).deleteEdges {s(u, ⟨2, by omega⟩)}).Reachable
        u ⟨2, by omega⟩ := by
  let v2 : Fin n := ⟨2, by omega⟩; let eu2 := edgeMk u v2 huv2; let G := graphOfEdges E
  have hadj : G.Adj u v2 := (graphOfEdges_adj_of_ne E _).mpr heu2
  have hG0 : graphOfEdges (E.erase eu2) = G.deleteEdges {s(u, v2)} := by
    simpa [G, eu2] using graphOfEdges_erase E eu2
  have hsup : graphOfEdges (E.erase eu2) ⊔ edge u v2 = G := by
    rw [← graphOfEdges_insert _ huv2, Finset.insert_erase heu2]
  have hnum : numComponents G = 2 := by
    have := numComponents_sup_edge_of_not_reachable (G := graphOfEdges (E.erase eu2)) huv'
    rw [hsup, hnum3] at this; omega
  have huw_not : ¬ G.Reachable u w := by
    rw [← hsup, reachable_sup_edge_iff]
    rintro (h | ⟨_, h⟩ | ⟨h, _⟩) <;> [exact huw' h; exact hwv' h.symm; exact huv' h]
  have h01 : ¬ G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := fun hr ↦
    huw_not ((reachable_zero_one_iff_of_lt_two (by omega) hu hw huw).mp hr)
  refine ⟨(isUnpairedStageSpec_two ⟨le_rfl, by omega⟩ G).mpr ⟨hnum, h01⟩, hadj, ?_⟩
  rwa [outerGraph_two_eq_of_not_reachable hn h01, ← hG0]

/-- Explicit characterization of faces in `disconnectedGraphComplex n` that are unpaired in
`vfStage hn 3 _` ($\mathscr{V}_3$): `E` contains `(0, 2)` and not `(1, 2)` (or vice versa), and
deleting that edge leaves three components separating `0`, `1`, and `2`. -/
theorem not_isPaired_vfStage_three_iff {n : ℕ} (hn : 3 ≤ n) {E : Finset (GraphEdge n)}
    (hE : E ∈ disconnectedGraphComplex n) :
    ¬ (vfStage hn 3 ⟨by omega, hn⟩).IsPaired E ↔
      (let e02 := edgeMk ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
       let e12 := edgeMk ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
       (e02 ∈ E ∧ e12 ∉ E ∧
         numComponents (graphOfEdges (E.erase e02)) = 3 ∧
         ¬ (graphOfEdges (E.erase e02)).Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
         ¬ (graphOfEdges (E.erase e02)).Reachable ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
         ¬ (graphOfEdges (E.erase e02)).Reachable ⟨1, by omega⟩ ⟨2, by omega⟩) ∨
       (e12 ∈ E ∧ e02 ∉ E ∧
         numComponents (graphOfEdges (E.erase e12)) = 3 ∧
         ¬ (graphOfEdges (E.erase e12)).Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
         ¬ (graphOfEdges (E.erase e12)).Reachable ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
         ¬ (graphOfEdges (E.erase e12)).Reachable ⟨1, by omega⟩ ⟨2, by omega⟩)) := by
  let v0 : Fin n := ⟨0, by omega⟩; let v1 : Fin n := ⟨1, by omega⟩
  rw [not_isPaired_vfStage_iff hn ⟨by omega, hn⟩ hE,
    isUnpairedStageSpec_succ_iff ⟨le_rfl, by omega⟩ ⟨by omega, hn⟩]
  constructor
  · rintro ⟨hG2, u, hu, hadj, hnot⟩
    by_cases hu0 : u.val = 0
    · have hu_eq : u = v0 := Fin.ext hu0; subst hu_eq
      exact Or.inl (not_isPaired_vfStage_three_branch hn (u := v0) (w := v1)
        (by dsimp [v0]; omega) (by dsimp [v1]; omega) (by simp [v0, v1, Fin.ext_iff])
        (by simp [v0, Fin.ext_iff]) (by simp [v1, Fin.ext_iff]) hG2 hadj hnot)
    · have hu_eq : u = v1 := Fin.ext (by dsimp [v1]; omega); subst hu_eq
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := not_isPaired_vfStage_three_branch hn (u := v1) (w := v0)
        (by dsimp [v1]; omega) (by dsimp [v0]; omega) (by simp [v0, v1, Fin.ext_iff])
        (by simp [v1, Fin.ext_iff]) (by simp [v0, Fin.ext_iff]) hG2 hadj hnot
      exact Or.inr ⟨h1, h2, h3, fun hr ↦ h4 hr.symm, h6, h5⟩
  · rintro (⟨he02, _, hnum3, h01', h02', h12'⟩ | ⟨he12, _, hnum3, h01', h02', h12'⟩)
    · obtain ⟨hG2, hadj, hnot⟩ := not_isPaired_vfStage_three_rev hn (u := v0) (w := v1)
        (by dsimp [v0]; omega) (by dsimp [v1]; omega) (by simp [v0, v1, Fin.ext_iff])
        (by simp [v0, Fin.ext_iff]) he02 hnum3 h01' h02' h12'
      exact ⟨hG2, v0, by dsimp [v0]; omega, hadj, hnot⟩
    · obtain ⟨hG2, hadj, hnot⟩ := not_isPaired_vfStage_three_rev hn (u := v1) (w := v0)
        (by dsimp [v1]; omega) (by dsimp [v0]; omega) (by simp [v0, v1, Fin.ext_iff])
        (by simp [v1, Fin.ext_iff]) he12 hnum3 (fun hr ↦ h01' hr.symm) h12' h02'
      exact ⟨hG2, v1, by dsimp [v1]; omega, hadj, hnot⟩

/-! ### 4. Terminal discrete vector field $\mathscr{V}$, critical simplices, and Section 3.1 -/

/-- The terminal discrete vector field $\mathscr{V} = \mathscr{V}_n$ on
`disconnectedGraphComplex n` (`3 ≤ n`). -/
def vf {n : ℕ} (hn : 3 ≤ n) : (disconnectedGraphComplex n).DiscreteVectorField :=
  vfStage hn n ⟨by omega, le_rfl⟩

/-- Definitional equation for `vf`. -/
theorem vf_def {n : ℕ} (hn : 3 ≤ n) : vf hn = vfStage hn n ⟨by omega, le_rfl⟩ := by
  rfl

/-- A face `E ∈ disconnectedGraphComplex n` is unpaired in `vf hn` if and only if `graphOfEdges E`
is an increasing two-component forest. -/
theorem not_isPaired_vf_iff {n : ℕ} (hn : 3 ≤ n) {E : Finset (GraphEdge n)}
    (hE : E ∈ disconnectedGraphComplex n) :
    ¬ (vf hn).IsPaired E ↔ IsIncreasingTwoForest (by omega : 2 ≤ n) (graphOfEdges E) := by
  rw [vf_def, not_isPaired_vfStage_iff hn ⟨by omega, le_rfl⟩ hE, isUnpairedStageSpec_iff]
  have hprefix : inducedPrefixGraph le_rfl (graphOfEdges E) = graphOfEdges E := by
    ext u v; rw [inducedPrefixGraph_adj]; simp [Fin.castLE]
  rw [hprefix]
  refine ⟨fun ⟨_, _, hfor, _⟩ ↦ hfor, fun hfor ↦ ?_⟩
  have hfor' := (isIncreasingTwoForest_iff (by omega : 2 ≤ n)).mp hfor
  have houter_bot : outerGraph n (graphOfEdges E) = ⊥ := by
    ext u v; rw [outerGraph_adj, bot_adj]; simp [u.isLt, v.isLt]
  refine ⟨hfor'.2.1, hfor'.2.2.1, hfor, fun u v _ _ hr ↦ ?_⟩
  rw [houter_bot] at hr; exact reachable_bot.mp hr

private theorem mem_vfTwo_of_empty_mem_vfStage {n : ℕ} (hn : 3 ≤ n) :
    ∀ (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) (E : Finset (GraphEdge n)),
      (∅, E) ∈ vfStage hn k hk → (∅, E) ∈ vfTwo hn
  | 0, hk, _, _ => False.elim (by omega)
  | 1, hk, _, _ => False.elim (by omega)
  | 2, _, _, hmem => by simpa using hmem
  | k + 3, hk, E, hmem => by
    rw [mem_vfStage_succ_iff hn ⟨by omega, by omega⟩ hk] at hmem
    rcases hmem with hp | ⟨_, _, hne, _⟩
    · exact mem_vfTwo_of_empty_mem_vfStage hn (k + 2) ⟨by omega, by omega⟩ E hp
    · exact absurd (mem_disconnectedGraphComplex_iff.mp hne).1 Finset.not_nonempty_empty

/-- Classification of the critical simplices of `vf hn`: they are precisely the singleton
`{edgeZeroOne}` (a `0`-simplex paired with `∅`) and the edge sets of increasing two-component
forests on `Fin n`. -/
theorem isCritical_vf_iff {n : ℕ} (hn : 3 ≤ n) {E : Finset (GraphEdge n)} :
    (vf hn).IsCritical E ↔
      E = {edgeZeroOne (by omega)} ∨
        (E ∈ disconnectedGraphComplex n ∧
          IsIncreasingTwoForest (by omega : 2 ≤ n) (graphOfEdges E)) := by
  rw [isCritical_def]
  constructor
  · rintro ⟨hE, hnotp | ⟨_, h0⟩⟩
    · exact Or.inr ⟨hE, (not_isPaired_vf_iff hn hE).mp hnotp⟩
    · rw [vf_def] at h0
      have h2 := mem_vfTwo_of_empty_mem_vfStage hn n ⟨by omega, le_rfl⟩ E h0
      rw [mem_vfTwo_iff] at h2; exact Or.inl h2.2.2.1
  · rintro (rfl | ⟨hE, hfor⟩)
    · refine ⟨singleton_mem_disconnectedGraphComplex hn _, Or.inr ⟨Finset.card_singleton _, ?_⟩⟩
      rw [vf_def]
      exact vfStage_mono hn ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
        (empty_pair_mem_vfTwo hn)
    · exact ⟨hE, Or.inl ((not_isPaired_vf_iff hn hE).mpr hfor)⟩

/-- Exact count of critical `p`-simplices of `vf hn`: one `0`-simplex (`{edgeZeroOne}`) and
`(n - 1)!` simplices of dimension `n - 3` (including the case `n = 3`, where both contribute at
`p = 0`). -/
theorem card_critical_vf {n : ℕ} (hn : 3 ≤ n) (p : ℕ) :
    Nat.card {σ : Finset (GraphEdge n) // (vf hn).IsCritical σ ∧ σ.card = p + 1} =
      (if p = 0 then 1 else 0) + if p = n - 3 then (n - 1).factorial else 0 := by
  classical
  let e₀ := edgeZeroOne (by omega : 2 ≤ n)
  let S₁ : Finset (Finset (GraphEdge n)) := Finset.univ.filter fun σ ↦ σ = {e₀} ∧ p = 0
  let S₂ : Finset (Finset (GraphEdge n)) := Finset.univ.filter fun σ ↦
    IsIncreasingTwoForest (by omega : 2 ≤ n) (graphOfEdges σ) ∧ p = n - 3
  have hnot_for0 : ¬ IsIncreasingTwoForest (by omega : 2 ≤ n) (graphOfEdges ({e₀} : Finset _)) := by
    intro hfor; rw [isIncreasingTwoForest_iff] at hfor
    exact hfor.2.2.1 ((graphOfEdges_adj_of_ne _ _).mpr (Finset.mem_singleton_self _)).reachable
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro σ ⟨rfl, _⟩ ⟨hfor, _⟩; exact hnot_for0 hfor
  have hfilter : Finset.univ.filter
      (fun σ : Finset (GraphEdge n) ↦ (vf hn).IsCritical σ ∧ σ.card = p + 1) = S₁ ∪ S₂ := by
    ext σ; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      isCritical_vf_iff]
    constructor
    · rintro ⟨rfl | ⟨_, hfor⟩, hcard⟩
      · left; refine ⟨rfl, ?_⟩; rw [Finset.card_singleton] at hcard; omega
      · right; refine ⟨hfor, ?_⟩
        have hc := edgesOfGraph_card_of_isIncreasingTwoForest (by omega : 2 ≤ n) hfor
        simp only [edgesOfGraph_graphOfEdges] at hc; omega
    · rintro (⟨rfl, rfl⟩ | ⟨hfor, rfl⟩)
      · exact ⟨Or.inl rfl, Finset.card_singleton _⟩
      · have hm := edgesOfGraph_mem_disconnectedGraphComplex_of_isIncreasingTwoForest hn hfor
        have hc := edgesOfGraph_card_of_isIncreasingTwoForest (by omega : 2 ≤ n) hfor
        simp only [edgesOfGraph_graphOfEdges] at hm hc
        exact ⟨Or.inr ⟨hm, hfor⟩, by omega⟩
  have hcard1 : S₁.card = if p = 0 then 1 else 0 := by
    by_cases hp : p = 0 <;> simp [S₁, hp, Finset.filter_eq']
  have hcard2 : S₂.card = if p = n - 3 then (n - 1).factorial else 0 := by
    by_cases hp : p = n - 3
    · simp only [S₂, hp, ↓reduceIte, and_true]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
        Nat.card_congr (Equiv.subtypeEquiv (graphOfEdgesEquiv n)
          (p := fun σ ↦ IsIncreasingTwoForest (by omega : 2 ≤ n) (graphOfEdges σ))
          (q := fun G ↦ IsIncreasingTwoForest (by omega : 2 ≤ n) G)
          fun σ ↦ by rw [graphOfEdgesEquiv_apply]),
        card_increasingTwoForest (by omega : 2 ≤ n)]
    · simp only [S₂, hp, and_false, Finset.filter_false, Finset.card_empty, ↓reduceIte]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilter,
    Finset.card_union_of_disjoint hdisj, hcard1, hcard2]

/-- Section 3.1 conditional homotopy equivalence: assuming `vf hn` is a gradient discrete vector
field, the geometric realization of $\mathcal{N}_n$ (`disconnectedGraphSimplicialComplex n hn`) is
homotopy equivalent to the wedge of `(n - 1)!` spheres of dimension `n - 3`. -/
theorem homotopyEquiv_sphereBouquet_of_isGradient_vf {n : ℕ} (hn : 3 ≤ n)
    (hgrad : (vf hn).IsGradient) :
    Nonempty (AbstractSimplicialComplex.Realization (disconnectedGraphSimplicialComplex n hn) ≃ₕ
      TopCat.sphereBouquet (n - 1).factorial (n - 3)) := by
  obtain ⟨h⟩ := exists_homotopyEquiv_sphereBouquet (disconnectedGraphComplex_faces_finite n)
    hgrad (n - 1).factorial (n - 3) (card_critical_vf hn)
  rw [← disconnectedGraphSimplicialComplex_toPre n hn] at h
  exact ⟨(Realization.homeomorphAbstract
    (disconnectedGraphSimplicialComplex n hn)).symm.toHomotopyEquiv.trans h⟩

end Papers.arxiv_2305_08086
