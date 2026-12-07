module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v2), https://arxiv.org/abs/2307.12028v2, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HypergraphRegularity.SparseLowerRegularity
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Bad Tripartite Subgraphs and Denseness Property

This module formalizes the bad tripartite graph families and the sparse denseness property from
the Appendix (`main.tex`, lines 641–675 and 809–820), under standard
Lean axioms:

1. **Tripartite restriction and bad tripartite graph families**: `tripartiteRestrict`,
   `IsBadTripartiteI`, and `IsBadTripartiteII`, together with subgraph-restriction equivalence
   lemmas and graph-isomorphism invariance.
2. **Denseness property and neighborhood regularity inheritance**: `HasDensenessProperty` (and
   `HasDensenessPropertyFin`), subgraph anti-monotonicity, isomorphism invariance, deterministic
   small-`N` and large-`p` guarantees, and one-sided / two-sided neighborhood inheritance bounds
   for embedded (`SimpleGraph.Copy`) and induced subgraphs.
-/

public section

namespace Papers.arxiv_2307_12028

open Finset SimpleGraph

/-! ### 1. Tripartite Restriction and Bad Tripartite Graph Families -/

/-- Spanning subgraph of `G` retaining only edges with endpoints in distinct parts among `X`, `Y`,
and `Z`. -/
def tripartiteRestrict {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X Y Z : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ X ∪ Y ∪ Z ∧ v ∈ X ∪ Y ∪ Z ∧
    ¬ (u ∈ X ∧ v ∈ X) ∧ ¬ (u ∈ Y ∧ v ∈ Y) ∧ ¬ (u ∈ Z ∧ v ∈ Z)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, fun hx ↦ h.2.2.2.1 ⟨hx.2, hx.1⟩,
    fun hy ↦ h.2.2.2.2.1 ⟨hy.2, hy.1⟩, fun hz ↦ h.2.2.2.2.2 ⟨hz.2, hz.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency characterization for `tripartiteRestrict G X Y Z`. -/
@[simp]
theorem tripartiteRestrict_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y Z : Finset V} {u v : V} :
    (tripartiteRestrict G X Y Z).Adj u v ↔
      G.Adj u v ∧ u ∈ X ∪ Y ∪ Z ∧ v ∈ X ∪ Y ∪ Z ∧
        ¬ (u ∈ X ∧ v ∈ X) ∧ ¬ (u ∈ Y ∧ v ∈ Y) ∧ ¬ (u ∈ Z ∧ v ∈ Z) := by rfl

/-- Decidable adjacency on `tripartiteRestrict G X Y Z`. -/
instance instDecidableRelTripartiteRestrictAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y Z : Finset V) :
    DecidableRel (tripartiteRestrict G X Y Z).Adj :=
  fun _ _ ↦ decidable_of_iff _ tripartiteRestrict_adj.symm

/-- `tripartiteRestrict G X Y Z` is a spanning subgraph of `G`. -/
theorem tripartiteRestrict_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (X Y Z : Finset V) : tripartiteRestrict G X Y Z ≤ G := fun _ _ h ↦ h.1

private lemma tripartiteRestrict_adj_of_mem_disjoint {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {X Y Z A B : Finset V}
    (hA : A ⊆ X ∪ Y ∪ Z) (hB : B ⊆ X ∪ Y ∪ Z)
    (hAX : Disjoint A X ∨ Disjoint B X) (hAY : Disjoint A Y ∨ Disjoint B Y)
    (hAZ : Disjoint A Z ∨ Disjoint B Z) {u v : V} (hu : u ∈ A) (hv : v ∈ B) :
    (tripartiteRestrict G X Y Z).Adj u v ↔ G.Adj u v := by
  have hd : ∀ {P : Finset V}, Disjoint A P ∨ Disjoint B P → ¬ (u ∈ P ∧ v ∈ P) := by
    rintro P (h | h) ⟨huP, hvP⟩
    · exact Finset.disjoint_left.mp h hu huP
    · exact Finset.disjoint_left.mp h hv hvP
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hA hu, hB hv, hd hAX, hd hAY, hd hAZ⟩⟩

private lemma tripartiteRestrict_adj_XY {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y Z : Finset V} (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    {u v : V} (hu : u ∈ X) (hv : v ∈ Y) :
    (tripartiteRestrict G X Y Z).Adj u v ↔ G.Adj u v :=
  tripartiteRestrict_adj_of_mem_disjoint
    (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
    (Or.inr hXY.symm) (Or.inl hXY) (Or.inl hXZ) hu hv

private lemma tripartiteRestrict_adj_XZ {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y Z : Finset V} (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    {u v : V} (hu : u ∈ X) (hv : v ∈ Z) :
    (tripartiteRestrict G X Y Z).Adj u v ↔ G.Adj u v :=
  tripartiteRestrict_adj_of_mem_disjoint
    (subset_union_left.trans subset_union_left) subset_union_right
    (Or.inr hXZ.symm) (Or.inl hXY) (Or.inl hXZ) hu hv

private lemma tripartiteRestrict_adj_YZ {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y Z : Finset V} (hXY : Disjoint X Y) (hYZ : Disjoint Y Z)
    {u v : V} (hu : u ∈ Y) (hv : v ∈ Z) :
    (tripartiteRestrict G X Y Z).Adj u v ↔ G.Adj u v :=
  tripartiteRestrict_adj_of_mem_disjoint
    (subset_union_right.trans subset_union_left) subset_union_right
    (Or.inl hXY.symm) (Or.inr hYZ.symm) (Or.inl hYZ) hu hv

private lemma isLowerDensePair_congr_of_adj_iff {V : Type*}
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {ε α p : ℝ} {A B : Finset V}
    (h : ∀ ⦃u v⦄, u ∈ A → v ∈ B → (G₁.Adj u v ↔ G₂.Adj u v)) :
    G₁.IsLowerDensePair ε α p A B ↔ G₂.IsLowerDensePair ε α p A B := by
  simp only [SimpleGraph.isLowerDensePair_iff]
  refine forall₂_congr fun A' hA' ↦ forall₂_congr fun B' hB' ↦ ?_
  have hd : G₁.edgeDensity A' B' = G₂.edgeDensity A' B' := by
    rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def]
    congr 3; ext e
    rw [SimpleGraph.mem_interedges_iff G₁, SimpleGraph.mem_interedges_iff G₂]
    exact and_congr_right fun hu ↦ and_congr_right fun hv ↦ h (hA' hu) (hB' hv)
  rw [hd]

private lemma tripartiteRestrict_neighborFinset_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y Z P : Finset V} {x : V}
    (h : ∀ p ∈ P, (tripartiteRestrict G X Y Z).Adj x p ↔ G.Adj x p) :
    (tripartiteRestrict G X Y Z).neighborFinset x ∩ P = G.neighborFinset x ∩ P := by
  ext p; simp only [mem_inter, mem_neighborFinset]; exact and_congr_left (h p)

/-- Bad tripartite graph of Type I (`\mathcal{B}^I_p`): `T` is supported as a tripartite graph on
pairwise disjoint vertex sets `X, Y, Z` of sizes `m₁, m₂, m₃`, `(X, Y)` is `(η, α, p)`-lower-dense,
`(Y, Z)` is `(ε, α, p)`-lower-dense, and at least `μ |X|` vertices `x ∈ X` fail one-sided
`(ε', α, p)`-lower-density on `(N_T(x) ∩ Y, Z)`. -/
def IsBadTripartiteI {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ)
    (α ε' ε μ η p : ℝ) : Prop :=
  Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ #X = m₁ ∧ #Y = m₂ ∧ #Z = m₃ ∧
  (∀ ⦃u v : V⦄, T.Adj u v → u ∈ X ∪ Y ∪ Z ∧ v ∈ X ∪ Y ∪ Z ∧
    ¬ (u ∈ X ∧ v ∈ X) ∧ ¬ (u ∈ Y ∧ v ∈ Y) ∧ ¬ (u ∈ Z ∧ v ∈ Z)) ∧
  T.IsLowerDensePair η α p X Y ∧ T.IsLowerDensePair ε α p Y Z ∧
  ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧
    ∀ x ∈ X', ¬ T.IsLowerDensePair ε' α p (T.neighborFinset x ∩ Y) Z

/-- Definitional expansion of `IsBadTripartiteI`. -/
theorem isBadTripartiteI_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ)
    (α ε' ε μ η p : ℝ) :
    IsBadTripartiteI T X Y Z m₁ m₂ m₃ α ε' ε μ η p =
      (Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ #X = m₁ ∧ #Y = m₂ ∧ #Z = m₃ ∧
       (∀ ⦃u v : V⦄, T.Adj u v → u ∈ X ∪ Y ∪ Z ∧ v ∈ X ∪ Y ∪ Z ∧
         ¬ (u ∈ X ∧ v ∈ X) ∧ ¬ (u ∈ Y ∧ v ∈ Y) ∧ ¬ (u ∈ Z ∧ v ∈ Z)) ∧
       T.IsLowerDensePair η α p X Y ∧ T.IsLowerDensePair ε α p Y Z ∧
       ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧
         ∀ x ∈ X', ¬ T.IsLowerDensePair ε' α p (T.neighborFinset x ∩ Y) Z) := by rfl

/-- Equivalence characterization of `IsBadTripartiteI`. -/
@[simp]
theorem isBadTripartiteI_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {X Y Z : Finset V} {m₁ m₂ m₃ : ℕ}
    {α ε' ε μ η p : ℝ} :
    IsBadTripartiteI T X Y Z m₁ m₂ m₃ α ε' ε μ η p ↔
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ #X = m₁ ∧ #Y = m₂ ∧ #Z = m₃ ∧
      (∀ ⦃u v : V⦄, T.Adj u v → u ∈ X ∪ Y ∪ Z ∧ v ∈ X ∪ Y ∪ Z ∧
        ¬ (u ∈ X ∧ v ∈ X) ∧ ¬ (u ∈ Y ∧ v ∈ Y) ∧ ¬ (u ∈ Z ∧ v ∈ Z)) ∧
      T.IsLowerDensePair η α p X Y ∧ T.IsLowerDensePair ε α p Y Z ∧
      ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧
        ∀ x ∈ X', ¬ T.IsLowerDensePair ε' α p (T.neighborFinset x ∩ Y) Z := by rfl

/-- Bad tripartite graph of Type II (`\mathcal{B}^{II}_p`): `T` is supported as a tripartite graph
on pairwise disjoint vertex sets `X, Y, Z` of sizes `m₁, m₂, m₃`, `(X, Y)` and `(X, Z)` are
`(η, α, p)`-lower-dense, `(Y, Z)` is `(ε, α, p)`-lower-dense, and at least `μ |X|` vertices `x ∈ X`
fail two-sided `(ε', α, p)`-lower-density on `(N_T(x) ∩ Y, N_T(x) ∩ Z)`. -/
def IsBadTripartiteII {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ)
    (α ε' ε μ η p : ℝ) : Prop :=
  Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ #X = m₁ ∧ #Y = m₂ ∧ #Z = m₃ ∧
  (∀ ⦃u v : V⦄, T.Adj u v → u ∈ X ∪ Y ∪ Z ∧ v ∈ X ∪ Y ∪ Z ∧
    ¬ (u ∈ X ∧ v ∈ X) ∧ ¬ (u ∈ Y ∧ v ∈ Y) ∧ ¬ (u ∈ Z ∧ v ∈ Z)) ∧
  (T.IsLowerDensePair η α p X Y ∧ T.IsLowerDensePair η α p X Z) ∧
  T.IsLowerDensePair ε α p Y Z ∧
  ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧
    ∀ x ∈ X', ¬ T.IsLowerDensePair ε' α p (T.neighborFinset x ∩ Y) (T.neighborFinset x ∩ Z)

/-- Definitional expansion of `IsBadTripartiteII`. -/
theorem isBadTripartiteII_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ)
    (α ε' ε μ η p : ℝ) :
    IsBadTripartiteII T X Y Z m₁ m₂ m₃ α ε' ε μ η p =
      (Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ #X = m₁ ∧ #Y = m₂ ∧ #Z = m₃ ∧
       (∀ ⦃u v : V⦄, T.Adj u v → u ∈ X ∪ Y ∪ Z ∧ v ∈ X ∪ Y ∪ Z ∧
         ¬ (u ∈ X ∧ v ∈ X) ∧ ¬ (u ∈ Y ∧ v ∈ Y) ∧ ¬ (u ∈ Z ∧ v ∈ Z)) ∧
       (T.IsLowerDensePair η α p X Y ∧ T.IsLowerDensePair η α p X Z) ∧
       T.IsLowerDensePair ε α p Y Z ∧
       ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧
         ∀ x ∈ X', ¬ T.IsLowerDensePair ε' α p
           (T.neighborFinset x ∩ Y) (T.neighborFinset x ∩ Z)) := by rfl

/-- Equivalence characterization of `IsBadTripartiteII`. -/
@[simp]
theorem isBadTripartiteII_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {X Y Z : Finset V} {m₁ m₂ m₃ : ℕ}
    {α ε' ε μ η p : ℝ} :
    IsBadTripartiteII T X Y Z m₁ m₂ m₃ α ε' ε μ η p ↔
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ #X = m₁ ∧ #Y = m₂ ∧ #Z = m₃ ∧
      (∀ ⦃u v : V⦄, T.Adj u v → u ∈ X ∪ Y ∪ Z ∧ v ∈ X ∪ Y ∪ Z ∧
        ¬ (u ∈ X ∧ v ∈ X) ∧ ¬ (u ∈ Y ∧ v ∈ Y) ∧ ¬ (u ∈ Z ∧ v ∈ Z)) ∧
      (T.IsLowerDensePair η α p X Y ∧ T.IsLowerDensePair η α p X Z) ∧
      T.IsLowerDensePair ε α p Y Z ∧
      ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧
        ∀ x ∈ X', ¬ T.IsLowerDensePair ε' α p
          (T.neighborFinset x ∩ Y) (T.neighborFinset x ∩ Z) := by rfl

/-- Restricting any spanning subgraph `T₀` to `tripartiteRestrict T₀ X Y Z` preserves all Type-I
badness conditions while enforcing tripartite support on `(X, Y, Z)`. -/
theorem isBadTripartiteI_tripartiteRestrict {V : Type*} [Fintype V] [DecidableEq V]
    (T₀ : SimpleGraph V) [DecidableRel T₀.Adj] {X Y Z : Finset V} {m₁ m₂ m₃ : ℕ}
    {α ε' ε μ η p : ℝ} (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hcX : #X = m₁) (hcY : #Y = m₂) (hcZ : #Z = m₃)
    (hdXY : T₀.IsLowerDensePair η α p X Y) (hdYZ : T₀.IsLowerDensePair ε α p Y Z)
    (hbad : ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧
      ∀ x ∈ X', ¬ T₀.IsLowerDensePair ε' α p (T₀.neighborFinset x ∩ Y) Z) :
    IsBadTripartiteI (tripartiteRestrict T₀ X Y Z) X Y Z m₁ m₂ m₃ α ε' ε μ η p := by
  rcases hbad with ⟨X', hX'X, hX'card, hX'bad⟩
  refine ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, fun _ _ h ↦ h.2,
    (isLowerDensePair_congr_of_adj_iff fun _ _ ↦ tripartiteRestrict_adj_XY hXY hXZ).mpr hdXY,
    (isLowerDensePair_congr_of_adj_iff fun _ _ ↦ tripartiteRestrict_adj_YZ hXY hYZ).mpr hdYZ,
    X', hX'X, hX'card, fun x hx h ↦ ?_⟩
  rw [tripartiteRestrict_neighborFinset_inter T₀ fun _ hy ↦
    tripartiteRestrict_adj_XY hXY hXZ (hX'X hx) hy] at h
  exact hX'bad x hx ((isLowerDensePair_congr_of_adj_iff fun _ _ hu hv ↦
    tripartiteRestrict_adj_YZ hXY hYZ (mem_of_mem_inter_right hu) hv).mp h)

/-- Restricting any spanning subgraph `T₀` to `tripartiteRestrict T₀ X Y Z` preserves all Type-II
badness conditions while enforcing tripartite support on `(X, Y, Z)`. -/
theorem isBadTripartiteII_tripartiteRestrict {V : Type*} [Fintype V] [DecidableEq V]
    (T₀ : SimpleGraph V) [DecidableRel T₀.Adj] {X Y Z : Finset V} {m₁ m₂ m₃ : ℕ}
    {α ε' ε μ η p : ℝ} (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hcX : #X = m₁) (hcY : #Y = m₂) (hcZ : #Z = m₃)
    (hdXY : T₀.IsLowerDensePair η α p X Y) (hdXZ : T₀.IsLowerDensePair η α p X Z)
    (hdYZ : T₀.IsLowerDensePair ε α p Y Z)
    (hbad : ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧
      ∀ x ∈ X', ¬ T₀.IsLowerDensePair ε' α p
        (T₀.neighborFinset x ∩ Y) (T₀.neighborFinset x ∩ Z)) :
    IsBadTripartiteII (tripartiteRestrict T₀ X Y Z) X Y Z m₁ m₂ m₃ α ε' ε μ η p := by
  rcases hbad with ⟨X', hX'X, hX'card, hX'bad⟩
  refine ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, fun _ _ h ↦ h.2,
    ⟨(isLowerDensePair_congr_of_adj_iff fun _ _ ↦ tripartiteRestrict_adj_XY hXY hXZ).mpr hdXY,
     (isLowerDensePair_congr_of_adj_iff fun _ _ ↦ tripartiteRestrict_adj_XZ hXY hXZ).mpr hdXZ⟩,
    (isLowerDensePair_congr_of_adj_iff fun _ _ ↦ tripartiteRestrict_adj_YZ hXY hYZ).mpr hdYZ,
    X', hX'X, hX'card, fun x hx h ↦ ?_⟩
  rw [tripartiteRestrict_neighborFinset_inter T₀ (fun _ hy ↦
      tripartiteRestrict_adj_XY hXY hXZ (hX'X hx) hy),
    tripartiteRestrict_neighborFinset_inter T₀ (fun _ hz ↦
      tripartiteRestrict_adj_XZ hXY hXZ (hX'X hx) hz)] at h
  exact hX'bad x hx ((isLowerDensePair_congr_of_adj_iff fun _ _ hu hv ↦
    tripartiteRestrict_adj_YZ hXY hYZ
      (mem_of_mem_inter_right hu) (mem_of_mem_inter_right hv)).mp h)

/-- Existence of a tripartite subgraph `T ≤ G` in `IsBadTripartiteI` is equivalent to existence of
an arbitrary subgraph `T₀ ≤ G` satisfying the lower-density and bad-neighborhood conditions. -/
theorem exists_le_isBadTripartiteI_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ) (α ε' ε μ η p : ℝ) :
    (∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      T ≤ G ∧ IsBadTripartiteI T X Y Z m₁ m₂ m₃ α ε' ε μ η p) ↔
    (Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ #X = m₁ ∧ #Y = m₂ ∧ #Z = m₃ ∧
     ∃ (T₀ : SimpleGraph V) (_ : DecidableRel T₀.Adj), T₀ ≤ G ∧
       T₀.IsLowerDensePair η α p X Y ∧ T₀.IsLowerDensePair ε α p Y Z ∧
       ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧
         ∀ x ∈ X', ¬ T₀.IsLowerDensePair ε' α p (T₀.neighborFinset x ∩ Y) Z) :=
  ⟨fun ⟨T, inst, hTG, hXY, hXZ, hYZ, hcX, hcY, hcZ, _, hdXY, hdYZ, hbad⟩ ↦
    ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, T, inst, hTG, hdXY, hdYZ, hbad⟩,
   fun ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, T₀, _, hT₀G, hdXY, hdYZ, hbad⟩ ↦
    ⟨tripartiteRestrict T₀ X Y Z, inferInstance, (tripartiteRestrict_le T₀ X Y Z).trans hT₀G,
      isBadTripartiteI_tripartiteRestrict T₀ hXY hXZ hYZ hcX hcY hcZ hdXY hdYZ hbad⟩⟩

/-- Existence of a tripartite subgraph `T ≤ G` in `IsBadTripartiteII` is equivalent to existence of
an arbitrary subgraph `T₀ ≤ G` satisfying the lower-density and bad-neighborhood conditions. -/
theorem exists_le_isBadTripartiteII_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ) (α ε' ε μ η p : ℝ) :
    (∃ (T : SimpleGraph V) (_ : DecidableRel T.Adj),
      T ≤ G ∧ IsBadTripartiteII T X Y Z m₁ m₂ m₃ α ε' ε μ η p) ↔
    (Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ #X = m₁ ∧ #Y = m₂ ∧ #Z = m₃ ∧
     ∃ (T₀ : SimpleGraph V) (_ : DecidableRel T₀.Adj), T₀ ≤ G ∧
       (T₀.IsLowerDensePair η α p X Y ∧ T₀.IsLowerDensePair η α p X Z) ∧
       T₀.IsLowerDensePair ε α p Y Z ∧
       ∃ X' ⊆ X, μ * (#X : ℝ) ≤ (#X' : ℝ) ∧
         ∀ x ∈ X', ¬ T₀.IsLowerDensePair ε' α p
           (T₀.neighborFinset x ∩ Y) (T₀.neighborFinset x ∩ Z)) :=
  ⟨fun ⟨T, inst, hTG, hXY, hXZ, hYZ, hcX, hcY, hcZ, _, hdXZ, hdYZ, hbad⟩ ↦
    ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, T, inst, hTG, hdXZ, hdYZ, hbad⟩,
   fun ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, T₀, _, hT₀G, ⟨hdXY, hdXZ⟩, hdYZ, hbad⟩ ↦
    ⟨tripartiteRestrict T₀ X Y Z, inferInstance, (tripartiteRestrict_le T₀ X Y Z).trans hT₀G,
      isBadTripartiteII_tripartiteRestrict T₀ hXY hXZ hYZ hcX hcY hcZ hdXY hdXZ hdYZ hbad⟩⟩

private lemma map_embedding_neighborFinset_inter {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] {F : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel F.Adj] [DecidableRel G.Adj] (φ : F ↪g G) (a : W) (B : Finset W) :
    G.neighborFinset (φ a) ∩ B.map φ.toEmbedding = (F.neighborFinset a ∩ B).map φ.toEmbedding := by
  ext v; simp only [mem_inter, mem_neighborFinset, mem_map]
  exact ⟨fun ⟨hadj, b, hb, h⟩ ↦ ⟨b, ⟨φ.map_rel_iff.mp (h ▸ hadj), hb⟩, h⟩,
    fun ⟨b, ⟨hadj, hb⟩, h⟩ ↦ ⟨h ▸ φ.map_rel_iff.mpr hadj, b, hb, h⟩⟩

private lemma disjoint_map_iff {α β : Type*} (f : α ↪ β) {s t : Finset α} :
    Disjoint (s.map f) (t.map f) ↔ Disjoint s t := by
  simp only [Finset.disjoint_left, mem_map]
  exact ⟨fun h x hx1 hx2 ↦ h ⟨x, hx1, rfl⟩ ⟨x, hx2, rfl⟩,
    fun h _ ⟨x, hx, h1⟩ ⟨y, hy, h2⟩ ↦ h hx (f.injective (h1.trans h2.symm) ▸ hy)⟩

private lemma tripartite_support_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {T : SimpleGraph V} {T' : SimpleGraph W} (φ : T ≃g T') {X Y Z : Finset V}
    (hsupp : ∀ ⦃u v : V⦄, T.Adj u v → u ∈ X ∪ Y ∪ Z ∧ v ∈ X ∪ Y ∪ Z ∧
      ¬ (u ∈ X ∧ v ∈ X) ∧ ¬ (u ∈ Y ∧ v ∈ Y) ∧ ¬ (u ∈ Z ∧ v ∈ Z)) :
    ∀ ⦃u' v' : W⦄, T'.Adj u' v' →
      u' ∈ X.map φ.toEquiv.toEmbedding ∪ Y.map φ.toEquiv.toEmbedding ∪
          Z.map φ.toEquiv.toEmbedding ∧
        v' ∈ X.map φ.toEquiv.toEmbedding ∪ Y.map φ.toEquiv.toEmbedding ∪
          Z.map φ.toEquiv.toEmbedding ∧
        ¬ (u' ∈ X.map φ.toEquiv.toEmbedding ∧ v' ∈ X.map φ.toEquiv.toEmbedding) ∧
        ¬ (u' ∈ Y.map φ.toEquiv.toEmbedding ∧ v' ∈ Y.map φ.toEquiv.toEmbedding) ∧
        ¬ (u' ∈ Z.map φ.toEquiv.toEmbedding ∧ v' ∈ Z.map φ.toEquiv.toEmbedding) := by
  let e : V ↪ W := φ.toEquiv.toEmbedding
  have hmem : ∀ w, w ∈ X ∪ Y ∪ Z → e w ∈ X.map e ∪ Y.map e ∪ Z.map e := fun w hw ↦ by
    rcases mem_union.mp hw with hwXY | hwZ
    · rcases mem_union.mp hwXY with hwX | hwY
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_map_of_mem e hwX))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_map_of_mem e hwY))))
    · exact mem_union.mpr (Or.inr (mem_map_of_mem e hwZ))
  intro u' v' hadj'
  obtain ⟨u, rfl⟩ := φ.toEquiv.surjective u'
  obtain ⟨v, rfl⟩ := φ.toEquiv.surjective v'
  rcases hsupp (φ.map_rel_iff.mp hadj') with ⟨hu, hv, hnX, hnY, hnZ⟩
  exact ⟨hmem u hu, hmem v hv,
    fun ⟨hu', hv'⟩ ↦ hnX ⟨(mem_map' e).mp hu', (mem_map' e).mp hv'⟩,
    fun ⟨hu', hv'⟩ ↦ hnY ⟨(mem_map' e).mp hu', (mem_map' e).mp hv'⟩,
    fun ⟨hu', hv'⟩ ↦ hnZ ⟨(mem_map' e).mp hu', (mem_map' e).mp hv'⟩⟩

/-- Forward transport of `IsBadTripartiteI` along a graph isomorphism `φ : T ≃g T'`. -/
theorem IsBadTripartiteI.map_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {T : SimpleGraph V} {T' : SimpleGraph W}
    [DecidableRel T.Adj] [DecidableRel T'.Adj] (φ : T ≃g T')
    {X Y Z : Finset V} {m₁ m₂ m₃ : ℕ} {α ε' ε μ η p : ℝ}
    (h : IsBadTripartiteI T X Y Z m₁ m₂ m₃ α ε' ε μ η p) :
    IsBadTripartiteI T' (X.map φ.toEquiv.toEmbedding) (Y.map φ.toEquiv.toEmbedding)
      (Z.map φ.toEquiv.toEmbedding) m₁ m₂ m₃ α ε' ε μ η p := by
  let e : V ↪ W := φ.toEquiv.toEmbedding
  rcases h with ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, hsupp, hdXY, hdYZ, X', hX'X, hX'c, hX'bad⟩
  refine ⟨(disjoint_map_iff e).mpr hXY, (disjoint_map_iff e).mpr hXZ,
    (disjoint_map_iff e).mpr hYZ, (card_map e).trans hcX, (card_map e).trans hcY,
    (card_map e).trans hcZ, tripartite_support_map_iso φ hsupp, hdXY.map_iso φ, hdYZ.map_iso φ,
    X'.map e, Finset.map_subset_map.mpr hX'X, by simpa using hX'c, fun x' hx' ↦ ?_⟩
  rcases mem_map.mp hx' with ⟨x, hx, rfl⟩
  change ¬ T'.IsLowerDensePair ε' α p
    (T'.neighborFinset (φ.toRelEmbedding x) ∩ Y.map φ.toRelEmbedding.toEmbedding)
    (Z.map φ.toRelEmbedding.toEmbedding)
  rw [map_embedding_neighborFinset_inter φ.toRelEmbedding x Y,
    SimpleGraph.isLowerDensePair_map_embedding_iff φ.toRelEmbedding]
  exact hX'bad x hx

/-- Forward transport of `IsBadTripartiteII` along a graph isomorphism `φ : T ≃g T'`. -/
theorem IsBadTripartiteII.map_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {T : SimpleGraph V} {T' : SimpleGraph W}
    [DecidableRel T.Adj] [DecidableRel T'.Adj] (φ : T ≃g T')
    {X Y Z : Finset V} {m₁ m₂ m₃ : ℕ} {α ε' ε μ η p : ℝ}
    (h : IsBadTripartiteII T X Y Z m₁ m₂ m₃ α ε' ε μ η p) :
    IsBadTripartiteII T' (X.map φ.toEquiv.toEmbedding) (Y.map φ.toEquiv.toEmbedding)
      (Z.map φ.toEquiv.toEmbedding) m₁ m₂ m₃ α ε' ε μ η p := by
  let e : V ↪ W := φ.toEquiv.toEmbedding
  rcases h with ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, hsupp, ⟨hdXY, hdXZ⟩, hdYZ, X', hX'X, hX'c, hX'bad⟩
  refine ⟨(disjoint_map_iff e).mpr hXY, (disjoint_map_iff e).mpr hXZ,
    (disjoint_map_iff e).mpr hYZ, (card_map e).trans hcX, (card_map e).trans hcY,
    (card_map e).trans hcZ, tripartite_support_map_iso φ hsupp,
    ⟨hdXY.map_iso φ, hdXZ.map_iso φ⟩, hdYZ.map_iso φ,
    X'.map e, Finset.map_subset_map.mpr hX'X, by simpa using hX'c, fun x' hx' ↦ ?_⟩
  rcases mem_map.mp hx' with ⟨x, hx, rfl⟩
  change ¬ T'.IsLowerDensePair ε' α p
    (T'.neighborFinset (φ.toRelEmbedding x) ∩ Y.map φ.toRelEmbedding.toEmbedding)
    (T'.neighborFinset (φ.toRelEmbedding x) ∩ Z.map φ.toRelEmbedding.toEmbedding)
  rw [map_embedding_neighborFinset_inter φ.toRelEmbedding x Y,
    map_embedding_neighborFinset_inter φ.toRelEmbedding x Z,
    SimpleGraph.isLowerDensePair_map_embedding_iff φ.toRelEmbedding]
  exact hX'bad x hx

/-! ### 2. Denseness Property and Neighborhood Regularity Inheritance -/

/-- Denseness property `\mathcal{D}^\Delta_{N, p}(\gamma, \alpha, \varepsilon', \varepsilon, \mu,
\eta)`: `G` contains no spanning subgraph `T ≤ G` from `\mathcal{B}^I_p` at part-size thresholds
`(γ p^{Δ-1} |V|, γ p^{Δ-2} |V|, γ p^{Δ-1} |V|)` or from `\mathcal{B}^{II}_p` at part-size
thresholds `(γ p^{Δ-2} |V|, γ p^{Δ-2} |V|, γ p^{Δ-2} |V|)`. -/
def HasDensenessProperty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Δ : ℕ) (γ α ε' ε μ η p : ℝ) : Prop :=
  ∀ (T : SimpleGraph V) [DecidableRel T.Adj], T ≤ G →
    ∀ (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ),
      (γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) ≤ (m₁ : ℝ) →
        γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₂ : ℝ) →
        γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) ≤ (m₃ : ℝ) →
        ¬ IsBadTripartiteI T X Y Z m₁ m₂ m₃ α ε' ε μ η p) ∧
      (γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₁ : ℝ) →
        γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₂ : ℝ) →
        γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₃ : ℝ) →
        ¬ IsBadTripartiteII T X Y Z m₁ m₂ m₃ α ε' ε μ η p)

/-- Definitional expansion of `HasDensenessProperty`. -/
theorem hasDensenessProperty_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Δ : ℕ) (γ α ε' ε μ η p : ℝ) :
    HasDensenessProperty G Δ γ α ε' ε μ η p =
      (∀ (T : SimpleGraph V) [DecidableRel T.Adj], T ≤ G →
        ∀ (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ),
          (γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) ≤ (m₁ : ℝ) →
            γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₂ : ℝ) →
            γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) ≤ (m₃ : ℝ) →
            ¬ IsBadTripartiteI T X Y Z m₁ m₂ m₃ α ε' ε μ η p) ∧
          (γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₁ : ℝ) →
            γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₂ : ℝ) →
            γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₃ : ℝ) →
            ¬ IsBadTripartiteII T X Y Z m₁ m₂ m₃ α ε' ε μ η p)) := by rfl

/-- Equivalence characterization of `HasDensenessProperty`. -/
@[simp]
theorem hasDensenessProperty_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Δ : ℕ} {γ α ε' ε μ η p : ℝ} :
    HasDensenessProperty G Δ γ α ε' ε μ η p ↔
      ∀ (T : SimpleGraph V) [DecidableRel T.Adj], T ≤ G →
        ∀ (X Y Z : Finset V) (m₁ m₂ m₃ : ℕ),
          (γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) ≤ (m₁ : ℝ) →
            γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₂ : ℝ) →
            γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) ≤ (m₃ : ℝ) →
            ¬ IsBadTripartiteI T X Y Z m₁ m₂ m₃ α ε' ε μ η p) ∧
          (γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₁ : ℝ) →
            γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₂ : ℝ) →
            γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (m₃ : ℝ) →
            ¬ IsBadTripartiteII T X Y Z m₁ m₂ m₃ α ε' ε μ η p) := by rfl

/-- Denseness property specialized to graphs on `Fin N`. -/
abbrev HasDensenessPropertyFin (N Δ : ℕ) (γ α ε' ε μ η p : ℝ) (G : SimpleGraph (Fin N)) : Prop :=
  HasDensenessProperty G Δ γ α ε' ε μ η p

/-- Spanning subgraphs inherit `HasDensenessProperty`. -/
theorem HasDensenessProperty.anti {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} {Δ : ℕ} {γ α ε' ε μ η p : ℝ}
    (hle : G₁ ≤ G₂) (h : HasDensenessProperty G₂ Δ γ α ε' ε μ η p) :
    HasDensenessProperty G₁ Δ γ α ε' ε μ η p :=
  fun T _ hTG₁ ↦ h T (hTG₁.trans hle)

/-- Monotonicity of `HasDensenessProperty` under increasing the bad-fraction threshold `μ`. -/
theorem HasDensenessProperty.mono_mu {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Δ : ℕ} {γ α ε' ε μ₁ μ₂ η p : ℝ}
    (hμ : μ₁ ≤ μ₂) (h : HasDensenessProperty G Δ γ α ε' ε μ₁ η p) :
    HasDensenessProperty G Δ γ α ε' ε μ₂ η p := by
  intro T _ hTG X Y Z m₁ m₂ m₃
  refine ⟨fun hm₁ hm₂ hm₃ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, X', hX'X, hX'c, hX'b⟩ ↦
      (h T hTG X Y Z m₁ m₂ m₃).1 hm₁ hm₂ hm₃ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, X', hX'X,
        (mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg _)).trans hX'c, hX'b⟩,
    fun hm₁ hm₂ hm₃ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, X', hX'X, hX'c, hX'b⟩ ↦
      (h T hTG X Y Z m₁ m₂ m₃).2 hm₁ hm₂ hm₃ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, X', hX'X,
        (mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg _)).trans hX'c, hX'b⟩⟩

/-- Forward transport of `HasDensenessProperty` along a graph isomorphism `e : G ≃g G'`. -/
theorem HasDensenessProperty.iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {Δ : ℕ} {γ α ε' ε μ η p : ℝ} (h : HasDensenessProperty G Δ γ α ε' ε μ η p) :
    HasDensenessProperty G' Δ γ α ε' ε μ η p := by
  classical
  intro T' _ hT'G' X' Y' Z' m₁ m₂ m₃
  have hTG : T'.comap e ≤ G := fun _ _ hadj ↦ e.map_rel_iff.mp (hT'G' hadj)
  let φ : T'.comap e ≃g T' := SimpleGraph.Iso.comap e.toEquiv T'
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  exact ⟨fun hm₁ hm₂ hm₃ hbad' ↦ (h (T'.comap e) hTG _ _ _ m₁ m₂ m₃).1
      (by simpa [hcard] using hm₁) (by simpa [hcard] using hm₂) (by simpa [hcard] using hm₃)
      (by convert hbad'.map_iso φ.symm),
    fun hm₁ hm₂ hm₃ hbad' ↦ (h (T'.comap e) hTG _ _ _ m₁ m₂ m₃).2
      (by simpa [hcard] using hm₁) (by simpa [hcard] using hm₂) (by simpa [hcard] using hm₃)
      (by convert hbad'.map_iso φ.symm)⟩

/-- Isomorphism invariance of `HasDensenessProperty`. -/
theorem hasDensenessProperty_congr_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {Δ : ℕ} {γ α ε' ε μ η p : ℝ} :
    HasDensenessProperty G Δ γ α ε' ε μ η p ↔ HasDensenessProperty G' Δ γ α ε' ε μ η p :=
  ⟨HasDensenessProperty.iso e, HasDensenessProperty.iso e.symm⟩

/-- On a nonempty vertex type of cardinality at most `2`, `HasDensenessProperty` holds vacuously
whenever `0 < γ` and `0 < p`. -/
theorem hasDensenessProperty_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (hV₁ : 1 ≤ Fintype.card V) (hV₂ : Fintype.card V ≤ 2) (G : SimpleGraph V) (Δ : ℕ)
    {γ α ε' ε μ η p : ℝ} (hγ : 0 < γ) (hp : 0 < p) :
    HasDensenessProperty G Δ γ α ε' ε μ η p := by
  intro T _ _ X Y Z m₁ m₂ m₃
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV₁
  have h1_pos : (0 : ℝ) < γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) := by positivity
  have imp : 1 ≤ m₁ → 1 ≤ m₂ → 1 ≤ m₃ → Disjoint X Y → Disjoint X Z → Disjoint Y Z →
      #X = m₁ → #Y = m₂ → #Z = m₃ → False := fun hm₁ hm₂ hm₃ hXY hXZ hYZ hcX hcY hcZ ↦ by
    have htot := card_le_univ (X ∪ Y ∪ Z)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hXZ, hYZ⟩),
      card_union_of_disjoint hXY, hcX, hcY, hcZ] at htot; omega
  exact ⟨fun hm₁ hm₂ hm₃ ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, _⟩ ↦
      imp (Nat.cast_pos.mp (h1_pos.trans_le hm₁)) (Nat.cast_pos.mp (h2_pos.trans_le hm₂))
        (Nat.cast_pos.mp (h1_pos.trans_le hm₃)) hXY hXZ hYZ hcX hcY hcZ,
    fun hm₁ hm₂ hm₃ ⟨hXY, hXZ, hYZ, hcX, hcY, hcZ, _⟩ ↦
      imp (Nat.cast_pos.mp (h2_pos.trans_le hm₁)) (Nat.cast_pos.mp (h2_pos.trans_le hm₂))
        (Nat.cast_pos.mp (h2_pos.trans_le hm₃)) hXY hXZ hYZ hcX hcY hcZ⟩

/-- Deterministic large-`p` denseness guarantee: when `0 < α ≤ 1`, `c₀ ≤ p` for `c₀ ∈ (0, 1]`,
`0 < η ≤ α / 2`, `2 * η < μ`, and `ε ≤ (α / 2) * c₀ * ε'` (`0 ≤ ε'`), every graph on a nonempty
vertex type satisfies `HasDensenessProperty` deterministically via slicing. -/
theorem hasDensenessProperty_of_large_p {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 1 ≤ Fintype.card V) (G : SimpleGraph V) (Δ : ℕ)
    {γ α ε' ε μ η p c₀ : ℝ} (hγ : 0 < γ) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hε' : 0 ≤ ε') (hη₀ : 0 < η) (hηα : η ≤ α / 2) (hημ : 2 * η < μ)
    (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hp : c₀ ≤ p) (hε : ε ≤ (α / 2) * c₀ * ε') :
    HasDensenessProperty G Δ γ α ε' ε μ η p := by
  classical
  intro T _ _ X Y Z m₁ m₂ m₃
  have hp₀ : 0 < p := hc₀0.trans_le hp
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  have hfac : (α / 2) * c₀ ≤ 1 := by nlinarith
  have hε_le_ε' : ε ≤ ε' := hε.trans (by nlinarith)
  have hγ_slice : (α / 2) * c₀ ≤ (α - η) * p :=
    mul_le_mul (by linarith) hp hc₀0.le (by linarith)
  refine ⟨fun hm₁ _ _ ⟨_, _, _, hcX, _, _, _, hdXY, hdYZ, X', hX'X, hX'c, hX'bad⟩ ↦ ?_,
    fun hm₁ _ _ ⟨_, _, _, hcX, _, _, _, ⟨hdXY, hdXZ⟩, hdYZ, X', hX'X, hX'c, hX'bad⟩ ↦ ?_⟩
  · have hX_pos : (0 : ℝ) < (#X : ℝ) := hcX ▸ (by positivity : (0 : ℝ) <
      γ * p ^ (Δ - 1) * (Fintype.card V : ℝ)).trans_le hm₁
    let lowY := {x ∈ X | ((#(T.neighborFinset x ∩ Y) : ℕ) : ℝ) < (α - η) * p * (#Y : ℝ)}
    have hlowY : (#lowY : ℝ) < η * (#X : ℝ) :=
      hdXY.card_filter_degree_lt hη₀ (card_pos.mp (Nat.cast_pos.mp hX_pos))
    obtain ⟨x, hxX', hx_nl⟩ := exists_mem_notMem_of_card_lt_card
      (Nat.cast_lt (α := ℝ).mp (by nlinarith) : #lowY < #X')
    have hdegY : ((α / 2) * c₀) * (#Y : ℝ) ≤ (#(T.neighborFinset x ∩ Y) : ℝ) := by
      refine (mul_le_mul_of_nonneg_right hγ_slice (Nat.cast_nonneg _)).trans ?_
      by_contra hlt; push Not at hlt; exact hx_nl (mem_filter.mpr ⟨hX'X hxX', hlt⟩)
    exact hX'bad x hxX' (hdYZ.subset_asymmetric inter_subset_right Subset.rfl hdegY
      (one_mul (#Z : ℝ)).le hε (by linarith [hε_le_ε']) hε_le_ε' hp₀.le)
  · have hX_pos : (0 : ℝ) < (#X : ℝ) := hcX ▸ (by positivity : (0 : ℝ) <
      γ * p ^ (Δ - 2) * (Fintype.card V : ℝ)).trans_le hm₁
    have hX_ne := card_pos.mp (Nat.cast_pos.mp hX_pos)
    let lowY := {x ∈ X | ((#(T.neighborFinset x ∩ Y) : ℕ) : ℝ) < (α - η) * p * (#Y : ℝ)}
    let lowZ := {x ∈ X | ((#(T.neighborFinset x ∩ Z) : ℕ) : ℝ) < (α - η) * p * (#Z : ℝ)}
    have hlowY : (#lowY : ℝ) < η * (#X : ℝ) := hdXY.card_filter_degree_lt hη₀ hX_ne
    have hlowZ : (#lowZ : ℝ) < η * (#X : ℝ) := hdXZ.card_filter_degree_lt hη₀ hX_ne
    have hunion : (#(lowY ∪ lowZ) : ℝ) ≤ (#lowY : ℝ) + (#lowZ : ℝ) := by
      exact_mod_cast card_union_le lowY lowZ
    obtain ⟨x, hxX', hx_nl⟩ := exists_mem_notMem_of_card_lt_card
      (Nat.cast_lt (α := ℝ).mp (by nlinarith) : #(lowY ∪ lowZ) < #X')
    have hdegY : ((α / 2) * c₀) * (#Y : ℝ) ≤ (#(T.neighborFinset x ∩ Y) : ℝ) := by
      refine (mul_le_mul_of_nonneg_right hγ_slice (Nat.cast_nonneg _)).trans ?_
      by_contra hlt; push Not at hlt
      exact hx_nl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hX'X hxX', hlt⟩)))
    have hdegZ : ((α / 2) * c₀) * (#Z : ℝ) ≤ (#(T.neighborFinset x ∩ Z) : ℝ) := by
      refine (mul_le_mul_of_nonneg_right hγ_slice (Nat.cast_nonneg _)).trans ?_
      by_contra hlt; push Not at hlt
      exact hx_nl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hX'X hxX', hlt⟩)))
    exact hX'bad x hxX' (hdYZ.subset_asymmetric inter_subset_right inter_subset_right
      hdegY hdegZ hε hε hε_le_ε' hp₀.le)

/-- Vertices `a ∈ A` whose neighborhood `N_F(a) ∩ B` fails one-sided `(ε', α, p)`-lower-density
against `D`. -/
noncomputable def badOneSidedVertices {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (ε' α p : ℝ) (A B D : Finset W) : Finset W := by
  classical exact {a ∈ A | ¬ F.IsLowerDensePair ε' α p (F.neighborFinset a ∩ B) D}

/-- Membership characterization for `badOneSidedVertices`. -/
@[simp]
theorem mem_badOneSidedVertices_iff {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {ε' α p : ℝ} {A B D : Finset W} {a : W} :
    a ∈ badOneSidedVertices F ε' α p A B D ↔
      a ∈ A ∧ ¬ F.IsLowerDensePair ε' α p (F.neighborFinset a ∩ B) D := by
  classical simp [badOneSidedVertices]

/-- Explicit filter equality for `badOneSidedVertices` under a decidability instance. -/
theorem badOneSidedVertices_eq_filter {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (ε' α p : ℝ) (A B D : Finset W)
    [DecidablePred fun a ↦ ¬ F.IsLowerDensePair ε' α p (F.neighborFinset a ∩ B) D] :
    badOneSidedVertices F ε' α p A B D =
      {a ∈ A | ¬ F.IsLowerDensePair ε' α p (F.neighborFinset a ∩ B) D} := by ext a; simp

/-- Vertices `a ∈ A` whose neighborhoods `(N_F(a) ∩ B, N_F(a) ∩ D)` fail two-sided
`(ε', α, p)`-lower-density. -/
noncomputable def badTwoSidedVertices {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (ε' α p : ℝ) (A B D : Finset W) : Finset W := by
  classical
  exact {a ∈ A | ¬ F.IsLowerDensePair ε' α p (F.neighborFinset a ∩ B) (F.neighborFinset a ∩ D)}

/-- Membership characterization for `badTwoSidedVertices`. -/
@[simp]
theorem mem_badTwoSidedVertices_iff {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {ε' α p : ℝ} {A B D : Finset W} {a : W} :
    a ∈ badTwoSidedVertices F ε' α p A B D ↔
      a ∈ A ∧ ¬ F.IsLowerDensePair ε' α p (F.neighborFinset a ∩ B) (F.neighborFinset a ∩ D) := by
  classical simp [badTwoSidedVertices]

/-- Explicit filter equality for `badTwoSidedVertices` under a decidability instance. -/
theorem badTwoSidedVertices_eq_filter {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) [DecidableRel F.Adj] (ε' α p : ℝ) (A B D : Finset W)
    [DecidablePred fun a ↦
      ¬ F.IsLowerDensePair ε' α p (F.neighborFinset a ∩ B) (F.neighborFinset a ∩ D)] :
    badTwoSidedVertices F ε' α p A B D =
      {a ∈ A | ¬ F.IsLowerDensePair ε' α p (F.neighborFinset a ∩ B) (F.neighborFinset a ∩ D)} := by
  ext a; simp

/-- One-sided neighborhood regularity inheritance for any graph `F` with a `SimpleGraph.Copy` in a
host graph `G` satisfying `HasDensenessProperty`. -/
theorem HasDensenessProperty.card_not_isLowerDensePair_oneSided_lt_of_copy
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {F : SimpleGraph W} [DecidableRel F.Adj]
    {Δ : ℕ} {γ α ε' ε μ η p : ℝ}
    (hG : HasDensenessProperty G Δ γ α ε' ε μ η p) (f : Copy F G)
    {A B D : Finset W} (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hA : γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) ≤ (#A : ℝ))
    (hB : γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (#B : ℝ))
    (hD : γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) ≤ (#D : ℝ))
    (hdAB : F.IsLowerDensePair η α p A B) (hdBD : F.IsLowerDensePair ε α p B D) :
    ((#(badOneSidedVertices F ε' α p A B D) : ℕ) : ℝ) < μ * (#A : ℝ) := by
  classical
  rw [← not_le]; intro hge
  let emb : W ↪ V := f.toEmbedding
  let T₀ : SimpleGraph V := F.map emb
  let φ : F ↪g T₀ := SimpleGraph.Embedding.map emb F
  have hT₀G : T₀ ≤ G := by rintro _ _ ⟨_, _, _, hadj, rfl, rfl⟩; exact f.toHom.map_adj hadj
  let badA := badOneSidedVertices F ε' α p A B D
  have hbadX : ∃ X' ⊆ A.map emb, μ * (#(A.map emb) : ℝ) ≤ (#X' : ℝ) ∧
      ∀ x ∈ X', ¬ T₀.IsLowerDensePair ε' α p (T₀.neighborFinset x ∩ B.map emb) (D.map emb) := by
    refine ⟨badA.map emb, Finset.map_subset_map.mpr (fun _ ha ↦ (mem_badOneSidedVertices_iff.mp
      ha).1), by simpa [badA, card_map] using hge, fun x hx ↦ ?_⟩
    rcases mem_map.mp hx with ⟨a, ha, rfl⟩
    change ¬ T₀.IsLowerDensePair ε' α p
      (T₀.neighborFinset (φ a) ∩ B.map φ.toEmbedding) (D.map φ.toEmbedding)
    rw [map_embedding_neighborFinset_inter φ a B, SimpleGraph.isLowerDensePair_map_embedding_iff φ]
    exact (mem_badOneSidedVertices_iff.mp ha).2
  exact (hG (tripartiteRestrict T₀ (A.map emb) (B.map emb) (D.map emb))
    ((tripartiteRestrict_le T₀ _ _ _).trans hT₀G) _ _ _ #A #B #D).1 hA hB hD
    (isBadTripartiteI_tripartiteRestrict T₀ ((disjoint_map_iff emb).mpr hAB)
      ((disjoint_map_iff emb).mpr hAD) ((disjoint_map_iff emb).mpr hBD)
      (card_map emb) (card_map emb) (card_map emb)
      (hdAB.map_embedding φ) (hdBD.map_embedding φ) hbadX)

/-- Two-sided neighborhood regularity inheritance for any graph `F` with a `SimpleGraph.Copy` in a
host graph `G` satisfying `HasDensenessProperty`. -/
theorem HasDensenessProperty.card_not_isLowerDensePair_twoSided_lt_of_copy
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {F : SimpleGraph W} [DecidableRel F.Adj]
    {Δ : ℕ} {γ α ε' ε μ η p : ℝ}
    (hG : HasDensenessProperty G Δ γ α ε' ε μ η p) (f : Copy F G)
    {A B D : Finset W} (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hA : γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (#A : ℝ))
    (hB : γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (#B : ℝ))
    (hD : γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (#D : ℝ))
    (hdAB : F.IsLowerDensePair η α p A B) (hdAD : F.IsLowerDensePair η α p A D)
    (hdBD : F.IsLowerDensePair ε α p B D) :
    ((#(badTwoSidedVertices F ε' α p A B D) : ℕ) : ℝ) < μ * (#A : ℝ) := by
  classical
  rw [← not_le]; intro hge
  let emb : W ↪ V := f.toEmbedding
  let T₀ : SimpleGraph V := F.map emb
  let φ : F ↪g T₀ := SimpleGraph.Embedding.map emb F
  have hT₀G : T₀ ≤ G := by rintro _ _ ⟨_, _, _, hadj, rfl, rfl⟩; exact f.toHom.map_adj hadj
  let badA := badTwoSidedVertices F ε' α p A B D
  have hbadX : ∃ X' ⊆ A.map emb, μ * (#(A.map emb) : ℝ) ≤ (#X' : ℝ) ∧
      ∀ x ∈ X', ¬ T₀.IsLowerDensePair ε' α p
        (T₀.neighborFinset x ∩ B.map emb) (T₀.neighborFinset x ∩ D.map emb) := by
    refine ⟨badA.map emb, Finset.map_subset_map.mpr (fun _ ha ↦ (mem_badTwoSidedVertices_iff.mp
      ha).1), by simpa [badA, card_map] using hge, fun x hx ↦ ?_⟩
    rcases mem_map.mp hx with ⟨a, ha, rfl⟩
    change ¬ T₀.IsLowerDensePair ε' α p
      (T₀.neighborFinset (φ a) ∩ B.map φ.toEmbedding)
      (T₀.neighborFinset (φ a) ∩ D.map φ.toEmbedding)
    rw [map_embedding_neighborFinset_inter φ a B, map_embedding_neighborFinset_inter φ a D,
      SimpleGraph.isLowerDensePair_map_embedding_iff φ]
    exact (mem_badTwoSidedVertices_iff.mp ha).2
  exact (hG (tripartiteRestrict T₀ (A.map emb) (B.map emb) (D.map emb))
    ((tripartiteRestrict_le T₀ _ _ _).trans hT₀G) _ _ _ #A #B #D).2 hA hB hD
    (isBadTripartiteII_tripartiteRestrict T₀ ((disjoint_map_iff emb).mpr hAB)
      ((disjoint_map_iff emb).mpr hAD) ((disjoint_map_iff emb).mpr hBD)
      (card_map emb) (card_map emb) (card_map emb)
      (hdAB.map_embedding φ) (hdAD.map_embedding φ) (hdBD.map_embedding φ) hbadX)

/-- One-sided neighborhood regularity inheritance for a spanning subgraph `F ≤ G`. -/
theorem HasDensenessProperty.card_not_isLowerDensePair_oneSided_lt
    {V : Type*} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {γ α ε' ε μ η p : ℝ}
    (hG : HasDensenessProperty G Δ γ α ε' ε μ η p) (hle : F ≤ G)
    {A B D : Finset V} (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hA : γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) ≤ (#A : ℝ))
    (hB : γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (#B : ℝ))
    (hD : γ * p ^ (Δ - 1) * (Fintype.card V : ℝ) ≤ (#D : ℝ))
    (hdAB : F.IsLowerDensePair η α p A B) (hdBD : F.IsLowerDensePair ε α p B D) :
    ((#(badOneSidedVertices F ε' α p A B D) : ℕ) : ℝ) < μ * (#A : ℝ) :=
  hG.card_not_isLowerDensePair_oneSided_lt_of_copy (Copy.ofLE F G hle)
    hAB hAD hBD hA hB hD hdAB hdBD

/-- Two-sided neighborhood regularity inheritance for a spanning subgraph `F ≤ G`. -/
theorem HasDensenessProperty.card_not_isLowerDensePair_twoSided_lt
    {V : Type*} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel F.Adj] {Δ : ℕ} {γ α ε' ε μ η p : ℝ}
    (hG : HasDensenessProperty G Δ γ α ε' ε μ η p) (hle : F ≤ G)
    {A B D : Finset V} (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hA : γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (#A : ℝ))
    (hB : γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (#B : ℝ))
    (hD : γ * p ^ (Δ - 2) * (Fintype.card V : ℝ) ≤ (#D : ℝ))
    (hdAB : F.IsLowerDensePair η α p A B) (hdAD : F.IsLowerDensePair η α p A D)
    (hdBD : F.IsLowerDensePair ε α p B D) :
    ((#(badTwoSidedVertices F ε' α p A B D) : ℕ) : ℝ) < μ * (#A : ℝ) :=
  hG.card_not_isLowerDensePair_twoSided_lt_of_copy (Copy.ofLE F G hle)
    hAB hAD hBD hA hB hD hdAB hdAD hdBD

private lemma subtype_map_mem_eq {V : Type*} [DecidableEq V] {S A : Finset V} (hAS : A ⊆ S) :
    (A.subtype (· ∈ (S : Set V))).map (Function.Embedding.subtype (· ∈ (S : Set V))) = A := by
  ext x; simp only [mem_map, mem_subtype, Finset.mem_coe, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right, and_iff_left_iff_imp]
  exact fun hx ↦ hAS hx

/-- One-sided neighborhood regularity inheritance on subsets `A, B, D ⊆ S` when `F ≤ G` and
`G.induce (S : Set V)` satisfies `HasDensenessProperty`. -/
theorem HasDensenessProperty.card_not_isLowerDensePair_oneSided_lt_of_induce
    {V : Type*} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel F.Adj] {S : Finset V}
    {Δ : ℕ} {γ α ε' ε μ η p : ℝ}
    (hS : HasDensenessProperty (G.induce (S : Set V)) Δ γ α ε' ε μ η p)
    (hle : F ≤ G) {A B D : Finset V}
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hDS : D ⊆ S)
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hA : γ * p ^ (Δ - 1) * (#S : ℝ) ≤ (#A : ℝ))
    (hB : γ * p ^ (Δ - 2) * (#S : ℝ) ≤ (#B : ℝ))
    (hD : γ * p ^ (Δ - 1) * (#S : ℝ) ≤ (#D : ℝ))
    (hdAB : F.IsLowerDensePair η α p A B) (hdBD : F.IsLowerDensePair ε α p B D) :
    ((#(badOneSidedVertices F ε' α p A B D) : ℕ) : ℝ) < μ * (#A : ℝ) := by
  classical
  let emb : (S : Set V) ↪ V := Function.Embedding.subtype (· ∈ (S : Set V))
  let φ : F.induce (S : Set V) ↪g F := ⟨emb, Iff.rfl⟩
  let A' := A.subtype (· ∈ (S : Set V)); let B' := B.subtype (· ∈ (S : Set V))
  let D' := D.subtype (· ∈ (S : Set V))
  have hAm := subtype_map_mem_eq hAS; have hBm := subtype_map_mem_eq hBS
  have hDm := subtype_map_mem_eq hDS; have hcS : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  have hcA_eq : #A' = #A := by rw [← hAm, card_map]
  have hcB_eq : #B' = #B := by rw [← hBm, card_map]
  have hcD_eq : #D' = #D := by rw [← hDm, card_map]
  have hlt := hS.card_not_isLowerDensePair_oneSided_lt (fun _ _ h ↦ hle h)
    ((disjoint_map_iff emb).mp (hAm.symm ▸ hBm.symm ▸ hAB))
    ((disjoint_map_iff emb).mp (hAm.symm ▸ hDm.symm ▸ hAD))
    ((disjoint_map_iff emb).mp (hBm.symm ▸ hDm.symm ▸ hBD))
    (by rw [hcS, hcA_eq]; exact hA) (by rw [hcS, hcB_eq]; exact hB)
    (by rw [hcS, hcD_eq]; exact hD)
    ((SimpleGraph.isLowerDensePair_map_embedding_iff φ).mp (by
      change F.IsLowerDensePair η α p (A'.map emb) (B'.map emb); rwa [hAm, hBm]))
    ((SimpleGraph.isLowerDensePair_map_embedding_iff φ).mp (by
      change F.IsLowerDensePair ε α p (B'.map emb) (D'.map emb); rwa [hBm, hDm]))
  have hbad_eq : #(badOneSidedVertices (F.induce (S : Set V)) ε' α p A' B' D') =
      #(badOneSidedVertices F ε' α p A B D) := by
    rw [badOneSidedVertices_eq_filter, badOneSidedVertices_eq_filter, ← hAm, filter_map, card_map]
    refine congrArg card (filter_congr fun a' _ ↦ not_congr ?_)
    rw [← SimpleGraph.isLowerDensePair_map_embedding_iff φ,
      ← map_embedding_neighborFinset_inter φ a' B']
    have hφa : φ a' = emb a' := rfl; rw [hφa, hBm, hDm]
  have hcA : (#A' : ℝ) = (#A : ℝ) := by exact_mod_cast hcA_eq
  rwa [hbad_eq, hcA] at hlt

/-- Two-sided neighborhood regularity inheritance on subsets `A, B, D ⊆ S` when `F ≤ G` and
`G.induce (S : Set V)` satisfies `HasDensenessProperty`. -/
theorem HasDensenessProperty.card_not_isLowerDensePair_twoSided_lt_of_induce
    {V : Type*} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel F.Adj] {S : Finset V}
    {Δ : ℕ} {γ α ε' ε μ η p : ℝ}
    (hS : HasDensenessProperty (G.induce (S : Set V)) Δ γ α ε' ε μ η p)
    (hle : F ≤ G) {A B D : Finset V}
    (hAS : A ⊆ S) (hBS : B ⊆ S) (hDS : D ⊆ S)
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hA : γ * p ^ (Δ - 2) * (#S : ℝ) ≤ (#A : ℝ))
    (hB : γ * p ^ (Δ - 2) * (#S : ℝ) ≤ (#B : ℝ))
    (hD : γ * p ^ (Δ - 2) * (#S : ℝ) ≤ (#D : ℝ))
    (hdAB : F.IsLowerDensePair η α p A B) (hdAD : F.IsLowerDensePair η α p A D)
    (hdBD : F.IsLowerDensePair ε α p B D) :
    ((#(badTwoSidedVertices F ε' α p A B D) : ℕ) : ℝ) < μ * (#A : ℝ) := by
  classical
  let emb : (S : Set V) ↪ V := Function.Embedding.subtype (· ∈ (S : Set V))
  let φ : F.induce (S : Set V) ↪g F := ⟨emb, Iff.rfl⟩
  let A' := A.subtype (· ∈ (S : Set V)); let B' := B.subtype (· ∈ (S : Set V))
  let D' := D.subtype (· ∈ (S : Set V))
  have hAm := subtype_map_mem_eq hAS; have hBm := subtype_map_mem_eq hBS
  have hDm := subtype_map_mem_eq hDS; have hcS : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  have hcA_eq : #A' = #A := by rw [← hAm, card_map]
  have hcB_eq : #B' = #B := by rw [← hBm, card_map]
  have hcD_eq : #D' = #D := by rw [← hDm, card_map]
  have hlt := hS.card_not_isLowerDensePair_twoSided_lt (fun _ _ h ↦ hle h)
    ((disjoint_map_iff emb).mp (hAm.symm ▸ hBm.symm ▸ hAB))
    ((disjoint_map_iff emb).mp (hAm.symm ▸ hDm.symm ▸ hAD))
    ((disjoint_map_iff emb).mp (hBm.symm ▸ hDm.symm ▸ hBD))
    (by rw [hcS, hcA_eq]; exact hA) (by rw [hcS, hcB_eq]; exact hB)
    (by rw [hcS, hcD_eq]; exact hD)
    ((SimpleGraph.isLowerDensePair_map_embedding_iff φ).mp (by
      change F.IsLowerDensePair η α p (A'.map emb) (B'.map emb); rwa [hAm, hBm]))
    ((SimpleGraph.isLowerDensePair_map_embedding_iff φ).mp (by
      change F.IsLowerDensePair η α p (A'.map emb) (D'.map emb); rwa [hAm, hDm]))
    ((SimpleGraph.isLowerDensePair_map_embedding_iff φ).mp (by
      change F.IsLowerDensePair ε α p (B'.map emb) (D'.map emb); rwa [hBm, hDm]))
  have hbad_eq : #(badTwoSidedVertices (F.induce (S : Set V)) ε' α p A' B' D') =
      #(badTwoSidedVertices F ε' α p A B D) := by
    rw [badTwoSidedVertices_eq_filter, badTwoSidedVertices_eq_filter, ← hAm, filter_map, card_map]
    refine congrArg card (filter_congr fun a' _ ↦ not_congr ?_)
    rw [← SimpleGraph.isLowerDensePair_map_embedding_iff φ,
      ← map_embedding_neighborFinset_inter φ a' B', ← map_embedding_neighborFinset_inter φ a' D']
    have hφa : φ a' = emb a' := rfl; rw [hφa, hBm, hDm]
  have hcA : (#A' : ℝ) = (#A : ℝ) := by exact_mod_cast hcA_eq
  rwa [hbad_eq, hcA] at hlt

end Papers.arxiv_2307_12028
