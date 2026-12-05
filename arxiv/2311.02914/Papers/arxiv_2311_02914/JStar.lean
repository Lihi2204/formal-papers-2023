module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seog-Jin Kim, Xiaopan Lian, "Tight Upper
   Bound on the Clique Size in the Square of 2-Degenerate Graphs", arXiv:2311.02914,
   https://arxiv.org/abs/2311.02914, DOI: https://doi.org/10.1002/jgt.23201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02914.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Auxiliary Bipartite Graph `J*` and Weighted Degree-Count Bounds

This module formalizes the Section 3.3 auxiliary bipartite graph $J^*$ on $W \cup U^* \cup T^*$
together with its degree counts $x, y, z$, the repaired bipartiteness, $2$-degeneracy, and
Claim `\label{claim:valueofxyz}` results, and the unconditional bound $3x + 5y + 6z \le 30$ valid
for every subset $U \subseteq T^*$ of a $6$-vertex set $T^*$ disjoint from $W$ in a
$2$-subgraph-degenerate graph $G$.

## Main declarations

- `JStarVertex`, `instFintypeJStarVertex`, `jStar`, `jStar_def`, `jStar_adj_inW_inT`,
  `jStar_adj_inT_inW`, `jStar_adj_inUStar_inT`, `jStar_adj_inT_inUStar`, `jStar_adj_inW_inW`,
  `jStar_adj_inW_inUStar`, `jStar_adj_inUStar_inW`, `jStar_adj_inUStar_inUStar`,
  `jStar_adj_inT_inT`, `instDecidableRelJStarAdj`
- `jStarLeft`, `jStarLeft_def`, `mem_jStarLeft_inW`, `mem_jStarLeft_inUStar`,
  `notMem_jStarLeft_inT`, `jStarX`, `jStarX_def`, `jStarY`, `jStarY_def`, `jStarZ`, `jStarZ_def`
- `jStar_degree_inW`, `jStar_degree_inUStar`, `jStarX_eq`, `jStarY_eq`, `jStarZ_eq`
- `jStar_isBipartite`, `jStar_isDegenerate_two_of_U_empty`,
  `claim_valueofxyz_of_isDegenerate_bipartite`, `claim_valueofxyz_of_U_empty`
- `three_mul_jStarX_add_five_mul_jStarY_add_six_mul_jStarZ_le_thirty`

## Source correspondence

Corresponds to `Clique-bound-2-generate-graph-Nov6.tex`:
- Definition of $J^*$ and its degree counts $x, y, z$ (lines 1666–1675, 1741–1749):
  `JStarVertex`, `jStar`, `jStarLeft`, `jStarX`, `jStarY`, `jStarZ`, `jStar_degree_inW`,
  `jStar_degree_inUStar`, `jStarX_eq`, `jStarY_eq`, `jStarZ_eq`.
- Unnamed Claim (lines 1717–1719): `jStar_isBipartite`, `jStar_isDegenerate_two_of_U_empty`.
- Claim `\label{claim:valueofxyz}` (lines 1751–1771):
  `claim_valueofxyz_of_isDegenerate_bipartite`, `claim_valueofxyz_of_U_empty`.
- Final linear-inequality contradiction against `30 < 3x + 5y + 6z` (lines 1749, 1772–1788):
  `three_mul_jStarX_add_five_mul_jStarY_add_six_mul_jStarZ_le_thirty`.

## Formalization Notes

In Section 3.3 (`Clique-bound-2-generate-graph-Nov6.tex`, lines 1717–1760), the unnamed claim that
$J^*$ is $2$-degenerate and parts (1)–(3) of Claim `\label{claim:valueofxyz}` do not hold in
general when $U \neq \emptyset$ (e.g. a triangle inside $U$ produces $K_{3,3} \subseteq J^*$).
This module establishes the bipartiteness of $J^*$, the $2$-degeneracy and
Claim `\label{claim:valueofxyz}` bounds whenever $J^*$ is $2$-degenerate (in particular when
$U = \emptyset$), and the unconditional inequality $3x + 5y + 6z \le 30$ for all $U \subseteq T^*$
directly from the $2$-degeneracy of $G[W \cup T^*]$.
-/

public section

open scoped Finset

namespace Papers.arxiv_2311_02914

open SimpleGraph

/-! ### 1. Definition of `J*`, Its Bipartition, and Degree Counts -/

section Definition
variable {V : Type*}

/-- Vertices of the auxiliary bipartite graph $J^*$ on $W \cup U^* \cup T^*$, where $U^*$ is a
disjoint copy of $U$ and $W, T^*$ are treated as disjoint summands. -/
inductive JStarVertex (W U Tstar : Finset V)
  /-- A vertex $w \in W$ in the left part of $J^*$. -/
  | inW (w : W)
  /-- The copy $u^* \in U^*$ of $u \in U$ in the left part of $J^*$. -/
  | inUStar (u : U)
  /-- A vertex $t \in T^*$ in the right part of $J^*$. -/
  | inT (t : Tstar)
  deriving DecidableEq

/-- Explicit `Fintype` instance on `JStarVertex W U Tstar` via `(W ⊕ U) ⊕ Tstar`. -/
instance instFintypeJStarVertex (W U Tstar : Finset V) : Fintype (JStarVertex W U Tstar) :=
  Fintype.ofEquiv ((W ⊕ U) ⊕ Tstar)
    { toFun | .inl (.inl w) => .inW w | .inl (.inr u) => .inUStar u | .inr t => .inT t
      invFun | .inW w => .inl (.inl w) | .inUStar u => .inl (.inr u) | .inT t => .inr t
      left_inv := fun x ↦ by rcases x with (w | u) | t <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

/-- The auxiliary bipartite graph $J^*$ on $W \cup U^* \cup T^*$: $w \in W$ is adjacent to
$t \in T^*$ iff `G.Adj w.1 t.1`, and $u^* \in U^*$ is adjacent to $t \in T^*$ iff
`t.1 = u.1 ∨ G.Adj u.1 t.1`. -/
def jStar (G : SimpleGraph V) (W U Tstar : Finset V) : SimpleGraph (JStarVertex W U Tstar) where
  Adj
    | .inW w, .inT t => G.Adj w.1 t.1
    | .inT t, .inW w => G.Adj w.1 t.1
    | .inUStar u, .inT t => t.1 = u.1 ∨ G.Adj u.1 t.1
    | .inT t, .inUStar u => t.1 = u.1 ∨ G.Adj u.1 t.1
    | _, _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h ↦ by cases a <;> exact h⟩

/-- Definitional expansion of adjacency in `jStar`. -/
theorem jStar_def (G : SimpleGraph V) (W U Tstar : Finset V) :
    (jStar G W U Tstar).Adj = fun a b ↦ match a, b with
      | .inW w, .inT t => G.Adj w.1 t.1
      | .inT t, .inW w => G.Adj w.1 t.1
      | .inUStar u, .inT t => t.1 = u.1 ∨ G.Adj u.1 t.1
      | .inT t, .inUStar u => t.1 = u.1 ∨ G.Adj u.1 t.1
      | _, _ => False := by rfl

/-- Adjacency in `jStar` between `inW w` and `inT t`. -/
@[simp, grind =] theorem jStar_adj_inW_inT {G : SimpleGraph V} {W U Tstar : Finset V} {w : W}
    {t : Tstar} : (jStar G W U Tstar).Adj (.inW w) (.inT t) ↔ G.Adj w.1 t.1 := by rfl

/-- Adjacency in `jStar` between `inT t` and `inW w`. -/
@[simp, grind =] theorem jStar_adj_inT_inW {G : SimpleGraph V} {W U Tstar : Finset V} {t : Tstar}
    {w : W} : (jStar G W U Tstar).Adj (.inT t) (.inW w) ↔ G.Adj w.1 t.1 := by rfl

/-- Adjacency in `jStar` between `inUStar u` and `inT t`. -/
@[simp, grind =] theorem jStar_adj_inUStar_inT {G : SimpleGraph V} {W U Tstar : Finset V} {u : U}
    {t : Tstar} : (jStar G W U Tstar).Adj (.inUStar u) (.inT t) ↔ t.1 = u.1 ∨ G.Adj u.1 t.1 := by
  rfl

/-- Adjacency in `jStar` between `inT t` and `inUStar u`. -/
@[simp, grind =] theorem jStar_adj_inT_inUStar {G : SimpleGraph V} {W U Tstar : Finset V}
    {t : Tstar} {u : U} :
    (jStar G W U Tstar).Adj (.inT t) (.inUStar u) ↔ t.1 = u.1 ∨ G.Adj u.1 t.1 := by rfl

/-- No edges join two vertices of $W$ in `jStar`. -/
@[simp] theorem jStar_adj_inW_inW {G : SimpleGraph V} {W U Tstar : Finset V} {w₁ w₂ : W} :
    ¬ (jStar G W U Tstar).Adj (.inW w₁) (.inW w₂) := by exact id

/-- No edges join $W$ and $U^*$ in `jStar`. -/
@[simp] theorem jStar_adj_inW_inUStar {G : SimpleGraph V} {W U Tstar : Finset V} {w : W} {u : U} :
    ¬ (jStar G W U Tstar).Adj (.inW w) (.inUStar u) := by exact id

/-- No edges join $U^*$ and $W$ in `jStar`. -/
@[simp] theorem jStar_adj_inUStar_inW {G : SimpleGraph V} {W U Tstar : Finset V} {u : U} {w : W} :
    ¬ (jStar G W U Tstar).Adj (.inUStar u) (.inW w) := by exact id

/-- No edges join two vertices of $U^*$ in `jStar`. -/
@[simp] theorem jStar_adj_inUStar_inUStar {G : SimpleGraph V} {W U Tstar : Finset V} {u₁ u₂ : U} :
    ¬ (jStar G W U Tstar).Adj (.inUStar u₁) (.inUStar u₂) := by exact id

/-- No edges join two vertices of $T^*$ in `jStar`. -/
@[simp] theorem jStar_adj_inT_inT {G : SimpleGraph V} {W U Tstar : Finset V} {t₁ t₂ : Tstar} :
    ¬ (jStar G W U Tstar).Adj (.inT t₁) (.inT t₂) := by exact id

/-- Decidability of adjacency in `jStar`. -/
instance instDecidableRelJStarAdj [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W U Tstar : Finset V} : DecidableRel (jStar G W U Tstar).Adj
  | .inW _, .inT _ => decidable_of_iff' _ jStar_adj_inW_inT
  | .inT _, .inW _ => decidable_of_iff' _ jStar_adj_inT_inW
  | .inUStar _, .inT _ => decidable_of_iff' _ jStar_adj_inUStar_inT
  | .inT _, .inUStar _ => decidable_of_iff' _ jStar_adj_inT_inUStar
  | .inW _, .inW _ => isFalse jStar_adj_inW_inW
  | .inW _, .inUStar _ => isFalse jStar_adj_inW_inUStar
  | .inUStar _, .inW _ => isFalse jStar_adj_inUStar_inW
  | .inUStar _, .inUStar _ => isFalse jStar_adj_inUStar_inUStar
  | .inT _, .inT _ => isFalse jStar_adj_inT_inT

/-- The left bipartition class $W \cup U^*$ of `jStar`. -/
def jStarLeft (W U Tstar : Finset V) : Finset (JStarVertex W U Tstar) :=
  Finset.univ.filter fun v ↦
    (match v with | .inW _ => true | .inUStar _ => true | .inT _ => false) = true

/-- Definitional expansion of `jStarLeft`. -/
theorem jStarLeft_def (W U Tstar : Finset V) :
    jStarLeft W U Tstar = Finset.univ.filter fun v ↦
      (match v with | .inW _ => true | .inUStar _ => true | .inT _ => false) = true := by rfl

/-- Every vertex `inW w` belongs to `jStarLeft`. -/
@[simp] theorem mem_jStarLeft_inW {W U Tstar : Finset V} (w : W) :
    JStarVertex.inW w ∈ jStarLeft W U Tstar := by simp [jStarLeft]

/-- Every vertex `inUStar u` belongs to `jStarLeft`. -/
@[simp] theorem mem_jStarLeft_inUStar {W U Tstar : Finset V} (u : U) :
    JStarVertex.inUStar u ∈ jStarLeft W U Tstar := by simp [jStarLeft]

/-- No vertex `inT t` belongs to `jStarLeft`. -/
@[simp] theorem notMem_jStarLeft_inT {W U Tstar : Finset V} (t : Tstar) :
    JStarVertex.inT t ∉ jStarLeft W U Tstar := by simp [jStarLeft]

/-- Count $x$ of vertices in $W \cup U^*$ having degree exactly $3$ in `jStar`. -/
def jStarX [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W U Tstar : Finset V) : ℕ :=
  #((jStarLeft W U Tstar).filter fun v ↦ (jStar G W U Tstar).degree v = 3)

/-- Definitional expansion of `jStarX`. -/
theorem jStarX_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W U Tstar : Finset V) :
    jStarX G W U Tstar =
      #((jStarLeft W U Tstar).filter fun v ↦ (jStar G W U Tstar).degree v = 3) := by rfl

/-- Count $y$ of vertices in $W \cup U^*$ having degree exactly $4$ in `jStar`. -/
def jStarY [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W U Tstar : Finset V) : ℕ :=
  #((jStarLeft W U Tstar).filter fun v ↦ (jStar G W U Tstar).degree v = 4)

/-- Definitional expansion of `jStarY`. -/
theorem jStarY_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W U Tstar : Finset V) :
    jStarY G W U Tstar =
      #((jStarLeft W U Tstar).filter fun v ↦ (jStar G W U Tstar).degree v = 4) := by rfl

/-- Count $z$ of vertices in $W \cup U^*$ having degree at least $5$ in `jStar`. -/
def jStarZ [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (W U Tstar : Finset V) : ℕ :=
  #((jStarLeft W U Tstar).filter fun v ↦ 5 ≤ (jStar G W U Tstar).degree v)

/-- Definitional expansion of `jStarZ`. -/
theorem jStarZ_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W U Tstar : Finset V) :
    jStarZ G W U Tstar =
      #((jStarLeft W U Tstar).filter fun v ↦ 5 ≤ (jStar G W U Tstar).degree v) := by rfl

end Definition

/-! ### 2. Degree Formulas and Decomposition of `x, y, z` -/

section DegreeFormulas
variable {V : Type*}

private lemma jStar_degree_inW_eq_card_filter [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W U Tstar : Finset V} (w : W) :
    (jStar G W U Tstar).degree (.inW w) = #(Tstar.filter (G.Adj w.1)) := by
  rw [← card_neighborFinset_eq_degree]; symm
  refine Finset.card_bij (fun x hx ↦ JStarVertex.inT ⟨x, (Finset.mem_filter.mp hx).1⟩)
    (fun x hx ↦ ((jStar G W U Tstar).mem_neighborFinset _ _).mpr
      (jStar_adj_inW_inT.mpr (Finset.mem_filter.mp hx).2))
    (fun _ _ _ _ h ↦ congrArg Subtype.val (JStarVertex.inT.inj h)) fun v hv ↦ ?_
  rcases v with w' | u' | t
  · exact (jStar_adj_inW_inW (((jStar G W U Tstar).mem_neighborFinset _ _).mp hv)).elim
  · exact (jStar_adj_inW_inUStar (((jStar G W U Tstar).mem_neighborFinset _ _).mp hv)).elim
  · exact ⟨t.1, Finset.mem_filter.mpr ⟨t.2,
      jStar_adj_inW_inT.mp (((jStar G W U Tstar).mem_neighborFinset _ _).mp hv)⟩, rfl⟩

private lemma jStar_degree_inUStar_eq_card_filter [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W U Tstar : Finset V} (hUT : U ⊆ Tstar) (u : U) :
    (jStar G W U Tstar).degree (.inUStar u) = #(Tstar.filter (G.Adj u.1)) + 1 := by
  have huNotMem : u.1 ∉ Tstar.filter (G.Adj u.1) := fun h ↦
    G.loopless.irrefl u.1 (Finset.mem_filter.mp h).2
  rw [← card_neighborFinset_eq_degree, ← Finset.card_insert_of_notMem huNotMem]; symm
  refine Finset.card_bij (fun x hx ↦ JStarVertex.inT ⟨x,
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hUT u.2) fun h ↦ (Finset.mem_filter.mp h).1⟩)
    (fun x hx ↦ ((jStar G W U Tstar).mem_neighborFinset _ _).mpr <| jStar_adj_inUStar_inT.mpr <|
      (Finset.mem_insert.mp hx).imp id fun h ↦ (Finset.mem_filter.mp h).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (JStarVertex.inT.inj h)) fun v hv ↦ ?_
  rcases v with w' | u' | t
  · exact (jStar_adj_inUStar_inW (((jStar G W U Tstar).mem_neighborFinset _ _).mp hv)).elim
  · exact (jStar_adj_inUStar_inUStar (((jStar G W U Tstar).mem_neighborFinset _ _).mp hv)).elim
  · exact (jStar_adj_inUStar_inT.mp (((jStar G W U Tstar).mem_neighborFinset _ _).mp hv)).elim
      (fun heq ↦ ⟨t.1, Finset.mem_insert.mpr (Or.inl heq), rfl⟩)
      fun hadj ↦ ⟨t.1, Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨t.2, hadj⟩)), rfl⟩

private lemma filter_adj_eq_neighborFinset_inter [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (Tstar : Finset V) (v : V) :
    Tstar.filter (G.Adj v) = G.neighborFinset v ∩ Tstar := by ext x; simp [and_comm]

/-- The degree of `inW w` in `jStar G W U Tstar` equals the number of neighbors of `w.1` in
`Tstar`. -/
theorem jStar_degree_inW [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W U Tstar : Finset V} (w : W) :
    (jStar G W U Tstar).degree (.inW w) = #(G.neighborFinset w.1 ∩ Tstar) := by
  rw [jStar_degree_inW_eq_card_filter, filter_adj_eq_neighborFinset_inter]

/-- When `U ⊆ Tstar`, the degree of `inUStar u` in `jStar G W U Tstar` equals the number of
neighbors of `u.1` in `Tstar` plus `1`. -/
theorem jStar_degree_inUStar [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W U Tstar : Finset V} (hUT : U ⊆ Tstar) (u : U) :
    (jStar G W U Tstar).degree (.inUStar u) = #(G.neighborFinset u.1 ∩ Tstar) + 1 := by
  rw [jStar_degree_inUStar_eq_card_filter hUT, filter_adj_eq_neighborFinset_inter]

private lemma card_filter_jStarLeft_degree [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W U Tstar : Finset V} (hUT : U ⊆ Tstar) (P : ℕ → Prop)
    [DecidablePred P] :
    #((jStarLeft W U Tstar).filter fun v ↦ P ((jStar G W U Tstar).degree v)) =
      #(U.filter fun u ↦ P (#(Tstar.filter (G.Adj u)) + 1)) +
        #(W.filter fun w ↦ P (#(Tstar.filter (G.Adj w)))) := by
  let A : Finset (JStarVertex W U Tstar) := (Finset.univ : Finset U).image JStarVertex.inUStar
  let B : Finset (JStarVertex W U Tstar) := (Finset.univ : Finset W).image JStarVertex.inW
  have hL : jStarLeft W U Tstar = A ∪ B := by ext v; cases v <;> simp [A, B]
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB ↦ by
    rcases Finset.mem_image.mp hvA with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hvB with ⟨_, _, h⟩; cases h
  rw [hL, Finset.filter_union, Finset.card_union_of_disjoint
    (hAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · symm; refine Finset.card_bij (fun u hu ↦ JStarVertex.inUStar ⟨u, (Finset.mem_filter.mp hu).1⟩)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        rw [jStar_degree_inUStar_eq_card_filter hUT]; exact (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (JStarVertex.inUStar.inj h)) fun v hv ↦ ?_
    rcases Finset.mem_filter.mp hv with ⟨hvA, hP⟩
    rcases Finset.mem_image.mp hvA with ⟨u, _, rfl⟩
    exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, by rwa [← jStar_degree_inUStar_eq_card_filter hUT u]⟩,
      rfl⟩
  · symm; refine Finset.card_bij (fun w hw ↦ JStarVertex.inW ⟨w, (Finset.mem_filter.mp hw).1⟩)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by
        rw [jStar_degree_inW_eq_card_filter]; exact (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (JStarVertex.inW.inj h)) fun v hv ↦ ?_
    rcases Finset.mem_filter.mp hv with ⟨hvB, hP⟩
    rcases Finset.mem_image.mp hvB with ⟨w, _, rfl⟩
    exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, by rwa [← jStar_degree_inW_eq_card_filter w]⟩, rfl⟩

/-- Decomposition of `jStarX` into degree-$2$ vertices of $U$ and degree-$3$ vertices of $W$ into
`Tstar`. -/
theorem jStarX_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W U Tstar : Finset V} (hUT : U ⊆ Tstar) :
    jStarX G W U Tstar =
      #(U.filter fun u ↦ #(G.neighborFinset u ∩ Tstar) = 2) +
        #(W.filter fun w ↦ #(G.neighborFinset w ∩ Tstar) = 3) := by
  simpa [jStarX_def, filter_adj_eq_neighborFinset_inter] using
    card_filter_jStarLeft_degree (G := G) (W := W) hUT (fun d ↦ d = 3)

/-- Decomposition of `jStarY` into degree-$3$ vertices of $U$ and degree-$4$ vertices of $W$ into
`Tstar`. -/
theorem jStarY_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W U Tstar : Finset V} (hUT : U ⊆ Tstar) :
    jStarY G W U Tstar =
      #(U.filter fun u ↦ #(G.neighborFinset u ∩ Tstar) = 3) +
        #(W.filter fun w ↦ #(G.neighborFinset w ∩ Tstar) = 4) := by
  simpa [jStarY_def, filter_adj_eq_neighborFinset_inter] using
    card_filter_jStarLeft_degree (G := G) (W := W) hUT (fun d ↦ d = 4)

/-- Decomposition of `jStarZ` into vertices of $U$ with $\ge 4$ neighbors and vertices of $W$ with
$\ge 5$ neighbors in `Tstar`. -/
theorem jStarZ_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W U Tstar : Finset V} (hUT : U ⊆ Tstar) :
    jStarZ G W U Tstar =
      #(U.filter fun u ↦ 4 ≤ #(G.neighborFinset u ∩ Tstar)) +
        #(W.filter fun w ↦ 5 ≤ #(G.neighborFinset w ∩ Tstar)) := by
  simpa [jStarZ_def, filter_adj_eq_neighborFinset_inter, Nat.succ_le_succ_iff] using
    card_filter_jStarLeft_degree (G := G) (W := W) hUT (fun d ↦ 5 ≤ d)

end DegreeFormulas

/-! ### 3. Repaired Theorems for `J*` and Claim `\label{claim:valueofxyz}` -/

section RepairedClaims
variable {V : Type*}

/-- The auxiliary graph `jStar G W U Tstar` is bipartite with bipartition `(W ∪ U*, T*)`. -/
theorem jStar_isBipartite (G : SimpleGraph V) (W U Tstar : Finset V) :
    (jStar G W U Tstar).IsBipartite := by
  refine ⟨Coloring.mk (fun | .inW _ => (0 : Fin 2) | .inUStar _ => 0 | .inT _ => 1) ?_⟩
  rintro (w₁ | u₁ | t₁) (w₂ | u₂ | t₂) h <;> simp_all

/-- Repaired Unnamed Claim (lines 1717–1719): when `G` is `2`-subgraph-degenerate, `W` and `Tstar`
are disjoint, and `U = ∅`, the graph `jStar G W U Tstar` is `2`-degenerate. -/
theorem jStar_isDegenerate_two_of_U_empty {G : SimpleGraph V} {W U Tstar : Finset V}
    (hG : G.IsSubgraphDegenerate 2) (hdisj : Disjoint W Tstar) (hU : U = ∅) :
    (jStar G W U Tstar).IsDegenerate 2 := by
  let hhom : (jStar G W U Tstar) →g G :=
    { toFun := fun
        | .inW w => w.1
        | .inUStar u => (Finset.notMem_empty u.1 (hU ▸ u.2)).elim
        | .inT t => t.1
      map_rel' := by
        rintro (w₁ | u₁ | t₁) (w₂ | u₂ | t₂) h
        · exact (jStar_adj_inW_inW h).elim
        · exact (jStar_adj_inW_inUStar h).elim
        · exact jStar_adj_inW_inT.mp h
        · exact (Finset.notMem_empty u₁.1 (hU ▸ u₁.2)).elim
        · exact (Finset.notMem_empty u₁.1 (hU ▸ u₁.2)).elim
        · exact (Finset.notMem_empty u₁.1 (hU ▸ u₁.2)).elim
        · exact (jStar_adj_inT_inW.mp h).symm
        · exact (Finset.notMem_empty u₂.1 (hU ▸ u₂.2)).elim
        · exact (jStar_adj_inT_inT h).elim }
  have hinj : Function.Injective hhom := by
    rintro (w₁ | u₁ | t₁) (w₂ | u₂ | t₂) heq
    · exact congrArg JStarVertex.inW (Subtype.ext heq)
    · exact (Finset.notMem_empty u₂.1 (hU ▸ u₂.2)).elim
    · change w₁.1 = t₂.1 at heq; exact (Finset.disjoint_left.mp hdisj w₁.2 (heq ▸ t₂.2)).elim
    · exact (Finset.notMem_empty u₁.1 (hU ▸ u₁.2)).elim
    · exact (Finset.notMem_empty u₁.1 (hU ▸ u₁.2)).elim
    · exact (Finset.notMem_empty u₁.1 (hU ▸ u₁.2)).elim
    · change t₁.1 = w₂.1 at heq; exact (Finset.disjoint_left.mp hdisj w₂.2 (heq.symm ▸ t₁.2)).elim
    · exact (Finset.notMem_empty u₂.1 (hU ▸ u₂.2)).elim
    · exact congrArg JStarVertex.inT (Subtype.ext heq)
  exact (hG.of_hom_injective hhom hinj).isDegenerate

private lemma sum_degree_jStar_le_two_mul_add_eight [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W U Tstar : Finset V} (hdeg : (jStar G W U Tstar).IsDegenerate 2)
    (hTcard : #Tstar = 6) {Q : Finset (JStarVertex W U Tstar)} (hQ : Q ⊆ jStarLeft W U Tstar) :
    ∑ v ∈ Q, (jStar G W U Tstar).degree v ≤ 2 * #Q + 8 := by
  classical
  let R : Finset (JStarVertex W U Tstar) := (Finset.univ : Finset Tstar).image JStarVertex.inT
  let S : Finset (JStarVertex W U Tstar) := Q ∪ R
  have hQR : Disjoint Q R := Finset.disjoint_left.mpr fun v hvQ hvR ↦ by
    rcases Finset.mem_image.mp hvR with ⟨t, _, rfl⟩; exact notMem_jStarLeft_inT t (hQ hvQ)
  have hRcard : #R = 6 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ JStarVertex.inT.inj h),
      Finset.card_univ, Fintype.card_coe, hTcard]
  have hScard : Fintype.card (S : Set (JStarVertex W U Tstar)) = #Q + 6 := by
    simp [S, Finset.card_union_of_disjoint hQR, hRcard]
  have hJdeg : ((jStar G W U Tstar).induce (S : Set _)).IsDegenerate 2 :=
    (hdeg.isSubgraphDegenerate.induce (S : Set _)).isDegenerate
  obtain ⟨c⟩ := jStar_isBipartite G W U Tstar
  have hJbip : ((jStar G W U Tstar).induce (S : Set _)).IsBipartite :=
    ⟨c.comp (Embedding.induce (G := jStar G W U Tstar) (S : Set _)).toHom⟩
  have hedge := card_edgeFinset_le_two_mul_sub_four_of_isBipartite hJdeg hJbip (by omega)
  have hsum_le : ∑ v ∈ Q, (jStar G W U Tstar).degree v ≤
      #((jStar G W U Tstar).induce (S : Set _)).edgeFinset := by
    let P := (Finset.univ : Finset (Q : Set (JStarVertex W U Tstar))).sigma
      fun v ↦ (jStar G W U Tstar).neighborFinset v.1
    have hPcard : #P = ∑ v ∈ Q, (jStar G W U Tstar).degree v := by
      rw [Finset.card_sigma, ← Finset.sum_coe_sort Q (fun v ↦ (jStar G W U Tstar).degree v)]
      exact Finset.sum_congr rfl fun v _ ↦ card_neighborFinset_eq_degree _ _
    have hadj_inR : ∀ v ∈ Q, ∀ w, (jStar G W U Tstar).Adj v w → w ∈ R := fun v hvQ w hadj ↦ by
      rcases w with _ | _ | t
      · rcases v with _ | _ | t <;>
          [exact (jStar_adj_inW_inW hadj).elim; exact (jStar_adj_inUStar_inW hadj).elim;
           exact (notMem_jStarLeft_inT t (hQ hvQ)).elim]
      · rcases v with _ | _ | t <;>
          [exact (jStar_adj_inW_inUStar hadj).elim; exact (jStar_adj_inUStar_inUStar hadj).elim;
           exact (notMem_jStarLeft_inT t (hQ hvQ)).elim]
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    rw [← hPcard]
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if h : p.2 ∈ S then s(⟨p.1.1, Finset.mem_union_left R p.1.2⟩, ⟨p.2, h⟩) else
        s(⟨p.1.1, Finset.mem_union_left R p.1.2⟩, ⟨p.1.1, Finset.mem_union_left R p.1.2⟩))
      (fun p hp ↦ ?_) (fun p hp q hq heq ↦ ?_)
    · have hadj := ((jStar G W U Tstar).mem_neighborFinset _ _).mp (Finset.mem_sigma.mp hp).2
      have hp2S : p.2 ∈ S := Finset.mem_union_right Q (hadj_inR p.1.1 p.1.2 p.2 hadj)
      simpa [hp2S] using hadj
    · have hp2R := hadj_inR p.1.1 p.1.2 p.2
        (((jStar G W U Tstar).mem_neighborFinset _ _).mp (Finset.mem_sigma.mp hp).2)
      have hq2R := hadj_inR q.1.1 q.1.2 q.2
        (((jStar G W U Tstar).mem_neighborFinset _ _).mp (Finset.mem_sigma.mp hq).2)
      have hp2S : p.2 ∈ S := Finset.mem_union_right Q hp2R
      have hq2S : q.2 ∈ S := Finset.mem_union_right Q hq2R
      simp only [hp2S, hq2S, ↓reduceDIte] at heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Sigma.ext (Subtype.ext (Subtype.mk.inj h1)) (heq_of_eq (Subtype.mk.inj h2))
      · exact (Finset.disjoint_left.mp hQR p.1.2 (Subtype.mk.inj h1 ▸ hq2R)).elim
  omega

private lemma card_mul_le_sum_filter {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P n → k ≤ n) :
    k * #(s.filter fun x ↦ P (f x)) ≤ ∑ x ∈ s.filter (fun x ↦ P (f x)), f x := by
  calc k * #(s.filter fun x ↦ P (f x)) = ∑ _ ∈ s.filter (fun x ↦ P (f x)), k := by simp [mul_comm]
    _ ≤ ∑ x ∈ s.filter (fun x ↦ P (f x)), f x :=
        Finset.sum_le_sum fun x hx ↦ hP _ (Finset.mem_filter.mp hx).2

/-- Claim `\label{claim:valueofxyz}` for any bipartite $2$-degenerate `jStar` with `#Tstar = 6`. -/
theorem claim_valueofxyz_of_isDegenerate_bipartite [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {W U Tstar : Finset V} (hdeg : (jStar G W U Tstar).IsDegenerate 2)
    (hTcard : #Tstar = 6) :
    (jStarX G W U Tstar + jStarY G W U Tstar + jStarZ G W U Tstar ≤ 8 ∧
        (jStarX G W U Tstar + jStarY G W U Tstar + jStarZ G W U Tstar = 8 →
          jStarY G W U Tstar = 0 ∧ jStarZ G W U Tstar = 0 ∧ jStarX G W U Tstar = 8)) ∧
      (jStarY G W U Tstar + jStarZ G W U Tstar ≤ 4 ∧
        (jStarY G W U Tstar + jStarZ G W U Tstar = 4 →
          jStarZ G W U Tstar = 0 ∧ jStarY G W U Tstar = 4)) ∧
      jStarZ G W U Tstar ≤ 2 := by
  let f : JStarVertex W U Tstar → ℕ := fun v ↦ (jStar G W U Tstar).degree v
  let X := (jStarLeft W U Tstar).filter fun v ↦ f v = 3
  let Y := (jStarLeft W U Tstar).filter fun v ↦ f v = 4
  let Z := (jStarLeft W U Tstar).filter fun v ↦ 5 ≤ f v
  have hXY : Disjoint X Y := Finset.disjoint_filter.mpr fun _ _ h3 h4 ↦ by omega
  have hXZ : Disjoint X Z := Finset.disjoint_filter.mpr fun _ _ h3 h5 ↦ by omega
  have hYZ : Disjoint Y Z := Finset.disjoint_filter.mpr fun _ _ h4 h5 ↦ by omega
  have hXYZ : Disjoint X (Y ∪ Z) := Finset.disjoint_union_right.mpr ⟨hXY, hXZ⟩
  have hsumX : 3 * #X ≤ ∑ x ∈ X, (jStar G W U Tstar).degree x :=
    card_mul_le_sum_filter (jStarLeft W U Tstar) f 3 (· = 3) (by omega)
  have hsumY : 4 * #Y ≤ ∑ x ∈ Y, (jStar G W U Tstar).degree x :=
    card_mul_le_sum_filter (jStarLeft W U Tstar) f 4 (· = 4) (by omega)
  have hsumZ : 5 * #Z ≤ ∑ x ∈ Z, (jStar G W U Tstar).degree x :=
    card_mul_le_sum_filter (jStarLeft W U Tstar) f 5 (5 ≤ ·) (by omega)
  have hQ1 := sum_degree_jStar_le_two_mul_add_eight hdeg hTcard (Q := X ∪ (Y ∪ Z))
    (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
  have hQ2 := sum_degree_jStar_le_two_mul_add_eight hdeg hTcard (Q := Y ∪ Z)
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hQ3 := sum_degree_jStar_le_two_mul_add_eight hdeg hTcard (Q := Z) (Finset.filter_subset _ _)
  rw [Finset.sum_union hXYZ, Finset.sum_union hYZ, Finset.card_union_of_disjoint hXYZ,
    Finset.card_union_of_disjoint hYZ] at hQ1
  rw [Finset.sum_union hYZ, Finset.card_union_of_disjoint hYZ] at hQ2
  rw [jStarX_def, jStarY_def, jStarZ_def]
  change (#X + #Y + #Z ≤ 8 ∧ (#X + #Y + #Z = 8 → #Y = 0 ∧ #Z = 0 ∧ #X = 8)) ∧
    (#Y + #Z ≤ 4 ∧ (#Y + #Z = 4 → #Z = 0 ∧ #Y = 4)) ∧ #Z ≤ 2
  refine ⟨⟨by omega, fun _ ↦ by omega⟩, ⟨by omega, fun _ ↦ by omega⟩, by omega⟩

/-- Repaired Claim `\label{claim:valueofxyz}` when `U = ∅`. -/
theorem claim_valueofxyz_of_U_empty [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W U Tstar : Finset V} (hG : G.IsSubgraphDegenerate 2) (hdisj : Disjoint W Tstar)
    (hU : U = ∅) (hTcard : #Tstar = 6) :
    (jStarX G W U Tstar + jStarY G W U Tstar + jStarZ G W U Tstar ≤ 8 ∧
        (jStarX G W U Tstar + jStarY G W U Tstar + jStarZ G W U Tstar = 8 →
          jStarY G W U Tstar = 0 ∧ jStarZ G W U Tstar = 0 ∧ jStarX G W U Tstar = 8)) ∧
      (jStarY G W U Tstar + jStarZ G W U Tstar ≤ 4 ∧
        (jStarY G W U Tstar + jStarZ G W U Tstar = 4 →
          jStarZ G W U Tstar = 0 ∧ jStarY G W U Tstar = 4)) ∧
      jStarZ G W U Tstar ≤ 2 :=
  claim_valueofxyz_of_isDegenerate_bipartite
    (jStar_isDegenerate_two_of_U_empty hG hdisj hU) hTcard

end RepairedClaims

/-! ### 4. Unconditional Weighted Bound `3x + 5y + 6z ≤ 30` -/

section UnconditionalBound
variable {V : Type*}

private lemma card_filter_adj_coe_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (Tstar : Finset V) (v : V) :
    #((Finset.univ : Finset (Tstar : Set V)).filter fun t ↦ G.Adj v t.1) =
      #(Tstar.filter (G.Adj v)) := by
  refine Finset.card_bij (fun t _ ↦ t.1)
    (fun t ht ↦ Finset.mem_filter.mpr ⟨t.2, (Finset.mem_filter.mp ht).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun x hx ↦
    ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩

/-- Unconditional weighted bound `3x + 5y + 6z ≤ 30` for every $2$-subgraph-degenerate graph
$G$, $6$-vertex finset `Tstar`, subset `U ⊆ Tstar`, and `W` disjoint from `Tstar`. -/
theorem three_mul_jStarX_add_five_mul_jStarY_add_six_mul_jStarZ_le_thirty
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W U Tstar : Finset V} (hG : G.IsSubgraphDegenerate 2) (hdisj : Disjoint W Tstar)
    (hUT : U ⊆ Tstar) (hTcard : #Tstar = 6) :
    3 * jStarX G W U Tstar + 5 * jStarY G W U Tstar + 6 * jStarZ G W U Tstar ≤ 30 := by
  classical
  let d : V → ℕ := fun v ↦ #(Tstar.filter (G.Adj v))
  let eT : ℕ := #(G.induce (Tstar : Set V)).edgeFinset
  have heT_le : eT ≤ 9 := by
    have := card_edgeFinset_induce_le_two_mul_sub_three hG Tstar (by omega); omega
  have hdeg_induce : ∀ u : (Tstar : Set V), (G.induce (Tstar : Set V)).degree u = d u.1 := by
    intro u; change (G.induce (Tstar : Set V)).degree u = #(Tstar.filter (G.Adj u.1))
    rw [← card_neighborFinset_eq_degree, ← card_filter_adj_coe_eq Tstar u.1]; congr 1; ext t; simp
  have hsum_Tstar : ∑ u ∈ Tstar, d u = 2 * eT := by
    rw [← Finset.sum_coe_sort Tstar d]
    simpa [hdeg_induce, eT] using (G.induce (Tstar : Set V)).sum_degrees_eq_twice_card_edges
  let U₂ := U.filter fun u ↦ d u = 2
  let U₃ := U.filter fun u ↦ d u = 3
  let U₄ := U.filter fun u ↦ 4 ≤ d u
  have hU23 : Disjoint U₂ U₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by omega
  have hU24 : Disjoint U₂ U₄ := Finset.disjoint_filter.mpr fun _ _ h2 h4 ↦ by omega
  have hU34 : Disjoint U₃ U₄ := Finset.disjoint_filter.mpr fun _ _ h3 h4 ↦ by omega
  have hU_sum : 2 * #U₂ + 3 * #U₃ + 4 * #U₄ ≤ 2 * eT := by
    have h2 := card_mul_le_sum_filter U d 2 (· = 2) (by omega)
    have h3 := card_mul_le_sum_filter U d 3 (· = 3) (by omega)
    have h4 := card_mul_le_sum_filter U d 4 (4 ≤ ·) (by omega)
    have hle : ∑ u ∈ U₂ ∪ (U₃ ∪ U₄), d u ≤ ∑ u ∈ Tstar, d u := Finset.sum_le_sum_of_subset <|
      (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans hUT
    rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hU23, hU24⟩),
      Finset.sum_union hU34, hsum_Tstar] at hle
    change 2 * #U₂ ≤ ∑ u ∈ U₂, d u at h2
    change 3 * #U₃ ≤ ∑ u ∈ U₃, d u at h3
    change 4 * #U₄ ≤ ∑ u ∈ U₄, d u at h4
    omega
  let W₃ := W.filter fun w ↦ d w = 3
  let W₄ := W.filter fun w ↦ d w = 4
  let W₅ := W.filter fun w ↦ 5 ≤ d w
  have hW34 : Disjoint W₃ W₄ := Finset.disjoint_filter.mpr fun _ _ h3 h4 ↦ by omega
  have hW35 : Disjoint W₃ W₅ := Finset.disjoint_filter.mpr fun _ _ h3 h5 ↦ by omega
  have hW45 : Disjoint W₄ W₅ := Finset.disjoint_filter.mpr fun _ _ h4 h5 ↦ by omega
  have hW345 : Disjoint W₃ (W₄ ∪ W₅) := Finset.disjoint_union_right.mpr ⟨hW34, hW35⟩
  let Wplus : Finset V := W₃ ∪ (W₄ ∪ W₅)
  have hWplus_disj : Disjoint Wplus Tstar := hdisj.mono_left <|
    Finset.union_subset (Finset.filter_subset _ _)
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hWplus_card : #Wplus = #W₃ + #W₄ + #W₅ := by
    rw [Finset.card_union_of_disjoint hW345, Finset.card_union_of_disjoint hW45]; omega
  have hWplus_sum : 3 * #W₃ + 4 * #W₄ + 5 * #W₅ ≤ ∑ w ∈ Wplus, d w := by
    have h3 := card_mul_le_sum_filter W d 3 (· = 3) (by omega)
    have h4 := card_mul_le_sum_filter W d 4 (· = 4) (by omega)
    have h5 := card_mul_le_sum_filter W d 5 (5 ≤ ·) (by omega)
    change 3 * #W₃ ≤ ∑ w ∈ W₃, d w at h3
    change 4 * #W₄ ≤ ∑ w ∈ W₄, d w at h4
    change 5 * #W₅ ≤ ∑ w ∈ W₅, d w at h5
    rw [Finset.sum_union hW345, Finset.sum_union hW45]; omega
  let S : Finset V := Wplus ∪ Tstar
  have hScard : #S = #Wplus + 6 := by rw [Finset.card_union_of_disjoint hWplus_disj, hTcard]
  have hSedge : #(G.induce (S : Set V)).edgeFinset ≤ 2 * #Wplus + 9 := by
    have := card_edgeFinset_induce_le_two_mul_sub_three hG S (by omega); omega
  let Eall := (G.induce (S : Set V)).edgeFinset
  let ET := Eall.filter fun e ↦ ∀ x ∈ e, x.1 ∈ Tstar
  let EC := Eall.filter fun e ↦ ∃ x ∈ e, x.1 ∈ Wplus
  have hET_EC : Disjoint ET EC := Finset.disjoint_filter.mpr fun _ _ hT ⟨x, hx, hxW⟩ ↦
    Finset.disjoint_left.mp hWplus_disj hxW (hT x hx)
  have hET_ge : eT ≤ #ET := by
    let inc : ↥(Tstar : Set V) → ↥(S : Set V) := fun t ↦ ⟨t.1, Finset.mem_union_right Wplus t.2⟩
    refine Finset.card_le_card_of_injOn (Sym2.map inc) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ Sym2.map.injective (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)) h)
    induction e with | h a b =>
      exact Finset.mem_filter.mpr ⟨by simpa [Eall, inc] using he, fun x hx ↦
        (Sym2.mem_iff.mp hx).elim (fun h ↦ h ▸ a.2) fun h ↦ h ▸ b.2⟩
  have hEC_ge : ∑ w ∈ Wplus, d w ≤ #EC := by
    let P : Finset (Σ _ : (Wplus : Set V), (Tstar : Set V)) :=
      (Finset.univ : Finset (Wplus : Set V)).sigma fun w ↦
        (Finset.univ : Finset (Tstar : Set V)).filter fun t ↦ G.Adj w.1 t.1
    have hPcard : #P = ∑ w ∈ Wplus, d w := by
      rw [Finset.card_sigma, ← Finset.sum_coe_sort Wplus d]
      exact Finset.sum_congr rfl fun w _ ↦ card_filter_adj_coe_eq Tstar w.1
    rw [← hPcard]
    refine Finset.card_le_card_of_injOn
      (fun p ↦ s((⟨p.1.1, Finset.mem_union_left Tstar p.1.2⟩ : ↥(S : Set V)),
        (⟨p.2.1, Finset.mem_union_right Wplus p.2.2⟩ : ↥(S : Set V))))
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨by simpa [Eall] using (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2,
          ⟨⟨p.1.1, Finset.mem_union_left Tstar p.1.2⟩, Sym2.mem_mk_left _ _, p.1.2⟩⟩)
      fun p _ q _ heq ↦ (Sym2.eq_iff.mp heq).elim
        (fun ⟨h1, h2⟩ ↦ Sigma.ext (Subtype.ext (Subtype.mk.inj h1))
          (heq_of_eq (Subtype.ext (Subtype.mk.inj h2))))
        fun ⟨h1, _⟩ ↦ (Finset.disjoint_left.mp hWplus_disj p.1.2 (Subtype.mk.inj h1 ▸ q.2.2)).elim
  have hET_EC_le : #ET + #EC ≤ #(G.induce (S : Set V)).edgeFinset := by
    rw [← Finset.card_union_of_disjoint hET_EC]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hX : jStarX G W U Tstar = #U₂ + #W₃ := by
    simpa [jStarX_def, U₂, W₃, d] using
      card_filter_jStarLeft_degree (G := G) (W := W) hUT (fun k ↦ k = 3)
  have hY : jStarY G W U Tstar = #U₃ + #W₄ := by
    simpa [jStarY_def, U₃, W₄, d] using
      card_filter_jStarLeft_degree (G := G) (W := W) hUT (fun k ↦ k = 4)
  have hZ : jStarZ G W U Tstar = #U₄ + #W₅ := by
    simpa [jStarZ_def, U₄, W₅, d, Nat.succ_le_succ_iff] using
      card_filter_jStarLeft_degree (G := G) (W := W) hUT (fun k ↦ 5 ≤ k)
  omega

end UnconditionalBound

end Papers.arxiv_2311_02914
