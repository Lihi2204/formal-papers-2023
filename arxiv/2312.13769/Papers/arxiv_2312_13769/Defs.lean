module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Turau, "Counting Problems in Trees,
   with Applications to Fixed Points of Cellular Automata", arXiv:2312.13769,
   https://arxiv.org/abs/2312.13769. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Tree Cellular Automata Counting Problems

Core definitions and basic API for the formalization of Volker Turau,
*Counting Problems in Trees, with Applications to Fixed Points of Cellular Automata*
(`arXiv:2312.13769`).

## Main definitions

* `Papers.arxiv_2312_13769.Rule`: the minority (`minority`) and majority (`majority`) rules.
* `Papers.arxiv_2312_13769.step`: one synchronous round of a minority or majority graph
  cellular automaton on `SimpleGraph V`.
* `Papers.arxiv_2312_13769.IsFixedPoint`, `Papers.arxiv_2312_13769.fixedPoints`:
  fixed points $\mathcal{F}_{\mathcal{M}}(G)$.
* `Papers.arxiv_2312_13769.IsTwoCycle`, `Papers.arxiv_2312_13769.IsPureTwoCycle`,
  `Papers.arxiv_2312_13769.pureTwoCycles`: 2-cycles and pure 2-cycles
  $\mathcal{P}_{\mathcal{M}}(G)$.
* `Papers.arxiv_2312_13769.edgeDeg`, `Papers.arxiv_2312_13769.IsFLegal`,
  `Papers.arxiv_2312_13769.eFix`, `Papers.arxiv_2312_13769.eFixAt`:
  $\mathcal{F}$-legal edge subsets $E_{fix}(T)$ and $E_{fix}(T, v)$.
* `Papers.arxiv_2312_13769.IsPLegal`, `Papers.arxiv_2312_13769.ePure`:
  $\mathcal{P}$-legal edge subsets $E_{pure}(T)$.
* `Papers.arxiv_2312_13769.highDegEdges`: edge sets $E^i(T)$ with both endpoints of degree
  at least $i$.
* `Papers.arxiv_2312_13769.constituentVerts`, `Papers.arxiv_2312_13769.constituent`:
  constituent subtrees $T_1, T_2$ of a tree $T$ for an edge $e = (v_1, v_2)$.
* `Papers.arxiv_2312_13769.leafPruned`: the tree $T_L$ (or $T_R$) obtained by removing all leaves.
* `Papers.arxiv_2312_13769.genStarGraph`, `Papers.arxiv_2312_13769.treeNDH`,
  `Papers.arxiv_2312_13769.combTree`: explicit extremal tree families.
* `Papers.arxiv_2312_13769.minHighDeg`: $\delta_T = \min \{ \deg(v) \mid \deg(v) > 2 \}$.
* `Papers.arxiv_2312_13769.StarLikeMaximizerConjecture`,
  `Papers.arxiv_2312_13769.TauFibonacciConjecture`: the two open conjectures stated in the paper.
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

/-! ### Cellular Automaton Update Rules, Fixed Points, and Pure 2-Cycles -/

/-- The local update rule of a two-color synchronous graph cellular automaton:
either the minority rule $\mathcal{MIN}$ or the majority rule $\mathcal{MAJ}$. -/
inductive Rule : Type where
  /-- Each node adopts the minority color among its neighbors (ties keep current color). -/
  | minority : Rule
  /-- Each node adopts the majority color among its neighbors (ties keep current color). -/
  | majority : Rule
  deriving DecidableEq, Repr

/-- The set of neighbors of `v` in `G` having color `b` under coloring `c`. -/
def colorNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (v : V) (b : Bool) : Finset V :=
  (G.neighborFinset v).filter (fun w ↦ c w = b)

/-- One synchronous step of the minority rule $\mathcal{MIN}$ (`main.tex:326-329`):
node `v` keeps `c v` if at most as many neighbors share color `c v` as have `!c v`,
and flips to `!c v` otherwise. -/
def minorityStep {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (v : V) : Bool :=
  if (colorNeighbors G c v (c v)).card ≤ (colorNeighbors G c v (!c v)).card then
    c v
  else
    !c v

/-- One synchronous step of the majority rule $\mathcal{MAJ}$ (`main.tex:330-331`):
node `v` keeps `c v` if at least as many neighbors share color `c v` as have `!c v`,
and flips to `!c v` otherwise. -/
def majorityStep {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Bool) (v : V) : Bool :=
  if (colorNeighbors G c v (!c v)).card ≤ (colorNeighbors G c v (c v)).card then
    c v
  else
    !c v

/-- One synchronous transition step $\mathcal{M}(c)$ for rule `r`. -/
def step {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Rule) (c : V → Bool) : V → Bool :=
  match r with
  | .minority => minorityStep G c
  | .majority => majorityStep G c

/-- A coloring `c` is a fixed point of rule `r` on `G` if $\mathcal{M}(c) = c$. -/
def IsFixedPoint {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Rule) (c : V → Bool) : Prop :=
  step G r c = c

instance instDecidablePredIsFixedPoint {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Rule) :
    DecidablePred (IsFixedPoint G r) :=
  fun c ↦ inferInstanceAs (Decidable (step G r c = c))

/-- The finite set $\mathcal{F}_{\mathcal{M}}(G)$ of all fixed-point colorings of `G`. -/
def fixedPoints {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : Rule) : Finset (V → Bool) :=
  Finset.univ.filter (IsFixedPoint G r)

/-- A coloring `c` is a 2-cycle of rule `r` on `G` if $\mathcal{M}(c) \neq c$ and
$\mathcal{M}(\mathcal{M}(c)) = c$. -/
def IsTwoCycle {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Rule) (c : V → Bool) : Prop :=
  step G r c ≠ c ∧ step G r (step G r c) = c

/-- A coloring `c` is a pure 2-cycle of rule `r` on `G` if it is a 2-cycle and every
node changes its color in one round (`main.tex:356-360`). -/
def IsPureTwoCycle {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Rule) (c : V → Bool) : Prop :=
  IsTwoCycle G r c ∧ ∀ v : V, step G r c v ≠ c v

instance instDecidablePredIsTwoCycle {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Rule) :
    DecidablePred (IsTwoCycle G r) :=
  fun c ↦ inferInstanceAs (Decidable (step G r c ≠ c ∧ step G r (step G r c) = c))

instance instDecidablePredIsPureTwoCycle {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : Rule) :
    DecidablePred (IsPureTwoCycle G r) :=
  fun c ↦ inferInstanceAs (Decidable (IsTwoCycle G r c ∧ ∀ v : V, step G r c v ≠ c v))

/-- The finite set $\mathcal{P}_{\mathcal{M}}(G)$ of all pure 2-cycle colorings of `G`. -/
def pureTwoCycles {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : Rule) : Finset (V → Bool) :=
  Finset.univ.filter (IsPureTwoCycle G r)

/-! ### Edge-Subset Characterizations $E_{fix}(G)$ and $E_{pure}(G)$ -/

/-- For an edge subset `F : Finset (Sym2 V)` and vertex `v`, `edgeDeg F v` is the number
of edges in `F` incident to `v`, denoted $\deg_F(v)$ in `main.tex:294`. -/
def edgeDeg {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) (v : V) : ℕ :=
  (F.filter (v ∈ ·)).card

/-- An edge subset `F` is $\mathcal{F}$-legal for `G` if $F \subseteq E(G)$ and
$2 \deg_F(v) \le \deg_G(v)$ for every vertex `v` (`main.tex:397-400`). -/
def IsFLegal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ v : V, 2 * edgeDeg F v ≤ G.degree v

instance instDecidablePredIsFLegal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsFLegal G) :=
  fun F ↦ inferInstanceAs (Decidable (F ⊆ G.edgeFinset ∧ ∀ v : V, 2 * edgeDeg F v ≤ G.degree v))

/-- The set $E_{fix}(G)$ of all $\mathcal{F}$-legal edge subsets of `G`. -/
def eFix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter (fun F ↦ ∀ v : V, 2 * edgeDeg F v ≤ G.degree v)

/-- The set $E_{fix}(G, v) = \{ F \in E_{fix}(G) \mid 2(\deg_F(v) + 1) \le \deg_G(v) \}$
(`main.tex:437`). -/
def eFixAt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : Finset (Finset (Sym2 V)) :=
  (eFix G).filter (fun F ↦ 2 * (edgeDeg F v + 1) ≤ G.degree v)

/-- An edge subset `F` is $\mathcal{P}$-legal for `G` if $F \subseteq E(G)$ and
$2 \deg_F(v) < \deg_G(v)$ for every vertex `v` (`main.tex:403-406`). -/
def IsPLegal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F : Finset (Sym2 V)) : Prop :=
  F ⊆ G.edgeFinset ∧ ∀ v : V, 2 * edgeDeg F v < G.degree v

instance instDecidablePredIsPLegal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsPLegal G) :=
  fun F ↦ inferInstanceAs (Decidable (F ⊆ G.edgeFinset ∧ ∀ v : V, 2 * edgeDeg F v < G.degree v))

/-- The set $E_{pure}(G)$ of all $\mathcal{P}$-legal edge subsets of `G`. -/
def ePure {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter (fun F ↦ ∀ v : V, 2 * edgeDeg F v < G.degree v)

/-- The set $E^i(G)$ of edges of `G` whose endpoints both have degree at least `i`
(`main.tex:295-296`). -/
def highDegEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : ℕ) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, i ≤ G.degree v)

/-! ### Tree Substructures: Leaves, Inner Nodes, Constituents, and Pruned Trees -/

/-- A vertex `v` is a leaf of `G` if $\deg_G(v) = 1$. -/
def IsLeaf {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 1

/-- A vertex `v` is an inner node of `G` if $\deg_G(v) \ge 2$. -/
def IsInner {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  2 ≤ G.degree v

instance instDecidablePredIsLeaf {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidablePred (IsLeaf G) :=
  fun v ↦ inferInstanceAs (Decidable (G.degree v = 1))

instance instDecidablePredIsInner {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidablePred (IsInner G) :=
  fun v ↦ inferInstanceAs (Decidable (2 ≤ G.degree v))

/-- The Finset of all leaves of `G`. -/
def leaves {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (IsLeaf G)

/-- The Finset of all inner nodes (degree $\ge 2$) of `G`. -/
def innerNodes {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (IsInner G)

/-- The set of vertices of the constituent $T_1$ of `G` for an edge `(u, v)`:
all vertices reachable from `u` in $G \setminus \{s(u, v)\}$, together with `v`
(`main.tex:298-300`). -/
def constituentVerts {V : Type*} (G : SimpleGraph V) (u v : V) : Set V :=
  {x : V | (G.deleteEdges {s(u, v)}).Reachable u x ∨ x = v}

/-- The constituent subtree $T_1$ of `G` for an edge `(u, v)` (`main.tex:298-300`). -/
def constituent {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph (constituentVerts G u v) :=
  G.induce (constituentVerts G u v)

instance instDecidableRelConstituentAdj {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : DecidableRel (constituent G u v).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.val y.val))

/-- The vertex type of $T_L$ (or $T_R$), obtained from `G` by removing all leaves
(`main.tex:500`, `main.tex:839`). -/
abbrev LeafPrunedVert {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ :=
  {v : V // IsInner G v}

/-- The induced graph $T_L$ (equivalently $T_R$) on the inner nodes of `G`. -/
def leafPruned {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (LeafPrunedVert G) :=
  G.induce {v : V | IsInner G v}

instance instDecidableRelLeafPrunedAdj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (leafPruned G).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.val v.val))

/-- The number `r` of inner nodes of $T_L$ (`main.tex:841`, used in Lemma `lem:lower1`
and Theorem `theo:2`). -/
@[expose]
def innerCountOfLeafPruned {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (innerNodes (leafPruned G)).card

/-- The smallest degree among vertices of `G` with degree strictly greater than `2`,
denoted $\delta_T$ in `main.tex:1299-1301` (defaults to `0` when $\Delta(G) \le 2$). -/
@[expose]
def minHighDeg {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  let s := (Finset.univ.filter (fun v : V ↦ 2 < G.degree v)).image (fun v ↦ G.degree v)
  s.min.getD 0

/-! ### Explicit Extremal Tree Families -/

/-- The `l`-generalized star graph with center degree `d` and `l * d + 1` vertices
(`main.tex:291-293`): vertex `0` is the center, and for each arm `a ∈ Fin d` the vertices
`1 + a * l, ..., 1 + a * l + (l - 1)` form a path of length `l` attached to `0`.
For `l = 1`, this is the star graph $K_{1, d}$. -/
@[expose]
def genStarGraph (l d : ℕ) : SimpleGraph (Fin (l * d + 1)) where
  Adj u v :=
    (u.val = 0 ∧ 0 < l ∧ ∃ a < d, v.val = 1 + a * l) ∨
    (v.val = 0 ∧ 0 < l ∧ ∃ a < d, u.val = 1 + a * l) ∨
    (0 < l ∧ ∃ a < d, ∃ j < l - 1,
      (u.val = 1 + a * l + j ∧ v.val = 1 + a * l + j + 1) ∨
      (v.val = 1 + a * l + j ∧ u.val = 1 + a * l + j + 1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | ⟨hl, a, ha, j, hj, h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hl, a, ha, j, hj, Or.inr h⟩)
    · exact Or.inr (Or.inr ⟨hl, a, ha, j, hj, Or.inl h⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h0, _, _, _, h1⟩ | ⟨h0, _, _, _, h1⟩ | ⟨_, _, _, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      omega⟩

instance instDecidableRelGenStarGraphAdj (l d : ℕ) : DecidableRel (genStarGraph l d).Adj :=
  fun u v ↦ by
    change Decidable ((u.val = 0 ∧ 0 < l ∧ ∃ a < d, v.val = 1 + a * l) ∨
      (v.val = 0 ∧ 0 < l ∧ ∃ a < d, u.val = 1 + a * l) ∨
      (0 < l ∧ ∃ a < d, ∃ j < l - 1,
        (u.val = 1 + a * l + j ∧ v.val = 1 + a * l + j + 1) ∨
        (v.val = 1 + a * l + j ∧ u.val = 1 + a * l + j + 1)))
    infer_instance

/-- The tree $T_{n, D, h}$ (`main.tex:856-861`) on `Fin n`: a path $0 - 1 - \dots - D$
with a second path $D + 1 - \dots - (n - 1)$ attached at vertex `h`. -/
@[expose]
def treeNDH (n D h : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val + 1 = v.val ∧ v.val ≤ D) ∨
    (v.val + 1 = u.val ∧ u.val ≤ D) ∨
    (u.val = h ∧ v.val = D + 1 ∧ h ≤ D) ∨
    (v.val = h ∧ u.val = D + 1 ∧ h ≤ D) ∨
    (D + 1 ≤ u.val ∧ u.val + 1 = v.val) ∨
    (D + 1 ≤ v.val ∧ v.val + 1 = u.val)
  symm := ⟨fun _ _ h' ↦ by
    rcases h' with h' | h' | h' | h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))⟩
  loopless := ⟨fun u h' ↦ by
    rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      omega⟩

instance instDecidableRelTreeNDHAdj (n D h : ℕ) : DecidableRel (treeNDH n D h).Adj :=
  fun u v ↦ by
    change Decidable ((u.val + 1 = v.val ∧ v.val ≤ D) ∨
      (v.val + 1 = u.val ∧ u.val ≤ D) ∨
      (u.val = h ∧ v.val = D + 1 ∧ h ≤ D) ∨
      (v.val = h ∧ u.val = D + 1 ∧ h ≤ D) ∨
      (D + 1 ≤ u.val ∧ u.val + 1 = v.val) ∨
      (D + 1 ≤ v.val ∧ v.val + 1 = u.val))
    infer_instance

/-- The comb-like tree on `Fin n` with backbone path $0 - 1 - \dots - D$ and
$n - D - 1$ leaves attached to the internal backbone vertices $1, \dots, n - D - 1$
(`main.tex:1097-1101`, `main.tex:1263-1265`). When `n` is even and `D = n / 2`, this is
the graph $H_n$ of Figure `fig:kamm`. -/
@[expose]
def combTree (n D : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val + 1 = v.val ∧ v.val ≤ D) ∨
    (v.val + 1 = u.val ∧ u.val ≤ D) ∨
    (D + 1 ≤ v.val ∧ u.val = v.val - D ∧ u.val < D) ∨
    (D + 1 ≤ u.val ∧ v.val = u.val - D ∧ v.val < D)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega⟩

instance instDecidableRelCombTreeAdj (n D : ℕ) : DecidableRel (combTree n D).Adj :=
  fun u v ↦ by
    change Decidable ((u.val + 1 = v.val ∧ v.val ≤ D) ∨
      (v.val + 1 = u.val ∧ u.val ≤ D) ∨
      (D + 1 ≤ v.val ∧ u.val = v.val - D ∧ u.val < D) ∨
      (D + 1 ≤ u.val ∧ v.val = u.val - D ∧ v.val < D))
    infer_instance

/-! ### Open Conjectures from `arXiv:2312.13769` -/

/-- A finite graph is *star-like* if at most one node has degree greater than `2`
(`main.tex:929-930`). -/
def IsStarLike {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (Finset.univ.filter (fun v : V ↦ 2 < G.degree v)).card ≤ 1

/-- Conjecture 1 (`main.tex:933-937`): Except for a finite number of pairs `(n, D)`,
for every combination of `n` and `D` admitting a tree on `n` vertices of diameter `D`,
there exists a star-like tree maximizing the number of fixed points among all trees
with `n` nodes and diameter `D`. -/
def StarLikeMaximizerConjecture : Prop :=
  Set.Finite {p : ℕ × ℕ |
    (∃ T : SimpleGraph (Fin p.1), T.IsTree ∧ T.diam = p.2) ∧
    ¬∃ T : SimpleGraph (Fin p.1), ∃ _ : DecidableRel T.Adj,
      T.IsTree ∧ T.diam = p.2 ∧ IsStarLike T ∧
      ∀ (U : SimpleGraph (Fin p.1)) [DecidableRel U.Adj],
        U.IsTree → U.diam = p.2 → (eFix U).card ≤ (eFix T).card}

/-- The maximum value $\tau_{n, \Delta}$ of $|E_{fix}(T)|$ over all trees $T$ on `Fin n`
with maximum degree $\Delta$ (`main.tex:1059-1060`). -/
noncomputable def tauMax (n Δ : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (T : SimpleGraph (Fin n)), ∃ (_ : DecidableRel T.Adj),
    T.IsTree ∧ T.maxDegree = Δ ∧ (eFix T).card = k}

/-- Conjecture 2 (`main.tex:1065-1068`): $\tau_{n, \Delta} = \tau_{n - 1, \Delta} +
\tau_{n - 2, \Delta}$ for all $n, \Delta$ with $2 \Delta < n - 1$ (and $\Delta \ge 2$). -/
def TauFibonacciConjecture : Prop :=
  ∀ n Δ : ℕ, 2 ≤ Δ → 2 * Δ + 1 < n →
    tauMax n Δ = tauMax (n - 1) Δ + tauMax (n - 2) Δ

/-! ### Basic Semantic API Lemmas -/

/-- Membership in `colorNeighbors`. -/
theorem mem_colorNeighbors {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {c : V → Bool} {v w : V} {b : Bool} :
    w ∈ colorNeighbors G c v b ↔ G.Adj v w ∧ c w = b := by
  simp [colorNeighbors]

/-- Minority rule fixes vertex `v` iff at most as many neighbors match `c v` as differ. -/
theorem step_minority_eq_self_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → Bool} {v : V} :
    step G .minority c v = c v ↔
      (colorNeighbors G c v (c v)).card ≤ (colorNeighbors G c v (!c v)).card := by
  simp only [step, minorityStep]
  split_ifs with h
  · exact iff_of_true rfl h
  · constructor
    · intro heq; cases hcv : c v <;> simp_all
    · intro hle; exact False.elim (h hle)

/-- Majority rule fixes vertex `v` iff at least as many neighbors match `c v` as differ. -/
theorem step_majority_eq_self_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : V → Bool} {v : V} :
    step G .majority c v = c v ↔
      (colorNeighbors G c v (!c v)).card ≤ (colorNeighbors G c v (c v)).card := by
  simp only [step, majorityStep]
  split_ifs with h
  · exact iff_of_true rfl h
  · constructor
    · intro heq; cases hcv : c v <;> simp_all
    · intro hle; exact False.elim (h hle)

/-- Characterization of `IsFixedPoint`. -/
theorem isFixedPoint_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : Rule} {c : V → Bool} :
    IsFixedPoint G r c ↔ ∀ v : V, step G r c v = c v := by
  simp [IsFixedPoint, funext_iff]

/-- Characterization of `IsFLegal`. -/
theorem isFLegal_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : Finset (Sym2 V)} :
    IsFLegal G F ↔ F ⊆ G.edgeFinset ∧ ∀ v : V, 2 * edgeDeg F v ≤ G.degree v := Iff.rfl

/-- Characterization of `IsPLegal`. -/
theorem isPLegal_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : Finset (Sym2 V)} :
    IsPLegal G F ↔ F ⊆ G.edgeFinset ∧ ∀ v : V, 2 * edgeDeg F v < G.degree v := Iff.rfl

/-- Semantic formula for `edgeDeg`. -/
theorem edgeDeg_eq_card_filter {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) (v : V) :
    edgeDeg F v = (F.filter (v ∈ ·)).card := by rfl

/-- `edgeDeg` of the empty edge set is `0`. -/
@[simp]
theorem edgeDeg_empty {V : Type*} [DecidableEq V] (v : V) :
    edgeDeg (∅ : Finset (Sym2 V)) v = 0 := by
  simp [edgeDeg]

/-- `edgeDeg` is monotone in the edge set. -/
theorem edgeDeg_mono {V : Type*} [DecidableEq V] {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) (v : V) :
    edgeDeg F₁ v ≤ edgeDeg F₂ v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- `edgeDeg` is additive on disjoint edge sets. -/
theorem edgeDeg_union_of_disjoint {V : Type*} [DecidableEq V] {F₁ F₂ : Finset (Sym2 V)}
    (h : Disjoint F₁ F₂) (v : V) :
    edgeDeg (F₁ ∪ F₂) v = edgeDeg F₁ v + edgeDeg F₂ v := by
  unfold edgeDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- `edgeDeg` after inserting a new edge `e ∉ F`. -/
theorem edgeDeg_insert_of_notMem {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∉ F) (v : V) :
    edgeDeg (insert e F) v = edgeDeg F v + if v ∈ e then 1 else 0 := by
  unfold edgeDeg
  rw [Finset.filter_insert]
  split_ifs with hv
  · rw [Finset.card_insert_of_notMem (fun hm ↦ he (Finset.mem_filter.mp hm).1)]
  · rfl

/-- `edgeDeg` after erasing an incident edge `e ∈ F`. -/
theorem edgeDeg_erase_add_one {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∈ F) {v : V} (hv : v ∈ e) :
    edgeDeg (F.erase e) v + 1 = edgeDeg F v := by
  unfold edgeDeg
  rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he, hv⟩)]
  have hpos : 1 ≤ (F.filter (v ∈ ·)).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
  omega

/-- `edgeDeg` is zero iff no edge in `F` is incident to `v`. -/
theorem edgeDeg_eq_zero_iff {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)} {v : V} :
    edgeDeg F v = 0 ↔ ∀ e ∈ F, v ∉ e := by
  simp [edgeDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- If `e ∈ F` is incident to `v`, then `1 ≤ edgeDeg F v`. -/
theorem one_le_edgeDeg_of_mem {V : Type*} [DecidableEq V] {F : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∈ F) {v : V} (hv : v ∈ e) :
    1 ≤ edgeDeg F v :=
  Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩

/-- Membership in `highDegEdges`. -/
theorem mem_highDegEdges_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {i : ℕ} {e : Sym2 V} :
    e ∈ highDegEdges G i ↔ e ∈ G.edgeFinset ∧ ∀ v ∈ e, i ≤ G.degree v := by
  simp [highDegEdges]

/-- Characterization of `IsLeaf`. -/
theorem isLeaf_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    IsLeaf G v ↔ G.degree v = 1 := Iff.rfl

/-- Characterization of `IsInner`. -/
theorem isInner_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    IsInner G v ↔ 2 ≤ G.degree v := Iff.rfl

/-- Membership in `leaves`. -/
theorem mem_leaves_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} :
    v ∈ leaves G ↔ G.degree v = 1 := by
  simp [leaves, IsLeaf]

/-- Membership in `innerNodes`. -/
theorem mem_innerNodes_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} : v ∈ innerNodes G ↔ 2 ≤ G.degree v := by
  simp [innerNodes, IsInner]

/-- Membership in `constituentVerts`. -/
theorem mem_constituentVerts_iff {V : Type*} {G : SimpleGraph V} {u v x : V} :
    x ∈ constituentVerts G u v ↔ (G.deleteEdges {s(u, v)}).Reachable u x ∨ x = v := Iff.rfl

/-- The primary endpoint `u` belongs to `constituentVerts G u v`. -/
theorem left_mem_constituentVerts {V : Type*} (G : SimpleGraph V) (u v : V) :
    u ∈ constituentVerts G u v := Or.inl Reachable.rfl

/-- The secondary endpoint `v` belongs to `constituentVerts G u v`. -/
theorem right_mem_constituentVerts {V : Type*} (G : SimpleGraph V) (u v : V) :
    v ∈ constituentVerts G u v := Or.inr rfl

/-- Adjacency in `constituent G u v`. -/
theorem constituent_adj_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    {x y : constituentVerts G u v} :
    (constituent G u v).Adj x y ↔ G.Adj x.val y.val := Iff.rfl

/-- `constituent G u v` is acyclic whenever `G` is acyclic. -/
theorem isAcyclic_constituent {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic) (u v : V) :
    (constituent G u v).IsAcyclic :=
  h.induce _

/-- Degree equality in `constituent G u v` when all `G`-neighbors of `x` lie in the constituent. -/
theorem degree_constituent_of_neighborSet_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    {x : constituentVerts G u v} (hsub : G.neighborSet x.val ⊆ constituentVerts G u v)
    [Fintype (constituentVerts G u v)] :
    (constituent G u v).degree x = G.degree x.val := by
  classical
  convert SimpleGraph.degree_induce_of_neighborSet_subset hsub
  rfl

/-- Adjacency in `leafPruned G`. -/
theorem leafPruned_adj_iff {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : LeafPrunedVert G} :
    (leafPruned G).Adj x y ↔ G.Adj x.val y.val := Iff.rfl

/-- `leafPruned G` is acyclic whenever `G` is acyclic. -/
theorem isAcyclic_leafPruned {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsAcyclic) : (leafPruned G).IsAcyclic :=
  h.induce _

/-- `leafPruned G` equals `G.induce {v | IsInner G v}`. -/
theorem leafPruned_eq_induce {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    leafPruned G = G.induce {v : V | IsInner G v} := by rfl

/-- `constituent G u v` equals `G.induce (constituentVerts G u v)`. -/
theorem constituent_eq_induce {V : Type*} (G : SimpleGraph V) (u v : V) :
    constituent G u v = G.induce (constituentVerts G u v) := by rfl

/-- The neighbor finset of `v` splits into neighbors of color `b` and neighbors of color `!b`. -/
theorem card_colorNeighbors_add_not {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) (v : V) (b : Bool) :
    (colorNeighbors G c v b).card + (colorNeighbors G c v (!b)).card = G.degree v := by
  classical
  have hdisj : Disjoint (colorNeighbors G c v b) (colorNeighbors G c v (!b)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_colorNeighbors] at hw1 hw2
    have hEq : b = !b := hw1.2.symm.trans hw2.2
    cases b <;> simp at hEq
  have hunion : colorNeighbors G c v b ∪ colorNeighbors G c v (!b) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, mem_colorNeighbors, SimpleGraph.mem_neighborFinset]
    cases b <;> cases c w <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree]

/-- `step` under color inversion commutes with `!`. -/
theorem step_not {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : Rule) (c : V → Bool) (v : V) :
    step G r (fun x ↦ !c x) v = !step G r c v := by
  have hcn : ∀ b : Bool,
      colorNeighbors G (fun x ↦ !c x) v (!b) = colorNeighbors G c v b := by
    intro b
    ext w
    simp only [mem_colorNeighbors]
    cases b <;> cases c w <;> simp
  have h1 : colorNeighbors G (fun x ↦ !c x) v (!c v) = colorNeighbors G c v (c v) := hcn (c v)
  have h2 : colorNeighbors G (fun x ↦ !c x) v (!(!c v)) = colorNeighbors G c v (!c v) := by
    simpa [Bool.not_not] using hcn (!c v)
  cases r with
  | minority =>
    simp only [step, minorityStep, h1, h2]
    split_ifs <;> simp
  | majority =>
    simp only [step, majorityStep, h1, h2]
    split_ifs <;> simp

/-- A coloring on a nonempty graph is a pure 2-cycle iff every vertex flips color in one step. -/
theorem isPureTwoCycle_iff_forall_step_ne {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : Rule} {c : V → Bool} :
    IsPureTwoCycle G r c ↔ ∀ v : V, step G r c v ≠ c v := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    intro heq
    exact h v (congrFun heq v)
  · funext v
    have hstep : step G r c = fun x ↦ !c x := by
      funext x
      have hx := h x
      cases h1 : step G r c x <;> cases h2 : c x <;> simp_all
    rw [hstep, step_not, hstep]
    simp

/-- Membership characterization of `eFix`. -/
theorem mem_eFix_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : Finset (Sym2 V)} :
    F ∈ eFix G ↔ IsFLegal G F := by
  simp [eFix, IsFLegal]

/-- Membership characterization of `eFixAt`. -/
theorem mem_eFixAt_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} {F : Finset (Sym2 V)} :
    F ∈ eFixAt G v ↔ IsFLegal G F ∧ 2 * (edgeDeg F v + 1) ≤ G.degree v := by
  simp [eFixAt, mem_eFix_iff]

/-- Membership characterization of `ePure`. -/
theorem mem_ePure_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {F : Finset (Sym2 V)} :
    F ∈ ePure G ↔ IsPLegal G F := by
  simp [ePure, IsPLegal]

/-- Membership characterization of `fixedPoints`. -/
theorem mem_fixedPoints_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Rule} {c : V → Bool} :
    c ∈ fixedPoints G r ↔ IsFixedPoint G r c := by
  simp [fixedPoints]

/-- Membership characterization of `pureTwoCycles`. -/
theorem mem_pureTwoCycles_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Rule} {c : V → Bool} :
    c ∈ pureTwoCycles G r ↔ IsPureTwoCycle G r c := by
  simp [pureTwoCycles]

/-- The empty edge set is always $\mathcal{F}$-legal. -/
theorem empty_mem_eFix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (∅ : Finset (Sym2 V)) ∈ eFix G := by
  simp [mem_eFix_iff, IsFLegal, edgeDeg]

/-- Every graph has at least one $\mathcal{F}$-legal edge subset. -/
theorem card_eFix_pos {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : 0 < (eFix G).card :=
  Finset.card_pos.mpr ⟨∅, empty_mem_eFix G⟩

/-- Every $\mathcal{P}$-legal edge subset is $\mathcal{F}$-legal (`main.tex:1092`). -/
theorem ePure_subset_eFix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ePure G ⊆ eFix G := by
  intro F hF
  rw [mem_ePure_iff] at hF
  rw [mem_eFix_iff]
  exact ⟨hF.1, fun v ↦ le_of_lt (hF.2 v)⟩

/-- Every $\mathcal{F}$-legal subset is contained in $E^2(G)$ (`main.tex:400`). -/
theorem subset_highDegEdges_two_of_mem_eFix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Sym2 V)} (hF : F ∈ eFix G) :
    F ⊆ highDegEdges G 2 := by
  rw [mem_eFix_iff] at hF
  intro e he
  rw [highDegEdges, Finset.mem_filter]
  refine ⟨hF.1 he, fun v hv ↦ ?_⟩
  have h1 : 1 ≤ edgeDeg F v := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
  have h2 := hF.2 v
  omega

/-- Every $\mathcal{P}$-legal subset is contained in $E^3(G)$ (`main.tex:406-407`). -/
theorem subset_highDegEdges_three_of_mem_ePure {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Sym2 V)} (hF : F ∈ ePure G) :
    F ⊆ highDegEdges G 3 := by
  rw [mem_ePure_iff] at hF
  intro e he
  rw [highDegEdges, Finset.mem_filter]
  refine ⟨hF.1 he, fun v hv ↦ ?_⟩
  have h1 : 1 ≤ edgeDeg F v := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
  have h2 := hF.2 v
  omega

/-- $|E_{fix}(G)| \le 2^{|E^2(G)|}$ (`main.tex:401`). -/
theorem card_eFix_le_two_pow_highDegEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (eFix G).card ≤ 2 ^ (highDegEdges G 2).card := by
  calc (eFix G).card
      ≤ (highDegEdges G 2).powerset.card :=
        Finset.card_le_card fun F hF ↦
          Finset.mem_powerset.mpr (subset_highDegEdges_two_of_mem_eFix hF)
    _ = 2 ^ (highDegEdges G 2).card := Finset.card_powerset _

/-- $|E_{pure}(G)| \le 2^{|E^3(G)|}$ (`main.tex:408`). -/
theorem card_ePure_le_two_pow_highDegEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ePure G).card ≤ 2 ^ (highDegEdges G 3).card := by
  calc (ePure G).card
      ≤ (highDegEdges G 3).powerset.card :=
        Finset.card_le_card fun F hF ↦
          Finset.mem_powerset.mpr (subset_highDegEdges_three_of_mem_ePure hF)
    _ = 2 ^ (highDegEdges G 3).card := Finset.card_powerset _

/-- Monotonicity of `eFix` with respect to subgraphs on the same vertex set. -/
theorem eFix_mono {V : Type*} [Fintype V] [DecidableEq V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ ≤ G₂) :
    eFix G₁ ⊆ eFix G₂ := by
  intro F hF
  rw [mem_eFix_iff] at hF ⊢
  refine ⟨hF.1.trans (SimpleGraph.edgeFinset_subset_edgeFinset.mpr h), fun v ↦ ?_⟩
  exact (hF.2 v).trans (SimpleGraph.degree_le_of_le h)

/-- `edgeDeg` is invariant under pushing forward along an injective map on vertices. -/
theorem edgeDeg_map {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (F : Finset (Sym2 V)) (v : V) :
    edgeDeg (F.map f.sym2Map) (f v) = edgeDeg F v := by
  unfold edgeDeg
  rw [Finset.filter_map]
  simp only [Finset.card_map]
  congr 1
  ext e
  simp only [Finset.mem_filter, Function.comp_apply, Function.Embedding.sym2Map_apply]
  refine and_congr_right fun _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    change f v ∈ s(f a, f b) ↔ v ∈ s(a, b)
    simp [f.injective.eq_iff]

/-- `innerCountOfLeafPruned G` equals `(innerNodes (leafPruned G)).card`. -/
theorem innerCountOfLeafPruned_eq_card_innerNodes {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    innerCountOfLeafPruned G = (innerNodes (leafPruned G)).card := rfl

/-- When `G` has a vertex of degree `> 2`, `3 ≤ minHighDeg G` and `minHighDeg G` is a lower
bound for every vertex of degree `> 2`. -/
theorem minHighDeg_spec {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : 2 < G.maxDegree) :
    3 ≤ minHighDeg G ∧ ∀ v : V, 2 < G.degree v → minHighDeg G ≤ G.degree v := by
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : G.maxDegree = 0 := by simp [SimpleGraph.maxDegree]
    omega
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  let degSet : Finset ℕ :=
    (Finset.univ.filter (fun v : V ↦ 2 < G.degree v)).image (fun v ↦ G.degree v)
  have hne : degSet.Nonempty :=
    ⟨G.degree v₀, Finset.mem_image.mpr
      ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩⟩
  obtain ⟨δ, hδ_min⟩ := Finset.min_of_nonempty hne
  have hδ_eq : minHighDeg G = δ := by
    unfold minHighDeg; change degSet.min.getD 0 = δ; rw [hδ_min]; rfl
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rcases Finset.mem_image.mp (Finset.mem_of_min hδ_min) with ⟨u, hu, rfl⟩
    have := (Finset.mem_filter.mp hu).2; omega
  · rw [hδ_eq]
    exact Finset.min_le_of_eq
      (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩) hδ_min

private lemma map_subset_edgeFinset_of_map_rel {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V ↪ W) (hf : ∀ {a b : V}, G.Adj a b → H.Adj (f a) (f b))
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    F.map f.sym2Map ⊆ H.edgeFinset := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
  have hy' := SimpleGraph.mem_edgeFinset.mp (hF hy)
  rw [SimpleGraph.mem_edgeFinset]
  induction y using Sym2.ind with
  | _ a b => exact hf hy'

private lemma map_sym2Map_inv {V W : Type*}
    (e : V ≃ W) (F' : Finset (Sym2 W)) :
    (F'.map e.symm.toEmbedding.sym2Map).map e.toEmbedding.sym2Map = F' := by
  ext x
  simp only [Finset.mem_map, Function.Embedding.sym2Map_apply]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have hfg : Sym2.map e.toEmbedding (Sym2.map e.symm.toEmbedding z) = z := by
      induction z using Sym2.ind with
      | _ a b => change s(e (e.symm a), e (e.symm b)) = s(a, b); simp
    rwa [hfg]
  · intro hx
    refine ⟨Sym2.map e.symm.toEmbedding x, ⟨x, hx, rfl⟩, ?_⟩
    induction x using Sym2.ind with
    | _ a b => change s(e (e.symm a), e (e.symm b)) = s(a, b); simp

/-- Graph isomorphism preserves `eFix` cardinality. -/
theorem Iso.card_eFix_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : (eFix G).card = (eFix H).card := by
  let f : V ↪ W := e.toEquiv.toEmbedding
  let g : W ↪ V := e.symm.toEquiv.toEmbedding
  refine Finset.card_bij (fun F _ ↦ F.map f.sym2Map) ?_ ?_ ?_
  · intro F hF
    rw [mem_eFix_iff] at hF ⊢
    refine ⟨map_subset_edgeFinset_of_map_rel f (fun h ↦ e.map_rel_iff.mpr h) hF.1, fun w ↦ ?_⟩
    have hvw : w = f (e.symm w) := (e.apply_symm_apply w).symm
    have hdeg : H.degree (f (e.symm w)) = G.degree (e.symm w) := e.degree_eq (e.symm w)
    rw [hvw, edgeDeg_map, hdeg]
    exact hF.2 (e.symm w)
  · intro _ _ _ _ h
    exact Finset.map_injective _ h
  · intro F' hF'
    refine ⟨F'.map g.sym2Map, ?_, map_sym2Map_inv e.toEquiv F'⟩
    rw [mem_eFix_iff] at hF' ⊢
    refine ⟨map_subset_edgeFinset_of_map_rel g (fun h ↦ e.symm.map_rel_iff.mpr h) hF'.1, fun v ↦ ?_⟩
    have hvw : v = g (e v) := (e.symm_apply_apply v).symm
    have hdeg : G.degree (g (e v)) = H.degree (e v) := e.symm.degree_eq (e v)
    rw [hvw, edgeDeg_map, hdeg]
    exact hF'.2 (e v)

/-- Graph isomorphism preserves `ePure` cardinality. -/
theorem Iso.card_ePure_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : (ePure G).card = (ePure H).card := by
  let f : V ↪ W := e.toEquiv.toEmbedding
  let g : W ↪ V := e.symm.toEquiv.toEmbedding
  refine Finset.card_bij (fun F _ ↦ F.map f.sym2Map) ?_ ?_ ?_
  · intro F hF
    rw [mem_ePure_iff] at hF ⊢
    refine ⟨map_subset_edgeFinset_of_map_rel f (fun h ↦ e.map_rel_iff.mpr h) hF.1, fun w ↦ ?_⟩
    have hvw : w = f (e.symm w) := (e.apply_symm_apply w).symm
    have hdeg : H.degree (f (e.symm w)) = G.degree (e.symm w) := e.degree_eq (e.symm w)
    rw [hvw, edgeDeg_map, hdeg]
    exact hF.2 (e.symm w)
  · intro _ _ _ _ h
    exact Finset.map_injective _ h
  · intro F' hF'
    refine ⟨F'.map g.sym2Map, ?_, map_sym2Map_inv e.toEquiv F'⟩
    rw [mem_ePure_iff] at hF' ⊢
    refine ⟨map_subset_edgeFinset_of_map_rel g (fun h ↦ e.symm.map_rel_iff.mpr h) hF'.1, fun v ↦ ?_⟩
    have hvw : v = g (e v) := (e.symm_apply_apply v).symm
    have hdeg : G.degree (g (e v)) = H.degree (e v) := e.symm.degree_eq (e v)
    rw [hvw, edgeDeg_map, hdeg]
    exact hF'.2 (e v)

/-- Embedding a graph as a subgraph (not necessarily induced) preserves `|eFix|` monotonicity:
for any `f : H →g G` injective on vertices, `|eFix H| ≤ |eFix G|`. -/
theorem card_eFix_le_of_inj_hom {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {H : SimpleGraph V} {G : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (f : H →g G) (hf : Function.Injective f) :
    (eFix H).card ≤ (eFix G).card := by
  let emb : V ↪ W := ⟨f, hf⟩
  refine Finset.card_le_card_of_injOn (fun F ↦ F.map emb.sym2Map) ?_ ?_
  · intro F hF
    rw [Finset.mem_coe, mem_eFix_iff] at hF ⊢
    refine ⟨map_subset_edgeFinset_of_map_rel emb (fun h ↦ f.map_rel h) hF.1, fun w ↦ ?_⟩
    by_cases hw : ∃ v, f v = w
    · rcases hw with ⟨v, rfl⟩
      have heq : edgeDeg (F.map emb.sym2Map) (emb v) = edgeDeg F v := edgeDeg_map emb F v
      change 2 * edgeDeg (F.map emb.sym2Map) (emb v) ≤ G.degree (f v)
      rw [heq]
      have hdeg : H.degree v ≤ G.degree (f v) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ h ↦ hf h)
        intro u hu
        rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢
        exact f.map_rel hu
      exact (hF.2 v).trans hdeg
    · have hzero : edgeDeg (F.map emb.sym2Map) w = 0 := by
        unfold edgeDeg
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro x hx hw_mem
        rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
        induction y using Sym2.ind with
        | _ a b =>
          change w ∈ s(f a, f b) at hw_mem
          rw [Sym2.mem_iff] at hw_mem
          rcases hw_mem with rfl | rfl
          · exact hw ⟨a, rfl⟩
          · exact hw ⟨b, rfl⟩
      rw [hzero]
      omega
  · intro _ _ _ _ h
    exact Finset.map_injective _ h

end Papers.arxiv_2312_13769
