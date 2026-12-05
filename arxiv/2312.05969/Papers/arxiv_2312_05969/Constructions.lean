module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import Papers.arxiv_2312_05969.Operations

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Triple Constructions and Homomorphism Expansions

This module defines the explicit graph constructions parametrized by a rooted graph `(T, v₀)`
from `arXiv:2312.05969v1` (`graphTPrime`, `graphDb01TPrime`, `graphDb0`, `graphDb0TPrime`,
`graphDb0SqT2Prime`, `graphTripleTwoThird`, `graphTK`, `graphDb0TNT2Prime`,
`graphTripleThreeThird`) and establishes their exact rooted, degree-weighted, four-cycle, and
common-neighbor homomorphism count expansions, under standard Lean axioms.

## Main declarations

- **Base rooted and 4-cycle homomorphism identities**:
  `rootedHomCount_singleVertex`, `rootedHomCount_top_fin_two`, `card_top_fin_two_hom_eq_sum_degree`,
  `card_pathTwo_hom`, `card_cycleFour_hom_eq_sum_commonNeighbors`.
- **Constructed graphs from `(T, v₀)`**:
  `graphTPrime`, `graphDb01TPrime`, `graphDb0`, `graphDb0TPrime`, `graphDb0SqT2Prime`,
  `graphTripleTwoThird`, `graphTK`, `graphDb0TNT2Prime`, `graphTripleThreeThird`.
- **Homomorphism expansions**:
  `card_graphTK_hom`, `card_graphTPrime_hom`, `card_graphDb0_hom`, `card_graphDb0TPrime_hom`,
  `card_graphDb01TPrime_hom`, `card_graphDb0SqT2Prime_hom`, `card_graphDb0TNT2Prime_hom`,
  `card_doubleOver_one_two_attachTwo_hom`,
  `card_doubleOver_one_two_attachTwo_hom_eq_sum_cycleFour`,
  `card_graphTripleTwoThird_hom_eq_sum_cycleFour`,
  `card_graphTripleTwoThird_hom_eq_sum_commonNeighbors`,
  `card_graphTripleThreeThird_hom_eq_sum_cycleFour`,
  `card_graphTripleThreeThird_hom_eq_sum_commonNeighbors`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 3:
  constructed graphs `T'`, `db_{0,1}(T')`, `db_0(T)`, `db_0(T)'`, `db_0^2(T)''`,
  `db_{1,2}(db_0^2(T)'')`, `T^{(k)}`, `db_0(T^{(N)})''`, and `db_{1,2}(db_0(T^{(N)})'')`.
- Section 4: homomorphism expansions for `P_2`, `C_4`, `T^{(k)}`,
  `db_0(T)'`, `db_{0,1}(T')`, `db_{1,2}(db_0^2(T)'')`, and `db_{1,2}(db_0(T^{(N)})'')`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2312_05969

/-! ### 1. Base Rooted, Degree, and 4-Cycle Homomorphism Identities -/

section BaseHomCounts

/-- The rooted homomorphism count of `singleVertex` into any graph `G` at any target vertex `x`
is `1`. -/
theorem rootedHomCount_singleVertex {W : Type*} (G : SimpleGraph W) (x : W) :
    rootedHomCount singleVertex.graph 0 G x = 1 := by
  rw [rootedHomCount_def, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun φ₁ φ₂ ↦ Subtype.ext (by ext i; fin_cases i; exact φ₁.2.trans φ₂.2.symm)⟩,
    ⟨⟨⟨fun _ ↦ x, fun {_ _} h ↦ False.elim (by rw [singleVertex_graph] at h; exact h)⟩, rfl⟩⟩⟩

/-- The rooted homomorphism count of the single edge `⊤` on `Fin 2` at `0` equals `G.degree x`. -/
theorem rootedHomCount_top_fin_two {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (x : W) :
    rootedHomCount (⊤ : SimpleGraph (Fin 2)) 0 G x = G.degree x := by
  let e : {φ : (⊤ : SimpleGraph (Fin 2)) →g G // φ 0 = x} ≃ ↥(G.neighborFinset x) :=
    { toFun := fun φ ↦
        ⟨φ.1 1, (G.mem_neighborFinset x _).mpr (by
          have hadj := φ.1.map_rel (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
          rw [φ.2] at hadj; exact hadj)⟩
      invFun := fun y ↦
        ⟨{ toFun := ![x, y.1]
           map_rel' {i j} hij := by
             fin_cases i <;> fin_cases j
             · exact absurd hij (by decide)
             · exact (G.mem_neighborFinset x y.1).mp y.2
             · exact ((G.mem_neighborFinset x y.1).mp y.2).symm
             · exact absurd hij (by decide) }, rfl⟩
      left_inv := fun φ ↦ by
        apply Subtype.ext; ext i; fin_cases i
        · exact φ.2.symm
        · rfl
      right_inv := fun _ ↦ rfl }
  rw [rootedHomCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    G.card_neighborFinset_eq_degree]

/-- Total homomorphism count of the single edge `⊤` on `Fin 2` equals the degree sum. -/
theorem card_top_fin_two_hom_eq_sum_degree {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] :
    Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G) = ∑ x : W, G.degree x := by
  rw [← sum_rootedHomCount_eq_card_hom (⊤ : SimpleGraph (Fin 2)) 0 G]
  exact Finset.sum_congr rfl fun x _ ↦ rootedHomCount_top_fin_two G x

/-- Homomorphism count of $P_2 = v''$ into $G$:
$\# P_2 = \sum_{x \in V(G)} \deg_G(x)^2$. -/
theorem card_pathTwo_hom {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (pathTwo.graph →g G) = ∑ x : W, G.degree x ^ 2 := by
  rw [pathTwo_def, attachTwo_def, card_attachLeaves_hom singleVertex_label_zero G]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [rootedHomCount_singleVertex G x, one_mul]

end BaseHomCounts

/-! ### 2. Explicitly Constructed Graphs from `(T, v₀)` -/

section ConstructedGraphs

/-- The graph $T'$ obtained by attaching one leaf to $v_0$ in $T$. -/
def graphTPrime {V : Type*} (T : SimpleGraph V) (v₀ : V) : SimpleGraph (V ⊕ Fin 1) :=
  (attachOne (ofRooted T v₀)).graph

/-- Definitional expansion of `graphTPrime`. -/
theorem graphTPrime_def {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    graphTPrime T v₀ = (attachOne (ofRooted T v₀)).graph := by rfl

/-- Decidable adjacency instance on `graphTPrime T v₀`. -/
instance instDecidableRelGraphTPrime {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) : DecidableRel (graphTPrime T v₀).Adj :=
  fun x y ↦ decidable_of_iff ((attachOne (ofRooted T v₀)).graph.Adj x y)
    (iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj (graphTPrime_def T v₀)) x) y)).symm

/-- The graph $\mathrm{db}_{0,1}(T')$ obtained by doubling $T'$ over the attached edge
$\{0, 1\}$. -/
def graphDb01TPrime {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    SimpleGraph (DoubleOverVert ({0, 1} : Finset ℕ) (attachOne (ofRooted T v₀))) :=
  (doubleOver ({0, 1} : Finset ℕ) (attachOne (ofRooted T v₀))).graph

/-- Definitional expansion of `graphDb01TPrime`. -/
theorem graphDb01TPrime_def {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    graphDb01TPrime T v₀ = (doubleOver ({0, 1} : Finset ℕ) (attachOne (ofRooted T v₀))).graph := by
  rfl

/-- Decidable adjacency instance on `graphDb01TPrime T v₀`. -/
instance instDecidableRelGraphDb01TPrime {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) : DecidableRel (graphDb01TPrime T v₀).Adj :=
  fun x y ↦ decidable_of_iff
    ((doubleOver ({0, 1} : Finset ℕ) (attachOne (ofRooted T v₀))).graph.Adj x y)
    (iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj (graphDb01TPrime_def T v₀)) x) y)).symm

/-- The graph $\mathrm{db}_0(T)$ obtained by gluing two copies of $T$ at $v_0$. -/
def graphDb0 {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    SimpleGraph (DoubleOverVert ({0} : Finset ℕ) (ofRooted T v₀)) :=
  (doubleOver ({0} : Finset ℕ) (ofRooted T v₀)).graph

/-- Definitional expansion of `graphDb0`. -/
theorem graphDb0_def {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    graphDb0 T v₀ = (doubleOver ({0} : Finset ℕ) (ofRooted T v₀)).graph := by rfl

/-- Decidable adjacency instance on `graphDb0 T v₀`. -/
instance instDecidableRelGraphDb0 {V : Type*} (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) : DecidableRel (graphDb0 T v₀).Adj :=
  fun x y ↦ decidable_of_iff ((doubleOver ({0} : Finset ℕ) (ofRooted T v₀)).graph.Adj x y)
    (iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj (graphDb0_def T v₀)) x) y)).symm

/-- The graph $\mathrm{db}_0(T)'$ obtained by attaching one leaf to $v_0$ in
$\mathrm{db}_0(T)$. -/
def graphDb0TPrime {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    SimpleGraph (DoubleOverVert ({0} : Finset ℕ) (ofRooted T v₀) ⊕ Fin 1) :=
  (attachOne (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))).graph

/-- Definitional expansion of `graphDb0TPrime`. -/
theorem graphDb0TPrime_def {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    graphDb0TPrime T v₀ = (attachOne (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))).graph := by rfl

/-- Decidable adjacency instance on `graphDb0TPrime T v₀`. -/
instance instDecidableRelGraphDb0TPrime {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) : DecidableRel (graphDb0TPrime T v₀).Adj :=
  fun x y ↦ decidable_of_iff
    ((attachOne (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))).graph.Adj x y)
    (iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj (graphDb0TPrime_def T v₀)) x) y)).symm

/-- The graph $\mathrm{db}_0^2(T)''$ obtained by doubling $T$ twice at $v_0$ and attaching two
leaves. -/
def graphDb0SqT2Prime {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    SimpleGraph (DoubleOverVert ({0} : Finset ℕ)
      (doubleOver ({0} : Finset ℕ) (ofRooted T v₀)) ⊕ Fin 2) :=
  (attachTwo (doubleOver ({0} : Finset ℕ) (doubleOver ({0} : Finset ℕ) (ofRooted T v₀)))).graph

/-- Definitional expansion of `graphDb0SqT2Prime`. -/
theorem graphDb0SqT2Prime_def {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    graphDb0SqT2Prime T v₀ =
      (attachTwo
        (doubleOver ({0} : Finset ℕ) (doubleOver ({0} : Finset ℕ) (ofRooted T v₀)))).graph := by
  rfl

/-- Decidable adjacency instance on `graphDb0SqT2Prime T v₀`. -/
instance instDecidableRelGraphDb0SqT2Prime {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) : DecidableRel (graphDb0SqT2Prime T v₀).Adj :=
  fun x y ↦ decidable_of_iff
    ((attachTwo (doubleOver ({0} : Finset ℕ)
      (doubleOver ({0} : Finset ℕ) (ofRooted T v₀)))).graph.Adj x y)
    (iff_of_eq
      (congrFun (congrFun (congrArg SimpleGraph.Adj (graphDb0SqT2Prime_def T v₀)) x) y)).symm

/-- The third graph $\mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')$ of the second forcing triple
$\mathcal{H}_2(T)$. -/
def graphTripleTwoThird {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    SimpleGraph (DoubleOverVert ({1, 2} : Finset ℕ)
      (attachTwo (doubleOver ({0} : Finset ℕ) (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))))) :=
  (doubleOver ({1, 2} : Finset ℕ)
    (attachTwo (doubleOver ({0} : Finset ℕ) (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))))).graph

/-- Definitional expansion of `graphTripleTwoThird`. -/
theorem graphTripleTwoThird_def {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    graphTripleTwoThird T v₀ =
      (doubleOver ({1, 2} : Finset ℕ)
        (attachTwo (doubleOver ({0} : Finset ℕ)
          (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))))).graph := by rfl

/-- Decidable adjacency instance on `graphTripleTwoThird T v₀`. -/
instance instDecidableRelGraphTripleTwoThird {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) : DecidableRel (graphTripleTwoThird T v₀).Adj :=
  fun x y ↦ decidable_of_iff
    ((doubleOver ({1, 2} : Finset ℕ) (attachTwo (doubleOver ({0} : Finset ℕ)
      (doubleOver ({0} : Finset ℕ) (ofRooted T v₀))))).graph.Adj x y)
    (iff_of_eq
      (congrFun (congrFun (congrArg SimpleGraph.Adj (graphTripleTwoThird_def T v₀)) x) y)).symm

/-- The graph $T^{(k)}$ obtained by attaching $k$ leaves to $v_0$ in $T$. -/
def graphTK (k : ℕ) {V : Type*} (T : SimpleGraph V) (v₀ : V) : SimpleGraph (V ⊕ Fin k) :=
  (attachLeaves k (ofRooted T v₀)).graph

/-- Definitional expansion of `graphTK`. -/
theorem graphTK_def (k : ℕ) {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    graphTK k T v₀ = (attachLeaves k (ofRooted T v₀)).graph := by rfl

/-- Decidable adjacency instance on `graphTK k T v₀`. -/
instance instDecidableRelGraphTK (k : ℕ) {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (v₀ : V) : DecidableRel (graphTK k T v₀).Adj :=
  fun x y ↦ decidable_of_iff ((attachLeaves k (ofRooted T v₀)).graph.Adj x y)
    (iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj (graphTK_def k T v₀)) x) y)).symm

/-- The graph $\mathrm{db}_0(T^{(N)})''$ where $N = |V(T)|$. -/
def graphDb0TNT2Prime {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    SimpleGraph (DoubleOverVert ({0} : Finset ℕ)
      (attachLeaves (Fintype.card V) (ofRooted T v₀)) ⊕ Fin 2) :=
  (attachTwo (doubleOver ({0} : Finset ℕ)
    (attachLeaves (Fintype.card V) (ofRooted T v₀)))).graph

/-- Definitional expansion of `graphDb0TNT2Prime`. -/
theorem graphDb0TNT2Prime_def {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    graphDb0TNT2Prime T v₀ =
      (attachTwo (doubleOver ({0} : Finset ℕ)
        (attachLeaves (Fintype.card V) (ofRooted T v₀)))).graph := by rfl

/-- Decidable adjacency instance on `graphDb0TNT2Prime T v₀`. -/
instance instDecidableRelGraphDb0TNT2Prime {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v₀ : V) :
    DecidableRel (graphDb0TNT2Prime T v₀).Adj :=
  fun x y ↦ decidable_of_iff
    ((attachTwo (doubleOver ({0} : Finset ℕ)
      (attachLeaves (Fintype.card V) (ofRooted T v₀)))).graph.Adj x y)
    (iff_of_eq
      (congrFun (congrFun (congrArg SimpleGraph.Adj (graphDb0TNT2Prime_def T v₀)) x) y)).symm

/-- The third graph $\mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})'')$ of the third forcing triple
$\mathcal{H}_3(T)$ where $N = |V(T)|$. -/
def graphTripleThreeThird {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    SimpleGraph (DoubleOverVert ({1, 2} : Finset ℕ)
      (attachTwo (doubleOver ({0} : Finset ℕ)
        (attachLeaves (Fintype.card V) (ofRooted T v₀))))) :=
  (doubleOver ({1, 2} : Finset ℕ)
    (attachTwo (doubleOver ({0} : Finset ℕ)
      (attachLeaves (Fintype.card V) (ofRooted T v₀))))).graph

/-- Definitional expansion of `graphTripleThreeThird`. -/
theorem graphTripleThreeThird_def {V : Type*} [Fintype V] (T : SimpleGraph V) (v₀ : V) :
    graphTripleThreeThird T v₀ =
      (doubleOver ({1, 2} : Finset ℕ)
        (attachTwo (doubleOver ({0} : Finset ℕ)
          (attachLeaves (Fintype.card V) (ofRooted T v₀))))).graph := by rfl

/-- Decidable adjacency instance on `graphTripleThreeThird T v₀`. -/
instance instDecidableRelGraphTripleThreeThird {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (v₀ : V) :
    DecidableRel (graphTripleThreeThird T v₀).Adj :=
  fun x y ↦ decidable_of_iff
    ((doubleOver ({1, 2} : Finset ℕ) (attachTwo (doubleOver ({0} : Finset ℕ)
      (attachLeaves (Fintype.card V) (ofRooted T v₀))))).graph.Adj x y)
    (iff_of_eq
      (congrFun (congrFun (congrArg SimpleGraph.Adj (graphTripleThreeThird_def T v₀)) x) y)).symm

end ConstructedGraphs

/-! ### 3. Degree-Weighted, Common-Neighbor, and 4-Cycle Homomorphism Expansions -/

section HomExpansions

/-- Homomorphism count of $T^{(k)}$ into $G$:
$\# T^{(k)} = \sum_{x \in V(G)} \#\{T \mid v\}(x) \cdot \deg_G(x)^k$. -/
theorem card_graphTK_hom (k : ℕ) {V W : Type*} [Finite V] [Fintype W] (T : SimpleGraph V)
    (v₀ : V) (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (graphTK k T v₀ →g G) = ∑ x : W, rootedHomCount T v₀ G x * G.degree x ^ k := by
  rw [graphTK_def, card_attachLeaves_hom (ofRooted_label_zero T v₀) G, ofRooted_graph]

/-- Homomorphism count of $T'$ into $G$:
$\# T' = \sum_{x \in V(G)} \deg_G(x) \cdot \#\{T \mid v\}(x)$. -/
theorem card_graphTPrime_hom {V W : Type*} [Finite V] [Fintype W] (T : SimpleGraph V)
    (v₀ : V) (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (graphTPrime T v₀ →g G) = ∑ x : W, G.degree x * rootedHomCount T v₀ G x := by
  rw [graphTPrime_def, attachOne_def, card_attachLeaves_hom (ofRooted_label_zero T v₀) G,
    ofRooted_graph]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Homomorphism count of $\mathrm{db}_0(T)$ into $G$:
$\# \mathrm{db}_0(T) = \sum_{x \in V(G)} \#\{T \mid v\}(x)^2$. -/
theorem card_graphDb0_hom {V W : Type*} [Finite V] [Fintype W]
    (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) :
    Nat.card (graphDb0 T v₀ →g G) = ∑ x : W, rootedHomCount T v₀ G x ^ 2 := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  rw [graphDb0_def, ← sum_rootedHomCount_eq_card_hom _
    (.shared ⟨v₀, (isKept_iff ({0} : Finset ℕ) (ofRooted T v₀) v₀).mpr
      ⟨0, Finset.mem_singleton_self 0, h0⟩⟩) G]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [rootedHomCount_doubleOver_zero h0 G x, ofRooted_graph]

/-- Homomorphism count of $\mathrm{db}_0(T)'$ into $G$:
$\# \mathrm{db}_0(T)' = \sum_{x \in V(G)} \deg_G(x) \cdot \#\{T \mid v\}(x)^2$. -/
theorem card_graphDb0TPrime_hom {V W : Type*} [Finite V] [Fintype W]
    (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (graphDb0TPrime T v₀ →g G) =
      ∑ x : W, G.degree x * rootedHomCount T v₀ G x ^ 2 := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have h0' := doubleOver_zero_label_zero h0
  rw [graphDb0TPrime_def, card_attachLeaves_hom h0' G]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rootedHomCount_doubleOver_zero h0 G x, ofRooted_graph]; ring

/-- Homomorphism count of $\mathrm{db}_{0,1}(T')$ into $G$:
$\# \mathrm{db}_{0,1}(T') = \sum_{x \in V(G)} \deg_G(x) \cdot \#\{T \mid v\}(x)^2$. -/
theorem card_graphDb01TPrime_hom {V W : Type*} [Finite V] [Fintype W]
    (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (graphDb01TPrime T v₀ →g G) =
      ∑ x : W, G.degree x * rootedHomCount T v₀ G x ^ 2 := by
  rw [← card_graphDb0TPrime_hom T v₀ G, graphDb01TPrime_def, graphDb0TPrime_def]
  exact Nat.card_congr
    ((doubleOverZeroOneAttachOneIso (ofRooted_label_zero T v₀)).homCongr SimpleGraph.Iso.refl)

/-- Homomorphism count of $\mathrm{db}_0^2(T)''$ into $G$:
$\# \mathrm{db}_0^2(T)'' = \sum_{x \in V(G)} \deg_G(x)^2 \cdot \#\{T \mid v\}(x)^4$. -/
theorem card_graphDb0SqT2Prime_hom {V W : Type*} [Finite V] [Fintype W]
    (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (graphDb0SqT2Prime T v₀ →g G) =
      ∑ x : W, G.degree x ^ 2 * rootedHomCount T v₀ G x ^ 4 := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have h1 := doubleOver_zero_label_zero h0
  have h2 := doubleOver_zero_label_zero h1
  rw [graphDb0SqT2Prime_def, attachTwo_def, card_attachLeaves_hom h2 G]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rootedHomCount_doubleOver_zero h1 G x, rootedHomCount_doubleOver_zero h0 G x,
    ofRooted_graph]; ring

/-- Homomorphism count of $\mathrm{db}_0(T^{(N)})''$ into $G$:
$\# \mathrm{db}_0(T^{(N)})'' = \sum_{x \in V(G)} \deg_G(x)^{2N + 2} \cdot \#\{T \mid v\}(x)^2$. -/
theorem card_graphDb0TNT2Prime_hom {V W : Type*} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (graphDb0TNT2Prime T v₀ →g G) =
      ∑ x : W, G.degree x ^ (2 * Fintype.card V + 2) * rootedHomCount T v₀ G x ^ 2 := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have hN : (attachLeaves (Fintype.card V) (ofRooted T v₀)).label 0 = some (Sum.inl v₀) := by
    rw [attachLeaves_label_zero, h0]; rfl
  have hD := doubleOver_zero_label_zero hN
  rw [graphDb0TNT2Prime_def, attachTwo_def, card_attachLeaves_hom hD G]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rootedHomCount_doubleOver_zero hN G x, rootedHomCount_attachLeaves h0 G x,
    ofRooted_graph]; ring

/-- Conditional homomorphism count of $F''$ over $\overline{e}$ equals the sum of rooted
homomorphism counts of $F$ over all common neighbors of $\psi(0)$ and $\psi(1)$. -/
theorem condHomCount_attachTwo_disconnectedPair {V W : Type*} [Finite V] [Fintype W] [DecidableEq W]
    {F : PartLabeledGraph V} {u₀ : V} (hu₀ : F.label 0 = some u₀) (G : SimpleGraph W)
    [DecidableRel G.Adj] (ψ : disconnectedPair.graph →g G) :
    condHomCount (attachTwo F) disconnectedPair G ψ =
      ∑ x ∈ G.neighborFinset (ψ 0) ∩ G.neighborFinset (ψ 1), rootedHomCount F.graph u₀ G x := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hl1 : (attachTwo F).label 1 = some (Sum.inr 0) := attachLeaves_label_succ 2 0 F
  have hl2 : (attachTwo F).label 2 = some (Sum.inr 1) := attachLeaves_label_succ 2 1 F
  let Pred (φ : F.graph →g G) : Prop := G.Adj (φ u₀) (ψ 0) ∧ G.Adj (φ u₀) (ψ 1)
  let pairFn : Fin 2 → W := fun j ↦ if j = 0 then ψ 0 else ψ 1
  let e₁ : {Φ : (attachTwo F).graph →g G //
      ∀ ⦃i : ℕ⦄ ⦃u₁ : V ⊕ Fin 2⦄ ⦃u₂ : Fin 2⦄,
        (attachTwo F).label i = some u₁ → disconnectedPair.label i = some u₂ →
          Φ u₁ = ψ u₂} ≃ {φ : F.graph →g G // Pred φ} :=
    { toFun := fun Φ ↦
        have ha1 : (attachTwo F).graph.Adj (Sum.inl u₀) (Sum.inr 0) := by
          rw [attachTwo_def, attachLeaves_graph, attachLeavesGraph_adj_inl_inr]; exact hu₀
        have ha2 : (attachTwo F).graph.Adj (Sum.inl u₀) (Sum.inr 1) := by
          rw [attachTwo_def, attachLeaves_graph, attachLeavesGraph_adj_inl_inr]; exact hu₀
        ⟨Φ.1.comp (attachLeavesInlHom 2 F),
         ⟨by rw [RelHom.comp_apply, attachLeavesInlHom_apply,
               ← Φ.2 hl1 (by simp : disconnectedPair.label 1 = some 0)]
             exact Φ.1.map_rel ha1,
          by rw [RelHom.comp_apply, attachLeavesInlHom_apply,
               ← Φ.2 hl2 (by simp : disconnectedPair.label 2 = some 1)]
             exact Φ.1.map_rel ha2⟩⟩
      invFun := fun φ ↦
        ⟨{ toFun := Sum.elim φ.1 pairFn
           map_rel' {a b} hab := by
             rw [attachTwo_def, attachLeaves_graph] at hab
             rcases a with u | j <;> rcases b with v | j'
             · exact φ.1.map_rel ((attachLeavesGraph_adj_inl_inl 2 F u v).mp hab)
             · rw [attachLeavesGraph_adj_inl_inr] at hab
               cases Option.some.inj (hu₀.symm.trans hab)
               fin_cases j'; exacts [φ.2.1, φ.2.2]
             · rw [attachLeavesGraph_adj_inr_inl] at hab
               cases Option.some.inj (hu₀.symm.trans hab)
               fin_cases j; exacts [φ.2.1.symm, φ.2.2.symm]
             · exact False.elim (attachLeavesGraph_adj_inr_inr 2 F j j' hab) },
         fun i u₁ u₂ hF' hdp ↦ by
           rw [disconnectedPair_label_apply] at hdp
           split_ifs at hdp with hi1 hi2
           · subst hi1; cases Option.some.inj (hF'.symm.trans hl1)
             cases Option.some.inj hdp.symm; rfl
           · subst hi2; cases Option.some.inj (hF'.symm.trans hl2)
             cases Option.some.inj hdp.symm; rfl⟩
      left_inv := fun Φ ↦ by
        apply Subtype.ext; ext z; rcases z with u | j
        · change (Φ.1.comp (attachLeavesInlHom 2 F)) u = Φ.1 (Sum.inl u)
          rw [RelHom.comp_apply, attachLeavesInlHom_apply]
        · fin_cases j
          · exact (Φ.2 hl1 (by simp : disconnectedPair.label 1 = some 0)).symm
          · exact (Φ.2 hl2 (by simp : disconnectedPair.label 2 = some 1)).symm
      right_inv := fun φ ↦ by
        apply Subtype.ext; ext u
        change Sum.elim φ.1 pairFn (attachLeavesInlHom 2 F u) = φ.1 u
        rw [attachLeavesInlHom_apply]; rfl }
  rw [condHomCount_def, Nat.card_congr e₁]
  let S := G.neighborFinset (ψ 0) ∩ G.neighborFinset (ψ 1)
  have hmemS : ∀ x : W, x ∈ S ↔ G.Adj x (ψ 0) ∧ G.Adj x (ψ 1) := fun x ↦ by
    simp [S, SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  let e₂ : {φ : F.graph →g G // Pred φ} ≃ Σ x : S, {φ : F.graph →g G // φ u₀ = x.1} :=
    { toFun := fun φ ↦ ⟨⟨φ.1 u₀, (hmemS (φ.1 u₀)).mpr φ.2⟩, φ.1, rfl⟩
      invFun := fun p ↦ ⟨p.2.1, by dsimp only [Pred]; rw [p.2.2]; exact (hmemS p.1.1).mp p.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, rfl⟩ ↦ rfl }
  rw [Nat.card_congr e₂, Nat.card_sigma]
  simp_rw [← rootedHomCount_def]
  exact Finset.sum_coe_sort S _

/-- Common-neighbor expansion of homomorphisms from $\mathrm{db}_{1,2}(F'')$ into $G$:
$\# \mathrm{db}_{1,2}(F'') =
\sum_{y_1, y_2 \in V(G)} (\sum_{x \in N(y_1) \cap N(y_2)} \#\{F \mid u_0\}(x))^2$. -/
theorem card_doubleOver_one_two_attachTwo_hom {V W : Type*} [Finite V] [Fintype W]
    [DecidableEq W] {F : PartLabeledGraph V} {u₀ : V} (hu₀ : F.label 0 = some u₀)
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card ((doubleOver ({1, 2} : Finset ℕ) (attachTwo F)).graph →g G) =
      ∑ y₁ : W, ∑ y₂ : W,
        (∑ x ∈ G.neighborFinset y₁ ∩ G.neighborFinset y₂,
          rootedHomCount F.graph u₀ G x) ^ 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [card_doubleOver_hom_eq_sum_condHomCount_sq
    (labelSubgraph_disconnectedPair_attachTwo F) mem_one_two_iff_disconnectedPair_label_isSome G]
  simp_rw [condHomCount_attachTwo_disconnectedPair hu₀ G]
  let ePair : (disconnectedPair.graph →g G) ≃ W × W :=
    { toFun := fun ψ ↦ (ψ 0, ψ 1)
      invFun := fun p ↦
        { toFun := fun j ↦ if j = 0 then p.1 else p.2
          map_rel' {a b} h := by rw [disconnectedPair_graph] at h; exact False.elim h }
      left_inv := fun ψ ↦ by ext j; fin_cases j <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv ePair
    (fun ψ ↦ (∑ x ∈ G.neighborFinset (ψ 0) ∩ G.neighborFinset (ψ 1),
      rootedHomCount F.graph u₀ G x) ^ 2)
    (fun p ↦ (∑ x ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2,
      rootedHomCount F.graph u₀ G x) ^ 2) (fun _ ↦ rfl)]
  exact Fintype.sum_prod_type _

/-- Common-neighbor expansion of 4-cycle homomorphism counts into $G$:
$\# C_4 = \sum_{y_1, y_2 \in V(G)} |N_G(y_1) \cap N_G(y_2)|^2$. -/
theorem card_cycleFour_hom_eq_sum_commonNeighbors {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (SimpleGraph.cycleGraph 4 →g G) =
      ∑ y₁ : W, ∑ y₂ : W, (G.neighborFinset y₁ ∩ G.neighborFinset y₂).card ^ 2 := by
  rw [← Nat.card_congr (fourCycleIsoCycleFour.homCongr SimpleGraph.Iso.refl), fourCycle_def,
    pathTwo_def, attachTwo_def, card_doubleOver_one_two_attachTwo_hom singleVertex_label_zero G]
  refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  simp only [rootedHomCount_singleVertex, Finset.sum_const, smul_eq_mul, mul_one]

/-- Four-cycle expansion of homomorphisms from $\mathrm{db}_{1,2}(F'')$ into $G$:
$\# \mathrm{db}_{1,2}(F'') =
\sum_{\psi : C_4 \to G} \#\{F \mid u_0\}(\psi(0)) \cdot \#\{F \mid u_0\}(\psi(2))$. -/
theorem card_doubleOver_one_two_attachTwo_hom_eq_sum_cycleFour {V W : Type*} [Finite V]
    [Fintype W] {F : PartLabeledGraph V} {u₀ : V} (hu₀ : F.label 0 = some u₀)
    (G : SimpleGraph W) :
    Nat.card ((doubleOver ({1, 2} : Finset ℕ) (attachTwo F)).graph →g G) =
      ∑ ψ : SimpleGraph.cycleGraph 4 →g G,
        rootedHomCount F.graph u₀ G (ψ 0) * rootedHomCount F.graph u₀ G (ψ 2) := by
  classical
  rw [card_doubleOver_one_two_attachTwo_hom hu₀ G]
  let C4Tuple := {q : (W × W) × (W × W) //
    G.Adj q.2.1 q.1.1 ∧ G.Adj q.2.1 q.1.2 ∧ G.Adj q.2.2 q.1.1 ∧ G.Adj q.2.2 q.1.2}
  let eC4 : (SimpleGraph.cycleGraph 4 →g G) ≃ C4Tuple :=
    { toFun := fun ψ ↦
        ⟨((ψ 1, ψ 3), (ψ 0, ψ 2)),
         ψ.map_rel (by decide), ψ.map_rel (by decide),
         ψ.map_rel (by decide), ψ.map_rel (by decide)⟩
      invFun := fun q ↦
        { toFun := ![q.1.2.1, q.1.1.1, q.1.2.2, q.1.1.2]
          map_rel' {i j} hij := by
            fin_cases i <;> fin_cases j
            · exact False.elim ((SimpleGraph.cycleGraph 4).loopless.irrefl _ hij)
            · exact q.2.1
            · exfalso; revert hij; decide
            · exact q.2.2.1
            · exact q.2.1.symm
            · exact False.elim ((SimpleGraph.cycleGraph 4).loopless.irrefl _ hij)
            · exact q.2.2.2.1.symm
            · exfalso; revert hij; decide
            · exfalso; revert hij; decide
            · exact q.2.2.2.1
            · exact False.elim ((SimpleGraph.cycleGraph 4).loopless.irrefl _ hij)
            · exact q.2.2.2.2
            · exact q.2.2.1.symm
            · exfalso; revert hij; decide
            · exact q.2.2.2.2.symm
            · exact False.elim ((SimpleGraph.cycleGraph 4).loopless.irrefl _ hij) }
      left_inv := fun ψ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  symm
  rw [Fintype.sum_equiv eC4
    (fun ψ ↦ rootedHomCount F.graph u₀ G (ψ 0) * rootedHomCount F.graph u₀ G (ψ 2))
    (fun q ↦ rootedHomCount F.graph u₀ G q.1.2.1 * rootedHomCount F.graph u₀ G q.1.2.2)
    (fun _ ↦ rfl)]
  let eSigma : C4Tuple ≃
      Σ p : W × W,
        ↥(G.neighborFinset p.1 ∩ G.neighborFinset p.2) ×
        ↥(G.neighborFinset p.1 ∩ G.neighborFinset p.2) :=
    { toFun := fun q ↦
        ⟨q.1.1,
         (⟨q.1.2.1, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset _ _).mpr q.2.1.symm,
             (G.mem_neighborFinset _ _).mpr q.2.2.1.symm⟩⟩,
          ⟨q.1.2.2, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset _ _).mpr q.2.2.2.1.symm,
             (G.mem_neighborFinset _ _).mpr q.2.2.2.2.symm⟩⟩)⟩
      invFun := fun s ↦
        ⟨(s.1, (s.2.1.1, s.2.2.1)),
         ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp s.2.1.2).1).symm,
         ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp s.2.1.2).2).symm,
         ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp s.2.2.2).1).symm,
         ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp s.2.2.2).2).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv eSigma
    (fun q ↦ rootedHomCount F.graph u₀ G q.1.2.1 * rootedHomCount F.graph u₀ G q.1.2.2)
    (fun s ↦ rootedHomCount F.graph u₀ G s.2.1.1 * rootedHomCount F.graph u₀ G s.2.2.1)
    (fun _ ↦ rfl), Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_coe_sort (G.neighborFinset y₁ ∩ G.neighborFinset y₂) fun a ↦
    ∑ y : ↥(G.neighborFinset y₁ ∩ G.neighborFinset y₂),
      rootedHomCount F.graph u₀ G a * rootedHomCount F.graph u₀ G y.1).trans ?_
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_coe_sort
    (G.neighborFinset y₁ ∩ G.neighborFinset y₂)
    fun b ↦ rootedHomCount F.graph u₀ G a * rootedHomCount F.graph u₀ G b

/-- Four-cycle homomorphism count expansion for the third graph
$\mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')$ of $\mathcal{H}_2(T)$. -/
theorem card_graphTripleTwoThird_hom_eq_sum_cycleFour {V W : Type*} [Finite V]
    [Fintype W] (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) :
    Nat.card (graphTripleTwoThird T v₀ →g G) =
      ∑ ψ : SimpleGraph.cycleGraph 4 →g G,
        rootedHomCount T v₀ G (ψ 0) ^ 4 * rootedHomCount T v₀ G (ψ 2) ^ 4 := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have h1 := doubleOver_zero_label_zero h0
  have h2 := doubleOver_zero_label_zero h1
  rw [graphTripleTwoThird_def, card_doubleOver_one_two_attachTwo_hom_eq_sum_cycleFour h2 G]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [rootedHomCount_doubleOver_zero h1 G (ψ 0), rootedHomCount_doubleOver_zero h0 G (ψ 0),
    rootedHomCount_doubleOver_zero h1 G (ψ 2), rootedHomCount_doubleOver_zero h0 G (ψ 2),
    ofRooted_graph]
  ring

/-- Common-neighbor homomorphism count expansion for the third graph
$\mathrm{db}_{1,2}(\mathrm{db}_0^2(T)'')$ of $\mathcal{H}_2(T)$. -/
theorem card_graphTripleTwoThird_hom_eq_sum_commonNeighbors {V W : Type*} [Finite V]
    [Fintype W] [DecidableEq W] (T : SimpleGraph V) (v₀ : V)
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (graphTripleTwoThird T v₀ →g G) =
      ∑ y₁ : W, ∑ y₂ : W,
        (∑ x ∈ G.neighborFinset y₁ ∩ G.neighborFinset y₂, rootedHomCount T v₀ G x ^ 4) ^ 2 := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have h1 := doubleOver_zero_label_zero h0
  have h2 := doubleOver_zero_label_zero h1
  rw [graphTripleTwoThird_def, card_doubleOver_one_two_attachTwo_hom h2 G]
  refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rootedHomCount_doubleOver_zero h1 G x, rootedHomCount_doubleOver_zero h0 G x,
    ofRooted_graph]; ring

/-- Four-cycle homomorphism count expansion for the third graph
$\mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})'')$ of $\mathcal{H}_3(T)$. -/
theorem card_graphTripleThreeThird_hom_eq_sum_cycleFour {V W : Type*} [Fintype V]
    [Fintype W] (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (graphTripleThreeThird T v₀ →g G) =
      ∑ ψ : SimpleGraph.cycleGraph 4 →g G,
        (rootedHomCount T v₀ G (ψ 0) ^ 2 * G.degree (ψ 0) ^ (2 * Fintype.card V)) *
          (rootedHomCount T v₀ G (ψ 2) ^ 2 * G.degree (ψ 2) ^ (2 * Fintype.card V)) := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have hN : (attachLeaves (Fintype.card V) (ofRooted T v₀)).label 0 = some (Sum.inl v₀) := by
    rw [attachLeaves_label_zero, h0]; rfl
  have hD := doubleOver_zero_label_zero hN
  rw [graphTripleThreeThird_def, card_doubleOver_one_two_attachTwo_hom_eq_sum_cycleFour hD G]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [rootedHomCount_doubleOver_zero hN G (ψ 0), rootedHomCount_attachLeaves h0 G (ψ 0),
    rootedHomCount_doubleOver_zero hN G (ψ 2), rootedHomCount_attachLeaves h0 G (ψ 2),
    ofRooted_graph]
  ring

/-- Common-neighbor homomorphism count expansion for the third graph
$\mathrm{db}_{1,2}(\mathrm{db}_0(T^{(N)})'')$ of $\mathcal{H}_3(T)$. -/
theorem card_graphTripleThreeThird_hom_eq_sum_commonNeighbors {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] (T : SimpleGraph V) (v₀ : V)
    (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card (graphTripleThreeThird T v₀ →g G) =
      ∑ y₁ : W, ∑ y₂ : W,
        (∑ x ∈ G.neighborFinset y₁ ∩ G.neighborFinset y₂,
          rootedHomCount T v₀ G x ^ 2 * G.degree x ^ (2 * Fintype.card V)) ^ 2 := by
  have h0 : (ofRooted T v₀).label 0 = some v₀ := ofRooted_label_zero T v₀
  have hN : (attachLeaves (Fintype.card V) (ofRooted T v₀)).label 0 = some (Sum.inl v₀) := by
    rw [attachLeaves_label_zero, h0]; rfl
  have hD := doubleOver_zero_label_zero hN
  rw [graphTripleThreeThird_def, card_doubleOver_one_two_attachTwo_hom hD G]
  refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [rootedHomCount_doubleOver_zero hN G x, rootedHomCount_attachLeaves h0 G x,
    ofRooted_graph]; ring

end HomExpansions

end Papers.arxiv_2312_05969
