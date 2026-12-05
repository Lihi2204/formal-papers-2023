module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteSubgraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Graph Parameters, Partially Labeled Graphs, and Rooted Homomorphism Counts

This module formalizes the finite graph parameters (`vertexCount`, `edgeCount`), `edgeCount`
adapters for `SimpleGraph.maxCutSize`, the connected non-bipartite parameter bounds, partially
labeled graphs with joint and conditional homomorphism counts (`PartLabeledGraph`, `JointHom`,
`jointHomCount`, `condHomCount`, `LabelSubgraph`), rooted homomorphism counts (`rootedHomCount`),
and the base labeled building blocks (`singleVertex`, `disconnectedPair`, `ofRooted`) from Nikola
Spasić, "A note on forcing triples with no forcing pairs" (`arXiv:2312.05969v1`), under standard
Lean axioms.

## Main declarations

- **Graph parameters and connected non-bipartite bounds**:
  `instFintypeSimpleGraphHom`, `vertexCount`, `edgeCount`, `two_mul_edgeCount_eq_card_dart`,
  `maxCutSize_le_edgeCount`, `maxCutSize_eq_edgeCount_iff_isBipartite`,
  `maxCutSize_lt_edgeCount_iff_not_isBipartite`, `maxCutSize_lt_edgeCount_of_not_isBipartite`,
  `three_le_vertexCount_of_connected_not_isBipartite`,
  `vertexCount_le_edgeCount_of_connected_not_isBipartite`,
  `three_le_chromaticNumber_of_not_isBipartite`.
- **Partially labeled graphs and joint/conditional homomorphism counts**:
  `PartLabeledGraph`, `JointHom`, `jointHomCount`, `condHomCount`,
  `jointHomCount_eq_sum_condHomCount`, `LabelSubgraph`, `card_hom_eq_jointHomCount`,
  `card_hom_eq_sum_condHomCount`.
- **Rooted homomorphism counts and base labeled graphs**:
  `rootedHomCount`, `sum_rootedHomCount_eq_card_hom`, `rootedHomCount_le_pow`,
  `singleVertex`, `disconnectedPair`, `ofRooted`, `card_singleVertex_hom`,
  `card_disconnectedPair_hom`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 2: graph parameters `n(F)`, `m(F)`, `b(F)`
  (`SimpleGraph.maxCutSize`), connected non-bipartite bounds, joint copies `#\{F_1, F_2\}`,
  conditional counts `#\{F_1 \mid F_2\}`, and total homomorphism decompositions.
- Section 3: base labeled graphs `v` (`singleVertex`),
  `\overline{e}` (`disconnectedPair`), and rooted labeling `ofRooted`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2312_05969

/-- Scoped finite-type instance on homomorphisms between finite simple graphs. -/
noncomputable scoped instance instFintypeSimpleGraphHom {U W : Type*} [Fintype U] [Fintype W]
    (H : SimpleGraph U) (G : SimpleGraph W) : Fintype (H →g G) := by
  classical
  exact Fintype.ofInjective (fun f : H →g G ↦ (f : U → W)) RelHom.coe_fn_injective

/-! ### 1. Graph Parameters `vertexCount`, `edgeCount`, `maxCutSize` and Non-Bipartite Bounds -/

section Parameters

/-- The number of vertices $n(F) = |V(F)|$ of a finite simple graph $F$. -/
noncomputable def vertexCount {V : Type*} (_ : SimpleGraph V) : ℕ := Nat.card V

/-- Definitional expansion of `vertexCount`. -/
theorem vertexCount_def {V : Type*} (F : SimpleGraph V) :
    vertexCount F = Nat.card V := by rfl

/-- For a `Fintype` vertex set, `vertexCount F` simplifies to `Fintype.card V`. -/
@[simp, grind =]
theorem vertexCount_eq_card {V : Type*} [Fintype V] (F : SimpleGraph V) :
    vertexCount F = Fintype.card V :=
  Nat.card_eq_fintype_card

/-- Isomorphic simple graphs have the same vertex count. -/
theorem Iso.vertexCount_eq {V W : Type*} {F : SimpleGraph V}
    {G : SimpleGraph W} (e : F ≃g G) : vertexCount F = vertexCount G :=
  Nat.card_congr e.toEquiv

/-- The number of edges $m(F) = |E(F)|$ of a finite simple graph $F$. -/
noncomputable def edgeCount {V : Type*} (F : SimpleGraph V) : ℕ := F.edgeSet.ncard

/-- Definitional expansion of `edgeCount`. -/
theorem edgeCount_def {V : Type*} (F : SimpleGraph V) :
    edgeCount F = F.edgeSet.ncard := by rfl

/-- For decidable adjacency, `edgeCount F` equals `F.edgeFinset.card`. -/
@[simp, grind =]
theorem edgeCount_eq_card_edgeFinset {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] : edgeCount F = F.edgeFinset.card := by
  rw [edgeCount_def, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- Twice the edge count of a finite simple graph equals its dart cardinality. -/
theorem two_mul_edgeCount_eq_card_dart {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] : 2 * edgeCount F = Fintype.card F.Dart := by
  rw [edgeCount_eq_card_edgeFinset, SimpleGraph.dart_card_eq_twice_card_edges]

/-- Isomorphic simple graphs have the same edge count. -/
theorem Iso.edgeCount_eq {V W : Type*} {F : SimpleGraph V}
    {G : SimpleGraph W} (e : F ≃g G) : edgeCount F = edgeCount G := by
  rw [edgeCount_def, edgeCount_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

/-- Monotonicity of `edgeCount` with respect to spanning subgraph inclusion. -/
theorem edgeCount_mono {V : Type*} [Finite V] {H F : SimpleGraph V} (h : H ≤ F) :
    edgeCount H ≤ edgeCount F := by
  rw [edgeCount_def, edgeCount_def]
  exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono h)

/-- The maximum cut `F.maxCutSize` of a finite simple graph never exceeds its `edgeCount`. -/
theorem maxCutSize_le_edgeCount {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] : F.maxCutSize ≤ edgeCount F := by
  rw [edgeCount_eq_card_edgeFinset]
  exact F.maxCutSize_le_card_edgeFinset

/-- A finite simple graph satisfies `F.maxCutSize = edgeCount F` if and only if it is
bipartite. -/
theorem maxCutSize_eq_edgeCount_iff_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] : F.maxCutSize = edgeCount F ↔ F.IsBipartite := by
  rw [edgeCount_eq_card_edgeFinset, ← F.bipartiteDist_eq_zero_iff_isBipartite]
  have hadd := F.bipartiteDist_add_maxCutSize
  omega

/-- A finite simple graph satisfies `F.maxCutSize < edgeCount F` if and only if it is not
bipartite. -/
theorem maxCutSize_lt_edgeCount_iff_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] :
    F.maxCutSize < edgeCount F ↔ ¬ F.IsBipartite := by
  rw [← maxCutSize_eq_edgeCount_iff_isBipartite]
  have := maxCutSize_le_edgeCount F
  omega

/-- Every non-bipartite finite simple graph satisfies `T.maxCutSize < edgeCount T`. -/
theorem maxCutSize_lt_edgeCount_of_not_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hnbip : ¬ T.IsBipartite) :
    T.maxCutSize < edgeCount T :=
  (maxCutSize_lt_edgeCount_iff_not_isBipartite T).mpr hnbip

/-- Every non-bipartite connected finite simple graph has at least $3$ vertices. -/
theorem three_le_vertexCount_of_connected_not_isBipartite {V : Type*} [Finite V]
    {T : SimpleGraph V} (_ : T.Connected) (hnbip : ¬ T.IsBipartite) : 3 ≤ vertexCount T := by
  have : Fintype V := Fintype.ofFinite V
  by_contra hlt; apply hnbip
  have hle : Fintype.card V ≤ 2 := by rw [vertexCount_eq_card] at hlt; omega
  exact (SimpleGraph.IsAcyclic.of_card_le_two
    (by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hle)).isBipartite

/-- Every connected non-bipartite finite simple graph satisfies `vertexCount T ≤ edgeCount T`. -/
theorem vertexCount_le_edgeCount_of_connected_not_isBipartite {V : Type*} [Finite V]
    {T : SimpleGraph V} (hconn : T.Connected) (hnbip : ¬ T.IsBipartite) :
    vertexCount T ≤ edgeCount T := by
  have : Fintype V := Fintype.ofFinite V
  by_contra hlt; apply hnbip
  rw [vertexCount_eq_card, edgeCount_def] at hlt
  have hmin : Fintype.card V ≤ T.edgeSet.ncard + 1 := by
    simpa [Nat.card_eq_fintype_card] using hconn.card_vert_le_card_edgeSet_add_one
  refine (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩).isBipartite
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; omega

/-- Every non-bipartite finite simple graph has chromatic number at least $3$. -/
theorem three_le_chromaticNumber_of_not_isBipartite {V : Type*} {T : SimpleGraph V}
    (hnbip : ¬ T.IsBipartite) : 3 ≤ T.chromaticNumber := by
  rw [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite] at hnbip
  exact Order.add_one_le_of_lt (not_le.mp hnbip)

end Parameters

/-! ### 2. Partially Labeled Graphs, Joint & Conditional Homomorphism Counts -/

section PartLabeled

/-- A simple graph on vertex type `V` equipped with a partial vertex labeling by natural numbers
such that distinct natural numbers never label the same vertex. -/
structure PartLabeledGraph (V : Type*) where
  /-- The underlying simple graph on `V`. -/
  graph : SimpleGraph V
  /-- Partial assignment from natural-number labels to vertices. -/
  label : ℕ → Option V
  /-- Distinct natural numbers never label the same vertex. -/
  label_injective : ∀ ⦃i j : ℕ⦄ ⦃u : V⦄, label i = some u → label j = some u → i = j

/-- Joint homomorphisms from two partially labeled graphs $F_1, F_2$ into $G$: pairs of graph
homomorphisms $(\varphi_1, \varphi_2)$ agreeing on vertices carrying the same natural-number
label. -/
def JointHom {V₁ V₂ W : Type*} (F₁ : PartLabeledGraph V₁) (F₂ : PartLabeledGraph V₂)
    (G : SimpleGraph W) : Type _ :=
  {p : (F₁.graph →g G) × (F₂.graph →g G) //
    ∀ ⦃i : ℕ⦄ ⦃u₁ : V₁⦄ ⦃u₂ : V₂⦄, F₁.label i = some u₁ → F₂.label i = some u₂ → p.1 u₁ = p.2 u₂}

/-- Number of joint homomorphisms $\#\{F_1, F_2\}$ from $F_1$ and $F_2$ into $G$. -/
noncomputable def jointHomCount {V₁ V₂ W : Type*} (F₁ : PartLabeledGraph V₁)
    (F₂ : PartLabeledGraph V₂) (G : SimpleGraph W) : ℕ :=
  Nat.card (JointHom F₁ F₂ G)

/-- Definitional expansion of `jointHomCount`. -/
theorem jointHomCount_def {V₁ V₂ W : Type*} (F₁ : PartLabeledGraph V₁)
    (F₂ : PartLabeledGraph V₂) (G : SimpleGraph W) :
    jointHomCount F₁ F₂ G = Nat.card (JointHom F₁ F₂ G) := by rfl

/-- Conditional homomorphism count $\#\{F_1 \mid F_2\}(\psi)$: the number of homomorphisms
$\varphi_1 : F_1 \to G$ agreeing with a fixed $\psi : F_2 \to G$ on all shared labels. -/
noncomputable def condHomCount {V₁ V₂ W : Type*} (F₁ : PartLabeledGraph V₁)
    (F₂ : PartLabeledGraph V₂) (G : SimpleGraph W) (ψ : F₂.graph →g G) : ℕ :=
  Nat.card {φ₁ : F₁.graph →g G //
    ∀ ⦃i : ℕ⦄ ⦃u₁ : V₁⦄ ⦃u₂ : V₂⦄, F₁.label i = some u₁ → F₂.label i = some u₂ → φ₁ u₁ = ψ u₂}

/-- Definitional expansion of `condHomCount`. -/
theorem condHomCount_def {V₁ V₂ W : Type*} (F₁ : PartLabeledGraph V₁)
    (F₂ : PartLabeledGraph V₂) (G : SimpleGraph W) (ψ : F₂.graph →g G) :
    condHomCount F₁ F₂ G ψ = Nat.card {φ₁ : F₁.graph →g G //
      ∀ ⦃i : ℕ⦄ ⦃u₁ : V₁⦄ ⦃u₂ : V₂⦄, F₁.label i = some u₁ → F₂.label i = some u₂ →
        φ₁ u₁ = ψ u₂} := by rfl

/-- Law of total homomorphism count:
$\#\{F_1, F_2\} = \sum_{\psi : F_2 \to G} \#\{F_1 \mid F_2\}$. -/
theorem jointHomCount_eq_sum_condHomCount {V₁ V₂ W : Type*} [Finite V₁] [Fintype V₂] [Fintype W]
    (F₁ : PartLabeledGraph V₁) (F₂ : PartLabeledGraph V₂) (G : SimpleGraph W) :
    jointHomCount F₁ F₂ G = ∑ ψ : F₂.graph →g G, condHomCount F₁ F₂ G ψ := by
  have := Fintype.ofFinite V₁
  let e : JointHom F₁ F₂ G ≃
      Σ ψ : F₂.graph →g G, {φ₁ : F₁.graph →g G //
        ∀ ⦃i : ℕ⦄ ⦃u₁ : V₁⦄ ⦃u₂ : V₂⦄, F₁.label i = some u₁ → F₂.label i = some u₂ →
          φ₁ u₁ = ψ u₂} :=
    { toFun := fun p ↦ ⟨p.1.2, p.1.1, p.2⟩
      invFun := fun q ↦ ⟨(q.2.1, q.1), q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [jointHomCount_def, Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun ψ _ ↦ (condHomCount_def F₁ F₂ G ψ).symm

/-- A label-respecting inclusion of a fully labeled graph $H$ into $F$, given by a graph
homomorphism $\iota : H \to F$ preserving all labels of $H$ where every vertex of $H$ carries a
label. -/
structure LabelSubgraph {U V : Type*} (H : PartLabeledGraph U) (F : PartLabeledGraph V) where
  /-- Underlying graph homomorphism from `H` into `F`. -/
  toHom : H.graph →g F.graph
  /-- Every label assigned in `H` is assigned to the image vertex in `F`. -/
  map_label : ∀ ⦃i : ℕ⦄ ⦃u : U⦄, H.label i = some u → F.label i = some (toHom u)
  /-- Every vertex of `H` carries some natural-number label. -/
  every_labeled : ∀ u : U, ∃ i : ℕ, H.label i = some u

/-- Under a label-respecting inclusion $\iota : H \to F$, any vertex of $F$ carrying the same
label as $u \in V(H)$ must equal $\iota(u)$. -/
theorem LabelSubgraph.eq_toHom_of_label {U V : Type*} {H : PartLabeledGraph U}
    {F : PartLabeledGraph V} (s : LabelSubgraph H F) {i : ℕ} {v : V} {u : U}
    (hF : F.label i = some v) (hH : H.label i = some u) : v = s.toHom u :=
  Option.some.inj (hF.symm.trans (s.map_label hH))

/-- When $H$ admits a label-respecting inclusion into $F$, the homomorphism count of $F$ into $G$
equals the joint homomorphism count $\#\{F, H\}$. -/
theorem card_hom_eq_jointHomCount {U V W : Type*} {H : PartLabeledGraph U}
    {F : PartLabeledGraph V} (s : LabelSubgraph H F) (G : SimpleGraph W) :
    Nat.card (F.graph →g G) = jointHomCount F H G := by
  rw [jointHomCount_def]
  refine Nat.card_congr
    { toFun := fun φ ↦ ⟨(φ, φ.comp s.toHom), fun i u₁ u₂ hF hH ↦ by
        rw [s.eq_toHom_of_label hF hH]; rfl⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (by
        ext u; obtain ⟨i, hi⟩ := s.every_labeled u; exact p.2 (s.map_label hi) hi)) }

/-- When $H$ admits a label-respecting inclusion into $F$, the homomorphism count of $F$ into a
finite graph $G$ decomposes as $\sum_{\psi : H \to G} \#\{F \mid H\}(\psi)$. -/
theorem card_hom_eq_sum_condHomCount {U V W : Type*} [Fintype U] [Finite V] [Fintype W]
    {H : PartLabeledGraph U} {F : PartLabeledGraph V} (s : LabelSubgraph H F)
    (G : SimpleGraph W) :
    Nat.card (F.graph →g G) = ∑ ψ : H.graph →g G, condHomCount F H G ψ := by
  rw [card_hom_eq_jointHomCount s G, jointHomCount_eq_sum_condHomCount]

end PartLabeled

/-! ### 3. Rooted Homomorphism Counts and Base Labeled Graphs -/

section RootedAndBase

/-- Rooted homomorphism count: number of homomorphisms $\varphi : F \to G$ sending
$v_0 \mapsto x$. -/
noncomputable def rootedHomCount {V W : Type*} (F : SimpleGraph V)
    (v₀ : V) (G : SimpleGraph W) (x : W) : ℕ :=
  Nat.card {φ : F →g G // φ v₀ = x}

/-- Definitional expansion of `rootedHomCount`. -/
theorem rootedHomCount_def {V W : Type*} (F : SimpleGraph V)
    (v₀ : V) (G : SimpleGraph W) (x : W) :
    rootedHomCount F v₀ G x = Nat.card {φ : F →g G // φ v₀ = x} := by rfl

/-- Summing rooted homomorphism counts over all target vertices recovers the total homomorphism
count. -/
theorem sum_rootedHomCount_eq_card_hom {V W : Type*} [Finite V] [Fintype W] (F : SimpleGraph V)
    (v₀ : V) (G : SimpleGraph W) :
    ∑ x : W, rootedHomCount F v₀ G x = Nat.card (F →g G) := by
  have := Fintype.ofFinite V
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun φ : F →g G ↦ φ v₀)), Nat.card_sigma]
  refine Finset.sum_congr rfl fun x _ ↦ (rootedHomCount_def F v₀ G x).symm

/-- Trivial upper bound on `rootedHomCount`: fixing $\varphi(v_0) = x$ leaves at most
$|W|^{|V| - 1}$ choices for the remaining vertices. -/
theorem rootedHomCount_le_pow {V W : Type*} [Fintype V] [Fintype W] (F : SimpleGraph V)
    (v₀ : V) (G : SimpleGraph W) (x : W) :
    rootedHomCount F v₀ G x ≤ Fintype.card W ^ (Fintype.card V - 1) := by
  classical
  rw [rootedHomCount_def, Nat.card_eq_fintype_card]
  let restrict : {φ : F →g G // φ v₀ = x} → ({u : V // u ≠ v₀} → W) :=
    fun φ u ↦ φ.1 u.1
  have hinj : Function.Injective restrict := by
    intro φ₁ φ₂ h
    apply Subtype.ext; ext u
    by_cases hu : u = v₀
    · subst hu; exact φ₁.2.trans φ₂.2.symm
    · exact congrFun h ⟨u, hu⟩
  have hle := Fintype.card_le_of_injective restrict hinj
  have hsub : Fintype.card {u : V // u ≠ v₀} = Fintype.card V - 1 := by
    have hc := Fintype.card_subtype_compl (fun u : V ↦ u = v₀)
    have h1 : Fintype.card {u : V // u = v₀} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨v₀, rfl⟩, fun ⟨_, hu⟩ ↦ Subtype.ext hu⟩
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    change Fintype.card {u : V // ¬ u = v₀} = _
    omega
  simpa [Fintype.card_fun, hsub] using hle

/-- Single-vertex partially labeled graph $v$ with its sole vertex labeled $0$. -/
def singleVertex : PartLabeledGraph (Fin 1) where
  graph := ⊥
  label i := if i = 0 then some 0 else none
  label_injective := by
    intro i j _ hi hj; split_ifs at hi hj with hi0 hj0; exact hi0.trans hj0.symm

/-- Underlying graph of `singleVertex`. -/
@[simp]
theorem singleVertex_graph : singleVertex.graph = (⊥ : SimpleGraph (Fin 1)) := by rfl

/-- Label `0` of `singleVertex` is `some 0`. -/
theorem singleVertex_label_zero : singleVertex.label 0 = some 0 := by rfl

/-- Evaluation of `singleVertex.label` at any label index `i`. -/
@[simp]
theorem singleVertex_label_apply (i : ℕ) :
    singleVertex.label i = if i = 0 then some (0 : Fin 1) else none := by rfl

/-- Disconnected pair $\overline{e}$ of two vertices labeled $1$ and $2$. -/
def disconnectedPair : PartLabeledGraph (Fin 2) where
  graph := ⊥
  label i := if i = 1 then some 0 else if i = 2 then some 1 else none
  label_injective := by
    intro i j u hi hj
    split_ifs at hi with hi1 hi2 <;> split_ifs at hj with hj1 hj2
    · exact hi1.trans hj1.symm
    · exfalso; have h01 : (0 : Fin 2) = 1 := (Option.some.inj hi).trans (Option.some.inj hj).symm
      exact absurd h01 (by decide)
    · exfalso; have h10 : (1 : Fin 2) = 0 := (Option.some.inj hi).trans (Option.some.inj hj).symm
      exact absurd h10 (by decide)
    · exact hi2.trans hj2.symm

/-- Underlying graph of `disconnectedPair`. -/
@[simp]
theorem disconnectedPair_graph : disconnectedPair.graph = (⊥ : SimpleGraph (Fin 2)) := by rfl

/-- Evaluation of `disconnectedPair.label` at any label index `i`. -/
@[simp]
theorem disconnectedPair_label_apply (i : ℕ) :
    disconnectedPair.label i = if i = 1 then some (0 : Fin 2) else
      if i = 2 then some 1 else none := by rfl

/-- Partially labeled graph obtained from a rooted graph $(T, v_0)$ by labeling $v_0$ with $0$ and
leaving all other vertices unlabeled. -/
def ofRooted {V : Type*} (T : SimpleGraph V) (v₀ : V) : PartLabeledGraph V where
  graph := T
  label i := if i = 0 then some v₀ else none
  label_injective := by
    intro i j _ hi hj; split_ifs at hi hj with hi0 hj0; exact hi0.trans hj0.symm

/-- Underlying graph of `ofRooted T v₀`. -/
@[simp]
theorem ofRooted_graph {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    (ofRooted T v₀).graph = T := by rfl

/-- Decidable adjacency instance on `(ofRooted T v₀).graph`. -/
instance instDecidableRelOfRooted {V : Type*} (T : SimpleGraph V) [DecidableRel T.Adj]
    (v₀ : V) : DecidableRel (ofRooted T v₀).graph.Adj :=
  fun x y ↦ decidable_of_iff (T.Adj x y)
    (iff_of_eq (congrFun (congrFun (congrArg SimpleGraph.Adj (ofRooted_graph T v₀)) x) y)).symm

/-- Label `0` of `ofRooted T v₀` is `some v₀`. -/
theorem ofRooted_label_zero {V : Type*} (T : SimpleGraph V) (v₀ : V) :
    (ofRooted T v₀).label 0 = some v₀ := by rfl

/-- Evaluation of `(ofRooted T v₀).label` at any label index `i`. -/
@[simp]
theorem ofRooted_label_apply {V : Type*} (T : SimpleGraph V) (v₀ : V) (i : ℕ) :
    (ofRooted T v₀).label i = if i = 0 then some v₀ else none := by rfl

/-- Homomorphisms from `singleVertex.graph` into `G` correspond bijectively to vertices of `G`. -/
theorem card_singleVertex_hom {W : Type*} [Fintype W] (G : SimpleGraph W) :
    Nat.card (singleVertex.graph →g G) = Fintype.card W := by
  rw [singleVertex_graph, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ ↦ φ 0
      invFun := fun x ↦ ⟨fun _ ↦ x, fun {_ _} h ↦ False.elim h⟩
      left_inv := fun φ ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl }

/-- Homomorphisms from `disconnectedPair.graph` into `G` correspond bijectively to ordered pairs
of vertices of `G`. -/
theorem card_disconnectedPair_hom {W : Type*} [Fintype W] (G : SimpleGraph W) :
    Nat.card (disconnectedPair.graph →g G) = Fintype.card W ^ 2 := by
  rw [disconnectedPair_graph, sq, ← Nat.card_eq_fintype_card, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun φ ↦ (φ 0, φ 1)
      invFun := fun p ↦ ⟨fun j ↦ if j = 0 then p.1 else p.2, fun {_ _} h ↦ False.elim h⟩
      left_inv := fun φ ↦ by ext j; fin_cases j <;> rfl
      right_inv := fun _ ↦ rfl }

end RootedAndBase

end Papers.arxiv_2312_05969
