module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wieser, "Multiple-inheritance hazards
   in dependently-typed algebraic hierarchies", arXiv:2306.00617,
   https://arxiv.org/abs/2306.00617. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00617.CoercionCoherence

/-!
# The 8-Class Cube Hierarchy, Spanning-Tree Parity Impossibility, and Sharpness Analysis (§4.3)

Formalizes the 8-class algebraic cube hierarchy (`NonUnitalNonAssocSemiring` through `Ring`)
from Section 4.3 and Figure 4 of Eric Wieser, *"Multiple-inheritance hazards in
dependently-typed algebraic hierarchies"* (`arXiv:2306.00617`, `paper.md:308-320`).

## Main definitions

* `CubeNode`, `CubeField`, `cubeDAG`: The 8-vertex 3-cube inheritance DAG (`nu` = `non_unital`,
  `na` = `non_assoc`).
* `CubeFace`: A 4-vertex square `(top; mid₁, mid₂; bot)` in `cubeDAG`.
* `LastSegmentCoherent`: The paper's §4.3 last-segment rule (`paper.md:312`): both edges into
  `bot` are preferred or both are non-preferred.
* `ExtensionStableCoherent`: Strengthening requiring every face to remain $\iota$-coherent
  regardless of which middle class an arbitrary future derived class prefers.
* `cubeBadLayout`: A concrete inadequate spanning tree exhibiting a non-$\iota$-commuting red
  square as in Fig. 4.
* `cubeWitnessLayout`: A spanning tree of the standalone 8-node cube satisfying `SubtreeConvex`
  and `IotaCoherent` without $\eta$, while violating `LastSegmentCoherent` on one top face.

## Main results

* `cube_no_lastSegmentCoherent_spanningTree`: **Parity Impossibility Theorem (§4.3, Fig. 4)**:
  No spanning in-arborescence of the 8-node cube satisfies `LastSegmentCoherent` on all faces.
* `cube_no_extensionStable_spanningTree`: No spanning in-arborescence of the 8-node cube
  satisfies `ExtensionStableCoherent` across all faces.
* `cubeBadLayout_faceNuSemiring_not_iotaEqv`: Concrete non-commuting square witnessing Fig. 4.
* `cube_flatHack_iotaCoherent`: Inserting a `flat_hack` root yields an $\iota$-coherent layout
  on the cube (§4.3, `paper.md:314-315`).
* `cube_exists_betaIota_coherent_spanningTree`, `lastSegment_not_necessary_for_iotaCoherence`,
  `lastSegment_not_sufficient_for_iotaCoherence`: Sharpness counterexamples (discussed in
  `README.md ## Formalization Notes`) proving that the simplified "last segments" criterion
  of §4.3 (`paper.md:312`) is neither necessary nor sufficient for standalone $\iota$-coherence
  without $\eta$, while remaining exact for extension-stable face coherence on `cubeDAG`.
-/

public section

namespace Papers.arxiv_2306_00617

/-! ### The 8-vertex algebraic cube of Fig. 4 -/

/-- The eight algebraic typeclasses forming the 3-cube of Fig. 4 (`paper.md:314-320`),
parameterized by three orthogonal properties: associativity (removing `na`), unitality
(removing `nu`), and additive inverses (`ring` vs `semiring`). -/
inductive CubeNode : Type
  /-- `non_unital_non_assoc_semiring` `(0, 0, 0)` -/
  | nuNaSemiring
  /-- `non_unital_semiring` `(1, 0, 0)` -/
  | nuSemiring
  /-- `non_assoc_semiring` `(0, 1, 0)` -/
  | naSemiring
  /-- `non_unital_non_assoc_ring` `(0, 0, 1)` -/
  | nuNaRing
  /-- `semiring` `(1, 1, 0)` -/
  | semiring
  /-- `non_unital_ring` `(1, 0, 1)` -/
  | nuRing
  /-- `non_assoc_ring` `(0, 1, 1)` -/
  | naRing
  /-- `ring` `(1, 1, 1)` -/
  | ring
  deriving DecidableEq

/-- Primitive fields of the 8-node algebraic cube hierarchy. -/
inductive CubeField : Type
  /-- Additive zero. -/
  | zero
  /-- Addition. -/
  | add
  /-- Multiplication. -/
  | mul
  /-- Associativity witness / field distinguishing `nu_semiring` from `nu_na_semiring`. -/
  | mulAssoc
  /-- Multiplicative identity `one`. -/
  | one
  /-- Additive negation `neg`. -/
  | neg
  deriving DecidableEq

/-- Hamming weight (rank) of each vertex in the 3-cube. -/
@[expose]
def CubeNode.rank : CubeNode → ℕ
  | .nuNaSemiring => 0
  | .nuSemiring => 1
  | .naSemiring => 1
  | .nuNaRing => 1
  | .semiring => 2
  | .nuRing => 2
  | .naRing => 2
  | .ring => 3

/-- The 12 directed edges of the 3-cube (dropping exactly one of the three properties). -/
@[expose]
def cubeEdge : CubeNode → CubeNode → Prop
  | .nuSemiring, .nuNaSemiring => True
  | .naSemiring, .nuNaSemiring => True
  | .nuNaRing, .nuNaSemiring => True
  | .semiring, .nuSemiring => True
  | .semiring, .naSemiring => True
  | .nuRing, .nuSemiring => True
  | .nuRing, .nuNaRing => True
  | .naRing, .naSemiring => True
  | .naRing, .nuNaRing => True
  | .ring, .semiring => True
  | .ring, .nuRing => True
  | .ring, .naRing => True
  | _, _ => False

/-- Every edge in the 3-cube strictly decreases Hamming weight. -/
theorem cubeEdge_rank_lt {u v : CubeNode} (h : cubeEdge u v) : v.rank < u.rank := by
  cases u <;> cases v <;> simp [cubeEdge, CubeNode.rank] at h ⊢

/-- Primitive fields carried by each class in the 3-cube. -/
@[expose]
def cubeFields : CubeNode → List CubeField
  | .nuNaSemiring => [.zero, .add, .mul]
  | .nuSemiring => [.zero, .add, .mul, .mulAssoc]
  | .naSemiring => [.zero, .add, .mul, .one]
  | .nuNaRing => [.zero, .add, .mul, .neg]
  | .semiring => [.zero, .add, .mul, .mulAssoc, .one]
  | .nuRing => [.zero, .add, .mul, .mulAssoc, .neg]
  | .naRing => [.zero, .add, .mul, .one, .neg]
  | .ring => [.zero, .add, .mul, .mulAssoc, .one, .neg]

/-- The 8-node algebraic cube inheritance DAG of Fig. 4 (`paper.md:314-320`). -/
@[expose]
def cubeDAG : InheritanceDAG CubeNode CubeField where
  edge := cubeEdge
  acyclic := Subrelation.wf (r := InvImage (· < ·) CubeNode.rank)
    (fun h ↦ cubeEdge_rank_lt h) (InvImage.wf CubeNode.rank Nat.lt_wfRel.wf)
  fields := cubeFields
  fields_nodup u := by cases u <;> decide
  fields_mono := by
    intro u v h f hf
    cases u <;> cases v <;> cases h <;> cases f <;> simp [cubeFields] at hf ⊢

/-! ### Faces of the 3-cube and the §4.3 Parity Impossibility Theorem -/

/-- A square face `(top; mid₁, mid₂; bot)` of `cubeDAG` consisting of two distinct 2-edge paths
`top → mid₁ → bot` and `top → mid₂ → bot`. -/
structure CubeFace where
  /-- Top vertex of the square. -/
  top : CubeNode
  /-- First intermediate vertex. -/
  mid₁ : CubeNode
  /-- Second intermediate vertex. -/
  mid₂ : CubeNode
  /-- Bottom vertex of the square. -/
  bot : CubeNode
  /-- Distinctness of the two intermediate vertices. -/
  mid_ne : mid₁ ≠ mid₂
  /-- Edge `top → mid₁`. -/
  edge_top_mid₁ : cubeDAG.edge top mid₁
  /-- Edge `mid₁ → bot`. -/
  edge_mid₁_bot : cubeDAG.edge mid₁ bot
  /-- Edge `top → mid₂`. -/
  edge_top_mid₂ : cubeDAG.edge top mid₂
  /-- Edge `mid₂ → bot`. -/
  edge_mid₂_bot : cubeDAG.edge mid₂ bot

/-- Top face 1: `(ring; semiring, nuRing; nuSemiring)`. -/
@[expose]
def faceNuSemiring : CubeFace where
  top := .ring
  mid₁ := .semiring
  mid₂ := .nuRing
  bot := .nuSemiring
  mid_ne := by decide
  edge_top_mid₁ := trivial
  edge_mid₁_bot := trivial
  edge_top_mid₂ := trivial
  edge_mid₂_bot := trivial

/-- Top face 2: `(ring; semiring, naRing; naSemiring)`. -/
@[expose]
def faceNaSemiring : CubeFace where
  top := .ring
  mid₁ := .semiring
  mid₂ := .naRing
  bot := .naSemiring
  mid_ne := by decide
  edge_top_mid₁ := trivial
  edge_mid₁_bot := trivial
  edge_top_mid₂ := trivial
  edge_mid₂_bot := trivial

/-- Top face 3: `(ring; nuRing, naRing; nuNaRing)`. -/
@[expose]
def faceNuNaRing : CubeFace where
  top := .ring
  mid₁ := .nuRing
  mid₂ := .naRing
  bot := .nuNaRing
  mid_ne := by decide
  edge_top_mid₁ := trivial
  edge_mid₁_bot := trivial
  edge_top_mid₂ := trivial
  edge_mid₂_bot := trivial

/-- Bottom face 1: `(semiring; nuSemiring, naSemiring; nuNaSemiring)`. -/
@[expose]
def faceSemiring : CubeFace where
  top := .semiring
  mid₁ := .nuSemiring
  mid₂ := .naSemiring
  bot := .nuNaSemiring
  mid_ne := by decide
  edge_top_mid₁ := trivial
  edge_mid₁_bot := trivial
  edge_top_mid₂ := trivial
  edge_mid₂_bot := trivial

/-- Bottom face 2: `(nuRing; nuSemiring, nuNaRing; nuNaSemiring)`. -/
@[expose]
def faceNuRing : CubeFace where
  top := .nuRing
  mid₁ := .nuSemiring
  mid₂ := .nuNaRing
  bot := .nuNaSemiring
  mid_ne := by decide
  edge_top_mid₁ := trivial
  edge_mid₁_bot := trivial
  edge_top_mid₂ := trivial
  edge_mid₂_bot := trivial

/-- Bottom face 3: `(naRing; naSemiring, nuNaRing; nuNaSemiring)`. -/
@[expose]
def faceNaRing : CubeFace where
  top := .naRing
  mid₁ := .naSemiring
  mid₂ := .nuNaRing
  bot := .nuNaSemiring
  mid_ne := by decide
  edge_top_mid₁ := trivial
  edge_mid₁_bot := trivial
  edge_top_mid₂ := trivial
  edge_mid₂_bot := trivial

/-- Section 4.3's last-segment coherence rule (`paper.md:312`): on a square face
`(top; mid₁, mid₂; bot)`, the two last segments `mid₁ → bot` and `mid₂ → bot` are either both
preferred or both non-preferred. -/
@[expose]
def LastSegmentCoherent (L : RecordLayout cubeDAG) (f : CubeFace) : Prop :=
  (L.prefParent f.mid₁ = some f.bot) ↔ (L.prefParent f.mid₂ = some f.bot)

private theorem prefParent_semiring_cases (L : RecordLayout cubeDAG)
    (hspan : L.IsSpanningTree .nuNaSemiring) :
    L.prefParent .semiring = some .nuSemiring ∨ L.prefParent .semiring = some .naSemiring := by
  rcases L.prefReachable_of_ne (hspan.2 .semiring) (by decide) with ⟨p, hp, _⟩
  have he : cubeEdge .semiring p := L.prefParent_edge hp
  cases p <;> simp [cubeEdge] at he
  · exact Or.inl hp
  · exact Or.inr hp

private theorem prefParent_nuRing_cases (L : RecordLayout cubeDAG)
    (hspan : L.IsSpanningTree .nuNaSemiring) :
    L.prefParent .nuRing = some .nuSemiring ∨ L.prefParent .nuRing = some .nuNaRing := by
  rcases L.prefReachable_of_ne (hspan.2 .nuRing) (by decide) with ⟨p, hp, _⟩
  have he : cubeEdge .nuRing p := L.prefParent_edge hp
  cases p <;> simp [cubeEdge] at he
  · exact Or.inl hp
  · exact Or.inr hp

private theorem prefParent_naRing_cases (L : RecordLayout cubeDAG)
    (hspan : L.IsSpanningTree .nuNaSemiring) :
    L.prefParent .naRing = some .naSemiring ∨ L.prefParent .naRing = some .nuNaRing := by
  rcases L.prefReachable_of_ne (hspan.2 .naRing) (by decide) with ⟨p, hp, _⟩
  have he : cubeEdge .naRing p := L.prefParent_edge hp
  cases p <;> simp [cubeEdge] at he
  · exact Or.inl hp
  · exact Or.inr hp

/-- **3-Cube Parity Impossibility Theorem (§4.3, Fig. 4, `paper.md:312-320`)**:
No spanning in-arborescence `L` of the 8-node algebraic cube satisfies the last-segment rule
(`LastSegmentCoherent`) on all faces simultaneously. In fact, at least one of the three top
faces (`faceNuSemiring`, `faceNaSemiring`, `faceNuNaRing`) must fail. -/
theorem cube_no_lastSegmentCoherent_spanningTree (L : RecordLayout cubeDAG)
    (hspan : L.IsSpanningTree .nuNaSemiring) :
    ∃ f : CubeFace, ¬ LastSegmentCoherent L f := by
  by_contra hall
  push Not at hall
  have h1 : LastSegmentCoherent L faceNuSemiring := hall faceNuSemiring
  have h2 : LastSegmentCoherent L faceNaSemiring := hall faceNaSemiring
  have h3 : LastSegmentCoherent L faceNuNaRing := hall faceNuNaRing
  simp only [LastSegmentCoherent, faceNuSemiring, faceNaSemiring, faceNuNaRing] at h1 h2 h3
  rcases prefParent_semiring_cases L hspan with hs | hs <;>
  rcases prefParent_nuRing_cases L hspan with hnu | hnu <;>
  rcases prefParent_naRing_cases L hspan with hna | hna <;>
  simp_all

/-- Extension-stable face coherence: a face `(top; mid₁, mid₂; bot)` is extension-stably
$\iota$-coherent under `L` if extending the hierarchy with a derived class preferring `mid₁`
AND a derived class preferring `mid₂` both preserve `SubtreeConvex` at `bot` (equivalently,
whenever either `mid_i` reaches `bot` along preferred edges, so does the other). -/
@[expose]
def ExtensionStableFace (L : RecordLayout cubeDAG) (f : CubeFace) : Prop :=
  L.PrefReachable f.mid₁ f.bot ↔ L.PrefReachable f.mid₂ f.bot

private theorem cubeDAG_rank_le_of_reachable {u v : CubeNode} (h : cubeDAG.Reachable u v) :
    v.rank ≤ u.rank := by
  induction h with
  | refl => exact le_rfl
  | @tail b c _ hbc ih => exact le_trans (Nat.le_of_lt (cubeEdge_rank_lt hbc)) ih

private theorem prefReachable_rank_two_one_iff (L : RecordLayout cubeDAG)
    {u v : CubeNode} (hu : u.rank = 2) (hv : v.rank = 1) :
    L.PrefReachable u v ↔ L.prefParent u = some v := by
  constructor
  · intro h
    have hne : u ≠ v := fun heq ↦ by subst heq; omega
    rcases L.prefReachable_of_ne h hne with ⟨p, hp, hpv⟩
    have hlt : p.rank < u.rank := cubeEdge_rank_lt (L.prefParent_edge hp)
    have hpeq : p = v := by
      by_contra hne'
      rcases L.prefReachable_of_ne hpv hne' with ⟨q, hq, hqv⟩
      have hlt2 : q.rank < p.rank := cubeEdge_rank_lt (L.prefParent_edge hq)
      have hle2 : v.rank ≤ q.rank := cubeDAG_rank_le_of_reachable (L.reachable_of_prefReachable hqv)
      omega
    subst hpeq
    exact hp
  · intro hp
    exact Relation.ReflTransGen.single hp

/-- **Extension-Stable 3-Cube Impossibility Theorem (§4.3, Fig. 4)**:
No spanning in-arborescence of the 8-node algebraic cube satisfies `ExtensionStableFace` on
all faces (because on the three top faces, `ExtensionStableFace` coincides with
`LastSegmentCoherent`). -/
theorem cube_no_extensionStable_spanningTree (L : RecordLayout cubeDAG)
    (hspan : L.IsSpanningTree .nuNaSemiring) :
    ∃ f : CubeFace, ¬ ExtensionStableFace L f := by
  rcases cube_no_lastSegmentCoherent_spanningTree L hspan with ⟨f, hf⟩
  by_contra hall
  push Not at hall
  have h1 : LastSegmentCoherent L faceNuSemiring := by
    have he := hall faceNuSemiring
    simp only [ExtensionStableFace, faceNuSemiring] at he
    rw [prefReachable_rank_two_one_iff L rfl rfl,
      prefReachable_rank_two_one_iff L rfl rfl] at he
    exact he
  have h2 : LastSegmentCoherent L faceNaSemiring := by
    have he := hall faceNaSemiring
    simp only [ExtensionStableFace, faceNaSemiring] at he
    rw [prefReachable_rank_two_one_iff L rfl rfl,
      prefReachable_rank_two_one_iff L rfl rfl] at he
    exact he
  have h3 : LastSegmentCoherent L faceNuNaRing := by
    have he := hall faceNuNaRing
    simp only [ExtensionStableFace, faceNuNaRing] at he
    rw [prefReachable_rank_two_one_iff L rfl rfl,
      prefReachable_rank_two_one_iff L rfl rfl] at he
    exact he
  simp only [LastSegmentCoherent, faceNuSemiring, faceNaSemiring, faceNuNaRing] at h1 h2 h3
  rcases prefParent_semiring_cases L hspan with hs | hs <;>
  rcases prefParent_nuRing_cases L hspan with hnu | hnu <;>
  rcases prefParent_naRing_cases L hspan with hna | hna <;>
  simp_all

/-- **`flat_hack` Resolution on the 3-Cube (§4.3, `paper.md:314-315`)**:
Adjoining a `flat_hack` root makes all paths in the 3-cube $\iota$-coherent without $\eta$. -/
theorem cube_flatHack_iotaCoherent : (flatHackLayout cubeDAG).IotaCoherent :=
  flatHack_iotaCoherent cubeDAG

/-! ### Explicit Fig. 4 Inadequate Spanning Tree -/

/-- An inadequate spanning tree on `cubeDAG` illustrating Fig. 4:
`ring → semiring → nuSemiring → nuNaSemiring`, `nuRing → nuNaRing → nuNaSemiring`,
`naRing → naSemiring → nuNaSemiring`. Here `faceNuSemiring` is a non-commuting square. -/
@[expose]
def cubeBadLayout : RecordLayout cubeDAG where
  prefParent
    | .nuNaSemiring => none
    | .nuSemiring => some .nuNaSemiring
    | .naSemiring => some .nuNaSemiring
    | .nuNaRing => some .nuNaSemiring
    | .semiring => some .nuSemiring
    | .nuRing => some .nuNaRing
    | .naRing => some .naSemiring
    | .ring => some .semiring
  prefParent_edge := by
    intro u p h
    cases u <;> cases h <;> trivial

/-- `cubeBadLayout` is not $\iota$-coherent without structure $\eta$ (modeling the red
non-commuting square in Fig. 4). -/
theorem cubeBadLayout_not_iotaCoherent : ¬ cubeBadLayout.IotaCoherent := by
  intro hcoh
  have hconv := cubeBadLayout.iotaCoherent_iff_subtreeConvex.mp hcoh
  have hbad : cubeBadLayout.PrefReachable .nuRing .nuSemiring :=
    hconv .ring .nuRing .nuSemiring
      (cubeDAG.reachable_of_edge (by trivial))
      (cubeDAG.reachable_of_edge (by trivial))
      (Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl))
  rw [prefReachable_rank_two_one_iff cubeBadLayout rfl rfl] at hbad
  cases hbad

/-! ### Formalization Note Counterexamples: Exact $\iota$-Coherence vs. Last-Segment Rule -/

/-- A concrete spanning in-arborescence of the isolated 8-node cube:
- `ring → semiring → nuSemiring → nuNaSemiring`
- `nuRing → nuSemiring`
- `naRing → naSemiring → nuNaSemiring`
- `nuNaRing → nuNaSemiring`.

This tree violates `LastSegmentCoherent` on `faceNaSemiring` (`semiring → naSemiring` is
non-preferred while `naRing → naSemiring` is preferred), yet satisfies `SubtreeConvex` and
hence makes EVERY pair of paths in `cubeDAG` $\iota$-convertible without structure $\eta$. -/
@[expose]
def cubeWitnessLayout : RecordLayout cubeDAG where
  prefParent
    | .nuNaSemiring => none
    | .nuSemiring => some .nuNaSemiring
    | .naSemiring => some .nuNaSemiring
    | .nuNaRing => some .nuNaSemiring
    | .semiring => some .nuSemiring
    | .nuRing => some .nuSemiring
    | .naRing => some .naSemiring
    | .ring => some .semiring
  prefParent_edge := by
    intro u p h
    cases u <;> cases h <;> trivial

/-- `cubeWitnessLayout` is a valid spanning in-arborescence rooted at `nuNaSemiring`. -/
theorem cubeWitnessLayout_isSpanningTree : cubeWitnessLayout.IsSpanningTree .nuNaSemiring := by
  refine ⟨rfl, fun u ↦ ?_⟩
  cases u with
  | nuNaSemiring => exact .refl
  | nuSemiring => exact Relation.ReflTransGen.single rfl
  | naSemiring => exact Relation.ReflTransGen.single rfl
  | nuNaRing => exact Relation.ReflTransGen.single rfl
  | semiring => exact Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  | nuRing => exact Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  | naRing => exact Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  | ring =>
    exact Relation.ReflTransGen.head rfl
      (Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl))

private theorem cubeWitness_prefReachable_singleton {u z : CubeNode}
    (hno : ∀ v : CubeNode, cubeWitnessLayout.prefParent v ≠ some z)
    (h : cubeWitnessLayout.PrefReachable u z) : u = z := by
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, _, hbz⟩
  · rfl
  · exact (hno b hbz).elim

private theorem cubeWitness_prefReachable_cases {u z : CubeNode}
    (h : cubeWitnessLayout.PrefReachable u z) (hz : z = .naSemiring) :
    u = .naSemiring ∨ u = .naRing := by
  subst hz
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨b, hub, hbz⟩
  · exact Or.inl rfl
  · cases b <;> cases hbz
    rcases Relation.ReflTransGen.cases_tail hub with rfl | ⟨c, _, hcb⟩
    · exact Or.inr rfl
    · cases c <;> cases hcb

/-- `cubeWitnessLayout` satisfies `SubtreeConvex` across all 8 vertices of `cubeDAG`. -/
theorem cubeWitnessLayout_subtreeConvex : cubeWitnessLayout.SubtreeConvex := by
  intro u w z huw hwz huz
  cases z with
  | nuNaSemiring => exact cubeWitnessLayout_isSpanningTree.2 w
  | nuSemiring =>
    cases w with
    | nuSemiring => exact .refl
    | semiring => exact Relation.ReflTransGen.single rfl
    | nuRing => exact Relation.ReflTransGen.single rfl
    | ring => exact Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
    | nuNaSemiring | naSemiring | nuNaRing | naRing =>
      exfalso
      have hfail : ∀ a : CubeNode, cubeDAG.Reachable a .nuSemiring →
          a = .nuSemiring ∨ a = .semiring ∨ a = .nuRing ∨ a = .ring := by
        intro a ha
        rcases Relation.ReflTransGen.cases_tail ha with rfl | ⟨b, hab, hbe⟩
        · exact Or.inl rfl
        · cases b <;> cases hbe
          · rcases Relation.ReflTransGen.cases_tail hab with rfl | ⟨c, hac, hce⟩
            · exact Or.inr (Or.inl rfl)
            · cases c <;> cases hce
              have hr := cubeDAG_rank_le_of_reachable hac
              cases a <;> simp [CubeNode.rank] at hr
              exact Or.inr (Or.inr (Or.inr rfl))
          · rcases Relation.ReflTransGen.cases_tail hab with rfl | ⟨c, hac, hce⟩
            · exact Or.inr (Or.inr (Or.inl rfl))
            · cases c <;> cases hce
              have hr := cubeDAG_rank_le_of_reachable hac
              cases a <;> simp [CubeNode.rank] at hr
              exact Or.inr (Or.inr (Or.inr rfl))
      rcases hfail _ hwz with h | h | h | h <;> cases h
  | naSemiring =>
    rcases cubeWitness_prefReachable_cases huz rfl with rfl | rfl
    · have : w = .naSemiring := cubeDAG.eq_of_reachable_of_reachable hwz huw
      subst this; exact .refl
    · rcases Relation.ReflTransGen.cases_head huw with rfl | ⟨b, hnb, hbw⟩
      · exact Relation.ReflTransGen.single rfl
      · cases b <;> cases hnb
        · have : w = .naSemiring := cubeDAG.eq_of_reachable_of_reachable hwz hbw
          subst this; exact .refl
        · have hfail : ¬ cubeDAG.Reachable .nuNaRing .naSemiring := by
            intro h
            rcases Relation.ReflTransGen.cases_head h with h_eq | ⟨c, hc, hcz⟩
            · cases h_eq
            · cases c <;> cases hc
              have hr := cubeDAG_rank_le_of_reachable hcz
              simp [CubeNode.rank] at hr
          exact (hfail (hbw.trans hwz)).elim
  | nuNaRing =>
    have hu : u = .nuNaRing :=
      cubeWitness_prefReachable_singleton (fun v ↦ by cases v <;> decide) huz
    subst hu
    have hw : w = .nuNaRing := cubeDAG.eq_of_reachable_of_reachable hwz huw
    subst hw; exact .refl
  | semiring =>
    cases w with
    | semiring => exact .refl
    | ring => exact Relation.ReflTransGen.single rfl
    | nuNaSemiring | nuSemiring | naSemiring | nuNaRing | nuRing | naRing =>
      exfalso
      rcases Relation.ReflTransGen.cases_tail hwz with h_eq | ⟨b, hwb, hbz⟩
      · cases h_eq
      · cases b <;> cases hbz
        have hr := cubeDAG_rank_le_of_reachable hwb
        simp [CubeNode.rank] at hr
  | nuRing =>
    have hu : u = .nuRing :=
      cubeWitness_prefReachable_singleton (fun v ↦ by cases v <;> decide) huz
    subst hu
    have hw : w = .nuRing := cubeDAG.eq_of_reachable_of_reachable hwz huw
    subst hw; exact .refl
  | naRing =>
    have hu : u = .naRing :=
      cubeWitness_prefReachable_singleton (fun v ↦ by cases v <;> decide) huz
    subst hu
    have hw : w = .naRing := cubeDAG.eq_of_reachable_of_reachable hwz huw
    subst hw; exact .refl
  | ring =>
    have hu : u = .ring :=
      cubeWitness_prefReachable_singleton (fun v ↦ by cases v <;> decide) huz
    subst hu
    have hw : w = .ring := cubeDAG.eq_of_reachable_of_reachable hwz huw
    subst hw; exact .refl

/-- **Standalone Cube $\iota$-Coherence Witness (`README.md ## Formalization Notes`)**:
Unlike `LastSegmentCoherent` and `ExtensionStableFace`, standalone $\iota$-coherence on the
isolated 8-node cube DOES admit a valid spanning in-arborescence (`cubeWitnessLayout`) under
which all 6 faces (and all pairs of paths) $\iota$-commute without structure $\eta$-reduction. -/
theorem cube_exists_betaIota_coherent_spanningTree :
    ∃ L : RecordLayout cubeDAG,
      L.IsSpanningTree .nuNaSemiring ∧ L.SubtreeConvex ∧ L.IotaCoherent :=
  ⟨cubeWitnessLayout, cubeWitnessLayout_isSpanningTree, cubeWitnessLayout_subtreeConvex,
    cubeWitnessLayout.iotaCoherent_iff_subtreeConvex.mpr cubeWitnessLayout_subtreeConvex⟩

/-- **Last-Segment Parity Is Not Necessary for $\iota$-Coherence (`## Formalization Notes`)**:
On `faceNaSemiring` of `cubeWitnessLayout`, `semiring → naSemiring` is non-preferred while
`naRing → naSemiring` is preferred (`¬ LastSegmentCoherent`), yet both paths
`ring → semiring → naSemiring` and `ring → naRing → naSemiring` are $\iota$-convertible without
structure $\eta$-reduction. -/
theorem lastSegment_not_necessary_for_iotaCoherence :
    ¬ LastSegmentCoherent cubeWitnessLayout faceNaSemiring ∧
    IotaEqv
      (cubeWitnessLayout.evalPath
        (DAGPath.cons (DAGPath.single faceNaSemiring.edge_top_mid₁) faceNaSemiring.edge_mid₁_bot)
        (.var () .ring))
      (cubeWitnessLayout.evalPath
        (DAGPath.cons (DAGPath.single faceNaSemiring.edge_top_mid₂) faceNaSemiring.edge_mid₂_bot)
        (.var () .ring)) := by
  refine ⟨?_, ?_⟩
  · intro h
    simp [LastSegmentCoherent, faceNaSemiring, cubeWitnessLayout] at h
  · exact cubeWitnessLayout.evalPath_iotaEqv_of_subtreeConvex
      cubeWitnessLayout_subtreeConvex _ _ (.var () .ring)

/-! ### Counterexample Showing "Both Last Segments Non-Preferred" Is Not Sufficient -/

/-- Seven-class hierarchy demonstrating that having BOTH last segments of a square non-preferred
is not sufficient for $\iota$-coherence without $\eta$ when `bot`'s preferred parent lies on
`mid₁`'s preferred chain but not `mid₂`'s (`## Formalization Notes`). -/
inductive NonSuffNode : Type
  /-- Common root `r`. -/
  | root
  /-- Intermediate preferred parent `z → r`. -/
  | zNode
  /-- Alternate branch `c → r`. -/
  | cNode
  /-- Diamond bottom `b` with preferred parent `z`. -/
  | bot
  /-- First middle node `w₁` with preferred parent `z` and non-preferred edge to `b`. -/
  | mid1
  /-- Second middle node `w₂` with preferred parent `c` and non-preferred edge to `b`. -/
  | mid2
  /-- Diamond top `u` with preferred parent `w₁` and non-preferred edge to `w₂`. -/
  | top
  deriving DecidableEq

/-- Topological rank of `NonSuffNode`. -/
@[expose]
def NonSuffNode.rank : NonSuffNode → ℕ
  | .root => 0
  | .zNode => 1
  | .cNode => 1
  | .bot => 2
  | .mid1 => 3
  | .mid2 => 3
  | .top => 4

/-- Direct edges of the 7-node counterexample DAG. -/
@[expose]
def nonSuffEdge : NonSuffNode → NonSuffNode → Prop
  | .zNode, .root => True
  | .cNode, .root => True
  | .bot, .zNode => True
  | .mid1, .zNode => True
  | .mid1, .bot => True
  | .mid2, .cNode => True
  | .mid2, .bot => True
  | .top, .mid1 => True
  | .top, .mid2 => True
  | _, _ => False

/-- Every edge of `nonSuffEdge` strictly decreases rank. -/
theorem nonSuffEdge_rank_lt {u v : NonSuffNode} (h : nonSuffEdge u v) : v.rank < u.rank := by
  cases u <;> cases v <;> simp [nonSuffEdge, NonSuffNode.rank] at h ⊢

/-- Seven-node DAG with a single primitive field shared by all classes. -/
@[expose]
def nonSuffDAG : InheritanceDAG NonSuffNode Unit where
  edge := nonSuffEdge
  acyclic := Subrelation.wf (r := InvImage (· < ·) NonSuffNode.rank)
    (fun h ↦ nonSuffEdge_rank_lt h) (InvImage.wf NonSuffNode.rank Nat.lt_wfRel.wf)
  fields _ := [()]
  fields_nodup _ := List.nodup_singleton ()
  fields_mono _ _ hf := hf

/-- Spanning tree on `nonSuffDAG` where BOTH edges `mid1 → bot` and `mid2 → bot` are
non-preferred, yet `top → mid1 → bot` and `top → mid2 → bot` fail to $\iota$-commute. -/
@[expose]
def nonSuffLayout : RecordLayout nonSuffDAG where
  prefParent
    | .root => none
    | .zNode => some .root
    | .cNode => some .root
    | .bot => some .zNode
    | .mid1 => some .zNode
    | .mid2 => some .cNode
    | .top => some .mid1
  prefParent_edge := by
    intro u p h
    cases u <;> cases h <;> trivial

/-- Edge `top → mid1` in `nonSuffDAG`. -/
theorem nonSuff_edge_top_mid1 : nonSuffDAG.edge .top .mid1 := trivial

/-- Edge `mid1 → bot` in `nonSuffDAG`. -/
theorem nonSuff_edge_mid1_bot : nonSuffDAG.edge .mid1 .bot := trivial

/-- Edge `top → mid2` in `nonSuffDAG`. -/
theorem nonSuff_edge_top_mid2 : nonSuffDAG.edge .top .mid2 := trivial

/-- Edge `mid2 → bot` in `nonSuffDAG`. -/
theorem nonSuff_edge_mid2_bot : nonSuffDAG.edge .mid2 .bot := trivial

private theorem iotaEqv_projParent_cong {V F X : Type} [DecidableEq F] {v : V}
    {a b : RecordTerm V F X} (h : IotaEqv a b) :
    IotaEqv (.projParent v a) (.projParent v b) := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (.projParentCong hr)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- **Both-Non-Preferred Is Not Sufficient for $\iota$-Coherence (`## Formalization Notes`)**:
In `nonSuffLayout`, BOTH last edges `mid1 → bot` and `mid2 → bot` are non-preferred, yet the
two paths `top → mid1 → bot` and `top → mid2 → bot` are **provably NOT $\iota$-convertible**
without structure $\eta$-reduction (because the nested `zNode` sub-field is a projection along
`mid1` and a constructor `.mk .zNode` along `mid2`). -/
theorem lastSegment_not_sufficient_for_iotaCoherence :
    nonSuffLayout.prefParent .mid1 ≠ some .bot ∧
    nonSuffLayout.prefParent .mid2 ≠ some .bot ∧
    ¬ IotaEqv
      (nonSuffLayout.evalPath
        (DAGPath.cons (DAGPath.single nonSuff_edge_top_mid1) nonSuff_edge_mid1_bot)
        (.var () .top))
      (nonSuffLayout.evalPath
        (DAGPath.cons (DAGPath.single nonSuff_edge_top_mid2) nonSuff_edge_mid2_bot)
        (.var () .top)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro heqv
  have heqv_z := iotaEqv_projParent_cong (v := .bot) heqv
  have htop_mid1 : nonSuffLayout.PrefReachable .top .mid1 :=
    Relation.ReflTransGen.single rfl
  have htop_z : nonSuffLayout.PrefReachable .top .zNode :=
    Relation.ReflTransGen.head rfl (Relation.ReflTransGen.single rfl)
  have hmid1_z : nonSuffLayout.PrefReachable .mid1 .zNode :=
    Relation.ReflTransGen.single rfl
  have hnot_mid1_bot : ¬ nonSuffLayout.PrefReachable .mid1 .bot := by
    intro h
    rcases nonSuffLayout.prefReachable_of_ne h (by decide) with ⟨p1, hp1, h1⟩
    cases Option.some.inj hp1
    rcases nonSuffLayout.prefReachable_of_ne h1 (by decide) with ⟨p2, hp2, h2⟩
    cases Option.some.inj hp2
    rcases nonSuffLayout.prefReachable_of_ne h2 (by decide) with ⟨p3, hp3, _⟩
    cases hp3
  have hnot_mid2_bot : ¬ nonSuffLayout.PrefReachable .mid2 .bot := by
    intro h
    rcases nonSuffLayout.prefReachable_of_ne h (by decide) with ⟨p1, hp1, h1⟩
    cases Option.some.inj hp1
    rcases nonSuffLayout.prefReachable_of_ne h1 (by decide) with ⟨p2, hp2, h2⟩
    cases Option.some.inj hp2
    rcases nonSuffLayout.prefReachable_of_ne h2 (by decide) with ⟨p3, hp3, _⟩
    cases hp3
  have hnot_mid2_z : ¬ nonSuffLayout.PrefReachable .mid2 .zNode := by
    intro h
    rcases nonSuffLayout.prefReachable_of_ne h (by decide) with ⟨p1, hp1, h1⟩
    cases Option.some.inj hp1
    rcases nonSuffLayout.prefReachable_of_ne h1 (by decide) with ⟨p2, hp2, h2⟩
    cases Option.some.inj hp2
    rcases nonSuffLayout.prefReachable_of_ne h2 (by decide) with ⟨p3, hp3, _⟩
    cases hp3
  have hred_lhs :
      IotaRed
        (.projParent .bot (nonSuffLayout.evalPath
          (DAGPath.cons (DAGPath.single nonSuff_edge_top_mid1) nonSuff_edge_mid1_bot)
          (.var () .top)))
        (nonSuffLayout.projAlongPref .top .zNode htop_z (.var () .top)) := by
    rw [nonSuffLayout.evalPath_cons_coerce, nonSuffLayout.evalPath_single,
      nonSuffLayout.coerce_of_prefReachable _ htop_mid1,
      nonSuffLayout.coerce_of_not_prefReachable_some _ hnot_mid1_bot rfl,
      nonSuffLayout.coerce_of_prefReachable _ hmid1_z,
      nonSuffLayout.projAlongPref_comp htop_mid1 hmid1_z htop_z]
    exact Relation.ReflTransGen.single .projParentMk
  have hred_rhs :
      ∃ p' es',
        IotaRed
          (.projParent .bot (nonSuffLayout.evalPath
            (DAGPath.cons (DAGPath.single nonSuff_edge_top_mid2) nonSuff_edge_mid2_bot)
            (.var () .top)))
          (.mk .zNode p' es') := by
    rw [nonSuffLayout.evalPath_cons_coerce, nonSuffLayout.evalPath_single,
      nonSuffLayout.coerce_of_not_prefReachable_some _ hnot_mid2_bot rfl,
      nonSuffLayout.coerce_of_not_prefReachable_some _ hnot_mid2_z rfl]
    exact ⟨_, _, Relation.ReflTransGen.single .projParentMk⟩
  rcases hred_rhs with ⟨p', es', hmk⟩
  rcases nonSuffLayout.normal_projAlongPref_var htop_z () with ⟨hnorm, hnotmk⟩
  have heqv_norm : IotaEqv
      (nonSuffLayout.projAlongPref .top .zNode htop_z (.var () .top))
      (.projParent .bot (nonSuffLayout.evalPath
        (DAGPath.cons (DAGPath.single nonSuff_edge_top_mid2) nonSuff_edge_mid2_bot)
        (.var () .top))) :=
    (iotaEqv_of_iotaRed hred_lhs).symm.trans _ _ _ heqv_z
  exact not_iotaEqv_of_normal_not_mk hnorm hnotmk hmk heqv_norm

end Papers.arxiv_2306_00617
