module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Pirnes, "Minimal relations for the
   balanced algebra", arXiv:2305.00102v1, https://arxiv.org/abs/2305.00102v1. Original paper
   copyright (c) 2023 Erika Pirnes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceRegular.Defs
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SimpleGraph.SubconstituentAlgebra.Terwilliger
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2305_00102.Words

import Mathlib.Data.Fintype.Pi
import TauCeti.RingTheory.TwoSidedIdeal.Span

/-!
# Subconstituent Algebra Motivation and Bridge to the Balanced Algebra

This module formalizes the general algebraic graph theory motivation from Section 2 and constructs
the canonical algebra homomorphism from `BalancedAlgebra` to the subconstituent (Terwilliger)
algebra of any connected thin graph under standard Lean axioms.

## Main declarations

* `subconstituent`, `subconstituent_eq_distSphereFinset`, `coe_subconstituent_eq_distSphere`,
  `commonDistSet`, `commonDistSet_eq_inter_distSphereFinset`: subconstituents $\Gamma_i(\alpha)$ and
  common distance sets, bridged to canonical `SimpleGraph.distSphereFinset` and `distSphere`.
* `isDistanceRegular_iff_commonDistSet_card`, `intersectionNumber`, `intersectionNumber_eq_card`,
  `intersectionNumber_comm`, `intersectionNumber_eq_zero_of_triangle`,
  `intersectionNumber_eq_zero_of_isBipartite_odd`, `hypercubeGraph_isDistanceRegular`:
  characterization of canonical `SimpleGraph.IsDistanceRegularGraph` via `commonDistSet`,
  intersection numbers $p_{ij}^h$ and their symmetry, triangle-inequality vanishing, bipartite
  parity vanishing, and distance-regularity of all hypercubes $Q_n$.
* `letterToBool`, `wordToBoolWord`, `wordEval`, `freeAlgEval`: word and free-algebra evaluations
  into `Matrix V V ℂ` via raising and lowering matrices.
* `commute_wordEval_of_isThinAt`, `isThinAt_iff_balanced_word_commute`: on any connected finite
  simple graph thin at $\alpha$, balanced words in the raising and lowering matrices commute; when
  the graph is also bipartite, thinness at $\alpha$ is equivalent to commutativity of balanced
  words.
* `balancedAlgebraToSubconstituent`: canonical $\mathbb{C}$-algebra homomorphism from
  `BalancedAlgebra` into `G.subconstituentAlgebra α` when `G` is connected and thin at `α`.

## Source correspondence

Formalizes the general graph-theoretic motivation in Section 2 ("Motivation") of Erika Pirnes,
"Minimal relations for the balanced algebra" (`arXiv:2305.00102v1`), and connects it to the
balanced algebra $\mathcal{B} = \mathcal{A} / \mathcal{J}$ from Section 3. The concrete $3$-cube
running example $Q_3$ from Section 2 is formalized in `Papers.arxiv_2305_00102.CubeExample`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2305_00102

/-! ### Subconstituents, distance-regularity, and intersection numbers -/

section DistanceRegular

private lemma edist_eq_natCast_iff_dist_eq {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) (d : ℕ) :
    G.edist u v = d ↔ G.dist u v = d := by
  rw [← (hconn u v).coe_dist_eq_edist, Nat.cast_inj]

/-- The `i`-th subconstituent `Γ_i(α)` of `G` with respect to base vertex `α`, consisting of all
vertices at graph distance `i` from `α`. -/
noncomputable def subconstituent {V : Type*} [Fintype V] (G : SimpleGraph V) (α : V)
    (i : ℕ) : Finset V :=
  @Finset.filter V (fun z ↦ G.dist α z = i) (fun z ↦ Classical.propDecidable (G.dist α z = i))
    Finset.univ

/-- Definitional expansion of `subconstituent`. -/
theorem subconstituent_def {V : Type*} [Fintype V] (G : SimpleGraph V) (α : V) (i : ℕ) :
    subconstituent G α i =
      @Finset.filter V (fun z ↦ G.dist α z = i)
        (fun z ↦ Classical.propDecidable (G.dist α z = i)) Finset.univ :=
  rfl

/-- Membership characterization for `subconstituent`. -/
@[simp]
theorem mem_subconstituent {V : Type*} [Fintype V] (G : SimpleGraph V) (α : V) (i : ℕ)
    (z : V) : z ∈ subconstituent G α i ↔ G.dist α z = i := by
  classical
  simp [subconstituent]

/-- On a connected finite graph, `subconstituent G α i` coincides with `G.distSphereFinset α i`. -/
theorem subconstituent_eq_distSphereFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (α : V) (i : ℕ) :
    subconstituent G α i = G.distSphereFinset α i := by
  ext z
  rw [mem_subconstituent, SimpleGraph.mem_distSphereFinset, edist_eq_natCast_iff_dist_eq hconn]

/-- As a set, `subconstituent G α i` coincides with `G.distSphere α i` on a connected graph. -/
theorem coe_subconstituent_eq_distSphere {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (α : V) (i : ℕ) :
    (subconstituent G α i : Set V) = G.distSphere α i := by
  rw [subconstituent_eq_distSphereFinset hconn, SimpleGraph.coe_distSphereFinset]

/-- For a connected graph, the `0`-th subconstituent at `α` is the singleton `{α}`. -/
@[simp]
theorem subconstituent_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (α : V) : subconstituent G α 0 = {α} := by
  rw [subconstituent_eq_distSphereFinset hconn, SimpleGraph.distSphereFinset_zero]

/-- Distinct subconstituents are disjoint. -/
theorem disjoint_subconstituent {V : Type*} [Fintype V] (G : SimpleGraph V) (α : V)
    {i j : ℕ} (hij : i ≠ j) : Disjoint (subconstituent G α i) (subconstituent G α j) := by
  rw [Finset.disjoint_left]
  intro z hi hj
  rw [mem_subconstituent] at hi hj
  exact hij (hi.symm.trans hj)

/-- For a connected finite graph `G`, the subconstituents `0, …, G.diam` partition `Finset.univ`. -/
theorem biUnion_subconstituent {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (α : V) :
    (Finset.range (G.diam + 1)).biUnion (subconstituent G α) = Finset.univ := by
  have hne : Nonempty V := hconn.nonempty
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_subconstituent, Finset.mem_univ, iff_true]
  exact ⟨G.dist α z, Nat.lt_succ_of_le (G.dist_le_diam hed), rfl⟩

/-- The set of vertices `z` at distance `i` from `x` and distance `j` from `y`. -/
noncomputable def commonDistSet {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V)
    (i j : ℕ) : Finset V :=
  @Finset.filter V (fun z ↦ G.dist x z = i ∧ G.dist z y = j)
    (fun z ↦ Classical.propDecidable (G.dist x z = i ∧ G.dist z y = j)) Finset.univ

/-- Definitional expansion of `commonDistSet`. -/
theorem commonDistSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) (i j : ℕ) :
    commonDistSet G x y i j =
      @Finset.filter V (fun z ↦ G.dist x z = i ∧ G.dist z y = j)
        (fun z ↦ Classical.propDecidable (G.dist x z = i ∧ G.dist z y = j)) Finset.univ :=
  rfl

/-- Membership characterization for `commonDistSet`. -/
@[simp]
theorem mem_commonDistSet {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) (i j : ℕ)
    (z : V) : z ∈ commonDistSet G x y i j ↔ G.dist x z = i ∧ G.dist z y = j := by
  classical
  simp [commonDistSet]

/-- On a connected finite graph, `commonDistSet G x y i j` coincides with the sphere intersection
`G.distSphereFinset x i ∩ G.distSphereFinset y j`. -/
theorem commonDistSet_eq_inter_distSphereFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (x y : V) (i j : ℕ) :
    commonDistSet G x y i j = G.distSphereFinset x i ∩ G.distSphereFinset y j := by
  ext z
  rw [mem_commonDistSet, Finset.mem_inter, SimpleGraph.mem_distSphereFinset,
    SimpleGraph.mem_distSphereFinset, edist_eq_natCast_iff_dist_eq hconn,
    edist_eq_natCast_iff_dist_eq hconn, SimpleGraph.dist_comm (G := G) (u := z) (v := y)]

/-- Swapping `(x, y)` and `(i, j)` leaves `commonDistSet` unchanged. -/
theorem commonDistSet_comm {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) (i j : ℕ) :
    commonDistSet G x y i j = commonDistSet G y x j i := by
  ext z
  rw [mem_commonDistSet, mem_commonDistSet, SimpleGraph.dist_comm (G := G) (u := x) (v := z),
    SimpleGraph.dist_comm (G := G) (u := z) (v := y), and_comm]

/-- Swapping `(x, y)` and `(i, j)` preserves the cardinality of `commonDistSet`. -/
theorem commonDistSet_card_comm {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V)
    (i j : ℕ) : (commonDistSet G x y i j).card = (commonDistSet G y x j i).card := by
  rw [commonDistSet_comm]

/-- Equivalence between canonical `G.IsDistanceRegularGraph` and the diameter-bounded
`commonDistSet` cardinality condition on a connected finite graph. -/
theorem isDistanceRegular_iff_commonDistSet_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.IsDistanceRegularGraph ↔
      ∀ h i j : ℕ, h ≤ G.diam → i ≤ G.diam → j ≤ G.diam →
        ∀ x y x' y' : V, G.dist x y = h → G.dist x' y' = h →
          (commonDistSet G x y i j).card = (commonDistSet G x' y' i j).card := by
  classical
  have hne : Nonempty V := hconn.nonempty
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  rw [SimpleGraph.isDistanceRegularGraph_iff]
  constructor
  · rintro ⟨_, _, hdr⟩ h i j _ _ _ x y x' y' hxy hx'y'
    obtain ⟨p, hp⟩ := hdr i j h
    rw [commonDistSet_eq_inter_distSphereFinset hconn,
      commonDistSet_eq_inter_distSphereFinset hconn,
      hp x y ((edist_eq_natCast_iff_dist_eq hconn x y h).mpr hxy),
      hp x' y' ((edist_eq_natCast_iff_dist_eq hconn x' y' h).mpr hx'y')]
  · intro hcard
    refine ⟨hne, hconn, fun i j d ↦ ?_⟩
    by_cases hex : ∃ q : V × V, G.dist q.1 q.2 = d
    · let q := Classical.choose hex
      have hq : G.dist q.1 q.2 = d := Classical.choose_spec hex
      have hd_le : d ≤ G.diam := hq ▸ G.dist_le_diam hed
      by_cases hij : i ≤ G.diam ∧ j ≤ G.diam
      · refine ⟨(commonDistSet G q.1 q.2 i j).card, fun x y hxy ↦ ?_⟩
        rw [← commonDistSet_eq_inter_distSphereFinset hconn]
        exact hcard d i j hd_le hij.1 hij.2 x y q.1 q.2
          ((edist_eq_natCast_iff_dist_eq hconn x y d).mp hxy) hq
      · refine ⟨0, fun x y _ ↦ ?_⟩
        rw [← commonDistSet_eq_inter_distSphereFinset hconn, Finset.card_eq_zero]
        ext z
        simp only [mem_commonDistSet, Finset.notMem_empty, iff_false]
        rintro ⟨hxz, hzy⟩
        have h1 : G.dist x z ≤ G.diam := G.dist_le_diam hed
        have h2 : G.dist z y ≤ G.diam := G.dist_le_diam hed
        omega
    · refine ⟨0, fun x y hxy ↦ ?_⟩
      exact absurd ⟨(x, y), (edist_eq_natCast_iff_dist_eq hconn x y d).mp hxy⟩ hex

/-- The intersection number `p_{ij}^h` of a finite simple graph `G`, defined as the canonical
cardinality of `commonDistSet G x y i j` when `∃ x y, G.dist x y = h`, and `0` otherwise. -/
noncomputable def intersectionNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h i j : ℕ) : ℕ :=
  @dite ℕ (∃ p : V × V, G.dist p.1 p.2 = h)
    (Classical.propDecidable (∃ p : V × V, G.dist p.1 p.2 = h))
    (fun hex ↦ (commonDistSet G (Classical.choose hex).1 (Classical.choose hex).2 i j).card)
    (fun _ ↦ 0)

/-- Unfolding lemma for `intersectionNumber`. -/
theorem intersectionNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) (h i j : ℕ) :
    intersectionNumber G h i j =
      @dite ℕ (∃ p : V × V, G.dist p.1 p.2 = h)
        (Classical.propDecidable (∃ p : V × V, G.dist p.1 p.2 = h))
        (fun hex ↦ (commonDistSet G (Classical.choose hex).1 (Classical.choose hex).2 i j).card)
        (fun _ ↦ 0) :=
  rfl

private lemma intersectionNumber_of_exists {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h i j : ℕ) (hex : ∃ p : V × V, G.dist p.1 p.2 = h) :
    intersectionNumber G h i j =
      (commonDistSet G (Classical.choose hex).1 (Classical.choose hex).2 i j).card := by
  rw [intersectionNumber_def]
  split_ifs
  rfl

private lemma intersectionNumber_of_not_exists {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h i j : ℕ) (hne : ¬ ∃ p : V × V, G.dist p.1 p.2 = h) :
    intersectionNumber G h i j = 0 := by
  rw [intersectionNumber_def]
  split_ifs
  rfl

/-- When no pair of vertices lies at distance `h`, `intersectionNumber G h i j = 0`. -/
theorem intersectionNumber_eq_zero_of_not_exists {V : Type*} [Fintype V] (G : SimpleGraph V)
    {h : ℕ} (hne : ¬ ∃ x y : V, G.dist x y = h) (i j : ℕ) :
    intersectionNumber G h i j = 0 :=
  intersectionNumber_of_not_exists G h i j fun ⟨p, hp⟩ ↦ hne ⟨p.1, p.2, hp⟩

/-- In a distance-regular graph, `intersectionNumber G h i j` equals
`(commonDistSet G x y i j).card` for any `x, y` at distance `h`. -/
theorem intersectionNumber_eq_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdr : G.IsDistanceRegularGraph) {h i j : ℕ} {x y : V} (hxy : G.dist x y = h) :
    intersectionNumber G h i j = (commonDistSet G x y i j).card := by
  classical
  have hconn : G.Connected := hdr.connected
  have hex : ∃ p : V × V, G.dist p.1 p.2 = h := ⟨(x, y), hxy⟩
  have hp_dist : G.dist (Classical.choose hex).1 (Classical.choose hex).2 = h :=
    Classical.choose_spec hex
  obtain ⟨p, hp⟩ := hdr.exists_card_inter_distSphereFinset_eq i j h
  rw [intersectionNumber_of_exists G h i j hex,
    commonDistSet_eq_inter_distSphereFinset hconn, commonDistSet_eq_inter_distSphereFinset hconn,
    hp _ _ ((edist_eq_natCast_iff_dist_eq hconn _ _ h).mpr hp_dist),
    hp x y ((edist_eq_natCast_iff_dist_eq hconn x y h).mpr hxy)]

/-- Symmetry of intersection numbers: `p_{ij}^h = p_{ji}^h` in any distance-regular graph. -/
theorem intersectionNumber_comm {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdr : G.IsDistanceRegularGraph) (h i j : ℕ) :
    intersectionNumber G h i j = intersectionNumber G h j i := by
  by_cases hex : ∃ p : V × V, G.dist p.1 p.2 = h
  · let p := Classical.choose hex
    have hp : G.dist p.1 p.2 = h := Classical.choose_spec hex
    have hp' : G.dist p.2 p.1 = h := SimpleGraph.dist_comm.trans hp
    rw [intersectionNumber_eq_card hdr hp, intersectionNumber_eq_card hdr hp',
      commonDistSet_card_comm]
  · rw [intersectionNumber_of_not_exists G h i j hex, intersectionNumber_of_not_exists G h j i hex]

/-- Triangle inequality vanishing for `commonDistSet`: if `G.dist x y`, `i`, `j` violate the
triangle inequality, then `commonDistSet G x y i j = ∅`. -/
theorem commonDistSet_eq_empty_of_triangle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (x y : V) (i j : ℕ)
    (htri : G.dist x y + i < j ∨ i + j < G.dist x y ∨ j + G.dist x y < i) :
    commonDistSet G x y i j = ∅ := by
  ext z
  simp only [mem_commonDistSet, Finset.notMem_empty, iff_false]
  rintro ⟨hxz, hzy⟩
  have h1 : G.dist x y ≤ G.dist x z + G.dist z y := hconn.dist_triangle
  have h2 : G.dist x z ≤ G.dist x y + G.dist y z := hconn.dist_triangle
  have h3 : G.dist z y ≤ G.dist z x + G.dist x y := hconn.dist_triangle
  rw [SimpleGraph.dist_comm (G := G) (u := y) (v := z)] at h2
  rw [SimpleGraph.dist_comm (G := G) (u := z) (v := x)] at h3
  omega

/-- Triangle inequality vanishing for `intersectionNumber`: if `h, i, j` violate the triangle
inequality, then `intersectionNumber G h i j = 0`. -/
theorem intersectionNumber_eq_zero_of_triangle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (h i j : ℕ)
    (htri : h + i < j ∨ i + j < h ∨ j + h < i) :
    intersectionNumber G h i j = 0 := by
  by_cases hex : ∃ p : V × V, G.dist p.1 p.2 = h
  · let p := Classical.choose hex
    have hp : G.dist p.1 p.2 = h := Classical.choose_spec hex
    rw [intersectionNumber_of_exists G h i j hex]
    have htri' : G.dist p.1 p.2 + i < j ∨ i + j < G.dist p.1 p.2 ∨ j + G.dist p.1 p.2 < i := by
      simpa [hp] using htri
    rw [commonDistSet_eq_empty_of_triangle hconn p.1 p.2 i j htri', Finset.card_empty]
  · exact intersectionNumber_of_not_exists G h i j hex

private lemma walk_parity_add_mod_two {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), p.length % 2 = ((c u).val + (c v).val) % 2
  | u, _, .nil => by
    simp only [SimpleGraph.Walk.length_nil]
    omega
  | u, v, @SimpleGraph.Walk.cons _ _ _ w _ hadj q => by
    have ih := walk_parity_add_mod_two c q
    have hne : (c u).val ≠ (c w).val := Fin.val_ne_of_ne (c.valid hadj)
    have hu : (c u).val < 2 := (c u).isLt
    have hw : (c w).val < 2 := (c w).isLt
    have hv : (c v).val < 2 := (c v).isLt
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma dist_parity_add_mod_two {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (c : G.Coloring (Fin 2)) (u v : V) :
    G.dist u v % 2 = ((c u).val + (c v).val) % 2 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hp]
  exact walk_parity_add_mod_two c p

/-- Bipartite parity vanishing for `commonDistSet`: in a connected bipartite graph, if
`G.dist x y + i + j` is odd, then `commonDistSet G x y i j = ∅`. -/
theorem commonDistSet_eq_empty_of_isBipartite_odd {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) (x y : V) (i j : ℕ)
    (hodd : Odd (G.dist x y + i + j)) :
    commonDistSet G x y i j = ∅ := by
  obtain ⟨c⟩ := hbip
  ext z
  simp only [mem_commonDistSet, Finset.notMem_empty, iff_false]
  rintro ⟨hxz, hzy⟩
  have h1 := dist_parity_add_mod_two hconn c x y
  have h2 := dist_parity_add_mod_two hconn c x z
  have h3 := dist_parity_add_mod_two hconn c z y
  rw [hxz] at h2
  rw [hzy] at h3
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Bipartite parity vanishing for `intersectionNumber`: in a connected bipartite graph, if
`h + i + j` is odd, then `intersectionNumber G h i j = 0`. -/
theorem intersectionNumber_eq_zero_of_isBipartite_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (h i j : ℕ)
    (hodd : Odd (h + i + j)) :
    intersectionNumber G h i j = 0 := by
  by_cases hex : ∃ p : V × V, G.dist p.1 p.2 = h
  · let p := Classical.choose hex
    have hp : G.dist p.1 p.2 = h := Classical.choose_spec hex
    rw [intersectionNumber_of_exists G h i j hex]
    have hodd' : Odd (G.dist p.1 p.2 + i + j) := by simpa [hp] using hodd
    rw [commonDistSet_eq_empty_of_isBipartite_odd hconn hbip p.1 p.2 i j hodd', Finset.card_empty]
  · exact intersectionNumber_of_not_exists G h i j hex

/-- Closed-form cardinality of `commonDistSet` on the `n`-dimensional hypercube `Q_n`. -/
theorem card_commonDistSet_hypercubeGraph (n : ℕ) (x y : Fin n → Bool) (i j : ℕ) :
    (commonDistSet (SimpleGraph.hypercubeGraph n) x y i j).card =
      if i + j < hammingDist x y ∨ hammingDist x y + i < j ∨ j + hammingDist x y < i ∨
          ¬ Even (hammingDist x y + i + j) then 0
      else Nat.choose (hammingDist x y) ((hammingDist x y + i - j) / 2) *
        Nat.choose (n - hammingDist x y) ((i + j - hammingDist x y) / 2) := by
  classical
  set h := hammingDist x y
  have hconn : (SimpleGraph.hypercubeGraph n).Connected :=
    @SimpleGraph.connected_hypercubeGraph n
  have hbip : (SimpleGraph.hypercubeGraph n).IsBipartite :=
    SimpleGraph.isBipartite_hypercubeGraph n
  split_ifs with hcond
  · have htri_empty : (SimpleGraph.hypercubeGraph n).dist x y + i < j ∨
        i + j < (SimpleGraph.hypercubeGraph n).dist x y ∨
        j + (SimpleGraph.hypercubeGraph n).dist x y < i →
        (commonDistSet (SimpleGraph.hypercubeGraph n) x y i j).card = 0 := fun ht ↦ by
      rw [commonDistSet_eq_empty_of_triangle hconn x y i j ht, Finset.card_empty]
    rcases hcond with htri | htri | htri | hodd
    · exact htri_empty (by simpa [SimpleGraph.dist_hypercubeGraph, h] using Or.inr (Or.inl htri))
    · exact htri_empty (by simpa [SimpleGraph.dist_hypercubeGraph, h] using Or.inl htri)
    · exact htri_empty (by simpa [SimpleGraph.dist_hypercubeGraph, h] using Or.inr (Or.inr htri))
    · have hodd' : Odd ((SimpleGraph.hypercubeGraph n).dist x y + i + j) := by
        simpa [SimpleGraph.dist_hypercubeGraph, h, Nat.not_even_iff_odd] using hodd
      rw [commonDistSet_eq_empty_of_isBipartite_odd hconn hbip x y i j hodd', Finset.card_empty]
  · push Not at hcond
    rcases hcond with ⟨hij_ge, hhi_ge, hjh_ge, hev⟩
    let D : Finset (Fin n) := Finset.univ.filter fun k ↦ x k ≠ y k
    let S : Finset (Fin n) := Finset.univ.filter fun k ↦ x k = y k
    have hD_card : D.card = h := rfl
    have hS_card : S.card = n - h := by
      have hpart : D.card + S.card = n := by
        simpa [D, S] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun k : Fin n ↦ x k ≠ y k)
      omega
    have hDS : Disjoint D S := by
      rw [Finset.disjoint_left]
      intro k hkD hkS
      exact (Finset.mem_filter.mp hkD).2 (Finset.mem_filter.mp hkS).2
    let a := (h + i - j) / 2
    let b := (i + j - h) / 2
    obtain ⟨m, hm⟩ := hev
    have ha2 : 2 * a = h + i - j := by omega
    have hb2 : 2 * b = i + j - h := by omega
    have ha_le_h : a ≤ h := by omega
    have hab_i : a + b = i := by omega
    have hhab_j : (h - a) + b = j := by omega
    have hdist_split : ∀ z : Fin n → Bool,
        let A := D.filter fun k ↦ z k ≠ x k
        let B := S.filter fun k ↦ z k ≠ x k
        hammingDist x z = A.card + B.card ∧ hammingDist z y = (h - A.card) + B.card := by
      intro z A B
      have hx_eq : Finset.univ.filter (fun k ↦ x k ≠ z k) = A ∪ B := by
        ext k
        simp only [A, B, D, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxy : x k = y k <;> by_cases hxz : x k = z k <;> simp [hxy, hxz, eq_comm]
      have hAB : Disjoint A B := hDS.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hxz_card : hammingDist x z = A.card + B.card := by
        rw [hammingDist, hx_eq, Finset.card_union_of_disjoint hAB]
      have hy_eq : Finset.univ.filter (fun k ↦ z k ≠ y k) = (D \ A) ∪ B := by
        ext k
        simp only [A, B, D, S, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_univ, true_and]
        cases hxk : x k <;> cases hyk : y k <;> cases hzk : z k <;> decide
      have hDAB : Disjoint (D \ A) B :=
        hDS.mono (Finset.sdiff_subset) (Finset.filter_subset _ _)
      have hzy_card : hammingDist z y = (h - A.card) + B.card := by
        rw [hammingDist, hy_eq, Finset.card_union_of_disjoint hDAB,
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hD_card]
      exact ⟨hxz_card, hzy_card⟩
    have hbij : (commonDistSet (SimpleGraph.hypercubeGraph n) x y i j).card =
        ((D.powersetCard a) ×ˢ (S.powersetCard b)).card := by
      refine Finset.card_bij
        (fun z _ ↦ (D.filter fun k ↦ z k ≠ x k, S.filter fun k ↦ z k ≠ x k))
        ?_ ?_ ?_
      · intro z hz
        rw [mem_commonDistSet, SimpleGraph.dist_hypercubeGraph,
          SimpleGraph.dist_hypercubeGraph] at hz
        obtain ⟨hxz, hzy⟩ := hdist_split z
        have hAle : (D.filter fun k ↦ z k ≠ x k).card ≤ h :=
          hD_card ▸ Finset.card_filter_le D _
        have ha_eq : (D.filter fun k ↦ z k ≠ x k).card = a := by omega
        have hb_eq : (S.filter fun k ↦ z k ≠ x k).card = b := by omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ha_eq⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hb_eq⟩⟩
      · intro z₁ _ z₂ _ heq
        have hA : (D.filter fun m ↦ z₁ m ≠ x m) = D.filter fun m ↦ z₂ m ≠ x m :=
          congrArg Prod.fst heq
        have hB : (S.filter fun m ↦ z₁ m ≠ x m) = S.filter fun m ↦ z₂ m ≠ x m :=
          congrArg Prod.snd heq
        ext k
        by_cases hkD : k ∈ D
        · have hk1 : k ∈ D.filter (fun m ↦ z₁ m ≠ x m) ↔ k ∈ D.filter (fun m ↦ z₂ m ≠ x m) :=
            by rw [hA]
          simp only [Finset.mem_filter, hkD, true_and] at hk1
          cases hz1 : z₁ k <;> cases hz2 : z₂ k <;> cases hxk : x k <;> simp_all
        · have hkS : k ∈ S := by
            simp only [D, S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hkD ⊢
            exact hkD
          have hk1 : k ∈ S.filter (fun m ↦ z₁ m ≠ x m) ↔ k ∈ S.filter (fun m ↦ z₂ m ≠ x m) :=
            by rw [hB]
          simp only [Finset.mem_filter, hkS, true_and] at hk1
          cases hz1 : z₁ k <;> cases hz2 : z₂ k <;> cases hxk : x k <;> simp_all
      · rintro ⟨A, B⟩ hAB
        obtain ⟨hA_mem, hB_mem⟩ := Finset.mem_product.mp hAB
        obtain ⟨hAD, hAc⟩ := Finset.mem_powersetCard.mp hA_mem
        obtain ⟨hBS, hBc⟩ := Finset.mem_powersetCard.mp hB_mem
        let z : Fin n → Bool := fun k ↦ if k ∈ A ∪ B then !x k else x k
        have hA_eq : (D.filter fun k ↦ z k ≠ x k) = A := by
          ext k
          simp only [Finset.mem_filter, z]
          constructor
          · rintro ⟨hkD, hk⟩
            split_ifs at hk with hmem
            · exact (Finset.mem_union.mp hmem).resolve_right fun hkB ↦
                Finset.disjoint_left.mp hDS hkD (hBS hkB)
            · exact absurd rfl hk
          · intro hkA
            refine ⟨hAD hkA, ?_⟩
            rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (Finset.mem_union_left B hkA)).elim]
            exact Bool.not_ne_self (x k)
        have hB_eq : (S.filter fun k ↦ z k ≠ x k) = B := by
          ext k
          simp only [Finset.mem_filter, z]
          constructor
          · rintro ⟨hkS, hk⟩
            split_ifs at hk with hmem
            · exact (Finset.mem_union.mp hmem).resolve_left fun hkA ↦
                Finset.disjoint_left.mp hDS (hAD hkA) hkS
            · exact absurd rfl hk
          · intro hkB
            refine ⟨hBS hkB, ?_⟩
            rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (Finset.mem_union_right A hkB)).elim]
            exact Bool.not_ne_self (x k)
        refine ⟨z, ?_, Prod.ext hA_eq hB_eq⟩
        rw [mem_commonDistSet, SimpleGraph.dist_hypercubeGraph, SimpleGraph.dist_hypercubeGraph]
        obtain ⟨hxz, hzy⟩ := hdist_split z
        rw [hA_eq, hB_eq, hAc, hBc] at hxz hzy
        exact ⟨hxz.trans hab_i, hzy.trans hhab_j⟩
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      hD_card, hS_card]

/-- Every hypercube graph `Q_n` satisfies canonical `SimpleGraph.IsDistanceRegularGraph`. -/
theorem hypercubeGraph_isDistanceRegular (n : ℕ) :
    (SimpleGraph.hypercubeGraph n).IsDistanceRegularGraph := by
  rw [isDistanceRegular_iff_commonDistSet_card (@SimpleGraph.connected_hypercubeGraph n)]
  intro h i j _ _ _ x y x' y' hxy hx'y'
  rw [SimpleGraph.dist_hypercubeGraph] at hxy hx'y'
  rw [card_commonDistSet_hypercubeGraph, card_commonDistSet_hypercubeGraph, hxy, hx'y']

end DistanceRegular

/-! ### Bridge between `BalancedAlgebra` and `SimpleGraph.subconstituentAlgebra` -/

section Bridge

/-- Re-export of the bipartite adjacency decomposition `A = R + L`. -/
theorem adjMatrix_eq_raising_add_lowering {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hbip : G.IsBipartite) (α : V) :
    G.adjMatrix ℂ = SimpleGraph.raisingMatrix G α + SimpleGraph.loweringMatrix G α :=
  SimpleGraph.adjMatrix_eq_raising_add_lowering hconn hbip α

/-- Re-export of the partition of unity `I = ∑_{i=0}^d E_i*`. -/
theorem sum_subconstituentProj_eq_one {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (α : V) :
    ∑ i ∈ Finset.range (G.diam + 1), SimpleGraph.subconstituentProj G α i = 1 :=
  SimpleGraph.sum_subconstituentProj_eq_one hconn α

/-- Map `BalancedLetter` to `Bool` (`L ↦ false`, `R ↦ true`), matching `SimpleGraph.evalRL`. -/
def letterToBool : BalancedLetter → Bool
  | .L => false
  | .R => true

/-- Unfolding lemma for `letterToBool`. -/
theorem letterToBool_def (a : BalancedLetter) :
    letterToBool a = match a with | .L => false | .R => true :=
  rfl

@[simp]
theorem letterToBool_L : letterToBool .L = false := rfl

@[simp]
theorem letterToBool_R : letterToBool .R = true := rfl

/-- Monoid homomorphism embedding `BalancedWord` into `FreeMonoid Bool`. -/
def wordToBoolWord : BalancedWord →* FreeMonoid Bool :=
  FreeMonoid.map letterToBool

/-- Unfolding lemma for `wordToBoolWord`. -/
theorem wordToBoolWord_def : wordToBoolWord = FreeMonoid.map letterToBool := rfl

@[simp]
theorem wordToBoolWord_one : wordToBoolWord 1 = 1 := map_one _

@[simp]
theorem wordToBoolWord_mul (W₁ W₂ : BalancedWord) :
    wordToBoolWord (W₁ * W₂) = wordToBoolWord W₁ * wordToBoolWord W₂ :=
  map_mul _ W₁ W₂

@[simp]
theorem wordToBoolWord_of (a : BalancedLetter) :
    wordToBoolWord (FreeMonoid.of a) = FreeMonoid.of (letterToBool a) :=
  FreeMonoid.map_of letterToBool a

private lemma list_count_map_letterToBool (l : List BalancedLetter) :
    (l.map letterToBool).count false = l.count .L ∧
      (l.map letterToBool).count true = l.count .R := by
  induction l with
  | nil => simp
  | cons x xs ih => cases x <;> simp [ih]

/-- A `BalancedWord` is balanced if and only if its image in `FreeMonoid Bool` satisfies
`SimpleGraph.IsBalancedRL`. -/
theorem isBalancedRL_wordToBoolWord_iff (W : BalancedWord) :
    SimpleGraph.IsBalancedRL (wordToBoolWord W) ↔ IsBalanced W := by
  rw [SimpleGraph.isBalancedRL_def, isBalanced_def]
  have htoList : (wordToBoolWord W).toList = W.toList.map letterToBool :=
    FreeMonoid.toList_map letterToBool W
  rw [htoList, (list_count_map_letterToBool W.toList).1,
    (list_count_map_letterToBool W.toList).2]

private def boolToLetter : Bool → BalancedLetter
  | false => .L
  | true => .R

private def boolWordToWord : FreeMonoid Bool →* BalancedWord :=
  FreeMonoid.map boolToLetter

private lemma wordToBoolWord_boolWordToWord (w : FreeMonoid Bool) :
    wordToBoolWord (boolWordToWord w) = w := by
  have hcomp : wordToBoolWord.comp boolWordToWord = MonoidHom.id (FreeMonoid Bool) := by
    ext1 b
    cases b <;> rfl
  exact DFunLike.congr_fun hcomp w

private lemma wordToBoolWord_surjective : Function.Surjective wordToBoolWord :=
  fun w ↦ ⟨boolWordToWord w, wordToBoolWord_boolWordToWord w⟩

/-- Evaluation homomorphism from `BalancedWord` to `Matrix V V ℂ` sending `L` to
`loweringMatrix G α` and `R` to `raisingMatrix G α`. -/
noncomputable def wordEval {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : V) : BalancedWord →* Matrix V V ℂ :=
  FreeMonoid.lift fun a ↦ match a with
    | .L => SimpleGraph.loweringMatrix G α
    | .R => SimpleGraph.raisingMatrix G α

/-- Unfolding lemma for `wordEval`. -/
theorem wordEval_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V) :
    wordEval G α = FreeMonoid.lift fun a ↦ match a with
      | .L => SimpleGraph.loweringMatrix G α
      | .R => SimpleGraph.raisingMatrix G α :=
  rfl

@[simp]
theorem wordEval_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V) :
    wordEval G α 1 = 1 := map_one _

@[simp]
theorem wordEval_mul {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V)
    (W₁ W₂ : BalancedWord) :
    wordEval G α (W₁ * W₂) = wordEval G α W₁ * wordEval G α W₂ := map_mul _ W₁ W₂

@[simp]
theorem wordEval_of_L {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V) :
    wordEval G α (FreeMonoid.of .L) = SimpleGraph.loweringMatrix G α := by simp [wordEval]

@[simp]
theorem wordEval_of_R {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V) :
    wordEval G α (FreeMonoid.of .R) = SimpleGraph.raisingMatrix G α := by simp [wordEval]

@[simp]
theorem wordEval_wordL {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V) :
    wordEval G α wordL = SimpleGraph.loweringMatrix G α := wordEval_of_L G α

@[simp]
theorem wordEval_wordR {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V) :
    wordEval G α wordR = SimpleGraph.raisingMatrix G α := wordEval_of_R G α

/-- `wordEval G α W` agrees with `SimpleGraph.evalRL G α (wordToBoolWord W)`. -/
theorem wordEval_eq_evalRL {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V)
    (W : BalancedWord) : wordEval G α W = SimpleGraph.evalRL G α (wordToBoolWord W) := by
  have hhom : wordEval G α = (SimpleGraph.evalRL G α).comp wordToBoolWord := by
    ext1 a
    cases a <;> simp
  exact DFunLike.congr_fun hhom W

/-- On a connected finite simple graph `G`, every word evaluation `wordEval G α W` lies in
`SimpleGraph.subconstituentAlgebra G α`. -/
theorem wordEval_mem_subconstituentAlgebra {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (α : V) (W : BalancedWord) :
    wordEval G α W ∈ SimpleGraph.subconstituentAlgebra G α := by
  rw [wordEval_eq_evalRL]
  exact SimpleGraph.evalRL_mem_subconstituentAlgebra hconn α _

/-- On any connected finite simple graph `G` that is thin at `α`, any two balanced words in the
raising and lowering matrices commute. -/
theorem commute_wordEval_of_isThinAt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {α : V} (hthin : G.IsThinAt α)
    {F H : BalancedWord} (hF : IsBalanced F) (hH : IsBalanced H) :
    Commute (wordEval G α F) (wordEval G α H) := by
  rw [wordEval_eq_evalRL, wordEval_eq_evalRL]
  exact SimpleGraph.commute_evalRL_of_isThinAt hconn hthin
    ((isBalancedRL_wordToBoolWord_iff F).mpr hF)
    ((isBalancedRL_wordToBoolWord_iff H).mpr hH)

/-- A connected bipartite finite simple graph `G` is thin with respect to `α` if and only if any
two balanced words in the raising and lowering matrices commute. -/
theorem isThinAt_iff_balanced_word_commute {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (α : V) :
    G.IsThinAt α ↔
      ∀ F H : BalancedWord, IsBalanced F → IsBalanced H →
        Commute (wordEval G α F) (wordEval G α H) := by
  rw [SimpleGraph.isThinAt_iff_balanced_commute hconn hbip]
  constructor
  · intro hbal F H hF hH
    rw [wordEval_eq_evalRL, wordEval_eq_evalRL]
    exact hbal (wordToBoolWord F) (wordToBoolWord H)
      ((isBalancedRL_wordToBoolWord_iff F).mpr hF)
      ((isBalancedRL_wordToBoolWord_iff H).mpr hH)
  · intro hbal w₁ w₂ hw₁ hw₂
    obtain ⟨F, rfl⟩ := wordToBoolWord_surjective w₁
    obtain ⟨H, rfl⟩ := wordToBoolWord_surjective w₂
    rw [← wordEval_eq_evalRL, ← wordEval_eq_evalRL]
    exact hbal F H ((isBalancedRL_wordToBoolWord_iff F).mp hw₁)
      ((isBalancedRL_wordToBoolWord_iff H).mp hw₂)

/-- Evaluation of `FreeLRAlgebra` into `Matrix V V ℂ` sending `L` to `loweringMatrix G α` and `R`
to `raisingMatrix G α`. -/
noncomputable def freeAlgEval {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : V) : FreeLRAlgebra →ₐ[ℂ] Matrix V V ℂ :=
  FreeAlgebra.lift ℂ fun a ↦ match a with
    | .L => SimpleGraph.loweringMatrix G α
    | .R => SimpleGraph.raisingMatrix G α

/-- Unfolding lemma for `freeAlgEval`. -/
theorem freeAlgEval_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V) :
    freeAlgEval G α = FreeAlgebra.lift ℂ fun a ↦ match a with
      | .L => SimpleGraph.loweringMatrix G α
      | .R => SimpleGraph.raisingMatrix G α :=
  rfl

/-- On embedded words `wordToAlg W`, `freeAlgEval G α` agrees with `wordEval G α W`. -/
@[simp]
theorem freeAlgEval_wordToAlg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : V) (W : BalancedWord) :
    freeAlgEval G α (wordToAlg W) = wordEval G α W := by
  have hhom : (freeAlgEval G α).toMonoidHom.comp wordToAlg = wordEval G α := by
    ext1 a
    cases a
    · change freeAlgEval G α (wordToAlg (FreeMonoid.of .L)) = wordEval G α (FreeMonoid.of .L)
      rw [wordToAlg_of, freeAlgEval_def, FreeAlgebra.lift_ι_apply, wordEval_of_L]
    · change freeAlgEval G α (wordToAlg (FreeMonoid.of .R)) = wordEval G α (FreeMonoid.of .R)
      rw [wordToAlg_of, freeAlgEval_def, FreeAlgebra.lift_ι_apply, wordEval_of_R]
  exact DFunLike.congr_fun hhom W

@[simp]
theorem freeAlgEval_genL {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V) :
    freeAlgEval G α genL = SimpleGraph.loweringMatrix G α := by
  rw [← wordToAlg_wordL, freeAlgEval_wordToAlg, wordEval_wordL]

@[simp]
theorem freeAlgEval_genR {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (α : V) :
    freeAlgEval G α genR = SimpleGraph.raisingMatrix G α := by
  rw [← wordToAlg_wordR, freeAlgEval_wordToAlg, wordEval_wordR]

/-- On a connected finite simple graph `G`, every element in the image of `freeAlgEval G α`
belongs to `SimpleGraph.subconstituentAlgebra G α`. -/
theorem freeAlgEval_mem_subconstituentAlgebra {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (α : V) (x : FreeLRAlgebra) :
    freeAlgEval G α x ∈ SimpleGraph.subconstituentAlgebra G α := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 a =>
    cases a
    · change freeAlgEval G α genL ∈ SimpleGraph.subconstituentAlgebra G α
      rw [freeAlgEval_genL]
      exact SimpleGraph.loweringMatrix_mem_subconstituentAlgebra hconn α
    · change freeAlgEval G α genR ∈ SimpleGraph.subconstituentAlgebra G α
      rw [freeAlgEval_genR]
      exact SimpleGraph.raisingMatrix_mem_subconstituentAlgebra hconn α
  | mul a b ha hb =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb

/-- When `G` is connected and thin at `α`, `freeAlgEval G α` vanishes on `balancedIdeal`. -/
theorem freeAlgEval_eq_zero_of_mem_balancedIdeal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (α : V) (hthin : G.IsThinAt α)
    {x : FreeLRAlgebra} (hx : x ∈ balancedIdeal) :
    freeAlgEval G α x = 0 := by
  have hker : balancedIdeal ≤ TwoSidedIdeal.ker (freeAlgEval G α).toRingHom := by
    rw [balancedIdeal_eq_span, TwoSidedIdeal.span_le]
    rintro y ⟨F, H, _, _, hF, hH, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker (freeAlgEval G α).toRingHom]
    change freeAlgEval G α (wordToAlg (F * H) - wordToAlg (H * F)) = 0
    rw [map_sub, freeAlgEval_wordToAlg, freeAlgEval_wordToAlg, wordEval_mul, wordEval_mul,
      (commute_wordEval_of_isThinAt hconn hthin hF hH).eq, sub_self]
  exact (TwoSidedIdeal.mem_ker (freeAlgEval G α).toRingHom).mp (hker hx)

/-- Corestriction of `freeAlgEval G α` to `G.subconstituentAlgebra α` for a connected finite
simple graph `G`. -/
noncomputable def freeAlgToSubconstituent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (α : V) :
    FreeLRAlgebra →ₐ[ℂ] G.subconstituentAlgebra α :=
  (freeAlgEval G α).codRestrict (G.subconstituentAlgebra α)
    (freeAlgEval_mem_subconstituentAlgebra hconn α)

/-- Vanishing of `freeAlgToSubconstituent` on `balancedIdeal` when `G` is thin at `α`. -/
theorem freeAlgToSubconstituent_eq_zero_of_mem_balancedIdeal
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected)
    (α : V) (hthin : G.IsThinAt α) {a : FreeLRAlgebra} (ha : a ∈ balancedIdeal) :
    (freeAlgToSubconstituent G hconn α).toRingHom.toNonUnitalRingHom a = 0 :=
  Subtype.ext (freeAlgEval_eq_zero_of_mem_balancedIdeal hconn α hthin ha)

/-- Nonunital ring homomorphism descending `freeAlgToSubconstituent` to `BalancedAlgebra`. -/
noncomputable def balancedAlgebraRingHom {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (α : V) (hthin : G.IsThinAt α) :
    BalancedAlgebra →ₙ+* G.subconstituentAlgebra α :=
  TwoSidedIdeal.Quotient.lift balancedIdeal
    (freeAlgToSubconstituent G hconn α).toRingHom.toNonUnitalRingHom
    (fun _ ha ↦ freeAlgToSubconstituent_eq_zero_of_mem_balancedIdeal hconn α hthin ha)

@[simp]
theorem balancedAlgebraRingHom_mk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (α : V) (hthin : G.IsThinAt α)
    (a : FreeLRAlgebra) :
    balancedAlgebraRingHom G hconn α hthin (TwoSidedIdeal.Quotient.mk balancedIdeal a) =
      freeAlgToSubconstituent G hconn α a :=
  TwoSidedIdeal.Quotient.lift_mk balancedIdeal
    (freeAlgToSubconstituent G hconn α).toRingHom.toNonUnitalRingHom
    (fun _ ha ↦ freeAlgToSubconstituent_eq_zero_of_mem_balancedIdeal hconn α hthin ha) a

/-- Canonical `ℂ`-algebra homomorphism from `BalancedAlgebra` to `G.subconstituentAlgebra α`
when `G` is connected and thin at `α`. -/
noncomputable def balancedAlgebraToSubconstituent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (α : V) (hthin : G.IsThinAt α) :
    BalancedAlgebra →ₐ[ℂ] G.subconstituentAlgebra α where
  toFun := balancedAlgebraRingHom G hconn α hthin
  map_one' := by
    rw [← TwoSidedIdeal.Quotient.mk_one balancedIdeal, balancedAlgebraRingHom_mk, map_one]
  map_mul' := (balancedAlgebraRingHom G hconn α hthin).map_mul'
  map_zero' := (balancedAlgebraRingHom G hconn α hthin).map_zero'
  map_add' := (balancedAlgebraRingHom G hconn α hthin).map_add'
  commutes' := fun r ↦ by
    have halg : algebraMap ℂ BalancedAlgebra r =
        TwoSidedIdeal.Quotient.mk balancedIdeal (algebraMap ℂ FreeLRAlgebra r) :=
      (Ideal.Quotient.mk_algebraMap (R₁ := ℂ) (A := FreeLRAlgebra)
        (I := balancedIdeal.asIdeal) r).symm.trans
        (TwoSidedIdeal.Quotient.idealQuotientMk_asIdeal_eq_mk balancedIdeal _)
    rw [halg]
    change balancedAlgebraRingHom G hconn α hthin
      (TwoSidedIdeal.Quotient.mk balancedIdeal (algebraMap ℂ FreeLRAlgebra r)) =
      algebraMap ℂ (G.subconstituentAlgebra α) r
    rw [balancedAlgebraRingHom_mk, AlgHom.commutes]

@[simp]
theorem balancedAlgebraToSubconstituent_mk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (α : V) (hthin : G.IsThinAt α)
    (a : FreeLRAlgebra) :
    (balancedAlgebraToSubconstituent G hconn α hthin
      (TwoSidedIdeal.Quotient.mk balancedIdeal a) : Matrix V V ℂ) = freeAlgEval G α a := by
  have h : balancedAlgebraToSubconstituent G hconn α hthin
      (TwoSidedIdeal.Quotient.mk balancedIdeal a) =
      balancedAlgebraRingHom G hconn α hthin
        (TwoSidedIdeal.Quotient.mk balancedIdeal a) := rfl
  rw [h, balancedAlgebraRingHom_mk]
  rfl

/-- Evaluation of `balancedAlgebraToSubconstituent` on the quotient class of `wordToAlg W`. -/
theorem balancedAlgebraToSubconstituent_wordToAlg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (α : V) (hthin : G.IsThinAt α)
    (W : BalancedWord) :
    (balancedAlgebraToSubconstituent G hconn α hthin
      (TwoSidedIdeal.Quotient.mk balancedIdeal (wordToAlg W)) : Matrix V V ℂ) =
      wordEval G α W := by
  rw [balancedAlgebraToSubconstituent_mk, freeAlgEval_wordToAlg]

end Bridge

end Papers.arxiv_2305_00102
