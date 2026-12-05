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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Auxiliary Loopless Finite Multigraphs and Degree Bounds

This file develops loopless finite multigraphs (`EdgeMultigraph`) represented by symmetric
edge-multiplicity functions together with structural bounds for the auxiliary multigraph attached
to a nice square-clique configuration (`IsSquareAuxMultigraph`).

## Main declarations

* `EdgeMultigraph`, `EdgeMultigraph.deg`, `EdgeMultigraph.deg_def`, `EdgeMultigraph.mult_le_deg`,
  `EdgeMultigraph.edgeCount`, `EdgeMultigraph.edgeCount_def`,
  `EdgeMultigraph.sum_deg_eq_two_mul_edgeCount`: loopless finite multigraphs, degree, edge count,
  and handshaking.
* `EdgeMultigraph.underlying`, `EdgeMultigraph.underlying_def`, `EdgeMultigraph.underlying_adj`,
  `EdgeMultigraph.deg_eq_sum_neighborFinset`, `EdgeMultigraph.deg_pos_iff_underlying_degree_pos`:
  underlying simple graph API.
* `EdgeMultigraph.sum_mult_disjoint_add_two_mul`, `EdgeMultigraph.sum_mult_disjoint_le`,
  `EdgeMultigraph.sum_testMultigraph_identity`, `EdgeMultigraph.testMultigraph_bound`:
  disjoint-edge and test-multigraph identities.
* `EdgeMultigraph.IsSquareAuxMultigraph`, `EdgeMultigraph.isSquareAuxMultigraph_iff`:
  auxiliary multigraph predicate.
* `EdgeMultigraph.IsSquareAuxMultigraph.two_le_underlying_degree`,
  `EdgeMultigraph.IsSquareAuxMultigraph.edgeCount_add_mult_le_deg_add_two_mul`,
  `EdgeMultigraph.IsSquareAuxMultigraph.sum_mult_erase_ge`,
  `EdgeMultigraph.IsSquareAuxMultigraph.deg_mul_pred_ge`,
  `EdgeMultigraph.IsSquareAuxMultigraph.four_le_underlying_degree`,
  `EdgeMultigraph.IsSquareAuxMultigraph.sum_four_cross_mult_ge`,
  `EdgeMultigraph.IsSquareAuxMultigraph.underlying_connected`,
  `EdgeMultigraph.IsSquareAuxMultigraph.card_le_six`,
  `EdgeMultigraph.IsSquareAuxMultigraph.five_le_card`,
  `EdgeMultigraph.IsSquareAuxMultigraph.not_underlying_eq_top_of_card_six_of_gt`: degree,
  cross-edge, connectivity, and cardinality bounds.

## Source correspondence

* Construction `\label{construction-H*}` and Remark `\label{remark-basic}`
  (`Clique-bound-2-generate-graph-Nov6.tex`, lines 462–484): `EdgeMultigraph`,
  `EdgeMultigraph.sum_mult_disjoint_add_two_mul`, `EdgeMultigraph.sum_mult_disjoint_le`,
  `IsSquareAuxMultigraph`.
* Double-counting inequality `\eqref{equa:degreesum}` in Claims `\label{lem:H0trianglegfree}` and
  `\label{lem:H0complete}` (`Clique-bound-2-generate-graph-Nov6.tex`, lines 741–748, 1417–1421):
  `EdgeMultigraph.sum_testMultigraph_identity`, `EdgeMultigraph.testMultigraph_bound`,
  `IsSquareAuxMultigraph.not_underlying_eq_top_of_card_six_of_gt`.
* Claim `\label{lem:degreeinH*}` (`Clique-bound-2-generate-graph-Nov6.tex`, lines 492–532):
  `IsSquareAuxMultigraph.two_le_underlying_degree`,
  `IsSquareAuxMultigraph.edgeCount_add_mult_le_deg_add_two_mul`,
  `IsSquareAuxMultigraph.sum_mult_erase_ge`, `IsSquareAuxMultigraph.deg_mul_pred_ge`,
  `IsSquareAuxMultigraph.four_le_underlying_degree`.
* Claim `\label{size>6}` and Claim `\label{size 6}` (`Clique-bound-2-generate-graph-Nov6.tex`,
  lines 536–578): `IsSquareAuxMultigraph.underlying_connected`,
  `IsSquareAuxMultigraph.card_le_six`, `IsSquareAuxMultigraph.five_le_card`.
* Claim `\label{claim:edgesum}` (`Clique-bound-2-generate-graph-Nov6.tex`, lines 716–724):
  `IsSquareAuxMultigraph.sum_four_cross_mult_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_02914

open SimpleGraph

/-! ### Loopless finite multigraphs -/

/-- A loopless multigraph on vertex type `T`, given by a symmetric natural-valued edge-multiplicity
function vanishing on the diagonal. -/
@[ext]
structure EdgeMultigraph (T : Type*) where
  /-- Multiplicity of edges between two vertices. -/
  mult : T → T → ℕ
  /-- Edge multiplicity is symmetric. -/
  symm : ∀ u v, mult u v = mult v u
  /-- Every vertex has zero self-loop multiplicity. -/
  loopless : ∀ v, mult v v = 0

attribute [simp, grind =] EdgeMultigraph.loopless

section EdgeMultigraphBasic

variable {T : Type*}

/-- The underlying simple graph of a multigraph `H`, with an edge between `u` and `v` precisely
when `H.mult u v` is positive. -/
def EdgeMultigraph.underlying (H : EdgeMultigraph T) : SimpleGraph T where
  Adj u v := 0 < H.mult u v
  symm := ⟨fun _ _ h ↦ by rwa [H.symm]⟩
  loopless := ⟨fun v h ↦ by simp at h⟩

/-- Unfolding equation for `EdgeMultigraph.underlying`. -/
theorem EdgeMultigraph.underlying_def (H : EdgeMultigraph T) :
    H.underlying =
      { Adj := fun u v ↦ 0 < H.mult u v
        symm := ⟨fun _ _ h ↦ by rwa [H.symm]⟩
        loopless := ⟨fun v h ↦ by simp at h⟩ } := by
  rfl

@[simp, grind =]
theorem EdgeMultigraph.underlying_adj (H : EdgeMultigraph T) (u v : T) :
    H.underlying.Adj u v ↔ 0 < H.mult u v := by
  rfl

/-- Adjacency in the underlying simple graph of `H` is decidable. -/
instance EdgeMultigraph.instDecidableRelUnderlyingAdj (H : EdgeMultigraph T) :
    DecidableRel H.underlying.Adj :=
  fun u v ↦ decidable_of_iff' (0 < H.mult u v) (H.underlying_adj u v)

private lemma sum_mult_on_even (H : EdgeMultigraph T) (s : Finset T) :
    2 ∣ ∑ v ∈ s, ∑ u ∈ s, H.mult v u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨(∑ u ∈ s, H.mult x u) + k, ?_⟩
    rw [Finset.sum_insert hx, Finset.sum_insert hx, H.loopless x, zero_add]
    have hrow : ∑ v ∈ s, ∑ u ∈ insert x s, H.mult v u =
        (∑ v ∈ s, H.mult x v) + ∑ v ∈ s, ∑ u ∈ s, H.mult v u := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_insert hx, H.symm v x]
    rw [hrow, hk]; omega

end EdgeMultigraphBasic

section EdgeMultigraphFintype

variable {T : Type*} [Fintype T]

/-- The degree of a vertex `v` in a finite multigraph `H`, defined as the sum of multiplicities of
all edges incident with `v`. -/
def EdgeMultigraph.deg (H : EdgeMultigraph T) (v : T) : ℕ :=
  ∑ u : T, H.mult v u

/-- Unfolding equation for `EdgeMultigraph.deg`. -/
theorem EdgeMultigraph.deg_def (H : EdgeMultigraph T) (v : T) :
    H.deg v = ∑ u : T, H.mult v u := by
  rfl

/-- Each single edge multiplicity `H.mult u v` is at most the vertex degree `H.deg u`. -/
theorem EdgeMultigraph.mult_le_deg (H : EdgeMultigraph T) (u v : T) :
    H.mult u v ≤ H.deg u := by
  rw [EdgeMultigraph.deg_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

/-- The total number of edges (counted with multiplicity) in a finite multigraph `H`. -/
def EdgeMultigraph.edgeCount (H : EdgeMultigraph T) : ℕ :=
  (∑ v : T, H.deg v) / 2

/-- Unfolding equation for `EdgeMultigraph.edgeCount`. -/
theorem EdgeMultigraph.edgeCount_def (H : EdgeMultigraph T) :
    H.edgeCount = (∑ v : T, H.deg v) / 2 := by
  rfl

/-- Handshaking lemma for a loopless finite multigraph: the sum of vertex degrees equals twice
the total number of edges. -/
theorem EdgeMultigraph.sum_deg_eq_two_mul_edgeCount (H : EdgeMultigraph T) :
    ∑ v : T, H.deg v = 2 * H.edgeCount := by
  rw [EdgeMultigraph.edgeCount_def]
  exact (Nat.mul_div_cancel' (sum_mult_on_even H Finset.univ)).symm

/-- The multigraph degree of `v` equals the sum of multiplicities over its neighbors in the
underlying simple graph. -/
theorem EdgeMultigraph.deg_eq_sum_neighborFinset (H : EdgeMultigraph T)
    [DecidableRel H.underlying.Adj] (v : T) :
    H.deg v = ∑ u ∈ H.underlying.neighborFinset v, H.mult v u := by
  rw [EdgeMultigraph.deg_def]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
  rw [mem_neighborFinset, EdgeMultigraph.underlying_adj] at hu; omega

/-- A vertex has positive multigraph degree if and only if it has positive degree in the
underlying simple graph. -/
theorem EdgeMultigraph.deg_pos_iff_underlying_degree_pos (H : EdgeMultigraph T)
    [DecidableRel H.underlying.Adj] (v : T) :
    0 < H.deg v ↔ 0 < H.underlying.degree v := by
  rw [H.deg_eq_sum_neighborFinset v, ← card_neighborFinset_eq_degree, Finset.card_pos]
  refine ⟨fun hpos ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hpos; omega
  · have hmu : 0 < H.mult v u := (mem_neighborFinset _ _ _).mp hu
    have hle := Finset.single_le_sum (f := H.mult v) (fun _ _ ↦ Nat.zero_le _) hu
    omega

end EdgeMultigraphFintype

section EdgeMultigraphDisjoint

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Double-counting identity partitioning ordered edge pairs into edges disjoint from `{u, v}` and
edges incident to `u` or `v`. -/
theorem EdgeMultigraph.sum_mult_disjoint_add_two_mul (H : EdgeMultigraph T) {u v : T}
    (huv : u ≠ v) :
    (∑ a ∈ (Finset.univ.erase u).erase v, ∑ b ∈ (Finset.univ.erase u).erase v, H.mult a b) +
      2 * (H.deg u + H.deg v - H.mult u v) = 2 * H.edgeCount := by
  let R : Finset T := (Finset.univ.erase u).erase v
  have hvu : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have split1 : ∀ f : T → ℕ, ∑ x : T, f x = f u + f v + ∑ x ∈ R, f x := fun f ↦ by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ u), ← Finset.add_sum_erase _ f hvu, add_assoc]
  have hdu : H.deg u = H.mult u v + ∑ a ∈ R, H.mult u a := by
    rw [EdgeMultigraph.deg_def, split1, H.loopless u, zero_add]
  have hdv : H.deg v = H.mult u v + ∑ a ∈ R, H.mult v a := by
    rw [EdgeMultigraph.deg_def, split1, H.symm v u, H.loopless v, add_zero]
  have htot : 2 * H.edgeCount = H.deg u + H.deg v +
      ((∑ a ∈ R, H.mult u a) + (∑ a ∈ R, H.mult v a) + ∑ a ∈ R, ∑ b ∈ R, H.mult a b) := by
    rw [← H.sum_deg_eq_two_mul_edgeCount, split1 H.deg]; congr 1
    have hinner : ∑ a ∈ R, H.deg a =
        ∑ a ∈ R, (H.mult u a + H.mult v a + ∑ b ∈ R, H.mult a b) :=
      Finset.sum_congr rfl fun a _ ↦ by rw [EdgeMultigraph.deg_def, split1, H.symm a u, H.symm a v]
    rw [hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
  change (∑ a ∈ R, ∑ b ∈ R, H.mult a b) + 2 * (H.deg u + H.deg v - H.mult u v) = 2 * H.edgeCount
  omega

/-- Upper bound on twice the number of edges disjoint from `{u, v}` under an edge-incidence degree
inequality on `(u, v)`. -/
theorem EdgeMultigraph.sum_mult_disjoint_le (H : EdgeMultigraph T) {D : ℕ} {u v : T}
    (huv : u ≠ v) (h : H.edgeCount + H.mult u v + 2 ≤ H.deg u + H.deg v + D) :
    ∑ a ∈ (Finset.univ.erase u).erase v, ∑ b ∈ (Finset.univ.erase u).erase v, H.mult a b + 4 ≤
      2 * D := by
  have hid := H.sum_mult_disjoint_add_two_mul huv
  have hle := H.mult_le_deg u v; omega

end EdgeMultigraphDisjoint

section TestMultigraph

variable {T : Type*} [Fintype T]

private lemma sum_testMultigraph_add_diag (H H₁ : EdgeMultigraph T) :
    (∑ u : T, ∑ v : T, H₁.mult u v * (H.deg u + H.deg v - H.mult u v)) +
      (∑ u : T, ∑ v : T, H₁.mult u v * H.mult u v) =
      2 * ∑ u : T, H₁.deg u * H.deg u := by
  rw [← Finset.sum_add_distrib]
  have hinner : ∑ x : T, ((∑ v : T, H₁.mult x v * (H.deg x + H.deg v - H.mult x v)) +
      ∑ v : T, H₁.mult x v * H.mult x v) =
      ∑ u : T, ∑ v : T, (H₁.mult u v * H.deg u + H₁.mult u v * H.deg v) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hle : H.mult u v ≤ H.deg u + H.deg v :=
      le_trans (H.mult_le_deg u v) (Nat.le_add_right _ _)
    rw [← Nat.mul_add, Nat.sub_add_cancel hle, Nat.mul_add]
  rw [hinner]
  have hsplit : ∑ u : T, ∑ v : T, (H₁.mult u v * H.deg u + H₁.mult u v * H.deg v) =
      (∑ u : T, ∑ v : T, H₁.mult u v * H.deg u) +
        ∑ u : T, ∑ v : T, H₁.mult u v * H.deg v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib
  have h1 : ∑ u : T, ∑ v : T, H₁.mult u v * H.deg u = ∑ u : T, H₁.deg u * H.deg u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_mul, ← H₁.deg_def u]
  have h2 : ∑ u : T, ∑ v : T, H₁.mult u v * H.deg v = ∑ v : T, H₁.deg v * H.deg v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul]; congr 1
    rw [H₁.deg_def v]
    exact Finset.sum_congr rfl fun u _ ↦ H₁.symm u v
  rw [hsplit, h1, h2]; omega

/-- Symmetric double-counting identity comparing incident-edge multiplicity weights between two
loopless finite multigraphs `H` and `H₁` on the same vertex type. -/
theorem EdgeMultigraph.sum_testMultigraph_identity (H H₁ : EdgeMultigraph T) :
    (∑ u : T, ∑ v : T, H₁.mult u v * (H.deg u + H.deg v - H.mult u v)) =
      (∑ u : T, ∑ v : T, H.mult u v * (H₁.deg u + H₁.deg v - H₁.mult u v)) := by
  have hA := sum_testMultigraph_add_diag H H₁
  have hB := sum_testMultigraph_add_diag H₁ H
  have hdiag : (∑ u : T, ∑ v : T, H₁.mult u v * H.mult u v) =
      ∑ u : T, ∑ v : T, H.mult u v * H₁.mult u v :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _
  have hdeg : (∑ u : T, H₁.deg u * H.deg u) = ∑ u : T, H.deg u * H₁.deg u :=
    Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _
  omega

/-- Double-counting upper bound obtained by testing `H` against a multigraph `H₁` supported on
positive-multiplicity edges of `H` whose edge-incidence count on `H` is bounded by `η`. -/
theorem EdgeMultigraph.testMultigraph_bound (H H₁ : EdgeMultigraph T) {D η : ℕ}
    (hsub : ∀ u v, 0 < H₁.mult u v → 0 < H.mult u v)
    (hinc : ∀ u v, 0 < H.mult u v → H.edgeCount + H.mult u v + 2 ≤ H.deg u + H.deg v + D)
    (hη : ∀ u v, 0 < H.mult u v → H₁.deg u + H₁.deg v - H₁.mult u v ≤ η) :
    H₁.edgeCount * (H.edgeCount + 2) ≤ η * H.edgeCount + H₁.edgeCount * D := by
  have hL : ∑ u : T, ∑ v : T, H₁.mult u v * (H.edgeCount + 2) ≤
      (∑ u : T, ∑ v : T, H₁.mult u v * (H.deg u + H.deg v - H.mult u v)) +
        ∑ u : T, ∑ v : T, H₁.mult u v * D := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rcases Nat.eq_zero_or_pos (H₁.mult u v) with h0 | hpos
    · simp [h0]
    · have hHpos := hsub u v hpos
      have hi := hinc u v hHpos
      have hmle := H.mult_le_deg u v
      have hstep : H.edgeCount + 2 ≤ (H.deg u + H.deg v - H.mult u v) + D := by omega
      calc H₁.mult u v * (H.edgeCount + 2)
          ≤ H₁.mult u v * ((H.deg u + H.deg v - H.mult u v) + D) := Nat.mul_le_mul_left _ hstep
        _ = H₁.mult u v * (H.deg u + H.deg v - H.mult u v) + H₁.mult u v * D := Nat.mul_add _ _ _
  have hR : ∑ u : T, ∑ v : T, H.mult u v * (H₁.deg u + H₁.deg v - H₁.mult u v) ≤
      ∑ u : T, ∑ v : T, H.mult u v * η := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    rcases Nat.eq_zero_or_pos (H.mult u v) with h0 | hpos
    · simp [h0]
    · exact Nat.mul_le_mul_left _ (hη u v hpos)
  have hconst : ∀ (G : EdgeMultigraph T) (k : ℕ),
      (∑ u : T, ∑ v : T, G.mult u v * k) = 2 * G.edgeCount * k := by
    intro G k
    calc (∑ u : T, ∑ v : T, G.mult u v * k)
        = (∑ u : T, G.deg u * k) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_mul, ← G.deg_def u]
      _ = (∑ u : T, G.deg u) * k := (Finset.sum_mul _ _ _).symm
      _ = 2 * G.edgeCount * k := by rw [G.sum_deg_eq_two_mul_edgeCount]
  rw [hconst H₁ (H.edgeCount + 2), hconst H₁ D, H.sum_testMultigraph_identity H₁] at hL
  rw [hconst H η] at hR
  have hcomb : 2 * (H₁.edgeCount * (H.edgeCount + 2)) ≤
      2 * (η * H.edgeCount + H₁.edgeCount * D) := by
    have ha : 2 * (H₁.edgeCount * (H.edgeCount + 2)) = 2 * H₁.edgeCount * (H.edgeCount + 2) :=
      (Nat.mul_assoc _ _ _).symm
    have hb : 2 * H.edgeCount * η + 2 * H₁.edgeCount * D =
        2 * (η * H.edgeCount + H₁.edgeCount * D) := by
      rw [Nat.mul_assoc, Nat.mul_comm H.edgeCount η, Nat.mul_assoc, ← Nat.mul_add]
    omega
  omega

end TestMultigraph

/-! ### Auxiliary multigraph of a nice square-clique configuration -/

namespace EdgeMultigraph

/-- Structural properties satisfied by the auxiliary multigraph `H` on `T` associated with a nice
square-clique configuration of maximum-degree bound `D`. -/
structure IsSquareAuxMultigraph {T : Type*} [Fintype T] (H : EdgeMultigraph T) (D : ℕ) :
    Prop where
  /-- Every vertex in `T` has positive degree in `H`. -/
  deg_pos : ∀ v : T, 0 < H.deg v
  /-- Every vertex in `T` has degree at most `D` in `H`. -/
  deg_le : ∀ v : T, H.deg v ≤ D
  /-- Every edge `(u, v)` of positive multiplicity is incident with all but at most `D - 2` other
  edges of `H`. -/
  edge_inc : ∀ u v : T, 0 < H.mult u v → H.edgeCount + H.mult u v + 2 ≤ H.deg u + H.deg v + D
  /-- Every vertex in `T` satisfies `H.edgeCount + 3 ≤ 2 * D + H.deg v`. -/
  deg_ge_sub_two_mul : ∀ v : T, H.edgeCount + 3 ≤ 2 * D + H.deg v

/-- Unbundled characterization of `EdgeMultigraph.IsSquareAuxMultigraph H D`. -/
theorem isSquareAuxMultigraph_iff {T : Type*} [Fintype T] {H : EdgeMultigraph T} {D : ℕ} :
    H.IsSquareAuxMultigraph D ↔
      (∀ v : T, 0 < H.deg v) ∧
      (∀ v : T, H.deg v ≤ D) ∧
      (∀ u v : T, 0 < H.mult u v → H.edgeCount + H.mult u v + 2 ≤ H.deg u + H.deg v + D) ∧
      (∀ v : T, H.edgeCount + 3 ≤ 2 * D + H.deg v) :=
  ⟨fun h ↦ ⟨h.deg_pos, h.deg_le, h.edge_inc, h.deg_ge_sub_two_mul⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

section SquareAuxMultigraph

variable {T : Type*}

/-- Every vertex in the underlying simple graph of `H` has degree at least `2` whenever
`2 * D < H.edgeCount + 2`. -/
theorem IsSquareAuxMultigraph.two_le_underlying_degree [Fintype T] {H : EdgeMultigraph T}
    [DecidableRel H.underlying.Adj] {D : ℕ} (hH : H.IsSquareAuxMultigraph D)
    (hm : 2 * D < H.edgeCount + 2) (v : T) :
    2 ≤ H.underlying.degree v := by
  have hpos : 0 < H.underlying.degree v :=
    (H.deg_pos_iff_underlying_degree_pos v).mp (hH.deg_pos v)
  by_contra hlt
  have h1 : (H.underlying.neighborFinset v).card = 1 := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
  have hmem : u ∈ H.underlying.neighborFinset v := by simp [hu]
  have hmu : 0 < H.mult v u := (mem_neighborFinset _ _ _).mp hmem
  have hdegv : H.deg v = H.mult v u := by
    rw [H.deg_eq_sum_neighborFinset v, hu, Finset.sum_singleton]
  have hinc := hH.edge_inc v u hmu
  have hdu := hH.deg_le u
  omega

/-- For any positive-multiplicity edge `(v, w)`, we have
`H.edgeCount + H.mult v w + 2 ≤ H.deg v + 2 * D`. -/
theorem IsSquareAuxMultigraph.edgeCount_add_mult_le_deg_add_two_mul [Fintype T]
    {H : EdgeMultigraph T} {D : ℕ} (hH : H.IsSquareAuxMultigraph D) {v w : T}
    (hw : 0 < H.mult v w) :
    H.edgeCount + H.mult v w + 2 ≤ H.deg v + 2 * D := by
  have hinc := hH.edge_inc v w hw
  have hdw := hH.deg_le w
  omega

/-- Removing any single neighbor `w` of `v` leaves multiplicity sum at least
`H.edgeCount + 2 - 2 * D`, stated additively as `H.edgeCount + 2 ≤ sum + 2 * D`. -/
theorem IsSquareAuxMultigraph.sum_mult_erase_ge [Fintype T] [DecidableEq T]
    {H : EdgeMultigraph T} [DecidableRel H.underlying.Adj] {D : ℕ}
    (hH : H.IsSquareAuxMultigraph D) {v w : T} (hw : w ∈ H.underlying.neighborFinset v) :
    H.edgeCount + 2 ≤ (∑ u ∈ (H.underlying.neighborFinset v).erase w, H.mult v u) + 2 * D := by
  have hpos : 0 < H.mult v w := (mem_neighborFinset _ _ _).mp hw
  have hbound := hH.edgeCount_add_mult_le_deg_add_two_mul hpos
  have hsum : H.mult v w + ∑ u ∈ (H.underlying.neighborFinset v).erase w, H.mult v u = H.deg v := by
    rw [Finset.add_sum_erase _ _ hw, ← H.deg_eq_sum_neighborFinset v]
  omega

/-- Multiplicative lower bound relating `H.deg v` and the underlying degree
`H.underlying.degree v`. -/
theorem IsSquareAuxMultigraph.deg_mul_pred_ge [Fintype T] {H : EdgeMultigraph T}
    [DecidableRel H.underlying.Adj] {D : ℕ} (hH : H.IsSquareAuxMultigraph D) (v : T) :
    H.underlying.degree v * (H.edgeCount + 2) ≤
      (H.underlying.degree v - 1) * H.deg v + H.underlying.degree v * (2 * D) := by
  let N : Finset T := H.underlying.neighborFinset v
  have hNcard : N.card = H.underlying.degree v := card_neighborFinset_eq_degree _ _
  have hpos : 0 < N.card := by
    rw [hNcard]
    exact (H.deg_pos_iff_underlying_degree_pos v).mp (hH.deg_pos v)
  classical
  have hle : ∑ w ∈ N, (H.edgeCount + 2) ≤
      ∑ w ∈ N, ((∑ u ∈ N.erase w, H.mult v u) + 2 * D) :=
    Finset.sum_le_sum fun w hw ↦ hH.sum_mult_erase_ge hw
  rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hle
  have hdouble : H.deg v + ∑ w ∈ N, ∑ u ∈ N.erase w, H.mult v u = N.card * H.deg v := by
    have h1 : (∑ w ∈ N, H.mult v w) + ∑ w ∈ N, ∑ u ∈ N.erase w, H.mult v u =
        ∑ w ∈ N, H.deg v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [Finset.add_sum_erase _ _ hw, ← H.deg_eq_sum_neighborFinset v]
    rw [← H.deg_eq_sum_neighborFinset v, Finset.sum_const, smul_eq_mul] at h1
    exact h1
  have hpred : H.deg v + (N.card - 1) * H.deg v = N.card * H.deg v := by
    calc H.deg v + (N.card - 1) * H.deg v
        = (1 + (N.card - 1)) * H.deg v := by rw [Nat.add_mul, Nat.one_mul]
      _ = N.card * H.deg v := by rw [Nat.add_sub_of_le hpos]
  rw [← hNcard]
  omega

/-- Any vertex `v` satisfying `2 * H.deg v + 6 * D < 3 * H.edgeCount + 6` has underlying degree at
least `4`. -/
theorem IsSquareAuxMultigraph.four_le_underlying_degree [Fintype T] {H : EdgeMultigraph T}
    [DecidableRel H.underlying.Adj] {D : ℕ} (hH : H.IsSquareAuxMultigraph D)
    (hm : 2 * D < H.edgeCount + 2) {v : T} (hd : 2 * H.deg v + 6 * D < 3 * H.edgeCount + 6) :
    4 ≤ H.underlying.degree v := by
  have hk2 := hH.two_le_underlying_degree hm v
  have hmul := hH.deg_mul_pred_ge v
  by_contra hlt
  have hk23 : H.underlying.degree v = 2 ∨ H.underlying.degree v = 3 := by omega
  rcases hk23 with hk | hk <;> rw [hk] at hmul <;> omega

/-- For any four pairwise distinct vertices `v, w, x, y` such that `(v, w)` and `(x, y)` have
positive multiplicity in `H`, the four cross-pair multiplicities sum to at least
`H.edgeCount + 4 - 2 * D`. -/
theorem IsSquareAuxMultigraph.sum_four_cross_mult_ge [Fintype T] {H : EdgeMultigraph T} {D : ℕ}
    (hH : H.IsSquareAuxMultigraph D) {v w x y : T}
    (hvw : v ≠ w) (hvx : v ≠ x) (hvy : v ≠ y) (hwx : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y)
    (h1 : 0 < H.mult v w) (h2 : 0 < H.mult x y) :
    H.edgeCount + 4 ≤ H.mult v x + H.mult v y + H.mult w x + H.mult w y + 2 * D := by
  classical
  let R₁ : Finset T := (Finset.univ.erase v).erase w
  let R₂ : Finset T := (Finset.univ.erase x).erase y
  let A : Finset T := {v, w}
  let B : Finset T := {x, y}
  have hd1 := H.sum_mult_disjoint_le hvw (hH.edge_inc v w h1)
  have hd2 := H.sum_mult_disjoint_le hxy (hH.edge_inc x y h2)
  have hdisjAB : ∀ z : T, z = v ∨ z = w → z = x ∨ z = y → False := by
    rintro z (rfl | rfl) (rfl | rfl)
    · exact hvx rfl
    · exact hvy rfl
    · exact hwx rfl
    · exact hwy rfl
  have hcov : (Finset.univ ×ˢ Finset.univ : Finset (T × T)) ⊆
      ((R₁ ×ˢ R₁) ∪ (R₂ ×ˢ R₂)) ∪ ((A ×ˢ B) ∪ (B ×ˢ A)) := by
    rintro ⟨a, b⟩ _
    simp only [R₁, R₂, A, B, Finset.mem_union, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true, Finset.mem_insert, Finset.mem_singleton]
    by_cases haA : a = v ∨ a = w <;> by_cases hbA : b = v ∨ b = w
    · exact Or.inl (Or.inr ⟨⟨fun h ↦ hdisjAB a haA (Or.inr h), fun h ↦ hdisjAB a haA (Or.inl h)⟩,
        ⟨fun h ↦ hdisjAB b hbA (Or.inr h), fun h ↦ hdisjAB b hbA (Or.inl h)⟩⟩)
    · by_cases hbB : b = x ∨ b = y
      · exact Or.inr (Or.inl ⟨haA, hbB⟩)
      · exact Or.inl (Or.inr ⟨⟨fun h ↦ hdisjAB a haA (Or.inr h), fun h ↦ hdisjAB a haA (Or.inl h)⟩,
          ⟨fun h ↦ hbB (Or.inr h), fun h ↦ hbB (Or.inl h)⟩⟩)
    · by_cases haB : a = x ∨ a = y
      · exact Or.inr (Or.inr ⟨haB, hbA⟩)
      · exact Or.inl (Or.inr ⟨⟨fun h ↦ haB (Or.inr h), fun h ↦ haB (Or.inl h)⟩,
          ⟨fun h ↦ hdisjAB b hbA (Or.inr h), fun h ↦ hdisjAB b hbA (Or.inl h)⟩⟩)
    · exact Or.inl (Or.inl ⟨⟨fun h ↦ haA (Or.inr h), fun h ↦ haA (Or.inl h)⟩,
        ⟨fun h ↦ hbA (Or.inr h), fun h ↦ hbA (Or.inl h)⟩⟩)
  let f : T × T → ℕ := fun p ↦ H.mult p.1 p.2
  have huniv : 2 * H.edgeCount = ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (T × T)), f p := by
    rw [← H.sum_deg_eq_two_mul_edgeCount, Finset.sum_product]; rfl
  have ule : ∀ s₁ s₂ : Finset (T × T), ∑ p ∈ s₁ ∪ s₂, f p ≤ (∑ p ∈ s₁, f p) + ∑ p ∈ s₂, f p :=
    fun s₁ s₂ ↦ by
      rw [← Finset.sdiff_union_self_eq_union, Finset.sum_union disjoint_sdiff_self_left]
      exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _
  have hsub : ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (T × T)), f p ≤
      ((∑ p ∈ R₁ ×ˢ R₁, f p) + ∑ p ∈ R₂ ×ˢ R₂, f p) +
        ((∑ p ∈ A ×ˢ B, f p) + ∑ p ∈ B ×ˢ A, f p) :=
    le_trans (Finset.sum_le_sum_of_subset hcov) <|
      le_trans (ule _ _) <| Nat.add_le_add (ule _ _) (ule _ _)
  have hAB : ∑ p ∈ A ×ˢ B, f p = H.mult v x + H.mult v y + H.mult w x + H.mult w y := by
    simp only [A, B, f, Finset.sum_product, Finset.sum_pair hvw, Finset.sum_pair hxy]; omega
  have hBA : ∑ p ∈ B ×ˢ A, f p = H.mult v x + H.mult v y + H.mult w x + H.mult w y := by
    simp only [A, B, f, Finset.sum_product, Finset.sum_pair hvw, Finset.sum_pair hxy]
    rw [H.symm x v, H.symm x w, H.symm y v, H.symm y w]; omega
  rw [← huniv, hAB, hBA, Finset.sum_product, Finset.sum_product] at hsub
  dsimp only [f] at hsub
  change (∑ a ∈ R₁, ∑ b ∈ R₁, H.mult a b) + 4 ≤ 2 * D at hd1
  change (∑ a ∈ R₂, ∑ b ∈ R₂, H.mult a b) + 4 ≤ 2 * D at hd2; omega

/-- The underlying simple graph of `H` is connected whenever `T` is nonempty and
`2 * D < H.edgeCount + 4`. -/
theorem IsSquareAuxMultigraph.underlying_connected [Fintype T] [Nonempty T]
    {H : EdgeMultigraph T} {D : ℕ} (hH : H.IsSquareAuxMultigraph D)
    (hm : 2 * D < H.edgeCount + 4) : H.underlying.Connected := by
  classical
  refine ⟨fun x y ↦ ?_⟩
  have hxpos : (H.underlying.neighborFinset x).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree]
    exact (H.deg_pos_iff_underlying_degree_pos x).mp (hH.deg_pos x)
  have hypos : (H.underlying.neighborFinset y).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree]
    exact (H.deg_pos_iff_underlying_degree_pos y).mp (hH.deg_pos y)
  obtain ⟨x', hx'⟩ := hxpos
  obtain ⟨y', hy'⟩ := hypos
  have hxx' : H.underlying.Adj x x' := (mem_neighborFinset _ _ _).mp hx'
  have hyy' : H.underlying.Adj y y' := (mem_neighborFinset _ _ _).mp hy'
  by_cases hxy : x = y
  · exact hxy ▸ Reachable.refl _
  by_cases hxy' : x = y'
  · exact hxy' ▸ hyy'.symm.reachable
  by_cases hx'y : x' = y
  · exact hx'y ▸ hxx'.reachable
  by_cases hx'y' : x' = y'
  · exact hxx'.reachable.trans (hx'y' ▸ hyy'.symm.reachable)
  have hcross := hH.sum_four_cross_mult_ge hxx'.ne hxy hxy' hx'y hx'y' hyy'.ne hxx' hyy'
  have hpos : 0 < H.mult x y ∨ 0 < H.mult x y' ∨ 0 < H.mult x' y ∨ 0 < H.mult x' y' := by omega
  rcases hpos with h1 | h2 | h3 | h4
  · exact Adj.reachable h1
  · exact (Adj.reachable h2).trans hyy'.symm.reachable
  · exact hxx'.reachable.trans (Adj.reachable h3)
  · exact hxx'.reachable.trans ((Adj.reachable h4).trans hyy'.symm.reachable)

private lemma exists_mem_card_mul_le_sum {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ) : ∃ v ∈ s, s.card * f v ≤ ∑ x ∈ s, f x := by
  by_contra h
  push Not at h
  have hsum : ∑ _v ∈ s, (∑ x ∈ s, f x + 1) ≤ ∑ v ∈ s, s.card * f v :=
    Finset.sum_le_sum fun v hv ↦ h v hv
  rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  have hle : ∑ x ∈ s, f x + 1 ≤ ∑ x ∈ s, f x := Nat.le_of_mul_le_mul_left hsum hpos
  omega

/-- The vertex set `T` of an auxiliary multigraph `H` has cardinality at most `6` whenever
`5 * D < 2 * H.edgeCount + 2 * c` and `D` satisfies the linear threshold bounds in `c`. -/
theorem IsSquareAuxMultigraph.card_le_six [Fintype T] {H : EdgeMultigraph T} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c)
    (hD : 258 * c ≤ D + 1162) (hD2 : 34 * c ≤ D + 42) :
    Fintype.card T ≤ 6 := by
  classical
  by_contra hgt
  have hn : 7 ≤ Fintype.card T := by omega
  have huniv_ne : (Finset.univ : Finset T).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]; omega
  obtain ⟨v₀, _⟩ := id huniv_ne
  have hDpos : 1 ≤ D := le_trans (hH.deg_pos v₀) (hH.deg_le v₀)
  have hm2 : 2 * D < H.edgeCount + 2 := by omega
  have h6m : 14 * D < 6 * H.edgeCount + 28 := by omega
  obtain ⟨v, _, hvmin⟩ := exists_mem_card_mul_le_sum Finset.univ huniv_ne H.deg
  rw [Finset.card_univ, H.sum_deg_eq_two_mul_edgeCount] at hvmin
  have hv7 : 7 * H.deg v ≤ 2 * H.edgeCount := le_trans (Nat.mul_le_mul_right _ hn) hvmin
  have hdv_lt : 2 * H.deg v + 6 * D < 3 * H.edgeCount + 6 := by clear hD; omega
  have hv_deg4 : 4 ≤ H.underlying.degree v := hH.four_le_underlying_degree hm2 hdv_lt
  let A : Finset T := Finset.univ.filter fun w : T ↦ 5 * H.edgeCount + 14 ≤ 7 * H.deg w + 7 * D
  have hsubA : H.underlying.neighborFinset v ⊆ A := fun w hw ↦ by
    rw [Finset.mem_filter]
    have hinc := hH.edge_inc v w ((mem_neighborFinset _ _ _).mp hw)
    exact ⟨Finset.mem_univ w, by omega⟩
  have hA4 : 4 ≤ A.card := by
    rw [← card_neighborFinset_eq_degree] at hv_deg4
    exact le_trans hv_deg4 (Finset.card_le_card hsubA)
  have hAsum : A.card * (5 * H.edgeCount + 14) ≤ 7 * (∑ w ∈ A, H.deg w) + A.card * (7 * D) := by
    have h1 : ∑ _w ∈ A, (5 * H.edgeCount + 14) ≤ ∑ w ∈ A, (7 * H.deg w + 7 * D) :=
      Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul] at h1
    exact h1
  have hA6 : A.card ≤ 6 := by
    by_contra hA7
    have hsub_univ : ∑ w ∈ A, H.deg w ≤ 2 * H.edgeCount := by
      rw [← H.sum_deg_eq_two_mul_edgeCount]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ A)
    have h5m : 7 * D ≤ 5 * H.edgeCount + 14 := by omega
    have hmul7 : 7 * (5 * H.edgeCount + 14 - 7 * D) ≤ A.card * (5 * H.edgeCount + 14 - 7 * D) :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : A.card * (5 * H.edgeCount + 14 - 7 * D) + A.card * (7 * D) =
        A.card * (5 * H.edgeCount + 14) := by rw [← Nat.mul_add, Nat.sub_add_cancel h5m]
    omega
  have hcompl_card : (Finset.univ \ A).card = Fintype.card T - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  have hcompl_ne : (Finset.univ \ A).Nonempty := by rw [← Finset.card_pos, hcompl_card]; omega
  obtain ⟨v', _, hv'min⟩ := exists_mem_card_mul_le_sum (Finset.univ \ A) hcompl_ne H.deg
  have hpartA : (∑ w ∈ A, H.deg w) + ∑ u ∈ Finset.univ \ A, H.deg u = 2 * H.edgeCount := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset
      (Finset.subset_univ A), H.sum_deg_eq_two_mul_edgeCount]
  have hv'7 : (7 - A.card) * H.deg v' ≤ ∑ u ∈ Finset.univ \ A, H.deg u :=
    le_trans (Nat.mul_le_mul_right _ (by rw [hcompl_card]; omega)) hv'min
  have hv'bound : 21 * H.deg v' + 6 * H.edgeCount + 56 ≤ 28 * D := by
    have hcases : A.card = 4 ∨ A.card = 5 ∨ A.card = 6 := by omega
    rcases hcases with hk | hk | hk <;> rw [hk] at hv'7 hAsum <;> omega
  have hv'_deg4 : 4 ≤ (H.underlying.neighborFinset v').card := by
    rw [card_neighborFinset_eq_degree]
    exact hH.four_le_underlying_degree hm2 (by omega)
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hv'_deg4
  have hBsum : 108 * H.edgeCount + 392 ≤ 21 * (∑ w' ∈ B, H.deg w') + 196 * D := by
    have h1 : ∑ _w' ∈ B, (27 * H.edgeCount + 98) ≤ ∑ w' ∈ B, (21 * H.deg w' + 49 * D) :=
      Finset.sum_le_sum fun w' hw' ↦ by
        have hinc := hH.edge_inc v' w' ((mem_neighborFinset _ _ _).mp (hBsub hw')); omega
    rw [Finset.sum_const, smul_eq_mul, hBcard, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, hBcard] at h1
    omega
  have hBcompl3 : 3 ≤ (Finset.univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hBcard]; omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hBcompl3
  have hCsum : 63 * H.edgeCount + 189 ≤ 126 * D + 21 * (∑ u ∈ C, H.deg u) := by
    have h2 : ∑ _u ∈ C, (21 * H.edgeCount + 63) ≤ ∑ u ∈ C, (42 * D + 21 * H.deg u) :=
      Finset.sum_le_sum fun u _ ↦ by have := hH.deg_ge_sub_two_mul u; omega
    rw [Finset.sum_const, smul_eq_mul, hCcard, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, hCcard, ← Finset.mul_sum] at h2
    omega
  have hBCle : (∑ w' ∈ B, H.deg w') + ∑ u ∈ C, H.deg u ≤ 2 * H.edgeCount := by
    rw [← Finset.sum_union (Disjoint.mono_right hCsub disjoint_sdiff_self_right),
      ← H.sum_deg_eq_two_mul_edgeCount]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  clear hD2
  omega

/-- The vertex set `T` of an auxiliary multigraph `H` has cardinality at least `5` whenever
`5 * D < 2 * H.edgeCount + 2 * c` and `2 * c ≤ D`. -/
theorem IsSquareAuxMultigraph.five_le_card [Fintype T] {H : EdgeMultigraph T} {D c : ℕ}
    (hH : H.IsSquareAuxMultigraph D) (hm : 5 * D < 2 * H.edgeCount + 2 * c) (hD : 2 * c ≤ D) :
    5 ≤ Fintype.card T := by
  have hsum : 2 * H.edgeCount ≤ Fintype.card T * D := by
    calc 2 * H.edgeCount = ∑ v : T, H.deg v := H.sum_deg_eq_two_mul_edgeCount.symm
      _ ≤ ∑ _v : T, D := Finset.sum_le_sum fun v _ ↦ hH.deg_le v
      _ = Fintype.card T * D := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  by_contra hlt
  have hle4 : Fintype.card T * D ≤ 4 * D := Nat.mul_le_mul_right D (by omega)
  omega

/-- An auxiliary multigraph `H` on `6` vertices whose underlying simple graph is complete cannot
satisfy `5 * D < 2 * H.edgeCount`. -/
theorem IsSquareAuxMultigraph.not_underlying_eq_top_of_card_six_of_gt [Fintype T]
    {H : EdgeMultigraph T} {D : ℕ} (hH : H.IsSquareAuxMultigraph D)
    (hcard : Fintype.card T = 6) (htop : H.underlying = ⊤) (hm : 5 * D < 2 * H.edgeCount) :
    False := by
  classical
  let H₁ : EdgeMultigraph T :=
    { mult := fun u v ↦ if u = v then 0 else 1
      symm := fun u v ↦ by by_cases huv : u = v <;> simp [huv, eq_comm]
      loopless := fun v ↦ by simp }
  have hdeg₁ : ∀ u : T, H₁.deg u = 5 := fun u ↦ by
    rw [EdgeMultigraph.deg_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), H₁.loopless u,
      zero_add]
    have h1 : ∑ v ∈ Finset.univ.erase u, H₁.mult u v = ∑ _v ∈ Finset.univ.erase u, 1 :=
      Finset.sum_congr rfl fun v hv ↦ by simp [H₁, (Finset.mem_erase.mp hv).1.symm]
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, hcard]
  have hedge₁ : H₁.edgeCount = 15 := by
    have h2e := H₁.sum_deg_eq_two_mul_edgeCount
    have hsum5 : ∑ u : T, H₁.deg u = 30 := by
      calc ∑ u : T, H₁.deg u = ∑ _u : T, 5 := Finset.sum_congr rfl fun u _ ↦ hdeg₁ u
        _ = 30 := by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
    omega
  have hsub : ∀ u v : T, 0 < H₁.mult u v → 0 < H.mult u v := fun u v huv ↦ by
    have hne : u ≠ v := by rintro rfl; simp [H₁] at huv
    have hadj : (⊤ : SimpleGraph T).Adj u v := by simp [hne]
    rwa [← htop, EdgeMultigraph.underlying_adj] at hadj
  have hη : ∀ u v : T, 0 < H.mult u v → H₁.deg u + H₁.deg v - H₁.mult u v ≤ 9 := fun u v huv ↦ by
    have hne : u ≠ v := by rintro rfl; rw [H.loopless u] at huv; omega
    have hm1 : H₁.mult u v = 1 := by simp [H₁, hne]
    rw [hdeg₁ u, hdeg₁ v, hm1]
  have hbound := H.testMultigraph_bound H₁ hsub hH.edge_inc hη
  rw [hedge₁] at hbound
  omega

end SquareAuxMultigraph

end EdgeMultigraph

end Papers.arxiv_2311_02914
