module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Gray, J. Robert Johnson, "Asymmetry of
   2-step transit probabilities in 2-coloured regular graphs", arXiv:2307.06054,
   https://arxiv.org/abs/2307.06054, DOI: https://doi.org/10.1016/j.disc.2025.114645. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Balanced Colourings, Induced Degrees, Torus Graphs, and Exact Covers

Foundational carriers and structural identities for balanced $2$-colourings of regular graphs,
induced degrees and internal degree sums, coordinate-symmetrized planar convex hulls, discrete
tori, and independent exact $r$-covers, proved under standard Lean axioms.

## Main declarations

* **Symmetrized planar convex hull**: `symConvexHull`, `convex_symConvexHull`,
  `swap_mem_symConvexHull_iff`, `symConvexHull_minimal`, `isCompact_symConvexHull`.
* **Balanced $2$-colourings**: `IsBalancedColoring`, `IsBalancedColoring.compl_left`,
  `IsBalancedColoring.two_mul_card_left`, `IsBalancedColoring.edgeBoundaryFinset_eq`,
  `isBalancedColoring_compl`.
* **Induced degrees, degree classes, and internal degree sums**: `inducedDegree`, `degreeClass`,
  `internalDegreeSum`, `sum_degreeClass`, `internalDegreeSum_eq_two_mul_card_induce_edgeFinset`,
  `internalDegreeSum_eq_sum_degreeClass`, `internalDegreeSum_eq_sub`,
  `internalDegreeSum_eq_of_isBalancedColoring`.
* **Bound region, discrete tori, and exact covers**: `transitBoundRegion`, `torusGraph`,
  `torusSeq`, `isRegularOfDegree_torusGraph`, `isRegularOfDegree_torusGraph_two`,
  `not_isRegularOfDegree_torusGraph_two_two`, `connected_torusGraph`, `IsIndepExactCover`,
  `isIndepExactCover_empty`.

## Source correspondence

Corresponds to `asymmetry.tex` (`arXiv:2307.06054`):
* Section 1 (lines 54--86): `IsBalancedColoring`, `IsBalancedColoring.edgeBoundaryFinset_eq`,
  `transitBoundRegion`.
* Section 2 (lines 103--123, 144--147): `inducedDegree`, `degreeClass`, `internalDegreeSum`,
  `internalDegreeSum_eq_two_mul_card_induce_edgeFinset`, `internalDegreeSum_eq_sum_degreeClass`,
  `internalDegreeSum_eq_of_isBalancedColoring`, `symConvexHull`.
* Section 5 (lines 239--240, 274--280): `torusGraph`, `torusSeq`, `isRegularOfDegree_torusGraph`,
  `IsIndepExactCover`.

## Formalization Notes

* Line 239 writes "$x_j = y_j \pm 1 \bmod m$" for adjacency in $T^m_k = [k]^m$; this is a
  typographical slip for $\bmod\, k$, modeled via `SimpleGraph.boxPower m (cycleGraph k)`.
* Lines 90 and 270 refer to $T^m_k$ as $2m$-regular while indexing
  $\mathcal{T}^m = (T^m_k)_{k \ge 1}$; at $k = 2$, $+1 \equiv -1 \pmod{2}$ gives degree $m$
  rather than $2m$ (`not_isRegularOfDegree_torusGraph_two_two`, `isRegularOfDegree_torusGraph_two`),
  whereas `(2 * m)`-regularity holds for all $k \ge 3$ (`isRegularOfDegree_torusGraph`).
-/

public section

namespace Papers.arxiv_2307_06054

open SimpleGraph
open scoped Finset BigOperators

/-! ### 1. Symmetrized Planar Convex Hull -/

section SymConvexHull

/-- The coordinate-symmetrized convex hull $\mathrm{Conv}(S \cup \{(y, x) : (x, y) \in S\})$ of a
planar set $S \subseteq \mathbb{R}^2$. -/
def symConvexHull (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := convexHull ℝ (S ∪ Prod.swap '' S)

lemma symConvexHull_def (S : Set (ℝ × ℝ)) :
    symConvexHull S = convexHull ℝ (S ∪ Prod.swap '' S) := by rfl

/-- The coordinate-symmetrized convex hull of any planar set is convex. -/
theorem convex_symConvexHull (S : Set (ℝ × ℝ)) : Convex ℝ (symConvexHull S) := by
  rw [symConvexHull_def]; exact convex_convexHull ℝ _

lemma subset_symConvexHull (S : Set (ℝ × ℝ)) : S ⊆ symConvexHull S := by
  rw [symConvexHull_def]; exact Set.subset_union_left.trans (subset_convexHull ℝ _)

lemma swap_image_subset_symConvexHull (S : Set (ℝ × ℝ)) : Prod.swap '' S ⊆ symConvexHull S := by
  rw [symConvexHull_def]; exact Set.subset_union_right.trans (subset_convexHull ℝ _)

lemma convexHull_subset_symConvexHull (S : Set (ℝ × ℝ)) : convexHull ℝ S ⊆ symConvexHull S := by
  rw [symConvexHull_def]; exact convexHull_mono Set.subset_union_left

lemma mem_symConvexHull_of_mem {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ S) : p ∈ symConvexHull S :=
  subset_symConvexHull S hp

lemma swap_mem_symConvexHull_of_mem {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ S) :
    p.swap ∈ symConvexHull S := swap_image_subset_symConvexHull S ⟨p, hp, rfl⟩

/-- Any convex set containing `S` and its coordinate swaps contains `symConvexHull S`. -/
theorem symConvexHull_minimal {S T : Set (ℝ × ℝ)} (hT : Convex ℝ T) (hST : S ⊆ T)
    (hswap : ∀ p ∈ S, p.swap ∈ T) : symConvexHull S ⊆ T := by
  rw [symConvexHull_def]
  refine convexHull_min (Set.union_subset hST ?_) hT
  rintro _ ⟨p, hp, rfl⟩
  exact hswap p hp

lemma swap_mem_symConvexHull {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ symConvexHull S) :
    p.swap ∈ symConvexHull S := by
  have hconv : Convex ℝ (Prod.swap ⁻¹' symConvexHull S) :=
    (convex_symConvexHull S).linear_preimage (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
  exact symConvexHull_minimal hconv (fun _ ↦ swap_mem_symConvexHull_of_mem)
    (fun _ hq ↦ by simpa using mem_symConvexHull_of_mem hq) hp

@[simp] lemma swap_mem_symConvexHull_iff {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p.swap ∈ symConvexHull S ↔ p ∈ symConvexHull S :=
  ⟨fun h ↦ by simpa using swap_mem_symConvexHull h, swap_mem_symConvexHull⟩

lemma symConvexHull_mono {S T : Set (ℝ × ℝ)} (hST : S ⊆ T) : symConvexHull S ⊆ symConvexHull T := by
  rw [symConvexHull_def, symConvexHull_def]
  exact convexHull_mono (Set.union_subset_union hST (Set.image_mono hST))

@[simp] lemma symConvexHull_empty : symConvexHull ∅ = ∅ := by simp [symConvexHull_def]

@[simp] lemma symConvexHull_idem (S : Set (ℝ × ℝ)) :
    symConvexHull (symConvexHull S) = symConvexHull S := Set.Subset.antisymm
  (symConvexHull_minimal (convex_symConvexHull S) Set.Subset.rfl fun _ ↦ swap_mem_symConvexHull)
  (subset_symConvexHull _)

/-- The symmetrized convex hull of a finite planar set is compact. -/
theorem isCompact_symConvexHull {S : Set (ℝ × ℝ)} (hS : S.Finite) :
    IsCompact (symConvexHull S) := by
  rw [symConvexHull_def]; exact (hS.union (hS.image Prod.swap)).isCompact_convexHull ℝ

/-- The symmetrized convex hull of a finite planar set is closed. -/
theorem isClosed_symConvexHull {S : Set (ℝ × ℝ)} (hS : S.Finite) :
    IsClosed (symConvexHull S) := (isCompact_symConvexHull hS).isClosed

end SymConvexHull

/-! ### 2. Balanced $2$-Colourings -/

section BalancedColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A balanced $2$-colouring of a finite vertex type `V` is a partition of `Finset.univ` into two
disjoint colour classes `R` and `B` of equal cardinality. -/
def IsBalancedColoring (R B : Finset V) : Prop := Disjoint R B ∧ R ∪ B = Finset.univ ∧ #R = #B

lemma isBalancedColoring_def (R B : Finset V) :
    IsBalancedColoring R B = (Disjoint R B ∧ R ∪ B = Finset.univ ∧ #R = #B) := by rfl

@[simp, grind =] lemma isBalancedColoring_iff {R B : Finset V} :
    IsBalancedColoring R B ↔ Disjoint R B ∧ R ∪ B = Finset.univ ∧ #R = #B := by rfl

/-- Decidability of `IsBalancedColoring`. -/
instance instDecidableIsBalancedColoring (R B : Finset V) : Decidable (IsBalancedColoring R B) :=
  decidable_of_iff' _ isBalancedColoring_iff

lemma IsBalancedColoring.disjoint {R B : Finset V} (h : IsBalancedColoring R B) :
    Disjoint R B := (isBalancedColoring_iff.mp h).1

lemma IsBalancedColoring.union_eq_univ {R B : Finset V} (h : IsBalancedColoring R B) :
    R ∪ B = Finset.univ := (isBalancedColoring_iff.mp h).2.1

lemma IsBalancedColoring.card_eq {R B : Finset V} (h : IsBalancedColoring R B) : #R = #B :=
  (isBalancedColoring_iff.mp h).2.2

lemma IsBalancedColoring.symm {R B : Finset V} (h : IsBalancedColoring R B) :
    IsBalancedColoring B R :=
  isBalancedColoring_iff.mpr
    ⟨h.disjoint.symm, by rw [Finset.union_comm, h.union_eq_univ], h.card_eq.symm⟩

lemma IsBalancedColoring.mem_or_mem {R B : Finset V} (h : IsBalancedColoring R B) (v : V) :
    v ∈ R ∨ v ∈ B := Finset.mem_union.mp (h.union_eq_univ.symm ▸ Finset.mem_univ v)

lemma IsBalancedColoring.not_mem_of_mem_left {R B : Finset V} (h : IsBalancedColoring R B)
    {v : V} (hv : v ∈ R) : v ∉ B := Finset.disjoint_left.mp h.disjoint hv

lemma IsBalancedColoring.not_mem_of_mem_right {R B : Finset V} (h : IsBalancedColoring R B)
    {v : V} (hv : v ∈ B) : v ∉ R := Finset.disjoint_right.mp h.disjoint hv

lemma IsBalancedColoring.mem_right_iff {R B : Finset V} (h : IsBalancedColoring R B) {v : V} :
    v ∈ B ↔ v ∉ R := ⟨h.not_mem_of_mem_right, fun hv ↦ (h.mem_or_mem v).resolve_left hv⟩

lemma IsBalancedColoring.mem_left_iff {R B : Finset V} (h : IsBalancedColoring R B) {v : V} :
    v ∈ R ↔ v ∉ B := h.symm.mem_right_iff

lemma IsBalancedColoring.compl_left {R B : Finset V} (h : IsBalancedColoring R B) : Rᶜ = B := by
  ext v; simp [h.mem_right_iff]

lemma IsBalancedColoring.compl_right {R B : Finset V} (h : IsBalancedColoring R B) : Bᶜ = R :=
  h.symm.compl_left

lemma IsBalancedColoring.two_mul_card_left {R B : Finset V} (h : IsBalancedColoring R B) :
    2 * #R = Fintype.card V := by
  have hcard : #(R ∪ B) = Fintype.card V := by rw [h.union_eq_univ, Finset.card_univ]
  rw [Finset.card_union_of_disjoint h.disjoint, ← h.card_eq] at hcard; omega

lemma IsBalancedColoring.two_mul_card_right {R B : Finset V} (h : IsBalancedColoring R B) :
    2 * #B = Fintype.card V := h.symm.two_mul_card_left

lemma IsBalancedColoring.even_card {R B : Finset V} (h : IsBalancedColoring R B) :
    Even (Fintype.card V) := ⟨#R, by have := h.two_mul_card_left; omega⟩

lemma IsBalancedColoring.nonempty_left [Nonempty V] {R B : Finset V}
    (h : IsBalancedColoring R B) : R.Nonempty := by
  have := Fintype.card_pos (α := V); have := h.two_mul_card_left
  exact Finset.card_pos.mp (by omega)

lemma IsBalancedColoring.nonempty_right [Nonempty V] {R B : Finset V}
    (h : IsBalancedColoring R B) : B.Nonempty := h.symm.nonempty_left

/-- A subset `R` with `2 * #R = Fintype.card V` and its complement form a balanced colouring. -/
theorem isBalancedColoring_compl {R : Finset V} (hcard : 2 * #R = Fintype.card V) :
    IsBalancedColoring R Rᶜ :=
  isBalancedColoring_iff.mpr ⟨disjoint_compl_right, Finset.union_compl R,
    by rw [Finset.card_compl]; omega⟩

/-- In any balanced $2$-colouring `(R, B)` of `G`, the edge boundaries of `R` and `B` coincide. -/
theorem IsBalancedColoring.edgeBoundaryFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {R B : Finset V} (h : IsBalancedColoring R B) :
    G.edgeBoundaryFinset R = G.edgeBoundaryFinset B := by
  rw [← h.compl_left, G.edgeBoundaryFinset_compl]

lemma IsBalancedColoring.map {V' : Type*} [Fintype V'] [DecidableEq V'] (e : V ≃ V')
    {R B : Finset V} (h : IsBalancedColoring R B) :
    IsBalancedColoring (R.map e.toEmbedding) (B.map e.toEmbedding) :=
  isBalancedColoring_iff.mpr ⟨Finset.disjoint_left.mpr fun _ hR hB ↦ h.not_mem_of_mem_left
    (Finset.mem_map_equiv.mp hR) (Finset.mem_map_equiv.mp hB),
    Finset.ext fun v' ↦ by simp [h.mem_or_mem (e.symm v')], by simp [h.card_eq]⟩

end BalancedColoring

/-! ### 3. Induced Degrees, Degree Classes, and Internal Degree Sums -/

section InducedDegrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of `G`-neighbours of `v` lying in `S`, denoted $d_S(v)$. -/
def inducedDegree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  #(G.neighborFinset v ∩ S)

lemma inducedDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    inducedDegree G S v = #(G.neighborFinset v ∩ S) := by rfl

lemma inducedDegree_eq_card_neighborFinset_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    inducedDegree G S v = #((G.neighborFinset v).filter (· ∈ S)) := by
  rw [inducedDegree_def, Finset.inter_comm, Finset.filter_mem_eq_inter, Finset.inter_comm]

lemma inducedDegree_eq_card_filter_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    inducedDegree G S v = #(S.filter (G.Adj v)) := by
  rw [inducedDegree_def]; congr 1; ext u; simp [and_comm]

@[simp] lemma inducedDegree_empty (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    inducedDegree G ∅ v = 0 := by simp [inducedDegree_def]

@[simp] lemma inducedDegree_univ (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    inducedDegree G Finset.univ v = G.degree v := by simp [inducedDegree_def]

lemma inducedDegree_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) :
    inducedDegree G S v ≤ G.degree v := by
  rw [inducedDegree_def, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

lemma inducedDegree_add_inducedDegree_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    inducedDegree G S v + inducedDegree G Sᶜ v = G.degree v := by
  have hdisj : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ Sᶜ) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      Finset.mem_compl.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : (G.neighborFinset v ∩ S) ∪ (G.neighborFinset v ∩ Sᶜ) = G.neighborFinset v := by
    ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
  rw [inducedDegree_def, inducedDegree_def, ← Finset.card_union_of_disjoint hdisj, hunion,
    G.card_neighborFinset_eq_degree]

lemma IsBalancedColoring.inducedDegree_add (G : SimpleGraph V) [DecidableRel G.Adj]
    {R B : Finset V} (hbal : IsBalancedColoring R B) (v : V) :
    inducedDegree G R v + inducedDegree G B v = G.degree v := by
  rw [← hbal.compl_left, inducedDegree_add_inducedDegree_compl]

/-- The `i`-th induced-degree class $S_i = \{v \in S : d_S(v) = i\}$. -/
def degreeClass (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (i : ℕ) : Finset V :=
  S.filter (fun v ↦ inducedDegree G S v = i)

lemma degreeClass_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (i : ℕ) :
    degreeClass G S i = S.filter (fun v ↦ inducedDegree G S v = i) := by rfl

lemma degreeClass_subset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (i : ℕ) :
    degreeClass G S i ⊆ S := by rw [degreeClass_def]; exact Finset.filter_subset _ _

lemma pairwiseDisjoint_degreeClass (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (Set.univ : Set ℕ).PairwiseDisjoint (degreeClass G S) := fun _ _ _ _ hij ↦ by
  simp only [Function.onFun, degreeClass_def]
  exact Finset.disjoint_left.mpr fun _ hvi hvj ↦ hij
    (((Finset.mem_filter.mp hvi).2).symm.trans (Finset.mem_filter.mp hvj).2)

/-- The internal degree sum $I(S) = \sum_{v \in S} d_S(v)$ of a vertex subset `S`. -/
def internalDegreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, inducedDegree G S v

lemma internalDegreeSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    internalDegreeSum G S = ∑ v ∈ S, inducedDegree G S v := by rfl

@[simp] lemma internalDegreeSum_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    internalDegreeSum G ∅ = 0 := by simp [internalDegreeSum_def]

lemma sum_inducedDegree_compl_eq_card_edgeBoundaryFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    ∑ v ∈ S, inducedDegree G Sᶜ v = #(G.edgeBoundaryFinset S) := by
  rw [G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff S]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [inducedDegree_def, Finset.sdiff_eq_inter_compl]

lemma internalDegreeSum_add_card_edgeBoundaryFinset_eq_sum_degree (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    internalDegreeSum G S + #(G.edgeBoundaryFinset S) = ∑ v ∈ S, G.degree v := by
  rw [internalDegreeSum_def, ← sum_inducedDegree_compl_eq_card_edgeBoundaryFinset G S,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ inducedDegree_add_inducedDegree_compl G S v

/-- Handshaking identity on the induced subgraph: `I(S) = 2 |E(G[S])|`. -/
theorem internalDegreeSum_eq_two_mul_card_induce_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    internalDegreeSum G S = 2 * #((G.induce (S : Set V)).edgeFinset) := by
  have := internalDegreeSum_add_card_edgeBoundaryFinset_eq_sum_degree G S
  have := G.sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset S; omega

variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma inducedDegree_mono {S T : Finset V} (hST : S ⊆ T) (v : V) :
    inducedDegree G S v ≤ inducedDegree G T v := by
  rw [inducedDegree_def, inducedDegree_def]
  exact Finset.card_le_card (Finset.inter_subset_inter_left hST)

lemma inducedDegree_le_of_isRegularOfDegree {d : ℕ} (hreg : G.IsRegularOfDegree d) (S : Finset V)
    (v : V) : inducedDegree G S v ≤ d :=
  (inducedDegree_le_degree G S v).trans_eq (hreg.degree_eq v)

lemma inducedDegree_add_of_isBalancedColoring {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {R B : Finset V} (hbal : IsBalancedColoring R B) (v : V) :
    inducedDegree G R v + inducedDegree G B v = d :=
  (hbal.inducedDegree_add G v).trans (hreg.degree_eq v)

lemma inducedDegree_eq_zero_iff {S : Finset V} {v : V} :
    inducedDegree G S v = 0 ↔ ∀ u ∈ S, ¬G.Adj v u := by
  rw [inducedDegree_eq_card_filter_adj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

lemma pos_inducedDegree_iff {S : Finset V} {v : V} :
    0 < inducedDegree G S v ↔ ∃ u ∈ S, G.Adj v u := by
  rw [inducedDegree_eq_card_filter_adj, Finset.card_pos, Finset.filter_nonempty_iff]

lemma inducedDegree_eq_one_iff {S : Finset V} {v : V} :
    inducedDegree G S v = 1 ↔ ∃! u, u ∈ S ∧ G.Adj v u := by
  rw [inducedDegree_eq_card_filter_adj, Finset.card_eq_one]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu, huniq⟩ ↦ ⟨u, Finset.ext fun x ↦ ?_⟩⟩
  · have hmem : ∀ x, x ∈ S ∧ G.Adj v x ↔ x = u := fun x ↦ by
      simpa [Finset.mem_filter] using Finset.ext_iff.mp hu x
    exact ⟨u, (hmem u).mpr rfl, fun x hx ↦ (hmem x).mp hx⟩
  · simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨huniq x, fun h ↦ h ▸ hu⟩

lemma inducedDegree_eq_degree_iff {S : Finset V} {v : V} :
    inducedDegree G S v = G.degree v ↔ G.neighborFinset v ⊆ S := by
  rw [inducedDegree_def, ← G.card_neighborFinset_eq_degree]
  exact ⟨fun h ↦ Finset.inter_eq_left.mp
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left h.ge),
    fun h ↦ by rw [Finset.inter_eq_left.mpr h]⟩

lemma inducedDegree_map_iso {V' : Type*} [Fintype V'] [DecidableEq V']
    {G' : SimpleGraph V'} [DecidableRel G'.Adj] (e : G ≃g G') (S : Finset V) (v : V) :
    inducedDegree G' (S.map e.toEquiv.toEmbedding) (e v) = inducedDegree G S v := by
  rw [inducedDegree_eq_card_filter_adj, inducedDegree_eq_card_filter_adj]
  refine (Finset.card_bij (fun u _ ↦ e u) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_).symm
  · intro u hu; simp only [Finset.mem_filter] at hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hu.1, e.map_rel_iff.mpr hu.2⟩
  · intro u' hu'; simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding] at hu'
    obtain ⟨⟨u, huS, rfl⟩, hadj⟩ := hu'
    exact ⟨u, Finset.mem_filter.mpr ⟨huS, e.map_rel_iff.mp hadj⟩, rfl⟩

@[simp, grind =] lemma mem_degreeClass {S : Finset V} {i : ℕ} {v : V} :
    v ∈ degreeClass G S i ↔ v ∈ S ∧ inducedDegree G S v = i := by
  rw [degreeClass_def, Finset.mem_filter]

lemma disjoint_degreeClass {S : Finset V} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (degreeClass G S i) (degreeClass G S j) :=
  pairwiseDisjoint_degreeClass G S trivial trivial hij

lemma degreeClass_eq_empty_of_gt {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (S : Finset V) {i : ℕ} (hi : d < i) : degreeClass G S i = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have := inducedDegree_le_of_isRegularOfDegree hreg S v
    have := (mem_degreeClass.mp hv).2; omega

/-- On a `d`-regular graph, `S` is partitioned by `degreeClass G S i` for `0 ≤ i ≤ d`. -/
lemma biUnion_degreeClass {d : ℕ} (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    (Finset.Icc 0 d).biUnion (degreeClass G S) = S := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_degreeClass, Nat.zero_le, true_and]
  exact ⟨fun ⟨_, _, hv, _⟩ ↦ hv,
    fun hv ↦ ⟨inducedDegree G S v, inducedDegree_le_of_isRegularOfDegree hreg S v, hv, rfl⟩⟩

lemma sum_card_degreeClass {d : ℕ} (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    ∑ i ∈ Finset.Icc 0 d, #(degreeClass G S i) = #S := by
  rw [← Finset.card_biUnion ((pairwiseDisjoint_degreeClass G S).subset (Set.subset_univ _)),
    biUnion_degreeClass hreg S]

/-- Fiberwise decomposition of `∑ v ∈ S, f (inducedDegree G S v)` over `degreeClass G S i`. -/
lemma sum_degreeClass {M : Type*} [AddCommMonoid M] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (S : Finset V) (f : ℕ → M) :
    ∑ v ∈ S, f (inducedDegree G S v) = ∑ i ∈ Finset.Icc 0 d, #(degreeClass G S i) • f i := by
  have hsum := Finset.sum_biUnion (f := fun v ↦ f (inducedDegree G S v))
    (s := Finset.Icc 0 d) ((pairwiseDisjoint_degreeClass G S).subset (Set.subset_univ _))
  rw [biUnion_degreeClass hreg S] at hsum; rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun v hv ↦ by rw [(mem_degreeClass.mp hv).2], Finset.sum_const]

lemma sum_degreeClass_Icc_one {M : Type*} [AddCommMonoid M] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (S : Finset V) {f : ℕ → M} (hf0 : f 0 = 0) :
    ∑ v ∈ S, f (inducedDegree G S v) = ∑ i ∈ Finset.Icc 1 d, #(degreeClass G S i) • f i := by
  have hIcc : Finset.Icc 0 d = insert 0 (Finset.Icc 1 d) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [sum_degreeClass hreg S f, hIcc, Finset.sum_insert (by simp), hf0, smul_zero, zero_add]

/-- On a `d`-regular graph, `I(S) = ∑_{i=1}^d i |S_i|`. -/
theorem internalDegreeSum_eq_sum_degreeClass {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    internalDegreeSum G S = ∑ i ∈ Finset.Icc 1 d, i * #(degreeClass G S i) := by
  rw [internalDegreeSum_def]
  exact (sum_degreeClass_Icc_one hreg S (f := fun i ↦ i) rfl).trans
    (Finset.sum_congr rfl fun _ _ ↦ Nat.mul_comm _ _)

/-- On a `d`-regular graph, `I(S) + |∂(S)| = d |S|`. -/
theorem internalDegreeSum_add_card_edgeBoundaryFinset {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (S : Finset V) :
    internalDegreeSum G S + #(G.edgeBoundaryFinset S) = d * #S := by
  rw [internalDegreeSum_add_card_edgeBoundaryFinset_eq_sum_degree G S]
  simp [hreg.degree_eq, Nat.mul_comm]

lemma card_edgeBoundaryFinset_le_mul_card {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (S : Finset V) : #(G.edgeBoundaryFinset S) ≤ d * #S := by
  have := internalDegreeSum_add_card_edgeBoundaryFinset hreg S; omega

/-- On a `d`-regular graph, `I(S) = d |S| - |∂(S)|`. -/
theorem internalDegreeSum_eq_sub {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (S : Finset V) : internalDegreeSum G S = d * #S - #(G.edgeBoundaryFinset S) := by
  have := internalDegreeSum_add_card_edgeBoundaryFinset hreg S; omega

/-- On a `d`-regular graph, any balanced $2$-colouring `(R, B)` satisfies `I(B) = I(R)`. -/
theorem internalDegreeSum_eq_of_isBalancedColoring {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {R B : Finset V} (hbal : IsBalancedColoring R B) :
    internalDegreeSum G B = internalDegreeSum G R := by
  rw [internalDegreeSum_eq_sub hreg B, internalDegreeSum_eq_sub hreg R,
    ← hbal.card_eq, hbal.edgeBoundaryFinset_eq G]

end InducedDegrees

/-! ### 4. Bound Region $D_d$, Discrete Tori, and Independent Exact Covers -/

section BoundRegionAndTorus

/-- The general `2`-step transit bound region
$D_d = \mathrm{SymConv}\{(\ell / d, (\ell / d)^2) : 0 \le \ell \le d\} \subseteq [0, 1]^2$ for
`d`-regular graphs. -/
noncomputable def transitBoundRegion (d : ℕ) : Set (ℝ × ℝ) :=
  symConvexHull ((fun l : ℕ ↦ ((l : ℝ) / d, ((l : ℝ) / d) ^ 2)) '' Set.Icc 0 d)

lemma transitBoundRegion_def (d : ℕ) : transitBoundRegion d =
    symConvexHull ((fun l : ℕ ↦ ((l : ℝ) / d, ((l : ℝ) / d) ^ 2)) '' Set.Icc 0 d) := by rfl

lemma convex_transitBoundRegion (d : ℕ) : Convex ℝ (transitBoundRegion d) := by
  rw [transitBoundRegion_def]; exact convex_symConvexHull _

lemma isCompact_transitBoundRegion (d : ℕ) : IsCompact (transitBoundRegion d) := by
  rw [transitBoundRegion_def]; exact isCompact_symConvexHull ((Set.finite_Icc 0 d).image _)

lemma isClosed_transitBoundRegion (d : ℕ) : IsClosed (transitBoundRegion d) :=
  (isCompact_transitBoundRegion d).isClosed

lemma swap_mem_transitBoundRegion {d : ℕ} {p : ℝ × ℝ} (hp : p ∈ transitBoundRegion d) :
    p.swap ∈ transitBoundRegion d := by
  rw [transitBoundRegion_def] at hp ⊢; exact swap_mem_symConvexHull hp

@[simp] lemma swap_mem_transitBoundRegion_iff {d : ℕ} {p : ℝ × ℝ} :
    p.swap ∈ transitBoundRegion d ↔ p ∈ transitBoundRegion d :=
  ⟨fun h ↦ by simpa using swap_mem_transitBoundRegion h, swap_mem_transitBoundRegion⟩

lemma mem_transitBoundRegion_of_le {d l : ℕ} (hl : l ≤ d) :
    ((l : ℝ) / d, ((l : ℝ) / d) ^ 2) ∈ transitBoundRegion d := by
  rw [transitBoundRegion_def]; exact mem_symConvexHull_of_mem ⟨l, ⟨Nat.zero_le l, hl⟩, rfl⟩

lemma swap_mem_transitBoundRegion_of_le {d l : ℕ} (hl : l ≤ d) :
    (((l : ℝ) / d) ^ 2, (l : ℝ) / d) ∈ transitBoundRegion d :=
  swap_mem_transitBoundRegion (mem_transitBoundRegion_of_le hl)

lemma zero_mem_transitBoundRegion (d : ℕ) : (0, 0) ∈ transitBoundRegion d := by
  simpa using mem_transitBoundRegion_of_le (Nat.zero_le d)

lemma one_mem_transitBoundRegion {d : ℕ} (hd : 0 < d) : (1, 1) ∈ transitBoundRegion d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simpa [div_self hd_ne] using mem_transitBoundRegion_of_le (le_refl d)

/-- Scaling the degree parameter by `0 < c` enlarges `transitBoundRegion`. -/
theorem transitBoundRegion_subset_mul_left {d c : ℕ} (hc : 0 < c) :
    transitBoundRegion d ⊆ transitBoundRegion (c * d) := by
  have hdiv : ∀ l : ℕ, ((c * l : ℕ) : ℝ) / ((c * d : ℕ) : ℝ) = (l : ℝ) / d := fun l ↦ by
    push_cast; exact mul_div_mul_left (l : ℝ) (d : ℝ) (Nat.cast_ne_zero.mpr hc.ne')
  rw [transitBoundRegion_def]
  refine symConvexHull_minimal (convex_transitBoundRegion (c * d)) ?_ ?_
  · rintro _ ⟨l, ⟨_, hl⟩, rfl⟩
    have h := mem_transitBoundRegion_of_le (Nat.mul_le_mul_left c hl); rwa [hdiv l] at h
  · rintro _ ⟨l, ⟨_, hl⟩, rfl⟩
    have h := swap_mem_transitBoundRegion_of_le (Nat.mul_le_mul_left c hl); rwa [hdiv l] at h

/-- Every point of `transitBoundRegion d` lies in the unit square $[0, 1]^2$. -/
theorem transitBoundRegion_subset_unitSquare (d : ℕ) :
    transitBoundRegion d ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
  have hmem : ∀ l ≤ d, ((l : ℝ) / d, ((l : ℝ) / d) ^ 2) ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
    intro l hl; rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have h0 : 0 ≤ (l : ℝ) / d := div_nonneg (Nat.cast_nonneg l) hd0.le
      have h1 : (l : ℝ) / d ≤ 1 := (div_le_one hd0).mpr (Nat.cast_le.mpr hl)
      exact ⟨⟨h0, h1⟩, ⟨sq_nonneg _, by nlinarith⟩⟩
  rw [transitBoundRegion_def]
  refine symConvexHull_minimal ((convex_Icc 0 1).prod (convex_Icc 0 1)) ?_ ?_
  · rintro _ ⟨l, ⟨_, hl⟩, rfl⟩; exact hmem l hl
  · rintro _ ⟨l, ⟨_, hl⟩, rfl⟩; exact (hmem l hl).symm

/-- The `m`-dimensional discrete torus graph $T^m_k = C_k^{\Box m}$ on `Fin m → Fin k`. -/
@[expose] def torusGraph (m k : ℕ) : SimpleGraph (Fin m → Fin k) := boxPower m (cycleGraph k)

/-- The sequence $\mathcal{T}^m = (T^m_k)_{k \ge 1}$ of `m`-dimensional discrete torus graphs. -/
@[expose] def torusSeq (m : ℕ) (k : ℕ+) : SimpleGraph (Fin m → Fin k) := torusGraph m k

lemma torusGraph_def (m k : ℕ) : torusGraph m k = boxPower m (cycleGraph k) := rfl

lemma torusSeq_def (m : ℕ) (k : ℕ+) : torusSeq m k = torusGraph m k := rfl

@[simp, grind =] lemma torusGraph_adj {m k : ℕ} {x y : Fin m → Fin k} :
    (torusGraph m k).Adj x y ↔
      ∃ i : Fin m, (cycleGraph k).Adj (x i) (y i) ∧ ∀ j : Fin m, j ≠ i → x j = y j :=
  SimpleGraph.boxPower_adj

/-- Decidable adjacency relation on `torusGraph`. -/
instance instDecidableRelTorusGraphAdj (m k : ℕ) : DecidableRel (torusGraph m k).Adj :=
  inferInstanceAs (DecidableRel (boxPower m (cycleGraph k)).Adj)

/-- Decidable adjacency relation on `torusSeq`. -/
instance instDecidableRelTorusSeqAdj (m : ℕ) (k : ℕ+) : DecidableRel (torusSeq m k).Adj :=
  instDecidableRelTorusGraphAdj m k

private lemma isRegularOfDegree_boxPower (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (boxPower m G).IsRegularOfDegree (d * m) := by
  intro x; rw [← (boxPower m G).card_neighborFinset_eq_degree]
  have hsum : ∑ i : Fin m, #(G.neighborFinset (x i)) = d * m := by
    simp [G.card_neighborFinset_eq_degree, hreg.degree_eq, Nat.mul_comm]
  rw [← hsum, ← Finset.card_sigma]
  refine (Finset.card_bij (fun (p : Σ _ : Fin m, V) _ ↦ Function.update x p.1 p.2) ?_ ?_ ?_).symm
  · rintro ⟨i, v⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, mem_neighborFinset, true_and] at hp
    exact (mem_neighborFinset _ _ _).mpr ⟨i, by simpa using hp, fun j hj ↦ by simp [hj]⟩
  · rintro ⟨i₁, v₁⟩ hp₁ ⟨i₂, v₂⟩ _ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, mem_neighborFinset, true_and] at hp₁
    by_cases hij : i₁ = i₂
    · subst hij; have hv : v₁ = v₂ := by simpa using congrFun heq i₁
      subst hv; rfl
    · exact (hp₁.ne (by simpa [hij] using (congrFun heq i₁).symm)).elim
  · intro y hy; obtain ⟨i, hadj, heq⟩ := (mem_neighborFinset _ _ _).mp hy
    refine ⟨⟨i, y i⟩, by simp [hadj], funext fun j ↦ ?_⟩; by_cases hj : j = i
    · subst hj; simp
    · simp [hj, heq j hj]

/-- For `3 ≤ k`, the `m`-dimensional discrete torus `torusGraph m k` is `(2 * m)`-regular. -/
theorem isRegularOfDegree_torusGraph {m k : ℕ} (hk : 3 ≤ k) :
    (torusGraph m k).IsRegularOfDegree (2 * m) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  exact isRegularOfDegree_boxPower m fun _ ↦ cycleGraph_degree_three_le

/-- At `k = 2`, `torusGraph m 2` is the `m`-dimensional hypercube and is `m`-regular. -/
theorem isRegularOfDegree_torusGraph_two (m : ℕ) : (torusGraph m 2).IsRegularOfDegree m := by
  have h : (torusGraph m 2).IsRegularOfDegree (1 * m) :=
    isRegularOfDegree_boxPower m (G := cycleGraph 2) (d := 1) fun v ↦ by fin_cases v <;> decide
  rwa [one_mul] at h

/-- Counterexample witnessing that `torusGraph 2 2` ($T^2_2$) is `2`-regular rather than
`4`-regular (`2 * 2`), since $+1 \equiv -1 \pmod{2}$ collapses opposite cycle steps. -/
theorem not_isRegularOfDegree_torusGraph_two_two :
    ¬(torusGraph 2 2).IsRegularOfDegree (2 * 2) := by
  intro h
  have h2 := isRegularOfDegree_torusGraph_two 2 (0 : Fin 2 → Fin 2)
  have h4 := h (0 : Fin 2 → Fin 2)
  omega

/-- For `1 ≤ k`, the discrete torus `torusGraph m k` is connected. -/
theorem connected_torusGraph {m k : ℕ} (hk : 1 ≤ k) : (torusGraph m k).Connected :=
  SimpleGraph.boxPower_connected ((connected_pathGraph.mpr (by omega)).mono pathGraph_le_cycleGraph)

/-- An independent exact `r`-cover of a simple graph `G` is an independent set `S ⊆ V` such that
every vertex `v ∉ S` is adjacent to exactly `r` vertices in `S`. -/
def IsIndepExactCover {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop :=
  G.IsIndepSet S ∧ ∀ v ∉ S, (G.neighborSet v ∩ S).encard = (r : ℕ∞)

lemma isIndepExactCover_def {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Set V) :
    IsIndepExactCover G r S =
      (G.IsIndepSet S ∧ ∀ v ∉ S, (G.neighborSet v ∩ S).encard = (r : ℕ∞)) := by rfl

@[simp, grind =] lemma isIndepExactCover_iff {V : Type*} {G : SimpleGraph V} {r : ℕ} {S : Set V} :
    IsIndepExactCover G r S ↔
      G.IsIndepSet S ∧ ∀ v ∉ S, (G.neighborSet v ∩ S).encard = (r : ℕ∞) := by rfl

lemma IsIndepExactCover.isIndepSet {V : Type*} {G : SimpleGraph V} {r : ℕ} {S : Set V}
    (h : IsIndepExactCover G r S) : G.IsIndepSet S := (isIndepExactCover_iff.mp h).1

lemma IsIndepExactCover.encard_neighborSet_inter {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {S : Set V} (h : IsIndepExactCover G r S) {v : V} (hv : v ∉ S) :
    (G.neighborSet v ∩ S).encard = (r : ℕ∞) := (isIndepExactCover_iff.mp h).2 v hv

lemma isIndepExactCover_iff_card_filter {V : Type*} {G : SimpleGraph V} [LocallyFinite G]
    {r : ℕ} {S : Set V} [DecidablePred (· ∈ S)] : IsIndepExactCover G r S ↔
      G.IsIndepSet S ∧ ∀ v ∉ S, #((G.neighborFinset v).filter (· ∈ S)) = r := by
  refine isIndepExactCover_iff.trans (and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_)
  have hcoe : (((G.neighborFinset v).filter (· ∈ S) : Finset V) : Set V) =
      G.neighborSet v ∩ S := by ext u; simp
  rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]

lemma isIndepExactCover_coe_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {S : Finset V} :
    IsIndepExactCover G r (S : Set V) ↔
      G.IsIndepSet (S : Set V) ∧ ∀ v ∉ S, inducedDegree G S v = r := by
  rw [isIndepExactCover_iff_card_filter]; refine and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  simp only [Finset.mem_coe, inducedDegree_eq_card_neighborFinset_filter]

/-- The empty set is an independent exact `0`-cover of every simple graph. -/
theorem isIndepExactCover_empty {V : Type*} (G : SimpleGraph V) : IsIndepExactCover G 0 ∅ :=
  isIndepExactCover_iff.mpr ⟨Set.pairwise_empty _, fun _ _ ↦ by simp⟩

end BoundRegionAndTorus

end Papers.arxiv_2307_06054
