module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang Zhou, Changjiang Bu, "Oriented
   spanning trees and stationary distribution of digraphs", arXiv:2307.01962,
   https://arxiv.org/abs/2307.01962, DOI: https://doi.org/10.1016/j.aam.2023.102576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01962.Defs
public import Papers.arxiv_2307_01962.MatrixPrelims
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Biclique Spanning Tree Reductions for `arXiv:2307.01962`

Formalizes the biclique-partition spanning-tree reduction theory and its line-digraph
consequences (Levine's weighted spanning-tree formulas and Knuth's oriented spanning-tree
formulas) from `arXiv:2307.01962` (*Oriented spanning trees and stationary distribution of
digraphs*) under standard Lean axioms:

1. **Digraph isomorphism invariance and natural line-digraph biclique partition**:
   invariance of `weightedTreeEnumerator` and `spanningTreeCount` along `Digraph.Iso`, proof
   that `lineBicliquePartition D` partitions all arcs of `lineDigraph D`, isomorphism
   `lineBicliqueDigraphIso` between `bicliqueDigraph (lineBicliquePartition D)` and `D` when
   `0 < D.outDegree u * D.inDegree u` everywhere, and weight-transport bridges for
   `omegaWeights` and `thetaWeights`.
2. **Bipartite digraph `H` and Schur complement spanning-tree reduction**:
   construction of `(bipartiteBicliqueDigraph D ε, bipartiteBicliqueWeights w ε)` with incidence
   matrices `bicliqueIncidenceR` and `bicliqueIncidenceS`, block Laplacian decomposition, Schur
   complement identities recovering `digraphLaplacian D (vertexInducedWeight w)` and
   `digraphLaplacian (bicliqueDigraph ε) (omegaWeights w ε)`, cofactor factorizations, and both
   general-field and formal-indeterminate spanning-tree reduction formulas.
3. **Unweighted biclique spanning-tree reduction**:
   specialization to unit vertex weights over `ℝ` via `thetaWeights ε`.
4. **Line-digraph spanning-tree enumerators and Knuth's formulas**:
   Levine's individual-arc and summed spanning-tree enumerator identities over any commutative
   ring `R`, together with Knuth's general and balanced line-digraph spanning-tree formulas.

## Source correspondence

- `arXiv:2307.01962`
  `Oriented_spanning_trees_and_stationary_distribution_of_digraphs.tex`:
  - Observation 1.4 (`\label{obs1.4}`, L147–149):
    `isBicliquePartition_lineBicliquePartition`, `bicliqueDigraph_lineBicliquePartition_adj`,
    `lineBicliqueDigraphIso`, `omegaWeights_lineBicliquePartition_eq`,
    `thetaWeights_lineBicliquePartition_eq`.
  - Theorem 3.1 (`\label{thm3.1}`, L212–281):
    `bipartiteBicliqueDigraph`, `bipartiteBicliqueWeights`,
    `digraphLaplacian_bipartiteBicliqueDigraph`,
    `schurComplement_bipartiteBicliqueDigraph_inl`,
    `schurComplement_bipartiteBicliqueDigraph_inr`,
    `weightedTreeEnumerator_bipartiteBicliqueDigraph_inl`,
    `weightedTreeEnumerator_bipartiteBicliqueDigraph_inr`,
    `thm3_1_part1_field`, `thm3_1_part2_field`,
    `thm3_1_part1_indeterminates`, `thm3_1_part2_indeterminates`.
  - Corollary L284 (`[14, Theorem 1.1]`, L284–303):
    `levine_sum_lineDigraph_weightedTreeEnumerator`.
  - Theorem 3.3 (`\label{thm3.3}`, L310–320): `thm3_3_part1`, `thm3_3_part2`.
  - Theorem 1.3 (`\label{thm1.3}`, L139–145): `levine_lineDigraph_weightedTreeEnumerator`.
  - Theorem 1.1 (`\label{thm1.1}`, L117–126):
    `knuth_lineDigraph_spanningTreeCount_tail`, `knuth_lineDigraph_spanningTreeCount`,
    `knuth_lineDigraph_spanningTreeCount_vertex`, `knuth_lineDigraph_spanningTreeCount_balanced`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_01962

/-! ### 1. Digraph Isomorphism Invariance and Line Biclique Partition -/

section LineBicliqueIso

/-- Equivalence of directed arcs induced by a digraph isomorphism `φ : D₁.Iso D₂`. -/
def digraphIsoArcEquiv {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : D₁.Iso D₂) : DigraphArc D₁ ≃ DigraphArc D₂ where
  toFun e := ⟨φ e.tail, φ e.head, φ.map_rel_iff.mpr e.adj⟩
  invFun f := ⟨φ.symm f.tail, φ.symm f.head, φ.symm.map_rel_iff.mpr f.adj⟩
  left_inv e := by ext <;> simp
  right_inv f := by ext <;> simp

/-- Definitional expansion of `digraphIsoArcEquiv`. -/
theorem digraphIsoArcEquiv_def {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : D₁.Iso D₂) (e : DigraphArc D₁) :
    digraphIsoArcEquiv φ e = ⟨φ e.tail, φ e.head, φ.map_rel_iff.mpr e.adj⟩ := by
  unfold digraphIsoArcEquiv; rfl

@[simp, grind =] theorem digraphIsoArcEquiv_tail {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} (φ : D₁.Iso D₂) (e : DigraphArc D₁) :
    (digraphIsoArcEquiv φ e).tail = φ e.tail := by unfold digraphIsoArcEquiv; rfl

@[simp, grind =] theorem digraphIsoArcEquiv_head {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} (φ : D₁.Iso D₂) (e : DigraphArc D₁) :
    (digraphIsoArcEquiv φ e).head = φ e.head := by unfold digraphIsoArcEquiv; rfl

@[simp] theorem digraphIsoArcEquiv_symm {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : D₁.Iso D₂) : (digraphIsoArcEquiv φ).symm = digraphIsoArcEquiv φ.symm := by ext <;> rfl

/-- Digraph isomorphisms preserve `weightedOutDeg` under compatible arc weights. -/
theorem weightedOutDeg_congr_iso {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂] [AddCommMonoid R]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) {w₁ : DigraphArc D₁ → R}
    {w₂ : DigraphArc D₂ → R} (hw : ∀ e, w₁ e = w₂ (digraphIsoArcEquiv φ e)) (u : V₁) :
    weightedOutDeg D₁ w₁ u = weightedOutDeg D₂ w₂ (φ u) := by
  classical
  rw [weightedOutDeg_def, weightedOutDeg_def]
  refine Fintype.sum_equiv φ.toEquiv _ _ fun v ↦ ?_
  by_cases h : D₁.Adj u v
  · simpa [h, φ.map_rel_iff.mpr h, digraphIsoArcEquiv_def] using hw ⟨u, v, h⟩
  · simp [h, show ¬ D₂.Adj (φ u) (φ v) from fun hc ↦ h (φ.map_rel_iff.mp hc)]

/-- Digraph isomorphisms preserve `weightedTreeEnumerator` under compatible arc weights. -/
theorem weightedTreeEnumerator_congr_iso {V₁ V₂ R : Type*} [Fintype V₁] [Fintype V₂]
    [CommRing R] {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) {w₁ : DigraphArc D₁ → R}
    {w₂ : DigraphArc D₂ → R} (hw : ∀ e, w₁ e = w₂ (digraphIsoArcEquiv φ e)) (u : V₁) :
    weightedTreeEnumerator D₁ w₁ u = weightedTreeEnumerator D₂ w₂ (φ u) := by
  classical
  have hedge : ∀ x y : V₁,
      edgeWeightMatrix D₁ w₁ x y = edgeWeightMatrix D₂ w₂ (φ x) (φ y) := fun x y ↦ by
    by_cases h : D₁.Adj x y
    · rw [edgeWeightMatrix_apply_adj D₁ w₁ h,
        edgeWeightMatrix_apply_adj D₂ w₂ (φ.map_rel_iff.mpr h)]
      exact hw ⟨x, y, h⟩
    · rw [edgeWeightMatrix_apply_not_adj D₁ w₁ h,
        edgeWeightMatrix_apply_not_adj D₂ w₂ (fun hc ↦ h (φ.map_rel_iff.mp hc))]
  have hL : digraphLaplacian D₁ w₁ = (digraphLaplacian D₂ w₂).submatrix φ φ := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [digraphLaplacian_apply_same, weightedOutDeg_congr_iso φ hw x, hedge x x]
    · simp [digraphLaplacian_apply_of_ne _ _ hxy,
        digraphLaplacian_apply_of_ne _ _ (fun hc ↦ hxy (φ.injective hc)), hedge x y]
  let ψ : {y : V₁ // y ≠ u} ≃ {z : V₂ // z ≠ φ u} :=
    { toFun := fun y ↦ ⟨φ y.1, fun hc ↦ y.2 (φ.injective hc)⟩
      invFun := fun z ↦ ⟨φ.symm z.1,
        fun hc ↦ z.2 (by simpa [hc] using (φ.apply_symm_apply z.1).symm)⟩
      left_inv := fun y ↦ Subtype.ext (φ.symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext (φ.apply_symm_apply z.1) }
  have hsub : (digraphLaplacian D₁ w₁).submatrix Subtype.val Subtype.val =
      ((digraphLaplacian D₂ w₂).submatrix Subtype.val Subtype.val).submatrix ψ ψ := by
    rw [hL]; ext; rfl
  rw [← det_submatrix_digraphLaplacian_same D₁ w₁ u,
    ← det_submatrix_digraphLaplacian_same D₂ w₂ (φ u), hsub, Matrix.det_submatrix_equiv_self ψ]

/-- Digraph isomorphisms preserve `spanningTreeCount`. -/
theorem spanningTreeCount_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂) (u : V₁) :
    spanningTreeCount D₁ u = spanningTreeCount D₂ (φ u) := by
  have h := weightedTreeEnumerator_congr_iso φ
    (w₁ := fun _ ↦ (1 : ℤ)) (w₂ := fun _ ↦ (1 : ℤ)) (fun _ ↦ rfl) u
  rw [weightedTreeEnumerator_one, weightedTreeEnumerator_one] at h
  exact Int.ofNat.inj h

variable {V : Type*} [Fintype V]

/-- The natural vertex-centered bicliques `lineBicliquePartition D` form a biclique partition of
`lineDigraph D`. -/
theorem isBicliquePartition_lineBicliquePartition (D : Digraph V) :
    IsBicliquePartition (lineDigraph D) (lineBicliquePartition D) := by
  rw [isBicliquePartition_iff]
  intro a
  have hadj : a.tail.head = a.head.tail := (lineDigraph_adj D a.tail a.head).mp a.adj
  refine ⟨⟨a.tail.head, Digraph.outDegree_pos_iff.mpr ⟨a.head.head, hadj.symm ▸ a.head.adj⟩,
    Digraph.inDegree_pos_iff.mpr ⟨a.tail.tail, a.tail.adj⟩⟩, by simp [hadj.symm], ?_⟩
  rintro ⟨j, _, _⟩ ⟨hleft, _⟩
  simp only [lineBicliquePartition_apply, mem_lineBiclique_left] at hleft
  exact Subtype.ext hleft.symm

/-- Two bicliques in `lineBicliquePartition D` are adjacent iff `D.Adj i.1 j.1`. -/
theorem bicliqueDigraph_lineBicliquePartition_adj (D : Digraph V)
    (i j : {u : V // 0 < D.outDegree u ∧ 0 < D.inDegree u}) :
    (bicliqueDigraph (lineBicliquePartition D)).Adj i j ↔ D.Adj i.1 j.1 := by
  rw [bicliqueDigraph_adj]
  simp only [lineBicliquePartition_apply, mem_lineBiclique_right, mem_lineBiclique_left]
  exact ⟨fun ⟨e, ht, hh⟩ ↦ ht ▸ hh ▸ e.adj, fun h ↦ ⟨⟨i.1, j.1, h⟩, rfl, rfl⟩⟩

/-- Canonical digraph isomorphism between `bicliqueDigraph (lineBicliquePartition D)` and `D`
when every vertex of `D` has positive outdegree and positive indegree. -/
def lineBicliqueDigraphIso (D : Digraph V) (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u) :
    (bicliqueDigraph (lineBicliquePartition D)).Iso D where
  toFun i := i.1
  invFun u := ⟨u, Nat.pos_of_mul_pos_right (hd u), Nat.pos_of_mul_pos_left (hd u)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := (bicliqueDigraph_lineBicliquePartition_adj D _ _).symm

/-- Definitional expansion of `lineBicliqueDigraphIso` on vertices. -/
theorem lineBicliqueDigraphIso_def (D : Digraph V)
    (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u)
    (i : {u : V // 0 < D.outDegree u ∧ 0 < D.inDegree u}) :
    lineBicliqueDigraphIso D hd i = i.1 := by unfold lineBicliqueDigraphIso; rfl

@[simp, grind =] theorem lineBicliqueDigraphIso_apply (D : Digraph V)
    (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u)
    (i : {u : V // 0 < D.outDegree u ∧ 0 < D.inDegree u}) :
    lineBicliqueDigraphIso D hd i = i.1 := by unfold lineBicliqueDigraphIso; rfl

@[simp, grind =] theorem lineBicliqueDigraphIso_symm_apply (D : Digraph V)
    (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u) (u : V) :
    ((lineBicliqueDigraphIso D hd).symm u).1 = u := by unfold lineBicliqueDigraphIso; rfl

/-- Biclique weight of `lineBiclique D i hout hin` under arc weights `w` equals
`weightedOutDeg D w i`. -/
@[simp] theorem bicliqueWeight_lineBiclique {R : Type*} [AddCommMonoid R] (D : Digraph V)
    (w : DigraphArc D → R) (i : V) (hout : 0 < D.outDegree i) (hin : 0 < D.inDegree i) :
    bicliqueWeight w (lineBiclique D i hout hin) = weightedOutDeg D w i := by
  classical
  rw [bicliqueWeight_def, weightedOutDeg_eq_sum_outEdges]
  exact Finset.sum_congr (by ext e; simp [DirectedMultigraph.mem_outEdges]) fun _ _ ↦ rfl

/-- Biclique weight of `lineBicliquePartition D i` under arc weights `w` equals
`weightedOutDeg D w i.1`. -/
theorem bicliqueWeight_lineBicliquePartition {R : Type*} [AddCommMonoid R] (D : Digraph V)
    (w : DigraphArc D → R) (i : {u : V // 0 < D.outDegree u ∧ 0 < D.inDegree u}) :
    bicliqueWeight w (lineBicliquePartition D i) = weightedOutDeg D w i.1 := by simp

/-- Under `lineBicliqueDigraphIso D hd`, `omegaWeights w (lineBicliquePartition D)` coincides
with the arc weights `w` on `D` whenever every vertex has nonzero weighted outdegree. -/
theorem omegaWeights_lineBicliquePartition_eq {K : Type*} [Field K] (D : Digraph V)
    (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u) (w : DigraphArc D → K)
    (hw_ne : ∀ u : V, weightedOutDeg D w u ≠ 0)
    (a : DigraphArc (bicliqueDigraph (lineBicliquePartition D))) :
    omegaWeights w (lineBicliquePartition D) a =
      w (digraphIsoArcEquiv (lineBicliqueDigraphIso D hd) a) := by
  classical
  let e : DigraphArc D := digraphIsoArcEquiv (lineBicliqueDigraphIso D hd) a
  have hinter : (lineBicliquePartition D a.tail).right ∩
      (lineBicliquePartition D a.head).left = {e} := by
    ext f
    simp only [Finset.mem_inter, lineBicliquePartition_apply, mem_lineBiclique_right,
      mem_lineBiclique_left, Finset.mem_singleton]
    exact ⟨fun ⟨ht, hh⟩ ↦ by ext <;> [exact ht; exact hh],
      fun hf ↦ by subst hf; exact ⟨rfl, rfl⟩⟩
  have he_head : e.head = a.head.1 := by simp [e]
  rw [omegaWeights_def, bicliqueWeight_lineBicliquePartition, hinter, Finset.sum_singleton,
    weightedOutDeg_lineDigraph_vertexInduced, he_head, mul_div_cancel₀ _ (hw_ne a.head.1)]

/-- Spanning-tree enumerators of `(bicliqueDigraph (lineBicliquePartition D), omegaWeights w _)`
match those of `(D, w)` along `lineBicliqueDigraphIso D hd`. -/
theorem weightedTreeEnumerator_omegaWeights_lineBicliquePartition {K : Type*} [Field K]
    (D : Digraph V) (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u) (w : DigraphArc D → K)
    (hw_ne : ∀ u : V, weightedOutDeg D w u ≠ 0)
    (i : {u : V // 0 < D.outDegree u ∧ 0 < D.inDegree u}) :
    weightedTreeEnumerator (bicliqueDigraph (lineBicliquePartition D))
        (omegaWeights w (lineBicliquePartition D)) i =
      weightedTreeEnumerator D w i.1 := by
  simpa using weightedTreeEnumerator_congr_iso (lineBicliqueDigraphIso D hd)
    (omegaWeights_lineBicliquePartition_eq D hd w hw_ne) i

/-- For `lineBicliquePartition D`, `thetaWeights` assigns unit weight `1` to every arc when
every vertex of `D` has positive outdegree and indegree. -/
theorem thetaWeights_lineBicliquePartition_eq (D : Digraph V)
    (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u)
    (a : DigraphArc (bicliqueDigraph (lineBicliquePartition D))) :
    thetaWeights (lineBicliquePartition D) a = 1 := by
  rw [thetaWeights_eq_omegaWeights_one]
  refine omegaWeights_lineBicliquePartition_eq D hd (fun _ ↦ (1 : ℝ)) (fun u ↦ ?_) a
  rw [weightedOutDeg_one]
  exact Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_right (hd u)).ne'

/-- Spanning-tree enumerators of `(bicliqueDigraph (lineBicliquePartition D), thetaWeights _)`
equal `(spanningTreeCount D i.1 : ℝ)`. -/
theorem weightedTreeEnumerator_thetaWeights_lineBicliquePartition (D : Digraph V)
    (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u)
    (i : {u : V // 0 < D.outDegree u ∧ 0 < D.inDegree u}) :
    weightedTreeEnumerator (bicliqueDigraph (lineBicliquePartition D))
        (thetaWeights (lineBicliquePartition D)) i =
      (spanningTreeCount D i.1 : ℝ) := by
  rw [← weightedTreeEnumerator_one (R := ℝ) D i.1]
  simpa using weightedTreeEnumerator_congr_iso (lineBicliqueDigraphIso D hd)
    (w₂ := fun _ ↦ (1 : ℝ)) (fun a ↦ thetaWeights_lineBicliquePartition_eq D hd a) i

end LineBicliqueIso

/-! ### 2. Bipartite Digraph `H`, Schur Complements, and Vertex-Induced Spanning Tree Reduction -/

section BicliqueReduction

variable {V ι R K : Type*}

/-- Auxiliary bipartite digraph `H` on `V ⊕ ι` associated to `ε : ι → Biclique D`, with arcs
`Sum.inl u → Sum.inr j` when `u ∈ (ε j).left` and `Sum.inr i → Sum.inl u` when
`u ∈ (ε i).right`. -/
def bipartiteBicliqueDigraph (D : Digraph V) (ε : ι → Biclique D) : Digraph (V ⊕ ι) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr j => u ∈ (ε j).left
    | Sum.inr i, Sum.inl u => u ∈ (ε i).right
    | _, _ => False

/-- Definitional expansion of `bipartiteBicliqueDigraph`. -/
theorem bipartiteBicliqueDigraph_def (D : Digraph V) (ε : ι → Biclique D) :
    bipartiteBicliqueDigraph D ε =
      ⟨fun x y ↦ match x, y with
        | Sum.inl u, Sum.inr j => u ∈ (ε j).left
        | Sum.inr i, Sum.inl u => u ∈ (ε i).right
        | _, _ => False⟩ := by unfold bipartiteBicliqueDigraph; rfl

@[simp, grind =] theorem bipartiteBicliqueDigraph_adj_inl_inr (D : Digraph V)
    (ε : ι → Biclique D) (u : V) (j : ι) :
    (bipartiteBicliqueDigraph D ε).Adj (Sum.inl u) (Sum.inr j) ↔ u ∈ (ε j).left := by
  unfold bipartiteBicliqueDigraph; rfl

@[simp, grind =] theorem bipartiteBicliqueDigraph_adj_inr_inl (D : Digraph V)
    (ε : ι → Biclique D) (i : ι) (u : V) :
    (bipartiteBicliqueDigraph D ε).Adj (Sum.inr i) (Sum.inl u) ↔ u ∈ (ε i).right := by
  unfold bipartiteBicliqueDigraph; rfl

@[simp] theorem bipartiteBicliqueDigraph_not_adj_inl_inl (D : Digraph V)
    (ε : ι → Biclique D) (u v : V) :
    ¬ (bipartiteBicliqueDigraph D ε).Adj (Sum.inl u) (Sum.inl v) := by
  unfold bipartiteBicliqueDigraph; exact not_false

@[simp] theorem bipartiteBicliqueDigraph_not_adj_inr_inr (D : Digraph V)
    (ε : ι → Biclique D) (i j : ι) :
    ¬ (bipartiteBicliqueDigraph D ε).Adj (Sum.inr i) (Sum.inr j) := by
  unfold bipartiteBicliqueDigraph; exact not_false

/-- Arc weights on `bipartiteBicliqueDigraph D ε`: `bicliqueWeight w (ε j)` on `inl u → inr j`
and `w u` on `inr i → inl u`. -/
def bipartiteBicliqueWeights {D : Digraph V} [AddCommMonoid R] (w : V → R)
    (ε : ι → Biclique D) : DigraphArc (bipartiteBicliqueDigraph D ε) → R := fun a ↦
  match a.tail, a.head with
  | Sum.inl _, Sum.inr j => bicliqueWeight w (ε j)
  | Sum.inr _, Sum.inl u => w u
  | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => 0

/-- Definitional expansion of `bipartiteBicliqueWeights`. -/
theorem bipartiteBicliqueWeights_def {D : Digraph V} [AddCommMonoid R] (w : V → R)
    (ε : ι → Biclique D) (a : DigraphArc (bipartiteBicliqueDigraph D ε)) :
    bipartiteBicliqueWeights w ε a =
      match a.tail, a.head with
      | Sum.inl _, Sum.inr j => bicliqueWeight w (ε j)
      | Sum.inr _, Sum.inl u => w u
      | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => 0 := by
  unfold bipartiteBicliqueWeights; rfl

@[simp, grind =] theorem bipartiteBicliqueWeights_apply_inl_inr {D : Digraph V}
    [AddCommMonoid R] (w : V → R) (ε : ι → Biclique D) {u : V} {j : ι}
    (h : (bipartiteBicliqueDigraph D ε).Adj (Sum.inl u) (Sum.inr j)) :
    bipartiteBicliqueWeights w ε ⟨Sum.inl u, Sum.inr j, h⟩ = bicliqueWeight w (ε j) := by
  unfold bipartiteBicliqueWeights; rfl

@[simp, grind =] theorem bipartiteBicliqueWeights_apply_inr_inl {D : Digraph V}
    [AddCommMonoid R] (w : V → R) (ε : ι → Biclique D) {i : ι} {u : V}
    (h : (bipartiteBicliqueDigraph D ε).Adj (Sum.inr i) (Sum.inl u)) :
    bipartiteBicliqueWeights w ε ⟨Sum.inr i, Sum.inl u, h⟩ = w u := by
  unfold bipartiteBicliqueWeights; rfl

/-- Left biclique incidence matrix `R_ε` with entry `bicliqueWeight w (ε j)` if `u ∈ (ε j).left`
and `0` otherwise. -/
noncomputable def bicliqueIncidenceR {D : Digraph V} [AddCommMonoid R] (w : V → R)
    (ε : ι → Biclique D) : Matrix V ι R := by
  classical
  exact Matrix.of fun u j ↦ if u ∈ (ε j).left then bicliqueWeight w (ε j) else 0

/-- Definitional expansion of `bicliqueIncidenceR`. -/
theorem bicliqueIncidenceR_def [DecidableEq V] {D : Digraph V} [AddCommMonoid R] (w : V → R)
    (ε : ι → Biclique D) :
    bicliqueIncidenceR w ε =
      Matrix.of fun u j ↦ if u ∈ (ε j).left then bicliqueWeight w (ε j) else 0 := by
  classical
  unfold bicliqueIncidenceR; ext u j; by_cases h : u ∈ (ε j).left <;> simp [h]

@[simp, grind =] theorem bicliqueIncidenceR_apply [DecidableEq V] {D : Digraph V}
    [AddCommMonoid R] (w : V → R) (ε : ι → Biclique D) (u : V) (j : ι) :
    bicliqueIncidenceR w ε u j = if u ∈ (ε j).left then bicliqueWeight w (ε j) else 0 := by
  rw [bicliqueIncidenceR_def, Matrix.of_apply]

/-- Right biclique incidence matrix `S_ε` with entry `w u` if `u ∈ (ε i).right` and `0`
otherwise. -/
noncomputable def bicliqueIncidenceS {D : Digraph V} [Zero R] (w : V → R)
    (ε : ι → Biclique D) : Matrix ι V R := by
  classical
  exact Matrix.of fun i u ↦ if u ∈ (ε i).right then w u else 0

/-- Definitional expansion of `bicliqueIncidenceS`. -/
theorem bicliqueIncidenceS_def [DecidableEq V] {D : Digraph V} [Zero R] (w : V → R)
    (ε : ι → Biclique D) :
    bicliqueIncidenceS w ε = Matrix.of fun i u ↦ if u ∈ (ε i).right then w u else 0 := by
  classical
  unfold bicliqueIncidenceS; ext i u; by_cases h : u ∈ (ε i).right <;> simp [h]

@[simp, grind =] theorem bicliqueIncidenceS_apply [DecidableEq V] {D : Digraph V} [Zero R]
    (w : V → R) (ε : ι → Biclique D) (i : ι) (u : V) :
    bicliqueIncidenceS w ε i u = if u ∈ (ε i).right then w u else 0 := by
  rw [bicliqueIncidenceS_def, Matrix.of_apply]

private theorem sum_bicliquePartition_indicator [Fintype ι] [DecidableEq V] [AddCommMonoid R]
    {D : Digraph V} {ε : ι → Biclique D} (hε : IsBicliquePartition D ε) (u v : V) (c : R) :
    (∑ j : ι, if u ∈ (ε j).left ∧ v ∈ (ε j).right then c else 0) =
      let _ := Classical.propDecidable
      if D.Adj u v then c else 0 := by
  classical
  by_cases huv : D.Adj u v
  · obtain ⟨j₀, hj₀, huniq⟩ := (isBicliquePartition_iff D ε).mp hε ⟨u, v, huv⟩
    have hfilt : Finset.univ.filter (fun j : ι ↦ u ∈ (ε j).left ∧ v ∈ (ε j).right) = {j₀} := by
      ext j
      simpa using ⟨fun hj ↦ huniq j hj, fun hj ↦ hj ▸ hj₀⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]; simp [huv]
  · simp [huv, show ∀ j : ι, ¬ (u ∈ (ε j).left ∧ v ∈ (ε j).right) from
      fun j ⟨hl, hr⟩ ↦ huv ((ε j).adj_mem u hl v hr)]

private theorem sum_row_bicliqueIncidenceR [Fintype V] [Fintype ι]
    [AddCommMonoid R] {D : Digraph V} (w : V → R) {ε : ι → Biclique D}
    (hε : IsBicliquePartition D ε) (u : V) :
    ∑ j : ι, bicliqueIncidenceR w ε u j = weightedOutDeg D (vertexInducedWeight w) u := by
  classical
  have h1 : ∀ j : ι, bicliqueIncidenceR w ε u j =
      ∑ v : V, if u ∈ (ε j).left ∧ v ∈ (ε j).right then w v else 0 := fun j ↦ by
    rw [bicliqueIncidenceR_apply, bicliqueWeight_def]
    by_cases hu : u ∈ (ε j).left <;> simp [hu]
  simp_rw [h1]
  rw [Finset.sum_comm, weightedOutDeg_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [sum_bicliquePartition_indicator hε u v (w v)]
  by_cases huv : D.Adj u v <;> simp [huv]

private theorem sum_row_bicliqueIncidenceS [Fintype V] [AddCommMonoid R]
    {D : Digraph V} (w : V → R) (ε : ι → Biclique D) (i : ι) :
    ∑ u : V, bicliqueIncidenceS w ε i u = bicliqueWeight w (ε i) := by
  classical
  simp [bicliqueIncidenceS_apply, bicliqueWeight_def]

/-- Block decomposition of the Laplacian matrix of `(bipartiteBicliqueDigraph D ε,
bipartiteBicliqueWeights w ε)` under a biclique partition `ε`. -/
theorem digraphLaplacian_bipartiteBicliqueDigraph [Fintype V] [Fintype ι] [DecidableEq V]
    [DecidableEq ι] [CommRing R] (D : Digraph V) (w : V → R) {ε : ι → Biclique D}
    (hε : IsBicliquePartition D ε) :
    digraphLaplacian (bipartiteBicliqueDigraph D ε) (bipartiteBicliqueWeights w ε) =
      Matrix.fromBlocks
        (Matrix.diagonal fun u ↦ weightedOutDeg D (vertexInducedWeight w) u)
        (-bicliqueIncidenceR w ε) (-bicliqueIncidenceS w ε)
        (Matrix.diagonal fun i ↦ bicliqueWeight w (ε i)) := by
  classical
  have hout_inl : ∀ u : V, weightedOutDeg (bipartiteBicliqueDigraph D ε)
      (bipartiteBicliqueWeights w ε) (Sum.inl u) =
      weightedOutDeg D (vertexInducedWeight w) u := fun u ↦ by
    rw [weightedOutDeg_def, Fintype.sum_sum_type]
    have h1 : (∑ j : ι, if h : (bipartiteBicliqueDigraph D ε).Adj (Sum.inl u) (Sum.inr j) then
        bipartiteBicliqueWeights w ε ⟨Sum.inl u, Sum.inr j, h⟩ else 0) =
        ∑ j : ι, bicliqueIncidenceR w ε u j :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hj : u ∈ (ε j).left <;> simp [hj]
    simpa [h1] using sum_row_bicliqueIncidenceR w hε u
  have hout_inr : ∀ i : ι, weightedOutDeg (bipartiteBicliqueDigraph D ε)
      (bipartiteBicliqueWeights w ε) (Sum.inr i) = bicliqueWeight w (ε i) := fun i ↦ by
    rw [weightedOutDeg_def, Fintype.sum_sum_type]
    have h1 : (∑ u : V, if h : (bipartiteBicliqueDigraph D ε).Adj (Sum.inr i) (Sum.inl u) then
        bipartiteBicliqueWeights w ε ⟨Sum.inr i, Sum.inl u, h⟩ else 0) =
        ∑ u : V, bicliqueIncidenceS w ε i u :=
      Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ∈ (ε i).right <;> simp [hu]
    simpa [h1] using sum_row_bicliqueIncidenceS w ε i
  ext x y
  rcases x with u | i <;> rcases y with v | j
  · by_cases huv : u = v
    · subst huv; simp [digraphLaplacian_apply_same, hout_inl u]
    · simp [digraphLaplacian_apply_of_ne _ _ (fun h ↦ huv (Sum.inl.inj h)),
        Matrix.diagonal_apply_ne _ huv]
  · rw [digraphLaplacian_apply_of_ne _ _ (by simp), Matrix.fromBlocks_apply₁₂, Matrix.neg_apply]
    by_cases hj : u ∈ (ε j).left
    · rw [edgeWeightMatrix_apply_adj _ _ ((bipartiteBicliqueDigraph_adj_inl_inr D ε u j).mpr hj)]
      simp [hj]
    · rw [edgeWeightMatrix_apply_not_adj _ _ (by simpa using hj)]; simp [hj]
  · rw [digraphLaplacian_apply_of_ne _ _ (by simp), Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
    by_cases hu : v ∈ (ε i).right
    · rw [edgeWeightMatrix_apply_adj _ _ ((bipartiteBicliqueDigraph_adj_inr_inl D ε i v).mpr hu)]
      simp [hu]
    · rw [edgeWeightMatrix_apply_not_adj _ _ (by simpa using hu)]; simp [hu]
  · by_cases hij : i = j
    · subst hij; simp [digraphLaplacian_apply_same, hout_inr i]
    · simp [digraphLaplacian_apply_of_ne _ _ (fun h ↦ hij (Sum.inr.inj h)),
        Matrix.diagonal_apply_ne _ hij]

private theorem inv_diagonal_eq {α : Type*} [Fintype α] [DecidableEq α] [Field K]
    (d : α → K) (hd : ∀ a, d a ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun a ↦ (d a)⁻¹ := by
  have hdet : IsUnit (Matrix.diagonal d).det := isUnit_iff_ne_zero.mpr <| by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun a _ ↦ hd a
  have hmul : Matrix.diagonal d * Matrix.diagonal (fun a ↦ (d a)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun a ↦ mul_inv_cancel₀ (hd a))
  calc (Matrix.diagonal d)⁻¹
      = (Matrix.diagonal d)⁻¹ * (Matrix.diagonal d * Matrix.diagonal fun a ↦ (d a)⁻¹) := by
        rw [hmul, Matrix.mul_one]
    _ = Matrix.diagonal fun a ↦ (d a)⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- First Schur complement identity: `D₁ - R_ε * D₂⁻¹ * S_ε` equals
`digraphLaplacian D (vertexInducedWeight w)`. -/
theorem schurComplement_bipartiteBicliqueDigraph_inl [Fintype V] [Fintype ι] [DecidableEq V]
    [DecidableEq ι] [Field K] (D : Digraph V) (w : V → K) {ε : ι → Biclique D}
    (hε : IsBicliquePartition D ε) (hwQ_ne : ∀ i : ι, bicliqueWeight w (ε i) ≠ 0) :
    Matrix.diagonal (fun u ↦ weightedOutDeg D (vertexInducedWeight w) u) -
        bicliqueIncidenceR w ε * (Matrix.diagonal fun i ↦ bicliqueWeight w (ε i))⁻¹ *
          bicliqueIncidenceS w ε =
      digraphLaplacian D (vertexInducedWeight w) := by
  classical
  rw [inv_diagonal_eq _ hwQ_ne]
  have hprod : bicliqueIncidenceR w ε * Matrix.diagonal (fun i ↦ (bicliqueWeight w (ε i))⁻¹) *
      bicliqueIncidenceS w ε = edgeWeightMatrix D (vertexInducedWeight w) := by
    ext u v; rw [Matrix.mul_apply]
    have hterm : ∀ j : ι,
        (bicliqueIncidenceR w ε * Matrix.diagonal fun i ↦ (bicliqueWeight w (ε i))⁻¹) u j *
          bicliqueIncidenceS w ε j v =
        if u ∈ (ε j).left ∧ v ∈ (ε j).right then w v else 0 := fun j ↦ by
      rw [Matrix.mul_diagonal, bicliqueIncidenceR_apply, bicliqueIncidenceS_apply]
      by_cases hu : u ∈ (ε j).left <;> by_cases hv : v ∈ (ε j).right <;>
        simp [hu, hv, mul_inv_cancel₀ (hwQ_ne j)]
    simp_rw [hterm]
    rw [sum_bicliquePartition_indicator hε u v (w v)]
    by_cases huv : D.Adj u v <;> simp [huv]
  rw [hprod]; ext u v
  by_cases huv : u = v
  · subst huv; simp [digraphLaplacian_apply_same]
  · simp [digraphLaplacian_apply_of_ne _ _ huv, Matrix.diagonal_apply_ne _ huv]

/-- Second Schur complement identity: `D₂ - S_ε * D₁⁻¹ * R_ε` equals
`digraphLaplacian (bicliqueDigraph ε) (omegaWeights w ε)`. -/
theorem schurComplement_bipartiteBicliqueDigraph_inr [Fintype V] [Fintype ι] [DecidableEq V]
    [DecidableEq ι] [Field K] (D : Digraph V) (w : V → K) {ε : ι → Biclique D}
    (hε : IsBicliquePartition D ε)
    (hd_ne : ∀ u : V, weightedOutDeg D (vertexInducedWeight w) u ≠ 0) :
    Matrix.diagonal (fun i ↦ bicliqueWeight w (ε i)) -
        bicliqueIncidenceS w ε *
          (Matrix.diagonal fun u ↦ weightedOutDeg D (vertexInducedWeight w) u)⁻¹ *
          bicliqueIncidenceR w ε =
      digraphLaplacian (bicliqueDigraph ε) (omegaWeights w ε) := by
  classical
  rw [inv_diagonal_eq _ hd_ne]
  let d : V → K := fun u ↦ weightedOutDeg D (vertexInducedWeight w) u
  have hprod : bicliqueIncidenceS w ε * Matrix.diagonal (fun u ↦ (d u)⁻¹) *
      bicliqueIncidenceR w ε = edgeWeightMatrix (bicliqueDigraph ε) (omegaWeights w ε) := by
    ext i j; rw [Matrix.mul_apply]
    have hinter : (ε i).right ∩ (ε j).left =
        Finset.univ.filter (fun u : V ↦ u ∈ (ε i).right ∧ u ∈ (ε j).left) := by ext; simp
    have hsum : (∑ u : V,
          (bicliqueIncidenceS w ε * Matrix.diagonal fun u ↦ (d u)⁻¹) i u *
            bicliqueIncidenceR w ε u j) =
        bicliqueWeight w (ε j) * ∑ u ∈ (ε i).right ∩ (ε j).left, w u / d u := by
      rw [hinter, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.mul_diagonal, bicliqueIncidenceS_apply, bicliqueIncidenceR_apply]
      by_cases hi : u ∈ (ε i).right <;> by_cases hj : u ∈ (ε j).left <;>
        simp [hi, hj, div_eq_mul_inv, mul_comm, mul_left_comm]
    rw [hsum]
    by_cases hij : (bicliqueDigraph ε).Adj i j
    · rw [edgeWeightMatrix_apply_adj _ _ hij, omegaWeights_def]
    · rw [edgeWeightMatrix_apply_not_adj _ _ hij, Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
        hij ((bicliqueDigraph_adj ε i j).mpr ⟨u, (Finset.mem_inter.mp hu).1,
          (Finset.mem_inter.mp hu).2⟩)]
      simp
  have hout : ∀ i : ι, weightedOutDeg (bicliqueDigraph ε) (omegaWeights w ε) i =
      bicliqueWeight w (ε i) := fun i ↦ by
    rw [← outWeight_edgeWeightMatrix, Matrix.outWeight_def, ← hprod]
    have hentry : ∀ j : ι,
        (bicliqueIncidenceS w ε * Matrix.diagonal (fun u ↦ (d u)⁻¹) *
          bicliqueIncidenceR w ε) i j =
        ∑ u : V, bicliqueIncidenceS w ε i u * (d u)⁻¹ * bicliqueIncidenceR w ε u j := fun j ↦ by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun u _ ↦ by rw [Matrix.mul_diagonal]
    simp_rw [hentry]; rw [Finset.sum_comm]
    calc ∑ u : V, ∑ j : ι, bicliqueIncidenceS w ε i u * (d u)⁻¹ * bicliqueIncidenceR w ε u j
        = ∑ u : V, bicliqueIncidenceS w ε i u * (d u)⁻¹ * ∑ j : ι, bicliqueIncidenceR w ε u j :=
          Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ u : V, bicliqueIncidenceS w ε i u := Finset.sum_congr rfl fun u _ ↦ by
          rw [sum_row_bicliqueIncidenceR w hε u, mul_assoc, inv_mul_cancel₀ (hd_ne u), mul_one]
      _ = bicliqueWeight w (ε i) := sum_row_bicliqueIncidenceS w ε i
  rw [hprod]; ext i j
  by_cases hij : i = j
  · subst hij; simp [digraphLaplacian_apply_same, hout i]
  · simp [digraphLaplacian_apply_of_ne _ _ hij, Matrix.diagonal_apply_ne _ hij]

/-- Cofactor factorization on `bipartiteBicliqueDigraph D ε` at `Sum.inl u`. -/
theorem weightedTreeEnumerator_bipartiteBicliqueDigraph_inl [Fintype V] [Fintype ι] [Field K]
    (D : Digraph V) (w : V → K) {ε : ι → Biclique D} (hε : IsBicliquePartition D ε)
    (hwQ_ne : ∀ i : ι, bicliqueWeight w (ε i) ≠ 0) (u : V) :
    weightedTreeEnumerator (bipartiteBicliqueDigraph D ε) (bipartiteBicliqueWeights w ε)
        (Sum.inl u) =
      (∏ i : ι, bicliqueWeight w (ε i)) *
        weightedTreeEnumerator D (vertexInducedWeight w) u := by
  classical
  have hL₂ : (Matrix.diagonal fun i : ι ↦ bicliqueWeight w (ε i)).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hwQ_ne i
  have h := weightedTreeEnumerator_schur_inl
    (digraphLaplacian_bipartiteBicliqueDigraph D w hε) hL₂
    (schurComplement_bipartiteBicliqueDigraph_inl D w hε hwQ_ne).symm u
  rwa [Matrix.det_diagonal] at h

/-- Cofactor factorization on `bipartiteBicliqueDigraph D ε` at `Sum.inr i`. -/
theorem weightedTreeEnumerator_bipartiteBicliqueDigraph_inr [Fintype V] [Fintype ι] [Field K]
    (D : Digraph V) (w : V → K) {ε : ι → Biclique D} (hε : IsBicliquePartition D ε)
    (hd_ne : ∀ u : V, weightedOutDeg D (vertexInducedWeight w) u ≠ 0) (i : ι) :
    weightedTreeEnumerator (bipartiteBicliqueDigraph D ε) (bipartiteBicliqueWeights w ε)
        (Sum.inr i) =
      (∏ v : V, weightedOutDeg D (vertexInducedWeight w) v) *
        weightedTreeEnumerator (bicliqueDigraph ε) (omegaWeights w ε) i := by
  classical
  have hL₁ :
      (Matrix.diagonal fun v : V ↦ weightedOutDeg D (vertexInducedWeight w) v).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ hd_ne v
  have h := weightedTreeEnumerator_schur_inr
    (digraphLaplacian_bipartiteBicliqueDigraph D w hε) hL₁
    (schurComplement_bipartiteBicliqueDigraph_inr D w hε hd_ne).symm i
  rwa [Matrix.det_diagonal] at h

/-- First biclique spanning-tree reduction formula over a field `K`: expresses
`weightedTreeEnumerator D (vertexInducedWeight w) u` as a weighted sum over bicliques
containing `u` on the right. -/
theorem thm3_1_part1_field [Fintype V] [DecidableEq V] [Fintype ι] [Field K]
    (D : Digraph V) (w : V → K) (ε : ι → Biclique D) (hε : IsBicliquePartition D ε)
    (hd_ne : ∀ u : V, weightedOutDeg D (vertexInducedWeight w) u ≠ 0)
    (hwQ_ne : ∀ i : ι, bicliqueWeight w (ε i) ≠ 0) (u : V) :
    weightedTreeEnumerator D (vertexInducedWeight w) u =
      (w u * (∏ v ∈ Finset.univ.erase u, weightedOutDeg D (vertexInducedWeight w) v) /
          ∏ i : ι, bicliqueWeight w (ε i)) *
        ∑ i ∈ Finset.univ.filter (fun i ↦ u ∈ (ε i).right),
          weightedTreeEnumerator (bicliqueDigraph ε) (omegaWeights w ε) i := by
  classical
  have : Nonempty (V ⊕ ι) := ⟨Sum.inl u⟩
  have hker := congrFun (vecMul_digraphLaplacian_weightedTreeEnumerator
    (bipartiteBicliqueDigraph D ε) (bipartiteBicliqueWeights w ε)) (Sum.inl u)
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply,
    digraphLaplacian_bipartiteBicliqueDigraph D w hε, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₁, Matrix.neg_apply] at hker
  have h1 : (∑ v : V, weightedTreeEnumerator (bipartiteBicliqueDigraph D ε)
        (bipartiteBicliqueWeights w ε) (Sum.inl v) *
        Matrix.diagonal (fun x ↦ weightedOutDeg D (vertexInducedWeight w) x) v u) =
      weightedOutDeg D (vertexInducedWeight w) u *
        ((∏ i : ι, bicliqueWeight w (ε i)) *
          weightedTreeEnumerator D (vertexInducedWeight w) u) := by
    rw [Finset.sum_eq_single u (fun v _ hvu ↦ by rw [Matrix.diagonal_apply_ne _ hvu, mul_zero])
      (fun hu ↦ absurd (Finset.mem_univ u) hu), Matrix.diagonal_apply_eq,
      weightedTreeEnumerator_bipartiteBicliqueDigraph_inl D w hε hwQ_ne u, mul_comm]
  have h2 : (∑ i : ι, weightedTreeEnumerator (bipartiteBicliqueDigraph D ε)
        (bipartiteBicliqueWeights w ε) (Sum.inr i) * -(bicliqueIncidenceS w ε i u)) =
      -(weightedOutDeg D (vertexInducedWeight w) u *
        (w u * (∏ v ∈ Finset.univ.erase u, weightedOutDeg D (vertexInducedWeight w) v) *
          ∑ i ∈ Finset.univ.filter (fun i ↦ u ∈ (ε i).right),
            weightedTreeEnumerator (bicliqueDigraph ε) (omegaWeights w ε) i)) := by
    have hp := (Finset.mul_prod_erase Finset.univ
      (fun v : V ↦ weightedOutDeg D (vertexInducedWeight w) v) (Finset.mem_univ u)).symm
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [weightedTreeEnumerator_bipartiteBicliqueDigraph_inr D w hε hd_ne i,
      bicliqueIncidenceS_apply, hp]
    by_cases hu : u ∈ (ε i).right
    · simp [hu]; ring
    · simp [hu]
  rw [h1, h2] at hker
  have heq := mul_left_cancel₀ (hd_ne u) (eq_of_add_neg_eq_zero hker)
  have hQ_ne : (∏ i : ι, bicliqueWeight w (ε i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hwQ_ne i
  rw [← mul_div_cancel_left₀ (weightedTreeEnumerator D (vertexInducedWeight w) u) hQ_ne,
    heq, mul_div_right_comm]

/-- Second biclique spanning-tree reduction formula over a field `K`: expresses
`weightedTreeEnumerator (bicliqueDigraph ε) (omegaWeights w ε) i` in terms of
`∑ u ∈ (ε i).left, weightedTreeEnumerator D (vertexInducedWeight w) u`. -/
theorem thm3_1_part2_field [Fintype V] [Fintype ι] [Field K]
    (D : Digraph V) (w : V → K) (ε : ι → Biclique D) (hε : IsBicliquePartition D ε)
    (hd_ne : ∀ u : V, weightedOutDeg D (vertexInducedWeight w) u ≠ 0)
    (hwQ_ne : ∀ i : ι, bicliqueWeight w (ε i) ≠ 0) (i : ι) :
    weightedTreeEnumerator (bicliqueDigraph ε) (omegaWeights w ε) i =
      ((∏ j : ι, bicliqueWeight w (ε j)) /
          ∏ u : V, weightedOutDeg D (vertexInducedWeight w) u) *
        ∑ u ∈ (ε i).left, weightedTreeEnumerator D (vertexInducedWeight w) u := by
  classical
  have : Nonempty (V ⊕ ι) := ⟨Sum.inr i⟩
  have hker := congrFun (vecMul_digraphLaplacian_weightedTreeEnumerator
    (bipartiteBicliqueDigraph D ε) (bipartiteBicliqueWeights w ε)) (Sum.inr i)
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply,
    digraphLaplacian_bipartiteBicliqueDigraph D w hε, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply] at hker
  have h1 : (∑ u : V, weightedTreeEnumerator (bipartiteBicliqueDigraph D ε)
        (bipartiteBicliqueWeights w ε) (Sum.inl u) * -(bicliqueIncidenceR w ε u i)) =
      -(bicliqueWeight w (ε i) * ((∏ j : ι, bicliqueWeight w (ε j)) *
        ∑ u ∈ (ε i).left, weightedTreeEnumerator D (vertexInducedWeight w) u)) := by
    have hsub : ∑ u ∈ (ε i).left, weightedTreeEnumerator D (vertexInducedWeight w) u =
        ∑ u : V, if u ∈ (ε i).left then
          weightedTreeEnumerator D (vertexInducedWeight w) u else 0 := by
      rw [← Finset.sum_filter, Finset.filter_univ_mem]
    rw [hsub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [weightedTreeEnumerator_bipartiteBicliqueDigraph_inl D w hε hwQ_ne u,
      bicliqueIncidenceR_apply]
    by_cases hu : u ∈ (ε i).left
    · simp [hu]; ring
    · simp [hu]
  have h2 : (∑ j : ι, weightedTreeEnumerator (bipartiteBicliqueDigraph D ε)
        (bipartiteBicliqueWeights w ε) (Sum.inr j) *
        Matrix.diagonal (fun k ↦ bicliqueWeight w (ε k)) j i) =
      bicliqueWeight w (ε i) *
        ((∏ u : V, weightedOutDeg D (vertexInducedWeight w) u) *
          weightedTreeEnumerator (bicliqueDigraph ε) (omegaWeights w ε) i) := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Matrix.diagonal_apply_ne _ hji, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq,
      weightedTreeEnumerator_bipartiteBicliqueDigraph_inr D w hε hd_ne i, mul_comm]
  rw [h1, h2, neg_add_eq_zero] at hker
  have heq := mul_left_cancel₀ (hwQ_ne i) hker.symm
  have hd_prod_ne : (∏ u : V, weightedOutDeg D (vertexInducedWeight w) u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ ↦ hd_ne u
  rw [← mul_div_cancel_left₀ (weightedTreeEnumerator (bicliqueDigraph ε) (omegaWeights w ε) i)
    hd_prod_ne, heq, mul_div_right_comm]

/-- Canonical formal-indeterminate vertex weight `u ↦ X_u` in
`FractionRing (MvPolynomial V ℤ)`. -/
noncomputable def indeterminateVertexWeight (V : Type*) (u : V) :
    FractionRing (MvPolynomial V ℤ) :=
  algebraMap (MvPolynomial V ℤ) (FractionRing (MvPolynomial V ℤ)) (MvPolynomial.X u)

/-- Definitional expansion of `indeterminateVertexWeight`. -/
theorem indeterminateVertexWeight_def (V : Type*) :
    indeterminateVertexWeight V = fun u ↦
      algebraMap (MvPolynomial V ℤ) (FractionRing (MvPolynomial V ℤ)) (MvPolynomial.X u) := by
  unfold indeterminateVertexWeight; rfl

@[simp, grind =] theorem indeterminateVertexWeight_apply (V : Type*) (u : V) :
    indeterminateVertexWeight V u =
      algebraMap (MvPolynomial V ℤ) (FractionRing (MvPolynomial V ℤ)) (MvPolynomial.X u) := by
  unfold indeterminateVertexWeight; rfl

private theorem algebraMap_mvPolynomial_ne_zero_of_aeval_one {σ : Type*} {p : MvPolynomial σ ℤ}
    (hp : MvPolynomial.aeval (R := ℤ) (fun _ : σ ↦ (1 : ℤ)) p ≠ 0) :
    algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ)) p ≠ 0 := fun h0 ↦
  hp <| by
    rw [IsFractionRing.injective (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ))
      (h0.trans (map_zero _).symm), map_zero]

/-- When `0 < D.outDegree u`, the vertex-induced weighted outdegree of `u` under formal
indeterminates `indeterminateVertexWeight V` is nonzero. -/
theorem weightedOutDeg_indeterminateVertexWeight_ne_zero [Fintype V] {D : Digraph V} {u : V}
    (hd : 0 < D.outDegree u) :
    weightedOutDeg D (vertexInducedWeight (indeterminateVertexWeight V)) u ≠ 0 := by
  classical
  have hpoly : weightedOutDeg D (vertexInducedWeight (indeterminateVertexWeight V)) u =
      algebraMap (MvPolynomial V ℤ) (FractionRing (MvPolynomial V ℤ))
        (weightedOutDeg D (vertexInducedWeight (MvPolynomial.X (R := ℤ))) u) := by
    rw [weightedOutDeg_def, weightedOutDeg_def, map_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases huv : D.Adj u v <;> simp [huv]
  rw [hpoly]
  refine algebraMap_mvPolynomial_ne_zero_of_aeval_one ?_
  have heval : MvPolynomial.aeval (R := ℤ) (fun _ : V ↦ (1 : ℤ))
      (weightedOutDeg D (vertexInducedWeight (MvPolynomial.X (R := ℤ))) u) =
      (D.outDegree u : ℤ) := by
    rw [weightedOutDeg_def, map_sum, ← weightedOutDeg_one (R := ℤ) D u, weightedOutDeg_def]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases huv : D.Adj u v <;> simp [huv]
  rw [heval]; exact Nat.cast_ne_zero.mpr hd.ne'

/-- For any biclique `Q : Biclique D`, `bicliqueWeight (indeterminateVertexWeight V) Q` is
nonzero because `Q.right` is nonempty. -/
theorem bicliqueWeight_indeterminateVertexWeight_ne_zero {D : Digraph V} (Q : Biclique D) :
    bicliqueWeight (indeterminateVertexWeight V) Q ≠ 0 := by
  rw [show bicliqueWeight (indeterminateVertexWeight V) Q =
      algebraMap (MvPolynomial V ℤ) (FractionRing (MvPolynomial V ℤ))
        (bicliqueWeight (MvPolynomial.X (R := ℤ)) Q) by simp [bicliqueWeight_def, map_sum]]
  refine algebraMap_mvPolynomial_ne_zero_of_aeval_one ?_
  simpa [bicliqueWeight_def] using Q.right_nonempty.ne_empty

/-- Formal-indeterminate first biclique spanning-tree reduction formula over
`FractionRing (MvPolynomial V ℤ)`, requiring only `IsBicliquePartition D ε` and positive
outdegrees. -/
theorem thm3_1_part1_indeterminates [Fintype V] [DecidableEq V] [Fintype ι]
    (D : Digraph V) (ε : ι → Biclique D) (hε : IsBicliquePartition D ε)
    (hd : ∀ u : V, 0 < D.outDegree u) (u : V) :
    let w := indeterminateVertexWeight V
    weightedTreeEnumerator D (vertexInducedWeight w) u =
      (w u * (∏ v ∈ Finset.univ.erase u, weightedOutDeg D (vertexInducedWeight w) v) /
          ∏ i : ι, bicliqueWeight w (ε i)) *
        ∑ i ∈ Finset.univ.filter (fun i ↦ u ∈ (ε i).right),
          weightedTreeEnumerator (bicliqueDigraph ε) (omegaWeights w ε) i :=
  thm3_1_part1_field D (indeterminateVertexWeight V) ε hε
    (fun v ↦ weightedOutDeg_indeterminateVertexWeight_ne_zero (hd v))
    (fun i ↦ bicliqueWeight_indeterminateVertexWeight_ne_zero (ε i)) u

/-- Formal-indeterminate second biclique spanning-tree reduction formula over
`FractionRing (MvPolynomial V ℤ)`, requiring only `IsBicliquePartition D ε` and positive
outdegrees. -/
theorem thm3_1_part2_indeterminates [Fintype V] [Fintype ι]
    (D : Digraph V) (ε : ι → Biclique D) (hε : IsBicliquePartition D ε)
    (hd : ∀ u : V, 0 < D.outDegree u) (i : ι) :
    let w := indeterminateVertexWeight V
    weightedTreeEnumerator (bicliqueDigraph ε) (omegaWeights w ε) i =
      ((∏ j : ι, bicliqueWeight w (ε j)) /
          ∏ u : V, weightedOutDeg D (vertexInducedWeight w) u) *
        ∑ u ∈ (ε i).left, weightedTreeEnumerator D (vertexInducedWeight w) u :=
  thm3_1_part2_field D (indeterminateVertexWeight V) ε hε
    (fun v ↦ weightedOutDeg_indeterminateVertexWeight_ne_zero (hd v))
    (fun j ↦ bicliqueWeight_indeterminateVertexWeight_ne_zero (ε j)) i

end BicliqueReduction

/-! ### 3. Unweighted Biclique Spanning Tree Reduction -/

section UnweightedBicliqueReduction

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- First unweighted biclique spanning-tree reduction formula: expresses
`(spanningTreeCount D u : ℝ)` in terms of `thetaWeights ε`. -/
theorem thm3_3_part1 [DecidableEq V] (D : Digraph V) (ε : ι → Biclique D)
    (hε : IsBicliquePartition D ε) (hd : ∀ u : V, 0 < D.outDegree u) (u : V) :
    (spanningTreeCount D u : ℝ) =
      ((∏ v ∈ Finset.univ.erase u, (D.outDegree v : ℝ)) / ∏ i : ι, ((ε i).right.card : ℝ)) *
        ∑ i ∈ Finset.univ.filter (fun i ↦ u ∈ (ε i).right),
          weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i := by
  have hvi : vertexInducedWeight (D := D) (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by ext; simp
  have hd_ne : ∀ v : V, weightedOutDeg D (vertexInducedWeight fun _ : V ↦ (1 : ℝ)) v ≠ 0 :=
    fun v ↦ by rw [hvi, weightedOutDeg_one]; exact Nat.cast_ne_zero.mpr (hd v).ne'
  have hwQ_ne : ∀ i : ι, bicliqueWeight (fun _ : V ↦ (1 : ℝ)) (ε i) ≠ 0 := fun i ↦ by
    simp [bicliqueWeight_def, (ε i).right_nonempty.ne_empty]
  have h := thm3_1_part1_field D (fun _ : V ↦ (1 : ℝ)) ε hε hd_ne hwQ_ne u
  rw [hvi, weightedTreeEnumerator_one, ← thetaWeights_eq_omegaWeights_one] at h
  simpa [weightedOutDeg_one, bicliqueWeight_def] using h

/-- Second unweighted biclique spanning-tree reduction formula: expresses
`weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i` in terms of
`∑ u ∈ (ε i).left, (spanningTreeCount D u : ℝ)`. -/
theorem thm3_3_part2 (D : Digraph V) (ε : ι → Biclique D) (hε : IsBicliquePartition D ε)
    (hd : ∀ u : V, 0 < D.outDegree u) (i : ι) :
    weightedTreeEnumerator (bicliqueDigraph ε) (thetaWeights ε) i =
      ((∏ j : ι, ((ε j).right.card : ℝ)) / ∏ u : V, (D.outDegree u : ℝ)) *
        ∑ u ∈ (ε i).left, (spanningTreeCount D u : ℝ) := by
  have hvi : vertexInducedWeight (D := D) (fun _ : V ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by ext; simp
  have hd_ne : ∀ v : V, weightedOutDeg D (vertexInducedWeight fun _ : V ↦ (1 : ℝ)) v ≠ 0 :=
    fun v ↦ by rw [hvi, weightedOutDeg_one]; exact Nat.cast_ne_zero.mpr (hd v).ne'
  have hwQ_ne : ∀ j : ι, bicliqueWeight (fun _ : V ↦ (1 : ℝ)) (ε j) ≠ 0 := fun j ↦ by
    simp [bicliqueWeight_def, (ε j).right_nonempty.ne_empty]
  have h := thm3_1_part2_field D (fun _ : V ↦ (1 : ℝ)) ε hε hd_ne hwQ_ne i
  rw [hvi, ← thetaWeights_eq_omegaWeights_one] at h
  simpa [weightedOutDeg_one, bicliqueWeight_def, weightedTreeEnumerator_one] using h

end UnweightedBicliqueReduction

/-! ### 4. Levine's Line Digraph Enumerator Identities and Knuth's Formulas -/

section LineDigraphIdentities

private theorem weightedTreeEnumerator_eq_zero_of_outDegree_eq_zero {V R : Type*}
    [Fintype V] [CommRing R] (D : Digraph V) (w : DigraphArc D → R) {u v : V}
    (hvu : v ≠ u) (hv : D.outDegree v = 0) :
    weightedTreeEnumerator D w u = 0 := by
  classical
  rw [weightedTreeEnumerator_def, DirectedMultigraph.arborescenceWeightSum_def]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  obtain ⟨_, hex, _⟩ :=
    (DirectedMultigraph.isInArborescence_def _ _ _).mp (Finset.mem_filter.mp hT).2
  obtain ⟨e, ⟨_, hsrc⟩, _⟩ := hex v hvu
  rw [toDirectedMultigraph_src] at hsrc
  have := Digraph.outDegree_pos_iff.mpr ⟨e.head, hsrc ▸ e.adj⟩
  omega

private theorem sum_weightedTreeEnumerator_eq_zero_of_two_sinks {V R : Type*}
    [Fintype V] [CommRing R] (D : Digraph V) (w : DigraphArc D → R) {x y : V}
    (hxy : x ≠ y) (hx : D.outDegree x = 0) (hy : D.outDegree y = 0) :
    ∑ z : V, weightedTreeEnumerator D w z = 0 :=
  Finset.sum_eq_zero fun z _ ↦ by
    by_cases hzx : z = x
    · subst hzx; exact weightedTreeEnumerator_eq_zero_of_outDegree_eq_zero D w hxy.symm hy
    · exact weightedTreeEnumerator_eq_zero_of_outDegree_eq_zero D w (Ne.symm hzx) hx

private theorem card_filter_head_eq_inDegree {V : Type*} [Fintype V]
    (D : Digraph V) (v : V) [DecidablePred fun e : DigraphArc D ↦ e.head = v] :
    (Finset.univ.filter fun e : DigraphArc D ↦ e.head = v).card = D.inDegree v := by
  classical
  rw [Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.tail)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2 ▸ e.adj⟩)
    (fun e₁ he₁ e₂ he₂ ht ↦ by
      ext
      · exact ht
      · exact (Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
    (fun u hu ↦ ⟨⟨u, v, (Finset.mem_filter.mp hu).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)

private theorem prod_arc_head_eq_prod_pow_inDegree {V M : Type*} [Fintype V] [CommMonoid M]
    (D : Digraph V) (f : V → M) :
    (∏ e : DigraphArc D, f e.head) = ∏ v : V, f v ^ D.inDegree v := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := DigraphArc.head) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [show (∏ e ∈ Finset.univ.filter (fun e : DigraphArc D ↦ e.head = v), f e.head) =
      ∏ _e ∈ Finset.univ.filter (fun e : DigraphArc D ↦ e.head = v), f v from
    Finset.prod_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2],
    Finset.prod_const, card_filter_head_eq_inDegree]

private theorem prod_weightedOutDeg_lineDigraph {V R : Type*} [Fintype V] [CommRing R]
    (D : Digraph V) (hin : ∀ u : V, 0 < D.inDegree u) (w : DigraphArc D → R) :
    (∏ f : DigraphArc D, weightedOutDeg (lineDigraph D) (vertexInducedWeight w) f) =
      (∏ v : V, weightedOutDeg D w v) * ∏ v : V, weightedOutDeg D w v ^ (D.inDegree v - 1) := by
  simp_rw [weightedOutDeg_lineDigraph_vertexInduced]
  rw [prod_arc_head_eq_prod_pow_inDegree, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  conv_lhs => rw [show D.inDegree v = 1 + (D.inDegree v - 1) by have := hin v; omega]
  rw [pow_add, pow_one]

private theorem lineDigraph_weightedTreeEnumerator_field_pos {V K : Type*} [Fintype V] [Field K]
    (D : Digraph V) (hd_out : ∀ u : V, 0 < D.outDegree u) (hin : ∀ u : V, 0 < D.inDegree u)
    (w : DigraphArc D → K) (hw_ne : ∀ u : V, weightedOutDeg D w u ≠ 0) (e : DigraphArc D) :
    weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight w) e =
      w e * (weightedOutDeg D w e.head)⁻¹ * weightedTreeEnumerator D w e.tail *
        ∏ v : V, weightedOutDeg D w v ^ (D.inDegree v - 1) := by
  classical
  have hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u := fun u ↦ Nat.mul_pos (hd_out u) (hin u)
  have hdL_ne : ∀ f : DigraphArc D,
      weightedOutDeg (lineDigraph D) (vertexInducedWeight w) f ≠ 0 := fun f ↦ by
    rw [weightedOutDeg_lineDigraph_vertexInduced]; exact hw_ne f.head
  have hwQ_ne : ∀ i : {u : V // 0 < D.outDegree u ∧ 0 < D.inDegree u},
      bicliqueWeight w (lineBicliquePartition D i) ≠ 0 := fun i ↦ by simp [hw_ne i.1]
  have h1 := thm3_1_part1_field (lineDigraph D) w (lineBicliquePartition D)
    (isBicliquePartition_lineBicliquePartition D) hdL_ne hwQ_ne e
  have hprod_Q : (∏ i, bicliqueWeight w (lineBicliquePartition D i)) =
      ∏ v : V, weightedOutDeg D w v :=
    Fintype.prod_equiv (lineBicliqueDigraphIso D hd).toEquiv _ _ fun _ ↦ by simp
  have hprod_erase : (∏ f ∈ Finset.univ.erase e,
        weightedOutDeg (lineDigraph D) (vertexInducedWeight w) f) =
      (weightedOutDeg D w e.head)⁻¹ *
        ((∏ v : V, weightedOutDeg D w v) *
          ∏ v : V, weightedOutDeg D w v ^ (D.inDegree v - 1)) := by
    have hmul := Finset.mul_prod_erase Finset.univ
      (fun f : DigraphArc D ↦ weightedOutDeg (lineDigraph D) (vertexInducedWeight w) f)
      (Finset.mem_univ e)
    rw [weightedOutDeg_lineDigraph_vertexInduced, prod_weightedOutDeg_lineDigraph D hin w] at hmul
    exact (eq_inv_mul_iff_mul_eq₀ (hw_ne e.head)).mpr hmul
  let i₀ := (lineBicliqueDigraphIso D hd).symm e.tail
  have hi₀ : i₀.1 = e.tail := lineBicliqueDigraphIso_symm_apply D hd e.tail
  have hfilt : Finset.univ.filter (fun i ↦ e ∈ (lineBicliquePartition D i).right) = {i₀} := by
    ext i; simpa using ⟨fun hi ↦ Subtype.ext (hi.symm.trans hi₀.symm),
      fun hi ↦ by subst hi; exact hi₀.symm⟩
  have hsum : (∑ i ∈ Finset.univ.filter (fun i ↦ e ∈ (lineBicliquePartition D i).right),
        weightedTreeEnumerator (bicliqueDigraph (lineBicliquePartition D))
          (omegaWeights w (lineBicliquePartition D)) i) = weightedTreeEnumerator D w e.tail := by
    rw [hfilt, Finset.sum_singleton,
      weightedTreeEnumerator_omegaWeights_lineBicliquePartition D hd w hw_ne i₀, hi₀]
  have hprod_ne : (∏ v : V, weightedOutDeg D w v) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ hw_ne v
  rw [hprod_erase, hprod_Q, hsum] at h1; rw [h1]; field_simp [hprod_ne]

private theorem weightedOutDeg_map {V R S : Type*} [Fintype V] [CommRing R] [CommRing S]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) (φ : R →+* S) :
    φ (weightedOutDeg D w u) = weightedOutDeg D (φ ∘ w) u := by
  classical
  rw [weightedOutDeg_def, weightedOutDeg_def, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by by_cases huv : D.Adj u v <;> simp [huv]

private theorem vertexInducedWeight_comp {V α β : Type*} {D : Digraph V}
    (f : α → β) (w : V → α) :
    f ∘ vertexInducedWeight (D := D) w = vertexInducedWeight (D := D) (f ∘ w) := by ext; simp

private theorem weightedOutDeg_arcX_ne_zero {V : Type*} [Fintype V]
    {D : Digraph V} {u : V} (hd : 0 < D.outDegree u) :
    weightedOutDeg D
      ((algebraMap (MvPolynomial (DigraphArc D) ℤ)
        (FractionRing (MvPolynomial (DigraphArc D) ℤ))) ∘ MvPolynomial.X) u ≠ 0 := by
  rw [← weightedOutDeg_map]
  refine algebraMap_mvPolynomial_ne_zero_of_aeval_one ?_
  have heval := weightedOutDeg_map D (MvPolynomial.X (R := ℤ)) u
    (MvPolynomial.aeval (R := ℤ) (fun _ : DigraphArc D ↦ (1 : ℤ))).toRingHom
  have h1 : ((MvPolynomial.aeval (R := ℤ) (fun _ : DigraphArc D ↦ (1 : ℤ))).toRingHom ∘
      MvPolynomial.X) = fun _ : DigraphArc D ↦ (1 : ℤ) := by ext; simp
  rw [h1, weightedOutDeg_one] at heval
  exact fun h0 ↦ (Nat.cast_ne_zero.mpr hd.ne') (heval.symm.trans h0)

/-- Levine's individual-arc spanning-tree enumerator identity for `lineDigraph D` over any
commutative ring `R`: when every vertex has positive indegree and `2 ≤ D.inDegree e.head`,
`weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight w) e` factors into `w e`,
`weightedTreeEnumerator D w e.tail`, and powers of vertex weighted outdegrees. -/
theorem levine_lineDigraph_weightedTreeEnumerator {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (D : Digraph V) (w : DigraphArc D → R)
    (hin : ∀ u : V, 0 < D.inDegree u) (e : DigraphArc D) (he : 2 ≤ D.inDegree e.head) :
    weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight w) e =
      w e * weightedTreeEnumerator D w e.tail *
        weightedOutDeg D w e.head ^ (D.inDegree e.head - 2) *
        ∏ v ∈ Finset.univ.erase e.head, weightedOutDeg D w v ^ (D.inDegree v - 1) := by
  classical
  by_cases hd_all : ∀ u : V, 0 < D.outDegree u
  · let P := MvPolynomial (DigraphArc D) ℤ
    let K := FractionRing P
    let wX : DigraphArc D → P := MvPolynomial.X
    let wK : DigraphArc D → K := algebraMap P K ∘ wX
    have hwK_ne : ∀ u : V, weightedOutDeg D wK u ≠ 0 :=
      fun u ↦ weightedOutDeg_arcX_ne_zero (hd_all u)
    have hK := lineDigraph_weightedTreeEnumerator_field_pos D hd_all hin wK hwK_ne e
    have hsplit_prod : (∏ v : V, weightedOutDeg D wK v ^ (D.inDegree v - 1)) =
        weightedOutDeg D wK e.head * weightedOutDeg D wK e.head ^ (D.inDegree e.head - 2) *
          ∏ v ∈ Finset.univ.erase e.head, weightedOutDeg D wK v ^ (D.inDegree v - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun v : V ↦ weightedOutDeg D wK v ^ (D.inDegree v - 1)) (Finset.mem_univ e.head)]
      congr 1
      conv_lhs => rw [show D.inDegree e.head - 1 = 1 + (D.inDegree e.head - 2) by omega]
      rw [pow_add, pow_one]
    have hK' : weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight wK) e =
        wK e * weightedTreeEnumerator D wK e.tail *
          weightedOutDeg D wK e.head ^ (D.inDegree e.head - 2) *
          ∏ v ∈ Finset.univ.erase e.head, weightedOutDeg D wK v ^ (D.inDegree v - 1) := by
      rw [hK, hsplit_prod]; have hd_head := hwK_ne e.head; field_simp [hd_head]
    have hP : weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight wX) e =
        wX e * weightedTreeEnumerator D wX e.tail *
          weightedOutDeg D wX e.head ^ (D.inDegree e.head - 2) *
          ∏ v ∈ Finset.univ.erase e.head, weightedOutDeg D wX v ^ (D.inDegree v - 1) := by
      apply IsFractionRing.injective P K
      dsimp only [wK, Function.comp_apply] at hK'
      simpa only [map_mul, map_pow, map_prod, weightedTreeEnumerator_map, weightedOutDeg_map,
        vertexInducedWeight_comp] using hK'
    let ψ : P →+* R := (MvPolynomial.aeval w).toRingHom
    have hψw : ψ ∘ wX = w := by ext f; exact MvPolynomial.aeval_X w f
    simpa only [map_mul, map_pow, map_prod, weightedTreeEnumerator_map, weightedOutDeg_map,
      vertexInducedWeight_comp, hψw,
      show ψ (wX e) = w e from MvPolynomial.aeval_X w e] using congrArg ψ hP
  · push Not at hd_all
    obtain ⟨u₀, hu₀⟩ := hd_all
    have hu₀_zero : D.outDegree u₀ = 0 := Nat.le_zero.mp hu₀
    have htail_pos : 0 < D.outDegree e.tail := Digraph.outDegree_pos_iff.mpr ⟨e.head, e.adj⟩
    have hrhs : weightedTreeEnumerator D w e.tail = 0 :=
      weightedTreeEnumerator_eq_zero_of_outDegree_eq_zero D w
        (fun hc ↦ by rw [hc] at hu₀_zero; omega) hu₀_zero
    have hlhs : weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight w) e = 0 := by
      obtain ⟨w₀, hw₀⟩ := Digraph.inDegree_pos_iff.mp (hin u₀)
      let f₀ : DigraphArc D := ⟨w₀, u₀, hw₀⟩
      by_cases hf₀ : f₀ = e
      · have hhead : e.head = u₀ := by rw [← hf₀]
        have hmem : e ∈ Finset.univ.filter (fun f : DigraphArc D ↦ f.head = u₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhead⟩
        have herase :
            0 < ((Finset.univ.filter fun f : DigraphArc D ↦ f.head = u₀).erase e).card := by
          have := Finset.card_erase_of_mem hmem
          have : 2 ≤ (Finset.univ.filter fun f : DigraphArc D ↦ f.head = u₀).card := by
            rw [card_filter_head_eq_inDegree, ← hhead]; exact he
          omega
        obtain ⟨f₁, hf₁⟩ := Finset.card_pos.mp herase
        rw [Finset.mem_erase, Finset.mem_filter] at hf₁
        exact weightedTreeEnumerator_eq_zero_of_outDegree_eq_zero (lineDigraph D)
          (vertexInducedWeight w) hf₁.1 (by rw [outDegree_lineDigraph, hf₁.2.2, hu₀_zero])
      · exact weightedTreeEnumerator_eq_zero_of_outDegree_eq_zero (lineDigraph D)
          (vertexInducedWeight w) hf₀
          (by rw [outDegree_lineDigraph, show f₀.head = u₀ from rfl, hu₀_zero])
    rw [hlhs, hrhs]; ring

private theorem levine_unique_sink_inDegree_one_field {V K : Type*} [Fintype V] [Field K]
    (D : Digraph V) (hin : ∀ u : V, 0 < D.inDegree u) (u₀ : V) (hu₀_out : D.outDegree u₀ = 0)
    (hu₀_in : D.inDegree u₀ = 1)
    (w : DigraphArc D → K) (hw_other : ∀ v : V, v ≠ u₀ → weightedOutDeg D w v ≠ 0) :
    ∑ e : DigraphArc D, weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight w) e =
      (∏ v : V, weightedOutDeg D w v ^ (D.inDegree v - 1)) *
        ∑ v : V, weightedTreeEnumerator D w v := by
  classical
  have hcard1 : (Finset.univ.filter fun e : DigraphArc D ↦ e.head = u₀).card = 1 := by
    rw [card_filter_head_eq_inDegree, hu₀_in]
  obtain ⟨e₀, he₀_set⟩ := Finset.card_eq_one.mp hcard1
  have he₀_iff : ∀ e : DigraphArc D, e.head = u₀ ↔ e = e₀ :=
    fun e ↦ by simpa using Finset.ext_iff.mp he₀_set e
  have he₀_head : e₀.head = u₀ := (he₀_iff e₀).mpr rfl
  have hlhs_sum : (∑ e : DigraphArc D,
        weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight w) e) =
      weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight w) e₀ :=
    Finset.sum_eq_single e₀ (fun e _ hne ↦
      weightedTreeEnumerator_eq_zero_of_outDegree_eq_zero (lineDigraph D)
        (vertexInducedWeight w) hne.symm (by rw [outDegree_lineDigraph, he₀_head, hu₀_out]))
      (fun h ↦ absurd (Finset.mem_univ e₀) h)
  have hrhs_sum : (∑ v : V, weightedTreeEnumerator D w v) = weightedTreeEnumerator D w u₀ :=
    Finset.sum_eq_single u₀ (fun v _ hne ↦
      weightedTreeEnumerator_eq_zero_of_outDegree_eq_zero D w hne.symm hu₀_out)
      (fun h ↦ absurd (Finset.mem_univ u₀) h)
  let E' := {e : DigraphArc D // e ≠ e₀}
  let V' := {v : V // v ≠ u₀}
  have head_ne : ∀ e : E', e.1.head ≠ u₀ := fun e h ↦ e.2 ((he₀_iff e.1).mp h)
  let dV : V' → K := fun v ↦ weightedOutDeg D w v.1
  let dE : E' → K := fun e ↦ weightedOutDeg D w e.1.head
  let A : Matrix E' V' K := Matrix.of fun e v ↦ if e.1.head = v.1 then 1 else 0
  let B : Matrix V' E' K := Matrix.of fun v f ↦ if f.1.tail = v.1 then w f.1 else 0
  have hAB : A * B =
      (edgeWeightMatrix (lineDigraph D) (vertexInducedWeight w)).submatrix
        Subtype.val Subtype.val := by
    ext e f
    rw [Matrix.mul_apply, Matrix.submatrix_apply,
      Finset.sum_eq_single (⟨e.1.head, head_ne e⟩ : V')
        (fun v _ hv ↦ by simp [A, show e.1.head ≠ v.1 from fun hc ↦ hv (Subtype.ext hc.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [A, B, Matrix.of_apply, ↓reduceIte, one_mul]
    by_cases hadj : (lineDigraph D).Adj e.1 f.1
    · rw [edgeWeightMatrix_apply_adj _ _ hadj]; simp [((lineDigraph_adj D e.1 f.1).mp hadj).symm]
    · rw [edgeWeightMatrix_apply_not_adj _ _ hadj]
      simp [show f.1.tail ≠ e.1.head from fun hc ↦ hadj ((lineDigraph_adj D e.1 f.1).mpr hc.symm)]
  have hBA : B * A = (edgeWeightMatrix D w).submatrix Subtype.val Subtype.val := by
    ext u v; rw [Matrix.mul_apply, Matrix.submatrix_apply]
    by_cases hadj : D.Adj u.1 v.1
    · let f₀ : E' := ⟨⟨u.1, v.1, hadj⟩,
        fun hc ↦ v.2 ((congrArg DigraphArc.head hc).trans he₀_head)⟩
      rw [Finset.sum_eq_single f₀ (fun f _ hf ↦ by
        by_cases ht : f.1.tail = u.1
        · have hh : f.1.head ≠ v.1 := fun hc ↦ hf (Subtype.ext (by ext <;> assumption))
          simp [A, B, ht, hh]
        · simp [A, B, ht]) (fun h ↦ absurd (Finset.mem_univ f₀) h),
        edgeWeightMatrix_apply_adj D w hadj]
      simp [A, B, f₀]
    · rw [Finset.sum_eq_zero fun f _ ↦ by
        by_cases ht : f.1.tail = u.1
        · simp [A, B, ht, show f.1.head ≠ v.1 from fun hc ↦ hadj (ht ▸ hc ▸ f.1.adj)]
        · simp [A, B, ht], edgeWeightMatrix_apply_not_adj D w hadj]
  have hLE : (digraphLaplacian (lineDigraph D) (vertexInducedWeight w)).submatrix
      Subtype.val Subtype.val = Matrix.diagonal dE - A * B := by
    rw [hAB]; ext e f
    by_cases hef : e = f
    · subst hef; simp [digraphLaplacian_apply_same, dE]
    · simp [digraphLaplacian_apply_of_ne _ _ (fun hc ↦ hef (Subtype.ext hc)),
        Matrix.diagonal_apply_ne _ hef]
  have hLV : (digraphLaplacian D w).submatrix Subtype.val Subtype.val =
      Matrix.diagonal dV - B * A := by
    rw [hBA]; ext u v
    by_cases huv : u = v
    · subst huv; simp [digraphLaplacian_apply_same, dV]
    · simp [digraphLaplacian_apply_of_ne _ _ (fun hc ↦ huv (Subtype.ext hc)),
        Matrix.diagonal_apply_ne _ huv]
  have hA'_comm : Matrix.diagonal (fun e ↦ (dE e)⁻¹) * A =
      A * Matrix.diagonal (fun v ↦ (dV v)⁻¹) := by
    ext e v; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hev : e.1.head = v.1 <;> simp [A, dE, dV, hev]
  let A' : Matrix E' V' K := Matrix.diagonal (fun e ↦ (dE e)⁻¹) * A
  have hfacE : Matrix.diagonal dE - A * B = Matrix.diagonal dE * (1 - A' * B) := by
    have hdiag : Matrix.diagonal dE * Matrix.diagonal (fun e ↦ (dE e)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun e ↦ mul_inv_cancel₀ (hw_other _ (head_ne e)))
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hdiag,
      Matrix.one_mul]
  have hfacV : Matrix.diagonal dV - B * A = (1 - B * A') * Matrix.diagonal dV := by
    have hdiag : Matrix.diagonal (fun v ↦ (dV v)⁻¹) * Matrix.diagonal dV = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun v ↦ inv_mul_cancel₀ (hw_other v.1 v.2))
    dsimp only [A']
    rw [hA'_comm, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, hdiag,
      Matrix.mul_one]
  have hprodE : (∏ e : E', dE e) =
      (∏ v : V', dV v) * ∏ v : V', dV v ^ (D.inDegree v.1 - 1) := by
    let headV' : E' → V' := fun e ↦ ⟨e.1.head, head_ne e⟩
    rw [← Finset.prod_fiberwise_of_maps_to (g := headV') (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hconst : (∏ e ∈ Finset.univ.filter (fun e : E' ↦ headV' e = v), dE e) =
        ∏ _e ∈ Finset.univ.filter (fun e : E' ↦ headV' e = v), dV v :=
      Finset.prod_congr rfl fun e he ↦
        congrArg (weightedOutDeg D w) (congrArg Subtype.val (Finset.mem_filter.mp he).2)
    have hcard_v : (Finset.univ.filter (fun e : E' ↦ headV' e = v)).card = D.inDegree v.1 := by
      rw [← card_filter_head_eq_inDegree D v.1]
      refine Finset.card_bij (fun e _ ↦ e.1)
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          congrArg Subtype.val (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun f hf ↦ by
          have hfv : f.head = v.1 := (Finset.mem_filter.mp hf).2
          exact ⟨⟨f, fun hc ↦ v.2 (hfv.symm.trans (hc ▸ he₀_head))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hfv⟩, rfl⟩)
    rw [hconst, Finset.prod_const, hcard_v]
    conv_lhs => rw [show D.inDegree v.1 = 1 + (D.inDegree v.1 - 1) by have := hin v.1; omega]
    rw [pow_add, pow_one]
  have hprod_all_V : (∏ v : V, weightedOutDeg D w v ^ (D.inDegree v - 1)) =
      ∏ v : V', dV v ^ (D.inDegree v.1 - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun v : V ↦ weightedOutDeg D w v ^ (D.inDegree v - 1)) (Finset.mem_univ u₀),
      hu₀_in, Nat.sub_self, pow_zero, one_mul]
    exact Finset.prod_subtype (Finset.univ.erase u₀) (fun v ↦ Finset.mem_erase.trans
      (and_iff_left (Finset.mem_univ v))) fun v ↦ weightedOutDeg D w v ^ (D.inDegree v - 1)
  rw [hlhs_sum, hrhs_sum, ← det_submatrix_digraphLaplacian_same,
    ← det_submatrix_digraphLaplacian_same, hLE, hLV, hfacE, hfacV, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_one_sub_mul_comm A' B,
    hprodE, hprod_all_V]
  ring

/-- Levine's summed spanning-tree enumerator identity for `lineDigraph D` over any commutative
ring `R`: when every vertex of `D` has positive indegree, summing
`weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight w) e` over all arcs `e` equals
`(∏ v : V, weightedOutDeg D w v ^ (D.inDegree v - 1)) * ∑ v : V, weightedTreeEnumerator D w v`. -/
theorem levine_sum_lineDigraph_weightedTreeEnumerator {V R : Type*} [Fintype V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) (hin : ∀ u : V, 0 < D.inDegree u) :
    ∑ e : DigraphArc D, weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight w) e =
      (∏ v : V, weightedOutDeg D w v ^ (D.inDegree v - 1)) *
        ∑ v : V, weightedTreeEnumerator D w v := by
  classical
  let P := MvPolynomial (DigraphArc D) ℤ
  let K := FractionRing P
  let wX : DigraphArc D → P := MvPolynomial.X
  let wK : DigraphArc D → K := algebraMap P K ∘ wX
  have hK : ∑ e : DigraphArc D,
        weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight wK) e =
      (∏ v : V, weightedOutDeg D wK v ^ (D.inDegree v - 1)) *
        ∑ v : V, weightedTreeEnumerator D wK v := by
    by_cases hd_all : ∀ u : V, 0 < D.outDegree u
    · have hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u :=
        fun u ↦ Nat.mul_pos (hd_all u) (hin u)
      have hwK_ne : ∀ u : V, weightedOutDeg D wK u ≠ 0 :=
        fun u ↦ weightedOutDeg_arcX_ne_zero (hd_all u)
      have hdL_ne : ∀ f : DigraphArc D,
          weightedOutDeg (lineDigraph D) (vertexInducedWeight wK) f ≠ 0 := fun f ↦ by
        rw [weightedOutDeg_lineDigraph_vertexInduced]; exact hwK_ne f.head
      have hwQ_ne : ∀ i : {u : V // 0 < D.outDegree u ∧ 0 < D.inDegree u},
          bicliqueWeight wK (lineBicliquePartition D i) ≠ 0 := fun i ↦ by simp [hwK_ne i.1]
      have hprod_Q : (∏ j, bicliqueWeight wK (lineBicliquePartition D j)) =
          ∏ v : V, weightedOutDeg D wK v :=
        Fintype.prod_equiv (lineBicliqueDigraphIso D hd).toEquiv _ _ fun _ ↦ by simp
      have hprod_ne : (∏ v : V, weightedOutDeg D wK v) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ ↦ hwK_ne v
      have hprod_pow_ne : (∏ v : V, weightedOutDeg D wK v ^ (D.inDegree v - 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (hwK_ne v)
      have hpart : ∀ v : V,
          (∑ e ∈ Finset.univ.filter (fun e : DigraphArc D ↦ e.head = v),
            weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight wK) e) =
          (∏ u : V, weightedOutDeg D wK u ^ (D.inDegree u - 1)) *
            weightedTreeEnumerator D wK v := fun v ↦ by
        let i := (lineBicliqueDigraphIso D hd).symm v
        have hp2 := thm3_1_part2_field (lineDigraph D) wK (lineBicliquePartition D)
          (isBicliquePartition_lineBicliquePartition D) hdL_ne hwQ_ne i
        rw [weightedTreeEnumerator_omegaWeights_lineBicliquePartition D hd wK hwK_ne i,
          lineBicliqueDigraphIso_symm_apply D hd v, hprod_Q,
          prod_weightedOutDeg_lineDigraph D hin wK,
          show (lineBicliquePartition D i).left =
            Finset.univ.filter (fun e : DigraphArc D ↦ e.head = v) by ext e; simp [i]] at hp2
        have hdiv : (∏ u : V, weightedOutDeg D wK u) /
            ((∏ u : V, weightedOutDeg D wK u) *
              ∏ u : V, weightedOutDeg D wK u ^ (D.inDegree u - 1)) =
            (∏ u : V, weightedOutDeg D wK u ^ (D.inDegree u - 1))⁻¹ := by
          field_simp [hprod_ne, hprod_pow_ne]
        rw [hdiv] at hp2
        exact ((eq_inv_mul_iff_mul_eq₀ hprod_pow_ne).mp hp2).symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := DigraphArc.head) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      simp_rw [hpart, ← Finset.mul_sum]
    · push Not at hd_all
      obtain ⟨u₀, hu₀⟩ := hd_all
      have hu₀_zero : D.outDegree u₀ = 0 := Nat.le_zero.mp hu₀
      by_cases hex2 : ∃ u₁ : V, u₁ ≠ u₀ ∧ D.outDegree u₁ = 0
      · obtain ⟨u₁, hu₁_ne, hu₁_zero⟩ := hex2
        obtain ⟨x₀, hx₀⟩ := Digraph.inDegree_pos_iff.mp (hin u₀)
        obtain ⟨x₁, hx₁⟩ := Digraph.inDegree_pos_iff.mp (hin u₁)
        let e₀ : DigraphArc D := ⟨x₀, u₀, hx₀⟩
        let e₁ : DigraphArc D := ⟨x₁, u₁, hx₁⟩
        rw [sum_weightedTreeEnumerator_eq_zero_of_two_sinks (lineDigraph D)
            (vertexInducedWeight wK) (x := e₁) (y := e₀)
            (fun hc ↦ hu₁_ne (congrArg DigraphArc.head hc))
            (by rw [outDegree_lineDigraph]; exact hu₁_zero)
            (by rw [outDegree_lineDigraph]; exact hu₀_zero),
          sum_weightedTreeEnumerator_eq_zero_of_two_sinks D wK hu₁_ne hu₁_zero hu₀_zero, mul_zero]
      · push Not at hex2
        by_cases hin2 : 2 ≤ D.inDegree u₀
        · have hcard2 : 1 < (Finset.univ.filter fun e : DigraphArc D ↦ e.head = u₀).card := by
            rw [card_filter_head_eq_inDegree]; omega
          obtain ⟨e₀, e₁, he₀, he₁, he_ne⟩ := Finset.one_lt_card_iff.mp hcard2
          rw [Finset.mem_filter] at he₀ he₁
          have hd_u₀_zero : weightedOutDeg D wK u₀ = 0 := by
            rw [weightedOutDeg_def]
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            by_cases huv : D.Adj u₀ v
            · have := Digraph.outDegree_pos_iff.mpr ⟨v, huv⟩; omega
            · simp [huv]
          rw [sum_weightedTreeEnumerator_eq_zero_of_two_sinks (lineDigraph D)
              (vertexInducedWeight wK) he_ne
              (by rw [outDegree_lineDigraph, he₀.2, hu₀_zero])
              (by rw [outDegree_lineDigraph, he₁.2, hu₀_zero]),
            Finset.prod_eq_zero (Finset.mem_univ u₀)
              (by rw [hd_u₀_zero]; exact zero_pow (by omega)), zero_mul]
        · exact levine_unique_sink_inDegree_one_field D hin u₀ hu₀_zero
            (by have := hin u₀; omega) wK
            fun v hv ↦ weightedOutDeg_arcX_ne_zero (Nat.pos_of_ne_zero (hex2 v hv))
  have hP : ∑ e : DigraphArc D,
        weightedTreeEnumerator (lineDigraph D) (vertexInducedWeight wX) e =
      (∏ v : V, weightedOutDeg D wX v ^ (D.inDegree v - 1)) *
        ∑ v : V, weightedTreeEnumerator D wX v := by
    apply IsFractionRing.injective P K
    simpa only [map_sum, map_mul, map_prod, map_pow, weightedTreeEnumerator_map,
      weightedOutDeg_map, vertexInducedWeight_comp] using hK
  let ψ : P →+* R := (MvPolynomial.aeval w).toRingHom
  have hψw : ψ ∘ wX = w := by ext f; exact MvPolynomial.aeval_X w f
  simpa only [map_sum, map_mul, map_prod, map_pow, weightedTreeEnumerator_map, weightedOutDeg_map,
    vertexInducedWeight_comp, hψw] using congrArg ψ hP

/-- Tail-rooted product form of Knuth's line-digraph spanning-tree formula: when
`0 < D.outDegree u * D.inDegree u` for every `u`, `(spanningTreeCount (lineDigraph D) e : ℝ)`
equals `(D.outDegree e.head : ℝ)⁻¹ * (spanningTreeCount D e.tail : ℝ)` times
`∏ v : V, (D.outDegree v : ℝ) ^ (D.inDegree v - 1)`. -/
theorem knuth_lineDigraph_spanningTreeCount_tail {V : Type*} [Fintype V]
    (D : Digraph V) (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u) (e : DigraphArc D) :
    (spanningTreeCount (lineDigraph D) e : ℝ) =
      (D.outDegree e.head : ℝ)⁻¹ * (spanningTreeCount D e.tail : ℝ) *
        ∏ v : V, (D.outDegree v : ℝ) ^ (D.inDegree v - 1) := by
  have hd_out : ∀ u : V, 0 < D.outDegree u := fun u ↦ Nat.pos_of_mul_pos_right (hd u)
  have hin : ∀ u : V, 0 < D.inDegree u := fun u ↦ Nat.pos_of_mul_pos_left (hd u)
  have hw_ne : ∀ u : V, weightedOutDeg D (fun _ ↦ (1 : ℝ)) u ≠ 0 := fun u ↦ by
    rw [weightedOutDeg_one]; exact Nat.cast_ne_zero.mpr (hd_out u).ne'
  have h := lineDigraph_weightedTreeEnumerator_field_pos D hd_out hin (fun _ ↦ (1 : ℝ)) hw_ne e
  have hvi : vertexInducedWeight (D := lineDigraph D) (fun _ : DigraphArc D ↦ (1 : ℝ)) =
      fun _ ↦ (1 : ℝ) := by ext; simp
  rw [hvi, weightedTreeEnumerator_one, weightedTreeEnumerator_one] at h
  simpa [weightedOutDeg_one] using h

/-- Knuth's general formula for the number of `e`-rooted oriented spanning trees of
`lineDigraph D` when `0 < D.outDegree u * D.inDegree u` at every vertex `u`, summing over
incoming arcs `f : DigraphArc D` at `e.head` with `f.tail ≠ e.tail`. -/
theorem knuth_lineDigraph_spanningTreeCount {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u) (e : DigraphArc D) :
    (spanningTreeCount (lineDigraph D) e : ℝ) =
      ((spanningTreeCount D e.head : ℝ) -
          (D.outDegree e.head : ℝ)⁻¹ *
            ∑ f ∈ Finset.univ.filter (fun f : DigraphArc D ↦ f.head = e.head ∧ f.tail ≠ e.tail),
              (spanningTreeCount D f.tail : ℝ)) *
        ∏ v : V, (D.outDegree v : ℝ) ^ (D.inDegree v - 1) := by
  classical
  have : Nonempty V := ⟨e.head⟩
  have hker := congrFun
    (vecMul_digraphLaplacian_weightedTreeEnumerator D (fun _ ↦ (1 : ℝ))) e.head
  simp only [Matrix.vecMul, dotProduct, weightedTreeEnumerator_one, Pi.zero_apply] at hker
  have hterm : ∀ k : V,
      (spanningTreeCount D k : ℝ) * digraphLaplacian D (fun _ ↦ (1 : ℝ)) k e.head =
        (if k = e.head then (D.outDegree e.head : ℝ) * (spanningTreeCount D e.head : ℝ) else 0) -
          if D.Adj k e.head then (spanningTreeCount D k : ℝ) else 0 := fun k ↦ by
    by_cases hk : k = e.head
    · subst hk; rw [digraphLaplacian_apply_same, weightedOutDeg_one]
      by_cases hadj : D.Adj e.head e.head
      · rw [edgeWeightMatrix_apply_adj _ _ hadj]; simp [hadj]; ring
      · rw [edgeWeightMatrix_apply_not_adj _ _ hadj]; simp [hadj]; ring
    · rw [digraphLaplacian_apply_of_ne _ _ hk]
      by_cases hadj : D.Adj k e.head <;> simp [hk, hadj]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_filter] at hker
  have hsplit : Finset.univ.filter (fun k : V ↦ D.Adj k e.head) =
      insert e.tail (Finset.univ.filter (fun k : V ↦ D.Adj k e.head ∧ k ≠ e.tail)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hk ↦ by by_cases hkt : k = e.tail <;> [exact Or.inl hkt; exact Or.inr ⟨hk, hkt⟩],
      fun hk ↦ hk.elim (fun hkt ↦ hkt ▸ e.adj) And.left⟩
  rw [hsplit, Finset.sum_insert (by simp), sub_eq_zero] at hker
  have harc_bij : (∑ k ∈ Finset.univ.filter (fun k : V ↦ D.Adj k e.head ∧ k ≠ e.tail),
        (spanningTreeCount D k : ℝ)) =
      ∑ f ∈ Finset.univ.filter (fun f : DigraphArc D ↦ f.head = e.head ∧ f.tail ≠ e.tail),
        (spanningTreeCount D f.tail : ℝ) :=
    Finset.sum_bij (fun k hk ↦ ⟨k, e.head, (Finset.mem_filter.mp hk).2.1⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hk).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg DigraphArc.tail h)
      (fun f hf ↦ by
        obtain ⟨_, hh, ht⟩ := Finset.mem_filter.mp hf
        exact ⟨f.tail, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh ▸ f.adj, ht⟩,
          by ext <;> [rfl; exact hh.symm]⟩)
      (fun _ _ ↦ rfl)
  rw [harc_bij] at hker
  have hd_head_ne : (D.outDegree e.head : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_of_mul_pos_right (hd e.head)).ne'
  have hrel : (D.outDegree e.head : ℝ)⁻¹ * (spanningTreeCount D e.tail : ℝ) =
      (spanningTreeCount D e.head : ℝ) -
        (D.outDegree e.head : ℝ)⁻¹ *
          ∑ f ∈ Finset.univ.filter (fun f : DigraphArc D ↦ f.head = e.head ∧ f.tail ≠ e.tail),
            (spanningTreeCount D f.tail : ℝ) := by
    apply mul_left_cancel₀ hd_head_ne
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd_head_ne, one_mul, one_mul]
    linarith [hker]
  rw [knuth_lineDigraph_spanningTreeCount_tail D hd e, hrel]

/-- Vertex-filtered form of Knuth's general line-digraph spanning-tree formula when `D.Adj` is
decidable. -/
theorem knuth_lineDigraph_spanningTreeCount_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj]
    (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u) (e : DigraphArc D) :
    (spanningTreeCount (lineDigraph D) e : ℝ) =
      ((spanningTreeCount D e.head : ℝ) -
          (D.outDegree e.head : ℝ)⁻¹ *
            ∑ k ∈ Finset.univ.filter (fun k : V ↦ D.Adj k e.head ∧ k ≠ e.tail),
              (spanningTreeCount D k : ℝ)) *
        ∏ v : V, (D.outDegree v : ℝ) ^ (D.inDegree v - 1) := by
  rw [knuth_lineDigraph_spanningTreeCount D hd e]
  congr 3
  refine Finset.sum_bij (fun f _ ↦ f.tail)
    (fun f hf ↦ by
      obtain ⟨_, hh, ht⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh ▸ f.adj, ht⟩)
    (fun f₁ hf₁ f₂ hf₂ ht ↦ by
      ext
      · exact ht
      · exact (Finset.mem_filter.mp hf₁).2.1.trans (Finset.mem_filter.mp hf₂).2.1.symm)
    (fun k hk ↦ ⟨⟨k, e.head, (Finset.mem_filter.mp hk).2.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hk).2.2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Knuth's balanced line-digraph spanning-tree formula: when `D` is balanced
(`∀ v, D.inDegree v = D.outDegree v`) and `0 < D.outDegree u * D.inDegree u` everywhere,
`(spanningTreeCount (lineDigraph D) e : ℝ)` equals
`(D.outDegree e.head : ℝ)⁻¹ * (spanningTreeCount D u : ℝ) * ∏ v, d_v^(d_v - 1)`. -/
theorem knuth_lineDigraph_spanningTreeCount_balanced {V : Type*} [Fintype V]
    (D : Digraph V) (hd : ∀ u : V, 0 < D.outDegree u * D.inDegree u)
    (hbal : D.IsBalanced) (e : DigraphArc D) (u : V) :
    (spanningTreeCount (lineDigraph D) e : ℝ) =
      (D.outDegree e.head : ℝ)⁻¹ * (spanningTreeCount D u : ℝ) *
        ∏ v : V, (D.outDegree v : ℝ) ^ (D.outDegree v - 1) := by
  rw [knuth_lineDigraph_spanningTreeCount_tail D hd e,
    spanningTreeCount_eq_of_isBalanced hbal e.tail u]
  simp_rw [hbal.inDegree_eq_outDegree]

end LineDigraphIdentities

end Papers.arxiv_2307_01962
