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
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import PaperLib.Combinatorics.MatrixTree.Laplacian

import PaperLib.LinearAlgebra.Matrix.Substochastic

/-!
# Matrix Preliminaries for `arXiv:2307.01962`

Formalizes the matrix-tree, stationary-distribution, and Schur-complement preliminaries from
`arXiv:2307.01962` (*Oriented spanning trees and stationary distribution of digraphs*):

1. **All-Minors Matrix-Tree Theorem (Lemma 2.1)**: signed deleted-minor formula
   `det_submatrix_digraphLaplacian_eraseOrderEmb`, `Fin n` specialization
   `det_submatrix_digraphLaplacian_fin`, `Fin.succAbove` form
   `det_submatrix_digraphLaplacian_succAbove`, principal-minor form
   `det_submatrix_digraphLaplacian_same`, and adjugate form `adjugate_digraphLaplacian`.
2. **Arborescence existence and positivity**: existence of a `u`-rooted in-arborescence on any
   strongly connected finite digraph (`exists_isInArborescence_of_isStronglyConnected`) and
   positivity of `spanningTreeCount` and `weightedTreeEnumerator` under positive arc weights.
3. **Stationary distribution cofactor formula (Lemma 2.3)**: for a strongly connected positively
   weighted digraph with positive outdegrees everywhere,
   `stationaryVec_transitionMatrix_eq_cofactor_div` expresses `π u` as the ratio of the
   `(u, u)`-cofactor of `1 - P` to the sum of all principal cofactors (with `eraseOrderEmb` and
   `Nontrivial` variants).
4. **Schur complement minor identity (Lemma 2.5)**: general block-matrix minor identities
   (`det_fromBlocks_submatrix_inr`, `det_fromBlocks_submatrix_inl` and field division forms) and
   the ordered `Fin (k + m)` specialization `det_fromBlocks_submatrix_fin`.
5. **Section 5 Schur complement spanning tree identity**: canonical zero-row-sum realization
   `(schurGraph S, schurWeights S)` and `sec5_general_spanningTree_identity` relating spanning tree
   enumerators of the Schur complements `S₁` and `S₂`.

## Source correspondence

- `arXiv:2307.01962`
  `Oriented_spanning_trees_and_stationary_distribution_of_digraphs.tex`:
  - Lemma 2.1: `det_submatrix_digraphLaplacian_eraseOrderEmb`,
    `det_submatrix_digraphLaplacian_fin`, `det_submatrix_digraphLaplacian_same`,
    `adjugate_digraphLaplacian`.
  - Lemma 2.3: `sum_det_submatrix_one_sub_transitionMatrix_pos`,
    `stationaryVec_transitionMatrix_eq_cofactor_div`,
    `stationaryVec_transitionMatrix_eq_eraseOrderEmb_div`.
  - Lemma 2.5: `det_fromBlocks_submatrix_inr`,
    `det_fromBlocks_submatrix_inl`, `det_fromBlocks_submatrix_inr_div`,
    `det_fromBlocks_submatrix_inl_div`, `det_fromBlocks_submatrix_fin`.
  - Section 5 (Concluding remarks): `schurGraph`, `schurWeights`, `digraphLaplacian_schurGraph`,
    `sum_row_schurComplement₁₁`, `sum_row_schurComplement₂₂`,
    `sec5_general_spanningTree_identity`, `sec5_general_spanningTree_identity_schurGraph`.

## Formalization Notes

None. Lemma 2.3 explicitly requires positive outdegree at every vertex in the 1-vertex case so
`transitionMatrix D w` is genuinely row-stochastic and irreducible (automatic for `2 ≤ |V|` under
`IsStronglyConnected` via `outDegree_pos_of_isStronglyConnected`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_01962

/-! ### 1. All-Minors Matrix-Tree Theorem (Lemma 2.1) -/

section Lemma2_1

variable {V R : Type*}

/-- All-minors Matrix-Tree Theorem (order-embedding form): deleting row `u` and column `v` from
`digraphLaplacian D w` yields `(-1)^(ordRank u + ordRank v) * t_u(D)`. -/
theorem det_submatrix_digraphLaplacian_eraseOrderEmb [Fintype V] [LinearOrder V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) (u v : V) :
    ((digraphLaplacian D w).submatrix (SimpleGraph.eraseOrderEmb u)
      (SimpleGraph.eraseOrderEmb v)).det =
      (-1 : R) ^ (SimpleGraph.ordRank u + SimpleGraph.ordRank v) *
        weightedTreeEnumerator D w u := by
  rw [digraphLaplacian_def, weightedTreeEnumerator_def, add_comm]
  exact (toDirectedMultigraph D).det_submatrix_eraseOrderEmb_outLaplacianMatrix w v u

/-- On `Fin n`, deleting row `u` and column `v` from `digraphLaplacian D w` gives
`(-1)^(u.val + v.val) * weightedTreeEnumerator D w u`. -/
theorem det_submatrix_digraphLaplacian_fin {n : ℕ} [CommRing R] (D : Digraph (Fin n))
    (w : DigraphArc D → R) (u v : Fin n) :
    ((digraphLaplacian D w).submatrix (SimpleGraph.eraseOrderEmb u)
      (SimpleGraph.eraseOrderEmb v)).det =
      (-1 : R) ^ (u.val + v.val) * weightedTreeEnumerator D w u := by
  simpa [SimpleGraph.ordRank_fin] using det_submatrix_digraphLaplacian_eraseOrderEmb D w u v

/-- On `Fin (n + 1)`, deleting row `u` and column `v` via `Fin.succAbove` gives
`(-1)^(u.val + v.val) * weightedTreeEnumerator D w u`. -/
theorem det_submatrix_digraphLaplacian_succAbove {n : ℕ} [CommRing R]
    (D : Digraph (Fin (n + 1))) (w : DigraphArc D → R) (u v : Fin (n + 1)) :
    ((digraphLaplacian D w).submatrix u.succAbove v.succAbove).det =
      (-1 : R) ^ (u.val + v.val) * weightedTreeEnumerator D w u := by
  have hcard : n = Fintype.card (Fin (n + 1)) - 1 := by simp
  let e : Fin n ≃o Fin (Fintype.card (Fin (n + 1)) - 1) := Fin.castOrderIso hcard
  have heq : ∀ z : Fin (n + 1),
      (e.toOrderEmbedding.trans (SimpleGraph.eraseOrderEmb z) : Fin n ↪o Fin (n + 1)) =
        z.succAboveOrderEmb := fun z ↦ by
    have h1 := Finset.orderEmbOfFin_unique' (s := Finset.univ.erase z) (k := n) (by simp)
      (f := e.toOrderEmbedding.trans (SimpleGraph.eraseOrderEmb z))
      (fun i ↦ Finset.mem_erase.mpr ⟨SimpleGraph.eraseOrderEmb_ne z (e i), Finset.mem_univ _⟩)
    have h2 := Finset.orderEmbOfFin_unique' (s := Finset.univ.erase z) (k := n) (by simp)
      (f := z.succAboveOrderEmb)
      (fun i ↦ Finset.mem_erase.mpr ⟨z.succAbove_ne i, Finset.mem_univ _⟩)
    exact h1.trans h2.symm
  have hsub : (digraphLaplacian D w).submatrix u.succAbove v.succAbove =
      ((digraphLaplacian D w).submatrix (SimpleGraph.eraseOrderEmb u)
        (SimpleGraph.eraseOrderEmb v)).submatrix e.toEquiv e.toEquiv := by
    ext i j
    have hu := congrArg (fun f : Fin n ↪o Fin (n + 1) ↦ f i) (heq u)
    have hv := congrArg (fun f : Fin n ↪o Fin (n + 1) ↦ f j) (heq v)
    simpa using congrArg₂ (digraphLaplacian D w) hu.symm hv.symm
  rw [hsub, Matrix.det_submatrix_equiv_self]
  exact det_submatrix_digraphLaplacian_fin D w u v

/-- Principal-minor Matrix-Tree Theorem: the `(u, u)` principal cofactor of `digraphLaplacian D w`
equals `weightedTreeEnumerator D w u`. -/
theorem det_submatrix_digraphLaplacian_same [Fintype V] [DecidableEq V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) (u : V) :
    ((digraphLaplacian D w).submatrix (fun x : {y : V // y ≠ u} ↦ x.1)
      (fun x : {y : V // y ≠ u} ↦ x.1)).det =
      weightedTreeEnumerator D w u := by
  rw [digraphLaplacian_def, weightedTreeEnumerator_def]
  exact (toDirectedMultigraph D).det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum w u

/-- Entry `(v, u)` of `(digraphLaplacian D w).adjugate` is independent of `v` and equals
`weightedTreeEnumerator D w u`. -/
theorem adjugate_digraphLaplacian [Fintype V] [DecidableEq V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) (v u : V) :
    (digraphLaplacian D w).adjugate v u = weightedTreeEnumerator D w u := by
  rw [digraphLaplacian_def, weightedTreeEnumerator_def]
  exact (toDirectedMultigraph D).adjugate_outLaplacianMatrix w v u

/-- On a nonempty finite vertex type, `digraphLaplacian D w` is singular (`det = 0`). -/
theorem det_digraphLaplacian_eq_zero [Fintype V] [DecidableEq V] [Nonempty V] [CommRing R]
    (D : Digraph V) (w : DigraphArc D → R) :
    (digraphLaplacian D w).det = 0 := by
  rw [digraphLaplacian_def]
  exact (toDirectedMultigraph D).det_outLaplacianMatrix_eq_zero w

/-- Deleting row `u` and column `v` from the unit-weight Laplacian gives
`(-1)^(ordRank u + ordRank v) * (spanningTreeCount D u : R)`. -/
theorem det_submatrix_digraphLaplacian_one [Fintype V] [LinearOrder V] [CommRing R]
    (D : Digraph V) (u v : V) :
    ((digraphLaplacian D (fun _ ↦ (1 : R))).submatrix (SimpleGraph.eraseOrderEmb u)
      (SimpleGraph.eraseOrderEmb v)).det =
      (-1 : R) ^ (SimpleGraph.ordRank u + SimpleGraph.ordRank v) *
        (spanningTreeCount D u : R) := by
  rw [det_submatrix_digraphLaplacian_eraseOrderEmb, weightedTreeEnumerator_one]

/-- For a balanced finite digraph, the unit-weight Laplacian of `D.reverse` is the transpose of the
unit-weight Laplacian of `D`. -/
theorem digraphLaplacian_reverse_one_of_isBalanced [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hbal : D.IsBalanced) :
    digraphLaplacian D.reverse (fun _ ↦ (1 : R)) =
      (digraphLaplacian D (fun _ ↦ (1 : R))).transpose := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.transpose_apply, digraphLaplacian_apply_same, weightedOutDeg_one,
      Digraph.outDegree_reverse, hbal.inDegree_eq_outDegree]
    by_cases hloop : D.Adj u u
    · have hr : D.reverse.Adj u u := (Digraph.reverse_adj D u u).mpr hloop
      rw [edgeWeightMatrix_apply_adj _ _ hr, edgeWeightMatrix_apply_adj _ _ hloop]
    · have hr : ¬ D.reverse.Adj u u := by simpa [Digraph.reverse_adj] using hloop
      rw [edgeWeightMatrix_apply_not_adj _ _ hr, edgeWeightMatrix_apply_not_adj _ _ hloop]
  · have hvu : v ≠ u := Ne.symm huv
    simp only [Matrix.transpose_apply, digraphLaplacian_apply_of_ne _ _ huv,
      digraphLaplacian_apply_of_ne _ _ hvu]
    by_cases hadj : D.Adj v u
    · have hr : D.reverse.Adj u v := (Digraph.reverse_adj D u v).mpr hadj
      rw [edgeWeightMatrix_apply_adj _ _ hr, edgeWeightMatrix_apply_adj _ _ hadj]
    · have hr : ¬ D.reverse.Adj u v := by simpa [Digraph.reverse_adj] using hadj
      rw [edgeWeightMatrix_apply_not_adj _ _ hr, edgeWeightMatrix_apply_not_adj _ _ hadj]

/-- On any balanced finite digraph `D` (`∀ v, D.inDegree v = D.outDegree v`), the number of
oriented spanning trees `spanningTreeCount D u` is independent of the root `u`. -/
theorem spanningTreeCount_eq_of_isBalanced [Fintype V] {D : Digraph V} (hbal : D.IsBalanced)
    (u v : V) :
    spanningTreeCount D u = spanningTreeCount D v := by
  classical
  have hL := digraphLaplacian_reverse_one_of_isBalanced (R := ℤ) hbal
  have hadj : ∀ x y : V,
      (digraphLaplacian D.reverse (fun _ ↦ (1 : ℤ))).adjugate x y =
        (digraphLaplacian D (fun _ ↦ (1 : ℤ))).adjugate y x := fun x y ↦ by
    rw [hL, ← Matrix.adjugate_transpose, Matrix.transpose_apply]
  have h1 := hadj u v
  have h2 := hadj v v
  rw [adjugate_digraphLaplacian, adjugate_digraphLaplacian, weightedTreeEnumerator_one,
    weightedTreeEnumerator_one] at h1 h2
  exact Int.ofNat.inj (h1.symm.trans h2)

end Lemma2_1

/-! ### 2. Existence and Positivity of Oriented Spanning Trees -/

section TreePositivity

private def StepReach {V : Type*} (D : Digraph V) (u : V) : ℕ → V → Prop
  | 0, v => v = u
  | k + 1, v => ∃ w : V, D.Adj v w ∧ StepReach D u k w

private theorem stepReach_iff_reflTransGen {V : Type*} (D : Digraph V) (u v : V) :
    (∃ k : ℕ, StepReach D u k v) ↔ Relation.ReflTransGen D.Adj v u := by
  constructor
  · rintro ⟨k, hk⟩
    induction k generalizing v with
    | zero => rw [show v = u from hk]
    | succ k ih =>
      obtain ⟨w, hvw, hwu⟩ := hk
      exact Relation.ReflTransGen.head hvw (ih w hwu)
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | @head a b hab _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, b, hab, hk⟩

/-- If every vertex `v` reaches `u` in `D`, then `D` admits a `u`-rooted in-arborescence. -/
theorem exists_isInArborescence_of_forall_reflTransGen {V : Type*} [Finite V] (D : Digraph V)
    (u : V) (hreach : ∀ v : V, Relation.ReflTransGen D.Adj v u) :
    let _ := Fintype.ofFinite V
    ∃ T : Finset (DigraphArc D), (toDirectedMultigraph D).IsInArborescence u T := by
  classical
  let _ := Fintype.ofFinite V
  have hex : ∀ v : V, ∃ k : ℕ, StepReach D u k v :=
    fun v ↦ (stepReach_iff_reflTransGen D u v).mpr (hreach v)
  let d : V → ℕ := fun v ↦ Nat.find (hex v)
  have hd_spec : ∀ v : V, StepReach D u (d v) v := fun v ↦ Nat.find_spec (hex v)
  have hd_pos : ∀ v : V, v ≠ u → 0 < d v := fun v hv ↦ by
    by_contra h0
    have hz : d v = 0 := Nat.eq_zero_of_not_pos h0
    have hstep := hd_spec v
    rw [hz] at hstep
    exact hv hstep
  have hstep_choice : ∀ v : {v : V // v ≠ u},
      ∃ w : V, D.Adj v.1 w ∧ StepReach D u (d v.1 - 1) w := fun v ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (hd_pos v.1 v.2).ne'
    have hstep := hd_spec v.1
    rw [hm] at hstep
    dsimp only [StepReach] at hstep
    rw [hm, Nat.succ_sub_one]
    exact hstep
  let φ : {v : V // v ≠ u} → DigraphArc D := fun v ↦
    ⟨v.1, Classical.choose (hstep_choice v), (Classical.choose_spec (hstep_choice v)).1⟩
  let step : V → V → Prop := fun x y ↦
    ∃ hx : x ≠ u, (toDirectedMultigraph D).tgt (φ ⟨x, hx⟩) = y
  have hbound : ∀ n : ℕ, ∀ x : V, d x ≤ n → Relation.ReflTransGen step x u := fun n ↦ by
    induction n with
    | zero =>
      intro x hx
      have hx0 : d x = 0 := Nat.eq_zero_of_le_zero hx
      have hstep := hd_spec x
      rw [hx0] at hstep
      rw [show x = u from hstep]
    | succ n ih =>
      intro x hx
      by_cases hxu : x = u
      · rw [hxu]
      · let y := (φ ⟨x, hxu⟩).head
        have hy_reach : StepReach D u (d x - 1) y :=
          (Classical.choose_spec (hstep_choice ⟨x, hxu⟩)).2
        have hdy : d y ≤ n :=
          (Nat.find_le hy_reach).trans (Nat.sub_le_of_le_add (by omega))
        have hstep_xy : step x y := ⟨hxu, toDirectedMultigraph_tgt D (φ ⟨x, hxu⟩)⟩
        exact Relation.ReflTransGen.head hstep_xy (ih y hdy)
  have hacyc : (toDirectedMultigraph D).IsAcyclicChoice u φ :=
    ⟨fun v ↦ toDirectedMultigraph_src D (φ v), fun v ↦ hbound (d v.1) v.1 le_rfl⟩
  exact ⟨((toDirectedMultigraph D).inArborescenceEquivAcyclicChoice u).symm ⟨φ, hacyc⟩ |>.1,
    ((toDirectedMultigraph D).inArborescenceEquivAcyclicChoice u).symm ⟨φ, hacyc⟩ |>.2⟩

/-- Every strongly connected finite digraph has a `u`-rooted in-arborescence at every vertex. -/
theorem exists_isInArborescence_of_isStronglyConnected {V : Type*} [Finite V] {D : Digraph V}
    (hconn : D.IsStronglyConnected) (u : V) :
    let _ := Fintype.ofFinite V
    ∃ T : Finset (DigraphArc D), (toDirectedMultigraph D).IsInArborescence u T :=
  exists_isInArborescence_of_forall_reflTransGen D u fun v ↦ hconn.reflTransGen v u

/-- On a strongly connected finite digraph, `spanningTreeCount D u` is strictly positive for every
vertex `u`. -/
theorem spanningTreeCount_pos_of_isStronglyConnected {V : Type*} [Fintype V] {D : Digraph V}
    (hconn : D.IsStronglyConnected) (u : V) :
    0 < spanningTreeCount D u := by
  classical
  obtain ⟨T, hT⟩ := exists_isInArborescence_of_isStronglyConnected hconn u
  rw [spanningTreeCount_def, Finset.card_pos]
  exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩

/-- When every arc weight is positive and `D` is strongly connected on a finite vertex type,
`weightedTreeEnumerator D w u` is strictly positive for every vertex `u`. -/
theorem weightedTreeEnumerator_pos_of_isStronglyConnected {V R : Type*} [Fintype V]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {D : Digraph V} (hconn : D.IsStronglyConnected) {w : DigraphArc D → R}
    (hw : ∀ e, 0 < w e) (u : V) :
    0 < weightedTreeEnumerator D w u := by
  classical
  obtain ⟨T₀, hT₀⟩ := exists_isInArborescence_of_isStronglyConnected hconn u
  rw [weightedTreeEnumerator_def, DirectedMultigraph.arborescenceWeightSum_def]
  refine Finset.sum_pos' (fun T _ ↦ Finset.prod_nonneg fun e _ ↦ (hw e).le)
    ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ T₀, hT₀⟩,
      Finset.prod_pos fun e _ ↦ hw e⟩

/-- If every arc weight is positive and `u` has positive outdegree, then `weightedOutDeg D w u` is
strictly positive. -/
theorem weightedOutDeg_pos {V R : Type*} [Fintype V] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {D : Digraph V} {w : DigraphArc D → R}
    (hw : ∀ e, 0 < w e) {u : V} (hd : 0 < D.outDegree u) :
    0 < weightedOutDeg D w u := by
  classical
  obtain ⟨v, huv⟩ := Digraph.outDegree_pos_iff.mp hd
  rw [weightedOutDeg_def]
  refine Finset.sum_pos' (fun k _ ↦ by
      by_cases hk : D.Adj u k
      · simp [hk, (hw _).le]
      · simp [hk])
    ⟨v, Finset.mem_univ v, by simp [huv, hw]⟩

end TreePositivity

/-! ### 3. Stationary Distribution Cofactor Formula (Lemma 2.3) -/

section Lemma2_3

/-- On a nonempty finite vertex type, the vector `v ↦ weightedTreeEnumerator D w v` lies in the
left kernel of `digraphLaplacian D w`. -/
theorem vecMul_digraphLaplacian_weightedTreeEnumerator {V R : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [CommRing R] (D : Digraph V) (w : DigraphArc D → R) :
    (fun v ↦ weightedTreeEnumerator D w v) ᵥ* digraphLaplacian D w = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hmul : (digraphLaplacian D w).adjugate * digraphLaplacian D w = 0 := by
    rw [Matrix.adjugate_mul, det_digraphLaplacian_eq_zero, zero_smul]
  ext u
  have hrow := congrFun (congrFun hmul v₀) u
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, adjugate_digraphLaplacian] using hrow

/-- Positivity of the principal-cofactor sum `∑ v, det ((1 - P)(v, v))` for a strongly connected
weighted digraph with positive arc weights and positive outdegrees. -/
theorem sum_det_submatrix_one_sub_transitionMatrix_pos {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u, 0 < D.outDegree u) {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) :
    0 < ∑ v : V, ((1 - transitionMatrix D w).submatrix
      (fun x : {y : V // y ≠ v} ↦ x.1) (fun x : {y : V // y ≠ v} ↦ x.1)).det := by
  have hd_pos : ∀ u, 0 < weightedOutDeg D w u :=
    fun u ↦ weightedOutDeg_pos hw (hd_out u)
  have hL : (1 : Matrix V V ℝ) - transitionMatrix D w =
      digraphLaplacian D (fun e ↦ w e / weightedOutDeg D w e.tail) :=
    one_sub_transitionMatrix_eq_digraphLaplacian D fun u ↦ (hd_pos u).ne'
  have hw' : ∀ e : DigraphArc D, 0 < w e / weightedOutDeg D w e.tail :=
    fun e ↦ div_pos (hw e) (hd_pos e.tail)
  rw [hL]
  refine Finset.sum_pos (fun v _ ↦ ?_) Finset.univ_nonempty
  rw [det_submatrix_digraphLaplacian_same]
  exact weightedTreeEnumerator_pos_of_isStronglyConnected hconn hw' v

/-- For a strongly connected weighted digraph with positive weights and positive outdegrees
everywhere, the unique stationary distribution `π` of `P = transitionMatrix D w` satisfies
`π u = det((1 - P)(u, u)) / ∑ v, det((1 - P)(v, v))`. -/
theorem stationaryVec_transitionMatrix_eq_cofactor_div {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u, 0 < D.outDegree u) {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e)
    {π : V → ℝ} (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1)
    (hπP : π ᵥ* transitionMatrix D w = π) (u : V) :
    π u = ((1 - transitionMatrix D w).submatrix (fun x : {y : V // y ≠ u} ↦ x.1)
        (fun x : {y : V // y ≠ u} ↦ x.1)).det /
      ∑ v : V, ((1 - transitionMatrix D w).submatrix (fun x : {y : V // y ≠ v} ↦ x.1)
        (fun x : {y : V // y ≠ v} ↦ x.1)).det := by
  have hd_pos : ∀ x, 0 < weightedOutDeg D w x :=
    fun x ↦ weightedOutDeg_pos hw (hd_out x)
  let w' : DigraphArc D → ℝ := fun e ↦ w e / weightedOutDeg D w e.tail
  have hw' : ∀ e, 0 < w' e := fun e ↦ div_pos (hw e) (hd_pos e.tail)
  have hL : (1 : Matrix V V ℝ) - transitionMatrix D w = digraphLaplacian D w' :=
    one_sub_transitionMatrix_eq_digraphLaplacian D fun x ↦ (hd_pos x).ne'
  let ν : V → ℝ := fun v ↦ weightedTreeEnumerator D w' v
  have hν_pos : ∀ v, 0 < ν v :=
    fun v ↦ weightedTreeEnumerator_pos_of_isStronglyConnected hconn hw' v
  have hν_sum_pos : 0 < ∑ v : V, ν v := Finset.sum_pos (fun v _ ↦ hν_pos v) Finset.univ_nonempty
  have hν_ker : ν ᵥ* (1 - transitionMatrix D w) = 0 := by
    rw [hL]
    exact vecMul_digraphLaplacian_weightedTreeEnumerator D w'
  have hνP : ν ᵥ* transitionMatrix D w = ν := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at hν_ker
    exact hν_ker.symm
  let π₀ : V → ℝ := (∑ v : V, ν v)⁻¹ • ν
  have hπ₀_pos : ∀ i, 0 < π₀ i := fun i ↦ mul_pos (inv_pos.mpr hν_sum_pos) (hν_pos i)
  have hπ₀_sum : ∑ i : V, π₀ i = 1 := by
    simp only [π₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hν_sum_pos.ne'
  have hπ₀P : π₀ ᵥ* transitionMatrix D w = π₀ := by
    simp only [π₀, Matrix.smul_vecMul, hνP]
  have hsto := transitionMatrix_mem_rowStochastic D (fun e ↦ (hw e).le) hd_pos
  have hirr := isIrreducible_transitionMatrix D hconn hw hd_out
  have huniq := (Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hsto hirr).unique
    ⟨hπ_pos, hπ_sum, hπP⟩ ⟨hπ₀_pos, hπ₀_sum, hπ₀P⟩
  have hcof : ∀ v : V, ((1 - transitionMatrix D w).submatrix (fun x : {y : V // y ≠ v} ↦ x.1)
      (fun x : {y : V // y ≠ v} ↦ x.1)).det = ν v := fun v ↦ by
    rw [hL, det_submatrix_digraphLaplacian_same]
  simp only [hcof]
  have hu := congrFun huniq u
  simpa [π₀, div_eq_inv_mul] using hu

/-- On a finite linearly ordered type, the `(u, u)` principal minor via
`SimpleGraph.eraseOrderEmb u` equals the `Subtype.val` principal minor on `{y : V // y ≠ u}`. -/
theorem det_submatrix_eraseOrderEmb_same_eq {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]
    (M : Matrix V V R) (u : V) :
    (M.submatrix (SimpleGraph.eraseOrderEmb u) (SimpleGraph.eraseOrderEmb u)).det =
      (M.submatrix (fun x : {y : V // y ≠ u} ↦ x.1)
        (fun x : {y : V // y ≠ u} ↦ x.1)).det := by
  let e : Fin (Fintype.card V - 1) ≃ {y : V // y ≠ u} := by
    refine Equiv.ofBijective
      (fun k ↦ ⟨SimpleGraph.eraseOrderEmb u k, SimpleGraph.eraseOrderEmb_ne u k⟩) ⟨?_, ?_⟩
    · intro k₁ k₂ hk
      have hval : SimpleGraph.eraseOrderEmb u k₁ = SimpleGraph.eraseOrderEmb u k₂ :=
        congrArg (fun z : {y : V // y ≠ u} ↦ z.1) hk
      exact (SimpleGraph.eraseOrderEmb u).injective hval
    · rintro ⟨y, hy⟩
      have hmem : y ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
      rw [← SimpleGraph.image_eraseOrderEmb u, Finset.mem_image] at hmem
      obtain ⟨k, _, hk⟩ := hmem
      exact ⟨k, Subtype.ext hk⟩
  have hsub : M.submatrix (SimpleGraph.eraseOrderEmb u) (SimpleGraph.eraseOrderEmb u) =
      (M.submatrix (fun x : {y : V // y ≠ u} ↦ x.1)
        (fun x : {y : V // y ≠ u} ↦ x.1)).submatrix e e := by
    ext i j; rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- Ordered-index cofactor formula for the stationary distribution `π u` via
`SimpleGraph.eraseOrderEmb`. -/
theorem stationaryVec_transitionMatrix_eq_eraseOrderEmb_div {V : Type*} [Fintype V] [LinearOrder V]
    (D : Digraph V) (hconn : D.IsStronglyConnected) (hd_out : ∀ u, 0 < D.outDegree u)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) {π : V → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1)
    (hπP : π ᵥ* transitionMatrix D w = π) (u : V) :
    π u = ((1 - transitionMatrix D w).submatrix (SimpleGraph.eraseOrderEmb u)
        (SimpleGraph.eraseOrderEmb u)).det /
      ∑ v : V, ((1 - transitionMatrix D w).submatrix (SimpleGraph.eraseOrderEmb v)
        (SimpleGraph.eraseOrderEmb v)).det := by
  have : Nonempty V := ⟨u⟩
  simp only [det_submatrix_eraseOrderEmb_same_eq]
  exact stationaryVec_transitionMatrix_eq_cofactor_div D hconn hd_out hw hπ_pos hπ_sum hπP u

/-- On a vertex type with at least two vertices, strong connectivity alone supplies positive
outdegrees everywhere in the stationary-distribution cofactor formula. -/
theorem stationaryVec_transitionMatrix_eq_cofactor_div_of_nontrivial {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e) {π : V → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1)
    (hπP : π ᵥ* transitionMatrix D w = π) (u : V) :
    π u = ((1 - transitionMatrix D w).submatrix (fun x : {y : V // y ≠ u} ↦ x.1)
        (fun x : {y : V // y ≠ u} ↦ x.1)).det /
      ∑ v : V, ((1 - transitionMatrix D w).submatrix (fun x : {y : V // y ≠ v} ↦ x.1)
        (fun x : {y : V // y ≠ v} ↦ x.1)).det :=
  stationaryVec_transitionMatrix_eq_cofactor_div D hconn
    (fun v ↦ outDegree_pos_of_isStronglyConnected hconn v) hw hπ_pos hπ_sum hπP u

/-- Normalized tree-enumerator formula for the stationary distribution: `π u` is proportional to
`weightedTreeEnumerator D (fun e ↦ w e / weightedOutDeg D w e.tail) u`. -/
theorem stationaryVec_transitionMatrix_eq_treeEnumerator_div {V : Type*} [Fintype V]
    [Nonempty V] (D : Digraph V) (hconn : D.IsStronglyConnected)
    (hd_out : ∀ u, 0 < D.outDegree u) {w : DigraphArc D → ℝ} (hw : ∀ e, 0 < w e)
    {π : V → ℝ} (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1)
    (hπP : π ᵥ* transitionMatrix D w = π) (u : V) :
    π u = weightedTreeEnumerator D (fun e ↦ w e / weightedOutDeg D w e.tail) u /
      ∑ v : V, weightedTreeEnumerator D (fun e ↦ w e / weightedOutDeg D w e.tail) v := by
  classical
  have hd_ne : ∀ x, weightedOutDeg D w x ≠ 0 :=
    fun x ↦ (weightedOutDeg_pos hw (hd_out x)).ne'
  have hL := one_sub_transitionMatrix_eq_digraphLaplacian D hd_ne
  have hpi := stationaryVec_transitionMatrix_eq_cofactor_div D hconn hd_out hw hπ_pos hπ_sum hπP u
  simpa [hL, det_submatrix_digraphLaplacian_same] using hpi

end Lemma2_3

/-! ### 4. Schur Complement Minor Identity (Lemma 2.5) -/

section Lemma2_5

variable {α β γ K : Type*}

/-- Submatrix of `fromBlocks A B C D` selecting all rows/columns of the top-left block and
rows `σ` / columns `τ` of the bottom-right block. -/
theorem fromBlocks_submatrix_sumElim_inr (A : Matrix α α K) (B : Matrix α β K)
    (C : Matrix β α K) (D : Matrix β β K) (σ τ : γ → β) :
    (Matrix.fromBlocks A B C D).submatrix
        (Sum.elim Sum.inl (Sum.inr ∘ σ)) (Sum.elim Sum.inl (Sum.inr ∘ τ)) =
      Matrix.fromBlocks A (B.submatrix id τ) (C.submatrix σ id) (D.submatrix σ τ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

/-- Submatrix of `fromBlocks A B C D` selecting rows `σ` / columns `τ` of the top-left block and
all rows/columns of the bottom-right block. -/
theorem fromBlocks_submatrix_sumElim_inl (A : Matrix α α K) (B : Matrix α β K)
    (C : Matrix β α K) (D : Matrix β β K) (σ τ : γ → α) :
    (Matrix.fromBlocks A B C D).submatrix
        (Sum.elim (Sum.inl ∘ σ) Sum.inr) (Sum.elim (Sum.inl ∘ τ) Sum.inr) =
      Matrix.fromBlocks (A.submatrix σ τ) (B.submatrix σ id) (C.submatrix id τ) D := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

/-- Over a commutative ring with invertible top-left block `A`, the determinant of a submatrix
containing all of `A` equals `det A` times the corresponding minor of the Schur complement
`D - C * ⅟A * B`. -/
theorem det_fromBlocks_submatrix_inr [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] [CommRing K]
    (A : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K)
    [Invertible A] (σ τ : γ → β) :
    ((Matrix.fromBlocks A B C D).submatrix
        (Sum.elim Sum.inl (Sum.inr ∘ σ)) (Sum.elim Sum.inl (Sum.inr ∘ τ))).det =
      A.det * ((D - C * ⅟A * B).submatrix σ τ).det := by
  rw [fromBlocks_submatrix_sumElim_inr, Matrix.det_fromBlocks₁₁]
  exact congrArg (A.det * ·) (congrArg Matrix.det (by ext i j; simp [Matrix.mul_apply]))

/-- Over a commutative ring with invertible bottom-right block `D`, the determinant of a submatrix
containing all of `D` equals `det D` times the corresponding minor of the Schur complement
`A - B * ⅟D * C`. -/
theorem det_fromBlocks_submatrix_inl [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [CommRing K]
    (A : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K)
    [Invertible D] (σ τ : γ → α) :
    ((Matrix.fromBlocks A B C D).submatrix
        (Sum.elim (Sum.inl ∘ σ) Sum.inr) (Sum.elim (Sum.inl ∘ τ) Sum.inr)).det =
      D.det * ((A - B * ⅟D * C).submatrix σ τ).det := by
  rw [fromBlocks_submatrix_sumElim_inl, Matrix.det_fromBlocks₂₂]
  exact congrArg (D.det * ·) (congrArg Matrix.det (by ext i j; simp [Matrix.mul_apply]))

/-- Over a field with nonsingular top-left block `A`, dividing a submatrix determinant containing
all of `A` by `det A` yields the corresponding minor of `D - C * A⁻¹ * B`. -/
theorem det_fromBlocks_submatrix_inr_div [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] [Field K]
    (A : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K)
    (hA : A.det ≠ 0) (σ τ : γ → β) :
    ((Matrix.fromBlocks A B C D).submatrix
        (Sum.elim Sum.inl (Sum.inr ∘ σ)) (Sum.elim Sum.inl (Sum.inr ∘ τ))).det / A.det =
      ((D - C * A⁻¹ * B).submatrix σ τ).det := by
  let _ := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA)
  have hdet := det_fromBlocks_submatrix_inr A B C D σ τ
  change ((Matrix.fromBlocks A B C D).submatrix _ _).det =
    A.det * ((D - C * A⁻¹ * B).submatrix σ τ).det at hdet
  rw [hdet, mul_div_cancel_left₀ _ hA]

/-- Over a field with nonsingular bottom-right block `D`, dividing a submatrix determinant
containing all of `D` by `det D` yields the corresponding minor of `A - B * D⁻¹ * C`. -/
theorem det_fromBlocks_submatrix_inl_div [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] [Field K]
    (A : Matrix α α K) (B : Matrix α β K) (C : Matrix β α K) (D : Matrix β β K)
    (hD : D.det ≠ 0) (σ τ : γ → α) :
    ((Matrix.fromBlocks A B C D).submatrix
        (Sum.elim (Sum.inl ∘ σ) Sum.inr) (Sum.elim (Sum.inl ∘ τ) Sum.inr)).det / D.det =
      ((A - B * D⁻¹ * C).submatrix σ τ).det := by
  let _ := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  have hdet := det_fromBlocks_submatrix_inl A B C D σ τ
  change ((Matrix.fromBlocks A B C D).submatrix _ _).det =
    D.det * ((A - B * D⁻¹ * C).submatrix σ τ).det at hdet
  rw [hdet, mul_div_cancel_left₀ _ hD]

/-- Ordered `Fin (k + m)` Schur complement minor identity: for a `(k + m) × (k + m)` matrix `M`
with nonsingular leading `k × k` block `A` and strictly increasing index lists
`k ≤ r 0 < ... < r (s - 1) < k + m` and `k ≤ c 0 < ... < c (s - 1) < k + m`,
`det (M[0..k-1, r | 0..k-1, c]) / det A = det ((D - C * A⁻¹ * B)[r - k | c - k])`. -/
theorem det_fromBlocks_submatrix_fin {k m s : ℕ} [Field K]
    (M : Matrix (Fin (k + m)) (Fin (k + m)) K)
    (hA : (M.submatrix (Fin.castAdd m) (Fin.castAdd m)).det ≠ 0)
    (r c : Fin s ↪o Fin (k + m)) (hr : ∀ a, k ≤ (r a).val) (hc : ∀ a, k ≤ (c a).val) :
    (M.submatrix (Fin.append (Fin.castAdd m) r) (Fin.append (Fin.castAdd m) c)).det /
        (M.submatrix (Fin.castAdd m) (Fin.castAdd m)).det =
      (((M.submatrix (Fin.natAdd k) (Fin.natAdd k) -
          M.submatrix (Fin.natAdd k) (Fin.castAdd m) *
            (M.submatrix (Fin.castAdd m) (Fin.castAdd m))⁻¹ *
            M.submatrix (Fin.castAdd m) (Fin.natAdd k))).submatrix
        (fun a : Fin s ↦ ⟨(r a).val - k, by have := (r a).isLt; have := hr a; omega⟩)
        (fun a : Fin s ↦ ⟨(c a).val - k, by have := (c a).isLt; have := hc a; omega⟩)).det := by
  let A := M.submatrix (Fin.castAdd m) (Fin.castAdd m)
  let B := M.submatrix (Fin.castAdd m) (Fin.natAdd k)
  let C := M.submatrix (Fin.natAdd k) (Fin.castAdd m)
  let D := M.submatrix (Fin.natAdd k) (Fin.natAdd k)
  let σ : Fin s → Fin m := fun a ↦ ⟨(r a).val - k, by have := (r a).isLt; have := hr a; omega⟩
  let τ : Fin s → Fin m := fun a ↦ ⟨(c a).val - k, by have := (c a).isLt; have := hc a; omega⟩
  let eSum : Fin k ⊕ Fin m ≃ Fin (k + m) :=
    { toFun := Sum.elim (Fin.castAdd m) (Fin.natAdd k)
      invFun := Fin.addCases Sum.inl Sum.inr
      left_inv := fun x ↦ by rcases x with y | y <;> simp
      right_inv := fun x ↦ by refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) x <;> simp }
  let eSub : Fin k ⊕ Fin s ≃ Fin (k + s) :=
    { toFun := Sum.elim (Fin.castAdd s) (Fin.natAdd k)
      invFun := Fin.addCases Sum.inl Sum.inr
      left_inv := fun x ↦ by rcases x with y | y <;> simp
      right_inv := fun x ↦ by refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) x <;> simp }
  have hblocks : Matrix.fromBlocks A B C D = M.submatrix eSum eSum := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hsub : (Matrix.fromBlocks A B C D).submatrix
      (Sum.elim Sum.inl (Sum.inr ∘ σ)) (Sum.elim Sum.inl (Sum.inr ∘ τ)) =
      (M.submatrix (Fin.append (Fin.castAdd m) r) (Fin.append (Fin.castAdd m) c)).submatrix
        eSub eSub := by
    rw [hblocks]
    ext i j
    have hr' : ∀ a, Fin.natAdd k (σ a) = r a := fun a ↦ by
      ext; simp [σ]; have := hr a; omega
    have hc' : ∀ a, Fin.natAdd k (τ a) = c a := fun a ↦ by
      ext; simp [τ]; have := hc a; omega
    rcases i with i | i <;> rcases j with j | j <;>
      simp [eSum, eSub, Fin.append_left, Fin.append_right, hr', hc']
  rw [← Matrix.det_submatrix_equiv_self eSub, ← hsub]
  exact det_fromBlocks_submatrix_inr_div A B C D hA σ τ

end Lemma2_5

/-! ### 5. Section 5 General Schur Complement Spanning Tree Identity -/

section Section5

variable {α V₁ V₂ K : Type*}

/-- Canonical loopless digraph associated to a zero-row-sum matrix `S`, with arcs `i → j`
whenever `i ≠ j` and `S i j ≠ 0`. -/
def schurGraph [Zero K] (S : Matrix α α K) : Digraph α where
  Adj i j := i ≠ j ∧ S i j ≠ 0

/-- Definitional expansion of `schurGraph`. -/
theorem schurGraph_def [Zero K] (S : Matrix α α K) :
    schurGraph S = ⟨fun i j ↦ i ≠ j ∧ S i j ≠ 0⟩ := by
  unfold schurGraph; rfl

@[simp, grind =]
theorem schurGraph_adj [Zero K] (S : Matrix α α K) (i j : α) :
    (schurGraph S).Adj i j ↔ i ≠ j ∧ S i j ≠ 0 := by
  unfold schurGraph; rfl

/-- `schurGraph S` has no self-loops. -/
theorem isLoopless_schurGraph [Zero K] (S : Matrix α α K) : (schurGraph S).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- Canonical arc weights `-S i j` on `schurGraph S`. -/
def schurWeights [Neg K] [Zero K] (S : Matrix α α K) : DigraphArc (schurGraph S) → K :=
  fun e ↦ -S e.tail e.head

/-- Definitional expansion of `schurWeights`. -/
theorem schurWeights_def [Neg K] [Zero K] (S : Matrix α α K) :
    schurWeights S = fun e ↦ -S e.tail e.head := by
  unfold schurWeights; rfl

@[simp, grind =]
theorem schurWeights_apply [Neg K] [Zero K] (S : Matrix α α K) (e : DigraphArc (schurGraph S)) :
    schurWeights S e = -S e.tail e.head := by
  unfold schurWeights; rfl

/-- Any square matrix over a commutative ring whose rows all sum to zero equals the outgoing
Laplacian of `(schurGraph S, schurWeights S)`. -/
theorem digraphLaplacian_schurGraph [Fintype α] [DecidableEq α] [CommRing K]
    (S : Matrix α α K) (hrow : ∀ i : α, ∑ j : α, S i j = 0) :
    digraphLaplacian (schurGraph S) (schurWeights S) = S := by
  classical
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [digraphLaplacian_apply_same, edgeWeightMatrix_apply_not_adj _ _ (isLoopless_schurGraph S i),
      sub_zero, weightedOutDeg_def]
    have hterm : ∀ k : α,
        (if h : (schurGraph S).Adj i k then schurWeights S ⟨i, k, h⟩ else 0) =
          if k = i then 0 else -S i k := fun k ↦ by
      by_cases hki : k = i
      · subst hki
        simp
      · have hik : i ≠ k := fun h ↦ hki h.symm
        by_cases hs : S i k = 0
        · simp [hki, hs]
        · simp [hki, hik, hs]
    have hsum : (∑ k : α, if k = i then (0 : K) else -S i k) =
        ∑ k ∈ Finset.univ.erase i, (-S i k) := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k : α ↦ if k = i then (0 : K) else -S i k) (Finset.mem_univ i)
      simp only [ite_true, zero_add] at hsplit
      rw [← hsplit]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [(Finset.mem_erase.mp hk).1]
    have hrow' : S i i + ∑ k ∈ Finset.univ.erase i, S i k = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun k ↦ S i k) (Finset.mem_univ i)]
      exact hrow i
    calc (∑ k : α, let _ := Classical.propDecidable;
            if h : (schurGraph S).Adj i k then schurWeights S ⟨i, k, h⟩ else 0)
        = ∑ k : α, if k = i then 0 else -S i k := Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = ∑ k ∈ Finset.univ.erase i, (-S i k) := hsum
      _ = -(∑ k ∈ Finset.univ.erase i, S i k) := Finset.sum_neg_distrib (f := fun k ↦ S i k)
      _ = S i i := by rw [eq_neg_of_add_eq_zero_right hrow', neg_neg]
  · rw [digraphLaplacian_apply_of_ne _ _ hij]
    by_cases hs : S i j = 0
    · have hnot : ¬ (schurGraph S).Adj i j := by simp [hs]
      rw [edgeWeightMatrix_apply_not_adj _ _ hnot, neg_zero, hs]
    · have hadj : (schurGraph S).Adj i j := ⟨hij, hs⟩
      rw [edgeWeightMatrix_apply_adj _ _ hadj, schurWeights_apply, neg_neg]

/-- Matrix-vector `*ᵥ 1 = 0` formulation of `digraphLaplacian_schurGraph`. -/
theorem digraphLaplacian_schurGraph_of_mulVec [Fintype α] [DecidableEq α] [CommRing K]
    (S : Matrix α α K) (hS : S *ᵥ 1 = 0) :
    digraphLaplacian (schurGraph S) (schurWeights S) = S :=
  digraphLaplacian_schurGraph S fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun hS i

private theorem block_row_sum_rels [Fintype V₁] [Fintype V₂] [CommRing K]
    {L₁ : Matrix V₁ V₁ K} {B : Matrix V₁ V₂ K} {C : Matrix V₂ V₁ K} {L₂ : Matrix V₂ V₂ K}
    (hL : Matrix.fromBlocks L₁ (-B) (-C) L₂ *ᵥ 1 = 0) :
    L₁ *ᵥ 1 = B *ᵥ 1 ∧ L₂ *ᵥ 1 = C *ᵥ 1 := by
  constructor
  · ext i
    have hi := congrFun hL (Sum.inl i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Pi.one_apply, mul_one,
      Finset.sum_neg_distrib, Pi.zero_apply] at hi ⊢
    exact eq_of_add_neg_eq_zero hi
  · ext i
    have hi := congrFun hL (Sum.inr i)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Pi.one_apply, mul_one,
      Finset.sum_neg_distrib, Pi.zero_apply] at hi ⊢
    exact (eq_of_neg_add_eq_zero hi).symm

/-- Every row of the Schur complement `S₁ = L₁ - B * L₂⁻¹ * C` sums to zero when
`fromBlocks L₁ (-B) (-C) L₂` has zero row sums and `L₂` is nonsingular. -/
theorem sum_row_schurComplement₁₁ [Fintype V₁] [Fintype V₂] [DecidableEq V₂] [Field K]
    {L₁ : Matrix V₁ V₁ K} {B : Matrix V₁ V₂ K} {C : Matrix V₂ V₁ K} {L₂ : Matrix V₂ V₂ K}
    (hL : Matrix.fromBlocks L₁ (-B) (-C) L₂ *ᵥ 1 = 0) (hL₂ : L₂.det ≠ 0) :
    (L₁ - B * L₂⁻¹ * C) *ᵥ 1 = 0 := by
  obtain ⟨h1, h2⟩ := block_row_sum_rels hL
  have hinv : L₂⁻¹ * L₂ = 1 := Matrix.nonsing_inv_mul L₂ (isUnit_iff_ne_zero.mpr hL₂)
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← h2, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    hinv, Matrix.mul_one, h1, sub_self]

/-- Every row of the Schur complement `S₂ = L₂ - C * L₁⁻¹ * B` sums to zero when
`fromBlocks L₁ (-B) (-C) L₂` has zero row sums and `L₁` is nonsingular. -/
theorem sum_row_schurComplement₂₂ [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [Field K]
    {L₁ : Matrix V₁ V₁ K} {B : Matrix V₁ V₂ K} {C : Matrix V₂ V₁ K} {L₂ : Matrix V₂ V₂ K}
    (hL : Matrix.fromBlocks L₁ (-B) (-C) L₂ *ᵥ 1 = 0) (hL₁ : L₁.det ≠ 0) :
    (L₂ - C * L₁⁻¹ * B) *ᵥ 1 = 0 := by
  obtain ⟨h1, h2⟩ := block_row_sum_rels hL
  have hinv : L₁⁻¹ * L₁ = 1 := Matrix.nonsing_inv_mul L₁ (isUnit_iff_ne_zero.mpr hL₁)
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← h1, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    hinv, Matrix.mul_one, h2, sub_self]

/-- Any `u ∈ V₁` spanning-tree enumerator of `D` factors as `L₂.det * t_u(G₁)` for any weighted
digraph `(G₁, w₁)` realizing the Schur complement `S₁ = L₁ - B * L₂⁻¹ * C`. -/
theorem weightedTreeEnumerator_schur_inl [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Field K]
    {D : Digraph (V₁ ⊕ V₂)} {w : DigraphArc D → K}
    {L₁ : Matrix V₁ V₁ K} {B : Matrix V₁ V₂ K} {C : Matrix V₂ V₁ K} {L₂ : Matrix V₂ V₂ K}
    (hL : digraphLaplacian D w = Matrix.fromBlocks L₁ (-B) (-C) L₂) (hL₂ : L₂.det ≠ 0)
    {G₁ : Digraph V₁} {w₁ : DigraphArc G₁ → K}
    (hG₁ : digraphLaplacian G₁ w₁ = L₁ - B * L₂⁻¹ * C) (v : V₁) :
    weightedTreeEnumerator D w (Sum.inl v) = L₂.det * weightedTreeEnumerator G₁ w₁ v := by
  let _ := Matrix.invertibleOfIsUnitDet L₂ (isUnit_iff_ne_zero.mpr hL₂)
  let σ : {x : V₁ // x ≠ v} → V₁ := Subtype.val
  let e : {x : V₁ ⊕ V₂ // x ≠ Sum.inl v} ≃ {x : V₁ // x ≠ v} ⊕ V₂ :=
    { toFun := fun x ↦ match x with
        | ⟨Sum.inl a, hx⟩ => Sum.inl ⟨a, fun h ↦ hx (congrArg Sum.inl h)⟩
        | ⟨Sum.inr b, _⟩ => Sum.inr b
      invFun := Sum.elim (fun a ↦ ⟨Sum.inl a.1, fun h ↦ a.2 (Sum.inl.inj h)⟩)
        (fun b ↦ ⟨Sum.inr b, by simp⟩)
      left_inv := fun x ↦ by rcases x with ⟨a | b, hx⟩ <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨a, ha⟩ | b <;> rfl }
  have hsub : (digraphLaplacian D w).submatrix (fun x : {y : V₁ ⊕ V₂ // y ≠ Sum.inl v} ↦ x.1)
      (fun x : {y : V₁ ⊕ V₂ // y ≠ Sum.inl v} ↦ x.1) =
      ((Matrix.fromBlocks L₁ (-B) (-C) L₂).submatrix
        (Sum.elim (Sum.inl ∘ σ) Sum.inr) (Sum.elim (Sum.inl ∘ σ) Sum.inr)).submatrix e e := by
    rw [hL]
    ext x y
    rcases x with ⟨a | b, hx⟩ <;> rcases y with ⟨c | d, hy⟩ <;> rfl
  rw [← det_submatrix_digraphLaplacian_same D w (Sum.inl v), hsub,
    Matrix.det_submatrix_equiv_self e]
  have hdet := det_fromBlocks_submatrix_inl L₁ (-B) (-C) L₂ σ σ
  change ((Matrix.fromBlocks L₁ (-B) (-C) L₂).submatrix
      (Sum.elim (Sum.inl ∘ σ) Sum.inr) (Sum.elim (Sum.inl ∘ σ) Sum.inr)).det =
    L₂.det * ((L₁ - (-B) * L₂⁻¹ * (-C)).submatrix σ σ).det at hdet
  have hneg : L₁ - (-B) * L₂⁻¹ * (-C) = L₁ - B * L₂⁻¹ * C := by
    simp [Matrix.neg_mul, Matrix.mul_neg]
  rw [hdet, hneg, ← hG₁, det_submatrix_digraphLaplacian_same]

/-- Any `v ∈ V₂` spanning-tree enumerator of `D` factors as `L₁.det * t_v(G₂)` for any weighted
digraph `(G₂, w₂)` realizing the Schur complement `S₂ = L₂ - C * L₁⁻¹ * B`. -/
theorem weightedTreeEnumerator_schur_inr [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Field K]
    {D : Digraph (V₁ ⊕ V₂)} {w : DigraphArc D → K}
    {L₁ : Matrix V₁ V₁ K} {B : Matrix V₁ V₂ K} {C : Matrix V₂ V₁ K} {L₂ : Matrix V₂ V₂ K}
    (hL : digraphLaplacian D w = Matrix.fromBlocks L₁ (-B) (-C) L₂) (hL₁ : L₁.det ≠ 0)
    {G₂ : Digraph V₂} {w₂ : DigraphArc G₂ → K}
    (hG₂ : digraphLaplacian G₂ w₂ = L₂ - C * L₁⁻¹ * B) (v : V₂) :
    weightedTreeEnumerator D w (Sum.inr v) = L₁.det * weightedTreeEnumerator G₂ w₂ v := by
  let _ := Matrix.invertibleOfIsUnitDet L₁ (isUnit_iff_ne_zero.mpr hL₁)
  let σ : {x : V₂ // x ≠ v} → V₂ := Subtype.val
  let e : {x : V₁ ⊕ V₂ // x ≠ Sum.inr v} ≃ V₁ ⊕ {x : V₂ // x ≠ v} :=
    { toFun := fun x ↦ match x with
        | ⟨Sum.inl a, _⟩ => Sum.inl a
        | ⟨Sum.inr b, hx⟩ => Sum.inr ⟨b, fun h ↦ hx (congrArg Sum.inr h)⟩
      invFun := Sum.elim (fun a ↦ ⟨Sum.inl a, by simp⟩)
        (fun b ↦ ⟨Sum.inr b.1, fun h ↦ b.2 (Sum.inr.inj h)⟩)
      left_inv := fun x ↦ by rcases x with ⟨a | b, hx⟩ <;> rfl
      right_inv := fun x ↦ by rcases x with a | ⟨b, hb⟩ <;> rfl }
  have hsub : (digraphLaplacian D w).submatrix (fun x : {y : V₁ ⊕ V₂ // y ≠ Sum.inr v} ↦ x.1)
      (fun x : {y : V₁ ⊕ V₂ // y ≠ Sum.inr v} ↦ x.1) =
      ((Matrix.fromBlocks L₁ (-B) (-C) L₂).submatrix
        (Sum.elim Sum.inl (Sum.inr ∘ σ)) (Sum.elim Sum.inl (Sum.inr ∘ σ))).submatrix e e := by
    rw [hL]
    ext x y
    rcases x with ⟨a | b, hx⟩ <;> rcases y with ⟨c | d, hy⟩ <;> rfl
  rw [← det_submatrix_digraphLaplacian_same D w (Sum.inr v), hsub,
    Matrix.det_submatrix_equiv_self e]
  have hdet := det_fromBlocks_submatrix_inr L₁ (-B) (-C) L₂ σ σ
  change ((Matrix.fromBlocks L₁ (-B) (-C) L₂).submatrix
      (Sum.elim Sum.inl (Sum.inr ∘ σ)) (Sum.elim Sum.inl (Sum.inr ∘ σ))).det =
    L₁.det * ((L₂ - (-C) * L₁⁻¹ * (-B)).submatrix σ σ).det at hdet
  have hneg : L₂ - (-C) * L₁⁻¹ * (-B) = L₂ - C * L₁⁻¹ * B := by
    simp [Matrix.neg_mul, Matrix.mul_neg]
  rw [hdet, hneg, ← hG₂, det_submatrix_digraphLaplacian_same]

/-- General Schur complement spanning tree identity: for any weighted digraph `(D, w)` on
`V₁ ⊕ V₂` whose Laplacian has block form `fromBlocks L₁ (-B) (-C) L₂` with nonsingular `L₁, L₂`
and any weighted digraphs `(G₁, w₁)`, `(G₂, w₂)` realizing the Schur complements
`S₁ = L₁ - B * L₂⁻¹ * C` and `S₂ = L₂ - C * L₁⁻¹ * B`,
`d_u(D) t_u(G₁) - ∑ v ∈ V₁, W(inl v, inl u) t_v(G₁)` equals
`(det L₁ / det L₂) ∑ v ∈ V₂, W(inr v, inl u) t_v(G₂)`. -/
theorem sec5_general_spanningTree_identity [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Field K]
    (D : Digraph (V₁ ⊕ V₂)) (w : DigraphArc D → K)
    {L₁ : Matrix V₁ V₁ K} {B : Matrix V₁ V₂ K} {C : Matrix V₂ V₁ K} {L₂ : Matrix V₂ V₂ K}
    (hL : digraphLaplacian D w = Matrix.fromBlocks L₁ (-B) (-C) L₂)
    (hL₁ : L₁.det ≠ 0) (hL₂ : L₂.det ≠ 0)
    {G₁ : Digraph V₁} {w₁ : DigraphArc G₁ → K}
    {G₂ : Digraph V₂} {w₂ : DigraphArc G₂ → K}
    (hG₁ : digraphLaplacian G₁ w₁ = L₁ - B * L₂⁻¹ * C)
    (hG₂ : digraphLaplacian G₂ w₂ = L₂ - C * L₁⁻¹ * B) (u : V₁) :
    weightedOutDeg D w (Sum.inl u) * weightedTreeEnumerator G₁ w₁ u -
        ∑ v : V₁, edgeWeightMatrix D w (Sum.inl v) (Sum.inl u) *
          weightedTreeEnumerator G₁ w₁ v =
      (L₁.det / L₂.det) *
        ∑ v : V₂, edgeWeightMatrix D w (Sum.inr v) (Sum.inl u) *
          weightedTreeEnumerator G₂ w₂ v := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl u⟩
  have hker := congrFun (vecMul_digraphLaplacian_weightedTreeEnumerator D w) (Sum.inl u)
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hker
  have hinl : ∀ v : V₁, weightedTreeEnumerator D w (Sum.inl v) =
      L₂.det * weightedTreeEnumerator G₁ w₁ v :=
    weightedTreeEnumerator_schur_inl hL hL₂ hG₁
  have hinr : ∀ v : V₂, weightedTreeEnumerator D w (Sum.inr v) =
      L₁.det * weightedTreeEnumerator G₂ w₂ v :=
    weightedTreeEnumerator_schur_inr hL hL₁ hG₂
  have hsum1 : (∑ v : V₁, weightedTreeEnumerator D w (Sum.inl v) *
        digraphLaplacian D w (Sum.inl v) (Sum.inl u)) =
      L₂.det * (weightedOutDeg D w (Sum.inl u) * weightedTreeEnumerator G₁ w₁ u -
        ∑ v : V₁, edgeWeightMatrix D w (Sum.inl v) (Sum.inl u) *
          weightedTreeEnumerator G₁ w₁ v) := by
    have hsplit : (∑ v : V₁, weightedTreeEnumerator G₁ w₁ v *
          digraphLaplacian D w (Sum.inl v) (Sum.inl u)) =
        weightedOutDeg D w (Sum.inl u) * weightedTreeEnumerator G₁ w₁ u -
          ∑ v : V₁, edgeWeightMatrix D w (Sum.inl v) (Sum.inl u) *
            weightedTreeEnumerator G₁ w₁ v := by
      have hterm : ∀ v : V₁, weightedTreeEnumerator G₁ w₁ v *
            digraphLaplacian D w (Sum.inl v) (Sum.inl u) =
          (if v = u then weightedOutDeg D w (Sum.inl u) * weightedTreeEnumerator G₁ w₁ u else 0) -
            edgeWeightMatrix D w (Sum.inl v) (Sum.inl u) *
              weightedTreeEnumerator G₁ w₁ v := fun v ↦ by
        by_cases hvu : v = u
        · subst hvu
          rw [digraphLaplacian_apply_same]
          simp only [↓reduceIte]
          ring
        · have hne : (Sum.inl v : V₁ ⊕ V₂) ≠ Sum.inl u := fun h ↦ hvu (Sum.inl.inj h)
          rw [digraphLaplacian_apply_of_ne _ _ hne]
          simp only [hvu, ↓reduceIte]
          ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc (∑ v : V₁, weightedTreeEnumerator D w (Sum.inl v) *
            digraphLaplacian D w (Sum.inl v) (Sum.inl u))
        = ∑ v : V₁, L₂.det * (weightedTreeEnumerator G₁ w₁ v *
            digraphLaplacian D w (Sum.inl v) (Sum.inl u)) := by
          refine Finset.sum_congr rfl fun v _ ↦ by rw [hinl v, mul_assoc]
      _ = L₂.det * ∑ v : V₁, weightedTreeEnumerator G₁ w₁ v *
            digraphLaplacian D w (Sum.inl v) (Sum.inl u) := (Finset.mul_sum _ _ _).symm
      _ = L₂.det * (weightedOutDeg D w (Sum.inl u) * weightedTreeEnumerator G₁ w₁ u -
            ∑ v : V₁, edgeWeightMatrix D w (Sum.inl v) (Sum.inl u) *
              weightedTreeEnumerator G₁ w₁ v) := by rw [hsplit]
  have hsum2 : (∑ v : V₂, weightedTreeEnumerator D w (Sum.inr v) *
        digraphLaplacian D w (Sum.inr v) (Sum.inl u)) =
      -(L₁.det * ∑ v : V₂, edgeWeightMatrix D w (Sum.inr v) (Sum.inl u) *
          weightedTreeEnumerator G₂ w₂ v) := by
    have hterm : ∀ v : V₂, weightedTreeEnumerator D w (Sum.inr v) *
          digraphLaplacian D w (Sum.inr v) (Sum.inl u) =
        -(L₁.det * (edgeWeightMatrix D w (Sum.inr v) (Sum.inl u) *
          weightedTreeEnumerator G₂ w₂ v)) := fun v ↦ by
      rw [hinr v, digraphLaplacian_apply_of_ne _ _ (by simp)]
      ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [hsum1, hsum2] at hker
  have hbal := eq_of_add_neg_eq_zero hker
  calc weightedOutDeg D w (Sum.inl u) * weightedTreeEnumerator G₁ w₁ u -
        ∑ v : V₁, edgeWeightMatrix D w (Sum.inl v) (Sum.inl u) * weightedTreeEnumerator G₁ w₁ v
      = (L₂.det)⁻¹ * (L₂.det * (weightedOutDeg D w (Sum.inl u) * weightedTreeEnumerator G₁ w₁ u -
          ∑ v : V₁, edgeWeightMatrix D w (Sum.inl v) (Sum.inl u) *
            weightedTreeEnumerator G₁ w₁ v)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hL₂, one_mul]
    _ = (L₂.det)⁻¹ * (L₁.det * ∑ v : V₂, edgeWeightMatrix D w (Sum.inr v) (Sum.inl u) *
          weightedTreeEnumerator G₂ w₂ v) := by rw [hbal]
    _ = (L₁.det / L₂.det) * ∑ v : V₂, edgeWeightMatrix D w (Sum.inr v) (Sum.inl u) *
          weightedTreeEnumerator G₂ w₂ v := by rw [div_eq_mul_inv]; ring

/-- Canonical realization of the general Schur complement spanning tree identity using
`(schurGraph S₁, schurWeights S₁)` and `(schurGraph S₂, schurWeights S₂)`, requiring no external
existence hypothesis on `G₁, G₂`. -/
theorem sec5_general_spanningTree_identity_schurGraph [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Field K]
    (D : Digraph (V₁ ⊕ V₂)) (w : DigraphArc D → K)
    {L₁ : Matrix V₁ V₁ K} {B : Matrix V₁ V₂ K} {C : Matrix V₂ V₁ K} {L₂ : Matrix V₂ V₂ K}
    (hL : digraphLaplacian D w = Matrix.fromBlocks L₁ (-B) (-C) L₂)
    (hL₁ : L₁.det ≠ 0) (hL₂ : L₂.det ≠ 0) (u : V₁) :
    let S₁ := L₁ - B * L₂⁻¹ * C
    let S₂ := L₂ - C * L₁⁻¹ * B
    weightedOutDeg D w (Sum.inl u) *
          weightedTreeEnumerator (schurGraph S₁) (schurWeights S₁) u -
        ∑ v : V₁, edgeWeightMatrix D w (Sum.inl v) (Sum.inl u) *
          weightedTreeEnumerator (schurGraph S₁) (schurWeights S₁) v =
      (L₁.det / L₂.det) *
        ∑ v : V₂, edgeWeightMatrix D w (Sum.inr v) (Sum.inl u) *
          weightedTreeEnumerator (schurGraph S₂) (schurWeights S₂) v := by
  have hrow : Matrix.fromBlocks L₁ (-B) (-C) L₂ *ᵥ 1 = 0 := by
    rw [← hL]
    ext x
    simpa [Matrix.mulVec, dotProduct] using sum_row_digraphLaplacian D w x
  have hG₁ := digraphLaplacian_schurGraph_of_mulVec _ (sum_row_schurComplement₁₁ hrow hL₂)
  have hG₂ := digraphLaplacian_schurGraph_of_mulVec _ (sum_row_schurComplement₂₂ hrow hL₁)
  exact sec5_general_spanningTree_identity D w hL hL₁ hL₂ hG₁ hG₂ u

end Section5

end Papers.arxiv_2307_01962
