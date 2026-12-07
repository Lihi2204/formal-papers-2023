module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Fleischmann, Guillermo A. Gamboa Q.,
   Karthik C. S., Josef Matějka, Jakub Petr, "On Steiner Trees of the Regular Simplex",
   arXiv:2312.01252, https://arxiv.org/abs/2312.01252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01252.Defs

import PaperLib.Geometry.Euclidean.SteinerTree.Interiority
import Papers.arxiv_2312_01252.SimplexFacesAndOrphan
import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Section 5.2: Point Splitting and the Tree-Doubling Construction

This module formalizes Section 5.2 (`arxiv.tex:560-652`) of Fleischmann, Gamboa, Karthik C. S.,
Matějka, and Petr, *On Steiner Trees of the Regular Simplex* (`arXiv:2312.01252`), proved under
standard Lean axioms:

* **Definition 5.3 (`arxiv.tex:562-564`)**: `splitPoint`;
* **Lemma 5.8 (`arxiv.tex:566-573`)**: angle invariance under `splitPoint`
  (`lem_5_11_angle_splitPoint`);
* **Definition 5.4 (`arxiv.tex:580-582`)**: `IsCandidateOptimalSteinerTree`;
* **Theorem 5.9 (`arxiv.tex:586-595`)**: `doubleSimplexTree`, producing a full,
  candidate-optimal Steiner tree on `regularSimplexTerminals (2 * d)` from any optimal (or
  doublable) Steiner tree on `regularSimplexTerminals d` (`3 ≤ d`).

Iterated doubling (Corollary 5.10, `iterateDoubleSimplexTree`) and Section 5.3 (`d = 2^k` explicit
coordinates, Conjecture 5.11, and Proposition 5.12) are formalized in
`Papers.arxiv_2312_01252.PowerOfTwoConstruction`.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_01252

open PaperLib PaperLib.EuclideanGeometry

/-! ### 1. Definition 5.3 (`splitPoint`) and Lemma 5.8 (`lem_5_11_angle_splitPoint`) -/

/-- **Definition 5.3 (`The Split of a Point`, `arxiv.tex:562-564`)**:
for `x ∈ ℝ^d`, `splitPoint x ∈ ℝ^{2d}` duplicates each coordinate divided by `2`:
`(x_0 / 2, x_0 / 2, …, x_{d-1} / 2, x_{d-1} / 2)`. -/
def splitPoint {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (2 * d)) :=
  (WithLp.equiv 2 (Fin (2 * d) → ℝ)).symm fun k ↦ x ⟨k.val / 2, by omega⟩ / 2

@[simp]
theorem splitPoint_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin (2 * d)) :
    splitPoint x k = x ⟨k.val / 2, by omega⟩ / 2 := by
  rfl

theorem splitPoint_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    splitPoint (x + y) = splitPoint x + splitPoint y := by
  ext k
  simp only [splitPoint_apply, PiLp.add_apply]
  ring

theorem splitPoint_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    splitPoint (x - y) = splitPoint x - splitPoint y := by
  ext k
  simp only [splitPoint_apply, PiLp.sub_apply]
  ring

theorem splitPoint_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    splitPoint (c • x) = c • splitPoint x := by
  ext k
  simp only [splitPoint_apply, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem splitPoint_zero (d : ℕ) : splitPoint (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext k
  simp [splitPoint_apply]

/-- Pairing equivalence `Fin d × Bool ≃ Fin (2 * d)` sending `(i, b)` to
`2 * i + (if b then 1 else 0)`. -/
def finPairEquiv (d : ℕ) : Fin d × Bool ≃ Fin (2 * d) where
  toFun p := ⟨2 * p.1.val + if p.2 then 1 else 0, by cases p.2 <;> dsimp <;> omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, decide (k.val % 2 = 1))
  left_inv p := by
    rcases p with ⟨i, b⟩
    ext
    · cases b <;> dsimp <;> omega
    · cases b <;> simp
  right_inv k := by
    ext
    dsimp
    by_cases h : k.val % 2 = 1 <;> simp [h] <;> omega

private lemma sum_fin_two_mul {d : ℕ} (f : Fin d → ℝ) :
    ∑ k : Fin (2 * d), f ⟨k.val / 2, by omega⟩ = ∑ i : Fin d, 2 * f i := by
  rw [← (finPairEquiv d).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  have h1 : (finPairEquiv d (i, true)).val / 2 = i.val := by dsimp [finPairEquiv]; omega
  have h0 : (finPairEquiv d (i, false)).val / 2 = i.val := by dsimp [finPairEquiv]; omega
  simp only [h1, h0, Fin.eta]
  ring

theorem sum_splitPoint {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin (2 * d), splitPoint x k = ∑ i : Fin d, x i := by
  simp only [splitPoint_apply]
  rw [sum_fin_two_mul (fun i ↦ x i / 2)]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem inner_splitPoint {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪splitPoint u, splitPoint v⟫ = (1 / 2 : ℝ) * ⟪u, v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  simp only [star_trivial, splitPoint_apply]
  have hrew : (fun k : Fin (2 * d) ↦
      (v ⟨k.val / 2, by omega⟩ / 2) * (u ⟨k.val / 2, by omega⟩ / 2)) =
      fun k : Fin (2 * d) ↦ (v ⟨k.val / 2, by omega⟩ * u ⟨k.val / 2, by omega⟩) / 4 := by
    ext k; ring
  rw [hrew, sum_fin_two_mul (fun i ↦ (v i * u i) / 4), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem norm_splitPoint {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖splitPoint u‖ = ‖u‖ / Real.sqrt 2 := by
  have hsq : ‖splitPoint u‖ ^ 2 = (‖u‖ / Real.sqrt 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_splitPoint, real_inner_self_eq_norm_sq, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp hsq

theorem dist_splitPoint {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dist (splitPoint x) (splitPoint y) = dist x y / Real.sqrt 2 := by
  rw [dist_eq_norm, ← splitPoint_sub, norm_splitPoint, ← dist_eq_norm]

theorem splitPoint_injective (d : ℕ) : Function.Injective (splitPoint (d := d)) := by
  intro x y h
  have hd : dist x y / Real.sqrt 2 = 0 := by rw [← dist_splitPoint, h, dist_self]
  exact dist_eq_zero.mp
    ((div_eq_zero_iff.mp hd).resolve_right (Real.sqrt_ne_zero'.mpr (by norm_num)))

theorem unitVec_splitPoint {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    unitVec (splitPoint x) (splitPoint y) = Real.sqrt 2 • splitPoint (unitVec x y) := by
  have hd_ne : dist x y ≠ 0 := (dist_pos.mpr hxy).ne'
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [unitVec_eq_smul_sub, unitVec_eq_smul_sub, ← splitPoint_sub, splitPoint_smul, smul_smul,
    dist_splitPoint x y]
  congr 1
  field_simp [hd_ne, hs2_ne]

/-- The split of `simplexVertex d i` is the midpoint of `simplexVertex (2 * d) (2i)` and
`simplexVertex (2 * d) (2i + 1)` (`arxiv.tex:610`). -/
theorem splitPoint_simplexVertex (d : ℕ) (i : Fin d) :
    splitPoint (simplexVertex d i) =
      (1 / 2 : ℝ) • (simplexVertex (2 * d) ⟨2 * i.val, by omega⟩ +
        simplexVertex (2 * d) ⟨2 * i.val + 1, by omega⟩) := by
  ext k
  simp only [splitPoint_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, simplexVertex_apply,
    Fin.ext_iff]
  split_ifs <;> first | omega | norm_num

/-- **Lemma 5.8 (`arxiv.tex:566-573`)**:
for any `x, y, z ∈ ℝ^d`, the angle `∠ (splitPoint x) (splitPoint y) (splitPoint z)` in `ℝ^{2d}`
equals `∠ x y z` in `ℝ^d`. -/
theorem lem_5_11_angle_splitPoint {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    ∠ (splitPoint x) (splitPoint y) (splitPoint z) = ∠ x y z := by
  by_cases hxy : y = x
  · subst hxy
    rw [_root_.EuclideanGeometry.angle, _root_.EuclideanGeometry.angle]
    simp [InnerProductGeometry.angle_zero_left]
  · by_cases hzy : y = z
    · subst hzy
      rw [_root_.EuclideanGeometry.angle, _root_.EuclideanGeometry.angle]
      simp [InnerProductGeometry.angle_zero_right]
    · have hxy' : splitPoint y ≠ splitPoint x := fun h ↦ hxy (splitPoint_injective d h)
      have hzy' : splitPoint y ≠ splitPoint z := fun h ↦ hzy (splitPoint_injective d h)
      have hcos : Real.cos (∠ (splitPoint x) (splitPoint y) (splitPoint z)) =
          Real.cos (∠ x y z) := by
        rw [← inner_unitVec_eq_cos_angle hxy' hzy', ← inner_unitVec_eq_cos_angle hxy hzy,
          unitVec_splitPoint hxy, unitVec_splitPoint hzy,
          real_inner_smul_left, real_inner_smul_right, inner_splitPoint]
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        rw [← mul_assoc, ← mul_assoc, hs2]
        ring
      rw [← Real.arccos_cos (_root_.EuclideanGeometry.angle_nonneg _ _ _)
          (_root_.EuclideanGeometry.angle_le_pi _ _ _),
        hcos,
        Real.arccos_cos (_root_.EuclideanGeometry.angle_nonneg _ _ _)
          (_root_.EuclideanGeometry.angle_le_pi _ _ _)]

/-! ### 2. Definition 5.4, Doubling Invariant, Theorem 5.9, and Corollary 5.10 -/

/-- **Definition 5.4 (`Candidate-Optimal Steiner Tree`, `arxiv.tex:580-582`)**:
each pair of edges incident to a common vertex includes an angle of at least `2π / 3` (`120°`),
and each Steiner point has degree `3`. -/
public abbrev IsCandidateOptimalSteinerTree {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (T : SteinerTree P) : Prop :=
  T.IsCandidateOptimal

/-- In any Steiner tree of `regularSimplexTerminals d` (`3 ≤ d`) whose terminals all have degree
`1`, any neighbor `s` of a terminal `ei` must be a Steiner point (`∉ regularSimplexTerminals d`). -/
private lemma notMem_terminals_of_adj_leaf {d : ℕ} (hd : 3 ≤ d)
    {T : SteinerTree (regularSimplexTerminals d)}
    (hleaf : ∀ p : ↥T.vertices, p.1 ∈ regularSimplexTerminals d → T.vertexDegree p = 1)
    {ei s : ↥T.vertices} (hei : ei.1 ∈ regularSimplexTerminals d)
    (hadj : T.graph.Adj ei s) :
    s.1 ∉ regularSimplexTerminals d := by
  classical
  intro hs_in
  have hdeg_e : (T.graph.neighborFinset ei).card = 1 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
    exact hleaf ei hei
  have hdeg_s : (T.graph.neighborFinset s).card = 1 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
    exact hleaf s hs_in
  have hN_e : T.graph.neighborFinset ei = {s} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨(T.graph.mem_neighborFinset _ _).mpr hadj, fun z hz ↦
      Finset.card_le_one_iff.mp hdeg_e.le hz ((T.graph.mem_neighborFinset _ _).mpr hadj)⟩
  have hN_s : T.graph.neighborFinset s = {ei} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨(T.graph.mem_neighborFinset _ _).mpr hadj.symm,
      fun z hz ↦
      Finset.card_le_one_iff.mp hdeg_s.le hz ((T.graph.mem_neighborFinset _ _).mpr hadj.symm)⟩
  have hstay : ∀ a b : ↥T.vertices, T.graph.Walk a b → (a = ei ∨ a = s) → (b = ei ∨ b = s) := by
    intro a b w ha
    induction w with
    | nil => exact ha
    | @cons z₁ z₂ _ hz₁₂ _ ih =>
      rcases ha with rfl | rfl
      · exact ih (Or.inr
          (Finset.mem_singleton.mp (hN_e ▸ (T.graph.mem_neighborFinset _ _).mpr hz₁₂)))
      · exact ih (Or.inl
          (Finset.mem_singleton.mp (hN_s ▸ (T.graph.mem_neighborFinset _ _).mpr hz₁₂)))
  have hsub : (Finset.univ : Finset ↥T.vertices) ⊆ {ei, s} := fun v _ ↦ by
    obtain ⟨wk⟩ := T.isTree.connected ei v
    rcases hstay ei v wk (Or.inl rfl) with rfl | rfl <;> simp
  have hcard_le := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.card_univ, Fintype.card_coe] at hcard_le
  have hP_le := Finset.card_le_card T.subset_vertices
  rw [card_regularSimplexTerminals] at hP_le
  omega

/-- Structural invariant preserved by the tree-doubling procedure of Theorem 5.9 and
Corollary 5.10 (`arxiv.tex:586-647`): `3 ≤ d`, `T.IsFull`, `T.IsCandidateOptimal`, and every edge
incident to a terminal has Euclidean length strictly greater than `1 / √3`. -/
structure IsDoublableSimplexTree {d : ℕ}
    (T : SteinerTree (regularSimplexTerminals d)) : Prop where
  /-- Dimension is at least `3`. -/
  three_le : 3 ≤ d
  /-- `T` has `d - 2` Steiner points (`2d - 2` total vertices). -/
  isFull : T.IsFull
  /-- `T` is candidate-optimal (`120°` angles and degree-`3` Steiner points). -/
  isCandidateOptimal : T.IsCandidateOptimal
  /-- Every edge incident to `simplexVertex d i` has length `> 1 / √3`. -/
  terminal_dist_gt : ∀ (i : Fin d) (s : ↥T.vertices),
    T.graph.Adj
      ⟨simplexVertex d i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩ s →
    1 / Real.sqrt 3 < dist (simplexVertex d i) (s : EuclideanSpace ℝ (Fin d))

/-- Every optimal Steiner tree `T` of the regular `d`-simplex (`3 ≤ d`) satisfies
`IsDoublableSimplexTree T` (by Corollary 5.3 and Theorem 5.6). -/
theorem isDoublableSimplexTree_of_isOptimal {d : ℕ} (hd : 3 ≤ d)
    (T : SteinerTree (regularSimplexTerminals d)) (hopt : T.IsOptimal) :
    IsDoublableSimplexTree T := by
  have hP_ne := regularSimplexTerminals_nonempty (d := d) (by omega)
  obtain ⟨hleaf, hfull⟩ := cor_5_5_terminals_are_leaves (by omega) T hopt
  refine ⟨hd, hfull, hopt.isCandidateOptimal hP_ne, fun i s hadj ↦ ?_⟩
  let ei : ↥T.vertices :=
    ⟨simplexVertex d i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩
  have hei_P : ei.1 ∈ regularSimplexTerminals d := simplexVertex_mem_regularSimplexTerminals d i
  have hsP := notMem_terminals_of_adj_leaf hd hleaf hei_P hadj
  have hgt := thm_5_8_terminal_steiner_dist_gt_inv_sqrt_three T hopt (p := ei) (s := s)
    hei_P hsP hadj
  rwa [dist_comm] at hgt

namespace IsDoublableSimplexTree

/-- Every terminal `p ∈ regularSimplexTerminals d` has degree `1` in a doublable tree `T`. -/
theorem terminal_vertexDegree_eq_one {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) {p : ↥T.vertices}
    (hp : p.1 ∈ regularSimplexTerminals d) :
    T.vertexDegree p = 1 :=
  (T.isFull_iff_forall_terminal_vertexDegree_eq_one
    (by rw [card_regularSimplexTerminals]; have := hT.three_le; omega)
    hT.isCandidateOptimal.2).mp hT.isFull p hp

/-- Existence and uniqueness of the neighbor `s_i` of terminal `e_i` in `T`, which is necessarily a
Steiner point (`∉ regularSimplexTerminals d`). -/
theorem existsUnique_steiner_neighbor {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) (i : Fin d) :
    ∃! s : ↥T.vertices,
      T.graph.Adj
        ⟨simplexVertex d i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩ s ∧
      s.1 ∉ regularSimplexTerminals d := by
  classical
  let ei : ↥T.vertices :=
    ⟨simplexVertex d i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩
  have hdeg1 : (T.graph.neighborFinset ei).card = 1 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
    exact hT.terminal_vertexDegree_eq_one (simplexVertex_mem_regularSimplexTerminals d i)
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hdeg1
  have hadj : T.graph.Adj ei s :=
    (T.graph.mem_neighborFinset _ _).mp (hs_eq ▸ Finset.mem_singleton_self s)
  have hsP := notMem_terminals_of_adj_leaf hT.three_le
    (fun _ hp ↦ hT.terminal_vertexDegree_eq_one hp)
    (simplexVertex_mem_regularSimplexTerminals d i) hadj
  refine ⟨s, ⟨hadj, hsP⟩, fun z ⟨hz_adj, _⟩ ↦ ?_⟩
  exact Finset.mem_singleton.mp (hs_eq ▸ (T.graph.mem_neighborFinset _ _).mpr hz_adj)

/-- The unique Steiner point `s_i : ↥T.steinerPoints` adjacent to `simplexVertex d i` in `T`. -/
def steinerNeighbor {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) (i : Fin d) : ↥T.steinerPoints :=
  let s := (hT.existsUnique_steiner_neighbor i).choose
  ⟨(s : _), T.mem_steinerPoints.mpr ⟨s.2, (hT.existsUnique_steiner_neighbor i).choose_spec.1.2⟩⟩

theorem adj_steinerNeighbor {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) (i : Fin d) :
    T.graph.Adj
      ⟨simplexVertex d i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩
      ⟨(hT.steinerNeighbor i : _), (T.mem_steinerPoints.mp (hT.steinerNeighbor i).2).1⟩ :=
  (hT.existsUnique_steiner_neighbor i).choose_spec.1.1

theorem eq_steinerNeighbor_of_adj {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) {i : Fin d} {z : ↥T.vertices}
    (hadj : T.graph.Adj
      ⟨simplexVertex d i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩ z) :
    z = ⟨(hT.steinerNeighbor i : _), (T.mem_steinerPoints.mp (hT.steinerNeighbor i).2).1⟩ := by
  classical
  let ei : ↥T.vertices :=
    ⟨simplexVertex d i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩
  have hdeg1 : (T.graph.neighborFinset ei).card = 1 := by
    rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
    exact hT.terminal_vertexDegree_eq_one (simplexVertex_mem_regularSimplexTerminals d i)
  exact Finset.card_le_one_iff.mp hdeg1.le
    ((T.graph.mem_neighborFinset _ _).mpr hadj)
    ((T.graph.mem_neighborFinset _ _).mpr (hT.adj_steinerNeighbor i))

theorem dist_steinerNeighbor_gt {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) (i : Fin d) :
    1 / Real.sqrt 3 < dist (simplexVertex d i) (hT.steinerNeighbor i : _) :=
  hT.terminal_dist_gt i _ (hT.adj_steinerNeighbor i)

/-- Every Steiner point `s ∈ T.steinerPoints` has strictly positive coordinates `< 1` summing to
`1`. -/
theorem steiner_coords_pos_and_sum {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) (s : ↥T.steinerPoints) :
    (∀ j : Fin d, 0 < (s : EuclideanSpace ℝ (Fin d)) j) ∧
      (∀ j : Fin d, (s : EuclideanSpace ℝ (Fin d)) j < 1) ∧
      ∑ j : Fin d, (s : EuclideanSpace ℝ (Fin d)) j = 1 := by
  have hsV : s.1 ∈ T.vertices := (T.mem_steinerPoints.mp s.2).1
  have hsP : s.1 ∉ regularSimplexTerminals d := (T.mem_steinerPoints.mp s.2).2
  obtain ⟨w, hw_pos, hw_sum, hw_eq⟩ :=
    T.exists_pos_weights_of_isFull hT.isFull hT.isCandidateOptimal (s := ⟨s.1, hsV⟩) hsP
  rw [regularSimplexTerminals_eq_image,
    Finset.sum_image (fun _ _ _ _ h ↦ simplexVertex_injective d h)] at hw_sum
  conv at hw_eq =>
    lhs
    rw [regularSimplexTerminals_eq_image,
      Finset.sum_image (fun _ _ _ _ h ↦ simplexVertex_injective d h)]
  have hcoord : ∀ j : Fin d, (s : EuclideanSpace ℝ (Fin d)) j = w (simplexVertex d j) := fun j ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ (WithLp.ofLp z) j) hw_eq.symm
    rw [WithLp.ofLp_sum, Finset.sum_apply] at h1
    simpa [PiLp.smul_apply, simplexVertex_apply] using h1
  have hpos : ∀ j : Fin d, 0 < (s : EuclideanSpace ℝ (Fin d)) j := fun j ↦
    hcoord j ▸ hw_pos _ (simplexVertex_mem_regularSimplexTerminals d j)
  have hsum : ∑ j : Fin d, (s : EuclideanSpace ℝ (Fin d)) j = 1 := by
    simp_rw [hcoord]; exact hw_sum
  refine ⟨hpos, fun j ↦ ?_, hsum⟩
  have hd3 := hT.three_le
  obtain ⟨m, hm_ne⟩ : ∃ m : Fin d, m ≠ j := by
    by_cases hj0 : j.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    · exact ⟨⟨0, by omega⟩, fun h ↦ hj0 (congrArg Fin.val h).symm⟩
  have hpair : s.1 m + s.1 j ≤ ∑ k : Fin d, s.1 k := by
    rw [← Finset.sum_pair hm_ne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ (hpos k).le
  linarith [hpos m]

/-- Discrete harmonic maximum principle on `V(T) \ {e_i}`: every vertex `u ≠ e_i` of `T` has `i`-th
coordinate at most `(hT.steinerNeighbor i : _) i`. -/
theorem coord_le_steinerNeighbor {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) (i : Fin d) {u : ↥T.vertices}
    (hu : u ≠ ⟨simplexVertex d i,
      T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩) :
    (u : EuclideanSpace ℝ (Fin d)) i ≤ (hT.steinerNeighbor i : EuclideanSpace ℝ (Fin d)) i := by
  classical
  let ei : ↥T.vertices :=
    ⟨simplexVertex d i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩
  let si : ↥T.vertices :=
    ⟨(hT.steinerNeighbor i : _), (T.mem_steinerPoints.mp (hT.steinerNeighbor i).2).1⟩
  let S : Finset ↥T.vertices := Finset.univ.erase ei
  have hsi_S : si ∈ S := Finset.mem_erase.mpr
    ⟨fun h ↦ (T.mem_steinerPoints.mp (hT.steinerNeighbor i).2).2
      (congrArg Subtype.val h ▸ simplexVertex_mem_regularSimplexTerminals d i), Finset.mem_univ _⟩
  have hu_S : u ∈ S := Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
  let M : ℝ := S.sup' ⟨si, hsi_S⟩ (fun z ↦ (z : EuclideanSpace ℝ (Fin d)) i)
  have hu_le_M : (u : EuclideanSpace ℝ (Fin d)) i ≤ M :=
    Finset.le_sup' (fun z : ↥T.vertices ↦ (z : EuclideanSpace ℝ (Fin d)) i) hu_S
  have hsi_pos : 0 < (si : EuclideanSpace ℝ (Fin d)) i :=
    (hT.steiner_coords_pos_and_sum (hT.steinerNeighbor i)).1 i
  have hM_pos : 0 < M := hsi_pos.trans_le
    (Finset.le_sup' (fun z : ↥T.vertices ↦ (z : EuclideanSpace ℝ (Fin d)) i) hsi_S)
  let MaxSet : Finset ↥T.vertices := S.filter fun z ↦ (z : EuclideanSpace ℝ (Fin d)) i = M
  have hMax_ne : MaxSet.Nonempty := by
    obtain ⟨z₀, hz₀_S, hz₀_eq⟩ :=
      Finset.exists_mem_eq_sup' ⟨si, hsi_S⟩ (fun z : ↥T.vertices ↦ (z : EuclideanSpace ℝ (Fin d)) i)
    exact ⟨z₀, Finset.mem_filter.mpr ⟨hz₀_S, hz₀_eq.symm⟩⟩
  obtain ⟨u₀, hu₀_max, hu₀_min⟩ := MaxSet.exists_min_image (fun z ↦ T.graph.dist si z) hMax_ne
  obtain ⟨hu₀_S, hu₀_eq⟩ := Finset.mem_filter.mp hu₀_max
  have hu₀_notP : u₀.1 ∉ regularSimplexTerminals d := by
    intro hP
    obtain ⟨j, hj⟩ := mem_regularSimplexTerminals_iff.mp hP
    have hji : j ≠ i := fun h ↦
      (Finset.mem_erase.mp hu₀_S).1 (Subtype.ext (hj.symm.trans (congrArg (simplexVertex d) h)))
    have h0 : (u₀ : EuclideanSpace ℝ (Fin d)) i = 0 := by
      rw [← hj, simplexVertex_apply]
      simp only [hji.symm, ↓reduceIte]
    linarith
  have hu₀_eq_si : u₀ = si := by
    by_contra hne
    obtain ⟨p, hp_len⟩ := T.isTree.connected.exists_walk_length_eq_dist u₀ si
    cases p with
    | nil => exact hne rfl
    | @cons _ w _ hadj_uw rest =>
      have hw_dist : T.graph.dist si w < T.graph.dist si u₀ := by
        rw [show T.graph.dist si w = T.graph.dist w si from T.graph.dist_comm,
          show T.graph.dist si u₀ = T.graph.dist u₀ si from T.graph.dist_comm, ← hp_len]
        simp only [_root_.SimpleGraph.Walk.length_cons]
        have := _root_.SimpleGraph.dist_le rest
        omega
      have hnbr_S : ∀ z : ↥T.vertices, T.graph.Adj u₀ z → z ∈ S := fun z huz ↦
        Finset.mem_erase.mpr ⟨fun h ↦ by
          have hadj_ei : T.graph.Adj ei u₀ := h ▸ huz.symm
          exact hne (hT.eq_steinerNeighbor_of_adj hadj_ei),
          Finset.mem_univ _⟩
      obtain ⟨α, hα_pos, hα_zero, hα_sum, hα_eq⟩ :=
        T.exists_pos_neighbor_combo_of_isCandidateOptimal hT.isCandidateOptimal hu₀_notP
      have hcoord_eq : ∑ z : ↥T.vertices, α z * (z : EuclideanSpace ℝ (Fin d)) i = M := by
        have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ (WithLp.ofLp x) i) hα_eq
        rw [WithLp.ofLp_sum, Finset.sum_apply] at h1
        simpa [PiLp.smul_apply, hu₀_eq] using h1
      have hterm_le : ∀ z : ↥T.vertices, α z * (z : EuclideanSpace ℝ (Fin d)) i ≤ α z * M := by
        intro z
        by_cases hadj : T.graph.Adj u₀ z
        · exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun v : ↥T.vertices ↦ (v : EuclideanSpace ℝ (Fin d)) i)
              (hnbr_S z hadj))
            (hα_pos z hadj).le
        · rw [hα_zero z hadj, zero_mul, zero_mul]
      have hw_M : (w : EuclideanSpace ℝ (Fin d)) i = M := by
        by_contra hw_ne
        have hw_lt : (w : EuclideanSpace ℝ (Fin d)) i < M := lt_of_le_of_ne
          (Finset.le_sup' (fun v : ↥T.vertices ↦ (v : EuclideanSpace ℝ (Fin d)) i)
            (hnbr_S w hadj_uw)) hw_ne
        have hsum_lt : ∑ z : ↥T.vertices, α z * (z : EuclideanSpace ℝ (Fin d)) i <
            ∑ z : ↥T.vertices, α z * M :=
          Finset.sum_lt_sum (fun z _ ↦ hterm_le z)
            ⟨w, Finset.mem_univ w, mul_lt_mul_of_pos_left hw_lt (hα_pos w hadj_uw)⟩
        rw [← Finset.sum_mul, hα_sum, one_mul, hcoord_eq] at hsum_lt
        exact lt_irrefl M hsum_lt
      have hw_max : w ∈ MaxSet := Finset.mem_filter.mpr ⟨hnbr_S w hadj_uw, hw_M⟩
      have hmin_le := hu₀_min w hw_max
      omega
  have hval_eq : (u₀ : EuclideanSpace ℝ (Fin d)) i =
      (hT.steinerNeighbor i : EuclideanSpace ℝ (Fin d)) i :=
    congrArg (fun v : ↥T.vertices ↦ (v : EuclideanSpace ℝ (Fin d)) i) hu₀_eq_si
  linarith

/-- Pre-split point `y_i = (1 - t_i) • e_i + t_i • s_i ∈ ℝ^d` whose split is the new Fermat Steiner
point `x_i ∈ ℝ^{2d}` (`t_i = (1 / √3) / dist e_i s_i ∈ (0, 1)`). -/
@[expose]
def fermatPreimage {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  let t : ℝ := (1 / Real.sqrt 3) / dist (simplexVertex d i) (hT.steinerNeighbor i : _)
  (1 - t) • simplexVertex d i + t • (hT.steinerNeighbor i : EuclideanSpace ℝ (Fin d))

/-- New Fermat Steiner point `x_i = splitPoint (fermatPreimage hT i) ∈ ℝ^{2d}` added for terminal
`i : Fin d` in Step 3 of Theorem 5.9 (`arxiv.tex:592`). -/
@[expose]
def doubledFermatPoint {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) (i : Fin d) : EuclideanSpace ℝ (Fin (2 * d)) :=
  splitPoint (hT.fermatPreimage i)

/-- Explicit Fermat-point geometry for `doubledFermatPoint hT i` (`arxiv.tex:610-629`):
`x_i = c_i + (1 / √6) • unitVec c_i s'_i`, `dist e_{2i} x_i = dist e_{2i+1} x_i = √(2 / 3)`,
`dist x_i s'_i = dist e_i s_i / √2 - 1 / √6`, unit vectors from `x_i` to `e_{2i}`, `e_{2i+1}`,
`s'_i` sum to `0` (`IsFermatPoint`), and `unitVec s'_i x_i = unitVec s'_i c_i`. -/
theorem doubledFermatPoint_geometry {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) (i : Fin d) :
    let a := simplexVertex (2 * d) ⟨2 * i.val, by omega⟩
    let b := simplexVertex (2 * d) ⟨2 * i.val + 1, by omega⟩
    let c := splitPoint (simplexVertex d i)
    let s' := splitPoint (hT.steinerNeighbor i : EuclideanSpace ℝ (Fin d))
    let x := hT.doubledFermatPoint i
    x = c + (1 / Real.sqrt 6) • unitVec c s' ∧
    dist a x = Real.sqrt (2 / 3) ∧
    dist b x = Real.sqrt (2 / 3) ∧
    dist x s' = dist (simplexVertex d i) (hT.steinerNeighbor i : _) / Real.sqrt 2 -
      1 / Real.sqrt 6 ∧
    unitVec x a + unitVec x b + unitVec x s' = 0 ∧
    IsFermatPoint ![a, b, s'] x ∧
    unitVec s' x = unitVec s' c := by
  intro a b c s' x
  let L : ℝ := dist (simplexVertex d i) (hT.steinerNeighbor i : _)
  have hL_gt : 1 / Real.sqrt 3 < L := hT.dist_steinerNeighbor_gt i
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hL_pos : 0 < L := (div_pos one_pos hs3_pos).trans hL_gt
  let t : ℝ := (1 / Real.sqrt 3) / L
  have ht_pos : 0 < t := div_pos (div_pos one_pos hs3_pos) hL_pos
  have ht_lt1 : t < 1 := (div_lt_one hL_pos).mpr hL_gt
  have hcs'_dist : dist c s' = L / Real.sqrt 2 := dist_splitPoint _ _
  have hcs'_gt : 1 / Real.sqrt 6 < dist c s' := by
    rw [hcs'_dist, hs6_eq]
    calc 1 / (Real.sqrt 2 * Real.sqrt 3) = (1 / Real.sqrt 3) / Real.sqrt 2 := by ring
      _ < L / Real.sqrt 2 := div_lt_div_of_pos_right hL_gt hs2_pos
  have hcs'_pos : 0 < dist c s' := (div_pos one_pos hs6_pos).trans hcs'_gt
  have hx_eq_t : x = c + t • (s' - c) := by
    change splitPoint ((1 - t) • simplexVertex d i +
      t • (hT.steinerNeighbor i : EuclideanSpace ℝ (Fin d))) = _
    rw [splitPoint_add, splitPoint_smul, splitPoint_smul]
    dsimp only [c, s']
    module
  have ht_unit : t • (s' - c) = (1 / Real.sqrt 6) • unitVec c s' := by
    rw [unitVec_eq_smul_sub, smul_smul, hcs'_dist]
    congr 1
    dsimp [t]
    rw [hs6_eq]
    field_simp [hL_pos.ne', hs2_pos.ne', hs3_pos.ne']
  have hx_eq : x = c + (1 / Real.sqrt 6) • unitVec c s' := by
    rw [hx_eq_t, ht_unit]
  let u := unitVec c s'
  have hu_norm : ‖u‖ = 1 := norm_unitVec (dist_pos.mp hcs'_pos)
  have hab_ne : (⟨2 * i.val, by omega⟩ : Fin (2 * d)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  have hab_dist : ‖a - b‖ = Real.sqrt 2 := by
    rw [← dist_eq_norm]; exact dist_simplexVertex_of_ne hab_ne
  have hc_mid : c = (1 / 2 : ℝ) • (a + b) := splitPoint_simplexVertex d i
  have hac : a - c = (1 / 2 : ℝ) • (a - b) := by rw [hc_mid]; module
  have hbc : b - c = -(1 / 2 : ℝ) • (a - b) := by rw [hc_mid]; module
  have hip_ab_u : ⟪a - b, u⟫ = 0 := by
    have hip_split : ∀ z : EuclideanSpace ℝ (Fin d), ⟪a - b, splitPoint z⟫ = 0 := fun z ↦ by
      rw [inner_sub_left]
      dsimp [a, b]
      rw [simplexVertex_eq_single, simplexVertex_eq_single, EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_left, splitPoint_apply, splitPoint_apply]
      have h1 : (2 * i.val) / 2 = i.val := by omega
      have h2 : (2 * i.val + 1) / 2 = i.val := by omega
      simp only [h1, h2, sub_self]
    dsimp only [u]
    rw [unitVec_eq_smul_sub, real_inner_smul_right, ← splitPoint_sub, hip_split, mul_zero]
  have hax_vec : a - x = (1 / 2 : ℝ) • (a - b) - (1 / Real.sqrt 6) • u := by
    rw [show a - x = (a - c) - (x - c) by abel, hac, hx_eq, add_sub_cancel_left]
  have hbx_vec : b - x = -(1 / 2 : ℝ) • (a - b) - (1 / Real.sqrt 6) • u := by
    rw [show b - x = (b - c) - (x - c) by abel, hbc, hx_eq, add_sub_cancel_left]
  have hdist_pm : ∀ r : ℝ, |r| = 1 / 2 →
      ‖r • (a - b) - (1 / Real.sqrt 6) • u‖ = Real.sqrt (2 / 3) := fun r hr ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    congr 1
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs r, hr, hab_dist, hu_norm,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 6),
      real_inner_smul_left, real_inner_smul_right, hip_ab_u, mul_one, mul_pow, div_pow, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hdist_ax : dist a x = Real.sqrt (2 / 3) := by
    rw [dist_eq_norm, hax_vec]; exact hdist_pm (1 / 2) (by norm_num)
  have hdist_bx : dist b x = Real.sqrt (2 / 3) := by
    rw [dist_eq_norm, hbx_vec]; exact hdist_pm (-(1 / 2)) (by norm_num)
  have hs'x_vec : s' - x = (dist c s' - 1 / Real.sqrt 6) • u := by
    have hs'c : s' - c = dist c s' • u := by
      simp only [u, unitVec_eq_smul_sub, smul_smul, mul_inv_cancel₀ hcs'_pos.ne', one_smul]
    calc s' - x = (s' - c) - (x - c) := by abel
      _ = (dist c s' - 1 / Real.sqrt 6) • u := by
          rw [hs'c, hx_eq, add_sub_cancel_left]; module
  have hrem_pos : 0 < dist c s' - 1 / Real.sqrt 6 := sub_pos.mpr hcs'_gt
  have hdist_xs' : dist x s' = L / Real.sqrt 2 - 1 / Real.sqrt 6 := by
    rw [dist_comm, dist_eq_norm, hs'x_vec, norm_smul, Real.norm_of_nonneg hrem_pos.le, hu_norm,
      mul_one, hcs'_dist]
  have hux_s' : unitVec x s' = u := by
    rw [unitVec_eq_smul_sub, hs'x_vec, hdist_xs', ← hcs'_dist,
      smul_smul, inv_mul_cancel₀ hrem_pos.ne', one_smul]
  have hs23_pos : 0 < Real.sqrt (2 / 3) := Real.sqrt_pos.mpr (by norm_num)
  have hsum_u0 : unitVec x a + unitVec x b + unitVec x s' = 0 := by
    rw [unitVec_eq_smul_sub x a, unitVec_eq_smul_sub x b,
      dist_comm x a, dist_comm x b, hdist_ax, hdist_bx,
      hax_vec, hbx_vec, hux_s', ← smul_add]
    have hadd : ((1 / 2 : ℝ) • (a - b) - (1 / Real.sqrt 6) • u) +
        (-(1 / 2 : ℝ) • (a - b) - (1 / Real.sqrt 6) • u) = -((2 / Real.sqrt 6) • u) := by module
    rw [hadd, smul_neg, smul_smul]
    have hcoeff : (Real.sqrt (2 / 3))⁻¹ * (2 / Real.sqrt 6) = 1 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), hs6_eq]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs2_pos.ne', hs3_pos.ne']
      linarith
    rw [hcoeff, one_smul, neg_add_cancel]
  have hnot_range : x ∉ Set.range ![a, b, s'] := by
    rintro ⟨idx, hidx⟩
    fin_cases idx
    · dsimp at hidx; have : dist a x = 0 := by rw [← hidx, dist_self]
      linarith
    · dsimp at hidx; have : dist b x = 0 := by rw [← hidx, dist_self]
      linarith
    · dsimp at hidx; have : dist x s' = 0 := by rw [← hidx, dist_self]
      linarith [hrem_pos, hdist_xs', hcs'_dist]
  have hfermat : IsFermatPoint ![a, b, s'] x := by
    rw [isFermatPoint_iff_sum_unitVec_eq_zero hnot_range, Fin.sum_univ_three]
    exact hsum_u0
  have hus'_x : unitVec s' x = unitVec s' c := by
    have hxs'_eq : x - s' = (1 - t) • (c - s') := by rw [hx_eq_t]; module
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hdist_rel : dist x s' = (1 - t) * dist c s' := by
      rw [dist_eq_norm, hxs'_eq, norm_smul, Real.norm_of_nonneg h1t_pos.le, ← dist_eq_norm]
    rw [unitVec_eq_smul_sub, unitVec_eq_smul_sub, hxs'_eq, dist_comm s' x, dist_comm s' c,
      hdist_rel, smul_smul]
    congr 1
    field_simp [h1t_pos.ne', hcs'_pos.ne']
  exact ⟨hx_eq, hdist_ax, hdist_bx, hdist_xs', hsum_u0, hfermat, hus'_x⟩

private lemma dist_simplexVertex_doubledFermatPoint {d : ℕ}
    {T : SteinerTree (regularSimplexTerminals d)} (hT : IsDoublableSimplexTree T)
    (k : Fin (2 * d)) :
    dist (simplexVertex (2 * d) k) (hT.doubledFermatPoint ⟨k.val / 2, by omega⟩) =
      Real.sqrt (2 / 3) := by
  rcases Nat.mod_two_eq_zero_or_one k.val with h0 | h1
  · conv_lhs => arg 1; rw [show k = ⟨2 * (k.val / 2), by omega⟩ by ext; dsimp; omega]
    exact (hT.doubledFermatPoint_geometry ⟨k.val / 2, by omega⟩).2.1
  · conv_lhs => arg 1; rw [show k = ⟨2 * (k.val / 2) + 1, by omega⟩ by ext; dsimp; omega]
    exact (hT.doubledFermatPoint_geometry ⟨k.val / 2, by omega⟩).2.2.1

/-- Indexing map `Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d → ℝ^{2d}` for the `4d - 2` vertices of the
doubled Steiner tree `T'`. -/
@[expose]
def doubledVertexMap {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) :
    Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d → EuclideanSpace ℝ (Fin (2 * d))
  | .inl k => simplexVertex (2 * d) k
  | .inr (.inl s) => splitPoint (s : EuclideanSpace ℝ (Fin d))
  | .inr (.inr i) => hT.doubledFermatPoint i

/-- All `4d - 2` vertices of `doubledVertexMap hT` are pairwise distinct (`Function.Injective`). -/
theorem doubledVertexMap_injective {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) :
    Function.Injective (hT.doubledVertexMap) := by
  have ht_bounds : ∀ i : Fin d,
      0 < (1 / Real.sqrt 3) / dist (simplexVertex d i) (hT.steinerNeighbor i).1 ∧
        (1 / Real.sqrt 3) / dist (simplexVertex d i) (hT.steinerNeighbor i).1 < 1 := fun i ↦ by
    have hL_gt := hT.dist_steinerNeighbor_gt i
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hL_pos : 0 < dist (simplexVertex d i) (hT.steinerNeighbor i).1 :=
      (div_pos one_pos hs3_pos).trans hL_gt
    exact ⟨div_pos (div_pos one_pos hs3_pos) hL_pos, (div_lt_one hL_pos).mpr hL_gt⟩
  have hy_lt1 : ∀ (i : Fin d) (j : Fin d), hT.fermatPreimage i j ≤ 1 := fun i j ↦ by
    obtain ⟨ht_pos, ht_lt1⟩ := ht_bounds i
    let t := (1 / Real.sqrt 3) / dist (simplexVertex d i) (hT.steinerNeighbor i).1
    have he_le1 : simplexVertex d i j ≤ 1 := by simp [simplexVertex_apply]; split_ifs <;> norm_num
    have hs_le1 : (hT.steinerNeighbor i).1 j ≤ 1 :=
      ((hT.steiner_coords_pos_and_sum (hT.steinerNeighbor i)).2.1 j).le
    change (1 - t) * simplexVertex d i j + t * (hT.steinerNeighbor i).1 j ≤ 1
    nlinarith
  have hsplit_lt1 : ∀ (z : EuclideanSpace ℝ (Fin d)), (∀ j, z j ≤ 1) →
      ∀ k : Fin (2 * d), splitPoint z k < 1 := fun z hz k ↦ by
    rw [splitPoint_apply]
    linarith [hz ⟨k.val / 2, by omega⟩]
  have hs_lt_yi : ∀ (i : Fin d),
      (hT.steinerNeighbor i).1 i < hT.fermatPreimage i i := fun i ↦ by
    have ht_lt1 := (ht_bounds i).2
    let t := (1 / Real.sqrt 3) / dist (simplexVertex d i) (hT.steinerNeighbor i).1
    have hsi_lt1 := (hT.steiner_coords_pos_and_sum (hT.steinerNeighbor i)).2.1 i
    change (hT.steinerNeighbor i).1 i < (1 - t) * simplexVertex d i i +
      t * (hT.steinerNeighbor i).1 i
    rw [simplexVertex_apply]
    simp only [↓reduceIte]
    nlinarith
  have hyj_lt_yi : ∀ {i j : Fin d}, j ≠ i → hT.fermatPreimage j i < hT.fermatPreimage i i := by
    intro i j hji
    have htj_lt1 := (ht_bounds j).2
    let tj := (1 / Real.sqrt 3) / dist (simplexVertex d j) (hT.steinerNeighbor j).1
    have hsji_pos := (hT.steiner_coords_pos_and_sum (hT.steinerNeighbor j)).1 i
    have hsj_le_si : (hT.steinerNeighbor j).1 i ≤ (hT.steinerNeighbor i).1 i :=
      hT.coord_le_steinerNeighbor i
        (u := ⟨(hT.steinerNeighbor j).1, (T.mem_steinerPoints.mp (hT.steinerNeighbor j).2).1⟩)
        fun h ↦ (T.mem_steinerPoints.mp (hT.steinerNeighbor j).2).2
          (congrArg Subtype.val h ▸ simplexVertex_mem_regularSimplexTerminals d i)
    have hyj_eq : hT.fermatPreimage j i = tj * (hT.steinerNeighbor j).1 i := by
      change (1 - tj) * simplexVertex d j i + tj * (hT.steinerNeighbor j).1 i = _
      rw [simplexVertex_apply]
      simp only [hji.symm, ↓reduceIte]
      ring
    have hlt_sj : tj * (hT.steinerNeighbor j).1 i < (hT.steinerNeighbor j).1 i :=
      mul_lt_of_lt_one_left hsji_pos htj_lt1
    linarith [hs_lt_yi i]
  have hne_term_split : ∀ (k : Fin (2 * d)) (z : EuclideanSpace ℝ (Fin d)),
      (∀ j, z j ≤ 1) → simplexVertex (2 * d) k ≠ splitPoint z := fun k z hz h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * d)) ↦ v k) h
    rw [simplexVertex_apply] at h1
    simp only [↓reduceIte] at h1
    exact (hsplit_lt1 z hz k).ne' h1
  have hne_steiner_fermat : ∀ (s : ↥T.steinerPoints) (i : Fin d),
      splitPoint s.1 ≠ hT.doubledFermatPoint i := fun s i h ↦ by
    have heq := splitPoint_injective d h
    have hs_le : s.1 i ≤ (hT.steinerNeighbor i).1 i :=
      hT.coord_le_steinerNeighbor i (u := ⟨s.1, (T.mem_steinerPoints.mp s.2).1⟩)
        fun h' ↦ (T.mem_steinerPoints.mp s.2).2
          (congrArg Subtype.val h' ▸ simplexVertex_mem_regularSimplexTerminals d i)
    exact (hs_le.trans_lt (hs_lt_yi i)).ne (congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) heq)
  intro u v huv
  rcases u with k₁ | (s₁ | i₁) <;> rcases v with k₂ | (s₂ | i₂)
  · exact congrArg Sum.inl (simplexVertex_injective (2 * d) huv)
  · exact (hne_term_split k₁ (s₂ : _)
      (fun j ↦ ((hT.steiner_coords_pos_and_sum s₂).2.1 j).le) huv).elim
  · exact (hne_term_split k₁ (hT.fermatPreimage i₂) (hy_lt1 i₂) huv).elim
  · exact (hne_term_split k₂ (s₁ : _)
      (fun j ↦ ((hT.steiner_coords_pos_and_sum s₁).2.1 j).le) huv.symm).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (splitPoint_injective d huv))
  · exact (hne_steiner_fermat s₁ i₂ huv).elim
  · exact (hne_term_split k₂ (hT.fermatPreimage i₁) (hy_lt1 i₁) huv.symm).elim
  · exact (hne_steiner_fermat s₂ i₁ huv.symm).elim
  · have heq := splitPoint_injective d huv
    by_cases hi : i₁ = i₂
    · exact congrArg (Sum.inr ∘ Sum.inr) hi
    · exact absurd (congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i₂) heq) (hyj_lt_yi hi).ne

/-- Index-level graph of the doubled Steiner tree on `Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d`
(Steps 2 and 4 of Theorem 5.9, `arxiv.tex:591-594`). -/
def doubledIndexGraph {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) :
    _root_.SimpleGraph (Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d) :=
  _root_.SimpleGraph.fromRel fun u v ↦
    match u, v with
    | .inr (.inl r), .inr (.inl s) =>
      T.graph.Adj ⟨(r : _), (T.mem_steinerPoints.mp r.2).1⟩
        ⟨(s : _), (T.mem_steinerPoints.mp s.2).1⟩
    | .inr (.inr i), .inr (.inl s) => s = hT.steinerNeighbor i
    | .inl k, .inr (.inr i) => k.val / 2 = i.val
    | _, _ => False

theorem doubledIndexGraph_adj_iff {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T)
    (u v : Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d) :
    hT.doubledIndexGraph.Adj u v ↔
      match u, v with
      | .inr (.inl r), .inr (.inl s) =>
        T.graph.Adj ⟨(r : _), (T.mem_steinerPoints.mp r.2).1⟩
          ⟨(s : _), (T.mem_steinerPoints.mp s.2).1⟩
      | .inr (.inr i), .inr (.inl s) => s = hT.steinerNeighbor i
      | .inr (.inl s), .inr (.inr i) => s = hT.steinerNeighbor i
      | .inl k, .inr (.inr i) => k.val / 2 = i.val
      | .inr (.inr i), .inl k => k.val / 2 = i.val
      | _, _ => False := by
  rw [doubledIndexGraph, _root_.SimpleGraph.fromRel_adj]
  rcases u with k₁ | (s₁ | i₁) <;> rcases v with k₂ | (s₂ | i₂) <;>
    simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and,
      or_false, false_or, or_self, and_false]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun h' ↦ h'.symm, fun h ↦ ⟨?_, Or.inl h⟩⟩
  intro heq; subst heq; exact T.graph.loopless.irrefl _ h

private def termIncidentEdges {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) : Finset (Sym2 ↥T.vertices) := by
  classical exact
    (Finset.univ : Finset (Fin d)).image fun i ↦
      s(⟨simplexVertex d i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩,
        ⟨(hT.steinerNeighbor i : _), (T.mem_steinerPoints.mp (hT.steinerNeighbor i).2).1⟩)

private def steinerSteinerEdges {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) :
    Finset (Sym2 (Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d)) := by
  classical exact
    hT.doubledIndexGraph.edgeFinset.filter fun ed ↦
      Sym2.lift ⟨fun u v ↦ match u, v with | .inr (.inl _), .inr (.inl _) => True | _, _ => False,
        fun u v ↦ by rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> rfl⟩ ed

private def fermatSteinerEdges {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) :
    Finset (Sym2 (Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d)) := by
  classical exact
    (Finset.univ : Finset (Fin d)).image fun i ↦
      s((.inr (.inr i) : Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d),
        .inr (.inl (hT.steinerNeighbor i)))

private def termFermatEdges {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (_hT : IsDoublableSimplexTree T) :
    Finset (Sym2 (Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d)) := by
  classical exact
    (Finset.univ : Finset (Fin (2 * d))).image fun k ↦
      s((.inl k : Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d),
        .inr (.inr ⟨k.val / 2, by omega⟩))

/-- Shared edge-partition and metric-sum theorem for `doubledIndexGraph hT`: decomposes
`hT.doubledIndexGraph.edgeFinset` disjointly into Steiner–Steiner, Fermat–Steiner, and
terminal–Fermat edges, giving both exact cardinalities and exact Euclidean length sums. -/
private lemma doubledIndexGraph_edgeFinset_decomp {d : ℕ}
    {T : SteinerTree (regularSimplexTerminals d)} (hT : IsDoublableSimplexTree T) :
    hT.termIncidentEdges ⊆ (by classical exact T.graph.edgeFinset) ∧
    hT.termIncidentEdges.card = d ∧
    (by classical exact hT.doubledIndexGraph.edgeFinset) =
      (by classical exact hT.steinerSteinerEdges ∪ hT.fermatSteinerEdges ∪ hT.termFermatEdges) ∧
    Disjoint hT.steinerSteinerEdges hT.fermatSteinerEdges ∧
    Disjoint (by classical exact hT.steinerSteinerEdges ∪ hT.fermatSteinerEdges)
      hT.termFermatEdges ∧
    hT.steinerSteinerEdges.card =
      (by classical exact (T.graph.edgeFinset \ hT.termIncidentEdges).card) ∧
    hT.fermatSteinerEdges.card = d ∧
    hT.termFermatEdges.card = 2 * d ∧
    (∑ ed ∈ hT.steinerSteinerEdges, edgeLength hT.doubledVertexMap ed) =
      (by
        classical
        exact ∑ ed ∈ T.graph.edgeFinset \ hT.termIncidentEdges,
          edgeLength (Subtype.val : ↥T.vertices → _) ed) / Real.sqrt 2 ∧
    (∑ ed ∈ hT.fermatSteinerEdges, edgeLength hT.doubledVertexMap ed) =
      (∑ ed ∈ hT.termIncidentEdges, edgeLength (Subtype.val : ↥T.vertices → _) ed) / Real.sqrt 2 -
        (d : ℝ) / Real.sqrt 6 ∧
    (∑ ed ∈ hT.termFermatEdges, edgeLength hT.doubledVertexMap ed) =
      (2 * (d : ℝ)) * Real.sqrt (2 / 3) := by
  classical
  let W := Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d
  let G' := hT.doubledIndexGraph
  have hE_sub : hT.termIncidentEdges ⊆ T.graph.edgeFinset := fun ed hed ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hed
    exact T.graph.mem_edgeFinset.mpr (hT.adj_steinerNeighbor i)
  have hinj_T : Function.Injective (fun i : Fin d ↦
      s((⟨simplexVertex d i,
          T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩ : ↥T.vertices),
        ⟨(hT.steinerNeighbor i : _), (T.mem_steinerPoints.mp (hT.steinerNeighbor i).2).1⟩)) := by
    intro i₁ i₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact simplexVertex_injective d (congrArg Subtype.val h1)
    · exact ((T.mem_steinerPoints.mp (hT.steinerNeighbor i₂).2).2
        (congrArg Subtype.val h1 ▸ simplexVertex_mem_regularSimplexTerminals d i₁)).elim
  have hE_card : hT.termIncidentEdges.card = d := by
    rw [termIncidentEdges, Finset.card_image_of_injective _ hinj_T, Finset.card_univ,
      Fintype.card_fin]
  have hG'_part : G'.edgeFinset =
      hT.steinerSteinerEdges ∪ hT.fermatSteinerEdges ∪ hT.termFermatEdges := by
    ext ed
    simp only [Finset.mem_union, steinerSteinerEdges, fermatSteinerEdges, termFermatEdges,
      Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      _root_.SimpleGraph.mem_edgeFinset]
    induction ed using Sym2.ind with
    | _ u v =>
      change hT.doubledIndexGraph.Adj u v ↔ _
      simp_rw [_root_.SimpleGraph.mem_edgeSet, hT.doubledIndexGraph_adj_iff]
      rcases u with k₁ | (s₁ | i₁) <;> rcases v with k₂ | (s₂ | i₂) <;>
        simp only [Sym2.lift_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
          Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, false_and, or_false, false_or,
          exists_false, exists_eq_left, and_true] <;>
        first | exact eq_comm | simp only [Fin.ext_iff]
  have hdisj_AB : Disjoint hT.steinerSteinerEdges hT.fermatSteinerEdges :=
    Finset.disjoint_left.mpr fun ed hA hB ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hB
      exact (Finset.mem_filter.mp hA).2
  have hdisj_ABC : Disjoint (hT.steinerSteinerEdges ∪ hT.fermatSteinerEdges) hT.termFermatEdges :=
    Finset.disjoint_right.mpr fun ed hC hAB ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hC
      rcases Finset.mem_union.mp hAB with hA | hB
      · exact (Finset.mem_filter.mp hA).2
      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hB
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact nomatch h1
        · exact nomatch h2
  have hinj_B : Function.Injective
      (fun i : Fin d ↦ s((.inr (.inr i) : W), .inr (.inl (hT.steinerNeighbor i)))) := by
    intro i₁ i₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj (Sum.inr.inj h1)
    · exact nomatch h1
  have hinj_C : Function.Injective
      (fun k : Fin (2 * d) ↦ s((.inl k : W), .inr (.inr ⟨k.val / 2, by omega⟩))) := by
    intro k₁ k₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · exact nomatch h1
  have hcard_B : hT.fermatSteinerEdges.card = d := by
    rw [fermatSteinerEdges, Finset.card_image_of_injective _ hinj_B, Finset.card_univ,
      Fintype.card_fin]
  have hcard_C : hT.termFermatEdges.card = 2 * d := by
    rw [termFermatEdges, Finset.card_image_of_injective _ hinj_C, Finset.card_univ,
      Fintype.card_fin]
  -- Explicit bijection φA : (T.graph.edgeFinset \ termIncidentEdges) → steinerSteinerEdges
  have hnot_P_of_sdiff : ∀ ed ∈ T.graph.edgeFinset \ hT.termIncidentEdges,
      ∀ v ∈ ed, v.1 ∉ regularSimplexTerminals d := by
    intro ed hed v hv hvP
    obtain ⟨he_G, he_not⟩ := Finset.mem_sdiff.mp hed
    rw [_root_.SimpleGraph.mem_edgeFinset] at he_G
    obtain ⟨i, hi⟩ := mem_regularSimplexTerminals_iff.mp hvP
    induction ed using Sym2.ind with
    | _ a b =>
      have hv_eq : v = ⟨simplexVertex d i,
          T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩ :=
        Subtype.ext hi.symm
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · have hb_eq := hT.eq_steinerNeighbor_of_adj (hv_eq ▸ he_G)
        exact he_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [← hv_eq, ← hb_eq]⟩)
      · have ha_eq := hT.eq_steinerNeighbor_of_adj (hv_eq ▸ he_G.symm)
        exact he_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
          by rw [← hv_eq, ← ha_eq, Sym2.eq_swap]⟩)
  let φA (ed : Sym2 ↥T.vertices) (hed : ed ∈ T.graph.edgeFinset \ hT.termIncidentEdges) : Sym2 W :=
    ed.pmap
      (fun (v : ↥T.vertices) (hv : v.1 ∉ regularSimplexTerminals d) ↦
        (.inr (.inl ⟨v.1, T.mem_steinerPoints.mpr ⟨v.2, hv⟩⟩) : W))
      (hnot_P_of_sdiff ed hed)
  have hφA_mem : ∀ ed hed, φA ed hed ∈ hT.steinerSteinerEdges := fun ed hed ↦ by
    obtain ⟨he_G, _⟩ := Finset.mem_sdiff.mp hed
    rw [_root_.SimpleGraph.mem_edgeFinset] at he_G
    induction ed using Sym2.ind with
    | _ a b =>
      exact Finset.mem_filter.mpr
        ⟨G'.mem_edgeFinset.mpr ((hT.doubledIndexGraph_adj_iff _ _).mpr he_G), trivial⟩
  have hφA_inj : ∀ ed₁ hed₁ ed₂ hed₂, φA ed₁ hed₁ = φA ed₂ hed₂ → ed₁ = ed₂ := by
    intro ed₁ _ ed₂ _ heq
    induction ed₁ using Sym2.ind with | _ a₁ b₁ =>
      induction ed₂ using Sym2.ind with | _ a₂ b₂ =>
        simp only [φA, Sym2.pmap_pair] at heq
        have hinj : ∀ {x y : ↥T.vertices} {hx : x.1 ∈ T.steinerPoints}
            {hy : y.1 ∈ T.steinerPoints},
            (.inr (.inl ⟨x.1, hx⟩) : W) = .inr (.inl ⟨y.1, hy⟩) → x = y := fun h ↦
          Subtype.ext (congrArg (Subtype.val : ↥T.steinerPoints → _)
            (Sum.inl.inj (Sum.inr.inj h)))
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hinj h1, hinj h2]
        · rw [hinj h1, hinj h2, Sym2.eq_swap]
  have hφA_surj : ∀ ed' ∈ hT.steinerSteinerEdges,
      ∃ ed, ∃ hed : ed ∈ T.graph.edgeFinset \ hT.termIncidentEdges, φA ed hed = ed' := by
    intro ed' hed'
    obtain ⟨he_G', htype⟩ := Finset.mem_filter.mp hed'
    rw [_root_.SimpleGraph.mem_edgeFinset] at he_G'
    induction ed' using Sym2.ind with
    | _ u v =>
      rcases u with _ | (s₁ | _) <;> rcases v with _ | (s₂ | _) <;> try exact False.elim htype
      have hadj_T : T.graph.Adj ⟨(s₁ : _), (T.mem_steinerPoints.mp s₁.2).1⟩
          ⟨(s₂ : _), (T.mem_steinerPoints.mp s₂.2).1⟩ :=
        (hT.doubledIndexGraph_adj_iff _ _).mp he_G'
      let va : ↥T.vertices := ⟨(s₁ : _), (T.mem_steinerPoints.mp s₁.2).1⟩
      let vb : ↥T.vertices := ⟨(s₂ : _), (T.mem_steinerPoints.mp s₂.2).1⟩
      have hnot : s(va, vb) ∉ hT.termIncidentEdges := fun hm ↦ by
        obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hm
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (T.mem_steinerPoints.mp s₁.2).2
            (congrArg Subtype.val h1.symm ▸ simplexVertex_mem_regularSimplexTerminals d i)
        · exact (T.mem_steinerPoints.mp s₂.2).2
            (congrArg Subtype.val h1.symm ▸ simplexVertex_mem_regularSimplexTerminals d i)
      exact ⟨s(va, vb), Finset.mem_sdiff.mpr ⟨T.graph.mem_edgeFinset.mpr hadj_T, hnot⟩, rfl⟩
  have hcard_A : hT.steinerSteinerEdges.card = (T.graph.edgeFinset \ hT.termIncidentEdges).card :=
    (Finset.card_bij φA hφA_mem hφA_inj hφA_surj).symm
  have hsum_A : ∑ ed ∈ hT.steinerSteinerEdges, edgeLength hT.doubledVertexMap ed =
      (∑ ed ∈ T.graph.edgeFinset \ hT.termIncidentEdges,
        edgeLength (Subtype.val : ↥T.vertices → _) ed) / Real.sqrt 2 := by
    rw [Finset.sum_div]
    symm
    exact Finset.sum_bij φA hφA_mem hφA_inj hφA_surj fun ed _ ↦ by
      induction ed using Sym2.ind with
      | _ a b => simp only [φA, Sym2.pmap_pair, edgeLength_mk]; exact (dist_splitPoint a.1 b.1).symm
  have hsum_B : ∑ ed ∈ hT.fermatSteinerEdges, edgeLength hT.doubledVertexMap ed =
      (∑ ed ∈ hT.termIncidentEdges, edgeLength (Subtype.val : ↥T.vertices → _) ed) / Real.sqrt 2 -
        (d : ℝ) / Real.sqrt 6 := by
    rw [fermatSteinerEdges, termIncidentEdges,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj_B h), Finset.sum_image (fun _ _ _ _ h ↦ hinj_T h)]
    have hterm_B : ∀ i : Fin d,
        edgeLength hT.doubledVertexMap s(.inr (.inr i), .inr (.inl (hT.steinerNeighbor i))) =
          dist (simplexVertex d i) (hT.steinerNeighbor i : _) / Real.sqrt 2 -
            1 / Real.sqrt 6 := fun i ↦ by
      rw [edgeLength_mk]; exact (hT.doubledFermatPoint_geometry i).2.2.2.1
    simp_rw [hterm_B, edgeLength_mk, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_C : ∑ ed ∈ hT.termFermatEdges, edgeLength hT.doubledVertexMap ed =
      (2 * (d : ℝ)) * Real.sqrt (2 / 3) := by
    rw [termFermatEdges, Finset.sum_image (fun _ _ _ _ h ↦ hinj_C h)]
    have hconst : ∀ k : Fin (2 * d),
        edgeLength hT.doubledVertexMap s(.inl k, .inr (.inr ⟨k.val / 2, by omega⟩)) =
          Real.sqrt (2 / 3) := fun k ↦ by
      rw [edgeLength_mk]; exact hT.dist_simplexVertex_doubledFermatPoint k
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat]
  exact ⟨hE_sub, hE_card, hG'_part, hdisj_AB, hdisj_ABC, hcard_A, hcard_B, hcard_C,
    hsum_A, hsum_B, hsum_C⟩

/-- `doubledIndexGraph hT` is a tree (`IsTree`). -/
theorem isTree_doubledIndexGraph {d : ℕ} {T : SteinerTree (regularSimplexTerminals d)}
    (hT : IsDoublableSimplexTree T) :
    hT.doubledIndexGraph.IsTree := by
  classical
  let W := Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d
  let G' := hT.doubledIndexGraph
  have hd3 := hT.three_le
  let s₀ : ↥T.steinerPoints := hT.steinerNeighbor ⟨0, by omega⟩
  have hreach_steiner : ∀ s : ↥T.steinerPoints, G'.Reachable (.inr (.inl s₀)) (.inr (.inl s)) := by
    intro s
    let vs₀ : ↥T.vertices := ⟨(s₀ : _), (T.mem_steinerPoints.mp s₀.2).1⟩
    let vs : ↥T.vertices := ⟨(s : _), (T.mem_steinerPoints.mp s.2).1⟩
    obtain ⟨p, hp_path, _⟩ := (_root_.SimpleGraph.isTree_iff_existsUnique_path.mp T.isTree).2 vs₀ vs
    have hsup_steiner : ∀ z ∈ p.support, z.1 ∉ regularSimplexTerminals d := by
      intro z hz hzP
      have hdeg1 : (T.graph.neighborFinset z).card = 1 := by
        rw [_root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
        exact hT.terminal_vertexDegree_eq_one hzP
      have hne0 : z ≠ vs₀ := fun h ↦
        (T.mem_steinerPoints.mp s₀.2).2 (congrArg Subtype.val h ▸ hzP)
      have hnes : z ≠ vs := fun h ↦
        (T.mem_steinerPoints.mp s.2).2 (congrArg Subtype.val h ▸ hzP)
      have hwalk_no_leaf : ∀ (a b : ↥T.vertices) (w : T.graph.Walk a b),
          w.IsPath → z ∈ w.support → z ≠ a → z ≠ b → False := by
        intro a b w
        induction w with
        | nil => intro _ hmem hna _; exact hna (List.mem_singleton.mp hmem)
        | @cons a b c hab rest ih =>
          intro hw hmem hna hnc
          simp only [_root_.SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with rfl | hrest
          · exact hna rfl
          · by_cases hzb : z = b
            · subst hzb
              cases rest with
              | nil => exact hnc rfl
              | @cons _ d _ hzd rest' =>
                have ha_not : a ∉ (_root_.SimpleGraph.Walk.cons hzd rest').support :=
                  ((_root_.SimpleGraph.Walk.cons_isPath_iff hab _).mp hw).2
                have had_ne : a ≠ d := fun h ↦ ha_not (by simp [h])
                have ha_in : a ∈ T.graph.neighborFinset z :=
                  (T.graph.mem_neighborFinset _ _).mpr hab.symm
                have hd_in : d ∈ T.graph.neighborFinset z :=
                  (T.graph.mem_neighborFinset _ _).mpr hzd
                exact had_ne (Finset.card_le_one_iff.mp hdeg1.le ha_in hd_in)
            · exact ih hw.of_cons hrest hzb hnc
      exact hwalk_no_leaf vs₀ vs p hp_path hz hne0 hnes
    have hlift : ∀ (a b : ↥T.vertices) (w : T.graph.Walk a b)
        (ha : a.1 ∉ regularSimplexTerminals d)
        (hb : b.1 ∉ regularSimplexTerminals d),
        (∀ z ∈ w.support, z.1 ∉ regularSimplexTerminals d) →
        G'.Reachable (.inr (.inl ⟨a.1, T.mem_steinerPoints.mpr ⟨a.2, ha⟩⟩))
          (.inr (.inl ⟨b.1, T.mem_steinerPoints.mpr ⟨b.2, hb⟩⟩)) := by
      intro a b w
      induction w with
      | nil => intro _ _ _; exact _root_.SimpleGraph.Reachable.refl _
      | @cons a b c hab rest ih =>
        intro ha hc hsup
        have hb : b.1 ∉ regularSimplexTerminals d :=
          hsup b (_root_.SimpleGraph.Walk.support_cons hab rest ▸ List.mem_cons_of_mem a
            (_root_.SimpleGraph.Walk.start_mem_support rest))
        have hadj' : G'.Adj (.inr (.inl ⟨(a : _), T.mem_steinerPoints.mpr ⟨a.2, ha⟩⟩))
            (.inr (.inl ⟨(b : _), T.mem_steinerPoints.mpr ⟨b.2, hb⟩⟩)) :=
          (hT.doubledIndexGraph_adj_iff _ _).mpr hab
        exact hadj'.reachable.trans (ih hb hc fun z hz ↦
          hsup z (_root_.SimpleGraph.Walk.support_cons hab rest ▸ List.mem_cons_of_mem a hz))
    exact hlift vs₀ vs p (T.mem_steinerPoints.mp s₀.2).2 (T.mem_steinerPoints.mp s.2).2 hsup_steiner
  have hreach_all : ∀ w : W, G'.Reachable (.inr (.inl s₀)) w := by
    rintro (k | (s | i))
    · let ik : Fin d := ⟨k.val / 2, by omega⟩
      have h1 := hreach_steiner (hT.steinerNeighbor ik)
      have h2 : G'.Adj (.inr (.inl (hT.steinerNeighbor ik))) (.inr (.inr ik)) :=
        (hT.doubledIndexGraph_adj_iff _ _).mpr rfl
      have h3 : G'.Adj (.inr (.inr ik)) (.inl k) :=
        (hT.doubledIndexGraph_adj_iff _ _).mpr rfl
      exact h1.trans (h2.reachable.trans h3.reachable)
    · exact hreach_steiner s
    · exact (hreach_steiner (hT.steinerNeighbor i)).trans
        ((hT.doubledIndexGraph_adj_iff _ _).mpr rfl :
          G'.Adj (.inr (.inl (hT.steinerNeighbor i))) (.inr (.inr i))).reachable
  have hconn : G'.Connected :=
    { preconnected := fun u v ↦ (hreach_all u).symm.trans (hreach_all v)
      nonempty := ⟨.inr (.inl s₀)⟩ }
  rw [_root_.SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_of_finset' G'.edgeFinset (fun _ ↦ _root_.SimpleGraph.mem_edgeFinset)]
  have hsp_card : T.steinerPoints.card = d - 2 := by
    rw [hT.isFull.2, card_regularSimplexTerminals]
  have hW_card : Fintype.card W = 4 * d - 2 := by
    dsimp [W]
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
      hsp_card]
    omega
  rw [hW_card]
  have hT_V_card : T.vertices.card = 2 * d - 2 := by
    have hc := T.card_vertices_eq_add
    rw [card_regularSimplexTerminals, hsp_card] at hc
    omega
  have hT_E_card : T.graph.edgeFinset.card = 2 * d - 3 := by
    have hc := T.isTree.card_edgeFinset
    rw [Fintype.card_coe, hT_V_card] at hc
    omega
  obtain ⟨hE_sub, hE_card, hG'_part, hdisj_AB, hdisj_ABC, hcard_A, hcard_B, hcard_C, _, _, _⟩ :=
    hT.doubledIndexGraph_edgeFinset_decomp
  rw [hG'_part, Finset.card_union_of_disjoint hdisj_ABC, Finset.card_union_of_disjoint hdisj_AB,
    hcard_A, Finset.card_sdiff_of_subset hE_sub, hT_E_card, hE_card, hcard_B, hcard_C]
  omega

end IsDoublableSimplexTree

/-- **The Tree-Doubling Construction (`arxiv.tex:588-595`)**:
constructs a full, candidate-optimal Steiner tree `T'` of `regularSimplexTerminals (2 * d)` from
any doublable Steiner tree `T` of `regularSimplexTerminals d`. -/
def doubleSimplexTree {d : ℕ} (T : SteinerTree (regularSimplexTerminals d))
    (hT : IsDoublableSimplexTree T) :
    SteinerTree (regularSimplexTerminals (2 * d)) := by
  classical
  let W := Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d
  let V' : Finset (EuclideanSpace ℝ (Fin (2 * d))) := Finset.univ.image hT.doubledVertexMap
  have hPV' : regularSimplexTerminals (2 * d) ⊆ V' := by
    intro p hp
    obtain ⟨k, rfl⟩ := mem_regularSimplexTerminals_iff.mp hp
    exact Finset.mem_image.mpr ⟨.inl k, Finset.mem_univ _, rfl⟩
  let eW : W ≃ ↥V' := Equiv.ofBijective
    (fun w ↦ ⟨hT.doubledVertexMap w, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩)
    ⟨fun w₁ w₂ h ↦ hT.doubledVertexMap_injective (congrArg Subtype.val h), fun v ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp v.2
      exact ⟨w, Subtype.ext hw⟩⟩
  let G_V' : _root_.SimpleGraph ↥V' := hT.doubledIndexGraph.comap eW.symm
  have hiso : hT.doubledIndexGraph ≃g G_V' := { toEquiv := eW, map_rel_iff' := by simp [G_V'] }
  exact ⟨V', hPV', G_V', hiso.symm.isTree_iff.mpr hT.isTree_doubledIndexGraph⟩

/-- Main structural and metric theorem for `doubleSimplexTree`:
1. `IsDoublableSimplexTree (doubleSimplexTree T hT)` (`IsFull`, `IsCandidateOptimal`, and all
   terminal-incident edges have length `√(2 / 3) > 1 / √3`);
2. `(doubleSimplexTree T hT).steinerPoints = T.steinerPoints.image splitPoint ∪
   Finset.univ.image hT.doubledFermatPoint`;
3. Exact cost recurrence:
   `(doubleSimplexTree T hT).cost = T.cost / √2 - d / √6 + (2 * d) * √(2 / 3)`. -/
private theorem doubleSimplexTree_core {d : ℕ}
    (T : SteinerTree (regularSimplexTerminals d)) (hT : IsDoublableSimplexTree T) :
    IsDoublableSimplexTree (doubleSimplexTree T hT) ∧
    (doubleSimplexTree T hT).steinerPoints =
      (by
        classical exact
          T.steinerPoints.image splitPoint ∪ Finset.univ.image hT.doubledFermatPoint) ∧
    (doubleSimplexTree T hT).cost =
      T.cost / Real.sqrt 2 - (d : ℝ) / Real.sqrt 6 + (2 * (d : ℝ)) * Real.sqrt (2 / 3) ∧
    ∀ (k : Fin (2 * d)) (z : ↥(doubleSimplexTree T hT).vertices),
      (doubleSimplexTree T hT).graph.Adj ⟨simplexVertex (2 * d) k,
        (doubleSimplexTree T hT).subset_vertices
          (simplexVertex_mem_regularSimplexTerminals (2 * d) k)⟩ z →
      (z : EuclideanSpace ℝ (Fin (2 * d))) = hT.doubledFermatPoint ⟨k.val / 2, by omega⟩ := by
  classical
  let T' := doubleSimplexTree T hT
  let W := Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d
  let eW : W ≃ ↥T'.vertices := Equiv.ofBijective
    (fun w ↦ ⟨hT.doubledVertexMap w, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩)
    ⟨fun w₁ w₂ h ↦ hT.doubledVertexMap_injective (congrArg Subtype.val h), fun v ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp v.2; exact ⟨w, Subtype.ext hw⟩⟩
  have heW_val : ∀ w : W, (eW w : EuclideanSpace ℝ (Fin (2 * d))) = hT.doubledVertexMap w :=
    fun _ ↦ rfl
  let hiso : hT.doubledIndexGraph ≃g T'.graph :=
    { toEquiv := eW
      map_rel_iff' := by
        intro a b; change hT.doubledIndexGraph.Adj (eW.symm (eW a)) (eW.symm (eW b)) ↔ _; simp }
  have hmem_P'_iff : ∀ w : W,
      (eW w).1 ∈ regularSimplexTerminals (2 * d) ↔ ∃ k : Fin (2 * d), w = .inl k := by
    intro w; constructor
    · intro hm; obtain ⟨k, hk⟩ := mem_regularSimplexTerminals_iff.mp hm
      exact ⟨k, hT.doubledVertexMap_injective hk.symm⟩
    · rintro ⟨k, rfl⟩; exact simplexVertex_mem_regularSimplexTerminals (2 * d) k
  have hsp_eq : T'.steinerPoints =
      T.steinerPoints.image splitPoint ∪ Finset.univ.image hT.doubledFermatPoint := by
    ext x; rw [SteinerTree.mem_steinerPoints]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxV, hxP⟩
      obtain ⟨w, hw⟩ := eW.surjective ⟨x, hxV⟩
      have hx_eq : hT.doubledVertexMap w = x := congrArg Subtype.val hw
      subst hx_eq
      rcases w with k | (s | i)
      · exact (hxP (simplexVertex_mem_regularSimplexTerminals (2 * d) k)).elim
      · exact Or.inl ⟨(s : _), s.2, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨s_val, hs_in, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨(eW (.inr (.inl ⟨s_val, hs_in⟩))).2, fun hP ↦ ?_⟩
        obtain ⟨k, hk⟩ := (hmem_P'_iff (.inr (.inl ⟨s_val, hs_in⟩))).mp hP; exact nomatch hk
      · refine ⟨(eW (.inr (.inr i))).2, fun hP ↦ ?_⟩
        obtain ⟨k, hk⟩ := (hmem_P'_iff (.inr (.inr i))).mp hP; exact nomatch hk
  have hsp_card : T'.steinerPoints.card = 2 * d - 2 := by
    have hd3 := hT.three_le
    have hV'_card : T'.vertices.card = 4 * d - 2 := by
      have := Fintype.card_congr eW
      rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_coe, hT.isFull.2, card_regularSimplexTerminals] at this
      omega
    have hc := T'.card_vertices_eq_add; rw [hV'_card, card_regularSimplexTerminals] at hc; omega
  have hfull' : T'.IsFull :=
    ⟨by rw [card_regularSimplexTerminals]; have := hT.three_le; omega,
     by rw [hsp_card, card_regularSimplexTerminals]⟩
  have hN_term : ∀ k : Fin (2 * d),
      hT.doubledIndexGraph.neighborFinset (.inl k) = {.inr (.inr ⟨k.val / 2, by omega⟩)} := by
    intro k; ext w
    rw [_root_.SimpleGraph.mem_neighborFinset, hT.doubledIndexGraph_adj_iff, Finset.mem_singleton]
    rcases w with k' | (s' | i') <;> simp [Fin.ext_iff, eq_comm]
  have hN_fermat : ∀ i : Fin d,
      hT.doubledIndexGraph.neighborFinset (.inr (.inr i)) =
        {.inl ⟨2 * i.val, by omega⟩, .inl ⟨2 * i.val + 1, by omega⟩,
         .inr (.inl (hT.steinerNeighbor i))} := by
    intro i; ext w
    rw [_root_.SimpleGraph.mem_neighborFinset, hT.doubledIndexGraph_adj_iff]
    rcases w with k | (s | j) <;> simp only [Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, false_or, or_false]
    omega
  let mapNbr (_s : ↥T.steinerPoints) (z : ↥T.vertices) : W :=
    if hz : z.1 ∈ regularSimplexTerminals d then
      .inr (.inr (mem_regularSimplexTerminals_iff.mp hz).choose)
    else
      .inr (.inl ⟨z.1, T.mem_steinerPoints.mpr ⟨z.2, hz⟩⟩)
  have hN_split : ∀ s : ↥T.steinerPoints,
      hT.doubledIndexGraph.neighborFinset (.inr (.inl s)) =
        (T.graph.neighborFinset ⟨s.1, (T.mem_steinerPoints.mp s.2).1⟩).image (mapNbr s) := by
    intro s; ext w
    let vs : ↥T.vertices := ⟨s.1, (T.mem_steinerPoints.mp s.2).1⟩
    rcases w with k | (s' | i) <;>
      rw [_root_.SimpleGraph.mem_neighborFinset, hT.doubledIndexGraph_adj_iff, Finset.mem_image]
    · simp only [false_iff, not_exists, not_and]
      intro z _; by_cases hz : z.1 ∈ regularSimplexTerminals d <;> simp [mapNbr, hz]
    · constructor
      · intro hadj
        let vs' : ↥T.vertices := ⟨s'.1, (T.mem_steinerPoints.mp s'.2).1⟩
        have hnotP : vs'.1 ∉ regularSimplexTerminals d := (T.mem_steinerPoints.mp s'.2).2
        refine ⟨vs', (T.graph.mem_neighborFinset _ _).mpr hadj, ?_⟩
        simp only [mapNbr, hnotP, ↓reduceDIte]
        rfl
      · rintro ⟨z, hz_in, hw_eq⟩
        by_cases hz : z.1 ∈ regularSimplexTerminals d
        · simp [mapNbr, hz] at hw_eq
        · simp only [mapNbr, hz, ↓reduceDIte, Sum.inr.injEq, Sum.inl.injEq] at hw_eq
          rw [← hw_eq]
          exact (T.graph.mem_neighborFinset _ _).mp hz_in
    · constructor
      · rintro rfl
        let ei : ↥T.vertices :=
          ⟨simplexVertex d i, T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d i)⟩
        refine ⟨ei, (T.graph.mem_neighborFinset _ _).mpr (hT.adj_steinerNeighbor i).symm, ?_⟩
        have hei_P : ei.1 ∈ regularSimplexTerminals d :=
          simplexVertex_mem_regularSimplexTerminals d i
        simp only [mapNbr, hei_P, ↓reduceDIte, Sum.inr.injEq]
        exact simplexVertex_injective d (mem_regularSimplexTerminals_iff.mp hei_P).choose_spec
      · rintro ⟨z, hz_in, hw_eq⟩
        by_cases hz : z.1 ∈ regularSimplexTerminals d
        · simp only [mapNbr, hz, ↓reduceDIte, Sum.inr.injEq] at hw_eq
          subst hw_eq
          have hz_spec := (mem_regularSimplexTerminals_iff.mp hz).choose_spec
          let j := (mem_regularSimplexTerminals_iff.mp hz).choose
          have hz_eq : z = ⟨simplexVertex d j,
              T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d j)⟩ :=
            Subtype.ext hz_spec.symm
          have hadj_zs : T.graph.Adj z vs := ((T.graph.mem_neighborFinset _ _).mp hz_in).symm
          have hvs_eq := hT.eq_steinerNeighbor_of_adj (hz_eq ▸ hadj_zs)
          exact Subtype.ext (congrArg (Subtype.val : ↥T.vertices → _) hvs_eq)
        · simp [mapNbr, hz] at hw_eq
  have hmapNbr_inj : ∀ s : ↥T.steinerPoints, Function.Injective (mapNbr s) := by
    intro s z₁ z₂ heq
    by_cases h1 : z₁.1 ∈ regularSimplexTerminals d <;>
      by_cases h2 : z₂.1 ∈ regularSimplexTerminals d <;>
      simp only [mapNbr, h1, h2, ↓reduceDIte] at heq
    · have hs1 := (mem_regularSimplexTerminals_iff.mp h1).choose_spec
      have hs2 := (mem_regularSimplexTerminals_iff.mp h2).choose_spec
      exact Subtype.ext
        (hs1.symm.trans ((congrArg (simplexVertex d) (Sum.inr.inj (Sum.inr.inj heq))).trans hs2))
    · exact nomatch heq
    · exact nomatch heq
    · exact Subtype.ext
        (congrArg (Subtype.val : ↥T.steinerPoints → _) (Sum.inl.inj (Sum.inr.inj heq)))
  have hangle_of_sum3 : ∀ {x p₁ p₂ p₃ : EuclideanSpace ℝ (Fin (2 * d))},
      x ≠ p₁ → x ≠ p₂ →
      unitVec x p₁ + unitVec x p₂ + unitVec x p₃ = 0 →
      ‖unitVec x p₃‖ = 1 →
      ∠ p₁ x p₂ = 2 * Real.pi / 3 := by
    intro x p₁ p₂ p₃ h1 h2 hsum hn3
    let u₁ := unitVec x p₁
    let u₂ := unitVec x p₂
    let u₃ := unitVec x p₃
    have hn1 : ‖u₁‖ = 1 := norm_unitVec h1
    have hn2 : ‖u₂‖ = 1 := norm_unitVec h2
    have h12 : u₁ + u₂ = -u₃ := eq_neg_of_add_eq_zero_left hsum
    have hsq : ‖u₁ + u₂‖ ^ 2 = 1 := by rw [h12, norm_neg, hn3, one_pow]
    rw [norm_add_sq_real, hn1, hn2] at hsq
    have hip : ⟪u₁, u₂⟫ = -(1 / 2) := by linarith
    have hcos : Real.cos (∠ p₁ x p₂) = Real.cos (2 * Real.pi / 3) := by
      rw [← inner_unitVec_eq_cos_angle h1 h2, hip,
        show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← Real.arccos_cos (_root_.EuclideanGeometry.angle_nonneg _ _ _)
        (_root_.EuclideanGeometry.angle_le_pi _ _ _),
      hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hcand' : T'.IsCandidateOptimal := by
    refine ⟨fun v u w hvu hvw huw ↦ ?_, fun v hvP ↦ ?_⟩
    · obtain ⟨wv, rfl⟩ := eW.surjective v
      obtain ⟨wu, rfl⟩ := eW.surjective u
      obtain ⟨ww, rfl⟩ := eW.surjective w
      have hadj_u : wu ∈ hT.doubledIndexGraph.neighborFinset wv :=
        (hT.doubledIndexGraph.mem_neighborFinset _ _).mpr (hiso.map_rel_iff.mp hvu)
      have hadj_w : ww ∈ hT.doubledIndexGraph.neighborFinset wv :=
        (hT.doubledIndexGraph.mem_neighborFinset _ _).mpr (hiso.map_rel_iff.mp hvw)
      have huw_ne : wu ≠ ww := fun h ↦ huw (congrArg eW h)
      rcases wv with k | (s | i)
      · rw [hN_term k, Finset.mem_singleton] at hadj_u hadj_w
        exact (huw_ne (hadj_u.trans hadj_w.symm)).elim
      · rw [hN_split s, Finset.mem_image] at hadj_u hadj_w
        obtain ⟨zu, hzu_in, rfl⟩ := hadj_u
        obtain ⟨zw, hzw_in, rfl⟩ := hadj_w
        have hzuw_ne : zu ≠ zw := fun h ↦ huw_ne (congrArg (mapNbr s) h)
        let vs : ↥T.vertices := ⟨s.1, (T.mem_steinerPoints.mp s.2).1⟩
        have hunit_map : ∀ z ∈ T.graph.neighborFinset vs,
            unitVec (eW (.inr (.inl s))).1 (eW (mapNbr s z)).1 =
              unitVec (splitPoint s.1) (splitPoint z.1) := by
          intro z hz_in
          by_cases hzP : z.1 ∈ regularSimplexTerminals d
          · let j := (mem_regularSimplexTerminals_iff.mp hzP).choose
            have hj_eq : simplexVertex d j = z.1 :=
              (mem_regularSimplexTerminals_iff.mp hzP).choose_spec
            have hz_sub : z = ⟨simplexVertex d j,
                T.subset_vertices (simplexVertex_mem_regularSimplexTerminals d j)⟩ :=
              Subtype.ext hj_eq.symm
            have hvs_eq := hT.eq_steinerNeighbor_of_adj
              (hz_sub ▸ ((T.graph.mem_neighborFinset _ _).mp hz_in).symm)
            have hs_eq : s = hT.steinerNeighbor j :=
              Subtype.ext (congrArg (Subtype.val : ↥T.vertices → _) hvs_eq)
            have hmap_eq : mapNbr s z = .inr (.inr j) := by
              simp only [mapNbr, hzP, ↓reduceDIte]; rfl
            rw [heW_val, heW_val, hmap_eq]
            dsimp only [IsDoublableSimplexTree.doubledVertexMap]
            rw [hs_eq, ← hj_eq]
            exact (hT.doubledFermatPoint_geometry j).2.2.2.2.2.2
          · have hmap_eq : mapNbr s z =
                .inr (.inl ⟨z.1, T.mem_steinerPoints.mpr ⟨z.2, hzP⟩⟩) := by
              simp only [mapNbr, hzP, ↓reduceDIte]
            rw [heW_val, heW_val, hmap_eq]
            rfl
        have hne_su : (eW (.inr (.inl s))).1 ≠ (eW (mapNbr s zu)).1 :=
          fun h ↦ T'.graph.ne_of_adj hvu (Subtype.ext h)
        have hne_sw : (eW (.inr (.inl s))).1 ≠ (eW (mapNbr s zw)).1 :=
          fun h ↦ T'.graph.ne_of_adj hvw (Subtype.ext h)
        have hne_sp_u : splitPoint s.1 ≠ splitPoint zu.1 := fun h ↦
          T.graph.ne_of_adj ((T.graph.mem_neighborFinset _ _).mp hzu_in)
            (Subtype.ext (splitPoint_injective d h))
        have hne_sp_w : splitPoint s.1 ≠ splitPoint zw.1 := fun h ↦
          T.graph.ne_of_adj ((T.graph.mem_neighborFinset _ _).mp hzw_in)
            (Subtype.ext (splitPoint_injective d h))
        have hang_eq :
            ∠ (eW (mapNbr s zu)).1 (eW (.inr (.inl s))).1 (eW (mapNbr s zw)).1 =
            ∠ zu.1 vs.1 zw.1 := by
          rw [← Real.arccos_cos (_root_.EuclideanGeometry.angle_nonneg _ _ _)
              (_root_.EuclideanGeometry.angle_le_pi _ _ _),
            ← inner_unitVec_eq_cos_angle hne_su hne_sw,
            hunit_map zu hzu_in, hunit_map zw hzw_in,
            inner_unitVec_eq_cos_angle hne_sp_u hne_sp_w,
            Real.arccos_cos (_root_.EuclideanGeometry.angle_nonneg _ _ _)
              (_root_.EuclideanGeometry.angle_le_pi _ _ _),
            lem_5_11_angle_splitPoint]
        rw [hang_eq]
        exact hT.isCandidateOptimal.1 vs zu zw
          ((T.graph.mem_neighborFinset _ _).mp hzu_in)
            ((T.graph.mem_neighborFinset _ _).mp hzw_in) hzuw_ne
      · have hsum0 := (hT.doubledFermatPoint_geometry i).2.2.2.2.1
        rw [hN_fermat i] at hadj_u hadj_w
        simp only [Finset.mem_insert, Finset.mem_singleton] at hadj_u hadj_w
        have hne_map : ∀ (w : Fin (2 * d) ⊕ ↥T.steinerPoints ⊕ Fin d), w ≠ .inr (.inr i) →
            hT.doubledVertexMap (.inr (.inr i)) ≠ hT.doubledVertexMap w :=
          fun w hne h ↦ hne (hT.doubledVertexMap_injective h).symm
        have hne_xa : hT.doubledFermatPoint i ≠ simplexVertex (2 * d) ⟨2 * i.val, by omega⟩ :=
          hne_map (.inl ⟨2 * i.val, by omega⟩) (by simp)
        have hne_xb : hT.doubledFermatPoint i ≠ simplexVertex (2 * d) ⟨2 * i.val + 1, by omega⟩ :=
          hne_map (.inl ⟨2 * i.val + 1, by omega⟩) (by simp)
        have hne_xs : hT.doubledFermatPoint i ≠
            splitPoint (hT.steinerNeighbor i : EuclideanSpace ℝ (Fin d)) :=
          hne_map (.inr (.inl (hT.steinerNeighbor i))) (by simp)
        rcases hadj_u with rfl | rfl | rfl <;> rcases hadj_w with rfl | rfl | rfl
        all_goals try exact (huw_ne rfl).elim
        · exact (hangle_of_sum3 hne_xa hne_xb hsum0 (norm_unitVec hne_xs)).ge
        · exact (hangle_of_sum3 hne_xa hne_xs (by abel_nf at hsum0 ⊢; exact hsum0)
            (norm_unitVec hne_xb)).ge
        · exact (hangle_of_sum3 hne_xb hne_xa (by abel_nf at hsum0 ⊢; exact hsum0)
            (norm_unitVec hne_xs)).ge
        · exact (hangle_of_sum3 hne_xb hne_xs (by abel_nf at hsum0 ⊢; exact hsum0)
            (norm_unitVec hne_xa)).ge
        · exact (hangle_of_sum3 hne_xs hne_xa (by abel_nf at hsum0 ⊢; exact hsum0)
            (norm_unitVec hne_xb)).ge
        · exact (hangle_of_sum3 hne_xs hne_xb (by abel_nf at hsum0 ⊢; exact hsum0)
            (norm_unitVec hne_xa)).ge
    · obtain ⟨wv, rfl⟩ := eW.surjective v
      rw [T'.vertexDegree_eq_degree, show eW wv = hiso wv from rfl, hiso.degree_eq wv,
        ← _root_.SimpleGraph.card_neighborFinset_eq_degree]
      rcases wv with k | (s | i)
      · exact (hvP (simplexVertex_mem_regularSimplexTerminals (2 * d) k)).elim
      · rw [hN_split s, Finset.card_image_of_injective _ (hmapNbr_inj s),
          _root_.SimpleGraph.card_neighborFinset_eq_degree, ← T.vertexDegree_eq_degree]
        exact hT.isCandidateOptimal.2 _ (T.mem_steinerPoints.mp s.2).2
      · rw [hN_fermat i, Finset.card_insert_of_notMem, Finset.card_pair]
        · intro h; exact nomatch h
        · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Fin.ext_iff,
            reduceCtorEq, or_false]
          omega
  have hterm_nbr : ∀ (k : Fin (2 * d)) (z : ↥T'.vertices),
      T'.graph.Adj ⟨simplexVertex (2 * d) k,
        T'.subset_vertices (simplexVertex_mem_regularSimplexTerminals (2 * d) k)⟩ z →
      (z : EuclideanSpace ℝ (Fin (2 * d))) = hT.doubledFermatPoint ⟨k.val / 2, by omega⟩ := by
    intro k z hadj
    obtain ⟨wz, rfl⟩ := eW.surjective z
    have hk_eW : (⟨simplexVertex (2 * d) k,
        T'.subset_vertices (simplexVertex_mem_regularSimplexTerminals (2 * d) k)⟩ : ↥T'.vertices) =
        hiso (.inl k) := Subtype.ext rfl
    rw [hk_eW] at hadj
    have hadj_idx : wz ∈ hT.doubledIndexGraph.neighborFinset (.inl k) :=
      (hT.doubledIndexGraph.mem_neighborFinset _ _).mpr (hiso.map_rel_iff.mp hadj)
    rw [hN_term k, Finset.mem_singleton] at hadj_idx
    subst hadj_idx
    rfl
  have hterm_gt' : ∀ (k : Fin (2 * d)) (z : ↥T'.vertices),
      T'.graph.Adj ⟨simplexVertex (2 * d) k,
        T'.subset_vertices (simplexVertex_mem_regularSimplexTerminals (2 * d) k)⟩ z →
      1 / Real.sqrt 3 < dist (simplexVertex (2 * d) k) (z : _) := by
    intro k z hadj
    rw [hterm_nbr k z hadj, hT.dist_simplexVertex_doubledFermatPoint k]
    have hsq : (1 / Real.sqrt 3) ^ 2 < (Real.sqrt (2 / 3)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    by_contra! hle
    linarith [pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2]
  have hcost_eq : T'.cost =
      T.cost / Real.sqrt 2 - (d : ℝ) / Real.sqrt 6 + (2 * (d : ℝ)) * Real.sqrt (2 / 3) := by
    have hiso_cost : T'.cost =
        ∑ ed ∈ hT.doubledIndexGraph.edgeFinset, edgeLength hT.doubledVertexMap ed := by
      rw [SteinerTree.cost_eq_sum]
      refine Finset.sum_bij (fun ed _ ↦ Sym2.map hiso.symm ed)
        (fun ed hed ↦ by
          rw [_root_.SimpleGraph.mem_edgeFinset] at hed ⊢
          induction ed using Sym2.ind with | _ a b => exact hiso.symm.map_rel_iff.mpr hed)
        (fun _ _ _ _ h ↦ Sym2.map.injective hiso.symm.injective h)
        (fun ed hed ↦ ⟨Sym2.map hiso ed,
          by rw [_root_.SimpleGraph.mem_edgeFinset] at hed ⊢
             induction ed using Sym2.ind with | _ a b => exact hiso.map_rel_iff.mpr hed,
          by simp [Sym2.map_map]⟩)
        (fun ed _ ↦ by induction ed using Sym2.ind with | _ a b =>
          obtain ⟨wa, rfl⟩ := eW.surjective a; obtain ⟨wb, rfl⟩ := eW.surjective b
          have hmap : Sym2.map (⇑hiso.symm) s(eW wa, eW wb) =
              s(eW.symm (eW wa), eW.symm (eW wb)) := rfl
          rw [hmap, edgeLength_mk, edgeLength_mk]; simp [heW_val])
    rw [hiso_cost]
    obtain ⟨hE_sub, _, hG'_part, hdisj_AB, hdisj_ABC, _, _, _, hsum_A, hsum_B, hsum_C⟩ :=
      hT.doubledIndexGraph_edgeFinset_decomp
    have hT_split :
        (∑ ed ∈ T.graph.edgeFinset \ hT.termIncidentEdges,
          edgeLength (Subtype.val : ↥T.vertices → _) ed) +
        (∑ ed ∈ hT.termIncidentEdges, edgeLength (Subtype.val : ↥T.vertices → _) ed) = T.cost := by
      rw [T.cost_eq_sum]; exact Finset.sum_sdiff hE_sub
    rw [hG'_part, Finset.sum_union hdisj_ABC, Finset.sum_union hdisj_AB, hsum_A, hsum_B, hsum_C]
    linarith [congrArg (· / Real.sqrt 2) hT_split, add_div
      (∑ ed ∈ T.graph.edgeFinset \ hT.termIncidentEdges,
        edgeLength (Subtype.val : ↥T.vertices → _) ed)
      (∑ ed ∈ hT.termIncidentEdges, edgeLength (Subtype.val : ↥T.vertices → _) ed) (Real.sqrt 2)]
  exact ⟨⟨by have := hT.three_le; omega, hfull', hcand', hterm_gt'⟩, hsp_eq, hcost_eq, hterm_nbr⟩

/-- Main structural and metric theorem for `doubleSimplexTree`:
1. `IsDoublableSimplexTree (doubleSimplexTree T hT)`;
2. `(doubleSimplexTree T hT).steinerPoints = T.steinerPoints.image splitPoint ∪
   Finset.univ.image hT.doubledFermatPoint`;
3. `(doubleSimplexTree T hT).cost = T.cost / √2 - d / √6 + (2 * d) * √(2 / 3)`. -/
theorem isDoublable_and_cost_doubleSimplexTree {d : ℕ}
    (T : SteinerTree (regularSimplexTerminals d)) (hT : IsDoublableSimplexTree T) :
    IsDoublableSimplexTree (doubleSimplexTree T hT) ∧
    (doubleSimplexTree T hT).steinerPoints = (by
      classical exact
        T.steinerPoints.image splitPoint ∪ Finset.univ.image hT.doubledFermatPoint) ∧
    (doubleSimplexTree T hT).cost =
      T.cost / Real.sqrt 2 - (d : ℝ) / Real.sqrt 6 + (2 * (d : ℝ)) * Real.sqrt (2 / 3) :=
  let h := doubleSimplexTree_core T hT; ⟨h.1, h.2.1, h.2.2.1⟩

/-- In `doubleSimplexTree T hT`, the unique Steiner neighbor of `simplexVertex (2 * d) k` is
`hT.doubledFermatPoint ⟨k.val / 2, by omega⟩`. -/
theorem doubleSimplexTree_steinerNeighbor {d : ℕ} (T : SteinerTree (regularSimplexTerminals d))
    (hT : IsDoublableSimplexTree T) (k : Fin (2 * d)) :
    ((isDoublable_and_cost_doubleSimplexTree T hT).1.steinerNeighbor k :
      EuclideanSpace ℝ (Fin (2 * d))) = hT.doubledFermatPoint ⟨k.val / 2, by omega⟩ :=
  (doubleSimplexTree_core T hT).2.2.2 k _
    ((isDoublable_and_cost_doubleSimplexTree T hT).1.adj_steinerNeighbor k)

/-- **Theorem 5.9 (`Doubling the Tree`, `arxiv.tex:586-595`)**:
for any `d ≥ 3` and any optimal Steiner tree `T` of the regular `d`-simplex, the doubling procedure
`doubleSimplexTree` produces a full, candidate-optimal Steiner tree `T'` of the regular
`2d`-simplex whose Steiner points consist of `{splitPoint s : s ∈ T.steinerPoints}` together with
the Fermat points `x_i` of the triangles `△ e_{2i} e_{2i+1} s'_i`. -/
theorem thm_5_13_double_simplex_tree {d : ℕ} (hd : 3 ≤ d)
    (T : SteinerTree (regularSimplexTerminals d)) (hopt : T.IsOptimal) :
    let hT := isDoublableSimplexTree_of_isOptimal hd T hopt
    let T' := doubleSimplexTree T hT
    T'.IsFull ∧ T'.IsCandidateOptimal ∧
    T'.steinerPoints = (by
      classical exact
        T.steinerPoints.image splitPoint ∪ Finset.univ.image hT.doubledFermatPoint) ∧
    (∀ i : Fin d, IsFermatPoint
      ![simplexVertex (2 * d) ⟨2 * i.val, by omega⟩,
        simplexVertex (2 * d) ⟨2 * i.val + 1, by omega⟩,
        splitPoint (hT.steinerNeighbor i : _)] (hT.doubledFermatPoint i)) := by
  let hT := isDoublableSimplexTree_of_isOptimal hd T hopt
  obtain ⟨hdoub', hsp', _⟩ := isDoublable_and_cost_doubleSimplexTree T hT
  exact ⟨hdoub'.isFull, hdoub'.isCandidateOptimal, hsp',
    fun i ↦ (hT.doubledFermatPoint_geometry i).2.2.2.2.2.1⟩

end Papers.arxiv_2312_01252
