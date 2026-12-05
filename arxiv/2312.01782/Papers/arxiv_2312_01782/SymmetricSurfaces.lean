module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01782.CompleteSurfaces
public import PaperLib.Combinatorics.DistanceRegular.TaylorGraph
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic

/-!
# Strongly Symmetric Incomplete Triangulations: Octahedron, 9-Torus, and Icosahedron

Concrete incomplete closed triangulated surfaces whose 1-skeletons are strongly symmetric,
together with Theorem 6.1 stationarity results and premise-free area-preserving stationary
witnesses, from Paul Hafemann and Boris Vertman, *Extremals of determinants for Laplacians on
discrete surfaces* (`arXiv:2312.01782`):

* Regular octahedron (`octahedronSurface`, `Fin 6` on `S^2`, Figure `\ref{torusbild}`):
  `octahedronSurface_graph_eq`, `octahedronSurface_eulerChar`, `octahedronSurface_not_complete`,
  `octahedronSurface_isStronglySymmetric`, `octahedron_stationary_log_det_cotanLaplacian`,
  `octahedron_stationary_log_det_normCotanLaplacian`, `octahedronOppositeEdgePerturb`,
  `octahedron_oppositeEdgePerturb_stationary_normCotanLaplacian`.
* `9`-point torus (`torus9Surface`, `Fin 9` on `T^2`, Figures `\ref{torusbild}` and
  `\ref{torus60bild}`): `torus9Surface_eulerChar`, `torus9Surface_not_complete`,
  `torus9Surface_isStronglySymmetric`, `torus9_stationary_log_det_cotanLaplacian`,
  `torus9_stationary_log_det_normCotanLaplacian`.
* Regular icosahedron (`icosahedronSurface`, `Fin 12` on `S^2`, Section 1.2):
  `icosahedronGraph_isStronglySymmetric`, `icosahedronSurface_graph_eq`,
  `icosahedronSurface_eulerChar`, `icosahedronSurface_not_complete`,
  `icosahedronSurface_isStronglySymmetric`, `icosahedron_stationary_log_det_cotanLaplacian`,
  `icosahedron_stationary_log_det_normCotanLaplacian`, `icosahedronOppositeEdgePerturb`,
  `icosahedron_oppositeEdgePerturb_stationary_normCotanLaplacian`.

## Source correspondence (`HafVer-final.tex`)

* Section 1.2, Figures `\ref{torusbild}` & `\ref{torus60bild}` (lines 289–443), and Section 6
  (Theorem `\ref{main2}` / `\ref{incomplete-th}`): `octahedronSurface`, `torus9Surface`,
  `icosahedronSurface`, and their Theorem 6.1 instantiations.

## Formalization Notes

None for the statements in this module.
-/

public section

namespace Papers.arxiv_2312_01782

open Filter Set Topology

/-! ### Strongly Symmetric Incomplete Triangulations: Octahedron, 9-Torus, and Icosahedron -/

section StronglySymmetricSurfaces

private lemma dist_eq_of_diam_two {V : Type*} [Fintype V] [DecidableEq V]
    (T : DiscreteConformal.TriangulatedSurface V)
    (htwo : ∀ i j : V, i ≠ j → s(i, j) ∉ T.edges →
      ∃ w : V, s(i, w) ∈ T.edges ∧ s(w, j) ∈ T.edges) (i j : V) :
    T.graph.dist i j = if i = j then 0 else if s(i, j) ∈ T.edges then 1 else 2 := by
  split_ifs with hij hadj
  · subst hij; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr ((T.graph_adj_iff i j).mpr hadj)
  · have hne0 : T.graph.dist i j ≠ 0 :=
      fun h0 ↦ hij (T.graph_connected.dist_eq_zero_iff.mp h0)
    have hne1 : T.graph.dist i j ≠ 1 := fun h1 ↦
      hadj ((T.graph_adj_iff i j).mp (SimpleGraph.dist_eq_one_iff_adj.mp h1))
    obtain ⟨w, hiw, hwj⟩ := htwo i j hij hadj
    have hle : T.graph.dist i j ≤ 2 :=
      (SimpleGraph.dist_le (SimpleGraph.Walk.cons ((T.graph_adj_iff i w).mpr hiw)
        (SimpleGraph.Walk.cons ((T.graph_adj_iff w j).mpr hwj) SimpleGraph.Walk.nil))).trans
        (by simp)
    omega

/-- Edge set of the regular octahedron triangulation of $S^2$ on `Fin 6` (with antipodes
`(0, 5)`, `(1, 4)`, and `(2, 3)` matching `SimpleGraph.octahedronGraph`). -/
def octahedronEdges : Finset (Sym2 (Fin 6)) :=
  {s(0, 1), s(0, 2), s(0, 4), s(0, 3), s(5, 1), s(5, 2), s(5, 4), s(5, 3),
   s(1, 2), s(2, 4), s(4, 3), s(3, 1)}

/-- Face set of the regular octahedron triangulation of $S^2$ on `Fin 6` ($8$ triangular faces). -/
def octahedronFaces : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 2, 4}, {0, 4, 3}, {0, 3, 1}, {5, 1, 2}, {5, 2, 4}, {5, 4, 3}, {5, 3, 1}}

/-- Concrete 6-vertex triangulated sphere (`octahedronSurface : TriangulatedSurface (Fin 6)`). -/
def octahedronSurface : DiscreteConformal.TriangulatedSurface (Fin 6) where
  edges := octahedronEdges
  faces := octahedronFaces
  edge_not_isDiag := by decide
  face_card := by decide
  edge_mem_of_face := by decide
  edge_incident_two_faces := by decide
  vertex_in_face := by decide
  connected := by
    have hadj_iff : ∀ a b : Fin 6, s(a, b) ∈ octahedronEdges → a ≠ b →
        (SimpleGraph.fromEdgeSet (octahedronEdges : Set (Sym2 (Fin 6)))).Adj a b :=
      fun a b h1 h2 ↦
        (@SimpleGraph.fromEdgeSet_adj (V := Fin 6)
          (s := (octahedronEdges : Set (Sym2 (Fin 6)))) a b).mpr ⟨h1, h2⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
    · by_cases hadj : s(u, v) ∈ octahedronEdges
      · exact ⟨SimpleGraph.Walk.cons (hadj_iff u v hadj huv) SimpleGraph.Walk.nil⟩
      · have hmid : ∃ w : Fin 6, s(u, w) ∈ octahedronEdges ∧ s(w, v) ∈ octahedronEdges ∧
            u ≠ w ∧ w ≠ v := by revert u v huv hadj; decide
        obtain ⟨w, huw, hwv, h1, h2⟩ := hmid
        exact ⟨SimpleGraph.Walk.cons (hadj_iff u w huw h1)
          (SimpleGraph.Walk.cons (hadj_iff w v hwv h2) SimpleGraph.Walk.nil)⟩
  vertex_link_connected := fun v ↦ by
    let cyc : Fin 6 → List (Fin 6) :=
      ![[1, 2, 4, 3], [0, 2, 5, 3], [0, 1, 5, 4], [0, 1, 5, 4], [0, 2, 5, 3], [1, 2, 4, 3]]
    exact vertexLinkGraph_connected_of_list (cyc v)
      (by revert v; decide) (by revert v; decide)
      (fun i ↦ by revert v i; decide) (fun w hw ↦ by revert v w hw; decide)

/-- Edge finset of `octahedronSurface`. -/
@[simp]
lemma octahedronSurface_edges : octahedronSurface.edges = octahedronEdges := by rfl

/-- Face finset of `octahedronSurface`. -/
@[simp]
lemma octahedronSurface_faces : octahedronSurface.faces = octahedronFaces := by rfl

/-- The 1-skeleton of `octahedronSurface` coincides with `SimpleGraph.octahedronGraph`. -/
theorem octahedronSurface_graph_eq :
    octahedronSurface.graph = SimpleGraph.octahedronGraph := by
  ext u v
  rw [octahedronSurface.graph_adj_iff, octahedronSurface_edges, SimpleGraph.octahedronGraph_adj]
  revert u v; decide

/-- Number of edges in `octahedronEdges` (`12`). -/
@[simp]
lemma octahedronEdges_card : octahedronEdges.card = 12 := by decide

/-- Number of faces in `octahedronFaces` (`8`). -/
@[simp]
lemma octahedronFaces_card : octahedronFaces.card = 8 := by decide

/-- Number of edges of `octahedronSurface` (`12`). -/
lemma octahedronSurface_card_edges : octahedronSurface.edges.card = 12 := by simp

/-- Number of faces of `octahedronSurface` (`8`). -/
lemma octahedronSurface_card_faces : octahedronSurface.faces.card = 8 := by simp

/-- The regular octahedron triangulation of $S^2$ has Euler characteristic $\chi = 2$. -/
@[simp]
theorem octahedronSurface_eulerChar : octahedronSurface.eulerChar = 2 := by
  rw [DiscreteConformal.TriangulatedSurface.eulerChar_def, Fintype.card_fin,
    octahedronSurface_card_edges, octahedronSurface_card_faces]
  norm_num

/-- The regular octahedron 1-skeleton is **not** complete (antipodes `0` and `5` are non-adjacent).
-/
theorem octahedronSurface_not_complete :
    ¬ ∀ i j : Fin 6, i ≠ j → octahedronSurface.graph.Adj i j := by
  intro h
  have hadj := (octahedronSurface.graph_adj_iff 0 5).mp (h 0 5 (by decide))
  rw [octahedronSurface_edges] at hadj
  revert hadj; decide

private def octDist (i j : Fin 6) : ℕ :=
  if i = j then 0 else if s(i, j) ∈ octahedronEdges then 1 else 2

private lemma octahedron_dist_eq (i j : Fin 6) :
    octahedronSurface.graph.dist i j = octDist i j := by
  classical
  exact dist_eq_of_diam_two octahedronSurface (fun a b hab hadj ↦ by
    rw [octahedronSurface_edges] at hadj ⊢; revert a b hab hadj; decide) i j

private def octAlphaByDist (d s : ℕ) : ℕ :=
  match d, s with
  | 0, 1 => 4
  | 1, 0 => 1
  | 1, 1 => 2
  | 1, 2 => 1
  | 2, 1 => 4
  | _, _ => 0

/-- The 1-skeleton of `octahedronSurface` is strongly symmetric. -/
theorem octahedronSurface_isStronglySymmetric :
    IsStronglySymmetric octahedronSurface.graph := by
  classical
  let octAlpha : ℕ → Fin 6 → Fin 6 → ℕ := fun s i j ↦
    (Finset.univ.filter fun k : Fin 6 ↦ s(i, k) ∈ octahedronEdges ∧ octDist k j = s).card
  have halpha_eq : ∀ s i j, alpha octahedronSurface.graph s i j = octAlpha s i j := by
    intro s i j
    rw [alpha_eq_card_filter octahedronSurface.graph_connected s j]
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
      octahedronSurface.graph_adj_iff, octahedronSurface_edges, octahedron_dist_eq]
  have hby : ∀ (r : Fin 3) (i j : Fin 6),
      octAlpha r.val i j = octAlphaByDist (octDist i j) r.val := by decide
  refine isStronglySymmetric_iff.mpr
    ⟨octahedronSurface.graph_connected, ⟨0, 1, by decide⟩, fun s i j v w hdist ↦ ?_⟩
  rw [octahedron_dist_eq, octahedron_dist_eq] at hdist
  rw [halpha_eq, halpha_eq]
  by_cases hs : s < 3
  · rw [hby ⟨s, hs⟩ i j, hby ⟨s, hs⟩ v w, hdist]
  · have hzero : ∀ a b : Fin 6, octAlpha s a b = 0 := fun a b ↦
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ⟨_, hk⟩ ↦ by
        have hle : octDist k b ≤ 2 := by dsimp [octDist]; split_ifs <;> omega
        omega)
    rw [hzero i j, hzero v w]

/-- Stationarity of the unnormalized cotangent Laplacian log-determinant
(`stationary_log_det_cotanLaplacian_stronglySymmetric`) on `octahedronSurface`. -/
theorem octahedron_stationary_log_det_cotanLaplacian
    (l : ℝ → Sym2 (Fin 6) → ℝ)
    (hl_diff : ∀ e ∈ octahedronSurface.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ octahedronSurface.edges, l 0 e = 1) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (cotanLaplacian octahedronSurface (l ε)))) 0 0 :=
  stationary_log_det_cotanLaplacian_stronglySymmetric octahedronSurface
    octahedronSurface_isStronglySymmetric l hl_diff
    (isDiscreteMetric_of_eq_on_edges octahedronSurface zero_lt_one hl0)
    fun _ hf _ hi ↦ faceAngleAt_const octahedronSurface (l 0) zero_lt_one hl0 hf hi

/-- Stationarity of the area-normalized cotangent Laplacian log-determinant
(`stationary_log_det_normCotanLaplacian_stronglySymmetric`) on `octahedronSurface`. -/
theorem octahedron_stationary_log_det_normCotanLaplacian
    (l : ℝ → Sym2 (Fin 6) → ℝ)
    (hl_diff : ∀ e ∈ octahedronSurface.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ octahedronSurface.edges, l 0 e = 1)
    (harea : deriv (fun ε ↦ totalArea octahedronSurface (l ε)) 0 = 0) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (normCotanLaplacian octahedronSurface (l ε)))) 0 0 :=
  stationary_log_det_normCotanLaplacian_stronglySymmetric octahedronSurface
    octahedronSurface_isStronglySymmetric l hl_diff
    (isDiscreteMetric_of_eq_on_edges octahedronSurface zero_lt_one hl0)
    (fun _ hf _ hi ↦ faceAngleAt_const octahedronSurface (l 0) zero_lt_one hl0 hf hi) harea

/-- Antipodal-edge perturbation on `Fin 6` assigning `1 + ε` to `s(0, 1)`, `1 - ε` to `s(5, 4)`,
and `1` to all other edges of `octahedronSurface`. -/
def octahedronOppositeEdgePerturb (ε : ℝ) (e : Sym2 (Fin 6)) : ℝ :=
  if e = s(0, 1) then 1 + ε else if e = s(5, 4) then 1 - ε else 1

/-- Concrete non-constant first-order area-preserving variation on the incomplete strongly
symmetric surface `octahedronSurface` witnessing all hypotheses of
`stationary_log_det_normCotanLaplacian_stronglySymmetric` simultaneously with zero remaining
premises. -/
theorem octahedron_oppositeEdgePerturb_stationary_normCotanLaplacian :
    (¬ ∀ i j : Fin 6, i ≠ j → octahedronSurface.graph.Adj i j) ∧
      deriv (fun ε ↦ octahedronOppositeEdgePerturb ε s(0, 1)) 0 = 1 ∧
      deriv (fun ε ↦ totalArea octahedronSurface (octahedronOppositeEdgePerturb ε)) 0 = 0 ∧
      HasDerivAt (fun ε ↦ Real.log (pseudoDet
        (normCotanLaplacian octahedronSurface (octahedronOppositeEdgePerturb ε)))) 0 0 := by
  obtain ⟨hl_diff, hl0, hderiv_e⟩ :=
    edgePerturb_diff_zero_deriv s((0 : Fin 6), 1) s(5, 4)
  let σ : Fin 6 ≃ Fin 6 := ⟨![5, 4, 2, 3, 1, 0], ![5, 4, 2, 3, 1, 0],
    fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have harea : deriv (fun ε ↦ totalArea octahedronSurface (octahedronOppositeEdgePerturb ε)) 0 =
      0 :=
    deriv_totalArea_eq_zero_of_even octahedronSurface octahedronOppositeEdgePerturb
      (fun e _ ↦ hl_diff e) (fun e _ ↦ congrFun hl0 e)
      fun ε ↦ totalArea_map_equiv octahedronSurface σ (by decide) _ _ fun u v ↦ by
        fin_cases u <;> fin_cases v <;> simp [σ, octahedronOppositeEdgePerturb, sub_eq_add_neg]
  exact ⟨octahedronSurface_not_complete, hderiv_e, harea,
    octahedron_stationary_log_det_normCotanLaplacian
      octahedronOppositeEdgePerturb (fun e _ ↦ hl_diff e) (fun e _ ↦ congrFun hl0 e) harea⟩

/-- Flattened vertex index `x + 3 * y` for `(x, y) ∈ Fin 3 × Fin 3` on `Fin 9`. -/
def torusVert (x y : Fin 3) : Fin 9 := ⟨x.val + 3 * y.val, by omega⟩

/-- Edge set of the 9-point triangulation of the 2-torus (`27` edges on `Fin 3 × Fin 3 ≃ Fin 9`,
forming horizontal, vertical, and diagonal grid edges modulo `3`). -/
def torus9Edges : Finset (Sym2 (Fin 9)) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion fun p ↦
    {s(torusVert p.1 p.2, torusVert (p.1 + 1) p.2),
     s(torusVert p.1 p.2, torusVert p.1 (p.2 + 1)),
     s(torusVert p.1 p.2, torusVert (p.1 + 1) (p.2 + 1))}

/-- Face set of the 9-point triangulation of the 2-torus (`18` triangular faces). -/
def torus9Faces : Finset (Finset (Fin 9)) :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion fun p ↦
    {{torusVert p.1 p.2, torusVert (p.1 + 1) p.2, torusVert (p.1 + 1) (p.2 + 1)},
     {torusVert p.1 p.2, torusVert p.1 (p.2 + 1), torusVert (p.1 + 1) (p.2 + 1)}}

/-- Concrete 9-vertex triangulated torus (`torus9Surface : TriangulatedSurface (Fin 9)`). -/
def torus9Surface : DiscreteConformal.TriangulatedSurface (Fin 9) where
  edges := torus9Edges
  faces := torus9Faces
  edge_not_isDiag := by decide
  face_card := by
    intro f hf
    simp only [torus9Faces, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hf
    rcases hf with ⟨⟨x, y⟩, rfl | rfl⟩ <;> (revert x y; decide)
  edge_mem_of_face := by
    intro f hf i hi j hj hij
    simp only [torus9Faces, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hf
    rcases hf with ⟨⟨x, y⟩, rfl | rfl⟩ <;> (revert x y i j hi hj hij; decide)
  edge_incident_two_faces := by decide
  vertex_in_face := by decide
  connected := by
    have hadj_iff : ∀ a b : Fin 9, s(a, b) ∈ torus9Edges → a ≠ b →
        (SimpleGraph.fromEdgeSet (torus9Edges : Set (Sym2 (Fin 9)))).Adj a b :=
      fun a b h1 h2 ↦
        (@SimpleGraph.fromEdgeSet_adj (V := Fin 9)
          (s := (torus9Edges : Set (Sym2 (Fin 9)))) a b).mpr ⟨h1, h2⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
    · by_cases hadj : s(u, v) ∈ torus9Edges
      · exact ⟨SimpleGraph.Walk.cons (hadj_iff u v hadj huv) SimpleGraph.Walk.nil⟩
      · have hmid : ∃ w : Fin 9, s(u, w) ∈ torus9Edges ∧ s(w, v) ∈ torus9Edges ∧
            u ≠ w ∧ w ≠ v := by revert u v huv hadj; decide
        obtain ⟨w, huw, hwv, h1, h2⟩ := hmid
        exact ⟨SimpleGraph.Walk.cons (hadj_iff u w huw h1)
          (SimpleGraph.Walk.cons (hadj_iff w v hwv h2) SimpleGraph.Walk.nil)⟩
  vertex_link_connected := fun v ↦ by
    let x : Fin 3 := ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩
    let y : Fin 3 := ⟨v.val / 3, by omega⟩
    let cyc : List (Fin 9) :=
      [torusVert (x + 1) y, torusVert (x + 1) (y + 1), torusVert x (y + 1),
       torusVert (x + 2) y, torusVert (x + 2) (y + 2), torusVert x (y + 2)]
    exact vertexLinkGraph_connected_of_list cyc (by simp [cyc])
      (by revert v; decide) (fun i ↦ by revert v i; decide)
      (fun w hw ↦ by revert v w hw; decide)

/-- Edge finset of `torus9Surface`. -/
@[simp]
lemma torus9Surface_edges : torus9Surface.edges = torus9Edges := by rfl

/-- Face finset of `torus9Surface`. -/
@[simp]
lemma torus9Surface_faces : torus9Surface.faces = torus9Faces := by rfl

/-- Number of edges in `torus9Edges` (`27`). -/
@[simp]
lemma torus9Edges_card : torus9Edges.card = 27 := by decide

/-- Number of faces in `torus9Faces` (`18`). -/
@[simp]
lemma torus9Faces_card : torus9Faces.card = 18 := by decide

/-- Number of edges of `torus9Surface` (`27`). -/
lemma torus9Surface_card_edges : torus9Surface.edges.card = 27 := by simp

/-- Number of faces of `torus9Surface` (`18`). -/
lemma torus9Surface_card_faces : torus9Surface.faces.card = 18 := by simp

/-- The 9-point triangulation of the 2-torus has Euler characteristic $\chi = 0$. -/
@[simp]
theorem torus9Surface_eulerChar : torus9Surface.eulerChar = 0 := by
  rw [DiscreteConformal.TriangulatedSurface.eulerChar_def, Fintype.card_fin,
    torus9Surface_card_edges, torus9Surface_card_faces]
  norm_num

/-- The 1-skeleton of `torus9Surface` is **not** complete (vertices `0` and `5` are at graph
distance `2`). -/
theorem torus9Surface_not_complete :
    ¬ ∀ i j : Fin 9, i ≠ j → torus9Surface.graph.Adj i j := by
  intro h
  have hadj := (torus9Surface.graph_adj_iff 0 5).mp (h 0 5 (by decide))
  rw [torus9Surface_edges] at hadj
  revert hadj; decide

private def torusDist (i j : Fin 9) : ℕ :=
  if i = j then 0 else if s(i, j) ∈ torus9Edges then 1 else 2

private lemma torus9_dist_eq (i j : Fin 9) :
    torus9Surface.graph.dist i j = torusDist i j := by
  classical
  exact dist_eq_of_diam_two torus9Surface (fun a b hab hadj ↦ by
    rw [torus9Surface_edges] at hadj ⊢; revert a b hab hadj; decide) i j

private def torusAlphaByDist (d s : ℕ) : ℕ :=
  match d, s with
  | 0, 1 => 6
  | 1, 0 => 1
  | 1, 1 => 3
  | 1, 2 => 2
  | 2, 1 => 6
  | _, _ => 0

/-- The 1-skeleton of `torus9Surface` is strongly symmetric. -/
theorem torus9Surface_isStronglySymmetric :
    IsStronglySymmetric torus9Surface.graph := by
  classical
  let torusAlpha : ℕ → Fin 9 → Fin 9 → ℕ := fun s i j ↦
    (Finset.univ.filter fun k : Fin 9 ↦ s(i, k) ∈ torus9Edges ∧ torusDist k j = s).card
  have halpha_eq : ∀ s i j, alpha torus9Surface.graph s i j = torusAlpha s i j := by
    intro s i j
    rw [alpha_eq_card_filter torus9Surface.graph_connected s j]
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
      torus9Surface.graph_adj_iff, torus9Surface_edges, torus9_dist_eq]
  have hby : ∀ (r : Fin 3) (i j : Fin 9),
      torusAlpha r.val i j = torusAlphaByDist (torusDist i j) r.val := by decide
  refine isStronglySymmetric_iff.mpr
    ⟨torus9Surface.graph_connected, ⟨0, 1, by decide⟩, fun s i j v w hdist ↦ ?_⟩
  rw [torus9_dist_eq, torus9_dist_eq] at hdist
  rw [halpha_eq, halpha_eq]
  by_cases hs : s < 3
  · rw [hby ⟨s, hs⟩ i j, hby ⟨s, hs⟩ v w, hdist]
  · have hzero : ∀ a b : Fin 9, torusAlpha s a b = 0 := fun a b ↦
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ⟨_, hk⟩ ↦ by
        have hle : torusDist k b ≤ 2 := by dsimp [torusDist]; split_ifs <;> omega
        omega)
    rw [hzero i j, hzero v w]

/-- Stationarity of the unnormalized cotangent Laplacian log-determinant
(`stationary_log_det_cotanLaplacian_stronglySymmetric`) on the 9-point torus `torus9Surface`. -/
theorem torus9_stationary_log_det_cotanLaplacian
    (l : ℝ → Sym2 (Fin 9) → ℝ)
    (hl_diff : ∀ e ∈ torus9Surface.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ torus9Surface.edges, l 0 e = 1) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (cotanLaplacian torus9Surface (l ε)))) 0 0 :=
  stationary_log_det_cotanLaplacian_stronglySymmetric torus9Surface
    torus9Surface_isStronglySymmetric l hl_diff
    (isDiscreteMetric_of_eq_on_edges torus9Surface zero_lt_one hl0)
    fun _ hf _ hi ↦ faceAngleAt_const torus9Surface (l 0) zero_lt_one hl0 hf hi

/-- Stationarity of the area-normalized cotangent Laplacian log-determinant
(`stationary_log_det_normCotanLaplacian_stronglySymmetric`) on the 9-point torus `torus9Surface`. -/
theorem torus9_stationary_log_det_normCotanLaplacian
    (l : ℝ → Sym2 (Fin 9) → ℝ)
    (hl_diff : ∀ e ∈ torus9Surface.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ torus9Surface.edges, l 0 e = 1)
    (harea : deriv (fun ε ↦ totalArea torus9Surface (l ε)) 0 = 0) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (normCotanLaplacian torus9Surface (l ε)))) 0 0 :=
  stationary_log_det_normCotanLaplacian_stronglySymmetric torus9Surface
    torus9Surface_isStronglySymmetric l hl_diff
    (isDiscreteMetric_of_eq_on_edges torus9Surface zero_lt_one hl0)
    (fun _ hf _ hi ↦ faceAngleAt_const torus9Surface (l 0) zero_lt_one hl0 hf hi) harea

/-- The regular icosahedron 1-skeleton `SimpleGraph.icosahedronGraph` is strongly symmetric. -/
theorem icosahedronGraph_isStronglySymmetric :
    IsStronglySymmetric SimpleGraph.icosahedronGraph :=
  IsDistanceRegularGraph.isStronglySymmetric
    SimpleGraph.isDistanceRegularOfDiam_icosahedronGraph.isDistanceRegularGraph ⟨10, 0, by decide⟩

/-- Edge set of the regular icosahedron triangulation of $S^2$ on `Fin 12` ($30$ edges matching
`SimpleGraph.icosahedronGraph`). -/
def icosahedronEdges : Finset (Sym2 (Fin 12)) :=
  {s(10, 0), s(10, 1), s(10, 2), s(10, 3), s(10, 4),
   s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0),
   s(0, 5), s(0, 6), s(1, 6), s(1, 7), s(2, 7),
   s(2, 8), s(3, 8), s(3, 9), s(4, 9), s(4, 5),
   s(5, 6), s(6, 7), s(7, 8), s(8, 9), s(9, 5),
   s(11, 5), s(11, 6), s(11, 7), s(11, 8), s(11, 9)}

/-- Face set of the regular icosahedron triangulation of $S^2$ on `Fin 12` ($20$ triangular
faces). -/
def icosahedronFaces : Finset (Finset (Fin 12)) :=
  {{10, 0, 1}, {10, 1, 2}, {10, 2, 3}, {10, 3, 4}, {10, 4, 0},
   {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9}, {4, 0, 5},
   {0, 5, 6}, {1, 6, 7}, {2, 7, 8}, {3, 8, 9}, {4, 9, 5},
   {11, 5, 6}, {11, 6, 7}, {11, 7, 8}, {11, 8, 9}, {11, 9, 5}}

private lemma fromEdgeSet_icosahedronEdges_eq :
    SimpleGraph.fromEdgeSet (icosahedronEdges : Set (Sym2 (Fin 12))) =
      SimpleGraph.icosahedronGraph := by
  ext u v
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, SimpleGraph.icosahedronGraph_adj]
  revert u v; decide

private lemma icosahedronFaces_mem_iff (g : Finset (Fin 12)) :
    g ∈ icosahedronFaces ↔
      g = {10, 0, 1} ∨ g = {10, 1, 2} ∨ g = {10, 2, 3} ∨ g = {10, 3, 4} ∨ g = {10, 4, 0} ∨
      g = {0, 1, 6} ∨ g = {1, 2, 7} ∨ g = {2, 3, 8} ∨ g = {3, 4, 9} ∨ g = {4, 0, 5} ∨
      g = {0, 5, 6} ∨ g = {1, 6, 7} ∨ g = {2, 7, 8} ∨ g = {3, 8, 9} ∨ g = {4, 9, 5} ∨
      g = {11, 5, 6} ∨ g = {11, 6, 7} ∨ g = {11, 7, 8} ∨ g = {11, 8, 9} ∨ g = {11, 9, 5} := by
  simp only [icosahedronFaces, Finset.mem_insert, Finset.mem_singleton]

/-- Concrete 12-vertex triangulated sphere (`icosahedronSurface : TriangulatedSurface (Fin 12)`),
whose 1-skeleton is `SimpleGraph.icosahedronGraph` and whose Euler characteristic is `2`. -/
def icosahedronSurface : DiscreteConformal.TriangulatedSurface (Fin 12) where
  edges := icosahedronEdges
  faces := icosahedronFaces
  edge_not_isDiag := by decide
  face_card := by
    intro f hf
    rcases (icosahedronFaces_mem_iff f).mp hf with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  edge_mem_of_face := by
    intro f hf i hi j hj hij
    rcases (icosahedronFaces_mem_iff f).mp hf with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (revert i j hi hj hij; decide)
  edge_incident_two_faces := by decide
  vertex_in_face := by decide
  connected := fromEdgeSet_icosahedronEdges_eq ▸ SimpleGraph.connected_icosahedronGraph
  vertex_link_connected := fun v ↦ by
    let cyc : Fin 12 → List (Fin 12) :=
      ![[10, 1, 6, 5, 4], [10, 2, 7, 6, 0], [10, 3, 8, 7, 1], [10, 4, 9, 8, 2],
        [10, 0, 5, 9, 3], [11, 6, 0, 4, 9], [11, 7, 1, 0, 5], [11, 8, 2, 1, 6],
        [11, 9, 3, 2, 7], [11, 5, 4, 3, 8], [0, 1, 2, 3, 4], [5, 6, 7, 8, 9]]
    have hne : ∀ u : Fin 12, cyc u ≠ [] := by decide
    have hedge : ∀ u : Fin 12, ∀ x ∈ cyc u, s(u, x) ∈ icosahedronEdges := by decide
    have hchain : ∀ u : Fin 12, ∀ i : Fin ((cyc u).length - 1),
        (cyc u)[i.1] ≠ (cyc u)[i.1 + 1] ∧
          ({u, (cyc u)[i.1], (cyc u)[i.1 + 1]} : Finset (Fin 12)) ∈ icosahedronFaces := by
      decide
    have hcov : ∀ u w : Fin 12, s(u, w) ∈ icosahedronEdges → w ∈ cyc u := by decide
    exact vertexLinkGraph_connected_of_list (cyc v) (hne v) (hedge v) (hchain v) (hcov v)

/-- Edge finset of `icosahedronSurface`. -/
@[simp]
lemma icosahedronSurface_edges : icosahedronSurface.edges = icosahedronEdges := by rfl

/-- Face finset of `icosahedronSurface`. -/
@[simp]
lemma icosahedronSurface_faces : icosahedronSurface.faces = icosahedronFaces := by rfl

/-- Number of edges in `icosahedronEdges` (`30`). -/
@[simp]
lemma icosahedronEdges_card : icosahedronEdges.card = 30 := by decide

/-- Number of faces in `icosahedronFaces` (`20`). -/
@[simp]
lemma icosahedronFaces_card : icosahedronFaces.card = 20 := by decide

/-- Number of edges of `icosahedronSurface` (`30`). -/
lemma icosahedronSurface_card_edges : icosahedronSurface.edges.card = 30 := by simp

/-- Number of faces of `icosahedronSurface` (`20`). -/
lemma icosahedronSurface_card_faces : icosahedronSurface.faces.card = 20 := by simp

/-- The regular icosahedron triangulation of $S^2$ has Euler characteristic $\chi = 2$. -/
@[simp]
theorem icosahedronSurface_eulerChar : icosahedronSurface.eulerChar = 2 := by
  rw [DiscreteConformal.TriangulatedSurface.eulerChar_def, Fintype.card_fin,
    icosahedronSurface_card_edges, icosahedronSurface_card_faces]
  norm_num

/-- The 1-skeleton of `icosahedronSurface` coincides with `SimpleGraph.icosahedronGraph`. -/
theorem icosahedronSurface_graph_eq :
    icosahedronSurface.graph = SimpleGraph.icosahedronGraph := by
  rw [icosahedronSurface.graph_def, icosahedronSurface_edges, fromEdgeSet_icosahedronEdges_eq]

/-- The regular icosahedron 1-skeleton is **not** complete (antipodes `0` and `11` are
non-adjacent). -/
theorem icosahedronSurface_not_complete :
    ¬ ∀ i j : Fin 12, i ≠ j → icosahedronSurface.graph.Adj i j := by
  intro h
  have hadj := (icosahedronSurface.graph_adj_iff 0 11).mp (h 0 11 (by decide))
  rw [icosahedronSurface_edges] at hadj
  revert hadj; decide

/-- The 1-skeleton of `icosahedronSurface` is strongly symmetric. -/
theorem icosahedronSurface_isStronglySymmetric :
    IsStronglySymmetric icosahedronSurface.graph := by
  rw [icosahedronSurface_graph_eq]
  exact icosahedronGraph_isStronglySymmetric

/-- Stationarity of the unnormalized cotangent Laplacian log-determinant
(`stationary_log_det_cotanLaplacian_stronglySymmetric`) on `icosahedronSurface`. -/
theorem icosahedron_stationary_log_det_cotanLaplacian
    (l : ℝ → Sym2 (Fin 12) → ℝ)
    (hl_diff : ∀ e ∈ icosahedronSurface.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ icosahedronSurface.edges, l 0 e = 1) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (cotanLaplacian icosahedronSurface (l ε)))) 0 0 :=
  stationary_log_det_cotanLaplacian_stronglySymmetric icosahedronSurface
    icosahedronSurface_isStronglySymmetric l hl_diff
    (isDiscreteMetric_of_eq_on_edges icosahedronSurface zero_lt_one hl0)
    fun _ hf _ hi ↦ faceAngleAt_const icosahedronSurface (l 0) zero_lt_one hl0 hf hi

/-- Stationarity of the area-normalized cotangent Laplacian log-determinant
(`stationary_log_det_normCotanLaplacian_stronglySymmetric`) on `icosahedronSurface`. -/
theorem icosahedron_stationary_log_det_normCotanLaplacian
    (l : ℝ → Sym2 (Fin 12) → ℝ)
    (hl_diff : ∀ e ∈ icosahedronSurface.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : ∀ e ∈ icosahedronSurface.edges, l 0 e = 1)
    (harea : deriv (fun ε ↦ totalArea icosahedronSurface (l ε)) 0 = 0) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (normCotanLaplacian icosahedronSurface (l ε)))) 0 0 :=
  stationary_log_det_normCotanLaplacian_stronglySymmetric icosahedronSurface
    icosahedronSurface_isStronglySymmetric l hl_diff
    (isDiscreteMetric_of_eq_on_edges icosahedronSurface zero_lt_one hl0)
    (fun _ hf _ hi ↦ faceAngleAt_const icosahedronSurface (l 0) zero_lt_one hl0 hf hi) harea

/-- Antipodal-edge perturbation on `Fin 12` assigning `1 + ε` to `s(10, 0)`, `1 - ε` to
`s(11, 9)`, and `1` to all other edges of `icosahedronSurface`. -/
def icosahedronOppositeEdgePerturb (ε : ℝ) (e : Sym2 (Fin 12)) : ℝ :=
  if e = s(10, 0) then 1 + ε else if e = s(11, 9) then 1 - ε else 1

/-- Concrete non-constant first-order area-preserving variation on the incomplete strongly
symmetric surface `icosahedronSurface` witnessing all hypotheses of
`stationary_log_det_normCotanLaplacian_stronglySymmetric` simultaneously with zero remaining
premises. -/
theorem icosahedron_oppositeEdgePerturb_stationary_normCotanLaplacian :
    (¬ ∀ i j : Fin 12, i ≠ j → icosahedronSurface.graph.Adj i j) ∧
      deriv (fun ε ↦ icosahedronOppositeEdgePerturb ε s(10, 0)) 0 = 1 ∧
      deriv (fun ε ↦ totalArea icosahedronSurface (icosahedronOppositeEdgePerturb ε)) 0 = 0 ∧
      HasDerivAt (fun ε ↦ Real.log (pseudoDet
        (normCotanLaplacian icosahedronSurface (icosahedronOppositeEdgePerturb ε)))) 0 0 := by
  obtain ⟨hl_diff, hl0, hderiv_e⟩ :=
    edgePerturb_diff_zero_deriv s((10 : Fin 12), 0) s(11, 9)
  let σ : Fin 12 ≃ Fin 12 :=
    ⟨![9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10], ![9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10],
      fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hmap3 : ∀ a b c : Fin 12,
      ({a, b, c} : Finset (Fin 12)).map σ.toEmbedding = {σ a, σ b, σ c} := fun a b c ↦ by
    ext x; simp
  have hfwd : ∀ g ∈ icosahedronFaces, g.map σ.toEmbedding ∈ icosahedronFaces := by
    intro g hg
    rcases (icosahedronFaces_mem_iff g).mp hg with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [hmap3]; decide
  have hinv : ∀ x : Fin 12, σ (σ x) = x := by decide
  have hmap_inv : ∀ g : Finset (Fin 12), (g.map σ.toEmbedding).map σ.toEmbedding = g := fun g ↦ by
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ (hx ▸ hy ▸ hinv z) ▸ hz,
      fun hx ↦ ⟨σ x, ⟨x, hx, rfl⟩, hinv x⟩⟩
  have hfaces : ∀ f : Finset (Fin 12),
      f.map σ.toEmbedding ∈ icosahedronSurface.faces ↔ f ∈ icosahedronSurface.faces := fun f ↦ by
    rw [icosahedronSurface_faces]
    exact ⟨fun h ↦ hmap_inv f ▸ hfwd _ h, fun h ↦ hfwd f h⟩
  have h1 : ∀ u v : Fin 12, s(σ u, σ v) = s(10, 0) ↔ s(u, v) = s(11, 9) := by decide
  have h2 : ∀ u v : Fin 12, s(σ u, σ v) = s(11, 9) ↔ s(u, v) = s(10, 0) := by decide
  have harea : deriv (fun ε ↦ totalArea icosahedronSurface (icosahedronOppositeEdgePerturb ε)) 0 =
      0 :=
    deriv_totalArea_eq_zero_of_even icosahedronSurface icosahedronOppositeEdgePerturb
      (fun e _ ↦ hl_diff e) (fun e _ ↦ congrFun hl0 e)
      fun ε ↦ totalArea_map_equiv icosahedronSurface σ hfaces _ _ fun u v ↦ by
        dsimp only [icosahedronOppositeEdgePerturb]
        simp only [h1 u v, h2 u v]
        split_ifs with h119 h100
        · exact absurd (h119.symm.trans h100) (by decide)
        · ring
        · ring
        · rfl
  exact ⟨icosahedronSurface_not_complete, hderiv_e, harea,
    icosahedron_stationary_log_det_normCotanLaplacian
      icosahedronOppositeEdgePerturb (fun e _ ↦ hl_diff e) (fun e _ ↦ congrFun hl0 e) harea⟩

end StronglySymmetricSurfaces

end Papers.arxiv_2312_01782
