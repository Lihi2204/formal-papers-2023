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

public import PaperLib.Combinatorics.SimpleGraph.SemiRegularTree.Basic
public import PaperLib.Geometry.Euclidean.SteinerTree.Basic

import PaperLib.Combinatorics.SimpleGraph.SemiRegularTree.Extremality
import PaperLib.Geometry.Euclidean.SteinerTree.Interiority
import PaperLib.Geometry.Euclidean.SteinerTree.Uniqueness
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# On Steiner Trees of the Regular Simplex: Carriers, Preliminaries, and Conjectures

This module establishes the shared geometric and combinatorial carriers, Section 2 preliminary
theorems (including the collinear non-uniqueness counterexample and sharp repairs for Theorem 2.5),
and the open conjectures from Sections 1, 4, and Appendix A of Fleischmann, Gamboa, Karthik C. S.,
Matějka, and Petr, *On Steiner Trees of the Regular Simplex* (`arXiv:2312.01252`), proved under
standard Lean axioms:

1. **Regular `d`-simplex terminal configurations and faces**:
   standard basis vertices `simplexVertex`, terminal set `regularSimplexTerminals`, pairwise
   distance `√2`, convex hull simplex characterization, affine independence, exact minimum spanning
   tree cost `(d - 1) √2`, and codimension-`1` faces `simplexFace`.
2. **Characteristic-vector graph embeddings and regular unit simplicial complexes**:
   edge characteristic vectors `edgeCharVec`, `graphEdgeTerminals`, `starGraph` (with exact
   Steiner-cost equivalence to `regularSimplexTerminals`), unit-scaled embeddings
   `unitEdgeCharVec` and `unitGraphEdgeTerminals`, unit regular simplices `IsUnitRegularSimplex`,
   regular unit geometric simplicial complexes `IsRegularUnitSimplicialComplex`, and minimum unit
   simplex partition number `simplexPartitionNumber`.
3. **Section 2 preliminaries**:
   Theorem 2.1 (`thm_2_1_angle_ge_two_pi_div_three`), Corollary 2.2
   (`cor_2_2_degree_three_and_coplanar`), Theorem 2.3 (`thm_2_3_card_steinerPoints_le`),
   Theorem 2.4 (`thm_2_4_steinerPoints_subset_convexHull`), and Theorem 2.5
   (`thm_2_5_unique_minTopology_of_nondegenerate`,
   `thm_2_5_existsUnique_minTopology_of_affineIndependent`, and the collinear `4`-terminal
   counterexample `thm_2_5_counterexample_collinear_four` with non-vacuity witness).
4. **Open conjectures (`Prop` definitions)**:
   `GilbertPollakConjecture`, `SimplexIsTheBestConjecture`,
   `SimplexIsTheBestGraphEmbedConjecture`, `OptimalTopologyRegularSimplexConjecture`, and
   `SimplicialComplexSteinerTreesConjecture`.
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_01252

open PaperLib PaperLib.EuclideanGeometry PaperLib.SimpleGraph

/-! ### 1. General Metric Steiner Tree Helpers -/

/-- Extract a spanning tree `T ≤ H` from any finite connected simple graph `H`. -/
theorem exists_spanning_tree_le {W : Type*} [Finite W] {H : _root_.SimpleGraph W}
    (hH : H.Connected) : ∃ T : _root_.SimpleGraph W, T ≤ H ∧ T.IsTree := by
  classical
  cases nonempty_fintype W
  let S : Finset (_root_.SimpleGraph W) :=
    Finset.univ.filter fun G : _root_.SimpleGraph W ↦ G ≤ H ∧ G.Connected
  have hmem : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ H, le_rfl, hH⟩
  obtain ⟨T, hTS, hmin⟩ := S.exists_minimal ⟨H, hmem⟩
  obtain ⟨_, hTH, hTconn⟩ := Finset.mem_filter.mp hTS
  refine ⟨T, hTH, _root_.SimpleGraph.isTree_of_minimal_connected ⟨hTconn, fun G hG hGT ↦ ?_⟩⟩
  have hGS : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hGT.trans hTH, hG⟩
  exact hmin hGS hGT

/-- Push a finite connected graph `G : SimpleGraph W` forward along `f : W → E` covering `P`,
producing a `SteinerTree P` of cost at most the `G`-edge length sum. -/
theorem exists_steinerTree_le_edge_sum {E : Type*} [PseudoMetricSpace E]
    {W : Type*} [Fintype W] {P : Finset E}
    (G : _root_.SimpleGraph W) (hG : G.Connected) (f : W → E)
    (hP : ∀ p ∈ P, ∃ w : W, f w = p) :
    ∃ T : SteinerTree P,
      (∀ x ∈ T.vertices, ∃ w : W, f w = x) ∧
      T.cost ≤ (by classical exact ∑ e ∈ G.edgeFinset, edgeLength f e) := by
  classical
  let V : Finset E := Finset.univ.image f
  have hPV : P ⊆ V := fun p hp ↦ by
    obtain ⟨w, rfl⟩ := hP p hp
    exact Finset.mem_image_of_mem f (Finset.mem_univ w)
  let φ : W → ↥V := fun w ↦ ⟨f w, Finset.mem_image_of_mem f (Finset.mem_univ w)⟩
  let H : _root_.SimpleGraph ↥V :=
    _root_.SimpleGraph.fromRel fun a b ↦ ∃ u v : W, G.Adj u v ∧ φ u = a ∧ φ v = b
  have hH_adj : ∀ {u v : W}, G.Adj u v → φ u ≠ φ v → H.Adj (φ u) (φ v) :=
    fun {u v} huv hne ↦ ⟨hne, Or.inl ⟨u, v, huv, rfl, rfl⟩⟩
  have hH_reach : ∀ u v : W, G.Reachable u v → H.Reachable (φ u) (φ v) := by
    intro u v hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact _root_.SimpleGraph.Reachable.refl _
    | @cons a b _ hab _ ih =>
      by_cases heq : φ a = φ b
      · rwa [heq]
      · exact (_root_.SimpleGraph.Adj.reachable (hH_adj hab heq)).trans ih
  have hH_conn : H.Connected := by
    obtain ⟨w₀⟩ := hG.nonempty
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨φ w₀⟩ }
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp a.2
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp b.2
    have hφu : φ u = a := Subtype.ext hu
    have hφv : φ v = b := Subtype.ext hv
    rw [← hφu, ← hφv]
    exact hH_reach u v (hG u v)
  obtain ⟨T_G, hTG_le, hTG_tree⟩ := exists_spanning_tree_le hH_conn
  have hpre : ∀ e' ∈ H.edgeFinset,
      ∃ e ∈ G.edgeFinset, Sym2.map φ e = e' ∧
        edgeLength (Subtype.val : ↥V → E) e' = edgeLength f e := by
    intro e' he'
    rw [_root_.SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ a b =>
      change H.Adj a b at he'
      obtain ⟨_, hrel⟩ := (_root_.SimpleGraph.fromRel_adj _ _ _).mp he'
      rcases hrel with ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩
      · exact ⟨s(u, v), G.mem_edgeFinset.mpr huv, rfl, by simp [edgeLength_mk, φ]⟩
      · exact ⟨s(v, u), G.mem_edgeFinset.mpr huv.symm, rfl, by simp [edgeLength_mk, φ]⟩
  have hH_sub : H.edgeFinset ⊆ G.edgeFinset.image (Sym2.map φ) := fun e' he' ↦ by
    obtain ⟨e, he, hmap, _⟩ := hpre e' he'
    exact Finset.mem_image.mpr ⟨e, he, hmap⟩
  have himg_le : ∀ (S : Finset (Sym2 W)),
      ∑ e' ∈ S.image (Sym2.map φ), edgeLength (Subtype.val : ↥V → E) e' ≤
        ∑ e ∈ S, edgeLength (Subtype.val : ↥V → E) (Sym2.map φ e) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.image_insert, Finset.sum_insert ha]
      by_cases hmem : Sym2.map φ a ∈ S.image (Sym2.map φ)
      · rw [Finset.insert_eq_of_mem hmem]
        exact ih.trans (le_add_of_nonneg_left (edgeLength_nonneg _ _))
      · rw [Finset.sum_insert hmem]
        exact add_le_add_right ih _
  have hH_sum : ∑ e' ∈ H.edgeFinset, edgeLength (Subtype.val : ↥V → E) e' ≤
      ∑ e ∈ G.edgeFinset, edgeLength f e :=
    (Finset.sum_le_sum_of_subset_of_nonneg hH_sub fun _ _ _ ↦ edgeLength_nonneg _ _).trans <|
      (himg_le G.edgeFinset).trans <|
        (Finset.sum_congr rfl fun e _ ↦ by
          induction e using Sym2.ind with
          | _ u v => simp [edgeLength_mk, φ]).le
  refine ⟨⟨V, hPV, T_G, hTG_tree⟩, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨w, rfl⟩
  · rw [SteinerTree.cost_eq_sum]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (_root_.SimpleGraph.edgeFinset_mono hTG_le)
      fun e _ _ ↦ edgeLength_nonneg _ e).trans hH_sum

/-- For any optimal Steiner tree `T` on `P`, `infSteinerCost P = T.cost`. -/
theorem infSteinerCost_eq_cost_of_isOptimal {E : Type*} [PseudoMetricSpace E]
    {P : Finset E} {T : SteinerTree P} (hopt : T.IsOptimal) :
    infSteinerCost P = T.cost := by
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨T', rfl⟩; exact T'.cost_nonneg⟩ ⟨T, rfl⟩
  · exact le_csInf ⟨T.cost, T, rfl⟩ (by rintro _ ⟨T', rfl⟩; exact hopt.1 T')

/-- For any nonempty terminal set `P` in a real inner product space, `infSteinerCost P` is bounded
above by the cost of every Steiner tree on `P`. -/
theorem infSteinerCost_le_cost {E : Type*} [PseudoMetricSpace E]
    {P : Finset E} (T : SteinerTree P) :
    infSteinerCost P ≤ T.cost :=
  csInf_le ⟨0, by rintro _ ⟨T', rfl⟩; exact T'.cost_nonneg⟩ ⟨T, rfl⟩

/-! ### 2. Regular `d`-Simplex Terminal Configuration and Faces -/

/-- The `i`-th standard basis vertex `e_i` of the regular `d`-simplex in `ℝ^d`. -/
def simplexVertex (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single i (1 : ℝ)

/-- Standard-basis expansion of `simplexVertex d i`. -/
theorem simplexVertex_eq_single (d : ℕ) (i : Fin d) :
    simplexVertex d i = EuclideanSpace.single i (1 : ℝ) := by
  rfl

/-- Coordinate evaluation of `simplexVertex d i`. -/
theorem simplexVertex_apply (d : ℕ) (i j : Fin d) :
    simplexVertex d i j = if j = i then 1 else 0 := by
  simp [simplexVertex, PiLp.single_apply]

/-- `simplexVertex d` is injective. -/
theorem simplexVertex_injective (d : ℕ) : Function.Injective (simplexVertex d) := by
  intro i j hij
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hij
  simpa [simplexVertex_apply, eq_comm] using h

/-- The `d` standard basis vertices of the regular `d`-simplex in `ℝ^d`. -/
def regularSimplexTerminals (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.image (simplexVertex d)

/-- Image characterization of `regularSimplexTerminals d`. -/
theorem regularSimplexTerminals_eq_image (d : ℕ) :
    regularSimplexTerminals d = Finset.univ.image (simplexVertex d) := by
  rfl

/-- Membership in `regularSimplexTerminals d`. -/
theorem mem_regularSimplexTerminals_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ regularSimplexTerminals d ↔ ∃ i : Fin d, simplexVertex d i = x := by
  simp [regularSimplexTerminals]

/-- Every `simplexVertex d i` belongs to `regularSimplexTerminals d`. -/
theorem simplexVertex_mem_regularSimplexTerminals (d : ℕ) (i : Fin d) :
    simplexVertex d i ∈ regularSimplexTerminals d :=
  Finset.mem_image_of_mem (simplexVertex d) (Finset.mem_univ i)

/-- `regularSimplexTerminals d` has cardinality `d`. -/
@[simp]
theorem card_regularSimplexTerminals (d : ℕ) : (regularSimplexTerminals d).card = d := by
  rw [regularSimplexTerminals, Finset.card_image_of_injective _ (simplexVertex_injective d),
    Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ d`, `regularSimplexTerminals d` is nonempty. -/
theorem regularSimplexTerminals_nonempty {d : ℕ} (hd : 1 ≤ d) :
    (regularSimplexTerminals d).Nonempty :=
  Finset.card_pos.mp (by rw [card_regularSimplexTerminals]; omega)

/-- Inner product of two standard basis simplex vertices. -/
theorem inner_simplexVertex (d : ℕ) (i j : Fin d) :
    ⟪simplexVertex d i, simplexVertex d j⟫ = if i = j then 1 else 0 := by
  rw [simplexVertex, EuclideanSpace.inner_single_left, simplexVertex_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- Norm of every `simplexVertex d i` is `1`. -/
@[simp]
theorem norm_simplexVertex (d : ℕ) (i : Fin d) : ‖simplexVertex d i‖ = 1 := by
  rw [simplexVertex, PiLp.norm_single, norm_one]

/-- Pairwise Euclidean distance between distinct vertices of `regularSimplexTerminals d` is `√2`. -/
theorem dist_simplexVertex_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    dist (simplexVertex d i) (simplexVertex d j) = Real.sqrt 2 := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
    norm_simplexVertex, norm_simplexVertex, inner_simplexVertex]
  simp only [hij, ↓reduceIte]
  norm_num

/-- Any two distinct points in `regularSimplexTerminals d` lie at distance `√2`. -/
theorem dist_eq_sqrt_two_of_mem_regularSimplexTerminals {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ regularSimplexTerminals d) (hy : y ∈ regularSimplexTerminals d) (hxy : x ≠ y) :
    dist x y = Real.sqrt 2 := by
  obtain ⟨i, rfl⟩ := mem_regularSimplexTerminals_iff.mp hx
  obtain ⟨j, rfl⟩ := mem_regularSimplexTerminals_iff.mp hy
  exact dist_simplexVertex_of_ne fun h ↦ hxy (congrArg (simplexVertex d) h)

/-- Basis expansion in `EuclideanSpace ℝ (Fin d)` in terms of `simplexVertex d`. -/
theorem sum_smul_simplexVertex (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, x i • simplexVertex d i = x := by
  ext j
  simp [Finset.sum_apply, simplexVertex_apply]

/-- Exact characterization of `convexHull ℝ (regularSimplexTerminals d)` as the standard
probability simplex `{x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
theorem mem_convexHull_regularSimplexTerminals_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ convexHull ℝ ((regularSimplexTerminals d : Finset (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) ↔
      (∀ i : Fin d, 0 ≤ x i) ∧ ∑ i : Fin d, x i = 1 := by
  constructor
  · intro hx
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hx
    rw [regularSimplexTerminals,
      Finset.sum_image (fun _ _ _ _ h ↦ simplexVertex_injective d h)] at hw_sum hw_eq
    have hx_coord : ∀ j : Fin d, x j = w (simplexVertex d j) := fun j ↦ by
      rw [← hw_eq]
      simp [Finset.sum_apply, simplexVertex_apply]
    refine ⟨fun j ↦ hx_coord j ▸ hw_nn _ (simplexVertex_mem_regularSimplexTerminals d j), ?_⟩
    simp_rw [hx_coord]
    exact hw_sum
  · rintro ⟨hnn, hsum⟩
    exact mem_convexHull_of_exists_fintype (fun i : Fin d ↦ x i) (simplexVertex d)
      hnn hsum (fun i ↦ simplexVertex_mem_regularSimplexTerminals d i)
      (sum_smul_simplexVertex d x)

/-- The vertices of `regularSimplexTerminals d` are affinely independent over `ℝ`. -/
theorem affineIndependent_regularSimplexTerminals (d : ℕ) :
    AffineIndependent ℝ
      (Subtype.val : ↥(regularSimplexTerminals d) → EuclideanSpace ℝ (Fin d)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_vsub
  rintro ⟨p, hp⟩
  obtain ⟨i, rfl⟩ := mem_regularSimplexTerminals_iff.mp hp
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (0 :
    EuclideanSpace ℝ (Fin d))] at hw_vsub
  have hsum_zero : ∑ q : ↥(regularSimplexTerminals d), w q • (q : EuclideanSpace ℝ (Fin d)) =
    0 := by
    simpa [Finset.weightedVSubOfPoint_apply] using hw_vsub
  let e : Fin d ≃ ↥(regularSimplexTerminals d) :=
    { toFun := fun j ↦ ⟨simplexVertex d j, simplexVertex_mem_regularSimplexTerminals d j⟩
      invFun := fun q ↦ (mem_regularSimplexTerminals_iff.mp q.2).choose
      left_inv := fun j ↦ simplexVertex_injective d
        (mem_regularSimplexTerminals_iff.mp
          (simplexVertex_mem_regularSimplexTerminals d j)).choose_spec
      right_inv := fun q ↦ Subtype.ext (mem_regularSimplexTerminals_iff.mp q.2).choose_spec }
  have hreidx : ∑ j : Fin d, w (e j) • simplexVertex d j = 0 := by
    rw [← hsum_zero]
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hreidx
  simpa [e, Finset.sum_apply, simplexVertex_apply] using hi

/-- The minimum spanning tree cost of `regularSimplexTerminals d` (`1 ≤ d`) is `(d - 1) * √2`. -/
theorem infSpanningTreeCost_regularSimplexTerminals {d : ℕ} (hd : 1 ≤ d) :
    infSpanningTreeCost (regularSimplexTerminals d) = ((d : ℝ) - 1) * Real.sqrt 2 := by
  classical
  have hcost_span : ∀ T : SteinerTree (regularSimplexTerminals d),
      T.vertices = regularSimplexTerminals d → T.cost = ((d : ℝ) - 1) * Real.sqrt 2 := by
    intro T hV
    have hcard_e : T.graph.edgeFinset.card + 1 = d := by
      rw [T.isTree.card_edgeFinset, Fintype.card_coe, hV, card_regularSimplexTerminals]
    have hconst : ∀ e ∈ T.graph.edgeFinset,
        edgeLength (Subtype.val : ↥T.vertices → EuclideanSpace ℝ (Fin d)) e = Real.sqrt 2 := by
      intro e he
      rw [_root_.SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [edgeLength_mk]
        exact dist_eq_sqrt_two_of_mem_regularSimplexTerminals
          (Finset.subset_of_eq hV u.2) (Finset.subset_of_eq hV v.2)
          fun h ↦ T.graph.ne_of_adj he (Subtype.ext h)
    calc T.cost = ∑ e ∈ T.graph.edgeFinset,
          edgeLength (Subtype.val : ↥T.vertices → EuclideanSpace ℝ (Fin d)) e := T.cost_eq_sum
      _ = ∑ _ ∈ T.graph.edgeFinset, Real.sqrt 2 :=
          Finset.sum_congr rfl hconst
      _ = (T.graph.edgeFinset.card : ℝ) * Real.sqrt 2 := by simp
      _ = ((d : ℝ) - 1) * Real.sqrt 2 := by
          have h1 : (T.graph.edgeFinset.card : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hcard_e
          congr 1
          linarith
  obtain ⟨T₀, hT₀⟩ := exists_spanning_steinerTree (regularSimplexTerminals_nonempty hd)
  rw [infSpanningTreeCost_eq_sInf]
  have hset : {c : ℝ | ∃ T : SteinerTree (regularSimplexTerminals d),
      T.vertices = regularSimplexTerminals d ∧ T.cost = c} =
      {((d : ℝ) - 1) * Real.sqrt 2} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨T, hV, hc⟩ ↦ hc.symm.trans (hcost_span T hV),
      fun hc ↦ ⟨T₀, hT₀, hc.symm ▸ hcost_span T₀ hT₀⟩⟩
  rw [hset, csInf_singleton]

/-- The `i`-th codimension-`1` face `F_i = {x ∈ ℝ^d : x_i = 0, x_j ≥ 0, ∑_j x_j = 1}` of the
regular `d`-simplex (`arxiv.tex:476`). -/
@[expose]
def simplexFace (d : ℕ) (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x i = 0 ∧ (∀ j : Fin d, 0 ≤ x j) ∧ ∑ j : Fin d, x j = 1}

/-- A point `x` belongs to `simplexFace d i` if and only if `x` lies in
`convexHull ℝ (regularSimplexTerminals d)` and `x i = 0`. -/
theorem mem_simplexFace_iff {d : ℕ} {i : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ simplexFace d i ↔
      x ∈ convexHull ℝ ((regularSimplexTerminals d : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) ∧ x i = 0 := by
  rw [mem_convexHull_regularSimplexTerminals_iff]
  simp only [simplexFace, Set.mem_ofPred_eq]
  tauto

/-! ### 3. Characteristic-Vector Graph Embeddings and Regular Unit Simplicial Complexes -/

/-- Characteristic vector `e_u + e_v ∈ ℝ^V` of a vertex pair `(u, v)`. -/
def edgeCharVec {V : Type*} [DecidableEq V] (u v : V) : EuclideanSpace ℝ V :=
  EuclideanSpace.single u (1 : ℝ) + EuclideanSpace.single v (1 : ℝ)

/-- Standard-basis sum characterization of `edgeCharVec u v`. -/
theorem edgeCharVec_eq_add_single {V : Type*} [DecidableEq V] (u v : V) :
    edgeCharVec u v = EuclideanSpace.single u (1 : ℝ) + EuclideanSpace.single v (1 : ℝ) := by
  rfl

/-- Symmetry of `edgeCharVec`. -/
theorem edgeCharVec_comm {V : Type*} [DecidableEq V] (u v : V) :
    edgeCharVec u v = edgeCharVec v u :=
  add_comm _ _

/-- Symmetric characteristic vector `e_u + e_v ∈ ℝ^V` of an unordered pair `e : Sym2 V`. -/
def sym2EdgeCharVec {V : Type*} [DecidableEq V] (e : Sym2 V) : EuclideanSpace ℝ V :=
  Sym2.lift ⟨edgeCharVec, fun _ _ ↦ add_comm _ _⟩ e

@[simp]
theorem sym2EdgeCharVec_mk {V : Type*} [DecidableEq V] (u v : V) :
    sym2EdgeCharVec s(u, v) = edgeCharVec u v := by
  rfl

/-- Characteristic-vector edge embedding `f(G) = {e_u + e_v : {u, v} ∈ E(G)} ⊆ ℝ^V`
(Sections 1 and 6). -/
@[expose]
def graphEdgeTerminals {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) : Finset (EuclideanSpace ℝ V) := by
  classical exact G.edgeFinset.image sym2EdgeCharVec

/-- Image characterization of `graphEdgeTerminals G`. -/
theorem graphEdgeTerminals_eq_image {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) :
    graphEdgeTerminals G = (by classical exact G.edgeFinset.image sym2EdgeCharVec) := by
  rfl

/-- For distinct unordered pairs of distinct vertices (`¬ e₁.IsDiag`, `¬ e₂.IsDiag`),
`sym2EdgeCharVec` is injective. -/
theorem sym2EdgeCharVec_eq_iff {V : Type*} [DecidableEq V]
    {e₁ e₂ : Sym2 V} (h₁ : ¬ e₁.IsDiag) (h₂ : ¬ e₂.IsDiag) :
    sym2EdgeCharVec e₁ = sym2EdgeCharVec e₂ ↔ e₁ = e₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hne₁ : u₁ ≠ v₁ := by simpa using h₁
      have hne₂ : u₂ ≠ v₂ := by simpa using h₂
      have hu₁ := congrArg (fun x : EuclideanSpace ℝ V ↦ x u₁) heq
      have hv₁ := congrArg (fun x : EuclideanSpace ℝ V ↦ x v₁) heq
      simp only [sym2EdgeCharVec_mk, edgeCharVec, PiLp.add_apply,
        PiLp.single_apply] at hu₁ hv₁
      rw [Sym2.eq_iff]
      by_cases h1 : u₁ = u₂
      · subst h1
        refine Or.inl ⟨rfl, ?_⟩
        by_contra hv12
        simp [hne₁.symm, hv12] at hv₁
      · by_cases h2 : u₁ = v₂
        · subst h2
          refine Or.inr ⟨rfl, ?_⟩
          by_contra hv12
          simp [hne₁.symm, hv12] at hv₁
        · simp [hne₁, h1, h2] at hu₁

/-- `graphEdgeTerminals G` has cardinality `G.edgeFinset.card`. -/
theorem card_graphEdgeTerminals {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) :
    (graphEdgeTerminals G).card = (by classical exact G.edgeFinset.card) := by
  classical
  rw [graphEdgeTerminals, Finset.card_image_of_injOn]
  intro e₁ he₁ e₂ he₂ heq
  exact (sym2EdgeCharVec_eq_iff
    (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he₁))
    (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he₂))).mp heq

/-- The star graph `K_{1, m}` on `Fin (m + 1)` with center `0` and leaves `1, …, m`. -/
def starGraph (m : ℕ) : _root_.SimpleGraph (Fin (m + 1)) :=
  _root_.SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)

/-- Adjacency characterization in `starGraph m`. -/
theorem starGraph_adj_iff {m : ℕ} {i j : Fin (m + 1)} :
    (starGraph m).Adj i j ↔ (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) := by
  unfold starGraph
  rw [_root_.SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · tauto
  · intro h
    refine ⟨?_, Or.inl h⟩
    rcases h with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
    · exact hj.symm
    · exact hi

/-- `starGraph m` has `m` edges. -/
theorem card_edgeFinset_starGraph (m : ℕ) :
    (by classical exact (starGraph m).edgeFinset.card) = m := by
  classical
  conv_rhs => rw [← Fintype.card_fin m, ← Finset.card_univ]
  symm
  refine Finset.card_bij (s := Finset.univ) (t := (starGraph m).edgeFinset)
    (fun (k : Fin m) _ ↦ s((0 : Fin (m + 1)), k.succ))
    (fun k _ ↦ by
      rw [_root_.SimpleGraph.mem_edgeFinset]
      exact starGraph_adj_iff.mpr (Or.inl ⟨rfl, Fin.succ_ne_zero k⟩))
    (fun k₁ _ k₂ _ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact Fin.succ_injective _ h
      · exact (Fin.succ_ne_zero k₂ h.symm).elim)
    (fun e he ↦ ?_)
  rw [_root_.SimpleGraph.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ i j =>
    rcases starGraph_adj_iff.mp he with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
      exact ⟨k, Finset.mem_univ k, rfl⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
      exact ⟨k, Finset.mem_univ k, Sym2.eq_swap⟩

/-- The characteristic-vector embedding of `starGraph m` has the exact same optimal Steiner tree
cost as `regularSimplexTerminals m`. -/
theorem infSteinerCost_graphEdgeTerminals_starGraph (m : ℕ) :
    infSteinerCost (graphEdgeTerminals (starGraph m)) =
      infSteinerCost (regularSimplexTerminals m) := by
  classical
  let ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) := fun y ↦
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm (Fin.cases (1 : ℝ) fun k ↦ y k)
  let π : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) := fun x ↦
    (WithLp.equiv 2 (Fin m → ℝ)).symm (fun k ↦ x k.succ)
  have hι_apply_zero : ∀ y, ι y 0 = 1 := fun _ ↦ rfl
  have hι_apply_succ : ∀ y (k : Fin m), ι y k.succ = y k := fun _ _ ↦ rfl
  have hπ_apply : ∀ x (k : Fin m), π x k = x k.succ := fun _ _ ↦ rfl
  have hι_vertex : ∀ k : Fin m,
      ι (simplexVertex m k) = edgeCharVec (0 : Fin (m + 1)) k.succ := by
    intro k
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [hι_apply_zero, edgeCharVec, Fin.succ_ne_zero]
    · simp [hι_apply_succ, simplexVertex_apply, edgeCharVec, PiLp.single_apply,
        Fin.succ_ne_zero, Fin.succ_inj]
  have hπ_vertex : ∀ k : Fin m,
      π (edgeCharVec (0 : Fin (m + 1)) k.succ) = simplexVertex m k := by
    intro k
    ext i
    simp [hπ_apply, edgeCharVec, PiLp.single_apply, simplexVertex_apply,
      (Fin.succ_ne_zero i), Fin.succ_inj]
  have hι_dist : ∀ y₁ y₂, dist (ι y₁) (ι y₂) = dist y₁ y₂ := by
    intro y₁ y₂
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
    simp [hι_apply_zero, hι_apply_succ]
  have hπ_dist_le : ∀ x₁ x₂, dist (π x₁) (π x₂) ≤ dist x₁ x₂ := by
    intro x₁ x₂
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_succ]
    have h0 : 0 ≤ dist (x₁ 0) (x₂ 0) ^ 2 := sq_nonneg _
    simp only [hπ_apply]
    linarith
  have hstar_mem : ∀ q ∈ graphEdgeTerminals (starGraph m),
      ∃ k : Fin m, q = edgeCharVec (0 : Fin (m + 1)) k.succ := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    rw [_root_.SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ i j =>
      rcases starGraph_adj_iff.mp he with ⟨rfl, hj⟩ | ⟨rfl, hi⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
        exact ⟨k, rfl⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        exact ⟨k, by simp [sym2EdgeCharVec_mk, edgeCharVec, add_comm]⟩
  apply le_antisymm
  · refine le_csInf ?_ ?_
    · obtain ⟨w₀⟩ : Nonempty (SteinerTree (regularSimplexTerminals m)) := by
        by_cases hm : m = 0
        · subst hm
          exact ⟨⟨{0}, Finset.empty_subset _, ⊥,
            (_root_.SimpleGraph.isTree_iff_connected_and_card).mpr
              ⟨{ preconnected := fun a b ↦ (by
                  have ha : (a : EuclideanSpace ℝ (Fin 0)) = 0 := Finset.mem_singleton.mp a.2
                  have hb : (b : EuclideanSpace ℝ (Fin 0)) = 0 := Finset.mem_singleton.mp b.2
                  exact Subtype.ext (ha.trans hb.symm) ▸ _root_.SimpleGraph.Reachable.refl a)
                 nonempty := ⟨⟨0, Finset.mem_singleton_self 0⟩⟩ }, by simp⟩⟩⟩
        · obtain ⟨T₀, _⟩ := exists_spanning_steinerTree
            (regularSimplexTerminals_nonempty (Nat.one_le_iff_ne_zero.mpr hm))
          exact ⟨T₀⟩
      exact ⟨w₀.cost, w₀, rfl⟩
    · rintro _ ⟨T, rfl⟩
      have hfP : ∀ q ∈ graphEdgeTerminals (starGraph m), ∃ w : ↥T.vertices, ι (w : _) = q := by
        intro q hq
        obtain ⟨k, rfl⟩ := hstar_mem q hq
        exact ⟨⟨simplexVertex m k, T.subset_vertices
          (simplexVertex_mem_regularSimplexTerminals m k)⟩, hι_vertex k⟩
      obtain ⟨T', _, hT'_cost⟩ :=
        exists_steinerTree_le_edge_sum T.graph T.isTree.connected (fun w : ↥T.vertices ↦ ι w.1) hfP
      have heq_sum : ∑ e ∈ T.graph.edgeFinset, edgeLength (fun w : ↥T.vertices ↦ ι w.1) e =
          T.cost := by
        rw [T.cost_eq_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v => rw [edgeLength_mk, edgeLength_mk]; exact hι_dist u.1 v.1
      exact (infSteinerCost_le_cost T').trans (hT'_cost.trans heq_sum.le)
  · refine le_csInf ?_ ?_
    · obtain ⟨w₀⟩ : Nonempty (SteinerTree (graphEdgeTerminals (starGraph m))) := by
        by_cases hm : m = 0
        · subst hm
          have hemp : graphEdgeTerminals (starGraph 0) = ∅ :=
            Finset.card_eq_zero.mp (by rw [card_graphEdgeTerminals, card_edgeFinset_starGraph])
          rw [hemp]
          exact ⟨⟨{0}, Finset.empty_subset _, ⊥,
            (_root_.SimpleGraph.isTree_iff_connected_and_card).mpr
              ⟨{ preconnected := fun a b ↦ (by
                  have ha : (a : EuclideanSpace ℝ (Fin 1)) = 0 := Finset.mem_singleton.mp a.2
                  have hb : (b : EuclideanSpace ℝ (Fin 1)) = 0 := Finset.mem_singleton.mp b.2
                  exact Subtype.ext (ha.trans hb.symm) ▸ _root_.SimpleGraph.Reachable.refl a)
                 nonempty := ⟨⟨0, Finset.mem_singleton_self 0⟩⟩ }, by simp⟩⟩⟩
        · have hne : (graphEdgeTerminals (starGraph m)).Nonempty :=
            Finset.card_pos.mp (by rw [card_graphEdgeTerminals, card_edgeFinset_starGraph]; omega)
          obtain ⟨T₀, _⟩ := exists_spanning_steinerTree hne
          exact ⟨T₀⟩
      exact ⟨w₀.cost, w₀, rfl⟩
    · rintro _ ⟨T, rfl⟩
      have hfP : ∀ p ∈ regularSimplexTerminals m, ∃ w : ↥T.vertices, π (w : _) = p := by
        intro p hp
        obtain ⟨k, rfl⟩ := mem_regularSimplexTerminals_iff.mp hp
        have hmem_star : edgeCharVec (0 : Fin (m + 1)) k.succ ∈
            graphEdgeTerminals (starGraph m) := by
          refine Finset.mem_image.mpr ⟨s(0, k.succ), ?_, rfl⟩
          rw [_root_.SimpleGraph.mem_edgeFinset]
          exact starGraph_adj_iff.mpr (Or.inl ⟨rfl, Fin.succ_ne_zero k⟩)
        exact ⟨⟨edgeCharVec 0 k.succ, T.subset_vertices hmem_star⟩, hπ_vertex k⟩
      obtain ⟨T', _, hT'_cost⟩ :=
        exists_steinerTree_le_edge_sum T.graph T.isTree.connected (fun w : ↥T.vertices ↦ π w.1) hfP
      have hle_sum : ∑ e ∈ T.graph.edgeFinset, edgeLength (fun w : ↥T.vertices ↦ π w.1) e ≤
          T.cost := by
        rw [T.cost_eq_sum]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v => rw [edgeLength_mk, edgeLength_mk]; exact hπ_dist_le u.1 v.1
      exact (infSteinerCost_le_cost T').trans (hT'_cost.trans hle_sum)

/-- Unit-scaled characteristic vector `(1 / √2) • (e_u + e_v) ∈ ℝ^V` (Appendix A,
`arxiv.tex:857`). -/
def unitEdgeCharVec {V : Type*} [DecidableEq V] (u v : V) : EuclideanSpace ℝ V :=
  (1 / Real.sqrt 2) • edgeCharVec u v

/-- Scalar-multiple characterization of `unitEdgeCharVec u v`. -/
theorem unitEdgeCharVec_eq_smul {V : Type*} [DecidableEq V] (u v : V) :
    unitEdgeCharVec u v = (1 / Real.sqrt 2) • edgeCharVec u v := by
  rfl

/-- Symmetry of `unitEdgeCharVec`. -/
theorem unitEdgeCharVec_comm {V : Type*} [DecidableEq V] (u v : V) :
    unitEdgeCharVec u v = unitEdgeCharVec v u := by
  rw [unitEdgeCharVec, unitEdgeCharVec, edgeCharVec_comm]

/-- Symmetric unit-scaled characteristic vector on `Sym2 V`. -/
def sym2UnitEdgeCharVec {V : Type*} [DecidableEq V] (e : Sym2 V) :
    EuclideanSpace ℝ V :=
  Sym2.lift ⟨unitEdgeCharVec, fun u v ↦ unitEdgeCharVec_comm u v⟩ e

@[simp]
theorem sym2UnitEdgeCharVec_mk {V : Type*} [DecidableEq V] (u v : V) :
    sym2UnitEdgeCharVec s(u, v) = unitEdgeCharVec u v := by
  rfl

/-- Unit-scaled characteristic-vector edge embedding
`f(G) = {(1 / √2) • (e_u + e_v) : {u, v} ∈ E(G)} ⊆ ℝ^V` (Appendix A, `arxiv.tex:859`). -/
@[expose]
def unitGraphEdgeTerminals {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) : Finset (EuclideanSpace ℝ V) := by
  classical exact G.edgeFinset.image sym2UnitEdgeCharVec

/-- Image characterization of `unitGraphEdgeTerminals G`. -/
theorem unitGraphEdgeTerminals_eq_image {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) :
    unitGraphEdgeTerminals G = (by classical exact G.edgeFinset.image sym2UnitEdgeCharVec) := by
  rfl

/-- A nonempty finite point configuration `S` is a *unit regular simplex* if all pairs of distinct
points in `S` have distance `1` (including singletons `|S| = 1`, `arxiv.tex:845`). -/
@[expose]
def IsUnitRegularSimplex {E : Type*} [PseudoMetricSpace E] (S : Finset E) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = 1

/-- Any nonempty subset of a unit regular simplex is a unit regular simplex. -/
theorem IsUnitRegularSimplex.subset {E : Type*} [PseudoMetricSpace E]
    {S T : Finset E} (hS : IsUnitRegularSimplex S) (hTS : T ⊆ S) (hT : T.Nonempty) :
    IsUnitRegularSimplex T :=
  ⟨hT, fun x hx y hy hxy ↦ hS.2 x (hTS hx) y (hTS hy) hxy⟩

/-- Every singleton `{x}` is a unit regular simplex (`arxiv.tex:845`). -/
theorem isUnitRegularSimplex_singleton {E : Type*} [PseudoMetricSpace E] (x : E) :
    IsUnitRegularSimplex ({x} : Finset E) :=
  ⟨Finset.singleton_nonempty x, fun _ ha _ hb hab ↦
    (hab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim⟩

/-- `parts` is a partition of `P` into unit regular simplices if every `S ∈ parts` is a unit
regular simplex, distinct parts are disjoint, and their union is `P`. -/
@[expose]
def IsUnitSimplexPartition {E : Type*} [PseudoMetricSpace E]
    (P : Finset E) (parts : Finset (Finset E)) : Prop :=
  (∀ S ∈ parts, IsUnitRegularSimplex S) ∧
    (parts : Set (Finset E)).PairwiseDisjoint id ∧
    (by classical exact parts.biUnion id) = P

/-- The minimum number of unit regular simplices partitioning `P`. -/
def simplexPartitionNumber {E : Type*} [PseudoMetricSpace E] (P : Finset E) : ℕ :=
  sInf {k : ℕ | ∃ parts : Finset (Finset E), IsUnitSimplexPartition P parts ∧ parts.card = k}

/-- Every finite point set `P` admits the singleton partition into `P.card` unit regular
simplices. -/
theorem exists_unitSimplexPartition_card_le {E : Type*} [PseudoMetricSpace E] (P : Finset E) :
    ∃ parts : Finset (Finset E), IsUnitSimplexPartition P parts ∧ parts.card = P.card := by
  classical
  let parts : Finset (Finset E) := P.image fun x ↦ ({x} : Finset E)
  refine ⟨parts, ⟨fun S hS ↦ ?_, ?_, ?_⟩,
    Finset.card_image_of_injective P fun _ _ h ↦ Finset.singleton_injective h⟩
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
    exact isUnitRegularSimplex_singleton x
  · intro S₁ h₁ S₂ h₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h₂
    exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg (fun x ↦ ({x} : Finset E)) h)
  · ext x
    simp [parts]

/-- `simplexPartitionNumber P` is attained by a valid unit-simplex partition of `P`. -/
theorem exists_isUnitSimplexPartition_eq_simplexPartitionNumber
    {E : Type*} [PseudoMetricSpace E] (P : Finset E) :
    ∃ parts : Finset (Finset E),
      IsUnitSimplexPartition P parts ∧ parts.card = simplexPartitionNumber P := by
  have hmem : simplexPartitionNumber P ∈
      {k : ℕ | ∃ parts : Finset (Finset E), IsUnitSimplexPartition P parts ∧ parts.card = k} :=
    Nat.sInf_mem ⟨P.card, exists_unitSimplexPartition_card_le P⟩
  exact hmem

/-- Any unit-simplex partition `parts` of `P` satisfies `simplexPartitionNumber P ≤ parts.card`. -/
theorem simplexPartitionNumber_le_of_partition {E : Type*} [PseudoMetricSpace E]
    {P : Finset E} {parts : Finset (Finset E)} (hparts : IsUnitSimplexPartition P parts) :
    simplexPartitionNumber P ≤ parts.card :=
  Nat.sInf_le ⟨parts, hparts, rfl⟩

/-- A finite point configuration `P ⊆ E` forms the vertices of a *regular, unit simplicial
complex* if `P` is the vertex union of a downward-closed geometric simplicial complex `K` of unit
regular simplices (`conv(σ₁) ∩ conv(σ₂) = conv(σ₁ ∩ σ₂)`) (Sections 1 and Appendix A,
`arxiv.tex:104-105, 837-845, 862`). -/
@[expose]
def IsRegularUnitSimplicialComplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Finset E) : Prop :=
  ∃ K : Finset (Finset E),
    (∀ σ ∈ K, IsUnitRegularSimplex σ) ∧
    (∀ σ ∈ K, ∀ τ : Finset E, τ.Nonempty → τ ⊆ σ → τ ∈ K) ∧
    (∀ σ₁ ∈ K, ∀ σ₂ ∈ K,
      convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ (σ₂ : Set E) =
        convexHull ℝ ((by classical exact σ₁ ∩ σ₂ : Finset E) : Set E)) ∧
    (by classical exact K.biUnion id) = P

/-! ### 4. Section 2 Preliminaries and Theorem 2.5 Discrepancy Witness -/

/-- **Theorem 2.1 (`arxiv.tex:154-157`)**: in an optimal Steiner tree `T`,
any two distinct edges incident to a common vertex `v` include an angle of at least `2π / 3`
(`120°`). -/
theorem thm_2_1_angle_ge_two_pi_div_three {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (T : SteinerTree P) (hopt : T.IsOptimal)
    {v u w : ↥T.vertices} (hvu : T.graph.Adj v u) (hvw : T.graph.Adj v w) (huw : u ≠ w) :
    2 * Real.pi / 3 ≤ ∠ (u : E) (v : E) (w : E) :=
  T.two_pi_div_three_le_angle hopt.1 hvu hvw huw

/-- **Corollary 2.2 (`arxiv.tex:159-162`)**: in an optimal Steiner tree `T`
on a nonempty terminal set `P`, every Steiner point has degree `3` and is coplanar with its three
neighbors. -/
theorem cor_2_2_degree_three_and_coplanar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (hP : P.Nonempty) (T : SteinerTree P)
    (hopt : T.IsOptimal) {s : ↥T.vertices} (hsP : (s : E) ∉ P) :
    T.vertexDegree s = 3 ∧
      Coplanar ℝ (insert (s : E) ((Subtype.val : ↥T.vertices → E) '' T.graph.neighborSet s)) :=
  ⟨T.vertexDegree_eq_three_of_notMem hP hopt hsP,
    T.coplanar_insert_neighbors_of_isCandidateOptimal (hopt.isCandidateOptimal hP) hsP⟩

/-- **Theorem 2.3 (`arxiv.tex:166-168`)**: in an optimal
Steiner tree on `P` (`2 ≤ P.card`), there are at most `P.card - 2` Steiner points. -/
theorem thm_2_3_card_steinerPoints_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (hP : 2 ≤ P.card) (T : SteinerTree P)
    (hopt : T.IsOptimal) :
    T.steinerPoints.card ≤ P.card - 2 :=
  T.card_steinerPoints_le_of_isOptimal hP hopt

/-- **Theorem 2.4 (`arxiv.tex:172-175`)**: in an optimal Steiner tree on a
nonempty terminal set `P`, all Steiner points lie within `convexHull ℝ (P : Set E)`. -/
theorem thm_2_4_steinerPoints_subset_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (hP : P.Nonempty) (T : SteinerTree P)
    (hopt : T.IsOptimal) :
    (T.steinerPoints : Set E) ⊆ convexHull ℝ (P : Set E) :=
  T.steinerPoints_subset_convexHull hP hopt.1

/-- **Theorem 2.5 (Repaired, Non-Degenerate Realizations; `arxiv.tex:177-180`)**:
for a fixed degree-`3` tree topology `G` on `↥P ⊕ S`, any minimal realization `x₁` whose edges all
have nonzero Euclidean length is the unique minimal realization of `G`. -/
theorem thm_2_5_unique_minTopology_of_nondegenerate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (hP : P.Nonempty)
    {S : Type*} [Fintype S] {G : _root_.SimpleGraph (↥P ⊕ S)} (hG : G.IsTree)
    (hdeg : ∀ s : S, (by classical exact G.degree (.inr s)) = 3)
    {x₁ x₂ : S → E} (hx₁ : IsMinTopology P G x₁) (hx₂ : IsMinTopology P G x₂)
    (hnondeg : ∀ u v : ↥P ⊕ S, G.Adj u v → evalPlacement P x₁ u ≠ evalPlacement P x₁ v) :
    x₂ = x₁ :=
  eq_of_isMinTopology_of_nondegenerate hP hG hdeg hx₁ hx₂ hnondeg

/-- **Theorem 2.5 (Repaired, Affinely Independent Terminals; `arxiv.tex:177-180`)**:
when the terminal set `P` is affinely independent (including `regularSimplexTerminals d`), every
degree-`3` tree topology `G` on `↥P ⊕ S` admits a unique minimal realization `x : S → E`, even
allowing collapsed edges. -/
theorem thm_2_5_existsUnique_minTopology_of_affineIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Finset E} (hP : P.Nonempty)
    (haff : AffineIndependent ℝ (Subtype.val : ↥P → E))
    {S : Type*} [Fintype S] {G : _root_.SimpleGraph (↥P ⊕ S)} (hG : G.IsTree)
    (hdeg : ∀ s : S, (by classical exact G.degree (.inr s)) = 3) :
    ∃! x : S → E, IsMinTopology P G x :=
  existsUnique_isMinTopology_of_affineIndependent hP haff hG hdeg

/-- **Counterexample to Literal Unconditional Theorem 2.5 (`arxiv.tex:177-180`)**:
in `ℝ^1` (`EuclideanSpace ℝ (Fin 1)`), on the `4` collinear terminals `{0, 1, 2, 3}` with full
Steiner topology `{0, 3} ~ s_0 ~ s_1 ~ {1, 2}` (where every terminal has degree `1` and both
Steiner labels have degree `3`), there exist two distinct minimal realizations `x₁ ≠ x₂` (in fact
every `s_0 = s_1 = t` for `t ∈ [1, 2]` achieves the global minimum length `4`). -/
theorem thm_2_5_counterexample_collinear_four :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 1))) (G : _root_.SimpleGraph (↥P ⊕ Fin 2))
      (x₁ x₂ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      P.card = 4 ∧
      G.IsTree ∧
      (∀ p : ↥P, (by classical exact G.degree (.inl p)) = 1) ∧
      (∀ s : Fin 2, (by classical exact G.degree (.inr s)) = 3) ∧
      IsMinTopology P G x₁ ∧
      IsMinTopology P G x₂ ∧
      x₁ ≠ x₂ := by
  classical
  let pt (c : ℝ) : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ c
  have hpt_apply : ∀ (c : ℝ) (i : Fin 1), pt c i = c := fun _ _ ↦ rfl
  have hpt_dist : ∀ a b : ℝ, dist (pt a) (pt b) = |a - b| := by
    intro a b
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, hpt_apply, hpt_apply, Real.dist_eq,
      Real.sqrt_sq (abs_nonneg _)]
  have hpt_inj : Function.Injective pt := fun a b h ↦ by
    simpa [hpt_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  let P : Finset (EuclideanSpace ℝ (Fin 1)) := {pt 0, pt 1, pt 2, pt 3}
  have hP_card : P.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [hpt_inj.eq_iff]
  let p0 : ↥P := ⟨pt 0, by simp [P]⟩
  let p1 : ↥P := ⟨pt 1, by simp [P]⟩
  let p2 : ↥P := ⟨pt 2, by simp [P]⟩
  let p3 : ↥P := ⟨pt 3, by simp [P]⟩
  have hp_exhaust : ∀ p : ↥P, p = p0 ∨ p = p1 ∨ p = p2 ∨ p = p3 := by
    rintro ⟨x, hx⟩
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  let E_set : Finset (Sym2 (↥P ⊕ Fin 2)) :=
    {s(.inl p0, .inr 0), s(.inl p3, .inr 0), s(.inr 0, .inr 1),
      s(.inl p1, .inr 1), s(.inl p2, .inr 1)}
  let G : _root_.SimpleGraph (↥P ⊕ Fin 2) :=
    _root_.SimpleGraph.fromEdgeSet (E_set : Set (Sym2 (↥P ⊕ Fin 2)))
  have hp01 : p0 ≠ p1 := fun h ↦ by have := hpt_inj (congrArg Subtype.val h); norm_num at this
  have hp02 : p0 ≠ p2 := fun h ↦ by have := hpt_inj (congrArg Subtype.val h); norm_num at this
  have hp03 : p0 ≠ p3 := fun h ↦ by have := hpt_inj (congrArg Subtype.val h); norm_num at this
  have hp12 : p1 ≠ p2 := fun h ↦ by have := hpt_inj (congrArg Subtype.val h); norm_num at this
  have hp13 : p1 ≠ p3 := fun h ↦ by have := hpt_inj (congrArg Subtype.val h); norm_num at this
  have hp23 : p2 ≠ p3 := fun h ↦ by have := hpt_inj (congrArg Subtype.val h); norm_num at this
  have hE_nodup : E_set.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hp12]
    · simp
    · simp
    · simp [hp03]
  have hG_edges : G.edgeFinset = E_set := by
    ext e
    rw [_root_.SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      rw [_root_.SimpleGraph.mem_edgeSet, _root_.SimpleGraph.fromEdgeSet_adj]
      simp only [Finset.mem_coe]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rintro rfl
      simp only [E_set, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h
      rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      all_goals exact nomatch (h1.symm.trans h2)
  have hG_edges_any : ∀ (inst : Fintype G.edgeSet),
      @_root_.SimpleGraph.edgeFinset _ G inst = E_set :=
    fun inst ↦ (congrArg (@_root_.SimpleGraph.edgeFinset _ G) (Subsingleton.elim inst _)).trans
      hG_edges
  have hG_adj : ∀ u v : ↥P ⊕ Fin 2, G.Adj u v ↔ s(u, v) ∈ E_set := by
    intro u v
    rw [← _root_.SimpleGraph.mem_edgeSet, ← G.mem_edgeFinset, hG_edges]
  have hG_tree : G.IsTree := by
    rw [_root_.SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨{ preconnected := ?_, nonempty := ⟨.inr 0⟩ }, ?_⟩
    · have hr0 : ∀ w : ↥P ⊕ Fin 2, G.Reachable (.inr 0) w := by
        rintro (p | s)
        · rcases hp_exhaust p with rfl | rfl | rfl | rfl
          · exact ((hG_adj (.inr 0) (.inl p0)).mpr (by rw [Sym2.eq_swap]; simp [E_set])).reachable
          · exact ((hG_adj (.inr 0) (.inr 1)).mpr (by simp [E_set])).reachable.trans
              ((hG_adj (.inr 1) (.inl p1)).mpr (by rw [Sym2.eq_swap]; simp [E_set])).reachable
          · exact ((hG_adj (.inr 0) (.inr 1)).mpr (by simp [E_set])).reachable.trans
              ((hG_adj (.inr 1) (.inl p2)).mpr (by rw [Sym2.eq_swap]; simp [E_set])).reachable
          · exact ((hG_adj (.inr 0) (.inl p3)).mpr (by rw [Sym2.eq_swap]; simp [E_set])).reachable
        · fin_cases s
          · exact _root_.SimpleGraph.Reachable.refl _
          · exact ((hG_adj (.inr 0) (.inr 1)).mpr (by simp [E_set])).reachable
      exact fun a b ↦ (hr0 a).symm.trans (hr0 b)
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_of_finset' G.edgeFinset (fun e ↦ by simp [_root_.SimpleGraph.mem_edgeFinset]),
        hG_edges, hE_nodup, Fintype.card_sum, Fintype.card_coe, hP_card, Fintype.card_fin]
  have hdeg_P : ∀ p : ↥P, G.degree (.inl p) = 1 := by
    intro p
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    rcases hp_exhaust p with rfl | rfl | rfl | rfl
    · have hN : G.neighborFinset (.inl p0) = {.inr 0} := by
        ext w; rw [_root_.SimpleGraph.mem_neighborFinset, hG_adj, Finset.mem_singleton]
        rcases w with q | s
        · rcases hp_exhaust q with rfl | rfl | rfl | rfl <;> simp [E_set]
        · fin_cases s <;> simp [E_set, hp01, hp02, hp03]
      rw [hN, Finset.card_singleton]
    · have hN : G.neighborFinset (.inl p1) = {.inr 1} := by
        ext w; rw [_root_.SimpleGraph.mem_neighborFinset, hG_adj, Finset.mem_singleton]
        rcases w with q | s
        · rcases hp_exhaust q with rfl | rfl | rfl | rfl <;> simp [E_set]
        · fin_cases s <;> simp [E_set, hp01.symm, hp12, hp13]
      rw [hN, Finset.card_singleton]
    · have hN : G.neighborFinset (.inl p2) = {.inr 1} := by
        ext w; rw [_root_.SimpleGraph.mem_neighborFinset, hG_adj, Finset.mem_singleton]
        rcases w with q | s
        · rcases hp_exhaust q with rfl | rfl | rfl | rfl <;> simp [E_set]
        · fin_cases s <;> simp [E_set, hp02.symm, hp12.symm, hp23]
      rw [hN, Finset.card_singleton]
    · have hN : G.neighborFinset (.inl p3) = {.inr 0} := by
        ext w; rw [_root_.SimpleGraph.mem_neighborFinset, hG_adj, Finset.mem_singleton]
        rcases w with q | s
        · rcases hp_exhaust q with rfl | rfl | rfl | rfl <;> simp [E_set]
        · fin_cases s <;> simp [E_set, hp03.symm, hp13.symm, hp23.symm]
      rw [hN, Finset.card_singleton]
  have hdeg_S : ∀ s : Fin 2, G.degree (.inr s) = 3 := by
    intro s
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases s
    · change (G.neighborFinset (.inr 0)).card = 3
      have hN : G.neighborFinset (.inr 0) = {.inl p0, .inl p3, .inr 1} := by
        ext w; rw [_root_.SimpleGraph.mem_neighborFinset, hG_adj]
        rcases w with q | t
        · rcases hp_exhaust q with rfl | rfl | rfl | rfl <;>
            simp [E_set, hp01, hp02, hp03, hp13, hp23, hp01.symm, hp02.symm,
              hp13.symm, hp23.symm]
        · fin_cases t <;> simp [E_set]
      rw [hN, Finset.card_insert_of_notMem (by simp [hp03]),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    · change (G.neighborFinset (.inr 1)).card = 3
      have hN : G.neighborFinset (.inr 1) = {.inl p1, .inl p2, .inr 0} := by
        ext w; rw [_root_.SimpleGraph.mem_neighborFinset, hG_adj]
        rcases w with q | t
        · rcases hp_exhaust q with rfl | rfl | rfl | rfl <;>
            simp [E_set, hp01, hp02, hp12, hp13, hp23, hp01.symm, hp02.symm,
              hp12.symm, hp13.symm, hp23.symm]
        · fin_cases t <;> simp [E_set]
      rw [hN, Finset.card_insert_of_notMem (by simp [hp12]),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hdeg_P_any : ∀ (p : ↥P) (inst : Fintype (G.neighborSet (.inl p))),
      @_root_.SimpleGraph.degree _ G (.inl p) inst = 1 := fun p inst ↦
    (congrArg (@_root_.SimpleGraph.degree _ G (.inl p)) (Subsingleton.elim inst _)).trans
      (hdeg_P p)
  have hdeg_S_any : ∀ (s : Fin 2) (inst : Fintype (G.neighborSet (.inr s))),
      @_root_.SimpleGraph.degree _ G (.inr s) inst = 3 := fun s inst ↦
    (congrArg (@_root_.SimpleGraph.degree _ G (.inr s)) (Subsingleton.elim inst _)).trans
      (hdeg_S s)
  have hlen_formula : ∀ y : Fin 2 → EuclideanSpace ℝ (Fin 1),
      topologyLength P G y =
        |0 - y 0 0| + |3 - y 0 0| + |y 0 0 - y 1 0| + |1 - y 1 0| + |2 - y 1 0| := by
    intro y
    rw [topologyLength_eq_sum, hG_edges_any]
    simp only [E_set]
    rw [Finset.sum_insert (by simp [hp03]),
      Finset.sum_insert (by simp),
      Finset.sum_insert (by simp),
      Finset.sum_insert (by simp [hp12]),
      Finset.sum_singleton]
    have hy : ∀ s : Fin 2, y s = pt (y s 0) := fun s ↦ by
      ext i; fin_cases i; rfl
    simp only [edgeLength_mk, evalPlacement_inl, evalPlacement_inr, p0, p1, p2, p3]
    conv_lhs =>
      rw [hy 0, hy 1, hpt_dist, hpt_dist, hpt_dist, hpt_dist, hpt_dist]
    ring
  have hlen_ge : ∀ y : Fin 2 → EuclideanSpace ℝ (Fin 1), 4 ≤ topologyLength P G y := by
    intro y
    rw [hlen_formula y]
    have h1 : 3 ≤ |0 - y 0 0| + |3 - y 0 0| := by
      have := abs_sub_le (0 : ℝ) (y 0 0) 3
      rw [abs_sub_comm 3 (y 0 0)]
      norm_num at this ⊢
      linarith
    have h2 : 1 ≤ |1 - y 1 0| + |2 - y 1 0| := by
      have := abs_sub_le (1 : ℝ) (y 1 0) 2
      rw [abs_sub_comm 2 (y 1 0)]
      norm_num at this ⊢
      linarith
    have h3 : 0 ≤ |y 0 0 - y 1 0| := abs_nonneg _
    linarith
  let x₁ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt (5 / 4)
  let x₂ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ pt (7 / 4)
  have hx₁_len : topologyLength P G x₁ = 4 := by
    rw [hlen_formula x₁]
    simp only [x₁, hpt_apply]
    norm_num
  have hx₂_len : topologyLength P G x₂ = 4 := by
    rw [hlen_formula x₂]
    simp only [x₂, hpt_apply]
    norm_num
  refine ⟨P, G, x₁, x₂, hP_card, hG_tree, fun p ↦ hdeg_P_any p _, fun s ↦ hdeg_S_any s _,
    fun y ↦ hx₁_len ▸ hlen_ge y, fun y ↦ hx₂_len ▸ hlen_ge y, fun h ↦ ?_⟩
  have hval := congrArg (fun x : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ x 0 0) h
  simp only [x₁, x₂, hpt_apply] at hval
  norm_num at hval

/-- Standing-hypothesis non-vacuity witness for repaired Theorem 2.5 on the `4`-terminal regular
simplex in `ℝ^4`. -/
theorem nonvacuity_thm_2_5_regularSimplex_four :
    ∃ (G : _root_.SimpleGraph (↥(regularSimplexTerminals 4) ⊕ Fin 2)),
      G.IsTree ∧
      (∀ s : Fin 2, (by classical exact G.degree (.inr s)) = 3) ∧
      ∃! x : Fin 2 → EuclideanSpace ℝ (Fin 4),
        IsMinTopology (regularSimplexTerminals 4) G x := by
  classical
  let P := regularSimplexTerminals 4
  let e : Fin 4 ≃ ↥P :=
    { toFun := fun i ↦ ⟨simplexVertex 4 i, simplexVertex_mem_regularSimplexTerminals 4 i⟩
      invFun := fun q ↦ (mem_regularSimplexTerminals_iff.mp q.2).choose
      left_inv := fun i ↦ simplexVertex_injective 4
        (mem_regularSimplexTerminals_iff.mp
          (simplexVertex_mem_regularSimplexTerminals 4 i)).choose_spec
      right_inv := fun q ↦ Subtype.ext (mem_regularSimplexTerminals_iff.mp q.2).choose_spec }
  let E_set : Finset (Sym2 (↥P ⊕ Fin 2)) :=
    {s(.inl (e 0), .inr 0), s(.inl (e 1), .inr 0), s(.inr 0, .inr 1),
      s(.inl (e 2), .inr 1), s(.inl (e 3), .inr 1)}
  let G : _root_.SimpleGraph (↥P ⊕ Fin 2) :=
    _root_.SimpleGraph.fromEdgeSet (E_set : Set (Sym2 (↥P ⊕ Fin 2)))
  have he_ne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun _ _ hij h ↦ hij (e.injective h)
  have hE_card : E_set.card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [he_ne 2 3 (by decide)]
    · simp
    · simp
    · simp [he_ne 0 1 (by decide)]
  have hG_edges : G.edgeFinset = E_set := by
    ext ed
    rw [_root_.SimpleGraph.mem_edgeFinset]
    induction ed using Sym2.ind with
    | _ u v =>
      rw [_root_.SimpleGraph.mem_edgeSet, _root_.SimpleGraph.fromEdgeSet_adj]
      simp only [Finset.mem_coe]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      rintro rfl
      simp only [E_set, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h
      rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) |
        (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
      all_goals exact nomatch (h1.symm.trans h2)
  have hG_adj : ∀ u v : ↥P ⊕ Fin 2, G.Adj u v ↔ s(u, v) ∈ E_set := by
    intro u v; rw [← _root_.SimpleGraph.mem_edgeSet, ← G.mem_edgeFinset, hG_edges]
  have hG_tree : G.IsTree := by
    rw [_root_.SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨{ preconnected := ?_, nonempty := ⟨.inr 0⟩ }, ?_⟩
    · have hr0 : ∀ w : ↥P ⊕ Fin 2, G.Reachable (.inr 0) w := by
        rintro (p | s)
        · have hp : e (e.symm p) = p := e.apply_symm_apply p
          rw [← hp]
          generalize e.symm p = i
          fin_cases i
          · exact ((hG_adj (.inr 0) (.inl (e 0))).mpr
              (by rw [Sym2.eq_swap]; simp [E_set])).reachable
          · exact ((hG_adj (.inr 0) (.inl (e 1))).mpr
              (by rw [Sym2.eq_swap]; simp [E_set])).reachable
          · exact ((hG_adj (.inr 0) (.inr 1)).mpr (by simp [E_set])).reachable.trans
              ((hG_adj (.inr 1) (.inl (e 2))).mpr
                (by rw [Sym2.eq_swap]; simp [E_set])).reachable
          · exact ((hG_adj (.inr 0) (.inr 1)).mpr (by simp [E_set])).reachable.trans
              ((hG_adj (.inr 1) (.inl (e 3))).mpr
                (by rw [Sym2.eq_swap]; simp [E_set])).reachable
        · fin_cases s
          · exact _root_.SimpleGraph.Reachable.refl _
          · exact ((hG_adj (.inr 0) (.inr 1)).mpr (by simp [E_set])).reachable
      exact fun a b ↦ (hr0 a).symm.trans (hr0 b)
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_of_finset' G.edgeFinset (fun ed ↦ by simp [_root_.SimpleGraph.mem_edgeFinset]),
        hG_edges, hE_card, Fintype.card_sum, Fintype.card_coe, card_regularSimplexTerminals,
        Fintype.card_fin]
  have hdeg_S : ∀ s : Fin 2, G.degree (.inr s) = 3 := by
    intro s
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases s
    · change (G.neighborFinset (.inr 0)).card = 3
      have hN : G.neighborFinset (.inr 0) = {.inl (e 0), .inl (e 1), .inr 1} := by
        ext w; rw [_root_.SimpleGraph.mem_neighborFinset, hG_adj]
        rcases w with p | t
        · rw [← e.apply_symm_apply p]
          generalize e.symm p = i
          fin_cases i <;>
            simp [E_set, e.injective.eq_iff]
        · fin_cases t <;> simp [E_set]
      rw [hN, Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    · change (G.neighborFinset (.inr 1)).card = 3
      have hN : G.neighborFinset (.inr 1) = {.inl (e 2), .inl (e 3), .inr 0} := by
        ext w; rw [_root_.SimpleGraph.mem_neighborFinset, hG_adj]
        rcases w with p | t
        · rw [← e.apply_symm_apply p]
          generalize e.symm p = i
          fin_cases i <;>
            simp [E_set, e.injective.eq_iff]
        · fin_cases t <;> simp [E_set]
      rw [hN, Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
        Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hdeg_S_any : ∀ (s : Fin 2) (inst : Fintype (G.neighborSet (.inr s))),
      @_root_.SimpleGraph.degree _ G (.inr s) inst = 3 := fun s inst ↦
    (congrArg (@_root_.SimpleGraph.degree _ G (.inr s)) (Subsingleton.elim inst _)).trans
      (hdeg_S s)
  exact ⟨G, hG_tree, fun s ↦ hdeg_S_any s _,
    thm_2_5_existsUnique_minTopology_of_affineIndependent
      (regularSimplexTerminals_nonempty (by decide))
      (affineIndependent_regularSimplexTerminals 4) hG_tree (fun s ↦ hdeg_S_any s _)⟩

/-! ### 5. Open Conjectures (`Prop` Definitions) -/

/-- **Gilbert–Pollak Steiner Ratio Conjecture (`arxiv.tex:118-120`)**:
the minimum Steiner ratio over all planar point configurations with at least two points is
`√3 / 2`. -/
@[expose]
def GilbertPollakConjecture : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → Real.sqrt 3 / 2 ≤ steinerRatio P

theorem gilbertPollakConjecture_iff :
    GilbertPollakConjecture ↔
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ P.card → Real.sqrt 3 / 2 ≤ steinerRatio P :=
  Iff.rfl

/-- **Conjecture 1.2 ("Simplex is the Best", `arxiv.tex:124-126`)**:
for every `d ≥ 1`, the `d + 1` vertices of a `d`-dimensional regular simplex minimize the Steiner
ratio over all configurations of `d + 1` points in any Euclidean space. -/
@[expose]
def SimplexIsTheBestConjecture : Prop :=
  ∀ (d n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin n))),
    1 ≤ d → P.card = d + 1 → steinerRatio (regularSimplexTerminals (d + 1)) ≤ steinerRatio P

theorem simplexIsTheBestConjecture_iff :
    SimplexIsTheBestConjecture ↔
      ∀ (d n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin n))),
        1 ≤ d → P.card = d + 1 →
          steinerRatio (regularSimplexTerminals (d + 1)) ≤ steinerRatio P :=
  Iff.rfl

/-- **Conjecture 1.3 ("Simplex is the Best for Graph Embeddings", `arxiv.tex:131-133`)**:
over all finite simple graphs `G` with `m ≥ 1` edges, the characteristic-vector edge embedding of
the star graph `K_{1, m}` minimizes the optimal Euclidean Steiner tree cost. -/
@[expose]
def SimplexIsTheBestGraphEmbedConjecture : Prop :=
  ∀ (m n : ℕ) (G : _root_.SimpleGraph (Fin n)),
    1 ≤ m → (by classical exact G.edgeFinset.card) = m →
      infSteinerCost (graphEdgeTerminals (starGraph m)) ≤
        infSteinerCost (graphEdgeTerminals G)

theorem simplexIsTheBestGraphEmbedConjecture_iff :
    SimplexIsTheBestGraphEmbedConjecture ↔
      ∀ (m n : ℕ) (G : _root_.SimpleGraph (Fin n)),
        1 ≤ m → (by classical exact G.edgeFinset.card) = m →
          infSteinerCost (graphEdgeTerminals (starGraph m)) ≤
            infSteinerCost (graphEdgeTerminals G) :=
  Iff.rfl

/-- **Conjecture 4.1 ("Optimal Topology of Steiner Trees of the Regular Simplex",
`arxiv.tex:348-350`)**:
for `2 ≤ 2^k < d ≤ 2^{k+1}`, every optimal Steiner tree of the regular `d`-simplex has topology
isomorphic to the unrooted graph `(BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph` of the
unique good binary tree of height `k + 1` on `d` leaves. -/
@[expose]
def OptimalTopologyRegularSimplexConjecture : Prop :=
  ∀ (k d : ℕ), 1 ≤ k → 2 ^ k < d → d ≤ 2 ^ (k + 1) →
    ∀ T : SteinerTree (regularSimplexTerminals d), T.IsOptimal →
      Nonempty (T.graph ≃g (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph)

theorem optimalTopologyRegularSimplexConjecture_iff :
    OptimalTopologyRegularSimplexConjecture ↔
      ∀ (k d : ℕ), 1 ≤ k → 2 ^ k < d → d ≤ 2 ^ (k + 1) →
        ∀ T : SteinerTree (regularSimplexTerminals d), T.IsOptimal →
          Nonempty (T.graph ≃g (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph) :=
  Iff.rfl

/-- **Conjecture A.1 ("Euclidean Steiner Tree for Regular Simplicial Complexes",
`arxiv.tex:837-843`)**:
for all `r ∈ (0, 1)` and `α ∈ (0, 1 / r - 1)`, there exist `s > 0`, `β > 0`, and `M ≥ 1` such that
for every regular unit simplicial complex `P ⊆ ℝ^n` on `m = P.card ≥ M` vertices:
* **Completeness**: if `P` can be partitioned into at most `r m` unit regular simplices, then `P`
  admits a Euclidean Steiner tree of cost at most `s m`;
* **Soundness**: if `P` cannot be partitioned into fewer than `(1 + α) r m` unit regular
  simplices, then every Euclidean Steiner tree of `P` has cost at least `(1 + β) s m`.

Note: under this literal phrasing (including the singleton convention `arxiv.tex:845`), the
conjecture is provably false (`simplicialComplexSteinerTreesConjecture_disproof`). See
`GraphEdgeSimplicialComplexSteinerTreesConjecture` for the weakened conjecture actually used in
Theorem A.2. -/
@[expose]
def SimplicialComplexSteinerTreesConjecture : Prop :=
  ∀ r α : ℝ, 0 < r → r < 1 → 0 < α → α < 1 / r - 1 →
    ∃ (s β : ℝ) (M : ℕ), 0 < s ∧ 0 < β ∧ 1 ≤ M ∧
      ∀ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin n))),
        IsRegularUnitSimplicialComplex P → M ≤ P.card →
          ((simplexPartitionNumber P : ℝ) ≤ r * (P.card : ℝ) →
            infSteinerCost P ≤ s * (P.card : ℝ)) ∧
          ((1 + α) * r * (P.card : ℝ) ≤ (simplexPartitionNumber P : ℝ) →
            (1 + β) * s * (P.card : ℝ) ≤ infSteinerCost P)

theorem simplicialComplexSteinerTreesConjecture_iff :
    SimplicialComplexSteinerTreesConjecture ↔
      ∀ r α : ℝ, 0 < r → r < 1 → 0 < α → α < 1 / r - 1 →
        ∃ (s β : ℝ) (M : ℕ), 0 < s ∧ 0 < β ∧ 1 ≤ M ∧
          ∀ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin n))),
            IsRegularUnitSimplicialComplex P → M ≤ P.card →
              ((simplexPartitionNumber P : ℝ) ≤ r * (P.card : ℝ) →
                infSteinerCost P ≤ s * (P.card : ℝ)) ∧
              ((1 + α) * r * (P.card : ℝ) ≤ (simplexPartitionNumber P : ℝ) →
                (1 + β) * s * (P.card : ℝ) ≤ infSteinerCost P) :=
  Iff.rfl

/-- **Disproof of Literal Conjecture A.1 (`arxiv.tex:837-845`)**:
under the literal statement `SimplicialComplexSteinerTreesConjecture` over arbitrary
`IsRegularUnitSimplicialComplex P`, taking `r = 1 / 2`, `α = 1 / 2`, and `M` equispaced points
`0, δ, …, (M - 1) * δ` in `ℝ¹` with `δ = min (1 / (2 * M)) (s / 2)` yields a `0`-dimensional
regular unit simplicial complex of size `M` with all pairwise distances `< 1` (hence
`simplexPartitionNumber P = M ≥ (1 + α) r M`) whose path Steiner tree has cost
`≤ (s / 2) * M < (1 + β) * s * M`, contradicting Soundness. -/
theorem simplicialComplexSteinerTreesConjecture_disproof :
    ¬ SimplicialComplexSteinerTreesConjecture := by
  classical
  intro hconj
  obtain ⟨s, β, M, hs, hβ, hM1, hbounds⟩ :=
    hconj (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let δ : ℝ := min (1 / (2 * (M : ℝ))) (s / 2)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ 1 / (2 * (M : ℝ)) := min_le_left _ _
  have hδ_le2 : δ ≤ s / 2 := min_le_right _ _
  let pt : Fin M → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ EuclideanSpace.single (0 : Fin 1) ((i : ℝ) * δ)
  let P : Finset (EuclideanSpace ℝ (Fin 1)) := Finset.univ.image pt
  have hpt_dist : ∀ i j : Fin M, dist (pt i) (pt j) = |(i : ℝ) - (j : ℝ)| * δ := by
    intro i j
    have hdiff : pt i - pt j =
        EuclideanSpace.single (0 : Fin 1) (((i : ℝ) - (j : ℝ)) * δ) := by
      ext k
      fin_cases k
      simp [pt, sub_mul]
    rw [dist_eq_norm, hdiff, PiLp.norm_single, Real.norm_eq_abs, abs_mul,
      abs_of_pos hδ_pos]
  have hpt_inj : Function.Injective pt := by
    intro i j hij
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hij
    simp only [pt, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte] at h0
    have hmul := mul_right_cancel₀ hδ_pos.ne' h0
    exact Fin.ext (Nat.cast_injective (R := ℝ) hmul)
  have hcard : P.card = M := by
    rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_fin]
  have hcomplex : IsRegularUnitSimplicialComplex P := by
    let K : Finset (Finset (EuclideanSpace ℝ (Fin 1))) := P.image fun x ↦ ({x} : Finset _)
    refine ⟨K, ?_, ?_, ?_, ?_⟩
    · intro σ hσ
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hσ
      exact isUnitRegularSimplex_singleton x
    · intro σ hσ τ hτ_ne hτσ
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hσ
      rw [Finset.subset_singleton_iff] at hτσ
      rcases hτσ with rfl | rfl
      · exact absurd hτ_ne Finset.not_nonempty_empty
      · exact hσ
    · intro σ₁ hσ₁ σ₂ hσ₂
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hσ₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hσ₂
      by_cases hx : x₁ = x₂
      · subst hx; simp
      · simp only [Finset.coe_singleton, convexHull_singleton]
        ext y
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ (hx (h1.symm.trans h2)).elim, fun hy ↦ ?_⟩
        exfalso
        have hy' : y ∈ convexHull ℝ (∅ : Set (EuclideanSpace ℝ (Fin 1))) := by
          convert hy
          ext z
          simp [hx]
        simp at hy'
    · ext x; simp [K]
  have hdist_lt : ∀ x ∈ P, ∀ y ∈ P, dist x y < 1 := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hpt_dist]
    have hi : (i : ℝ) < (M : ℝ) := by exact_mod_cast i.isLt
    have hj : (j : ℝ) < (M : ℝ) := by exact_mod_cast j.isLt
    have habs : |(i : ℝ) - (j : ℝ)| < (M : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
    have hmul_lt : |(i : ℝ) - (j : ℝ)| * δ < (M : ℝ) * δ :=
      mul_lt_mul_of_pos_right habs hδ_pos
    have hMδ : (M : ℝ) * δ ≤ 1 / 2 := by
      calc (M : ℝ) * δ ≤ (M : ℝ) * (1 / (2 * (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hδ_le1 hM_pos.le
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    linarith
  have hpart_ge : (1 + (1 / 2 : ℝ)) * (1 / 2) * (P.card : ℝ) ≤
      (simplexPartitionNumber P : ℝ) := by
    obtain ⟨parts, hparts, hparts_card⟩ :=
      exists_isUnitSimplexPartition_eq_simplexPartitionNumber P
    have hS_card : ∀ S ∈ parts, S.card = 1 := by
      intro S hS
      have hunit := hparts.1 S hS
      obtain ⟨x, hx⟩ := hunit.1
      have hS_eq : S = {x} := by
        ext y
        refine ⟨fun hy ↦ Finset.mem_singleton.mpr ?_, fun hy ↦ (Finset.mem_singleton.mp hy) ▸ hx⟩
        by_contra hne
        have hxP : x ∈ P :=
          hparts.2.2 ▸ (@Finset.mem_biUnion _ _ _ _ (Classical.decEq _) _).mpr ⟨S, hS, hx⟩
        have hyP : y ∈ P :=
          hparts.2.2 ▸ (@Finset.mem_biUnion _ _ _ _ (Classical.decEq _) _).mpr ⟨S, hS, hy⟩
        have h1 : dist x y = 1 := hunit.2 x hx y hy (fun h ↦ hne h.symm)
        linarith [hdist_lt x hxP y hyP]
      rw [hS_eq, Finset.card_singleton]
    have hP_le_parts : P.card ≤ parts.card := by
      calc P.card = (@Finset.biUnion _ _ (Classical.decEq _) parts id).card := by
            rw [hparts.2.2]
        _ ≤ ∑ S ∈ parts, S.card := @Finset.card_biUnion_le _ _ (Classical.decEq _) parts id
        _ = ∑ _ ∈ parts, 1 := Finset.sum_congr rfl hS_card
        _ = parts.card := by simp
    have hM_le_part : P.card ≤ simplexPartitionNumber P := hparts_card ▸ hP_le_parts
    have hM_le_real : (P.card : ℝ) ≤ (simplexPartitionNumber P : ℝ) := by
      exact_mod_cast hM_le_part
    have hP_nonneg : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsound := (hbounds 1 P hcomplex (by omega)).2 hpart_ge
  let G : _root_.SimpleGraph (Fin M) :=
    _root_.SimpleGraph.fromRel fun i j : Fin M ↦ i.val + 1 = j.val
  have hG_reach0 : ∀ k : ℕ, (hk : k < M) → G.Reachable ⟨0, hM1⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact _root_.SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hk_lt : k < M := Nat.lt_of_succ_lt hk
      have hadj : G.Adj ⟨k, hk_lt⟩ ⟨k + 1, hk⟩ := by
        rw [_root_.SimpleGraph.fromRel_adj]
        refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, Or.inl rfl⟩
      exact (ih hk_lt).trans hadj.reachable
  have hG_conn : G.Connected :=
    { preconnected := fun i j ↦ (hG_reach0 i.val i.isLt).symm.trans (hG_reach0 j.val j.isLt)
      nonempty := ⟨⟨0, hM1⟩⟩ }
  obtain ⟨T, _, hT_cost⟩ := exists_steinerTree_le_edge_sum G hG_conn pt fun p hp ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨i, rfl⟩
  have hedge_len : ∀ (inst : Fintype G.edgeSet),
      ∀ e ∈ @_root_.SimpleGraph.edgeFinset _ G inst, edgeLength pt e = δ := by
    intro inst e he
    induction e using Sym2.ind with
    | _ i j =>
      rw [@_root_.SimpleGraph.mem_edgeFinset _ G s(i, j) inst, _root_.SimpleGraph.mem_edgeSet,
        _root_.SimpleGraph.fromRel_adj] at he
      rw [edgeLength_mk, hpt_dist]
      have habs : |(i : ℝ) - (j : ℝ)| = 1 := by
        rcases he.2 with h | h
        · have hcast : (i : ℝ) + 1 = (j : ℝ) := by exact_mod_cast h
          rw [show (i : ℝ) - (j : ℝ) = -1 by linarith, abs_neg, abs_one]
        · have hcast : (j : ℝ) + 1 = (i : ℝ) := by exact_mod_cast h
          rw [show (i : ℝ) - (j : ℝ) = 1 by linarith, abs_one]
      rw [habs, one_mul]
  have hedge_card : ∀ (inst : Fintype G.edgeSet),
      (@_root_.SimpleGraph.edgeFinset _ G inst).card ≤ M := by
    intro inst
    let φ : Fin M → Sym2 (Fin M) := fun k ↦ s(k, ⟨min (k.val + 1) (M - 1), by omega⟩)
    have hsub : @_root_.SimpleGraph.edgeFinset _ G inst ⊆ Finset.univ.image φ := by
      intro e he
      induction e using Sym2.ind with
      | _ i j =>
        rw [@_root_.SimpleGraph.mem_edgeFinset _ G s(i, j) inst, _root_.SimpleGraph.mem_edgeSet,
          _root_.SimpleGraph.fromRel_adj] at he
        rcases he.2 with h | h
        · refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
          have hj_eq : (⟨min (i.val + 1) (M - 1), by omega⟩ : Fin M) = j :=
            Fin.ext (by dsimp; omega)
          simp [φ, hj_eq]
        · refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
          have hi_eq : (⟨min (j.val + 1) (M - 1), by omega⟩ : Fin M) = i :=
            Fin.ext (by dsimp; omega)
          simp [φ, hi_eq, Sym2.eq_swap]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_image_le).trans (by simp))
  have hedge_sum_le : ∀ (inst : Fintype G.edgeSet),
      ∑ e ∈ @_root_.SimpleGraph.edgeFinset _ G inst, edgeLength pt e ≤ (M : ℝ) * (s / 2) := by
    intro inst
    calc ∑ e ∈ @_root_.SimpleGraph.edgeFinset _ G inst, edgeLength pt e
        = ∑ _ ∈ @_root_.SimpleGraph.edgeFinset _ G inst, δ :=
            Finset.sum_congr rfl (hedge_len inst)
      _ = ((@_root_.SimpleGraph.edgeFinset _ G inst).card : ℝ) * δ := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hedge_card inst) hδ_pos.le
      _ ≤ (M : ℝ) * (s / 2) := mul_le_mul_of_nonneg_left hδ_le2 hM_pos.le
  have hcost_le : T.cost ≤ (M : ℝ) * (s / 2) := hT_cost.trans (hedge_sum_le _)
  have hinf_le : infSteinerCost P ≤ (M : ℝ) * (s / 2) :=
    (infSteinerCost_le_cost T).trans hcost_le
  rw [hcard] at hsound
  have hgap_pos : 0 < (1 / 2 + β) * (s * (M : ℝ)) :=
    mul_pos (by linarith) (mul_pos hs hM_pos)
  linarith [show (1 + β) * s * (M : ℝ) - (M : ℝ) * (s / 2) = (1 / 2 + β) * (s * (M : ℝ)) by ring]

/-- Gap property for `unitGraphEdgeTerminals G` over finite triangle-free graphs `G` at fixed
parameters `r, α` (`arxiv.tex:104-112, 862, 888`). -/
@[expose]
def GraphEdgeSteinerGapProperty (r α : ℝ) : Prop :=
  ∃ (s β : ℝ) (M : ℕ), 0 < s ∧ 0 < β ∧ 1 ≤ M ∧
    ∀ (n : ℕ) (G : _root_.SimpleGraph (Fin n)),
      G.CliqueFree 3 → M ≤ (unitGraphEdgeTerminals G).card →
        ((simplexPartitionNumber (unitGraphEdgeTerminals G) : ℝ) ≤
            r * ((unitGraphEdgeTerminals G).card : ℝ) →
          infSteinerCost (unitGraphEdgeTerminals G) ≤
            s * ((unitGraphEdgeTerminals G).card : ℝ)) ∧
        ((1 + α) * r * ((unitGraphEdgeTerminals G).card : ℝ) ≤
            (simplexPartitionNumber (unitGraphEdgeTerminals G) : ℝ) →
          (1 + β) * s * ((unitGraphEdgeTerminals G).card : ℝ) ≤
            infSteinerCost (unitGraphEdgeTerminals G))

theorem graphEdgeSteinerGapProperty_iff (r α : ℝ) :
    GraphEdgeSteinerGapProperty r α ↔
      ∃ (s β : ℝ) (M : ℕ), 0 < s ∧ 0 < β ∧ 1 ≤ M ∧
        ∀ (n : ℕ) (G : _root_.SimpleGraph (Fin n)),
          G.CliqueFree 3 → M ≤ (unitGraphEdgeTerminals G).card →
            ((simplexPartitionNumber (unitGraphEdgeTerminals G) : ℝ) ≤
                r * ((unitGraphEdgeTerminals G).card : ℝ) →
              infSteinerCost (unitGraphEdgeTerminals G) ≤
                s * ((unitGraphEdgeTerminals G).card : ℝ)) ∧
            ((1 + α) * r * ((unitGraphEdgeTerminals G).card : ℝ) ≤
                (simplexPartitionNumber (unitGraphEdgeTerminals G) : ℝ) →
              (1 + β) * s * ((unitGraphEdgeTerminals G).card : ℝ) ≤
                infSteinerCost (unitGraphEdgeTerminals G)) :=
  Iff.rfl

/-- **Weakened Conjecture A.1 for Embedded Triangle-Free Graph Complexes
(`arxiv.tex:104-112, 862, 888`)**:
restricting Conjecture A.1 (`SimplicialComplexSteinerTreesConjecture`) to embedded point
configurations `unitGraphEdgeTerminals G` of finite triangle-free graphs `G` (whose pairwise
distinct distances all lie in `{1, √2}`, avoiding the arbitrary-metric counterexamples to literal
Conjecture A.1). -/
@[expose]
def GraphEdgeSimplicialComplexSteinerTreesConjecture : Prop :=
  ∀ r α : ℝ, 0 < r → r < 1 → 0 < α → α < 1 / r - 1 →
    GraphEdgeSteinerGapProperty r α

theorem graphEdgeSimplicialComplexSteinerTreesConjecture_iff :
    GraphEdgeSimplicialComplexSteinerTreesConjecture ↔
      ∀ r α : ℝ, 0 < r → r < 1 → 0 < α → α < 1 / r - 1 →
        GraphEdgeSteinerGapProperty r α :=
  Iff.rfl

end Papers.arxiv_2312_01252
