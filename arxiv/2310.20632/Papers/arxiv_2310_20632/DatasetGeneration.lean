module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Ignaz Rutter, "Constrained
   Planarity in Practice -- Engineering the Synchronized Planarity Algorithm", arXiv:2310.20632,
   https://arxiv.org/abs/2310.20632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Dataset Generation: Planar Triangulations, OGDF Failure, and Cluster-Complement Connectivity

Formalizes the graph-theoretic claims underlying dataset generation in Section 4.1
(`main.tex:434-466`) and Section 5 (`main.tex:625-642`) of Fink and Rutter, *"Constrained
Planarity in Practice -- Engineering the Synchronized Planarity Algorithm"* (`arXiv:2310.20632`):

1. **Euler's `3n - 6` maximal planar edge bound** (`main.tex:443`, `main.tex:462`, `main.tex:639`):
   proved directly from `SimpleGraph.PlanarMap` (`ThomassenPlanarMap`).
2. **OGDF random DFS-subtree separation failure** (`main.tex:449-451`, Fig. 6a): explicit 6-vertex
   planar graph with a connected DFS subtree `{a, b, c, d}` whose induced cycle `{b, c, d}`
   disconnects the complement `{u, v}`.
3. **Counterexample and sharp repairs for the triangulation-contraction generator**
   (`main.tex:452-458`): on the maximal planar octahedron `K_{2,2,2}`, starting with the induced
   tree `T = {0, 1, 2}` (connected complement `{3, 4, 5}`), vertex `3` has exactly **2** neighbors
   in `T`, yet adding `3` disconnects the complement `{4, 5}`. We prove the exact preservation
   criterion (`v` is not a cut-vertex of `G[Tᶜ]`) and that adding a vertex with a unique neighbor
   in `T` preserves acyclicity (`G[insert v T]` remains a tree).

## Main definitions

- `Papers.arxiv_2310_20632.ogdfFailureGraph`: explicit 6-vertex planar graph realizing Fig. 6a
  (`main.tex:429`, `main.tex:449-451`).
- `Papers.arxiv_2310_20632.octahedronGraph`: 6-vertex, 12-edge maximal planar octahedron
  `K_{2,2,2}`.

## Main results

- `Papers.arxiv_2310_20632.PlanarMap.card_edgeFinset_add_six_le`: Euler's edge bound
  `|E| + 6 ≤ 3|V|` for finite planar maps of minimum degree `≥ 2`.
- `Papers.arxiv_2310_20632.isTopologicallyPlanar_ogdfFailureGraph`,
  `Papers.arxiv_2310_20632.ogdfFailureGraph_connected_cluster_disconnected_compl`.
- `Papers.arxiv_2310_20632.octahedronGraph_edge_count`,
  `Papers.arxiv_2310_20632.exists_planarMap_octahedronGraph`,
  `Papers.arxiv_2310_20632.octahedron_two_neighbors_disconnects_compl`.
- `Papers.arxiv_2310_20632.insert_connected_compl_iff_not_isCutVertex`,
  `Papers.arxiv_2310_20632.isTree_induce_insert_of_unique_neighbor`.
-/

public section

namespace Papers.arxiv_2310_20632

open Equiv SimpleGraph

/-! ### 1. Euler's `3n - 6` Planar Edge Bound (`main.tex:443`, `main.tex:639`) -/

section EulerPlanarBound

variable {V : Type*} [Fintype V]

private lemma card_faceOrbit_ge_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : PlanarMap G) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (q : Quotient (Perm.SameCycle.setoid M.facePerm))
    [DecidableEq (Quotient (Perm.SameCycle.setoid M.facePerm))] :
    3 ≤ (Finset.univ.filter (fun d : G.Dart ↦ Quotient.mk _ d = q)).card := by
  classical
  induction q using Quotient.inductionOn with | _ d =>
  let f := M.facePerm
  have h1 : f d ≠ d := by
    intro heq
    have hfst := M.facePerm_fst d
    rw [heq] at hfst
    exact d.adj.ne hfst
  have h2 : f (f d) ≠ d := by
    intro heq
    have hfst2 : (f d).snd = d.fst := by
      have h := M.facePerm_fst (f d)
      rw [heq] at h
      exact h.symm
    have hfd_eq : f d = d.symm := Dart.ext (f d) d.symm (Prod.ext (M.facePerm_fst d) hfst2)
    have hfix : M.rot d.symm = d.symm := hfd_eq
    have hfix_inv : M.rot⁻¹ d.symm = d.symm := M.rot.injective (by simpa using hfix.symm)
    have hfix_pow : ∀ k : ℤ, (M.rot ^ k) d.symm = d.symm := fun k ↦
      Int.induction_on k rfl
        (fun _ ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
        (fun _ ih ↦ by rw [zpow_sub_one, Perm.mul_apply, hfix_inv, ih])
    have hall : ∀ w : V, G.Adj d.snd w → w = d.fst := by
      intro w hw
      obtain ⟨k, hk⟩ := M.sameCycle_of_fst_eq d.symm ⟨(d.snd, w), hw⟩ rfl
      rw [hfix_pow k] at hk
      exact (congrArg (fun x : G.Dart ↦ x.snd) hk).symm
    have hdeg_le : G.degree d.snd ≤ 1 := by
      have hsub : G.neighborFinset d.snd ⊆ {d.fst} := by
        intro w hw
        rw [Finset.mem_singleton]
        exact hall w ((G.mem_neighborFinset d.snd w).mp hw)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have := hmin d.snd
    omega
  have h12 : f (f d) ≠ f d := fun heq ↦ h1 (f.injective heq)
  have hsub : ({d, f d, f (f d)} : Finset G.Dart) ⊆
      Finset.univ.filter (fun x : G.Dart ↦ Quotient.mk (Perm.SameCycle.setoid f) x =
        Quotient.mk _ d) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact Quotient.sound ⟨-1, by simp⟩
    · exact Quotient.sound ⟨-2, by
        rw [show (-(2 : ℤ)) = -1 + -1 from rfl, zpow_add, zpow_neg_one]
        simp⟩
  have hcard3 : ({d, f d, f (f d)} : Finset G.Dart).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12.symm]
    · simp [h1.symm, h2.symm]
  exact hcard3 ▸ Finset.card_le_card hsub

/-- **Euler's maximal planar edge bound** (`main.tex:443`, `main.tex:462`, `main.tex:639`): every
finite simple graph of minimum degree at least `2` admitting a combinatorial planar map satisfies
`|E(G)| + 6 ≤ 3|V(G)|`. -/
theorem PlanarMap.card_edgeFinset_add_six_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : PlanarMap G) (hmin : ∀ v : V, 2 ≤ G.degree v) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V := by
  classical
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    have hpos : 0 < (G.neighborFinset v).card := by
      have := hmin v
      rw [G.card_neighborFinset_eq_degree]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (G.mem_neighborFinset v w).mp hw⟩
  have hV : TauCeti.orbitCount M.rot = Fintype.card V := M.orbitCount_rot_eq_card hnoiso
  have hE : 2 * TauCeti.orbitCount G.dartSymmPerm = Fintype.card G.Dart := by
    have hpm := G.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    rwa [Nat.card_eq_fintype_card] at hpm
  have hdart : Fintype.card G.Dart = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    let e : G.Dart ≃ Σ v : V, G.neighborSet v :=
      { toFun := fun d ↦ ⟨d.fst, ⟨d.snd, d.adj⟩⟩
        invFun := fun ⟨v, ⟨w, h⟩⟩ ↦ ⟨(v, w), h⟩
        left_inv := fun d ↦ Dart.ext _ _ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ G.card_neighborSet_eq_degree (v := v)
  have hE_eq : TauCeti.orbitCount G.dartSymmPerm = G.edgeFinset.card := by omega
  have hF_eq : TauCeti.orbitCount (G.dartSymmPerm * M.rot) =
      Fintype.card (Quotient (Perm.SameCycle.setoid M.facePerm)) := by
    rw [TauCeti.orbitCount_mul_comm]
    change TauCeti.orbitCount M.facePerm = _
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  have hsum :
      ∑ q : Quotient (Perm.SameCycle.setoid M.facePerm),
        (Finset.univ.filter (fun d : G.Dart ↦ Quotient.mk _ d = q)).card =
      Fintype.card G.Dart := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset G.Dart)
      Finset.univ (Quotient.mk (Perm.SameCycle.setoid M.facePerm))
  have h3F : 3 * Fintype.card (Quotient (Perm.SameCycle.setoid M.facePerm)) ≤
      Fintype.card G.Dart := by
    rw [← hsum]
    calc 3 * Fintype.card (Quotient (Perm.SameCycle.setoid M.facePerm))
        = ∑ _q : Quotient (Perm.SameCycle.setoid M.facePerm), 3 := by
          simp [mul_comm]
      _ ≤ ∑ q : Quotient (Perm.SameCycle.setoid M.facePerm),
            (Finset.univ.filter (fun d : G.Dart ↦ Quotient.mk _ d = q)).card :=
          Finset.sum_le_sum fun q _ ↦ card_faceOrbit_ge_three M hmin q
  have heul := M.euler_eq_two
  rw [hV, hE_eq, hF_eq, Nat.card_eq_fintype_card, hdart] at heul
  omega

end EulerPlanarBound

/-! ### 2. OGDF DFS-Subtree Separation Failure (`main.tex:449-451`, Fig. 6a) -/

section OGDFFailure

/-- Boolean adjacency matrix for `ogdfFailureGraph`. -/
@[expose] def ogdfAdj (x y : Fin 6) : Bool :=
  (x == 0 && y == 1) || (x == 1 && y == 0) ||
  (x == 1 && y == 2) || (x == 2 && y == 1) ||
  (x == 2 && y == 3) || (x == 3 && y == 2) ||
  (x == 1 && y == 3) || (x == 3 && y == 1) ||
  (x == 4 && y == 1) || (x == 1 && y == 4) ||
  (x == 4 && y == 2) || (x == 2 && y == 4) ||
  (x == 4 && y == 3) || (x == 3 && y == 4) ||
  (x == 5 && y == 0) || (x == 0 && y == 5) ||
  (x == 5 && y == 1) || (x == 1 && y == 5) ||
  (x == 5 && y == 3) || (x == 3 && y == 5)

/-- Explicit 6-vertex planar graph realizing the OGDF DFS-subtree separation example
(`main.tex:429`, `main.tex:449-451`): vertices `0..5` stand for `a, b, c, d, u, v`. The DFS subtree
`{a, b, c, d}` rooted at `a` contains the chord `bd` (`1-3`), forming a triangle `{b, c, d}` that
separates `u` (`4`) from `v` (`5`). -/
@[expose] def ogdfFailureGraph : SimpleGraph (Fin 6) where
  Adj x y := ogdfAdj x y = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelOgdfFailureGraphAdj : DecidableRel ogdfFailureGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (ogdfAdj x y = true))

private noncomputable def ogdfVert : Fin 6 → ℂ
  | 0 => (-2 : ℂ)
  | 1 => (-1 : ℂ) + Complex.I
  | 2 => Complex.I * 3
  | 3 => (1 : ℂ) + Complex.I
  | 4 => Complex.I * 2
  | 5 => -Complex.I

private lemma ogdfVert_injective : Function.Injective ogdfVert := by
  intro a b hab
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | (exfalso
       simp only [ogdfVert, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
         Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.mul_re,
         Complex.mul_im, Complex.I_re, Complex.I_im] at hre him
       linarith)

private lemma ogdf_seg_re (a b : Fin 6) (t : unitInterval) :
    (_root_.Path.segment (ogdfVert a) (ogdfVert b) t).re =
      (1 - (t : ℝ)) * (ogdfVert a).re + (t : ℝ) * (ogdfVert b).re := by
  change (AffineMap.lineMap (ogdfVert a) (ogdfVert b) (t : ℝ)).re = _
  rw [AffineMap.lineMap_apply_module]; simp

private lemma ogdf_seg_im (a b : Fin 6) (t : unitInterval) :
    (_root_.Path.segment (ogdfVert a) (ogdfVert b) t).im =
      (1 - (t : ℝ)) * (ogdfVert a).im + (t : ℝ) * (ogdfVert b).im := by
  change (AffineMap.lineMap (ogdfVert a) (ogdfVert b) (t : ℝ)).im = _
  rw [AffineMap.lineMap_apply_module]; simp

private lemma ogdf_seg_disjoint_ordered {a b c d : Fin 6}
    (hab : a < b) (hcd : c < d) (hord : a < c ∨ (a = c ∧ b < d))
    (h1 : ogdfFailureGraph.Adj a b) (h2 : ogdfFailureGraph.Adj c d) :
    Disjoint (_root_.Path.segment (ogdfVert a) (ogdfVert b) '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (ogdfVert c) (ogdfVert d) '' Set.Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have hre := congrArg Complex.re hst
  have him := congrArg Complex.im hst
  rw [ogdf_seg_re, ogdf_seg_re] at hre
  rw [ogdf_seg_im, ogdf_seg_im] at him
  set xt : ℝ := (t : ℝ)
  set xs : ℝ := (s : ℝ)
  fin_cases a <;> fin_cases b
  all_goals try exact absurd hab (by decide)
  all_goals try exact absurd h1 (by decide)
  all_goals fin_cases c <;> fin_cases d
  all_goals first
    | exact absurd hcd (by decide)
    | exact absurd hord (by decide)
    | exact absurd h2 (by decide)
    | (simp [ogdfVert] at hre him; linarith)

private lemma unitInterval_symm_mem_Ioo_dg {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    unitInterval.symm t ∈ Set.Ioo (0 : unitInterval) 1 := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  exact ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith,
    by change (1 : ℝ) - (t : ℝ) < 1; linarith⟩

private lemma ogdf_seg_image_Ioo_symm (a b : Fin 6) :
    _root_.Path.segment (ogdfVert b) (ogdfVert a) '' Set.Ioo (0 : unitInterval) 1 =
      _root_.Path.segment (ogdfVert a) (ogdfVert b) '' Set.Ioo (0 : unitInterval) 1 := by
  ext z
  constructor <;> rintro ⟨t, ht, rfl⟩
  · refine ⟨unitInterval.symm t, unitInterval_symm_mem_Ioo_dg ht, ?_⟩
    rw [← _root_.Path.segment_symm]; simp
  · refine ⟨unitInterval.symm t, unitInterval_symm_mem_Ioo_dg ht, ?_⟩
    rw [← _root_.Path.segment_symm]; simp

/-- `ogdfFailureGraph` is topologically planar (admits an explicit straight-line planar drawing
in `ℂ`). -/
theorem isTopologicallyPlanar_ogdfFailureGraph : ogdfFailureGraph.IsTopologicallyPlanar := by
  rw [isTopologicallyPlanar_iff]
  refine ⟨ogdfVert, fun u v _ ↦ _root_.Path.segment (ogdfVert u) (ogdfVert v), ?_⟩
  rw [isPlanarDrawing_iff]
  refine ⟨ogdfVert_injective,
    fun u v h ↦ _root_.Path.segment_injective_of_ne (ogdfVert_injective.ne h.ne),
    fun u v _ ↦ by rw [_root_.Path.range_segment, _root_.Path.range_segment, segment_symm],
    ?_, ?_⟩
  · intro u v h w ⟨t, ht, htw⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hre := congrArg Complex.re htw
    have him := congrArg Complex.im htw
    rw [ogdf_seg_re] at hre
    rw [ogdf_seg_im] at him
    set xt : ℝ := (t : ℝ)
    fin_cases u <;> fin_cases v
    all_goals try exact absurd h (by decide)
    all_goals fin_cases w
    all_goals first
      | (simp [ogdfVert] at hre him; done)
      | (simp [ogdfVert] at hre him; linarith)
  · intro u v u' v' h h' hdiff
    let a := min u v; let b := max u v
    let c := min u' v'; let d := max u' v'
    have hab : a < b := min_lt_max.mpr h.ne
    have hcd : c < d := min_lt_max.mpr h'.ne
    have hsab : s(a, b) = s(u, v) := by
      rcases lt_or_gt_of_ne h.ne with hlt | hgt
      · simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le]
      · simp [a, b, min_eq_right hgt.le, max_eq_left hgt.le, Sym2.eq_swap]
    have hscd : s(c, d) = s(u', v') := by
      rcases lt_or_gt_of_ne h'.ne with hlt | hgt
      · simp [c, d, min_eq_left hlt.le, max_eq_right hlt.le]
      · simp [c, d, min_eq_right hgt.le, max_eq_left hgt.le, Sym2.eq_swap]
    have hadj1 : ogdfFailureGraph.Adj a b := by
      rcases lt_or_gt_of_ne h.ne with hlt | hgt
      · simp only [a, b, min_eq_left hlt.le, max_eq_right hlt.le]; exact h
      · simp only [a, b, min_eq_right hgt.le, max_eq_left hgt.le]; exact h.symm
    have hadj2 : ogdfFailureGraph.Adj c d := by
      rcases lt_or_gt_of_ne h'.ne with hlt | hgt
      · simp only [c, d, min_eq_left hlt.le, max_eq_right hlt.le]; exact h'
      · simp only [c, d, min_eq_right hgt.le, max_eq_left hgt.le]; exact h'.symm
    have him1 : _root_.Path.segment (ogdfVert u) (ogdfVert v) '' Set.Ioo (0 : unitInterval) 1 =
        _root_.Path.segment (ogdfVert a) (ogdfVert b) '' Set.Ioo (0 : unitInterval) 1 := by
      rcases lt_or_gt_of_ne h.ne with hlt | hgt
      · simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le]
      · have ha : a = v := min_eq_right hgt.le
        have hb : b = u := max_eq_left hgt.le
        rw [ha, hb]
        exact ogdf_seg_image_Ioo_symm v u
    have him2 : _root_.Path.segment (ogdfVert u') (ogdfVert v') '' Set.Ioo (0 : unitInterval) 1 =
        _root_.Path.segment (ogdfVert c) (ogdfVert d) '' Set.Ioo (0 : unitInterval) 1 := by
      rcases lt_or_gt_of_ne h'.ne with hlt | hgt
      · simp [c, d, min_eq_left hlt.le, max_eq_right hlt.le]
      · have hc : c = v' := min_eq_right hgt.le
        have hd : d = u' := max_eq_left hgt.le
        rw [hc, hd]
        exact ogdf_seg_image_Ioo_symm v' u'
    rw [him1, him2]
    have hne_ab_cd : (a, b) ≠ (c, d) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨hac, hbd⟩
      exact hdiff (by rw [← hsab, ← hscd, hac, hbd])
    rcases lt_trichotomy a c with hac | hac | hca
    · exact ogdf_seg_disjoint_ordered hab hcd (Or.inl hac) hadj1 hadj2
    · rcases lt_or_gt_of_ne (fun hbd ↦ hne_ab_cd (Prod.ext hac hbd)) with hbd | hdb
      · exact ogdf_seg_disjoint_ordered hab hcd (Or.inr ⟨hac, hbd⟩) hadj1 hadj2
      · exact (ogdf_seg_disjoint_ordered hcd hab (Or.inr ⟨hac.symm, hdb⟩) hadj2 hadj1).symm
    · exact (ogdf_seg_disjoint_ordered hcd hab (Or.inl hca) hadj2 hadj1).symm

/-- **OGDF DFS-subtree separation theorem** (`main.tex:449-451`, Fig. 6a): in `ogdfFailureGraph`,
the DFS-subtree cluster `S = {0, 1, 2, 3}` is connected, yet its complement `Sᶜ = {4, 5}` is
disconnected. -/
theorem ogdfFailureGraph_connected_cluster_disconnected_compl :
    let S : Set (Fin 6) := {0, 1, 2, 3}
    (ogdfFailureGraph.induce S).Connected ∧ ¬ (ogdfFailureGraph.induce Sᶜ).Connected := by
  intro S
  constructor
  · have hne : Nonempty S := ⟨⟨0, by simp [S]⟩⟩
    have h01 : (ogdfFailureGraph.induce S).Adj ⟨0, by simp [S]⟩ ⟨1, by simp [S]⟩ := by decide
    have h12 : (ogdfFailureGraph.induce S).Adj ⟨1, by simp [S]⟩ ⟨2, by simp [S]⟩ := by decide
    have h23 : (ogdfFailureGraph.induce S).Adj ⟨2, by simp [S]⟩ ⟨3, by simp [S]⟩ := by decide
    have hreach0 : ∀ x : S, (ogdfFailureGraph.induce S).Reachable ⟨0, by simp [S]⟩ x := by
      rintro ⟨x, hx⟩
      fin_cases x
      · exact Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
      · simp [S] at hx
      · simp [S] at hx
    exact ⟨fun x y ↦ (hreach0 x).symm.trans (hreach0 y)⟩
  · intro hconn
    obtain ⟨p⟩ := hconn.preconnected ⟨4, by simp [S]⟩ ⟨5, by simp [S]⟩
    cases p with
    | @cons _ w _ hadj _ =>
      rcases w with ⟨w, hw⟩
      fin_cases w
      all_goals simp [S, ogdfFailureGraph, ogdfAdj] at hw hadj

end OGDFFailure

/-! ### 3. Octahedron Counterexample & Sharp Repairs (`main.tex:452-458`) -/

section TriangulationGenerator

/-- Boolean adjacency matrix for `octahedronGraph` (`K_{2,2,2}` on `Fin 6`). -/
@[expose] def octAdj (x y : Fin 6) : Bool :=
  (x != y) &&
    !((x == 0 && y == 2) || (x == 2 && y == 0) ||
      (x == 1 && y == 3) || (x == 3 && y == 1) ||
      (x == 4 && y == 5) || (x == 5 && y == 4))

/-- The **octahedron graph** `K_{2,2,2}` on `Fin 6`: equatorial 4-cycle `0 - 1 - 2 - 3 - 0` plus
north pole `4` and south pole `5` each adjacent to all four equatorial vertices. It is a
maximal planar triangulation with 6 vertices and `12 = 3 * 6 - 6` edges. -/
@[expose] def octahedronGraph : SimpleGraph (Fin 6) where
  Adj x y := octAdj x y = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelOctahedronAdj : DecidableRel octahedronGraph.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (octAdj x y = true))

/-- The octahedron has `12 = 3 * 6 - 6` edges (maximal planar edge count). -/
theorem octahedronGraph_edge_count :
    octahedronGraph.edgeFinset.card = 12 ∧
      octahedronGraph.edgeFinset.card + 6 = 3 * Fintype.card (Fin 6) := by
  decide

private def octRotFun (u v : Fin 6) : Fin 6 :=
  match u.val, v.val with
  | 0, 4 => 1 | 0, 3 => 4 | 0, 5 => 3 | 0, 1 => 5
  | 1, 4 => 2 | 1, 0 => 4 | 1, 5 => 0 | 1, 2 => 5
  | 2, 4 => 3 | 2, 1 => 4 | 2, 5 => 1 | 2, 3 => 5
  | 3, 4 => 0 | 3, 2 => 4 | 3, 5 => 2 | 3, 0 => 5
  | 4, 1 => 0 | 4, 2 => 1 | 4, 3 => 2 | 4, 0 => 3
  | 5, 3 => 0 | 5, 2 => 3 | 5, 1 => 2 | 5, 0 => 1
  | _, _ => v

private def octRotInvFun (u v : Fin 6) : Fin 6 :=
  match u.val, v.val with
  | 0, 1 => 4 | 0, 4 => 3 | 0, 3 => 5 | 0, 5 => 1
  | 1, 2 => 4 | 1, 4 => 0 | 1, 0 => 5 | 1, 5 => 2
  | 2, 3 => 4 | 2, 4 => 1 | 2, 1 => 5 | 2, 5 => 3
  | 3, 0 => 4 | 3, 4 => 2 | 3, 2 => 5 | 3, 5 => 0
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 0
  | 5, 0 => 3 | 5, 3 => 2 | 5, 2 => 1 | 5, 1 => 0
  | _, _ => v

private def octFaceId (u v : Fin 6) : Fin 8 :=
  match u.val, v.val with
  | 0, 1 => 0 | 1, 4 => 0 | 4, 0 => 0
  | 1, 2 => 1 | 2, 4 => 1 | 4, 1 => 1
  | 2, 3 => 2 | 3, 4 => 2 | 4, 2 => 2
  | 3, 0 => 3 | 0, 4 => 3 | 4, 3 => 3
  | 1, 0 => 4 | 0, 5 => 4 | 5, 1 => 4
  | 2, 1 => 5 | 1, 5 => 5 | 5, 2 => 5
  | 3, 2 => 6 | 2, 5 => 6 | 5, 3 => 6
  | 0, 3 => 7 | 3, 5 => 7 | 5, 0 => 7
  | _, _ => 0

private def octRotPerm : Perm octahedronGraph.Dart where
  toFun d := ⟨(d.fst, octRotFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩
    revert h; fin_cases u <;> fin_cases v <;> decide⟩
  invFun d := ⟨(d.fst, octRotInvFun d.fst d.snd), by
    rcases d with ⟨⟨u, v⟩, h⟩
    revert h; fin_cases u <;> fin_cases v <;> decide⟩
  left_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    apply Dart.ext; revert h; fin_cases u <;> fin_cases v <;> decide
  right_inv d := by
    rcases d with ⟨⟨u, v⟩, h⟩
    apply Dart.ext; revert h; fin_cases u <;> fin_cases v <;> decide

private def octCanonDart : Fin 6 → octahedronGraph.Dart
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(1, 0), by decide⟩
  | 2 => ⟨(2, 1), by decide⟩
  | 3 => ⟨(3, 0), by decide⟩
  | 4 => ⟨(4, 0), by decide⟩
  | 5 => ⟨(5, 0), by decide⟩

private def octCanonFaceDart : Fin 8 → octahedronGraph.Dart
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(1, 2), by decide⟩
  | 2 => ⟨(2, 3), by decide⟩
  | 3 => ⟨(3, 0), by decide⟩
  | 4 => ⟨(1, 0), by decide⟩
  | 5 => ⟨(2, 1), by decide⟩
  | 6 => ⟨(3, 2), by decide⟩
  | 7 => ⟨(0, 3), by decide⟩

/-- The octahedron admits a combinatorial planar map (with 6 vertices, 12 edges, and 8 triangular
faces). -/
theorem exists_planarMap_octahedronGraph : Nonempty (PlanarMap octahedronGraph) := by
  let G := octahedronGraph
  have hrot_fst : ∀ d : G.Dart, (octRotPerm d).fst = d.fst := fun _ ↦ rfl
  have hto_canon : ∀ d : G.Dart, octRotPerm.SameCycle d (octCanonDart d.fst) := by
    rintro ⟨⟨u, v⟩, h⟩
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd h (by decide)
      | exact ⟨0, by apply Dart.ext; rfl⟩
      | exact ⟨1, by apply Dart.ext; rfl⟩
      | exact ⟨2, by apply Dart.ext; rfl⟩
      | exact ⟨3, by apply Dart.ext; rfl⟩
  have hsame : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → octRotPerm.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst
    exact (hto_canon d₁).trans (hfst ▸ (hto_canon d₂).symm)
  have hcard : Fintype.card G.Dart = 24 := by decide
  have hE : TauCeti.orbitCount G.dartSymmPerm = 12 := by
    have hpm := G.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    rw [Nat.card_eq_fintype_card, hcard] at hpm
    omega
  have hV : TauCeti.orbitCount octRotPerm = 6 := by
    let φ : Quotient (Perm.SameCycle.setoid octRotPerm) → Fin 6 :=
      Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ ⟨k, hk⟩ ↦ by
        have hz : ∀ (m : ℤ) (d : G.Dart), ((octRotPerm ^ m) d).fst = d.fst := fun m ↦
          Int.induction_on m (fun d ↦ by simp)
            (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hrot_fst])
            (fun n ih d ↦ by
              rw [zpow_sub_one, Perm.mul_apply, ih]
              simpa using (hrot_fst (octRotPerm⁻¹ d)).symm)
        rw [← hk, hz]
    have hinj : Function.Injective φ := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (hsame d₁ d₂ h)
    have hsurj : Function.Surjective φ := fun u ↦ ⟨Quotient.mk _ (octCanonDart u), by
      fin_cases u <;> rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_fin]
  have hF : TauCeti.orbitCount (G.dartSymmPerm * octRotPerm) = 8 := by
    rw [TauCeti.orbitCount_mul_comm]
    let fperm := octRotPerm * G.dartSymmPerm
    have hinv_id : ∀ d : G.Dart, octFaceId (fperm d).fst (fperm d).snd = octFaceId d.fst d.snd := by
      rintro ⟨⟨u, v⟩, h⟩
      fin_cases u <;> fin_cases v
      all_goals first | exact absurd h (by decide) | rfl
    have hinv_zpow : ∀ (m : ℤ) (d : G.Dart),
        octFaceId ((fperm ^ m) d).fst ((fperm ^ m) d).snd = octFaceId d.fst d.snd := fun m ↦
      Int.induction_on m (fun d ↦ by simp)
        (fun n ih d ↦ by rw [zpow_add_one, Perm.mul_apply, ih, hinv_id])
        (fun n ih d ↦ by
          rw [zpow_sub_one, Perm.mul_apply, ih]
          simpa using (hinv_id (fperm⁻¹ d)).symm)
    have hto_face : ∀ d : G.Dart,
        fperm.SameCycle d (octCanonFaceDart (octFaceId d.fst d.snd)) := by
      rintro ⟨⟨u, v⟩, h⟩
      fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd h (by decide)
        | exact ⟨0, by apply Dart.ext; rfl⟩
        | exact ⟨1, by apply Dart.ext; rfl⟩
        | exact ⟨2, by apply Dart.ext; rfl⟩
    have hsameF : ∀ d₁ d₂ : G.Dart,
        octFaceId d₁.fst d₁.snd = octFaceId d₂.fst d₂.snd → fperm.SameCycle d₁ d₂ := by
      intro d₁ d₂ hid
      exact (hto_face d₁).trans (hid ▸ (hto_face d₂).symm)
    let ψ : Quotient (Perm.SameCycle.setoid fperm) → Fin 8 :=
      Quotient.lift (fun d : G.Dart ↦ octFaceId d.fst d.snd) fun d₁ d₂ ⟨k, hk⟩ ↦ by
        rw [← hk, hinv_zpow]
    have hinj : Function.Injective ψ := fun q₁ q₂ h ↦ by
      induction q₁ using Quotient.inductionOn with | _ d₁ =>
      induction q₂ using Quotient.inductionOn with | _ d₂ =>
      exact Quotient.sound (hsameF d₁ d₂ h)
    have hsurj : Function.Surjective ψ := fun i ↦ ⟨Quotient.mk _ (octCanonFaceDart i), by
      fin_cases i <;> rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩), Nat.card_fin]
  refine ⟨⟨octRotPerm, hrot_fst, hsame, ?_⟩⟩
  rw [hV, hE, hF, Nat.card_eq_fintype_card, hcard]
  norm_num

/-- **Counterexample to the "at most two neighbors" triangulation-generator condition**
(`main.tex:455-456`): in the maximal planar triangulation `octahedronGraph`, the induced subtree
`T = {0, 1, 2}` is a tree with connected complement `{3, 4, 5}`, and vertex `3 ∉ T` has **exactly
2 neighbors** already in `T` (namely `0` and `2`), yet adding `3` yields `T' = {0, 1, 2, 3}` whose
complement `{4, 5}` is disconnected. -/
theorem octahedron_two_neighbors_disconnects_compl :
    let T : Finset (Fin 6) := {0, 1, 2}
    (octahedronGraph.induce (T : Set (Fin 6))).IsTree ∧
      (octahedronGraph.induce ((T : Set (Fin 6))ᶜ : Set (Fin 6))).Connected ∧
      (3 : Fin 6) ∉ T ∧
      (octahedronGraph.neighborFinset 3 ∩ T).card = 2 ∧
      ¬ (octahedronGraph.induce (((insert 3 T : Finset (Fin 6)) : Set (Fin 6))ᶜ)).Connected := by
  intro T
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · constructor
    · have hne : Nonempty (T : Set (Fin 6)) := ⟨⟨0, by decide⟩⟩
      have h01 : (octahedronGraph.induce (T : Set (Fin 6))).Adj
          ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
      have h12 : (octahedronGraph.induce (T : Set (Fin 6))).Adj
          ⟨1, by decide⟩ ⟨2, by decide⟩ := by decide
      have hreach : ∀ x : (T : Set (Fin 6)),
          (octahedronGraph.induce (T : Set (Fin 6))).Reachable ⟨0, by decide⟩ x := by
        rintro ⟨x, hx⟩
        fin_cases x
        · exact Reachable.refl _
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
        · simp [T] at hx
        · simp [T] at hx
        · simp [T] at hx
      exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
    · intro v p hp
      have h3 := hp.three_le_length
      have hnodup : p.support.tail.Nodup := hp.support_nodup
      have hlen : p.support.tail.length = p.length := by simp [Walk.length_support]
      have hcard : Fintype.card (T : Set (Fin 6)) = 3 := by decide
      have hle : p.support.tail.length ≤ 3 := hcard ▸ hnodup.length_le_card
      have hlen3 : p.length = 3 := by omega
      cases p with
      | nil => simp at hlen3
      | @cons _ b _ hab p1 =>
        cases p1 with
        | nil => simp at hlen3
        | @cons _ c _ hbc p2 =>
          cases p2 with
          | nil => simp at hlen3
          | @cons _ d _ hcd p3 =>
            cases p3 with
            | nil =>
              rcases v with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
              have hnotri : ∀ x y z : Fin 6, x ∈ T → y ∈ T → z ∈ T →
                  ¬ (octahedronGraph.Adj x y ∧ octahedronGraph.Adj y z ∧
                    octahedronGraph.Adj z x) := by decide
              exact hnotri a b c ha hb hc ⟨hab, hbc, hcd⟩
            | cons _ _ => simp at hlen3
  · have hne : Nonempty ((T : Set (Fin 6))ᶜ : Set (Fin 6)) := ⟨⟨3, by decide⟩⟩
    have h34 : (octahedronGraph.induce ((T : Set (Fin 6))ᶜ : Set (Fin 6))).Adj
        ⟨3, by decide⟩ ⟨4, by decide⟩ := by decide
    have h35 : (octahedronGraph.induce ((T : Set (Fin 6))ᶜ : Set (Fin 6))).Adj
        ⟨3, by decide⟩ ⟨5, by decide⟩ := by decide
    have hreach : ∀ x : ((T : Set (Fin 6))ᶜ : Set (Fin 6)),
        (octahedronGraph.induce ((T : Set (Fin 6))ᶜ : Set (Fin 6))).Reachable
          ⟨3, by decide⟩ x := by
      rintro ⟨x, hx⟩
      fin_cases x
      · simp [T] at hx
      · simp [T] at hx
      · simp [T] at hx
      · exact Reachable.refl _
      · exact h34.reachable
      · exact h35.reachable
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
  · intro hconn
    obtain ⟨p⟩ := hconn.preconnected ⟨4, by decide⟩ ⟨5, by decide⟩
    cases p with
    | @cons _ w _ hadj _ =>
      rcases w with ⟨w, hw⟩
      fin_cases w
      all_goals simp [T, octahedronGraph, octAdj] at hw hadj

/-- **Exact characterization of complement-connectivity preservation**: given a subset `T` whose
complement `G[Tᶜ]` is connected and a vertex `v ∉ T` with `Tᶜ \ {v}` nonempty, adding `v` to `T`
leaves the complement `G[(insert v T)ᶜ]` connected if and only if `v` is **not** a cut-vertex of
`G[Tᶜ]`. -/
theorem insert_connected_compl_iff_not_isCutVertex {V : Type*} (G : SimpleGraph V) (T : Set V)
    (hconn : (G.induce Tᶜ).Connected) {v : V} (hv : v ∉ T)
    (hne : ∃ w : V, w ∉ insert v T) :
    (G.induce (insert v T)ᶜ).Connected ↔ ¬ (G.induce Tᶜ).IsCutVertex ⟨v, hv⟩ := by
  let S : Set V := (insert v T)ᶜ
  let Tc : Set V := Tᶜ
  have hwalk_lift : ∀ {x y : S},
      (G.induce S).Reachable x y ↔
        ∃ p : (G.induce Tc).Walk ⟨x.1, fun hx ↦ x.2 (Set.mem_insert_of_mem v hx)⟩
          ⟨y.1, fun hy ↦ y.2 (Set.mem_insert_of_mem v hy)⟩,
          (⟨v, hv⟩ : Tc) ∉ p.support := by
    intro x y
    constructor
    · rintro ⟨p⟩
      let φ : G.induce S →g G.induce Tc :=
        ⟨fun z ↦ ⟨z.1, fun hz ↦ z.2 (Set.mem_insert_of_mem v hz)⟩, fun hadj ↦ hadj⟩
      refine ⟨p.map φ, fun hmem ↦ ?_⟩
      rw [Walk.support_map, List.mem_map] at hmem
      rcases hmem with ⟨z, _, hz⟩
      exact z.2 (by
        have hval : z.1 = v := congrArg Subtype.val hz
        rw [hval]; exact Set.mem_insert v T)
    · rintro ⟨p, hp⟩
      have hbuild : ∀ {a b : Tc} (q : (G.induce Tc).Walk a b),
          (⟨v, hv⟩ : Tc) ∉ q.support →
          ∀ (ha : a.1 ∈ S) (hb : b.1 ∈ S),
            (G.induce S).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro _ ha hb; exact Reachable.refl _
        | @cons a b c hab q' ih =>
          intro hnot ha hc
          have hb_ne : b.1 ≠ v := fun hbv ↦
            hnot (by
              have : b = ⟨v, hv⟩ := Subtype.ext hbv
              rw [← this, Walk.support_cons]
              exact List.mem_cons_of_mem _ q'.start_mem_support)
          have hb : b.1 ∈ S := by
            rintro (rfl | hbT)
            · exact hb_ne rfl
            · exact b.2 hbT
          have hq' : (⟨v, hv⟩ : Tc) ∉ q'.support := fun hm ↦
            hnot (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
          exact Reachable.trans (SimpleGraph.Adj.reachable (show (G.induce S).Adj
            ⟨a.1, ha⟩ ⟨b.1, hb⟩ from hab)) (ih hq' hb hc)
      exact hbuild p hp x.2 y.2
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · intro hci ⟨u, w, huv, hwv, _, hblock⟩
    have hu : u.1 ∈ S := by
      rintro (huv' | huT)
      · exact huv (Subtype.ext huv')
      · exact u.2 huT
    have hw : w.1 ∈ S := by
      rintro (hwv' | hwT)
      · exact hwv (Subtype.ext hwv')
      · exact w.2 hwT
    obtain ⟨p, hp⟩ := (hwalk_lift (x := ⟨u.1, hu⟩) (y := ⟨w.1, hw⟩)).mp
      (hci.preconnected ⟨u.1, hu⟩ ⟨w.1, hw⟩)
    exact hp (hblock p)
  · intro hnotcut
    rcases hne with ⟨w₀, hw₀⟩
    have hneS : Nonempty S := ⟨⟨w₀, hw₀⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    rw [hwalk_lift]
    by_contra hnone
    push Not at hnone
    apply hnotcut
    refine ⟨⟨x.1, fun hx ↦ x.2 (Set.mem_insert_of_mem v hx)⟩,
      ⟨y.1, fun hy ↦ y.2 (Set.mem_insert_of_mem v hy)⟩,
      fun hx ↦ x.2 (by rw [congrArg Subtype.val hx]; exact Set.mem_insert v T),
      fun hy ↦ y.2 (by rw [congrArg Subtype.val hy]; exact Set.mem_insert v T),
      hconn.preconnected _ _, hnone⟩

/-- **Sharp repair for tree preservation**: if `G[T]` is a tree and `v ∉ T` has a **unique**
neighbor in `T` (rather than at most two), then `G[insert v T]` remains a tree (connected and
acyclic, so it introduces no separating cycle). -/
theorem isTree_induce_insert_of_unique_neighbor {V : Type*} (G : SimpleGraph V) (T : Set V)
    (hT : (G.induce T).IsTree) {v : V}
    (huniq : ∃! u : V, u ∈ T ∧ G.Adj v u) :
    (G.induce (insert v T)).IsTree := by
  classical
  rcases huniq with ⟨u₀, ⟨hu₀T, hvu₀⟩, hu₀_uniq⟩
  have hne : Nonempty (insert v T : Set V) := ⟨⟨v, Set.mem_insert v T⟩⟩
  have hconn : (G.induce (insert v T)).Connected := by
    let ι : G.induce T →g G.induce (insert v T) :=
      ⟨fun z ↦ ⟨z.1, Set.mem_insert_of_mem v z.2⟩, fun h ↦ h⟩
    have hvu₀' : (G.induce (insert v T)).Adj ⟨v, Set.mem_insert v T⟩
        ⟨u₀, Set.mem_insert_of_mem v hu₀T⟩ := hvu₀
    have hreach : ∀ x : (insert v T : Set V),
        (G.induce (insert v T)).Reachable ⟨v, Set.mem_insert v T⟩ x := by
      rintro ⟨x, rfl | hxT⟩
      · exact Reachable.refl _
      · obtain ⟨p⟩ := hT.1.preconnected ⟨u₀, hu₀T⟩ ⟨x, hxT⟩
        exact hvu₀'.reachable.trans ⟨p.map ι⟩
    exact ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩
  refine ⟨hconn, ?_⟩
  intro x p hp
  have hv_mem : (⟨v, Set.mem_insert v T⟩ : (insert v T : Set V)) ∈ p.support := by
    by_contra hv_not
    have hlift : ∀ {a b : (insert v T : Set V)} (q : (G.induce (insert v T)).Walk a b),
        (⟨v, Set.mem_insert v T⟩ : (insert v T : Set V)) ∉ q.support →
        ∀ (ha : a.1 ∈ T) (hb : b.1 ∈ T),
          ∃ qT : (G.induce T).Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩,
            qT.support.map (fun z ↦ (⟨z.1, Set.mem_insert_of_mem v z.2⟩ : (insert v T : Set V))) =
              q.support ∧ qT.length = q.length := by
      intro a b q
      induction q with
      | nil => intro _ ha hb; exact ⟨Walk.nil, rfl, rfl⟩
      | @cons a b c hab q' ih =>
        intro hnot ha hc
        have hbT : b.1 ∈ T := by
          rcases b.2 with hbv | hbT
          · exfalso
            exact hnot (by
              have : b = ⟨v, Set.mem_insert v T⟩ := Subtype.ext hbv
              rw [← this, Walk.support_cons]
              exact List.mem_cons_of_mem _ q'.start_mem_support)
          · exact hbT
        have hq' : (⟨v, Set.mem_insert v T⟩ : (insert v T : Set V)) ∉ q'.support := fun hm ↦
          hnot (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hm)
        obtain ⟨qT, hsupp, hlen⟩ := ih hq' hbT hc
        refine ⟨Walk.cons (show (G.induce T).Adj ⟨a.1, ha⟩ ⟨b.1, hbT⟩ from hab) qT, ?_,
          by simp [hlen]⟩
        simp [Walk.support_cons, hsupp]
    have hxT : x.1 ∈ T := by
      rcases x.2 with hxv | hxT
      · exfalso
        exact hv_not (by
          have : x = ⟨v, Set.mem_insert v T⟩ := Subtype.ext hxv
          rw [← this]; exact p.start_mem_support)
      · exact hxT
    obtain ⟨qT, hsupp, hlen⟩ := hlift p hv_not hxT hxT
    have hqT_cycle : qT.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · have he := hp.edges_nodup
        have hmap : qT.edges.map (Sym2.map (fun z : T ↦
            (⟨z.1, Set.mem_insert_of_mem v z.2⟩ : (insert v T : Set V)))) = p.edges := by
          let ι : G.induce T →g G.induce (insert v T) :=
            ⟨fun z ↦ ⟨z.1, Set.mem_insert_of_mem v z.2⟩, fun h ↦ h⟩
          have hqmap : qT.map ι = p := by
            apply Walk.ext_support
            rw [Walk.support_map]; exact hsupp
          rw [← hqmap, Walk.edges_map]; rfl
        rw [← hmap] at he
        exact List.Nodup.of_map _ he
      · intro hnil
        have h3 := hp.three_le_length
        rw [hnil] at hlen
        simp at hlen; omega
      · have hnd := hp.support_nodup
        rw [← hsupp] at hnd
        have htail : (qT.support.map (fun z : T ↦
            (⟨z.1, Set.mem_insert_of_mem v z.2⟩ : (insert v T : Set V)))).tail =
            qT.support.tail.map (fun z : T ↦
              (⟨z.1, Set.mem_insert_of_mem v z.2⟩ : (insert v T : Set V))) := by
          simp [List.map_tail]
        rw [htail] at hnd
        exact List.Nodup.of_map _ hnd
    exact hT.isAcyclic qT hqT_cycle
  let q := p.rotate ⟨v, Set.mem_insert v T⟩ hv_mem
  have hq : q.IsCycle := hp.rotate hv_mem
  have h3 := hq.three_le_length
  cases hq_eq : q with
  | nil => rw [hq_eq] at h3; simp at h3
  | @cons _ w _ hvw q' =>
    have hw_eq : w.1 = u₀ := by
      have hwT : w.1 ∈ T := by
        rcases w.2 with hwv | hwT
        · exact (hvw.ne (Subtype.ext hwv.symm)).elim
        · exact hwT
      exact hu₀_uniq w.1 ⟨hwT, hvw⟩
    have hq'_rev : (Walk.cons hvw q').reverse.IsCycle := hq_eq ▸ hq.reverse
    cases hrev : (Walk.cons hvw q').reverse with
    | nil =>
      have := hq'_rev.three_le_length
      rw [hrev] at this; simp at this
    | @cons _ w' _ hvw' q'' =>
      have hw'_eq : w'.1 = u₀ := by
        have hw'T : w'.1 ∈ T := by
          rcases w'.2 with hw'v | hw'T
          · exact (hvw'.ne (Subtype.ext hw'v.symm)).elim
          · exact hw'T
        exact hu₀_uniq w'.1 ⟨hw'T, hvw'⟩
      have hww' : w = w' := Subtype.ext (hw_eq.trans hw'_eq.symm)
      have hlast : s((⟨v, Set.mem_insert v T⟩ : (insert v T : Set V)), w') ∈
          q'.edges := by
        have hrev_edges : (Walk.cons hvw q').reverse.edges = (Walk.cons hvw q').edges.reverse :=
          Walk.edges_reverse _
        rw [hrev, Walk.edges_cons, Walk.edges_cons, List.reverse_cons] at hrev_edges
        have hlen_ge : 2 ≤ q'.edges.length := by
          rw [Walk.length_edges]
          have hqlen : (Walk.cons hvw q').length ≥ 3 := hq_eq ▸ hq.three_le_length
          rw [Walk.length_cons] at hqlen
          omega
        have hne_nil : q'.edges.reverse ≠ [] := by
          intro h0
          have := congrArg List.length h0
          rw [List.length_reverse, List.length_nil] at this
          omega
        cases hqr : q'.edges.reverse with
        | nil => exact (hne_nil hqr).elim
        | cons e es =>
          rw [hqr, List.cons_append] at hrev_edges
          have he : s((⟨v, Set.mem_insert v T⟩ : (insert v T : Set V)), w') = e :=
            (List.cons.inj hrev_edges).1
          rw [he]
          exact List.mem_reverse.mp (by rw [hqr]; simp)
      have hnodup_e := hq.edges_nodup
      rw [hq_eq, Walk.edges_cons, List.nodup_cons] at hnodup_e
      exact hnodup_e.1 (hww' ▸ hlast)

end TriangulationGenerator

end Papers.arxiv_2310_20632
