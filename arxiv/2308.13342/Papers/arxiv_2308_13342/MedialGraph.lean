module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import PaperLib.Combinatorics.MatrixTree.Eulerian
public import Papers.arxiv_2308_13342.MapGraph
public import Papers.arxiv_2308_13342.MatrixPivot

/-!
# Directed Medial Graph, Bouchet's Euler-Tour Bijection, and 2-Regular BEST

This module formalizes the directed medial graph `\vec M(\bG)` of a combinatorial map, its partial
duality invariance, 2-in-2-out regularity, strong connectivity on connected maps, the Laplacian
critical group `K_Δ(\bG)` with its reduced-Laplacian and matrix-tree determinant formulas, Bouchet's
bijection between spanning quasi-trees and Euler tours of `\vec M(\bG)`, and the 2-in-2-out BEST
bijection yielding `|K_Δ(\bG)| = spanningQuasiTreeCount \bG`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.13342».directedMedialGraph`: the directed medial graph `\vec M(\bG)` with
  vertex type `M.Edge` and edge type `M.D`, sending `d ↦ (e(d), e(σ(d)))`.
- `Papers.«arxiv-2308.13342».directedMedialGraph_partialDual`,
  `Papers.«arxiv-2308.13342».outdeg_directedMedialGraph`,
  `Papers.«arxiv-2308.13342».indeg_directedMedialGraph`,
  `Papers.«arxiv-2308.13342».isBalanced_directedMedialGraph`,
  `Papers.«arxiv-2308.13342».isStronglyConnected_directedMedialGraph`,
  `Papers.«arxiv-2308.13342».directedMedialGraph_laplacian_diag_of_isLoopless`:
  partial-dual invariance, 2-in-2-out Eulerian regularity, strong connectivity, and loopless
  Laplacian diagonal.
- `Papers.«arxiv-2308.13342».laplacianCriticalGroup`,
  `Papers.«arxiv-2308.13342».laplacianCriticalGroupPartialDualEquiv`,
  `Papers.«arxiv-2308.13342».laplacianCriticalGroupReducedEquiv`,
  `Papers.«arxiv-2308.13342».det_reduced_directedMedialGraph_laplacian`,
  `Papers.«arxiv-2308.13342».natCard_laplacianCriticalGroup_eq_det`,
  `Papers.«arxiv-2308.13342».rank_directedMedialGraph_laplacian_add_one`:
  the Laplacian critical group `K_Δ(\bG)`, reduced-Laplacian equivalence, determinant identity, and
  real Laplacian rank formula.
- `Papers.«arxiv-2308.13342».IsEulerTourDigraph`,
  `Papers.«arxiv-2308.13342».spanningQuasiTreeEquivEulerTour`:
  Bouchet's explicit bijection between spanning quasi-trees of `M` and Euler tours of
  `directedMedialGraph M`.
- `Papers.«arxiv-2308.13342».eulerTourEquivInArborescenceOfTwoRegular`,
  `Papers.«arxiv-2308.13342».natCard_laplacianCriticalGroup_eq_spanningQuasiTreeCount`:
  the 2-in-2-out BEST bijection and equality `|K_Δ(\bG)| = spanningQuasiTreeCount \bG`.

## Source correspondence

- Merino, Moffatt, and Noble, *The critical group of a combinatorial map* (`arXiv:2308.13342v2`),
  Section 7 (`\label{s.Laplace}`): `\label{dahdh}`, `\eqref{eq:lapboring}`, `\eqref{eq:lapsize}`,
  and `\label{lem:criticalssamesize}`.
-/

public section

namespace Papers.arxiv_2308_13342

open Equiv Matrix

universe u

/-! ### 1. Directed Medial Graph -/

/-- The directed medial graph `\vec M(\bG)` of a combinatorial map `M`, with vertex set `M.Edge`
and one directed edge per dart `d : M.D` from `M.edgeOf d` to `M.edgeOf (M.rot d)`. -/
def directedMedialGraph (M : PaperLib.RibbonGraph.{u}) : DirectedMultigraph M.Edge M.D where
  src := M.edgeOf
  tgt d := M.edgeOf (M.rot d)

/-- Source vertex of a dart-edge in `directedMedialGraph M`. -/
@[simp]
theorem directedMedialGraph_src (M : PaperLib.RibbonGraph.{u}) (d : M.D) :
    (directedMedialGraph M).src d = M.edgeOf d := by rfl

/-- Target vertex of a dart-edge in `directedMedialGraph M`. -/
@[simp]
theorem directedMedialGraph_tgt (M : PaperLib.RibbonGraph.{u}) (d : M.D) :
    (directedMedialGraph M).tgt d = M.edgeOf (M.rot d) := by rfl

/-- Partial duality preserves the directed medial graph identically (`\vec M(\bG^A) = \vec M(\bG)`).
-/
theorem directedMedialGraph_partialDual (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    directedMedialGraph (partialDual M A) = directedMedialGraph M := by
  ext d
  · rfl
  · change M.edgeOf (edgeRevRestrict M A (M.rot d)) = M.edgeOf (M.rot d)
    exact edgeOf_edgeRevRestrict M A (M.rot d)

/-- Geometric duality preserves the directed medial graph identically
(`\vec M(\bG^*) = \vec M(\bG)`). -/
theorem directedMedialGraph_chmutovDual (M : PaperLib.RibbonGraph.{u}) :
    directedMedialGraph (chmutovDual M) = directedMedialGraph M :=
  directedMedialGraph_partialDual M Finset.univ

private theorem outEdges_directedMedialGraph_eq (M : PaperLib.RibbonGraph.{u}) (e : M.Edge) :
    (directedMedialGraph M).outEdges e =
      {Quotient.out e, M.edgeRev (Quotient.out e)} := by
  ext d
  rw [(directedMedialGraph M).mem_outEdges, directedMedialGraph_src, Finset.mem_insert,
    Finset.mem_singleton]
  have hout : M.edgeOf (Quotient.out e) = e := Quotient.out_eq e
  conv_lhs => rw [← hout]
  exact M.edgeOf_eq_edgeOf_iff

/-- Every vertex of `directedMedialGraph M` has out-degree `2`. -/
@[simp]
theorem outdeg_directedMedialGraph (M : PaperLib.RibbonGraph.{u}) (e : M.Edge) :
    (directedMedialGraph M).outdeg e = 2 := by
  rw [(directedMedialGraph M).outdeg_def, outEdges_directedMedialGraph_eq]
  exact Finset.card_pair (M.edgeRev_ne (Quotient.out e)).symm

/-- Every vertex of `directedMedialGraph M` has in-degree `2`. -/
@[simp]
theorem indeg_directedMedialGraph (M : PaperLib.RibbonGraph.{u}) (e : M.Edge) :
    (directedMedialGraph M).indeg e = 2 := by
  rw [(directedMedialGraph M).indeg_def]
  have hbij : ((directedMedialGraph M).inEdges e).card =
      ((directedMedialGraph M).outEdges e).card := by
    refine Finset.card_bij (fun d _ ↦ M.rot d) (fun d hd ↦ ?_)
      (fun _ _ _ _ h ↦ M.rot.injective h) (fun d' hd' ↦ ?_)
    · rw [(directedMedialGraph M).mem_inEdges, directedMedialGraph_tgt] at hd
      exact ((directedMedialGraph M).mem_outEdges e (M.rot d)).mpr hd
    · rw [(directedMedialGraph M).mem_outEdges, directedMedialGraph_src] at hd'
      refine ⟨M.rot.symm d', ((directedMedialGraph M).mem_inEdges e (M.rot.symm d')).mpr ?_,
        M.rot.apply_symm_apply d'⟩
      simpa using hd'
  rw [hbij, ← (directedMedialGraph M).outdeg_def, outdeg_directedMedialGraph]

/-- `directedMedialGraph M` is balanced (`indeg e = outdeg e` at every edge-vertex `e`). -/
theorem isBalanced_directedMedialGraph (M : PaperLib.RibbonGraph.{u}) :
    (directedMedialGraph M).IsBalanced := by
  rw [DirectedMultigraph.isBalanced_iff]
  intro e
  rw [indeg_directedMedialGraph, outdeg_directedMedialGraph]

private theorem reachesIn_of_balanced_toGraph_reachable {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (G : DirectedMultigraph V E) (hbal : G.IsBalanced) {u v : V}
    (hreach : G.toGraph.Reachable u v) : G.ReachesIn Finset.univ u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hstep : ∀ a b : V, G.toGraph.Adj a b → G.ReachesIn Finset.univ a b := by
    intro a b hadj
    obtain ⟨e, he⟩ := hadj
    rw [G.toGraph_isLink] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact DirectedMultigraph.ReachesIn.single (Finset.mem_univ e)
    · by_contra hno
      let S : Finset V :=
        Finset.univ.filter fun w : V ↦ G.ReachesIn Finset.univ (G.tgt e) w
      have hbS : G.tgt e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (G.tgt e),
        DirectedMultigraph.ReachesIn.refl G Finset.univ (G.tgt e)⟩
      have haS : G.src e ∉ S := fun hmem ↦ hno (Finset.mem_filter.mp hmem).2
      have hsub : Finset.univ.filter (fun f : E ↦ G.src f ∈ S) ⊆
          Finset.univ.filter (fun f : E ↦ G.tgt f ∈ S) := by
        intro f hf
        have hfS : G.src f ∈ S := (Finset.mem_filter.mp hf).2
        have hreach_src := (Finset.mem_filter.mp hfS).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ f,
          Finset.mem_filter.mpr ⟨Finset.mem_univ (G.tgt f),
            hreach_src.trans (DirectedMultigraph.ReachesIn.single (Finset.mem_univ f))⟩⟩
      have hcard_out : (Finset.univ.filter (fun f : E ↦ G.src f ∈ S)).card =
          ∑ w ∈ S, G.outdeg w := by
        have hmaps : Set.MapsTo G.src (Finset.univ.filter (fun f : E ↦ G.src f ∈ S) : Set E)
            (S : Set V) := fun _ hf ↦ (Finset.mem_filter.mp hf).2
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [G.outdeg_def, G.outEdges_def]
        congr 1
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hw, h⟩⟩
      have hcard_in : (Finset.univ.filter (fun f : E ↦ G.tgt f ∈ S)).card =
          ∑ w ∈ S, G.indeg w := by
        have hmaps : Set.MapsTo G.tgt (Finset.univ.filter (fun f : E ↦ G.tgt f ∈ S) : Set E)
            (S : Set V) := fun _ hf ↦ (Finset.mem_filter.mp hf).2
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [G.indeg_def, G.inEdges_def]
        congr 1
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hw, h⟩⟩
      have hcard_eq : (Finset.univ.filter (fun f : E ↦ G.src f ∈ S)).card =
          (Finset.univ.filter (fun f : E ↦ G.tgt f ∈ S)).card := by
        rw [hcard_out, hcard_in]
        exact Finset.sum_congr rfl fun w _ ↦ (hbal w).symm
      have he_in : e ∈ Finset.univ.filter (fun f : E ↦ G.tgt f ∈ S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, hbS⟩
      have he_not_out : e ∉ Finset.univ.filter (fun f : E ↦ G.src f ∈ S) := by
        intro hmem
        exact haS (Finset.mem_filter.mp hmem).2
      have hlt := Finset.card_lt_card ⟨hsub, fun hsup ↦ he_not_out (hsup he_in)⟩
      omega
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  clear hreach
  have hwalk : ∀ {a b : V}, G.toGraph.Walk a b → G.ReachesIn Finset.univ a b := by
    intro a b w
    induction w with
    | nil => exact DirectedMultigraph.ReachesIn.refl G Finset.univ _
    | cons _ hlink _ ih => exact (hstep _ _ hlink.adj).trans ih
  exact hwalk p

/-- On any connected combinatorial map, `directedMedialGraph M` is strongly connected. -/
theorem isStronglyConnected_directedMedialGraph {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) :
    ∀ u v : M.Edge, (directedMedialGraph M).ReachesIn Finset.univ u v := by
  intro u v
  obtain ⟨du, rfl⟩ := M.edgeOf_surjective u
  obtain ⟨dv, rfl⟩ := M.edgeOf_surjective v
  obtain ⟨g, hg⟩ := hM.exists_smul_eq dv du
  have hgmem : (g : Equiv.Perm M.D) ∈ Subgroup.closure {M.rot, M.edgeRev} := by
    rw [← M.monodromyGroup_def]
    exact g.2
  have hreach : ∀ τ ∈ Subgroup.closure {M.rot, M.edgeRev}, ∀ d : M.D,
      (directedMedialGraph M).toGraph.Reachable
        (M.edgeOf (τ d)) (M.edgeOf d) := by
    intro τ hτ
    refine Subgroup.closure_induction (fun ρ hρ d ↦ ?_)
      (fun d ↦ Graph.Reachable.refl (Set.mem_univ _))
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ d ↦ (ih₁ (ρ₂ d)).trans (ih₂ d))
      (fun ρ _ ih d ↦ by
        have h := (ih (ρ⁻¹ d)).symm
        simpa using h) hτ
    rcases hρ with rfl | rfl
    · have hlink : (directedMedialGraph M).toGraph.IsLink d
          (M.edgeOf d) (M.edgeOf (M.rot d)) :=
        ((directedMedialGraph M).toGraph_isLink d _ _).mpr (Or.inl ⟨rfl, rfl⟩)
      exact hlink.reachable.symm
    · rw [M.edgeOf_edgeRev]
      exact Graph.Reachable.refl (Set.mem_univ _)
  have hgraph := hreach g.1 hgmem dv
  change (g : Equiv.Perm M.D) dv = du at hg
  rw [hg] at hgraph
  exact reachesIn_of_balanced_toGraph_reachable (directedMedialGraph M)
    (isBalanced_directedMedialGraph M) hgraph

/-- Row sums of `outLaplacianMatrix (fun _ ↦ 1)` on `directedMedialGraph M` vanish. -/
theorem sum_row_directedMedialGraph_laplacian (M : PaperLib.RibbonGraph.{u}) (u : M.Edge) :
    ∑ v : M.Edge, (directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ)) u v = 0 :=
  (directedMedialGraph M).sum_row_outLaplacianMatrix (fun _ ↦ (1 : ℤ)) u

/-- Column sums of `outLaplacianMatrix (fun _ ↦ 1)` on `directedMedialGraph M` vanish. -/
theorem sum_col_directedMedialGraph_laplacian (M : PaperLib.RibbonGraph.{u}) (v : M.Edge) :
    ∑ u : M.Edge, (directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ)) u v = 0 := by
  have hcol : ∑ u : M.Edge, (((directedMedialGraph M).outEdges u).filter
      (fun d ↦ (directedMedialGraph M).tgt d = v)).card =
      (directedMedialGraph M).indeg v := by
    have hfilt : ∀ u : M.Edge, ((directedMedialGraph M).outEdges u).filter
        (fun d ↦ (directedMedialGraph M).tgt d = v) =
        ((directedMedialGraph M).inEdges v).filter
          (fun d ↦ (directedMedialGraph M).src d = u) := fun u ↦ by
      ext d
      simp [(directedMedialGraph M).mem_outEdges, (directedMedialGraph M).mem_inEdges, and_comm]
    simp_rw [hfilt]
    rw [(directedMedialGraph M).indeg_def]
    exact (Finset.card_eq_sum_card_fiberwise (f := (directedMedialGraph M).src)
      (s := (directedMedialGraph M).inEdges v) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  simp only [DirectedMultigraph.outLaplacianMatrix_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← (directedMedialGraph M).outdeg_def]
  have hcast : (∑ u : M.Edge, ((((directedMedialGraph M).outEdges u).filter
      (fun d ↦ (directedMedialGraph M).tgt d = v)).card : ℤ)) =
      ((directedMedialGraph M).indeg v : ℤ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hcol
  rw [hcast, outdeg_directedMedialGraph, indeg_directedMedialGraph, sub_self]

/-- Every diagonal entry of `outLaplacianMatrix (fun _ ↦ 1)` on a loopless `directedMedialGraph M`
is `2`. -/
theorem directedMedialGraph_laplacian_diag_of_isLoopless (M : PaperLib.RibbonGraph.{u})
    (hloop : (directedMedialGraph M).IsLoopless) (e : M.Edge) :
    (directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ)) e e = 2 := by
  have hemp : ((directedMedialGraph M).outEdges e).filter
      (fun d ↦ (directedMedialGraph M).tgt d = e) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd htg
    rw [(directedMedialGraph M).mem_outEdges] at hd
    exact hloop d (hd.trans htg.symm)
  simp only [DirectedMultigraph.outLaplacianMatrix_apply, ↓reduceIte, hemp, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← (directedMedialGraph M).outdeg_def, outdeg_directedMedialGraph]
  rfl

/-! ### 2. Laplacian Critical Group `K_Δ(\bG)` -/

/-- The Laplacian critical group `K_Δ(\bG) := (ℤ^m ∩ 1^⊥) / ⟨Δ(\vec M(\bG))⟩` of a combinatorial
map `M`. -/
abbrev laplacianCriticalGroup (M : PaperLib.RibbonGraph.{u}) : Type u :=
  zeroSumCokernel ((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ)))

/-- Partial duality preserves `laplacianCriticalGroup` canonically. -/
def laplacianCriticalGroupPartialDualEquiv (M : PaperLib.RibbonGraph.{u})
    (A : Finset M.Edge) :
    laplacianCriticalGroup (partialDual M A) ≃+ laplacianCriticalGroup M :=
  (Submodule.quotEquivOfEq _ _ (congrArg
    (fun G : DirectedMultigraph M.Edge M.D ↦
      (rowSpan (G.outLaplacianMatrix (fun _ ↦ (1 : ℤ)))).comap
        (zeroSumSubmodule M.Edge).subtype)
    (directedMedialGraph_partialDual M A))).toAddEquiv

/-- Geometric duality preserves `laplacianCriticalGroup` canonically. -/
def laplacianCriticalGroupChmutovDualEquiv (M : PaperLib.RibbonGraph.{u}) :
    laplacianCriticalGroup (chmutovDual M) ≃+ laplacianCriticalGroup M :=
  laplacianCriticalGroupPartialDualEquiv M Finset.univ

/-- Equivalence `K_Δ(\bG) ≃+ ℤ^{m-1} / ⟨Δ^q(\vec M(\bG))⟩` between `laplacianCriticalGroup M`
and the row cokernel of the reduced medial-graph Laplacian at any root edge `q : M.Edge`. -/
def laplacianCriticalGroupReducedEquiv (M : PaperLib.RibbonGraph.{u}) (q : M.Edge) :
    laplacianCriticalGroup M ≃+
      rowCokernel (((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
        (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)) :=
  zeroSumCokernelEquivReduced
    (sum_row_directedMedialGraph_laplacian M)
    (sum_col_directedMedialGraph_laplacian M) q q

/-- Matrix-Tree formula for the reduced Laplacian of `directedMedialGraph M`: its determinant equals
the number of `q`-rooted in-arborescences of `directedMedialGraph M`. -/
theorem det_reduced_directedMedialGraph_laplacian (M : PaperLib.RibbonGraph.{u}) (q : M.Edge) :
    (((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
      (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)).det =
      ((@Finset.filter _ ((directedMedialGraph M).IsInArborescence q)
        (Classical.decPred _) Finset.univ).card : ℤ) := by
  rw [(directedMedialGraph M).det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum
    (fun _ ↦ (1 : ℤ)) q, (directedMedialGraph M).arborescenceWeightSum_one q]

private theorem exists_inArborescence_of_isStronglyConnected {V E : Type*} [Finite V] [Fintype E]
    (G : DirectedMultigraph V E)
    (hSC : ∀ u v : V, G.ReachesIn Finset.univ u v) (q : V) :
    ∃ T : Finset E, G.IsInArborescence q T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hex : ∀ u : V, ∃ n : ℕ, ∃ p : G.DirectedWalk Finset.univ u q, p.length = n := fun u ↦
    let ⟨p⟩ := (G.reachesIn_iff_nonempty_directedWalk Finset.univ u q).mp (hSC u q)
    ⟨p.length, p, rfl⟩
  let dist : V → ℕ := fun u ↦ Nat.find (hex u)
  have hstep_aux : ∀ {u z : V} (p : G.DirectedWalk Finset.univ u z), z = q → u ≠ q →
      p.length = dist u → ∃ e : E, G.src e = u ∧ dist (G.tgt e) < dist u := by
    intro u z p hz hu hp
    cases p with
    | nil => exact absurd hz hu
    | cons e _ hs ht p' =>
      subst hz ht
      have hle : dist (G.tgt e) ≤ p'.length := Nat.find_min' (hex _) ⟨p', rfl⟩
      have hlen := DirectedMultigraph.DirectedWalk.length_cons e ‹_› hs rfl p'
      exact ⟨e, hs, by omega⟩
  have hstep : ∀ v : {x : V // x ≠ q}, ∃ e : E, G.src e = v.1 ∧ dist (G.tgt e) < dist v.1 :=
    fun v ↦ let ⟨p, hp⟩ := Nat.find_spec (hex v.1); hstep_aux p rfl v.2 hp
  let φ : {x : V // x ≠ q} → E := fun v ↦ (hstep v).choose
  have hreach : ∀ n x, dist x = n →
      Relation.ReflTransGen (fun a b ↦ ∃ ha : a ≠ q, G.tgt (φ ⟨a, ha⟩) = b) x q := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hx
      by_cases hxq : x = q
      · subst hxq; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head ⟨hxq, rfl⟩
          (ih _ (hx ▸ (hstep ⟨x, hxq⟩).choose_spec.2) _ rfl)
  let T := (G.inArborescenceEquivAcyclicChoice q).symm
    ⟨φ, (G.isAcyclicChoice_def q φ).mpr
      ⟨fun v ↦ (hstep v).choose_spec.1, fun v ↦ hreach (dist v.1) v.1 rfl⟩⟩
  exact ⟨T.1, T.2⟩

/-- On any connected map `M` and root edge `q : M.Edge`, the reduced medial-graph Laplacian has
positive determinant. -/
theorem det_reduced_directedMedialGraph_laplacian_pos {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (q : M.Edge) :
    0 < (((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
      (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)).det := by
  rw [det_reduced_directedMedialGraph_laplacian]
  obtain ⟨T, hT⟩ := exists_inArborescence_of_isStronglyConnected (directedMedialGraph M)
    (isStronglyConnected_directedMedialGraph hM) q
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨T, @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mpr ⟨Finset.mem_univ _, hT⟩⟩)

/-- Size formula `\eqref{eq:lapsize}`: on any connected map `M` with root edge `q : M.Edge`,
`(|K_Δ(\bG)| : ℤ)` equals the determinant of the reduced medial-graph Laplacian. -/
theorem natCard_laplacianCriticalGroup_eq_det {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) (q : M.Edge) :
    (Nat.card (laplacianCriticalGroup M) : ℤ) =
      (((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
        (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)).det := by
  have hpos := det_reduced_directedMedialGraph_laplacian_pos hM q
  have hdet_ne : (((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
      (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
      (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)).det ≠ 0 := ne_of_gt hpos
  have h1 := natCard_zeroSumCokernel_eq_natAbs_det
    (sum_row_directedMedialGraph_laplacian M)
    (sum_col_directedMedialGraph_laplacian M) q hdet_ne
  rw [h1.1, h1.2, Int.natAbs_of_nonneg hpos.le]

/-- On a connected map with at least one edge, the real Laplacian of `directedMedialGraph M` has
rank `|M.Edge| - 1`. -/
theorem rank_directedMedialGraph_laplacian_add_one {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) [Nonempty M.Edge] :
    (((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).map
      (Int.castRingHom ℝ)).rank + 1 = Fintype.card M.Edge := by
  classical
  obtain ⟨q⟩ := ‹Nonempty M.Edge›
  let L : Matrix M.Edge M.Edge ℝ :=
    ((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).map (Int.castRingHom ℝ)
  have hsub_det : (L.submatrix (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
      (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)).det ≠ 0 := by
    have hmap : L.submatrix (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
        (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge) =
        (Int.castRingHom ℝ).mapMatrix
          (((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
            (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
            (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)) := by
      ext i j; rfl
    rw [hmap, ← RingHom.map_det]
    have hdet_ne : (((directedMedialGraph M).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
        (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)).det ≠ 0 :=
      ne_of_gt (det_reduced_directedMedialGraph_laplacian_pos hM q)
    exact Int.cast_ne_zero.mpr hdet_ne
  have hcard_ne : Fintype.card {e : M.Edge // e ≠ q} + 1 = Fintype.card M.Edge := by
    have h1 : Fintype.card {e : M.Edge // ¬ e ≠ q} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨q, not_not.mpr rfl⟩, fun x ↦ Subtype.ext (not_not.mp x.2)⟩
    have hsub := Fintype.card_subtype_compl (fun e : M.Edge ↦ ¬ e ≠ q)
    have heqv : {e : M.Edge // ¬ ¬ e ≠ q} ≃ {e : M.Edge // e ≠ q} :=
      Equiv.subtypeEquivRight fun _ ↦ not_not
    rw [Fintype.card_congr heqv, h1] at hsub
    have hpos : 0 < Fintype.card M.Edge := Fintype.card_pos_iff.mpr ⟨q⟩
    omega
  have hrank_ge : Fintype.card {e : M.Edge // e ≠ q} ≤ L.rank := by
    have hsub_rank := Matrix.rank_of_det_ne_zero hsub_det
    have hle := Matrix.rank_submatrix_le L
      (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
      (Subtype.val : {e : M.Edge // e ≠ q} → M.Edge)
    exact hsub_rank.symm.trans_le hle
  have hker_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker L.mulVecLin) := by
    rw [Submodule.one_le_finrank_iff]
    intro hbot
    let ones : M.Edge → ℝ := fun _ ↦ 1
    have hones_ker : ones ∈ LinearMap.ker L.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext u
      have hu : (∑ v : M.Edge, L u v) = 0 := by
        have hmap : L = (directedMedialGraph M).outLaplacianMatrix
            (⇑(Int.castRingHom ℝ) ∘ fun _ : M.D ↦ (1 : ℤ)) :=
          (directedMedialGraph M).outLaplacianMatrix_map (fun _ ↦ (1 : ℤ)) (Int.castRingHom ℝ)
        rw [hmap]
        exact (directedMedialGraph M).sum_row_outLaplacianMatrix _ u
      simpa [ones, Matrix.mulVec, dotProduct] using hu
    rw [hbot, Submodule.mem_bot] at hones_ker
    exact one_ne_zero (congrFun hones_ker q)
  have hrn := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  rw [Module.finrank_pi ℝ] at hrn
  change L.rank + Module.finrank ℝ (LinearMap.ker L.mulVecLin) = Fintype.card M.Edge at hrn
  change L.rank + 1 = Fintype.card M.Edge
  omega

/-! ### 3. Bouchet's Spanning-Quasi-Tree / Euler-Tour Bijection -/

/-- An Euler tour of a directed multigraph `G : DirectedMultigraph V E` is a cyclic permutation
`τ : Equiv.Perm E` respecting incidence `G.src (τ e) = G.tgt e`. -/
def IsEulerTourDigraph {V E : Type*} (G : DirectedMultigraph V E) (τ : Equiv.Perm E) : Prop :=
  IsCyclicPerm τ ∧ ∀ e : E, G.src (τ e) = G.tgt e

/-- Definitional expansion of `IsEulerTourDigraph`. -/
theorem isEulerTourDigraph_def {V E : Type*} (G : DirectedMultigraph V E) (τ : Equiv.Perm E) :
    IsEulerTourDigraph G τ = (IsCyclicPerm τ ∧ ∀ e : E, G.src (τ e) = G.tgt e) := by rfl

/-- Characterization of `IsEulerTourDigraph`. -/
@[simp]
theorem isEulerTourDigraph_iff {V E : Type*} (G : DirectedMultigraph V E) (τ : Equiv.Perm E) :
    IsEulerTourDigraph G τ ↔ IsCyclicPerm τ ∧ ∀ e : E, G.src (τ e) = G.tgt e := by rfl

private theorem isEulerTourDigraph_iff_isEulerianCycle {V E : Type*} [Finite E] [Nonempty E]
    (G : DirectedMultigraph V E) (τ : Equiv.Perm E) :
    IsEulerTourDigraph G τ ↔ G.IsEulerianCycle τ := by
  rw [isEulerTourDigraph_iff, G.isEulerianCycle_iff, isCyclicPerm_iff_orbitCount_eq_one]
  exact and_congr_right fun _ ↦ ⟨fun h e ↦ (h e).symm, fun h e ↦ (h e).symm⟩

private theorem eulerTour_directedMedialGraph_mem_or_edgeRev {M : PaperLib.RibbonGraph.{u}}
    {τ : Equiv.Perm M.D} (hτ : IsEulerTourDigraph (directedMedialGraph M) τ) (d : M.D) :
    τ d = M.rot d ∨ τ d = M.edgeRev (M.rot d) := by
  have he : M.edgeOf (τ d) = M.edgeOf (M.rot d) := hτ.2 d
  exact M.edgeOf_eq_edgeOf_iff.mp he

private theorem eulerTour_directedMedialGraph_preimage_dichotomy {M : PaperLib.RibbonGraph.{u}}
    {τ : Equiv.Perm M.D} (hτ : IsEulerTourDigraph (directedMedialGraph M) τ) (e : M.Edge) :
    (∀ d : M.D, M.edgeOf (M.rot d) = e → τ d = M.rot d) ∨
      (∀ d : M.D, M.edgeOf (M.rot d) = e → τ d = M.edgeRev (M.rot d)) := by
  obtain ⟨x, rfl⟩ := M.edgeOf_surjective e
  let d₁ := M.rot⁻¹ x
  let d₂ := M.rot⁻¹ (M.edgeRev x)
  have hd₁ : M.rot d₁ = x := M.rot.apply_symm_apply x
  have hd₂ : M.rot d₂ = M.edgeRev x := M.rot.apply_symm_apply (M.edgeRev x)
  have hne_d : d₁ ≠ d₂ := fun h ↦ by
    have h' : M.rot d₁ = M.rot d₂ := congrArg M.rot h
    rw [hd₁, hd₂] at h'
    exact M.edgeRev_ne x h'.symm
  have hτ_ne : τ d₁ ≠ τ d₂ := τ.injective.ne hne_d
  rcases eulerTour_directedMedialGraph_mem_or_edgeRev hτ d₁ with h1 | h1 <;>
    rcases eulerTour_directedMedialGraph_mem_or_edgeRev hτ d₂ with h2 | h2
  · left
    intro d hd
    rw [M.edgeOf_eq_edgeOf_iff] at hd
    rcases hd with hd | hd
    · have hdd₁ : d = d₁ := M.rot.injective (hd.trans hd₁.symm)
      rw [hdd₁, h1]
    · have hdd₂ : d = d₂ := M.rot.injective (hd.trans hd₂.symm)
      rw [hdd₂, h2]
  · exfalso
    apply hτ_ne
    rw [h1, h2, hd₁, hd₂, M.edgeRev_apply_apply]
  · exfalso
    apply hτ_ne
    rw [h1, h2, hd₁, hd₂]
  · right
    intro d hd
    rw [M.edgeOf_eq_edgeOf_iff] at hd
    rcases hd with hd | hd
    · have hdd₁ : d = d₁ := M.rot.injective (hd.trans hd₁.symm)
      rw [hdd₁, h1]
    · have hdd₂ : d = d₂ := M.rot.injective (hd.trans hd₂.symm)
      rw [hdd₂, h2]

/-- Bouchet's bijection between spanning quasi-trees of a combinatorial map `M` and Euler tours
of its directed medial graph `directedMedialGraph M`. -/
noncomputable def spanningQuasiTreeEquivEulerTour (M : PaperLib.RibbonGraph.{u}) :
    {T : Finset M.Edge // IsSpanningQuasiTree M T} ≃
      {τ : Equiv.Perm M.D // IsEulerTourDigraph (directedMedialGraph M) τ} := by
  classical
  refine
    { toFun := fun T ↦
        ⟨edgeRevRestrict M T.1 * M.rot,
          (isSpanningQuasiTree_iff_isCyclicPerm M T.1).mp T.2,
          fun d ↦ edgeOf_edgeRevRestrict M T.1 (M.rot d)⟩
      invFun := fun τ ↦
        ⟨Finset.univ.filter (fun e : M.Edge ↦
            ∀ d : M.D, M.edgeOf (M.rot d) = e → τ.1 d = M.edgeRev (M.rot d)),
          ?_⟩
      left_inv := fun T ↦ Subtype.ext ?_
      right_inv := fun τ ↦ Subtype.ext ?_ }
  · have hperm : edgeRevRestrict M (Finset.univ.filter (fun e : M.Edge ↦
        ∀ d : M.D, M.edgeOf (M.rot d) = e → τ.1 d = M.edgeRev (M.rot d))) * M.rot = τ.1 := by
      ext d
      simp only [Equiv.Perm.mul_apply, edgeRevRestrict_apply, Finset.mem_filter, Finset.mem_univ,
        true_and]
      split_ifs with hmem
      · exact (hmem d rfl).symm
      · rcases eulerTour_directedMedialGraph_preimage_dichotomy τ.2 (M.edgeOf (M.rot d)) with
          hrot | hrev
        · exact (hrot d rfl).symm
        · exact absurd hrev hmem
    rw [isSpanningQuasiTree_iff_isCyclicPerm, hperm]
    exact τ.2.1
  · ext e
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    obtain ⟨x, rfl⟩ := M.edgeOf_surjective e
    let d := M.rot⁻¹ x
    have hd : M.edgeOf (M.rot d) = M.edgeOf x := by simp [d]
    constructor
    · intro h
      have h1 := h d hd
      simp only [Equiv.Perm.mul_apply, edgeRevRestrict_apply, hd] at h1
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot] at h1
      exact M.edgeRev_ne (M.rot d) h1.symm
    · intro he d' hd'
      simp only [Equiv.Perm.mul_apply, edgeRevRestrict_apply, hd', he, ↓reduceIte]
  · ext d
    simp only [Equiv.Perm.mul_apply, edgeRevRestrict_apply, Finset.mem_filter, Finset.mem_univ,
      true_and]
    split_ifs with hmem
    · exact (hmem d rfl).symm
    · rcases eulerTour_directedMedialGraph_preimage_dichotomy τ.2 (M.edgeOf (M.rot d)) with
        hrot | hrev
      · exact (hrot d rfl).symm
      · exact absurd hrev hmem

/-! ### 4. 2-in-2-out BEST Bijection and `|K_Δ(\bG)| = spanningQuasiTreeCount \bG` -/

private noncomputable def twoElementOrderEquiv {α : Type*} (s : Finset α) (hs : s.card = 2)
    (last : s) : Fin 2 ≃ s := by
  classical
  have h1 : (s.erase last.1).card = 1 := by
    rw [Finset.card_erase_of_mem last.2, hs]
  have hex : ∃ a : α, s.erase last.1 = {a} := Finset.card_eq_one.mp h1
  let first : s :=
    ⟨Classical.choose hex, by
      have hspec : s.erase last.1 = {Classical.choose hex} := Classical.choose_spec hex
      have hmem : Classical.choose hex ∈ ({Classical.choose hex} : Finset α) :=
        Finset.mem_singleton_self _
      rw [← hspec] at hmem
      exact Finset.erase_subset last.1 s hmem⟩
  have hfirst_eq : s.erase last.1 = {first.1} := Classical.choose_spec hex
  have hne : first ≠ last := fun h ↦ by
    have hmem : first.1 ∈ s.erase last.1 := by rw [hfirst_eq]; exact Finset.mem_singleton_self _
    exact (Finset.mem_erase.mp hmem).1 (congrArg Subtype.val h)
  have hcover : ∀ x : s, x = first ∨ x = last := fun x ↦ by
    by_cases hx : x = last
    · exact Or.inr hx
    · have hmem : x.1 ∈ s.erase last.1 :=
        Finset.mem_erase.mpr ⟨fun h ↦ hx (Subtype.ext h), x.2⟩
      rw [hfirst_eq, Finset.mem_singleton] at hmem
      exact Or.inl (Subtype.ext hmem)
  exact
    { toFun := fun i ↦ if i = 0 then first else last
      invFun := fun x ↦ if x = first then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
      right_inv := fun x ↦ by
        rcases hcover x with rfl | rfl
        · simp
        · simp [hne.symm] }

private theorem twoElementOrderEquiv_one {α : Type*} (s : Finset α) (hs : s.card = 2)
    (last : s) : twoElementOrderEquiv s hs last ⟨1, by decide⟩ = last := by
  classical
  dsimp only [twoElementOrderEquiv]
  simp

private theorem twoElementOrderEquiv_eq_of_one_eq {α : Type*} {s : Finset α} (hs : s.card = 2)
    {last : s} (π : Fin 2 ≃ s) (h1 : π ⟨1, by decide⟩ = last) :
    π = twoElementOrderEquiv s hs last := by
  classical
  apply Equiv.ext
  intro i
  fin_cases i
  · have hne0 : π 0 ≠ last := h1 ▸ π.injective.ne (by decide)
    have h0_mem : (π 0).1 ∈ s.erase last.1 :=
      Finset.mem_erase.mpr ⟨fun h ↦ hne0 (Subtype.ext h), (π 0).2⟩
    have hne_last : twoElementOrderEquiv s hs last 0 ≠ last := by
      rw [← twoElementOrderEquiv_one s hs last]
      exact (twoElementOrderEquiv s hs last).injective.ne (by decide)
    have h1_mem : (twoElementOrderEquiv s hs last 0).1 ∈ s.erase last.1 :=
      Finset.mem_erase.mpr ⟨fun h ↦ hne_last (Subtype.ext h), (twoElementOrderEquiv s hs last 0).2⟩
    have hc : (s.erase last.1).card ≤ 1 := by rw [Finset.card_erase_of_mem last.2, hs]
    exact Subtype.ext (Finset.card_le_one.mp hc _ h0_mem _ h1_mem)
  · exact h1.trans (twoElementOrderEquiv_one s hs last).symm

/-- Explicit 2-in-2-out BEST bijection: for any finite directed multigraph `G` with `indeg = 2`
and `outdeg = 2` at every vertex and any root `q : V`, the Euler tours of `G` are in explicit
bijection with the `q`-rooted spanning in-arborescences of `G`. -/
noncomputable def eulerTourEquivInArborescenceOfTwoRegular {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (h2 : ∀ v : V, G.indeg v = 2 ∧ G.outdeg v = 2)
    (q : V) :
    {τ : Equiv.Perm E // IsEulerTourDigraph G τ} ≃
      {T : Finset E // G.IsInArborescence q T} := by
  classical
  have hbal : G.IsBalanced := fun v ↦ (h2 v).1.trans (h2 v).2.symm
  have hpos : ∀ v : V, 0 < G.outdeg v := fun v ↦ by rw [(h2 v).2]; decide
  have hq : (G.outEdges q).card = 2 := by rw [← G.outdeg_def, (h2 q).2]
  have hex : ∃ e : E, e ∈ G.outEdges q := Finset.card_pos.mp (by omega)
  let e₀ : E := Classical.choose hex
  have he₀ : e₀ ∈ G.outEdges q := Classical.choose_spec hex
  have hE : Nonempty E := ⟨e₀⟩
  let step1 : {τ : Equiv.Perm E // IsEulerTourDigraph G τ} ≃
      {t : G.RootedEulerianTour // t.start = e₀} :=
    { toFun := fun τ ↦
        ⟨⟨e₀, τ.1, (isEulerTourDigraph_iff_isEulerianCycle G τ.1).mp τ.2⟩, rfl⟩
      invFun := fun t ↦
        ⟨t.1.perm, (isEulerTourDigraph_iff_isEulerianCycle G t.1.perm).mpr t.1.isEulerianCycle⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨s, p, hp⟩, hs⟩
        dsimp only at hs
        subst hs
        rfl }
  let step2 : {t : G.RootedEulerianTour // t.start = e₀} ≃
      {π : G.ExitOrdering // G.IsInArborescence q (G.lastExits hpos π q) ∧
        π q ⟨0, hpos q⟩ = ⟨e₀, he₀⟩} :=
    { toFun := fun ⟨t, ht⟩ ↦
        ⟨DirectedMultigraph.exitOrderingOfTour t, by
          have hsrc : G.src t.start = q := ht ▸ (G.mem_outEdges q e₀).mp he₀
          have harb := DirectedMultigraph.isInArborescence_lastExits_exitOrderingOfTour hpos t
          rw [hsrc] at harb
          refine ⟨harb, Subtype.ext ?_⟩
          have : Nonempty V := ⟨q⟩
          have hinv := congrArg DirectedMultigraph.RootedEulerianTour.start
            (DirectedMultigraph.bestTourEquivLastExitArborescence_left_inv hbal hpos t)
          have hrfl : (DirectedMultigraph.tourOfLastExitArborescence hbal hpos
              ⟨(G.src t.start, DirectedMultigraph.exitOrderingOfTour t),
                DirectedMultigraph.isInArborescence_lastExits_exitOrderingOfTour hpos t⟩).start =
              (DirectedMultigraph.exitOrderingOfTour t (G.src t.start)
                ⟨0, hpos (G.src t.start)⟩).1 := rfl
          have hcongr : ∀ {u₁ u₂ : V} (h : u₁ = u₂) (i₁ : Fin (G.outdeg u₁))
              (i₂ : Fin (G.outdeg u₂)), i₁.1 = i₂.1 →
              (DirectedMultigraph.exitOrderingOfTour t u₁ i₁).1 =
                (DirectedMultigraph.exitOrderingOfTour t u₂ i₂).1 := by
            rintro u₁ _ rfl ⟨a, _⟩ ⟨b, _⟩ hab; dsimp only at hab; subst hab; rfl
          calc (DirectedMultigraph.exitOrderingOfTour t q ⟨0, hpos q⟩).1
              = (DirectedMultigraph.exitOrderingOfTour t (G.src t.start)
                  ⟨0, hpos (G.src t.start)⟩).1 :=
                (hcongr hsrc ⟨0, hpos (G.src t.start)⟩ ⟨0, hpos q⟩ rfl).symm
            _ = t.start := hrfl.symm.trans hinv
            _ = e₀ := ht⟩
      invFun := fun ⟨π, harb, hpi0⟩ ↦
        have : Nonempty V := ⟨q⟩
        ⟨DirectedMultigraph.tourOfLastExitArborescence hbal hpos ⟨(q, π), harb⟩, by
          change (π q ⟨0, hpos q⟩).1 = e₀
          exact congrArg Subtype.val hpi0⟩
      left_inv := fun ⟨t, ht⟩ ↦ Subtype.ext <| by
        have hsrc : G.src t.start = q := ht ▸ (G.mem_outEdges q e₀).mp he₀
        have : Nonempty V := ⟨q⟩
        have harg : (⟨(q, DirectedMultigraph.exitOrderingOfTour t),
            hsrc ▸ DirectedMultigraph.isInArborescence_lastExits_exitOrderingOfTour hpos t⟩ :
            {p : V × G.ExitOrdering // G.IsInArborescence p.1 (G.lastExits hpos p.2 p.1)}) =
            ⟨(G.src t.start, DirectedMultigraph.exitOrderingOfTour t),
              DirectedMultigraph.isInArborescence_lastExits_exitOrderingOfTour hpos t⟩ :=
          Subtype.ext (Prod.ext hsrc.symm rfl)
        change DirectedMultigraph.tourOfLastExitArborescence hbal hpos
          ⟨(q, DirectedMultigraph.exitOrderingOfTour t), _⟩ = t
        rw [harg]
        exact DirectedMultigraph.bestTourEquivLastExitArborescence_left_inv hbal hpos t
      right_inv := fun ⟨π, harb, hpi0⟩ ↦ Subtype.ext <| by
        have : Nonempty V := ⟨q⟩
        have hr := DirectedMultigraph.bestTourEquivLastExitArborescence_right_inv hbal hpos
          ⟨(q, π), harb⟩
        exact congrArg (fun x ↦ x.1.2) hr }
  let eqDeg (v : V) : Fin (G.outdeg v) ≃ Fin 2 := Fin.castOrderIso (h2 v).2 |>.toEquiv
  let qLast : G.outEdges q :=
    ⟨(twoElementOrderEquiv (G.outEdges q) hq ⟨e₀, he₀⟩ ⟨0, by decide⟩).1,
      (twoElementOrderEquiv (G.outEdges q) hq ⟨e₀, he₀⟩ ⟨0, by decide⟩).2⟩
  have hqLast_0 : twoElementOrderEquiv (G.outEdges q) hq qLast ⟨0, by decide⟩ = ⟨e₀, he₀⟩ := by
    have hneq : qLast ≠ ⟨e₀, he₀⟩ := by
      change twoElementOrderEquiv (G.outEdges q) hq ⟨e₀, he₀⟩ 0 ≠ ⟨e₀, he₀⟩
      rw [← twoElementOrderEquiv_one (G.outEdges q) hq ⟨e₀, he₀⟩]
      exact (twoElementOrderEquiv (G.outEdges q) hq ⟨e₀, he₀⟩).injective.ne (by decide)
    have h0_mem : (twoElementOrderEquiv (G.outEdges q) hq qLast 0).1 ∈
        (G.outEdges q).erase qLast.1 := by
      have hne : twoElementOrderEquiv (G.outEdges q) hq qLast 0 ≠ qLast := by
        rw [← twoElementOrderEquiv_one (G.outEdges q) hq qLast]
        exact (twoElementOrderEquiv (G.outEdges q) hq qLast).injective.ne (by decide)
      exact Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h),
        (twoElementOrderEquiv (G.outEdges q) hq qLast 0).2⟩
    have he₀_mem : e₀ ∈ (G.outEdges q).erase qLast.1 :=
      Finset.mem_erase.mpr ⟨fun h ↦ hneq (Subtype.ext h.symm), he₀⟩
    have hc : ((G.outEdges q).erase qLast.1).card ≤ 1 := by
      rw [Finset.card_erase_of_mem qLast.2, hq]
    exact Subtype.ext (Finset.card_le_one.mp hc _ h0_mem _ he₀_mem)
  let arbChoice (T : {T : Finset E // G.IsInArborescence q T}) (v : V) : G.outEdges v :=
    if hv : v = q then hv ▸ qLast
    else ⟨Classical.choose (T.2.2.1 v hv).exists,
      (G.mem_outEdges v _).mpr (Classical.choose_spec (T.2.2.1 v hv).exists).2⟩
  have harbChoice_eq : ∀ (T : {T : Finset E // G.IsInArborescence q T}),
      arbChoice T q = qLast := fun T ↦ dite_eq_left rfl
  have harbChoice_ne : ∀ (T : {T : Finset E // G.IsInArborescence q T}) {v : V} (hv : v ≠ q),
      (arbChoice T v).1 = Classical.choose (T.2.2.1 v hv).exists := fun T v hv ↦ by
    dsimp only [arbChoice]
    rw [dite_eq_right hv]
  let exitOfArb (T : {T : Finset E // G.IsInArborescence q T}) : G.ExitOrdering := fun v ↦
    (eqDeg v).trans
      (twoElementOrderEquiv (G.outEdges v) (by rw [← G.outdeg_def, (h2 v).2]) (arbChoice T v))
  have hlast_exitOfArb : ∀ T : {T : Finset E // G.IsInArborescence q T},
      G.lastExits hpos (exitOfArb T) q = T.1 := by
    intro T
    ext e
    rw [G.mem_lastExits]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [G.lastExit_def]
      have hidx : eqDeg v ⟨G.outdeg v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩ =
          ⟨1, by decide⟩ := by
        ext
        change G.outdeg v - 1 = 1
        rw [(h2 v).2]
      have hval : (exitOfArb T v ⟨G.outdeg v - 1, Nat.sub_lt (hpos v) Nat.one_pos⟩) =
          arbChoice T v := by
        dsimp only [exitOfArb, Equiv.trans_apply]
        rw [hidx]
        exact twoElementOrderEquiv_one _ _ _
      rw [hval, harbChoice_ne T hv]
      exact (Classical.choose_spec (T.2.2.1 v hv).exists).1
    · intro he
      have hv : G.src e ≠ q := T.2.1 e he
      refine ⟨G.src e, hv, ?_⟩
      rw [G.lastExit_def]
      have hidx : eqDeg (G.src e)
          ⟨G.outdeg (G.src e) - 1, Nat.sub_lt (hpos (G.src e)) Nat.one_pos⟩ =
          ⟨1, by decide⟩ := by
        ext
        change G.outdeg (G.src e) - 1 = 1
        rw [(h2 (G.src e)).2]
      have hval : (exitOfArb T (G.src e)
          ⟨G.outdeg (G.src e) - 1, Nat.sub_lt (hpos (G.src e)) Nat.one_pos⟩) =
          arbChoice T (G.src e) := by
        dsimp only [exitOfArb, Equiv.trans_apply]
        rw [hidx]
        exact twoElementOrderEquiv_one _ _ _
      rw [hval, harbChoice_ne T hv]
      exact (T.2.2.1 (G.src e) hv).unique
        ⟨(Classical.choose_spec (T.2.2.1 (G.src e) hv).exists).1,
          (Classical.choose_spec (T.2.2.1 (G.src e) hv).exists).2⟩
        ⟨he, rfl⟩
  let step3 :
      {π : G.ExitOrdering // G.IsInArborescence q (G.lastExits hpos π q) ∧
        π q ⟨0, hpos q⟩ = ⟨e₀, he₀⟩} ≃
      {T : Finset E // G.IsInArborescence q T} :=
    { toFun := fun π ↦ ⟨G.lastExits hpos π.1 q, π.2.1⟩
      invFun := fun T ↦
        ⟨exitOfArb T, by
          refine ⟨by rw [hlast_exitOfArb T]; exact T.2, ?_⟩
          dsimp only [exitOfArb, Equiv.trans_apply]
          have h0 : eqDeg q ⟨0, hpos q⟩ = 0 := by ext; rfl
          rw [h0, harbChoice_eq T]
          exact hqLast_0⟩
      left_inv := fun ⟨π, harb, hpi0⟩ ↦ Subtype.ext <| funext fun u ↦ by
        let T : {T : Finset E // G.IsInArborescence q T} := ⟨G.lastExits hpos π q, harb⟩
        have hlast_u :
            (π u ⟨G.outdeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩) = arbChoice T u := by
          by_cases hu : u = q
          · subst hu
            rw [harbChoice_eq T]
            let σ : Fin 2 ≃ G.outEdges u := (eqDeg u).symm.trans (π u)
            have h0_eq : (eqDeg u).symm 0 = ⟨0, hpos u⟩ := by ext; rfl
            have hσ0 : σ 0 = ⟨e₀, he₀⟩ := by
              dsimp only [σ, Equiv.trans_apply]
              rw [h0_eq]
              exact hpi0
            have hσ1_ne : σ 1 ≠ ⟨e₀, he₀⟩ := hσ0 ▸ σ.injective.ne (by decide)
            have hσ1_mem : (σ 1).1 ∈ (G.outEdges u).erase e₀ :=
              Finset.mem_erase.mpr ⟨fun h ↦ hσ1_ne (Subtype.ext h), (σ 1).2⟩
            have hqLast_ne : qLast ≠ ⟨e₀, he₀⟩ := by
              change twoElementOrderEquiv (G.outEdges u) hq ⟨e₀, he₀⟩ 0 ≠ ⟨e₀, he₀⟩
              rw [← twoElementOrderEquiv_one (G.outEdges u) hq ⟨e₀, he₀⟩]
              exact (twoElementOrderEquiv (G.outEdges u) hq ⟨e₀, he₀⟩).injective.ne (by decide)
            have hqLast_mem : qLast.1 ∈ (G.outEdges u).erase e₀ :=
              Finset.mem_erase.mpr ⟨fun h ↦ hqLast_ne (Subtype.ext h), qLast.2⟩
            have hc : ((G.outEdges u).erase e₀).card ≤ 1 := by
              rw [Finset.card_erase_of_mem he₀, hq]
            have hσ1_eq : σ 1 = qLast :=
              Subtype.ext (Finset.card_le_one.mp hc _ hσ1_mem _ hqLast_mem)
            have hidx : (eqDeg u).symm ⟨1, by decide⟩ =
                ⟨G.outdeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩ := by
              ext; change 1 = G.outdeg u - 1; rw [(h2 u).2]
            rw [← hidx]
            exact hσ1_eq
          · apply Subtype.ext
            rw [harbChoice_ne T hu]
            have hmem : G.lastExit π u (hpos u) ∈ T.1 :=
              (G.mem_lastExits hpos π q _).mpr ⟨u, hu, rfl⟩
            exact (T.2.2.1 u hu).unique ⟨hmem, G.src_lastExit π u (hpos u)⟩
              ⟨(Classical.choose_spec (T.2.2.1 u hu).exists).1,
                (Classical.choose_spec (T.2.2.1 u hu).exists).2⟩
        have hperm_eq : (eqDeg u).symm.trans (π u) =
            twoElementOrderEquiv (G.outEdges u) (by rw [← G.outdeg_def, (h2 u).2])
              (arbChoice T u) := by
          refine twoElementOrderEquiv_eq_of_one_eq _ _ ?_
          have hidx : (eqDeg u).symm ⟨1, by decide⟩ =
              ⟨G.outdeg u - 1, Nat.sub_lt (hpos u) Nat.one_pos⟩ := by
            ext; change 1 = G.outdeg u - 1; rw [(h2 u).2]
          dsimp only [Equiv.trans_apply]
          rw [hidx]
          exact hlast_u
        have hcomp : π u = (eqDeg u).trans ((eqDeg u).symm.trans (π u)) := by
          ext i; simp
        change exitOfArb T u = π u
        dsimp only [exitOfArb]
        rw [← hperm_eq, ← hcomp]
      right_inv := fun T ↦ Subtype.ext (hlast_exitOfArb T) }
  exact step1.trans (step2.trans step3)

/-- For any finite 2-in-2-out directed multigraph `G` and root `q`, the cardinality of Euler tours
equals the number of `q`-rooted spanning in-arborescences. -/
theorem natCard_eulerTour_eq_card_inArborescence_of_twoRegular {V E : Type*}
    [Finite V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (h2 : ∀ v : V, G.indeg v = 2 ∧ G.outdeg v = 2)
    (q : V) :
    Nat.card {τ : Equiv.Perm E // IsEulerTourDigraph G τ} =
      (@Finset.filter _ (G.IsInArborescence q) (Classical.decPred _) Finset.univ).card := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hbal : G.IsBalanced := fun v ↦ (h2 v).1.trans (h2 v).2.symm
  have hpos : ∀ v : V, 0 < G.outdeg v := fun v ↦ by rw [(h2 v).2]; decide
  have hq : (G.outEdges q).card = 2 := by rw [← G.outdeg_def, (h2 q).2]
  obtain ⟨e₀, _⟩ := Finset.card_pos.mp (by omega : 0 < (G.outEdges q).card)
  have hE : Nonempty E := ⟨e₀⟩
  rw [Nat.card_eq_fintype_card]
  have heq : Fintype.card {τ : Equiv.Perm E // IsEulerTourDigraph G τ} =
      Fintype.card {τ : Equiv.Perm E // G.IsEulerianCycle τ} :=
    Fintype.card_congr
      (Equiv.subtypeEquivRight fun τ ↦ isEulerTourDigraph_iff_isEulerianCycle G τ)
  rw [heq, G.card_eulerianCycle hbal hpos q]
  have hprod : ∏ u : V, (G.outdeg u - 1).factorial = 1 :=
    Finset.prod_eq_one fun u _ ↦ by rw [(h2 u).2]; rfl
  rw [hprod, mul_one]

/-- On any connected combinatorial map `M`, the order of `laplacianCriticalGroup M` equals
`spanningQuasiTreeCount M`. -/
theorem natCard_laplacianCriticalGroup_eq_spanningQuasiTreeCount
    {M : PaperLib.RibbonGraph.{u}} (hM : IsConnectedMap M) :
    Nat.card (laplacianCriticalGroup M) = spanningQuasiTreeCount M := by
  classical
  by_cases hE : IsEmpty M.Edge
  · have hD : IsEmpty M.D := ⟨fun d ↦ hE.false (M.edgeOf d)⟩
    have hK1 : Nat.card (laplacianCriticalGroup M) = 1 := by
      have : Subsingleton (laplacianCriticalGroup M) := by
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨⟨va, _⟩, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨⟨vb, _⟩, rfl⟩ := QuotientAddGroup.mk_surjective b
        have hveq : va = vb := funext fun e ↦ hE.elim e
        subst hveq
        rfl
      exact Nat.card_unique
    have hQ1 : spanningQuasiTreeCount M = 1 := by
      rw [spanningQuasiTreeCount_def]
      have huniq : spanningQuasiTreeFinset M = {∅} := by
        ext T
        rw [mem_spanningQuasiTreeFinset_iff, Finset.mem_singleton,
          isSpanningQuasiTree_iff_isCyclicPerm]
        have hT : T = ∅ := Finset.eq_empty_of_isEmpty T
        rw [hT]
        exact ⟨fun _ ↦ rfl, fun _ ↦ isCyclicPerm_of_isEmpty _⟩
      rw [huniq, Finset.card_singleton]
    rw [hK1, hQ1]
  · rw [not_isEmpty_iff] at hE
    obtain ⟨q⟩ := hE
    have hdet := natCard_laplacianCriticalGroup_eq_det hM q
    rw [det_reduced_directedMedialGraph_laplacian] at hdet
    have hK_eq : Nat.card (laplacianCriticalGroup M) =
        (@Finset.filter _ ((directedMedialGraph M).IsInArborescence q)
          (Classical.decPred _) Finset.univ).card := by
      exact_mod_cast hdet
    have hbest := natCard_eulerTour_eq_card_inArborescence_of_twoRegular (directedMedialGraph M)
      (fun e ↦ ⟨indeg_directedMedialGraph M e, outdeg_directedMedialGraph M e⟩) q
    have hbou := Nat.card_congr (spanningQuasiTreeEquivEulerTour M)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hbou
    have hsqt : (@Finset.filter _ (IsSpanningQuasiTree M) (Classical.decPred _) Finset.univ).card =
        spanningQuasiTreeCount M := by
      rw [spanningQuasiTreeCount_def]
      refine congrArg Finset.card ?_
      ext T
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), mem_spanningQuasiTreeFinset_iff]
    rw [hK_eq, ← hbest, ← hbou, ← hsqt]

end Papers.arxiv_2308_13342
