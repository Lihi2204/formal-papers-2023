module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.ConvexDrawingGraph
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCycle
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarFaces
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarOuterCycle
public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.Data.Fintype.Card

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarLensGluing
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarity
import PaperLib.Topology.JordanCurve.ArcCrossing
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

/-!
# Maximal Planar Triangulations and Convex Face Topology (Section 2)

Given any finite topologically planar simple graph `G` on `|V| ≥ 5` vertices, this module
constructs a maximal planar supergraph `M ≥ G` together with a strictly convex straight-line
drawing `D : SimpleGraph.ConvexDrawing M` in which every bounded face `F ∈ D.faces` and the outer
face `D.outer` are triangles (`length = 3`).

## Main definitions

* `Papers.arxiv_2307_07222.PlanarTriangulation`: a maximal planar supergraph `M ≥ G` on
  `5 ≤ Fintype.card V` equipped with `M.IsVertexConnected 3`, a `ConvexDrawing M`, and proofs that
  all bounded faces and the outer cycle have length `3`.
* `Papers.arxiv_2307_07222.PlanarTriangulation.Face`: the finite type of all faces of `M`
  (bounded faces plus the outer face `none`).
* `Papers.arxiv_2307_07222.PlanarTriangulation.faceRegion`: the open connected region in `ℂ`
  associated to each face (`polyOpen` for bounded faces and `jordanOutside` for the outer face).

## Main results

* `Papers.arxiv_2307_07222.exists_planarTriangulation`: every finite topologically planar graph
  on at least `5` vertices embeds as a spanning subgraph of a `PlanarTriangulation`.
* `Papers.arxiv_2307_07222.PlanarTriangulation.faceEquivComponents`: exact bijection between
  `Tri.Face` and the connected components of `(planarDrawingSet Tri.M Tri.D.ν _)ᶜ`.
* `Papers.arxiv_2307_07222.PlanarTriangulation.euler_card_face`: Euler's face-count identity
  `Fintype.card V + Fintype.card Tri.Face = Tri.M.edgeSet.ncard + 2`.
* `Papers.arxiv_2307_07222.PlanarTriangulation.edge_incident_two_faces`: every edge of `Tri.M`
  is incident to exactly two distinct faces, matching `PlanarFaces.cycle_edge_faces`.

## References

* Carsten Thomassen, *"Planarity and duality of finite and infinite graphs"*,
  Journal of Combinatorial Theory, Series B **29**(2) (1980), 244--271.
* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open Complex Function Set SimpleGraph TauCeti ChenYuPlanar
open scoped unitInterval

section ConvexPolygonJordan

variable {V : Type*}

/-- Every `IsCycleList` in `G` is a `ChenYuPlanar.IsSimpleCycle`. -/
lemma isSimpleCycle_of_isCycleList {G : SimpleGraph V} {L : List V} (hL : G.IsCycleList L) :
    IsSimpleCycle G L :=
  ⟨hL.2.1, hL.1, fun i hi ↦ hL.2.2 ⟨i, hi⟩⟩

/-- Every point of `polyClosed ν L` lies inside any convex set containing all vertices of `L`. -/
private lemma polyClosed_subset_of_convex {ν : V → ℂ} {L : List V} (hL : IsStrictConvexPoly ν L)
    {S : Set ℂ} (hSconv : Convex ℝ S) (hSverts : ∀ v ∈ L, ν v ∈ S) :
    polyClosed ν L ⊆ S := by
  intro p hp
  have hlen := hL.1
  let v0 : ℂ := ν (L[0]'(by omega))
  by_cases hp0 : p = v0
  · rw [hp0]; exact hSverts _ (List.getElem_mem _)
  · let v1 : ℂ := ν (L[1]'(by omega))
    let vlast : ℂ := ν (L[L.length - 1]'(by omega))
    have hs1 : 0 ≤ cross2D (v1 - v0) (p - v0) := by
      have hcr := hp ⟨0, by omega⟩
      have hmod01 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hL1 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[1]'(by omega) := by
        simp only [hmod01]
      rw [hL1] at hcr; exact hcr
    have hslast : cross2D (vlast - v0) (p - v0) ≤ 0 := by
      have hcr := hp ⟨L.length - 1, by omega⟩
      have hmod : (L.length - 1 + 1) % L.length = 0 := by
        rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
      have hL0 : L[(L.length - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
          L[0]'(by omega) := by congr 1
      rw [hL0] at hcr
      have hrew : cross2D (v0 - vlast) (p - vlast) = -cross2D (vlast - v0) (p - v0) := by
        have h1 : p - vlast = (p - v0) + (v0 - vlast) := by abel
        rw [h1, cross2D_add_right, cross2D_self, add_zero,
          show v0 - vlast = -(vlast - v0) by abel, cross2D_neg_left]
      linarith
    have hex_k : ∃ (k : ℕ) (hk : k + 1 < L.length), 1 ≤ k ∧
        0 ≤ cross2D (ν (L[k]'(by omega)) - v0) (p - v0) ∧
        cross2D (ν (L[k + 1]'hk) - v0) (p - v0) ≤ 0 := by
      classical
      let A : Finset ℕ := (Finset.Icc 1 (L.length - 2)).filter fun k ↦
        ∃ hk : k < L.length, 0 ≤ cross2D (ν (L[k]'hk) - v0) (p - v0)
      have h1A : 1 ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨le_rfl, by omega⟩, by omega, hs1⟩
      let k := A.max' ⟨1, h1A⟩
      have hkA : k ∈ A := Finset.max'_mem A ⟨1, h1A⟩
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hkA
      refine ⟨k, by omega, hkA.1.1, hkA.2.choose_spec, ?_⟩
      by_cases hlast : k = L.length - 2
      · have heq : L[k + 1]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
        rwa [heq]
      · by_contra hgt
        push Not at hgt
        have hk1A : k + 1 ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, by omega, hgt.le⟩
        have := Finset.le_max' A (k + 1) hk1A
        omega
    rcases hex_k with ⟨k, hk2, hk1, hck, hck1⟩
    let vk : ℂ := ν (L[k]'(by omega))
    let vk1 : ℂ := ν (L[k + 1]'hk2)
    have hpos_det : 0 < cross2D (vk - v0) (vk1 - v0) := by
      have hcr := hL.2.2 ⟨k, by omega⟩ ⟨0, by omega⟩
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by change (0 : ℕ) ≠ (k + 1) % L.length; rw [Nat.mod_eq_of_lt hk2]; omega)
      have hL1 : L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[k + 1]'hk2 := by
        congr 1; exact Nat.mod_eq_of_lt hk2
      rw [hL1] at hcr
      have hrew : cross2D (vk1 - vk) (v0 - vk) = cross2D (vk - v0) (vk1 - v0) := by
        simp only [cross2D_def]; simp; ring
      linarith
    have hneg_ck1 : 0 ≤ cross2D (p - v0) (vk1 - v0) := by
      rw [cross2D_skew]; linarith
    obtain ⟨α, β, hα, hβ, hpcomb⟩ :=
      exists_nonneg_comb_of_cross2D_nonneg hpos_det hck hneg_ck1
    have hαβ : α + β ≤ 1 := by
      have hcr := hp ⟨k, by omega⟩
      have hL1 : L[(k + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[k + 1]'hk2 := by
        congr 1; exact Nat.mod_eq_of_lt hk2
      rw [hL1] at hcr
      set a := vk - v0
      set b := vk1 - v0
      have hsub : p - vk = (α - 1) • a + β • b := by
        have : p = v0 + (α • a + β • b) := by rw [← hpcomb]; abel
        rw [this, sub_smul, one_smul]; dsimp only [a]; abel
      have hdiff : vk1 - vk = b - a := by dsimp only [a, b]; abel
      change 0 ≤ cross2D (vk1 - vk) (p - vk) at hcr
      rw [hsub, hdiff] at hcr
      have hcalc : ∀ x y : ℂ, cross2D (y - x) ((α - 1) • x + β • y) =
          (1 - α - β) * cross2D x y := fun x y ↦ by
        rw [cross2D_add_right, cross2D_smul_right, cross2D_smul_right,
          cross2D_sub_left, cross2D_sub_left, cross2D_self, cross2D_self,
          sub_zero, zero_sub, cross2D_skew y x]
        ring
      rw [hcalc a b] at hcr
      have h1ab : 0 ≤ 1 - α - β := nonneg_of_mul_nonneg_left hcr hpos_det
      linarith
    have hv0 : v0 ∈ S := hSverts _ (List.getElem_mem _)
    have hvk : vk ∈ S := hSverts _ (List.getElem_mem _)
    have hvk1 : vk1 ∈ S := hSverts _ (List.getElem_mem _)
    by_cases hab0 : α + β = 0
    · have hα0 : α = 0 := by linarith
      have hβ0 : β = 0 := by linarith
      subst hα0; subst hβ0
      simp only [zero_smul, add_zero, sub_eq_zero] at hpcomb
      rw [hpcomb]; exact hv0
    · have habpos : 0 < α + β := lt_of_le_of_ne (add_nonneg hα hβ) (Ne.symm hab0)
      let q : ℂ := (α / (α + β)) • vk + (β / (α + β)) • vk1
      have hqS : q ∈ S := hSconv hvk hvk1 (div_nonneg hα habpos.le) (div_nonneg hβ habpos.le)
        (by field_simp [habpos.ne'])
      have hp_eq : p = (1 - (α + β)) • v0 + (α + β) • q := by
        have hp' : p = v0 + α • (vk - v0) + β • (vk1 - v0) := by
          have : p - v0 = α • (vk - v0) + β • (vk1 - v0) := hpcomb
          calc p = v0 + (p - v0) := by abel
            _ = v0 + α • (vk - v0) + β • (vk1 - v0) := by rw [this]; abel
        dsimp only [q]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ habpos.ne',
          mul_div_cancel₀ _ habpos.ne', hp']
        module
      rw [hp_eq]
      exact hSconv hv0 hqS (by linarith) habpos.le (by ring)

/-- Every strictly convex polygon `polyClosed ν L` is bounded in `ℂ`. -/
lemma isBounded_polyClosed {ν : V → ℂ} {L : List V} (hL : IsStrictConvexPoly ν L) :
    Bornology.IsBounded (polyClosed ν L) := by
  classical
  let R : ℝ := L.foldr (fun v acc ↦ max ‖ν v‖ acc) 0
  have hle : ∀ v ∈ L, ‖ν v‖ ≤ R := by
    clear hL
    intro v hv
    dsimp only [R]
    induction L with
    | nil => simp at hv
    | cons a tl ih =>
      rcases List.mem_cons.mp hv with rfl | htl
      · exact le_max_left _ _
      · exact le_trans (ih htl) (le_max_right _ _)
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset ?_
  refine polyClosed_subset_of_convex hL (convex_closedBall 0 R) (fun v hv ↦ ?_)
  simpa [Metric.mem_closedBall, dist_zero_right] using hle v hv

/-- The boundary `polyClosed ν L \ polyOpen ν L` equals `cycleCurve ν (segment) L`. -/
lemma cycleCurve_eq_polyClosed_sdiff_polyOpen {G : SimpleGraph V} {ν : V → ℂ}
    {L : List V} (hcyc : G.IsCycleList L) (hpoly : IsStrictConvexPoly ν L) :
    cycleCurve (G := G) ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) L =
      polyClosed ν L \ polyOpen ν L := by
  have hLpos : 0 < L.length := by have := hcyc.1; omega
  have hseg_range : ∀ a b : ℂ, Set.range (_root_.Path.segment a b) = segment ℝ a b := by
    intro a b
    ext z; constructor
    · rintro ⟨t, rfl⟩
      refine ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, ?_⟩
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      have ht1 : t ≤ 1 := by linarith
      refine ⟨⟨t, Set.mem_Icc.mpr ⟨ht, ht1⟩⟩, ?_⟩
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      have hs' : 1 - t = s := by linarith
      simp [hs']
  ext p
  constructor
  · intro hp
    rw [mem_cycleCurve_iff] at hp
    rcases hp with ⟨u, v, huv, ⟨i, hi, heq⟩, hp_seg⟩
    rw [hseg_range] at hp_seg
    have hmem_u : u ∈ L := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact List.getElem_mem hi
      · exact List.getElem_mem (Nat.mod_lt _ hLpos)
    have hmem_v : v ∈ L := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact List.getElem_mem (Nat.mod_lt _ hLpos)
      · exact List.getElem_mem hi
    have hp_cl : p ∈ polyClosed ν L :=
      convex_polyClosed ν L (hpoly.mem_polyClosed_of_mem hmem_u)
        (hpoly.mem_polyClosed_of_mem hmem_v) |> fun h ↦ by
          rcases hp_seg with ⟨a, b, ha, hb, hab, rfl⟩
          exact convex_polyClosed ν L (hpoly.mem_polyClosed_of_mem hmem_u)
            (hpoly.mem_polyClosed_of_mem hmem_v) ha hb hab
    refine ⟨hp_cl, fun hp_op ↦ ?_⟩
    have hpos := (mem_polyOpen_iff.mp hp_op) ⟨i, hi⟩
    have hzero : cross2D (ν (L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν (L[i]'hi))
        (p - ν (L[i]'hi)) = 0 := by
      have hp_seg' : p ∈ segment ℝ (ν (L[i]'hi))
          (ν (L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos))) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hp_seg
        · rwa [segment_symm]
      rcases hp_seg' with ⟨a, b, _, _, hab, rfl⟩
      have hsub : a • ν (L[i]'hi) + b • ν (L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos)) -
          ν (L[i]'hi) = b • (ν (L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν (L[i]'hi)) := by
        have ha : a = 1 - b := by linarith
        rw [ha]; module
      rw [hsub, cross2D_smul_right, cross2D_self, mul_zero]
    linarith
  · rintro ⟨hp_cl, hp_not_op⟩
    rw [mem_polyOpen_iff] at hp_not_op
    push Not at hp_not_op
    obtain ⟨i, hi_le⟩ := hp_not_op
    have hi_ge : 0 ≤ cross2D
        (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν (L[i.val]'i.isLt))
        (p - ν (L[i.val]'i.isLt)) := (mem_polyClosed_iff.mp hp_cl) i
    have hzero : cross2D
        (ν (L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos)) - ν (L[i.val]'i.isLt))
        (p - ν (L[i.val]'i.isLt)) = 0 := le_antisymm hi_le hi_ge
    have hseg := hpoly.mem_segment_of_cross2D_eq_zero hp_cl i hzero
    rw [mem_cycleCurve_iff]
    refine ⟨L[i.val]'i.isLt, L[(i.val + 1) % L.length]'(Nat.mod_lt _ hLpos), hcyc.2.2 i,
      ⟨i.val, i.isLt, rfl⟩, ?_⟩
    rwa [hseg_range]

/-- For a strictly convex cycle `L` in a straight-line planar drawing, `polyOpen`, `polyClosed`,
and `(polyClosed)ᶜ` coincide exactly with `jordanInside`, `filledHull`, and `jordanOutside` of
`cycleCurve`. -/
lemma convexPoly_eq_jordanRegions {G : SimpleGraph V} {ν : V → ℂ}
    (hD : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    {L : List V} (hcyc : G.IsCycleList L) (hpoly : IsStrictConvexPoly ν L) :
    let C := cycleCurve (G := G) ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) L
    polyOpen ν L = jordanInside C ∧
    polyClosed ν L = filledHull C ∧
    (polyClosed ν L)ᶜ = jordanOutside C := by
  intro C
  have hJC : IsJordanCurve C :=
    ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD (isSimpleCycle_of_isCycleList hcyc)
  have hC_eq : C = polyClosed ν L \ polyOpen ν L :=
    cycleCurve_eq_polyClosed_sdiff_polyOpen hcyc hpoly
  have hdisj : Disjoint (polyOpen ν L) C := by
    rw [hC_eq]; exact Set.disjoint_left.mpr fun _ hx h ↦ h.2 hx
  have hfr : frontier (polyOpen ν L) ⊆ C := by
    rw [frontier, hpoly.closure_polyOpen_eq_polyClosed, (isOpen_polyOpen ν L).interior_eq, hC_eq]
  have hconn : IsPreconnected (polyOpen ν L) := (convex_polyOpen ν L).isPreconnected
  have hne : (polyOpen ν L).Nonempty := hpoly.polyOpen_nonempty
  -- Any nonempty open subset of `Cᶜ` with `frontier U ⊆ C` that meets a connected `W ⊆ Cᶜ`
  -- contains `W`
  have hclopen_contains : ∀ W : Set ℂ, IsConnected W → W ⊆ Cᶜ → (polyOpen ν L ∩ W).Nonempty →
      W ⊆ polyOpen ν L := by
    intro W hW hWC hmeet
    have hdisjW : W ⊆ polyOpen ν L ∪ (closure (polyOpen ν L))ᶜ := by
      intro x hx
      by_cases hxop : x ∈ polyOpen ν L
      · exact Or.inl hxop
      · right
        intro hxcl
        have hxfr : x ∈ frontier (polyOpen ν L) := by
          rw [frontier, (isOpen_polyOpen ν L).interior_eq]
          exact ⟨hxcl, hxop⟩
        exact hWC hx (hfr hxfr)
    have hdisj_sets : Disjoint (polyOpen ν L) (closure (polyOpen ν L))ᶜ :=
      Set.disjoint_left.mpr fun _ hx h ↦ h (subset_closure hx)
    exact hW.isPreconnected.subset_left_of_subset_union (isOpen_polyOpen ν L)
      isClosed_closure.isOpen_compl hdisj_sets hdisjW (hmeet.imp fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩)
  have hop_eq : polyOpen ν L = jordanInside C := by
    rcases hJC.subset_jordanInside_or_jordanOutside hconn hdisj with hin | hout
    · refine Subset.antisymm hin ?_
      obtain ⟨z, hz⟩ := hne
      exact hclopen_contains (jordanInside C) hJC.isConnected_jordanInside
        (Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self C)) ⟨z, hz, hin hz⟩
    · exfalso
      obtain ⟨z, hz⟩ := hne
      have hsub := hclopen_contains (jordanOutside C) hJC.isConnected_jordanOutside
        (TauCeti.jordanOutside_subset_compl C) ⟨z, hz, hout hz⟩
      exact hJC.not_isBounded_jordanOutside
        ((isBounded_polyClosed hpoly).subset ((polyOpen_subset_polyClosed ν L).trans' hsub))
  have hcl_eq : polyClosed ν L = filledHull C := by
    rw [← hpoly.closure_polyOpen_eq_polyClosed, hop_eq, hJC.closure_jordanInside]
  have hout_eq : (polyClosed ν L)ᶜ = jordanOutside C := by
    rw [hcl_eq, jordanOutside_def]
  exact ⟨hop_eq, hcl_eq, hout_eq⟩

/-- Every `ConvexDrawing G` yields an `IsOuterCycleDrawing G D.ν _ D.outer`. -/
lemma ConvexDrawing.isOuterCycleDrawing {G : SimpleGraph V} (D : ConvexDrawing G) :
    IsOuterCycleDrawing G D.ν (fun u v _ ↦ _root_.Path.segment (D.ν u) (D.ν v)) D.outer := by
  have ⟨_, hcl, _⟩ := convexPoly_eq_jordanRegions D.planar D.outer_cycle D.outer_convex
  refine ⟨D.planar, isSimpleCycle_of_isCycleList D.outer_cycle, ?_, ?_⟩
  · intro x; rw [← hcl]; exact D.verts_in_outer x
  · rintro u v _ _ ⟨t, rfl⟩
    rw [← hcl]
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    exact convex_polyClosed D.ν D.outer (D.verts_in_outer u) (D.verts_in_outer v)
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

end ConvexPolygonJordan

section MaximalTriangulation

variable {V : Type*}

/-- Every maximal Kuratowski-planar graph on `|V| ≥ 5` vertices is `3`-vertex-connected. -/
private lemma isVertexConnected_three_of_maximal_isKuratowskiPlanar [Finite V]
    {M : SimpleGraph V} (hMK : M.IsKuratowskiPlanar) (hcard : 5 ≤ Nat.card V)
    (hmax : ∀ u v : V, u ≠ v → ¬ M.Adj u v →
      ¬ (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar) :
    M.IsVertexConnected 3 := by
  have h2 : M.IsVertexConnected 2 :=
    isVertexConnected_two_of_maximal_isKuratowskiPlanar hMK (by omega) hmax
  by_contra hnot3
  rw [isVertexConnected_iff] at hnot3
  push Not at hnot3
  have hcard_enat : (3 : ENat) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast (show 4 ≤ Nat.card V by omega)
  obtain ⟨s, hs_lt, hdisc⟩ := hnot3 hcard_enat
  have hs_ge2 : (2 : ENat) ≤ s.encard := by
    by_contra hlt2
    push Not at hlt2
    exact hdisc ((isVertexConnected_iff.mp h2).2 hlt2)
  have hs_eq2 : s.encard = 2 := by
    have hfin : s.Finite := Set.toFinite s
    rw [← hfin.cast_ncard_eq] at hs_lt hs_ge2 ⊢
    have h1 : s.ncard < 3 := by exact_mod_cast hs_lt
    have h2' : 2 ≤ s.ncard := by exact_mod_cast hs_ge2
    exact_mod_cast (show s.ncard = 2 by omega)
  obtain ⟨x, y, hxy_ne, rfl⟩ := Set.encard_eq_two.mp hs_eq2
  obtain ⟨hxy_adj, A, B, hAne, hBne, hdisj, hxA, hyA, hxB, hyB, hcov, hnoedge⟩ :=
    adj_of_two_separator_of_maximal_isKuratowskiPlanar hMK (by omega) hmax hxy_ne hdisc
  have hcover_set : A ∪ B ∪ ({x, y} : Set V) = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases hcov v with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have h1K : (M.induce (A ∪ {x, y})).IsKuratowskiPlanar :=
    hMK.of_isTopologicalMinor (Copy.induce M _).isTopologicalMinor
  have h2K : (M.induce (B ∪ {x, y})).IsKuratowskiPlanar :=
    hMK.of_isTopologicalMinor (Copy.induce M _).isTopologicalMinor
  have h1 : ∃ ν : ↥(A ∪ {x, y}) → ℂ, (M.induce (A ∪ {x, y})).IsPlanarDrawing ν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
    isStraightLinePlanar_iff.mp ((isTopologicallyPlanar_iff_isStraightLinePlanar _).mp
      ((isTopologicallyPlanar_iff_isKuratowskiPlanar _).mpr h1K))
  have h2' : ∃ ν : ↥(B ∪ {x, y}) → ℂ, (M.induce (B ∪ {x, y})).IsPlanarDrawing ν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) :=
    isStraightLinePlanar_iff.mp ((isTopologicallyPlanar_iff_isStraightLinePlanar _).mp
      ((isTopologicallyPlanar_iff_isKuratowskiPlanar _).mpr h2K))
  obtain ⟨a, haA, b, hbB, htop⟩ := exists_isTopologicallyPlanar_sup_edge_of_two_separator
    hxy_adj hAne hBne hdisj hxA hyA hxB hyB hcover_set
    (fun a ha b hb hadj ↦ hnoedge hadj ha hb) h1 h2'
  have hab_ne : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj haA (h ▸ hbB)
  exact hmax a b hab_ne (fun hadj ↦ hnoedge hadj haA hbB)
    ((isTopologicallyPlanar_iff_isKuratowskiPlanar _).mp htop)

/-- Every bounded face of a `ConvexDrawing` of a maximal Kuratowski-planar graph is a triangle. -/
private lemma bounded_face_length_eq_three [Finite V] {M : SimpleGraph V}
    (h3 : M.IsVertexConnected 3)
    (hmax : ∀ u v : V, u ≠ v → ¬ M.Adj u v →
      ¬ (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar)
    (D : ConvexDrawing M) {F : List V} (hF : F ∈ D.faces) : F.length = 3 := by
  have hcyc := D.faces_cycle F hF
  have hlen3 : 3 ≤ F.length := hcyc.1
  by_contra hne3
  have hlen4 : 4 ≤ F.length := by omega
  have hdeg : ∀ v : V, ∃ w : V, M.Adj v w := fun v ↦ exists_adj_of_isVertexConnected_three h3 v
  -- Write `F = z :: w₁ :: (mid ++ [w₂])` via rotation `k = 0`
  have hF_decomp : ∃ (z w₁ w₂ : V) (mid : List V),
      F.rotate 0 = z :: w₁ :: (mid ++ [w₂]) ∧ mid ≠ [] := by
    match F with
    | [] | [_] | [_, _] | [_, _, _] => simp at hlen4
    | z :: w₁ :: c :: rest =>
      have hcr : c :: rest ≠ [] := List.cons_ne_nil _ _
      refine ⟨z, w₁, (c :: rest).getLast hcr, (c :: rest).dropLast, ?_, ?_⟩
      · simp [List.rotate_zero, List.dropLast_append_getLast hcr]
      · intro hnil
        have hlen := congrArg List.length (List.dropLast_append_getLast hcr)
        rw [hnil] at hlen
        simp only [List.length_cons, List.nil_append, List.length_nil] at hlen4 hlen
        omega
  obtain ⟨z, w₁, w₂, mid, hrot, hmid_ne⟩ := hF_decomp
  obtain ⟨v, hv_mid⟩ := List.exists_mem_of_ne_nil mid hmid_ne
  have hopen_sub : openSegment ℝ (D.ν z) (D.ν v) ⊆ polyOpen D.ν F :=
    openSegment_subset_polyOpen_of_mem_mid D hF hrot hv_mid
  have hzv_ne : z ≠ v := by
    have hnd : (z :: w₁ :: (mid ++ [w₂])).Nodup := by
      rw [← hrot, List.rotate_zero]; exact hcyc.2.1
    rw [List.nodup_cons] at hnd
    intro heq
    subst heq
    exact hnd.1 (List.mem_cons_of_mem _ (List.mem_append_left _ hv_mid))
  have hzv_not_adj : ¬ M.Adj z v := by
    intro hadj
    have hdisj := D.edge_openSegment_disjoint_polyOpen hdeg hF hadj
    have hmid_mem : (2⁻¹ : ℝ) • D.ν z + (2⁻¹ : ℝ) • D.ν v ∈ openSegment ℝ (D.ν z) (D.ν v) :=
      ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
    exact Set.disjoint_left.mp hdisj hmid_mem (hopen_sub hmid_mem)
  -- Build straight-line planar drawing of `M' = M ⊔ fromEdgeSet {s(z, v)}`
  let M' := M ⊔ SimpleGraph.fromEdgeSet {s(z, v)}
  have hpart := D.partition hdeg
  have htop : M'.IsTopologicallyPlanar := by
    refine SimpleGraph.IsPlanarDrawing.isTopologicallyPlanar
      (ν := D.ν) (γ := fun u w _ ↦ _root_.Path.segment (D.ν u) (D.ν w))
      (SimpleGraph.isPlanarDrawing_iff.mpr ⟨D.planar.injective_vertex, ?_, ?_, ?_, ?_⟩)
    · intro u w hadj
      exact _root_.Path.segment_injective_of_ne (D.planar.injective_vertex.ne hadj.ne)
    · intro u w _
      ext p
      constructor <;> rintro ⟨t, rfl⟩ <;>
        exact ⟨unitInterval.symm t, by
          simp [_root_.Path.segment_apply, AffineMap.lineMap_apply_module,
            unitInterval.coe_symm_eq]; module⟩
    · intro u w hadj x
      rcases hadj with hM | ⟨hmem, _⟩
      · exact D.planar.vertex_notMem_image_Ioo hM x
      · rw [segment_image_Ioo_eq_openSegment]
        have hpair : openSegment ℝ (D.ν u) (D.ν w) = openSegment ℝ (D.ν z) (D.ν v) := by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact openSegment_symm ℝ _ _
        rw [hpair]
        intro hx
        exact hpart.2.2.1 F hF x (hopen_sub hx)
    · intro u w u' w' h1 h2 hne
      rcases h1 with h1M | ⟨h1e, _⟩ <;> rcases h2 with h2M | ⟨h2e, _⟩
      · exact D.planar.disjoint_image_Ioo h1M h2M hne
      · rw [segment_image_Ioo_eq_openSegment, segment_image_Ioo_eq_openSegment]
        have hpair : openSegment ℝ (D.ν u') (D.ν w') = openSegment ℝ (D.ν z) (D.ν v) := by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h2e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact openSegment_symm ℝ _ _
        rw [hpair]
        exact (D.edge_openSegment_disjoint_polyOpen hdeg hF h1M).mono_right hopen_sub
      · rw [segment_image_Ioo_eq_openSegment, segment_image_Ioo_eq_openSegment]
        have hpair : openSegment ℝ (D.ν u) (D.ν w) = openSegment ℝ (D.ν z) (D.ν v) := by
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h1e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact openSegment_symm ℝ _ _
        rw [hpair]
        exact ((D.edge_openSegment_disjoint_polyOpen hdeg hF h2M).mono_right hopen_sub).symm
      · exfalso
        exact hne ((Set.mem_singleton_iff.mp h1e).trans (Set.mem_singleton_iff.mp h2e).symm)
  exact hmax z v hzv_ne hzv_not_adj ((isTopologicallyPlanar_iff_isKuratowskiPlanar M').mp htop)

/-- An injective arc in `(closedBall 0 1)ᶜ` connecting two distinct points on `sphere 0 1`. -/
private noncomputable def exteriorSphereArc {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ Metric.sphere (0 : ℂ) 1) (hw₂ : w₂ ∈ Metric.sphere (0 : ℂ) 1) (hne : w₁ ≠ w₂) :
    {β : _root_.Path w₁ w₂ // Injective β ∧ β '' Ioo (0 : unitInterval) 1 ⊆
      (Metric.closedBall (0 : ℂ) 1)ᶜ} := by
  have hnorm1 : ‖w₁‖ = 1 := by simpa [Metric.mem_sphere] using hw₁
  have hnorm2 : ‖w₂‖ = 1 := by simpa [Metric.mem_sphere] using hw₂
  let θ₁ : ℝ := w₁.arg
  let θ₂ : ℝ := w₂.arg
  have hθ₁_ne : θ₁ ≠ θ₂ := by
    intro heq
    have h1 := Complex.norm_mul_exp_arg_mul_I w₁
    have h2 := Complex.norm_mul_exp_arg_mul_I w₂
    rw [hnorm1, Complex.ofReal_one, one_mul] at h1
    rw [hnorm2, Complex.ofReal_one, one_mul] at h2
    exact hne (h1.symm.trans (by rw [show w₁.arg = w₂.arg from heq, h2]))
  let Δ : ℝ := cyclicGap θ₁ θ₂
  have hΔ_bounds : 0 < Δ ∧ Δ < 2 * Real.pi :=
    cyclicGap_pos_and_lt_two_pi (Complex.neg_pi_lt_arg w₁) (Complex.arg_le_pi w₁)
      (Complex.neg_pi_lt_arg w₂) (Complex.arg_le_pi w₂) hθ₁_ne
  have hexp1 : Complex.exp ((θ₁ : ℂ) * Complex.I) = w₁ := by
    have h1 := Complex.norm_mul_exp_arg_mul_I w₁
    rwa [hnorm1, Complex.ofReal_one, one_mul] at h1
  have hexp2 : Complex.exp (((θ₁ + Δ : ℝ) : ℂ) * Complex.I) = w₂ := by
    have h2 := Complex.norm_mul_exp_arg_mul_I w₂
    rw [hnorm2, Complex.ofReal_one, one_mul] at h2
    by_cases hθ : θ₁ < θ₂
    · rw [show Δ = θ₂ - θ₁ from cyclicGap_of_lt hθ]
      have : ((θ₁ + (θ₂ - θ₁) : ℝ) : ℂ) * Complex.I = (θ₂ : ℂ) * Complex.I := by push_cast; ring
      simpa [this] using h2
    · rw [show Δ = θ₂ - θ₁ + 2 * Real.pi from cyclicGap_of_le (le_of_not_gt hθ)]
      have : ((θ₁ + (θ₂ - θ₁ + 2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          (θ₂ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact h2
  let f : unitInterval → ℂ := fun t ↦
    ((1 + 4 * (t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) *
      Complex.exp (((θ₁ + (t : ℝ) * Δ : ℝ) : ℂ) * Complex.I)
  have hf_cont : Continuous f := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.add ((continuous_const.mul continuous_subtype_val).mul
          (continuous_const.sub continuous_subtype_val)))
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.add (continuous_subtype_val.mul continuous_const))).mul
          continuous_const)
  let β : _root_.Path w₁ w₂ :=
    { toFun := f
      continuous_toFun := hf_cont
      source' := by simp [f, hexp1]
      target' := by
        change ((1 + 4 * (1 : ℝ) * (1 - 1) : ℝ) : ℂ) *
          Complex.exp (((θ₁ + 1 * Δ : ℝ) : ℂ) * Complex.I) = w₂
        simpa using hexp2 }
  refine ⟨β, ?_, ?_⟩
  · intro s t hst
    have hnorm_pos : ∀ u : unitInterval, 0 < 1 + 4 * (u : ℝ) * (1 - (u : ℝ)) := fun u ↦ by
      have h0 : 0 ≤ (u : ℝ) := u.2.1
      have h1 : (u : ℝ) ≤ 1 := u.2.2
      nlinarith
    have hnorm_eq : ‖f s‖ = ‖f t‖ := congrArg norm hst
    have hnorm_val : ∀ u : unitInterval, ‖f u‖ = 1 + 4 * (u : ℝ) * (1 - (u : ℝ)) := fun u ↦ by
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg (hnorm_pos u).le]
    rw [hnorm_val s, hnorm_val t] at hnorm_eq
    have hexp_eq : Complex.exp (((θ₁ + (s : ℝ) * Δ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((θ₁ + (t : ℝ) * Δ : ℝ) : ℂ) * Complex.I) := by
      have hmul : (((1 + 4 * (s : ℝ) * (1 - (s : ℝ)) : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hnorm_pos s).ne'
      have hst' : f s = f t := hst
      dsimp only [f] at hst'
      rw [← hnorm_eq] at hst'
      exact mul_left_cancel₀ hmul hst'
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨k, hk⟩ := hexp_eq
    have hdiff : ((s : ℝ) - (t : ℝ)) * Δ = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at him
      linarith
    have habs_lt : |((s : ℝ) - (t : ℝ)) * Δ| < 2 * Real.pi := by
      rw [abs_mul, abs_of_pos hΔ_bounds.1]
      have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
      have hst_le : |(s : ℝ) - (t : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    have hk0 : k = 0 := by
      rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs_lt
      have hlt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have hlt1_int : |k| < 1 := by exact_mod_cast hlt1
      have ⟨h1, h2⟩ := abs_lt.mp hlt1_int
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hdiff
    have hs_eq : (s : ℝ) = (t : ℝ) := by
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · linarith [hΔ_bounds.1]
    exact Subtype.ext hs_eq
  · rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    have h0 : 0 < (t : ℝ) := ht0
    have h1 : (t : ℝ) < 1 := ht1
    change 1 < ‖f t‖
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (by nlinarith)]
    nlinarith

/-- The outer cycle of a `ConvexDrawing` of a maximal Kuratowski-planar graph is a triangle. -/
private lemma outer_length_eq_three [Finite V] {M : SimpleGraph V}
    (hmax : ∀ u v : V, u ≠ v → ¬ M.Adj u v →
      ¬ (M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsKuratowskiPlanar)
    (D : ConvexDrawing M) : D.outer.length = 3 := by
  have hcyc := D.outer_cycle
  have hlen3 : 3 ≤ D.outer.length := hcyc.1
  by_contra hne3
  have hlen4 : 4 ≤ D.outer.length := by omega
  let a := D.outer[0]'(by omega)
  let b := D.outer[1]'(by omega)
  let c := D.outer[2]'(by omega)
  let d := D.outer[3]'(by omega)
  have hidx_ne : ∀ {i j : ℕ} (hi : i < D.outer.length) (hj : j < D.outer.length),
      i ≠ j → D.outer[i]'hi ≠ D.outer[j]'hj :=
    fun hi hj hne heq ↦ hne ((List.Nodup.getElem_inj_iff hcyc.2.1).mp heq)
  -- At least one of `{a, c}` or `{b, d}` is a non-edge of `M` (else two chords cross)
  have hex_nonedge : (a ≠ c ∧ ¬ M.Adj a c ∧ a ∈ D.outer ∧ c ∈ D.outer) ∨
      (b ≠ d ∧ ¬ M.Adj b d ∧ b ∈ D.outer ∧ d ∈ D.outer) := by
    by_cases hac : M.Adj a c
    · right
      refine ⟨hidx_ne (by omega) (by omega) (by omega), fun hbd ↦ ?_,
        List.getElem_mem _, List.getElem_mem _⟩
      have hOC := ConvexDrawing.isOuterCycleDrawing D
      have hsep := ChenYuPlanar.IsPlanarDrawing.curveSeparates_cycleCurve D.planar
        (isSimpleCycle_of_isCycleList hcyc)
        (show 0 < 1 by omega) (show 1 < 2 by omega) (show 2 < 3 by omega) (by omega)
      have hac_not : s(a, c) ∉ cycleEdgeSet D.outer := by
        rintro ⟨i, hi, heq⟩
        have hnd := hcyc.2.1
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi0 : i = 0 := (List.Nodup.getElem_inj_iff hnd).mp h1.symm
          have hmod : (0 + 1) % D.outer.length = 1 := Nat.mod_eq_of_lt (by omega)
          have h2' : D.outer[1]'(by omega) = c := by simpa [hi0, hmod] using h2.symm
          exact hidx_ne (by omega) (by omega) (by omega) h2'
        · have hi2 : i = 2 := (List.Nodup.getElem_inj_iff hnd).mp h2.symm
          have hmod : (2 + 1) % D.outer.length = 3 := Nat.mod_eq_of_lt (by omega)
          have h2' : D.outer[3]'(by omega) = a := by simpa [hi2, hmod] using h1.symm
          exact hidx_ne (by omega) (by omega) (by omega) h2'
      have hbd_not : s(b, d) ∉ cycleEdgeSet D.outer := by
        rintro ⟨i, hi, heq⟩
        have hnd := hcyc.2.1
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi1 : i = 1 := (List.Nodup.getElem_inj_iff hnd).mp h1.symm
          have hmod : (1 + 1) % D.outer.length = 2 := Nat.mod_eq_of_lt (by omega)
          have h2' : D.outer[2]'(by omega) = d := by simpa [hi1, hmod] using h2.symm
          exact hidx_ne (by omega) (by omega) (by omega) h2'
        · have hi3 : i = 3 := (List.Nodup.getElem_inj_iff hnd).mp h2.symm
          by_cases h4 : D.outer.length = 4
          · have hmod : (3 + 1) % D.outer.length = 0 := by rw [h4]
            have h2' : D.outer[0]'(by omega) = b := by simpa [hi3, hmod] using h1.symm
            exact hidx_ne (by omega) (by omega) (by omega) h2'
          · have hmod : (3 + 1) % D.outer.length = 4 := Nat.mod_eq_of_lt (by omega)
            have h2' : D.outer[4]'(by omega) = b := by simpa [hi3, hmod] using h1.symm
            exact hidx_ne (by omega) (by omega) (by omega) h2'
      have hioo_ac := hOC.edge_image_Ioo_subset_jordanInside hac hac_not
      have hioo_bd := hOC.edge_image_Ioo_subset_jordanInside hbd hbd_not
      rw [jordanInside_def] at hioo_ac hioo_bd
      obtain ⟨s, hs, t, ht, heq, _⟩ :=
        hOC.isJordanCurve.exists_mem_Ioo_eq_of_curveSeparates_filledHull_sdiff hsep hioo_ac hioo_bd
      have hne_edge : s(a, c) ≠ s(b, d) := by
        intro heq_e
        rcases Sym2.eq_iff.mp heq_e with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hidx_ne (by omega) (by omega) (by omega) h1
        · exact hidx_ne (by omega) (by omega) (by omega) h1
      exact Set.disjoint_left.mp (D.planar.disjoint_image_Ioo hac hbd hne_edge)
        ⟨s, hs, rfl⟩ ⟨t, ht, heq.symm⟩
    · left
      exact ⟨hidx_ne (by omega) (by omega) (by omega), hac, List.getElem_mem _, List.getElem_mem _⟩
  obtain ⟨u, v, huv_ne, huv_not_adj, hu_mem, hv_mem⟩ :
      ∃ u v : V, u ≠ v ∧ ¬ M.Adj u v ∧ u ∈ D.outer ∧ v ∈ D.outer := by
    rcases hex_nonedge with h | h
    · exact ⟨a, c, h⟩
    · exact ⟨b, d, h⟩
  -- Route an injective arc from `D.ν u` to `D.ν v` strictly in `jordanOutside (cycleCurve D.outer)`
  let C_out := cycleCurve (G := M) D.ν (fun x y _ ↦ _root_.Path.segment (D.ν x) (D.ν y)) D.outer
  have hJC : IsJordanCurve C_out :=
    ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve D.planar
      (isSimpleCycle_of_isCycleList hcyc)
  have ⟨_, hcl, hout⟩ := convexPoly_eq_jordanRegions D.planar hcyc D.outer_convex
  obtain ⟨Φ, hΦ_C, _, hΦ_cl⟩ := hJC.exists_homeomorph_image_sphere
  have hΦu : Φ.symm (D.ν u) ∈ Metric.sphere (0 : ℂ) 1 := by
    have huC : D.ν u ∈ C_out := (isSimpleCycle_of_isCycleList hcyc).vertex_mem_cycleCurve hu_mem
    rw [← hΦ_C] at huC
    rcases huC with ⟨w, hw, hweq⟩
    simpa [← hweq] using hw
  have hΦv : Φ.symm (D.ν v) ∈ Metric.sphere (0 : ℂ) 1 := by
    have hvC : D.ν v ∈ C_out := (isSimpleCycle_of_isCycleList hcyc).vertex_mem_cycleCurve hv_mem
    rw [← hΦ_C] at hvC
    rcases hvC with ⟨w, hw, hweq⟩
    simpa [← hweq] using hw
  have hΦne : Φ.symm (D.ν u) ≠ Φ.symm (D.ν v) :=
    Φ.symm.injective.ne (D.planar.injective_vertex.ne huv_ne)
  obtain ⟨β, hβ_inj, hβ_out⟩ := exteriorSphereArc hΦu hΦv hΦne
  let α : _root_.Path (D.ν u) (D.ν v) :=
    (β.map Φ.continuous).cast (Φ.apply_symm_apply _).symm (Φ.apply_symm_apply _).symm
  have hα_inj : Injective α := by
    intro s t hst
    exact hβ_inj (Φ.injective hst)
  have hα_out : α '' Ioo (0 : unitInterval) 1 ⊆ (polyClosed D.ν D.outer)ᶜ := by
    rintro z ⟨t, ht, rfl⟩
    rw [hcl]
    have hmem : β t ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ := hβ_out ⟨t, ht, rfl⟩
    intro hin
    rw [← hΦ_cl] at hin
    rcases hin with ⟨w, hw, hweq⟩
    have hwb : w = β t := Φ.injective hweq
    exact hmem (hwb ▸ hw)
  -- Add edge `s(u, v)` with arc `α` via `IsPlanarDrawing.of_unsymmetrized`
  let M' := M ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  classical
  let γ' : ∀ ⦃x y : V⦄, M'.Adj x y → _root_.Path (D.ν x) (D.ν y) := fun x y hxy ↦
    if hM : M.Adj x y then _root_.Path.segment (D.ν x) (D.ν y)
    else if h1 : x = u ∧ y = v then α.cast (by rw [h1.1]) (by rw [h1.2])
    else α.symm.cast
      (by
        rcases hxy with h | ⟨he, _⟩
        · exact (hM h).elim
        · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (h1 ⟨rfl, rfl⟩).elim
          · rfl)
      (by
        rcases hxy with h | ⟨he, _⟩
        · exact (hM h).elim
        · rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (h1 ⟨rfl, rfl⟩).elim
          · rfl)
  have hγ'_ioo_new : ∀ ⦃x y : V⦄ (hxy : M'.Adj x y), ¬ M.Adj x y →
      γ' hxy '' Ioo (0 : unitInterval) 1 ⊆ (polyClosed D.ν D.outer)ᶜ := by
    intro x y hxy hnotM
    dsimp only [γ']
    rw [dite_eq_right hnotM]
    split_ifs with h1
    · exact hα_out
    · have hsymm : α.symm '' Ioo (0 : unitInterval) 1 = α '' Ioo (0 : unitInterval) 1 := by
        ext z
        constructor
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, rfl⟩
          · change (0 : ℝ) < 1 - (t : ℝ); have : (t : ℝ) < 1 := ht1; linarith
          · change 1 - (t : ℝ) < 1; have : (0 : ℝ) < (t : ℝ) := ht0; linarith
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          refine ⟨unitInterval.symm t, ⟨?_, ?_⟩, ?_⟩
          · change (0 : ℝ) < 1 - (t : ℝ); have : (t : ℝ) < 1 := ht1; linarith
          · change 1 - (t : ℝ) < 1; have : (0 : ℝ) < (t : ℝ) := ht0; linarith
          · simp [_root_.Path.symm_apply]
      intro z hz
      exact hα_out (hsymm ▸ hz)
  have hγ'_inj : ∀ ⦃x y : V⦄ (hxy : M'.Adj x y), Injective (γ' hxy) := by
    intro x y hxy
    dsimp only [γ']
    split_ifs with hM h1
    · exact D.planar.injective_arc hM
    · exact hα_inj
    · intro s t hst
      have h1' : unitInterval.symm s = unitInterval.symm t := hα_inj hst
      simpa using congrArg unitInterval.symm h1'
  have hM_edge_in : ∀ ⦃x y : V⦄ (hM : M.Adj x y),
      _root_.Path.segment (D.ν x) (D.ν y) '' Ioo (0 : unitInterval) 1 ⊆ polyClosed D.ν D.outer := by
    rintro x y _ _ ⟨t, _, rfl⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    exact convex_polyClosed D.ν D.outer (D.verts_in_outer x) (D.verts_in_outer y)
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  have htop : M'.IsTopologicallyPlanar := by
    refine IsPlanarDrawing.of_unsymmetrized D.planar.injective_vertex γ' hγ'_inj ?_ ?_
    · intro x y hxy w
      by_cases hM : M.Adj x y
      · simp only [γ', hM, ↓reduceDIte]; exact D.planar.vertex_notMem_image_Ioo hM w
      · intro hw; exact (hγ'_ioo_new hxy hM hw) (D.verts_in_outer w)
    · intro x y x' y' h1 h2 hne
      by_cases h1M : M.Adj x y <;> by_cases h2M : M.Adj x' y'
      · simp only [γ', h1M, h2M, ↓reduceDIte]
        exact D.planar.disjoint_image_Ioo h1M h2M hne
      · simp only [γ', h1M, ↓reduceDIte]
        exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ hγ'_ioo_new h2 h2M hz2 (hM_edge_in h1M hz1)
      · simp only [γ', h2M, ↓reduceDIte]
        exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ hγ'_ioo_new h1 h1M hz1 (hM_edge_in h2M hz2)
      · exfalso
        have he1 : s(x, y) = s(u, v) := by
          rcases h1 with h | ⟨he, _⟩
          · exact (h1M h).elim
          · exact Set.mem_singleton_iff.mp he
        have he2 : s(x', y') = s(u, v) := by
          rcases h2 with h | ⟨he, _⟩
          · exact (h2M h).elim
          · exact Set.mem_singleton_iff.mp he
        exact hne (he1.trans he2.symm)
  exact hmax u v huv_ne huv_not_adj ((isTopologicallyPlanar_iff_isKuratowskiPlanar M').mp htop)

/-- A maximal planar triangulation supergraph `M ≥ G` on `V` (`|V| ≥ 5`) with a strictly convex
straight-line drawing whose bounded faces and outer face are all triangles. -/
structure PlanarTriangulation (G : SimpleGraph V) where
  /-- Maximal planar supergraph triangulating `G`. -/
  M : SimpleGraph V
  le_M : G ≤ M
  isVertexConnected_three : M.IsVertexConnected 3
  /-- Strictly convex straight-line drawing of `M` in `ℂ`. -/
  D : ConvexDrawing M
  outer_length : D.outer.length = 3
  faces_length : ∀ F ∈ D.faces, F.length = 3

/-- Every finite topologically planar simple graph on at least `5` vertices embeds into a
`PlanarTriangulation`. -/
theorem exists_planarTriangulation [Finite V] {G : SimpleGraph V}
    (hcard : 5 ≤ Nat.card V) (hpl : G.IsTopologicallyPlanar) :
    Nonempty (PlanarTriangulation G) := by
  have hGK : G.IsKuratowskiPlanar := (isTopologicallyPlanar_iff_isKuratowskiPlanar G).mp hpl
  obtain ⟨M, hGM, hMK, hmax⟩ := exists_maximal_isKuratowskiPlanar hGK
  have h3 : M.IsVertexConnected 3 :=
    isVertexConnected_three_of_maximal_isKuratowskiPlanar hMK hcard hmax
  obtain ⟨D⟩ := exists_convexDrawing_of_isVertexConnected_three h3 hMK.isWagnerPlanar
  exact ⟨{
    M := M
    le_M := hGM
    isVertexConnected_three := h3
    D := D
    outer_length := outer_length_eq_three hmax D
    faces_length := fun F hF ↦ bounded_face_length_eq_three h3 hmax D hF
  }⟩

end MaximalTriangulation

namespace PlanarTriangulation

variable {V : Type*} {G : SimpleGraph V}

/-- The straight-line edge curve family of `Tri`. -/
noncomputable abbrev edgePath (Tri : PlanarTriangulation G) ⦃u v : V⦄ (_ : Tri.M.Adj u v) :
    _root_.Path (Tri.D.ν u) (Tri.D.ν v) :=
  _root_.Path.segment (Tri.D.ν u) (Tri.D.ν v)

/-- The finite type of all faces of `Tri`: `none` is the outer face, and `some ⟨F, hF⟩` is a
bounded face `F ∈ Tri.D.faces`. -/
abbrev Face (Tri : PlanarTriangulation G) : Type _ :=
  Option {F : List V // F ∈ Tri.D.faces}

/-- The cyclic vertex list of a face (`length = 3`). -/
def faceVerts (Tri : PlanarTriangulation G) : Tri.Face → List V
  | none => Tri.D.outer
  | some F => F.1

lemma faceVerts_none (Tri : PlanarTriangulation G) : Tri.faceVerts none = Tri.D.outer := by rfl

lemma faceVerts_some (Tri : PlanarTriangulation G) (F : {F : List V // F ∈ Tri.D.faces}) :
    Tri.faceVerts (some F) = F.1 := by rfl

lemma faceVerts_length (Tri : PlanarTriangulation G) (f : Tri.Face) :
    (Tri.faceVerts f).length = 3 := by
  cases f with
  | none => exact Tri.outer_length
  | some F => exact Tri.faces_length F.1 F.2

lemma faceVerts_isCycleList (Tri : PlanarTriangulation G) (f : Tri.Face) :
    Tri.M.IsCycleList (Tri.faceVerts f) := by
  cases f with
  | none => exact Tri.D.outer_cycle
  | some F => exact Tri.D.faces_cycle F.1 F.2

/-- The open connected planar region corresponding to a face: `jordanOutside` for `none` and
`polyOpen` for a bounded face. -/
def faceRegion (Tri : PlanarTriangulation G) : Tri.Face → Set ℂ
  | none => (polyClosed Tri.D.ν Tri.D.outer)ᶜ
  | some F => polyOpen Tri.D.ν F.1

lemma faceRegion_none (Tri : PlanarTriangulation G) :
    Tri.faceRegion none = (polyClosed Tri.D.ν Tri.D.outer)ᶜ := by rfl

lemma faceRegion_some (Tri : PlanarTriangulation G) (F : {F : List V // F ∈ Tri.D.faces}) :
    Tri.faceRegion (some F) = polyOpen Tri.D.ν F.1 := by rfl

lemma isOpen_faceRegion (Tri : PlanarTriangulation G) (f : Tri.Face) :
    IsOpen (Tri.faceRegion f) := by
  cases f with
  | none => exact (isClosed_polyClosed Tri.D.ν Tri.D.outer).isOpen_compl
  | some F => exact isOpen_polyOpen Tri.D.ν F.1

lemma isConnected_faceRegion (Tri : PlanarTriangulation G) (f : Tri.Face) :
    IsConnected (Tri.faceRegion f) := by
  cases f with
  | none =>
    have ⟨_, _, hout⟩ := convexPoly_eq_jordanRegions Tri.D.planar Tri.D.outer_cycle
      Tri.D.outer_convex
    have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar
      (isSimpleCycle_of_isCycleList Tri.D.outer_cycle)
    simpa [faceRegion, hout] using hJC.isConnected_jordanOutside
  | some F =>
    exact ⟨(Tri.D.faces_convex F.1 F.2).polyOpen_nonempty,
      (convex_polyOpen Tri.D.ν F.1).isPreconnected⟩

lemma nonempty_faceRegion (Tri : PlanarTriangulation G) (f : Tri.Face) :
    (Tri.faceRegion f).Nonempty :=
  (Tri.isConnected_faceRegion f).nonempty

lemma faceRegion_pairwise_disjoint [Finite V] (Tri : PlanarTriangulation G)
    {f₁ f₂ : Tri.Face} (hne : f₁ ≠ f₂) :
    Disjoint (Tri.faceRegion f₁) (Tri.faceRegion f₂) := by
  have hdeg : ∀ v : V, ∃ w : V, Tri.M.Adj v w :=
    fun v ↦ exists_adj_of_isVertexConnected_three Tri.isVertexConnected_three v
  have hpart := Tri.D.partition hdeg
  cases f₁ with
  | none =>
    cases f₂ with
    | none => exact (hne rfl).elim
    | some F₂ =>
      exact Set.disjoint_left.mpr fun z hz1 hz2 ↦
        hz1 (hpart.1 F₂.1 F₂.2 (polyOpen_subset_polyClosed Tri.D.ν F₂.1 hz2))
  | some F₁ =>
    cases f₂ with
    | none =>
      exact Set.disjoint_left.mpr fun z hz1 hz2 ↦
        hz2 (hpart.1 F₁.1 F₁.2 (polyOpen_subset_polyClosed Tri.D.ν F₁.1 hz1))
    | some F₂ =>
      exact hpart.2.1 F₁.1 F₁.2 F₂.1 F₂.2 (fun h ↦ hne (congrArg some (Subtype.ext h)))

lemma faceRegion_disjoint_drawingSet [Finite V] (Tri : PlanarTriangulation G) (f : Tri.Face) :
    Disjoint (Tri.faceRegion f) (planarDrawingSet Tri.M Tri.D.ν Tri.edgePath) := by
  have hdeg : ∀ v : V, ∃ w : V, Tri.M.Adj v w :=
    fun v ↦ exists_adj_of_isVertexConnected_three Tri.isVertexConnected_three v
  have hpart := Tri.D.partition hdeg
  refine Set.disjoint_left.mpr fun z hzf hzD ↦ ?_
  rw [mem_planarDrawingSet_iff] at hzD
  cases f with
  | none =>
    rcases hzD with ⟨v, rfl⟩ | ⟨u, v, _, t, rfl⟩
    · exact hzf (Tri.D.verts_in_outer v)
    · apply hzf
      change _root_.Path.segment (Tri.D.ν u) (Tri.D.ν v) t ∈ polyClosed Tri.D.ν Tri.D.outer
      rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
      exact convex_polyClosed Tri.D.ν Tri.D.outer (Tri.D.verts_in_outer u) (Tri.D.verts_in_outer v)
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  | some F =>
    rcases hzD with ⟨v, rfl⟩ | ⟨u, v, huv, t, rfl⟩
    · exact hpart.2.2.1 F.1 F.2 v hzf
    · by_cases ht0 : t = 0
      · subst ht0; exact hpart.2.2.1 F.1 F.2 u (by simpa [faceRegion, edgePath] using hzf)
      · by_cases ht1 : t = 1
        · subst ht1; exact hpart.2.2.1 F.1 F.2 v (by simpa [faceRegion, edgePath] using hzf)
        · have ht_ioo : t ∈ Ioo (0 : unitInterval) 1 :=
            ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
          exact Set.disjoint_left.mp (hpart.2.2.2.1 F.1 F.2 u v huv) ⟨t, ht_ioo, rfl⟩ hzf

lemma frontier_faceRegion_eq_cycleCurve (Tri : PlanarTriangulation G) (f : Tri.Face) :
    frontier (Tri.faceRegion f) = cycleCurve Tri.D.ν Tri.edgePath (Tri.faceVerts f) := by
  cases f with
  | none =>
    have ⟨_, _, hout⟩ := convexPoly_eq_jordanRegions Tri.D.planar Tri.D.outer_cycle
      Tri.D.outer_convex
    have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar
      (isSimpleCycle_of_isCycleList Tri.D.outer_cycle)
    simpa [faceRegion, faceVerts, edgePath, hout] using hJC.frontier_jordanOutside
  | some F =>
    have ⟨hop, _, _⟩ := convexPoly_eq_jordanRegions Tri.D.planar (Tri.D.faces_cycle F.1 F.2)
      (Tri.D.faces_convex F.1 F.2)
    have hJC := ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve Tri.D.planar
      (isSimpleCycle_of_isCycleList (Tri.D.faces_cycle F.1 F.2))
    simpa [faceRegion, faceVerts, edgePath, hop] using hJC.frontier_jordanInside

lemma frontier_faceRegion_subset_drawingSet (Tri : PlanarTriangulation G) (f : Tri.Face) :
    frontier (Tri.faceRegion f) ⊆ planarDrawingSet Tri.M Tri.D.ν Tri.edgePath := by
  rw [Tri.frontier_faceRegion_eq_cycleCurve]
  intro z hz
  rw [mem_cycleCurve_iff] at hz
  rcases hz with ⟨u, v, huv, _, hz⟩
  exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hz⟩)

lemma iUnion_faceRegion_eq_compl_drawingSet [Finite V] (Tri : PlanarTriangulation G) :
    (⋃ f : Tri.Face, Tri.faceRegion f) = (planarDrawingSet Tri.M Tri.D.ν Tri.edgePath)ᶜ := by
  have hdeg : ∀ v : V, ∃ w : V, Tri.M.Adj v w :=
    fun v ↦ exists_adj_of_isVertexConnected_three Tri.isVertexConnected_three v
  have hpart := Tri.D.partition hdeg
  ext z
  simp only [Set.mem_iUnion, Set.mem_compl_iff]
  constructor
  · rintro ⟨f, hzf⟩
    exact Set.disjoint_left.mp (Tri.faceRegion_disjoint_drawingSet f) hzf
  · intro hzD
    by_cases hout : z ∈ polyClosed Tri.D.ν Tri.D.outer
    · rw [← hpart.2.2.2.2] at hout
      simp only [Set.mem_iUnion] at hout
      rcases hout with ⟨F, hF, hzF⟩
      refine ⟨some ⟨F, hF⟩, ?_⟩
      by_contra hnot_op
      have hzC : z ∈ cycleCurve Tri.D.ν Tri.edgePath F := by
        rw [cycleCurve_eq_polyClosed_sdiff_polyOpen (Tri.D.faces_cycle F hF)
          (Tri.D.faces_convex F hF)]
        exact ⟨hzF, hnot_op⟩
      rw [mem_cycleCurve_iff] at hzC
      rcases hzC with ⟨u, v, huv, _, hseg⟩
      exact hzD (mem_planarDrawingSet_iff.mpr (Or.inr ⟨u, v, huv, hseg⟩))
    · exact ⟨none, hout⟩

/-- Every `Tri.faceRegion f` is an exact connected component of
`(planarDrawingSet Tri.M Tri.D.ν Tri.edgePath)ᶜ`. -/
lemma faceRegion_eq_connectedComponentIn [Finite V] (Tri : PlanarTriangulation G)
    (f : Tri.Face) {z : ℂ} (hz : z ∈ Tri.faceRegion f) :
    Tri.faceRegion f =
      connectedComponentIn (planarDrawingSet Tri.M Tri.D.ν Tri.edgePath)ᶜ z := by
  set Dset := planarDrawingSet Tri.M Tri.D.ν Tri.edgePath
  have hsub_compl : Tri.faceRegion f ⊆ Dsetᶜ :=
    Set.disjoint_left.mp (Tri.faceRegion_disjoint_drawingSet f)
  have hsub : Tri.faceRegion f ⊆ connectedComponentIn Dsetᶜ z :=
    (Tri.isConnected_faceRegion f).isPreconnected.subset_connectedComponentIn hz hsub_compl
  refine Subset.antisymm hsub ?_
  have hconn_cc : IsConnected (connectedComponentIn Dsetᶜ z) :=
    ⟨⟨z, mem_connectedComponentIn (hsub_compl hz)⟩, isPreconnected_connectedComponentIn⟩
  have hcover : connectedComponentIn Dsetᶜ z ⊆
      Tri.faceRegion f ∪ (closure (Tri.faceRegion f))ᶜ := by
    intro w hw
    by_cases hwf : w ∈ Tri.faceRegion f
    · exact Or.inl hwf
    · right
      intro hwcl
      have hwfr : w ∈ frontier (Tri.faceRegion f) := by
        rw [frontier, (Tri.isOpen_faceRegion f).interior_eq]
        exact ⟨hwcl, hwf⟩
      exact (connectedComponentIn_subset Dsetᶜ z hw)
        (Tri.frontier_faceRegion_subset_drawingSet f hwfr)
  have hdisj : Disjoint (Tri.faceRegion f) (closure (Tri.faceRegion f))ᶜ :=
    Set.disjoint_left.mpr fun _ hx h ↦ h (subset_closure hx)
  exact hconn_cc.isPreconnected.subset_left_of_subset_union (Tri.isOpen_faceRegion f)
    isClosed_closure.isOpen_compl hdisj
    hcover ⟨z, mem_connectedComponentIn (hsub_compl hz), hz⟩

/-- Canonical map sending each `Tri.Face` to its connected component of the drawing complement. -/
private noncomputable def faceToComp [Finite V] (Tri : PlanarTriangulation G) (f : Tri.Face) :
    ConnectedComponents ↥(planarDrawingSet Tri.M Tri.D.ν Tri.edgePath)ᶜ :=
  let z := (Tri.nonempty_faceRegion f).choose
  have hz : z ∈ (planarDrawingSet Tri.M Tri.D.ν Tri.edgePath)ᶜ :=
    Set.disjoint_left.mp (Tri.faceRegion_disjoint_drawingSet f)
      (Tri.nonempty_faceRegion f).choose_spec
  ConnectedComponents.mk ⟨z, hz⟩

private lemma faceSet_faceToComp [Finite V] (Tri : PlanarTriangulation G) (f : Tri.Face) :
    faceSet (planarDrawingSet Tri.M Tri.D.ν Tri.edgePath) (Tri.faceToComp f) =
      Tri.faceRegion f := by
  dsimp only [faceToComp]
  rw [faceSet_mk]
  exact (Tri.faceRegion_eq_connectedComponentIn f (Tri.nonempty_faceRegion f).choose_spec).symm

/-- Exact bijection between `Tri.Face` and the connected components of the drawing complement. -/
noncomputable def faceEquivComponents [Finite V] (Tri : PlanarTriangulation G) :
    Tri.Face ≃ ConnectedComponents ↥(planarDrawingSet Tri.M Tri.D.ν Tri.edgePath)ᶜ := by
  classical
  have hinj : Injective Tri.faceToComp := by
    intro f₁ f₂ heq
    by_contra hne
    have hreg : Tri.faceRegion f₁ = Tri.faceRegion f₂ := by
      rw [← Tri.faceSet_faceToComp f₁, ← Tri.faceSet_faceToComp f₂, heq]
    obtain ⟨z, hz⟩ := Tri.nonempty_faceRegion f₁
    exact Set.disjoint_left.mp (Tri.faceRegion_pairwise_disjoint hne) hz (hreg ▸ hz)
  have hsurj : Surjective Tri.faceToComp := by
    intro c
    obtain ⟨z, hz, rfl, hcc⟩ := exists_faceSet_eq_connectedComponentIn c
    have hz_u : z ∈ ⋃ f : Tri.Face, Tri.faceRegion f := by
      rw [Tri.iUnion_faceRegion_eq_compl_drawingSet]; exact hz
    rcases Set.mem_iUnion.mp hz_u with ⟨f, hzf⟩
    refine ⟨f, faceSet_injective ?_⟩
    rw [Tri.faceSet_faceToComp f, hcc]
    exact Tri.faceRegion_eq_connectedComponentIn f hzf
  exact Equiv.ofBijective Tri.faceToComp ⟨hinj, hsurj⟩

lemma faceSet_faceEquivComponents [Finite V] (Tri : PlanarTriangulation G) (f : Tri.Face) :
    faceSet (planarDrawingSet Tri.M Tri.D.ν Tri.edgePath) (Tri.faceEquivComponents f) =
      Tri.faceRegion f :=
  Tri.faceSet_faceToComp f

/-- **Euler's formula for `PlanarTriangulation`**: `|V| + |Face| = |E(M)| + 2`. -/
theorem euler_card_face [Fintype V] (Tri : PlanarTriangulation G) :
    Fintype.card V + Fintype.card Tri.Face = Tri.M.edgeSet.ncard + 2 := by
  have hE := Tri.D.planar.euler_formula
  have hconn : Tri.M.Connected := by
    have hcu : (Tri.M.induce (∅ : Set V)ᶜ).Preconnected :=
      (isVertexConnected_iff.mp Tri.isVertexConnected_three).2 (by simp)
    have hne : Nonempty V := by
      have hcard := (isVertexConnected_iff.mp Tri.isVertexConnected_three).1
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hcard
    exact SimpleGraph.Connected.mk fun u v ↦ by
      obtain ⟨p⟩ := hcu ⟨u, by simp⟩ ⟨v, by simp⟩
      exact ⟨p.map { toFun := Subtype.val, map_rel' := fun h ↦ h }⟩
  have hcc1 : Nat.card Tri.M.ConnectedComponent = 1 := by
    have : Unique Tri.M.ConnectedComponent := by
      have := hconn.nonempty
      refine ⟨⟨Tri.M.connectedComponentMk (Classical.arbitrary V)⟩, fun c ↦ ?_⟩
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ v => exact SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected _ _)
    exact Nat.card_unique
  have hface_eq : Nat.card (ConnectedComponents ↥(planarDrawingSet Tri.M Tri.D.ν Tri.edgePath)ᶜ) =
      Fintype.card Tri.Face := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr Tri.faceEquivComponents.symm
  rw [Nat.card_eq_fintype_card, hface_eq, hcc1] at hE
  omega

/-- Incidence predicate: edge `s(u, v)` belongs to the boundary cycle of face `f`. -/
def edgeOnFace (Tri : PlanarTriangulation G) (f : Tri.Face) (u v : V) : Prop :=
  hasUndirEdge (Tri.faceVerts f) u v

lemma edgeOnFace_symm (Tri : PlanarTriangulation G) {f : Tri.Face} {u v : V} :
    Tri.edgeOnFace f u v ↔ Tri.edgeOnFace f v u :=
  or_comm

lemma edgeOnFace_iff_mem_cycleEdgeSet (Tri : PlanarTriangulation G) {f : Tri.Face} {u v : V} :
    Tri.edgeOnFace f u v ↔ s(u, v) ∈ cycleEdgeSet (Tri.faceVerts f) := by
  constructor
  · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · exact ⟨i, hi, rfl⟩
    · exact ⟨i, hi, Sym2.eq_swap⟩
  · rintro ⟨i, hi, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨i, hi, rfl, rfl⟩
    · exact Or.inr ⟨i, hi, rfl, rfl⟩

/-- Every `M`-edge `s(u, v)` lies on the frontier of face `f` iff `Tri.edgeOnFace f u v`. -/
lemma edgeInterior_inter_frontier_nonempty_iff (Tri : PlanarTriangulation G)
    {u v : V} (huv : Tri.M.Adj u v) (f : Tri.Face) :
    (edgeInterior Tri.edgePath s(u, v) ∩ frontier (Tri.faceRegion f)).Nonempty ↔
      Tri.edgeOnFace f u v := by
  rw [Tri.D.planar.edgeInterior_mk huv, Tri.frontier_faceRegion_eq_cycleCurve f,
    Tri.edgeOnFace_iff_mem_cycleEdgeSet]
  constructor
  · rintro ⟨z, hz_ioo, hz_C⟩
    by_contra hnot
    exact Set.disjoint_left.mp
      (ChenYuPlanar.IsPlanarDrawing.disjoint_image_Ioo_cycleCurve Tri.D.planar huv hnot) hz_ioo hz_C
  · intro hmem
    have hmid_t : (⟨2⁻¹, by norm_num, by norm_num⟩ : unitInterval) ∈ Ioo (0 : unitInterval) 1 :=
      ⟨show (0 : ℝ) < 2⁻¹ by norm_num, show (2⁻¹ : ℝ) < 1 by norm_num⟩
    refine ⟨Tri.edgePath huv ⟨2⁻¹, by norm_num, by norm_num⟩, ⟨_, hmid_t, rfl⟩, ?_⟩
    exact edge_range_subset_cycleCurve huv hmem ⟨_, rfl⟩

/-- Every edge of `Tri.M` is incident to exactly two distinct faces `f₁ ≠ f₂` of `Tri`. -/
theorem edge_incident_two_faces [Finite V] (Tri : PlanarTriangulation G)
    {u v : V} (huv : Tri.M.Adj u v) :
    ∃ f₁ f₂ : Tri.Face, f₁ ≠ f₂ ∧
      ∀ f : Tri.Face, Tri.edgeOnFace f u v ↔ f = f₁ ∨ f = f₂ := by
  have hnot_br : ¬ Tri.M.IsBridge s(u, v) := by
    intro hbr
    rw [SimpleGraph.isBridge_iff] at hbr
    have hdeg3 := three_le_degree_of_isVertexConnected_three Tri.isVertexConnected_three u
    have hex_w : ∃ w, Tri.M.Adj u w ∧ w ≠ v := by
      by_contra hno
      push Not at hno
      have hsub : Tri.M.neighborSet u ⊆ {v} := fun w hw ↦ hno w hw
      have hle := Set.ncard_le_ncard hsub (Set.finite_singleton v)
      rw [Set.ncard_singleton] at hle
      omega
    obtain ⟨w, huw, hwv⟩ := hex_w
    have hconn_u : (Tri.M.induce ({u}ᶜ : Set V)).Preconnected := by
      have hlt : ({u} : Set V).encard < 3 := by rw [Set.encard_singleton]; norm_num
      exact (isVertexConnected_iff.mp Tri.isVertexConnected_three).2 hlt
    have hw_ne_u : w ≠ u := huw.ne.symm
    have hv_ne_u : v ≠ u := huv.ne.symm
    obtain ⟨p⟩ := hconn_u ⟨w, hw_ne_u⟩ ⟨v, hv_ne_u⟩
    let p_del : (Tri.M.deleteEdges {s(u, v)}).Walk w v :=
      p.map
        { toFun := Subtype.val
          map_rel' := fun {a b} hab ↦ by
            refine (deleteEdges_adj).mpr ⟨hab, fun heq ↦ ?_⟩
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact a.2 h1
            · exact b.2 h2 }
    have huw_del : (Tri.M.deleteEdges {s(u, v)}).Adj u w := by
      refine (deleteEdges_adj).mpr ⟨huw, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hwv h2
      · exact huv.ne h1
    exact hbr ⟨Walk.cons huw_del p_del⟩
  obtain ⟨c₁, c₂, hcne, _, hiff⟩ := Tri.D.planar.cycle_edge_faces huv hnot_br
  let e := Tri.faceEquivComponents
  refine ⟨e.symm c₁, e.symm c₂, e.symm.injective.ne hcne, fun f ↦ ?_⟩
  rw [← Tri.edgeInterior_inter_frontier_nonempty_iff huv f, ← Tri.faceSet_faceEquivComponents f,
    hiff (e f)]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by rw [← h1, e.symm_apply_apply]))
    (fun h2 ↦ Or.inr (by rw [← h2, e.symm_apply_apply])),
    fun h ↦ h.elim (fun h1 ↦ Or.inl (by rw [h1, e.apply_symm_apply]))
      (fun h2 ↦ Or.inr (by rw [h2, e.apply_symm_apply]))⟩

/-- Every face `f` of a triangulation has at most `3` edges on its boundary. -/
lemma card_edges_on_face_le_three [Fintype V] (Tri : PlanarTriangulation G) (f : Tri.Face) :
    let _ := Classical.decPred fun e : Sym2 V ↦ e ∈ cycleEdgeSet (Tri.faceVerts f)
    (Finset.univ.filter fun e : Sym2 V ↦
      e ∈ cycleEdgeSet (Tri.faceVerts f)).card ≤ 3 := by
  classical
  let L := Tri.faceVerts f
  have hlen : L.length = 3 := Tri.faceVerts_length f
  have hsub : (Finset.univ.filter fun e : Sym2 V ↦ e ∈ cycleEdgeSet L) ⊆
      (Finset.univ : Finset (Fin L.length)).image
        (fun i ↦ s(L[i.val], L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by omega)))) := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨i, hi, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  calc (Finset.univ.filter fun e : Sym2 V ↦ e ∈ cycleEdgeSet L).card
      ≤ ((Finset.univ : Finset (Fin L.length)).image _).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin L.length)).card := Finset.card_image_le
    _ = 3 := by simp [hlen]

end PlanarTriangulation

end Papers.arxiv_2307_07222
