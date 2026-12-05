module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry
public import Papers.arxiv_2303_00147.HullBoundaryCycle
public import Papers.arxiv_2303_00147.PathRadial

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.HullEdgeReplace
import Papers.arxiv_2303_00147.PolarRayGeometry
import TauCeti.Topology.FilledHull

/-!
# Convex Hull Arc Geometry and Midpoint-Pivot Radial Separation (Section 4.4)

Develops the planar convex-hull boundary geometry needed for Lemma `lem:poly-few` of David
Eppstein's *"Non-crossing Hamiltonian Paths and Cycles in Output-Polynomial Time"*
(`arXiv:2303.00147`, Section 4.4, lines 515–549), without any general position assumption:

* `isPolygonalizationSeq_of_isSimplePolygonSeq`: any simple polygon sequence of length `S.card`
  on `S` is a polygonalization sequence of `S`.
* `numPolygonalizations_le_numNoncrossingHamPaths`: every polygonalization injects into
  non-crossing Hamiltonian paths by anchoring at a fixed point `p₀ ∈ S`.
* `hullBoundaryCycle_rotate_orient2D_nonneg`: 3-index counterclockwise convexity of every cyclic
  rotation of `hullBoundaryCycle S`.
* `orient2D_hullBoundaryCycle_edge_pos_of_interior`: strict positivity of `orient2D` along every
  hull-boundary edge at every interior point.
* `midpoint_pivot_arc_separation`: radial-slope separation around the midpoint `w` of an unused
  hull edge `(C_rot[idx], C_rot[idx + 1])` separating the left and right hull arcs from all
  interior points on the chosen side of a bisecting chord, including collinear hull edges.

## Main results

* `isPolygonalizationSeq_of_isSimplePolygonSeq`
* `numPolygonalizations_le_numNoncrossingHamPaths`
* `hullBoundaryCycle_rotate_orient2D_nonneg`
* `orient2D_hullBoundaryCycle_edge_pos_of_interior`
* `midpoint_pivot_arc_separation`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Polygonalization Helpers and Injection into Hamiltonian Paths -/

/-- Any simple polygon sequence on `S` of length `S.card` visits all of `S`, hence is a
surrounding polygon and polygonalization of `S`. -/
theorem isPolygonalizationSeq_of_isSimplePolygonSeq {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (hsimp : IsSimplePolygonSeq S l)
    (hlen : l.length = S.card) : IsPolygonalizationSeq S l := by
  rcases isSimplePolygonSeq_iff.mp hsimp with ⟨hl3, hnd, hmem, _, _⟩
  have htf : l.toFinset = S := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ hmem x (List.mem_toFinset.mp hx))
    (by rw [List.toFinset_card_of_nodup hnd, hlen])
  refine isPolygonalizationSeq_iff.mpr ⟨isSurroundingPolygonSeq_iff.mpr ⟨hsimp, fun x hx ↦ ?_⟩,
    hlen⟩
  obtain ⟨k, hk, hkeq⟩ :=
    List.getElem_of_mem (List.mem_toFinset.mp (htf.symm ▸ Finset.mem_coe.mp hx))
  have hbd : x ∈ (polyOfList l).boundary ℝ := by
    simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment]
    refine ⟨⟨k, hk⟩, ?_⟩
    rw [polyOfList_apply, hkeq]; exact left_mem_segment ℝ _ _
  exact mem_polygonFilledHull_iff.mpr (TauCeti.subset_filledHull ⟨x, hbd, rfl⟩)

/-- Rotating a polygonalization sequence yields a polygonalization sequence. -/
theorem isPolygonalizationSeq_rotate {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (h : IsPolygonalizationSeq S l) (k : ℕ) :
    IsPolygonalizationSeq S (l.rotate k) := by
  rcases isPolygonalizationSeq_iff.mp h with ⟨hsurr, hlen⟩
  rcases isSurroundingPolygonSeq_iff.mp hsurr with ⟨hsimp, hfill⟩
  rcases isSimplePolygonSeq_iff.mp hsimp with ⟨hl3, hnd, hmem, hsr, hopen⟩
  have hrot_list : IsSimplePolygonList (l.rotate k) :=
    (isSimplePolygonList_rotate_iff l k).mpr (isSimplePolygonList_iff.mpr ⟨hl3, hnd, hsr⟩)
  have hrot_len : (l.rotate k).length = l.length := List.length_rotate l k
  have hrot_open : ∀ i : Fin (l.rotate k).length,
      Disjoint (openSegment ℝ (polyOfList (l.rotate k) i)
        (polyOfList (l.rotate k) (finRotate (l.rotate k).length i)))
        (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    let idx : Fin l.length := ⟨(i.1 + k) % l.length, Nat.mod_lt _ (by omega)⟩
    have h1 : polyOfList (l.rotate k) i = polyOfList l idx := by
      rw [polyOfList_apply, polyOfList_apply, List.getElem_rotate]
    have h2 : polyOfList (l.rotate k) (finRotate (l.rotate k).length i) =
        polyOfList l (finRotate l.length idx) := by
      have hr1 : (finRotate (l.rotate k).length i).1 = (i.1 + 1) % l.length := by
        have := finRotate_val_eq i; simpa only [hrot_len] using this
      have hr2 : (finRotate l.length idx).1 = ((i.1 + k) % l.length + 1) % l.length :=
        finRotate_val_eq idx
      simp only [polyOfList_apply, hr1, hr2, List.getElem_rotate]
      congr 1
      have hL : ((i.1 + 1) % l.length + k) % l.length = (i.1 + 1 + k) % l.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hR : ((i.1 + k) % l.length + 1) % l.length = (i.1 + 1 + k) % l.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      exact hL.trans hR.symm
    rw [h1, h2]; exact hopen idx
  exact isPolygonalizationSeq_of_isSimplePolygonSeq
    (isSimplePolygonSeq_iff.mpr ⟨by omega, List.nodup_rotate.mpr hnd,
      fun x hx ↦ hmem x (List.mem_rotate.mp hx), (isSimplePolygonList_iff.mp hrot_list).2.2,
      hrot_open⟩) (by omega)

/-- Every `Polygonalization S` is represented by some polygonalization sequence. -/
theorem Polygonalization.exists_rep {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (P : Polygonalization S) :
    ∃ (l : List (EuclideanSpace ℝ (Fin 2))) (hl : IsPolygonalizationSeq S l),
      P.1 = SurroundingPolygon.mk l (isPolygonalizationSeq_iff.mp hl).1 := by
  obtain ⟨l, hl_surr, hP_eq⟩ := P.1.exists_rep
  have hlen : l.length = S.card := by
    have := P.2; rwa [hP_eq, SurroundingPolygon.length_mk] at this
  exact ⟨l, isPolygonalizationSeq_iff.mpr ⟨hl_surr, hlen⟩, hP_eq⟩

/-- For every finite planar point set `S`, `numPolygonalizations S ≤ numNoncrossingHamPaths S`. -/
theorem numPolygonalizations_le_numNoncrossingHamPaths (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    numPolygonalizations S ≤ numNoncrossingHamPaths S := by
  classical
  rw [numPolygonalizations_eq, numNoncrossingHamPaths_eq]
  by_cases hE : IsEmpty (Polygonalization S)
  · rw [Nat.card_eq_zero.mpr (Or.inl hE)]; exact Nat.zero_le _
  · rw [not_isEmpty_iff] at hE
    obtain ⟨P₀⟩ := hE
    obtain ⟨l₀, hl₀, _⟩ := Polygonalization.exists_rep P₀
    have hS_ne : S.Nonempty := by
      rcases isPolygonalizationSeq_iff.mp hl₀ with ⟨hsurr, hlen⟩
      rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hsurr).1 with
        ⟨hl3, _, _, _, _⟩
      exact Finset.card_pos.mp (by omega)
    obtain ⟨p₀, hp₀⟩ := hS_ne
    have hrot_rep : ∀ P : Polygonalization S,
        ∃ (l : List (EuclideanSpace ℝ (Fin 2))) (hl : IsPolygonalizationSeq S l),
          P.1 = SurroundingPolygon.mk l (isPolygonalizationSeq_iff.mp hl).1 ∧
          l.head? = some p₀ := by
      intro P
      obtain ⟨l, hl, hP_eq⟩ := Polygonalization.exists_rep P
      rcases isPolygonalizationSeq_iff.mp hl with ⟨hsurr, hlen⟩
      rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hsurr).1 with
        ⟨hl3, hnd, hmem, _, _⟩
      have htf : l.toFinset = S := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ hmem x (List.mem_toFinset.mp hx))
        (by rw [List.toFinset_card_of_nodup hnd, hlen])
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem (List.mem_toFinset.mp (htf.symm ▸ hp₀))
      let l' := l.rotate k
      have hl' : IsPolygonalizationSeq S l' := isPolygonalizationSeq_rotate hl k
      refine ⟨l', hl', hP_eq.trans ((SurroundingPolygon.mk_eq_mk_iff _ _).mpr (Or.inl ⟨k, rfl⟩)),
        ?_⟩
      have hne' : l' ≠ [] := by
        intro h; have := congrArg List.length h
        dsimp only [l'] at this; rw [List.length_rotate, List.length_nil] at this; omega
      rw [List.head?_eq_some_head hne', List.head_eq_getElem, Option.some.injEq]
      simp only [l', List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hk]; exact hkeq
    have hpoly_to_ham : ∀ {l : List (EuclideanSpace ℝ (Fin 2))},
        IsPolygonalizationSeq S l → IsHamiltonianPathSeq S l := by
      intro l hl
      rcases isPolygonalizationSeq_iff.mp hl with ⟨hsurr, hlen⟩
      rcases isSimplePolygonSeq_iff.mp (isSurroundingPolygonSeq_iff.mp hsurr).1 with
        ⟨hl3, hnd, hmem, hsr, hopen⟩
      have hlist : IsSimplePolygonList l := isSimplePolygonList_iff.mpr ⟨hl3, hnd, hsr⟩
      have hne : l ≠ [] := by intro h; simp [h] at hl3
      refine isHamiltonianPathSeq_iff.mpr ⟨hne, isNoncrossingPathSeq_iff.mpr
        ⟨hnd, hmem, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩, hlen⟩
      · have hrot : (finRotate l.length ⟨i, by omega⟩).1 = i + 1 := by
          rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt hi
        have ho := hopen ⟨i, by omega⟩
        simp only [polyOfList_apply, hrot] at ho; exact ho
      · have hri : (finRotate l.length ⟨i, by omega⟩).1 = i + 1 := by
          rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt hi
        have hrj : (finRotate l.length ⟨j, by omega⟩).1 = j + 1 := by
          rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt hj
        have hnc := hlist.segmentsNoncrossing (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩)
          (fun h ↦ hij (congrArg Fin.val h))
        simp only [polyOfList_apply, hri, hrj] at hnc; exact hnc
    let f : Polygonalization S → NoncrossingHamPath S := fun P ↦
      NoncrossingHamPath.mk (hrot_rep P).choose (hpoly_to_ham (hrot_rep P).choose_spec.choose)
    have hf_inj : Function.Injective f := by
      intro P₁ P₂ hEq
      have h1 := (hrot_rep P₁).choose_spec
      have h2 := (hrot_rep P₂).choose_spec
      rcases (NoncrossingHamPath.mk_eq_mk_iff _ _).mp hEq with heq | hrev
      · apply Subtype.ext
        rw [h1.choose_spec.1, h2.choose_spec.1]
        exact (SurroundingPolygon.mk_eq_mk_iff _ _).mpr (Or.inl (by rw [heq]))
      · let l₂ := (hrot_rep P₂).choose
        rcases isSimplePolygonSeq_iff.mp
            (isSurroundingPolygonSeq_iff.mp (isPolygonalizationSeq_iff.mp h2.choose).1).1 with
          ⟨hl2_3, hl2_nd, _, _, _⟩
        have hl2_3' : 3 ≤ l₂.length := hl2_3
        have hl2_nd' : l₂.Nodup := hl2_nd
        have hl2_ne : l₂ ≠ [] := by intro h; simp [h] at hl2_3'
        have h0 : l₂[0]'(by omega) = p₀ := by
          have hh := h2.choose_spec.2
          rw [List.head?_eq_some_head hl2_ne, List.head_eq_getElem, Option.some.injEq] at hh
          exact hh
        have hlast : l₂[l₂.length - 1]'(by omega) = p₀ := by
          have hh := h1.choose_spec.2
          rw [hrev] at hh
          have hrne : l₂.reverse ≠ [] := by simp [hl2_ne]
          rw [List.head?_eq_some_head hrne, List.head_eq_getElem, Option.some.injEq,
            List.getElem_reverse] at hh
          simpa using hh
        have := (List.Nodup.getElem_inj_iff hl2_nd').mp (h0.trans hlast.symm)
        omega
    exact Nat.card_le_card_of_injective f hf_inj

/-! ### 2. 3-Index Convexity and Chord-Separation Geometry of `hullBoundaryCycle S` -/

/-- 3-index counterclockwise convexity of every rotation of `hullBoundaryCycle S`: for any
`r : ℕ` and indices `a ≤ b ≤ c < ((hullBoundaryCycle S).rotate r).length`,
`0 ≤ orient2D C_rot[a] C_rot[b] C_rot[c]`. -/
theorem hullBoundaryCycle_rotate_orient2D_nonneg {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (r : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hc : c < ((hullBoundaryCycle S).rotate r).length) :
    0 ≤ orient2D (((hullBoundaryCycle S).rotate r)[a]'(by omega))
      (((hullBoundaryCycle S).rotate r)[b]'(by omega))
      (((hullBoundaryCycle S).rotate r)[c]'(by omega)) := by
  let C := hullBoundaryCycle S
  let C_rot := C.rotate r
  have hlen : C_rot.length = C.length := List.length_rotate C r
  have hC_simp := isSimplePolygonSeq_hullBoundaryCycle hnc
  rcases isSimplePolygonSeq_iff.mp hC_simp with ⟨hC_len3, hC_nd, hC_mem, _, hC_open⟩
  have hClen3 : 3 ≤ C.length := hC_len3
  have hc' : c < C_rot.length := hc
  have hCrot_nd : C_rot.Nodup := List.nodup_rotate.mpr hC_nd
  have hC_get_mem : ∀ k (hk : k < C_rot.length), C_rot[k]'hk ∈ S := fun k hk ↦
    hC_mem _ (List.mem_rotate.mp (List.getElem_mem hk))
  by_cases hEq1 : a = b
  · subst hEq1; rw [orient2D_self_left]
  by_cases hEq2 : b = c
  · subst hEq2; rw [orient2D_self_right]
  have hab_lt : a < b := lt_of_le_of_ne hab hEq1
  have hbc_lt : b < c := lt_of_le_of_ne hbc hEq2
  let q := C_rot[a]'(by omega)
  let b₀ := C_rot[a + 1]'(by omega)
  have hidx_edge : ∀ k (hk : k + 1 < C_rot.length),
      let idx : Fin C.length := ⟨(k + r) % C.length, Nat.mod_lt _ (by omega)⟩
      C_rot[k]'(by omega) = polyOfList C idx ∧
      C_rot[k + 1]'hk = polyOfList C (finRotate C.length idx) := by
    intro k hk; dsimp only
    refine ⟨by rw [polyOfList_apply]; simp only [C_rot, List.getElem_rotate], ?_⟩
    have hrot : (finRotate C.length ⟨(k + r) % C.length, Nat.mod_lt _ (by omega)⟩).1 =
        ((k + r) % C.length + 1) % C.length := finRotate_val_eq _
    simp only [polyOfList_apply, hrot, C_rot, List.getElem_rotate]
    congr 1
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have hqb : q ≠ b₀ := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
  have hsupp_q : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ orient2D q b₀ x := by
    obtain ⟨h1, h2⟩ := hidx_edge a (by omega)
    intro x hx; dsimp only [q, b₀]; rw [h1, h2]
    exact (hullBoundaryCycle_edge_spec hnc _).1 x hx
  have hstep : ∀ k (hk : k + 1 < C_rot.length), a + 1 ≤ k →
      polarParam q b₀ (C_rot[k]'(by omega)) ≤ polarParam q b₀ (C_rot[k + 1]'hk) := by
    intro k hk hka
    let u := C_rot[k]'(by omega)
    let v := C_rot[k + 1]'hk
    have hu_ne : u ≠ q := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
    have hv_ne : v ≠ q := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
    have huy : 0 ≤ orient2D q b₀ u :=
      hsupp_q u (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hC_get_mem k _)))
    have hvy : 0 ≤ orient2D q b₀ v :=
      hsupp_q v (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hC_get_mem (k + 1) _)))
    obtain ⟨h1, h2⟩ := hidx_edge k hk
    have hor_ge : 0 ≤ orient2D q u v := by
      have huvq := (hullBoundaryCycle_edge_spec hnc
        ⟨(k + r) % C.length, Nat.mod_lt _ (by omega)⟩).1 q
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hC_get_mem a _)))
      rw [← h1, ← h2] at huvq
      have hcyc : orient2D q u v = orient2D u v q := by rw [orient2D_eq, orient2D_eq]; ring
      linarith
    rcases lt_or_eq_of_le hor_ge with hpos | h0
    · exact (polarParam_lt_of_orient2D_pos hqb hu_ne hv_ne huy hvy hpos).le
    · have hq_not_seg : q ∉ segment ℝ u v := by
        intro hm
        rcases mem_segment_iff_open_or_end.mp hm with hop | hqu | hqv
        · have ho := hC_open ⟨(k + r) % C.length, Nat.mod_lt _ (by omega)⟩
          rw [← h1, ← h2] at ho
          exact Set.disjoint_left.mp ho hop (Finset.mem_coe.mpr (hC_get_mem a _))
        · exact hu_ne hqu.symm
        · exact hv_ne hqv.symm
      exact (polarParam_eq_of_orient2D_zero_of_notMem_segment hqb hu_ne hv_ne huy hvy
        h0.symm hq_not_seg).le
  have hmono : ∀ d (hd : b + d < C_rot.length),
      polarParam q b₀ (C_rot[b]'(by omega)) ≤ polarParam q b₀ (C_rot[b + d]'hd) := by
    intro d; induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hstep (b + d) hd (by omega))
  have hbc_param : polarParam q b₀ (C_rot[b]'(by omega)) ≤ polarParam q b₀ (C_rot[c]'hc') := by
    have h := hmono (c - b) (by omega)
    simpa [Nat.add_sub_cancel' hbc] using h
  by_contra hlt; push Not at hlt
  have hpos : 0 < orient2D q (C_rot[c]'hc') (C_rot[b]'(by omega)) := by
    rw [orient2D_swap_bc]; linarith
  have hb_ne : C_rot[b]'(by omega) ≠ q := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
  have hc_ne : C_rot[c]'hc' ≠ q := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
  have hby : 0 ≤ orient2D q b₀ (C_rot[b]'(by omega)) :=
    hsupp_q _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hC_get_mem b _)))
  have hcy : 0 ≤ orient2D q b₀ (C_rot[c]'hc') :=
    hsupp_q _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hC_get_mem c _)))
  linarith [polarParam_lt_of_orient2D_pos hqb hc_ne hb_ne hcy hby hpos]

/-- Every hull-boundary edge `(u, v)` of `hullBoundaryCycle S` keeps every `x ∈ interiorPoints S`
strictly on its positive side (`0 < orient2D u v x`). -/
theorem orient2D_hullBoundaryCycle_edge_pos_of_interior
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (i : Fin (hullBoundaryCycle S).length)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interiorPoints S) :
    0 < orient2D (polyOfList (hullBoundaryCycle S) i)
      (polyOfList (hullBoundaryCycle S) (finRotate (hullBoundaryCycle S).length i)) x := by
  let C := hullBoundaryCycle S
  let u := polyOfList C i
  let v := polyOfList C (finRotate C.length i)
  have hge : 0 ≤ orient2D u v x :=
    (hullBoundaryCycle_edge_spec hnc i).1 x
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_interiorPoints_iff.mp hx).1))
  rcases lt_or_eq_of_le hge with hpos | h0
  · exact hpos
  · exfalso
    have huv : u ≠ v := by
      intro h; dsimp only [u, v] at h; rw [polyOfList_apply, polyOfList_apply] at h
      have := (List.Nodup.getElem_inj_iff (nodup_hullBoundaryCycle hnc)).mp h
      have hClen3 : 3 ≤ (hullBoundaryCycle S).length := three_le_length_hullBoundaryCycle hnc
      exact finRotate_ne_self (by omega) i (Fin.ext this).symm
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x (mem_interiorPoints_iff.mp hx).2
    obtain ⟨z, hz_ball, hz_lt⟩ := exists_neg_orient2D_in_ball (x := x) huv hr
    have hz_ge := (hullBoundaryCycle_edge_spec hnc i).1 z (interior_subset (hball hz_ball))
    linarith

private theorem mem_interior_convexHull_of_openSegment_twoSides
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p m u v q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hm : m ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hu : u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hv : v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hq : q ∈ openSegment ℝ p m) (hor_u : orient2D p m u < 0) (hor_v : 0 < orient2D p m v) :
    q ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rcases hq with ⟨a₀, b₀, ha₀, hb₀, hab₀, hq_eq⟩
  have hpmv : orient2D p m v ≠ 0 := hor_v.ne'
  have hpmu : orient2D p m u ≠ 0 := hor_u.ne
  have htri_int : ∀ (w : EuclideanSpace ℝ (Fin 2)), orient2D p m w ≠ 0 →
      w ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) →
      (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • w ∈
        interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro w hpmw hw
    let z := (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • w
    have hsub : convexHull ℝ ({p, m, w} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
      convexHull_min (fun y hy ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl <;> assumption) (convex_convexHull ℝ _)
    have hz_eq : z = (a₀ / 2) • p + (b₀ / 2) • m + (1 / 2 : ℝ) • w := by
      dsimp only [z]; rw [← hq_eq, smul_add, smul_smul, smul_smul]; ring_nf
    have hbw1 : baryWeight p m w z = a₀ / 2 := by
      rw [hz_eq, baryWeight_eq, orient2D_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [orient2D_eq] at hpmw
      field_simp [hpmw]
      have hb_eq : b₀ = 1 - a₀ := by linarith
      subst hb_eq; ring
    have hbw2 : baryWeight m w p z = b₀ / 2 := by
      rw [hz_eq, baryWeight_eq, orient2D_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hmw : orient2D m w p ≠ 0 := by rwa [orient2D_cyclic]
      rw [orient2D_eq] at hmw
      field_simp [hmw]
      have ha_eq : a₀ = 1 - b₀ := by linarith
      subst ha_eq; ring
    have hbw3 : baryWeight w p m z = 1 / 2 := by
      have hsum := baryWeight_sum hpmw z; linarith
    have hz_in : z ∈ interior (convexHull ℝ ({p, m, w} : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [mem_interior_convexHull_triple_iff hpmw]
      exact ⟨by linarith, by linarith, by linarith⟩
    exact interior_mono hsub hz_in
  have hz1_int := htri_int v hpmv hv
  have hz2_int := htri_int u hpmu hu
  let t := (-orient2D p m u) / (orient2D p m v - orient2D p m u)
  have hden : 0 < orient2D p m v - orient2D p m u := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  let z_mid := (1 - t) • ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • u) +
    t • ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • v)
  have hz_mid_int : z_mid ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (convex_convexHull ℝ _).interior hz2_int hz1_int (by linarith) ht0.le (by ring)
  have hor_zmid : orient2D p m z_mid = 0 := by
    have hor_q : orient2D p m q = 0 := by
      rw [← hq_eq, orient2D_combo p m p m hab₀, orient2D_self_outer, orient2D_self_right]; ring
    have hz_eq1 : orient2D p m ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • u) =
        (1 / 2 : ℝ) * orient2D p m u := by
      rw [orient2D_combo p m q u (by norm_num), hor_q]; ring
    have hz_eq2 : orient2D p m ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • v) =
        (1 / 2 : ℝ) * orient2D p m v := by
      rw [orient2D_combo p m q v (by norm_num), hor_q]; ring
    dsimp only [z_mid]
    rw [orient2D_combo p m _ _ (by ring), hz_eq1, hz_eq2]
    dsimp only [t]; field_simp [hden.ne']; ring
  have hpm_ne : p ≠ m := fun h ↦ hpmv (by rw [h, orient2D_self_left])
  have hD_pos : 0 < (m 0 - p 0) ^ 2 + (m 1 - p 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact hpm_ne (eq_of_coord_eq (by nlinarith) (by nlinarith)).symm
  let lam := (lineProj p m z_mid - lineProj p m q) / ((m 0 - p 0) ^ 2 + (m 1 - p 1) ^ 2)
  have hzmid_sub : z_mid - q = lam • (m - p) := by
    have hor_q : orient2D p m q = 0 := by
      rw [← hq_eq, orient2D_combo p m p m hab₀, orient2D_self_outer, orient2D_self_right]; ring
    have heq_coord : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 2),
        orient2D p m z₁ = 0 → orient2D p m z₂ = 0 →
        z₁ - z₂ = ((lineProj p m z₁ - lineProj p m z₂) /
          ((m 0 - p 0) ^ 2 + (m 1 - p 1) ^ 2)) • (m - p) := by
      intro z₁ z₂ h1 h2
      rw [orient2D_eq] at h1 h2
      apply eq_of_coord_eq <;>
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, lineProj_eq]
        field_simp [hD_pos.ne']
        first
        | linear_combination (m 1 - p 1) * (h2 - h1)
        | linear_combination -(m 0 - p 0) * (h2 - h1)
    exact heq_coord z_mid q hor_zmid hor_q
  let c := min a₀ b₀ / (|lam| + 1)
  have hc_pos : 0 < c := div_pos (lt_min ha₀ hb₀) (by positivity)
  have hclam : |c * lam| < min a₀ b₀ := by
    rw [abs_mul, abs_of_pos hc_pos]
    have h1 : |lam| < |lam| + 1 := by linarith
    have h2 : min a₀ b₀ / (|lam| + 1) * |lam| < min a₀ b₀ / (|lam| + 1) * (|lam| + 1) :=
      mul_lt_mul_of_pos_left h1 (div_pos (lt_min ha₀ hb₀) (by positivity))
    rwa [div_mul_cancel₀ _ (by positivity)] at h2
  have ha_w : 0 < a₀ + c * lam := by
    have := abs_lt.mp hclam; linarith [min_le_left a₀ b₀]
  have hb_w : 0 < b₀ - c * lam := by
    have := abs_lt.mp hclam; linarith [min_le_right a₀ b₀]
  let w_opp := (a₀ + c * lam) • p + (b₀ - c * lam) • m
  have hw_ch : w_opp ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_convexHull ℝ _) hp hm ha_w.le hb_w.le (by linarith)
  have h1c_pos : 0 < 1 + c := by linarith
  have hq_open : q ∈ openSegment ℝ z_mid w_opp := by
    refine ⟨c / (1 + c), 1 / (1 + c), by positivity, by positivity,
      by field_simp [h1c_pos.ne']; ring, ?_⟩
    have hw_sub : w_opp - q = -(c • (z_mid - q)) := by
      rw [hzmid_sub, smul_smul]
      dsimp only [w_opp]; rw [← hq_eq, add_smul, sub_smul, smul_sub]; abel
    apply eq_of_coord_eq <;>
    · have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hw_sub
      have hc1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hw_sub
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul] at hc0 hc1 ⊢
      field_simp [h1c_pos.ne']
      linarith
  exact openSegment_interior_subset_interior (convex_convexHull ℝ _) hz_mid_int hw_ch hq_open

private theorem convexHull_inter_line_subset_segment_of_twoSides
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q u v m : EuclideanSpace ℝ (Fin 2)}
    (hpH : p ∈ hullBoundaryPoints S) (hqH : q ∈ hullBoundaryPoints S) (hpq : p ≠ q)
    (hu : u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hv : v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (hor_u : orient2D p q u < 0) (hor_v : 0 < orient2D p q v)
    (hm : m ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) (hor_m : orient2D p q m = 0) :
    m ∈ segment ℝ p q := by
  have hp_ch : p ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hpH).1)
  have hq_ch : q ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hqH).1)
  have hD_pos : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact hpq (eq_of_coord_eq (by nlinarith) (by nlinarith)).symm
  let t := lineProj p q m / ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2)
  have hm_eq : m = (1 - t) • p + t • q := by
    rw [orient2D_eq] at hor_m
    apply eq_of_coord_eq <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t, lineProj_eq]
      field_simp [hD_pos.ne']
      first
      | linear_combination (q 1 - p 1) * (-hor_m)
      | linear_combination (q 0 - p 0) * hor_m
  by_cases ht0 : t < 0
  · exfalso
    have h1t : 0 < 1 - t := by linarith
    have hnt : 0 < -t := by linarith
    have hp_open : p ∈ openSegment ℝ m q := by
      refine ⟨1 / (1 - t), (-t) / (1 - t), div_pos zero_lt_one h1t, div_pos hnt h1t,
        by field_simp [h1t.ne']; ring, ?_⟩
      rw [hm_eq, smul_add, smul_smul, smul_smul]
      have h1 : 1 / (1 - t) * (1 - t) = 1 := by field_simp [h1t.ne']
      have h2 : 1 / (1 - t) * t + (-t) / (1 - t) = 0 := by field_simp [h1t.ne']; ring
      rw [h1, one_smul, add_assoc, ← add_smul, h2, zero_smul, add_zero]
    have hor_mq : ∀ z, orient2D m q z = (1 - t) * orient2D p q z := fun z ↦ by
      rw [hm_eq, orient2D_eq, orient2D_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hp_int := mem_interior_convexHull_of_openSegment_twoSides hm hq_ch hu hv hp_open
      (by rw [hor_mq]; nlinarith) (by rw [hor_mq]; nlinarith)
    exact (mem_hullBoundaryPoints_iff.mp hpH).2.2 hp_int
  · by_cases ht1 : 1 < t
    · exfalso
      have ht_pos : 0 < t := by linarith
      have ht1_pos : 0 < t - 1 := by linarith
      have hq_open : q ∈ openSegment ℝ p m := by
        refine ⟨(t - 1) / t, 1 / t, div_pos ht1_pos ht_pos, div_pos zero_lt_one ht_pos,
          by field_simp [ht_pos.ne']; ring, ?_⟩
        rw [hm_eq, smul_add, smul_smul, smul_smul]
        have h1 : (t - 1) / t + 1 / t * (1 - t) = 0 := by field_simp [ht_pos.ne']; ring
        have h2 : 1 / t * t = 1 := by field_simp [ht_pos.ne']
        rw [← add_assoc, ← add_smul, h1, zero_smul, zero_add, h2, one_smul]
      have hor_pm : ∀ z, orient2D p m z = t * orient2D p q z := fun z ↦ by
        rw [hm_eq, orient2D_eq, orient2D_eq]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hq_int := mem_interior_convexHull_of_openSegment_twoSides hp_ch hm hu hv hq_open
        (by rw [hor_pm]; nlinarith) (by rw [hor_pm]; nlinarith)
      exact (mem_hullBoundaryPoints_iff.mp hqH).2.2 hq_int
    · exact ⟨1 - t, t, by linarith, by linarith, by ring, hm_eq.symm⟩

private theorem centerMass_coord {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    (t.centerMass w z) k = (∑ i ∈ t, w i * z i k) / ∑ i ∈ t, w i := by
  rw [Finset.centerMass, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
      rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ih]

private theorem orient2D_centerMass_of_pos {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin 2)) (a b : EuclideanSpace ℝ (Fin 2))
    (hw : 0 < ∑ i ∈ t, w i) :
    orient2D a b (t.centerMass w z) = (∑ i ∈ t, w i * orient2D a b (z i)) / ∑ i ∈ t, w i := by
  let W := ∑ i ∈ t, w i
  have hW : W ≠ 0 := hw.ne'
  have hcm0 : (t.centerMass w z) 0 = (∑ i ∈ t, w i * z i 0) / W := centerMass_coord t w z 0
  have hcm1 : (t.centerMass w z) 1 = (∑ i ∈ t, w i * z i 1) / W := centerMass_coord t w z 1
  have hsub0 : (∑ i ∈ t, w i * z i 0) - W * a 0 = ∑ i ∈ t, w i * (z i 0 - a 0) := by
    rw [Finset.sum_congr rfl (fun i _ ↦ mul_sub (w i) (z i 0) (a 0)),
      Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsub1 : (∑ i ∈ t, w i * z i 1) - W * a 1 = ∑ i ∈ t, w i * (z i 1 - a 1) := by
    rw [Finset.sum_congr rfl (fun i _ ↦ mul_sub (w i) (z i 1) (a 1)),
      Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [orient2D_eq, hcm0, hcm1, eq_div_iff hW]
  have h1 : ((b 0 - a 0) * ((∑ i ∈ t, w i * z i 1) / W - a 1) -
      (b 1 - a 1) * ((∑ i ∈ t, w i * z i 0) / W - a 0)) * W =
      (b 0 - a 0) * ((∑ i ∈ t, w i * z i 1) - W * a 1) -
      (b 1 - a 1) * ((∑ i ∈ t, w i * z i 0) - W * a 0) := by
    have h0 := div_mul_cancel₀ (∑ i ∈ t, w i * z i 0) hW
    have h1' := div_mul_cancel₀ (∑ i ∈ t, w i * z i 1) hW
    linear_combination (b 0 - a 0) * h1' - (b 1 - a 1) * h0
  rw [h1, hsub0, hsub1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [orient2D_eq]; ring

private theorem orient2D_eq_zero_of_collinear_points {p q e₁ e₂ z : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) (he1 : orient2D p q e₁ = 0) (he2 : orient2D p q e₂ = 0)
    (hz : orient2D p q z = 0) : orient2D e₁ e₂ z = 0 := by
  have hD : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
    by_contra hle; push Not at hle
    exact hpq (eq_of_coord_eq (by nlinarith) (by nlinarith)).symm
  have hmul : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * orient2D e₁ e₂ z = 0 := by
    rw [orient2D_eq] at he1 he2 hz ⊢
    linear_combination
      ((q 0 - p 0) * (z 0 - e₂ 0) + (q 1 - p 1) * (z 1 - e₂ 1)) * he1 +
      ((q 0 - p 0) * (e₁ 0 - z 0) + (q 1 - p 1) * (e₁ 1 - z 1)) * he2 +
      ((q 0 - p 0) * (e₂ 0 - e₁ 0) + (q 1 - p 1) * (e₂ 1 - e₁ 1)) * hz
  exact (mul_eq_zero.mp hmul).resolve_left hD.ne'

/-- Key chord separation: for `C_rot = (hullBoundaryCycle S).rotate rot`, any chord `(C_rot[j],
C_rot[k])` with `0 ≤ j < k ≤ L < C_rot.length` and `(j, k) ≠ (0, L)` keeps every interior point
`x ∈ interiorPoints S` with `0 ≤ orient2D C_rot[0] C_rot[L] x` strictly on its positive side
(`0 < orient2D C_rot[j] C_rot[k] x`). -/
private theorem orient2D_chord_pos_of_interior_and_sep {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (rot : ℕ) {j k L : ℕ} (hjk : j < k) (hkL : k ≤ L)
    (hL : L < ((hullBoundaryCycle S).rotate rot).length) (hnot_both : 0 < j ∨ k < L)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interiorPoints S)
    (hx_sep : (0 : ℝ) ≤ orient2D (((hullBoundaryCycle S).rotate rot)[0]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[L]'hL) x) :
    (0 : ℝ) < orient2D (((hullBoundaryCycle S).rotate rot)[j]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[k]'(by omega)) x := by
  classical
  let C := hullBoundaryCycle S
  let C_rot := C.rotate rot
  have hlen : C_rot.length = C.length := List.length_rotate C rot
  have hL' : L < C_rot.length := hL
  have hCrot_nd : C_rot.Nodup := List.nodup_rotate.mpr (nodup_hullBoundaryCycle hnc)
  let e₁ := C_rot[0]'(by omega)
  let e₂ := C_rot[L]'hL'
  have hx_sep' : 0 ≤ orient2D e₁ e₂ x := hx_sep
  let p := C_rot[j]'(by omega)
  let q := C_rot[k]'(by omega)
  have he12 : e₁ ≠ e₂ := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
  have hpq : p ≠ q := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
  have hget_H : ∀ t (ht : t < C_rot.length), C_rot[t]'ht ∈ hullBoundaryPoints S := fun t ht ↦
    (mem_hullBoundaryCycle_iff hnc).mp (List.mem_rotate.mp (List.getElem_mem ht))
  have hT_eq : C_rot.toFinset = hullBoundaryPoints S := by
    ext z; rw [List.mem_toFinset, List.mem_rotate, mem_hullBoundaryCycle_iff hnc]
  have hch_eq : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) =
      convexHull ℝ (C_rot.toFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hT_eq]
    refine Subset.antisymm ?_ (convexHull_mono (fun z hz ↦
      Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp (Finset.mem_coe.mp hz)).1))
    rw [← convexHull_hullVertices_eq S]
    exact convexHull_mono (Finset.coe_subset.mpr (hullVertices_subset_hullBoundaryPoints S))
  have hno_mid_on_e : ∀ t (ht : t < C_rot.length), 0 < t → t < L →
      orient2D e₁ e₂ x = 0 → orient2D e₁ e₂ (C_rot[t]'ht) = 0 → False := by
    intro t ht ht0 htL hxe0 hte0
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x (mem_interiorPoints_iff.mp hx).2
    obtain ⟨u_e, hu_ball, hu_lt⟩ := exists_neg_orient2D_in_ball (x := x) he12 hr
    obtain ⟨v_e, hv_ball, hv_lt⟩ := exists_neg_orient2D_in_ball (x := x) he12.symm hr
    have hv_gt : 0 < orient2D e₁ e₂ v_e := by
      have : orient2D e₂ e₁ v_e = -orient2D e₁ e₂ v_e := by rw [orient2D_eq, orient2D_eq]; ring
      have : orient2D e₂ e₁ x = -orient2D e₁ e₂ x := by rw [orient2D_eq, orient2D_eq]; ring
      linarith
    have hseg := convexHull_inter_line_subset_segment_of_twoSides (hget_H 0 _) (hget_H L _) he12
      (interior_subset (hball hu_ball)) (interior_subset (hball hv_ball)) (by linarith) hv_gt
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp (hget_H t ht)).1))
      hte0
    have hne1 : C_rot[t]'ht ≠ e₁ := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
    have hne2 : C_rot[t]'ht ≠ e₂ := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
    have hop : C_rot[t]'ht ∈ openSegment ℝ e₁ e₂ :=
      (mem_segment_iff_open_or_end.mp hseg).resolve_right (by rintro (h | h) <;> contradiction)
    have hint := mem_interior_convexHull_of_openSegment_twoSides
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp (hget_H 0 _)).1))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp (hget_H L _)).1))
      (interior_subset (hball hu_ball)) (interior_subset (hball hv_ball)) hop (by linarith) hv_gt
    exact (mem_hullBoundaryPoints_iff.mp (hget_H t ht)).2.2 hint
  have hge_out : ∀ t (ht : t < C_rot.length), (t ≤ j ∨ k ≤ t) →
      0 ≤ orient2D p q (C_rot[t]'ht) := by
    intro t ht hside
    rcases hside with h1 | h2
    · have h := hullBoundaryCycle_rotate_orient2D_nonneg hnc rot h1 hjk.le (by omega)
      have hcyc : orient2D p q (C_rot[t]'ht) = orient2D (C_rot[t]'ht) p q := by
        rw [orient2D_eq, orient2D_eq]; ring
      linarith
    · exact hullBoundaryCycle_rotate_orient2D_nonneg hnc rot hjk.le h2 ht
  have he_le_arc : ∀ t (ht : t < C_rot.length), t ≤ L → orient2D e₁ e₂ (C_rot[t]'ht) ≤ 0 := by
    intro t ht htL
    have h := hullBoundaryCycle_rotate_orient2D_nonneg hnc rot (Nat.zero_le t) htL hL'
    have hsw : orient2D e₁ e₂ (C_rot[t]'ht) = -orient2D e₁ (C_rot[t]'ht) e₂ := by
      rw [orient2D_swap_bc]
    linarith
  have hnonneg : 0 ≤ orient2D p q x := by
    by_contra hlt_x; push Not at hlt_x
    have hx_ch : x ∈ convexHull ℝ (C_rot.toFinset : Set (EuclideanSpace ℝ (Fin 2))) :=
      hch_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_interiorPoints_iff.mp hx).1)
    rw [Finset.convexHull_eq] at hx_ch
    obtain ⟨w, hw_nn, hw_sum, hcm_x⟩ := hx_ch
    let U := C_rot.toFinset.filter (fun y ↦ orient2D p q y < 0)
    let V := C_rot.toFinset.filter (fun y ↦ 0 ≤ orient2D p q y)
    have hUV_disj : Disjoint U V := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      linarith [(Finset.mem_filter.mp hy1).2, (Finset.mem_filter.mp hy2).2]
    have hUV_un : U ∪ V = C_rot.toFinset := by
      ext y; simp only [U, V, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases lt_or_ge (orient2D p q y) 0 with hlt | hge
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hge⟩
    have hU_idx : ∀ y ∈ U, ∃ t, ∃ ht : t < C_rot.length, j < t ∧ t < k ∧ C_rot[t]'ht = y := by
      intro y hy
      obtain ⟨hyT, hylt⟩ := Finset.mem_filter.mp hy
      obtain ⟨t, ht, hteq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hyT)
      have hnot : ¬(t ≤ j ∨ k ≤ t) := fun hside ↦ by
        have := hge_out t ht hside; rw [hteq] at this; linarith
      exact ⟨t, ht, by omega, by omega, hteq⟩
    have hU_e_le : ∀ y ∈ U, orient2D e₁ e₂ y ≤ 0 := fun y hy ↦ by
      obtain ⟨t, ht, _, htk, rfl⟩ := hU_idx y hy
      exact he_le_arc t ht (by omega)
    let WU := ∑ y ∈ U, w y
    let WV := ∑ y ∈ V, w y
    have hW_sum : WU + WV = 1 := by
      dsimp only [WU, WV]; rw [← Finset.sum_union hUV_disj, hUV_un]; exact hw_sum
    have hWU_nn : 0 ≤ WU := Finset.sum_nonneg fun y hy ↦ hw_nn y (Finset.mem_filter.mp hy).1
    have hWV_nn : 0 ≤ WV := Finset.sum_nonneg fun y hy ↦ hw_nn y (Finset.mem_filter.mp hy).1
    have hw_sum_pos : 0 < ∑ y ∈ C_rot.toFinset, w y := by linarith
    have hor_x_split : orient2D p q x =
        (∑ y ∈ U, w y * orient2D p q y) + (∑ y ∈ V, w y * orient2D p q y) := by
      rw [← hcm_x, orient2D_centerMass_of_pos _ _ _ _ _ hw_sum_pos, hw_sum, div_one,
        ← hUV_un, Finset.sum_union hUV_disj]; rfl
    have hWU_pos : 0 < WU := by
      rcases eq_or_lt_of_le hWU_nn with h0 | hpos
      · exfalso
        have hU0 : ∑ y ∈ U, w y * orient2D p q y = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hwy0 : w y = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
              hw_nn z (Finset.mem_filter.mp hz).1).mp h0.symm y hy
          rw [hwy0, zero_mul]
        have hV_nn : 0 ≤ ∑ y ∈ V, w y * orient2D p q y :=
          Finset.sum_nonneg fun y hy ↦
            mul_nonneg (hw_nn y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2
        linarith
      · exact hpos
    let u := U.centerMass w id
    have hu_ch : u ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [hch_eq]
      exact (convex_convexHull ℝ _).centerMass_mem
        (fun y hy ↦ hw_nn y (Finset.mem_filter.mp hy).1) hWU_pos
        (fun y hy ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1))
    have hu_pq_neg : orient2D p q u < 0 := by
      rw [orient2D_centerMass_of_pos _ _ _ _ _ hWU_pos]
      have hV_nn : 0 ≤ ∑ y ∈ V, w y * orient2D p q y :=
        Finset.sum_nonneg fun y hy ↦
          mul_nonneg (hw_nn y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2
      have hU_neg : ∑ i ∈ U, w i * orient2D p q (id i) < 0 := by
        change ∑ i ∈ U, w i * orient2D p q i < 0; linarith
      exact div_neg_of_neg_of_pos hU_neg hWU_pos
    have hu_e_le : orient2D e₁ e₂ u ≤ 0 := by
      rw [orient2D_centerMass_of_pos _ _ _ _ _ hWU_pos]
      exact div_nonpos_of_nonpos_of_nonneg
        (Finset.sum_nonpos fun y hy ↦
          mul_nonpos_of_nonneg_of_nonpos (hw_nn y (Finset.mem_filter.mp hy).1) (hU_e_le y hy))
        hWU_pos.le
    have hcontra_u0 : orient2D e₁ e₂ x = 0 → orient2D e₁ e₂ u = 0 → False := by
      intro hxe0 hue0
      rw [orient2D_centerMass_of_pos _ _ _ _ _ hWU_pos, div_eq_zero_iff] at hue0
      have h0 : ∑ i ∈ U, w i * orient2D e₁ e₂ i = 0 := hue0.resolve_right hWU_pos.ne'
      have hsum0 : ∑ y ∈ U, w y * (-orient2D e₁ e₂ y) = 0 := by
        simp only [mul_neg, Finset.sum_neg_distrib, h0, neg_zero]
      obtain ⟨y, hyU, hwy_pos⟩ : ∃ y ∈ U, 0 < w y := by
        by_contra hall; push Not at hall
        have hw0 : WU = 0 := Finset.sum_eq_zero fun y hy ↦
          le_antisymm (hall y hy) (hw_nn y (Finset.mem_filter.mp hy).1)
        linarith
      have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
        mul_nonneg (hw_nn z (Finset.mem_filter.mp hz).1)
          (by linarith [hU_e_le z hz])).mp hsum0 y hyU
      have hye0 : orient2D e₁ e₂ y = 0 := by nlinarith
      obtain ⟨t, ht, hjt, htk, rfl⟩ := hU_idx y hyU
      exact hno_mid_on_e t ht (by omega) (by omega) hxe0 hye0
    rcases eq_or_lt_of_le hWV_nn with hWV0 | hWV_pos
    · have hx_eq_u : x = u := by
        have hV0 : ∀ y ∈ V, w y = 0 := fun y hy ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
            hw_nn z (Finset.mem_filter.mp hz).1).mp hWV0.symm y hy
        have hWU1 : WU = 1 := by linarith
        have hsumV0 : ∑ y ∈ V, w y • id y = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by rw [hV0 y hy, zero_smul]
        rw [← hcm_x, Finset.centerMass, hw_sum, inv_one, one_smul, ← hUV_un,
          Finset.sum_union hUV_disj, hsumV0, add_zero]
        change _ = WU⁻¹ • _
        rw [hWU1, inv_one, one_smul]
      have hxe0 : orient2D e₁ e₂ x = 0 := le_antisymm (hx_eq_u ▸ hu_e_le) hx_sep'
      exact hcontra_u0 hxe0 (hx_eq_u ▸ hxe0)
    · let v := V.centerMass w id
      have hv_ch : v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [hch_eq]
        exact (convex_convexHull ℝ _).centerMass_mem
          (fun y hy ↦ hw_nn y (Finset.mem_filter.mp hy).1) hWV_pos
          (fun y hy ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1))
      have hx_combo : x = WU • u + WV • v := by
        rw [← hcm_x, Finset.centerMass, hw_sum, inv_one, one_smul, ← hUV_un,
          Finset.sum_union hUV_disj]
        have hU_eq : WU • u = ∑ i ∈ U, w i • id i := by
          dsimp only [u, WU, Finset.centerMass]
          rw [smul_smul, mul_inv_cancel₀ hWU_pos.ne', one_smul]
        have hV_eq : WV • v = ∑ i ∈ V, w i • id i := by
          dsimp only [v, WV, Finset.centerMass]
          rw [smul_smul, mul_inv_cancel₀ hWV_pos.ne', one_smul]
        rw [hU_eq, hV_eq]
      have hv_pq_nn : 0 ≤ orient2D p q v := by
        rw [orient2D_centerMass_of_pos _ _ _ _ _ hWV_pos]
        exact div_nonneg (Finset.sum_nonneg fun y hy ↦
          mul_nonneg (hw_nn y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2) hWV_pos.le
      let lam := (-orient2D p q u) / (orient2D p q v - orient2D p q u)
      have hden : 0 < orient2D p q v - orient2D p q u := by linarith
      have hlam_pos : 0 < lam := div_pos (by linarith) hden
      have hlam_le1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
      let m := (1 - lam) • u + lam • v
      have hm_ch : m ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
        (convex_convexHull ℝ _) hu_ch hv_ch (by linarith) hlam_pos.le (by ring)
      have hm_pq0 : orient2D p q m = 0 := by
        dsimp only [m]; rw [orient2D_combo p q u v (by ring)]
        dsimp only [lam]; field_simp [hden.ne']; ring
      have hWV_lt_lam : WV < lam := by
        rw [lt_div_iff₀ hden]
        have h1 : orient2D p q x = WU * orient2D p q u + WV * orient2D p q v := by
          rw [hx_combo, orient2D_combo p q u v hW_sum]
        have h2 : WU = 1 - WV := by linarith
        rw [h2] at h1; nlinarith
      by_cases hme_le : orient2D e₁ e₂ m ≤ 0
      · have hxe_eq : orient2D e₁ e₂ x =
            (1 - WV / lam) * orient2D e₁ e₂ u + (WV / lam) * orient2D e₁ e₂ m := by
          have h1 : orient2D e₁ e₂ x = WU * orient2D e₁ e₂ u + WV * orient2D e₁ e₂ v := by
            rw [hx_combo, orient2D_combo e₁ e₂ u v hW_sum]
          have h2 : orient2D e₁ e₂ m = (1 - lam) * orient2D e₁ e₂ u + lam * orient2D e₁ e₂ v := by
            dsimp only [m]; rw [orient2D_combo e₁ e₂ u v (by ring)]
          have h3 : WU = 1 - WV := by linarith
          rw [h1, h2, h3]; field_simp [hlam_pos.ne']; ring
        have hfrac_lt1 : WV / lam < 1 := (div_lt_one hlam_pos).mpr hWV_lt_lam
        have hxe0 : orient2D e₁ e₂ x = 0 := by
          have : orient2D e₁ e₂ x ≤ 0 := by nlinarith [div_pos hWV_pos hlam_pos]
          linarith
        have hue0 : orient2D e₁ e₂ u = 0 := by nlinarith [div_pos hWV_pos hlam_pos]
        exact hcontra_u0 hxe0 hue0
      · push Not at hme_le
        have hm_not_seg : m ∉ segment ℝ p q := by
          rintro ⟨a, b, ha, hb, hab, hcomb⟩
          have hp_le := he_le_arc j (by omega) (by omega)
          have hq_le := he_le_arc k (by omega) hkL
          have : orient2D e₁ e₂ m ≤ 0 := by
            rw [← hcomb, orient2D_combo e₁ e₂ p q hab]; nlinarith
          linarith
        rcases eq_or_lt_of_le hv_pq_nn with hv0 | hv_pos
        · by_cases hex_pos : ∃ y ∈ C_rot.toFinset, 0 < orient2D p q y
          · obtain ⟨y, hyT, hy_pos⟩ := hex_pos
            have hy_ch : y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) :=
              hch_eq ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hyT)
            exact hm_not_seg (convexHull_inter_line_subset_segment_of_twoSides
              (hget_H j (by omega)) (hget_H k (by omega)) hpq hu_ch hy_ch hu_pq_neg hy_pos
              hm_ch hm_pq0)
          · push Not at hex_pos
            have he1_0 : orient2D p q e₁ = 0 :=
              le_antisymm (hex_pos e₁ (List.mem_toFinset.mpr (List.getElem_mem _)))
                (hge_out 0 (by omega) (Or.inl (Nat.zero_le j)))
            have he2_0 : orient2D p q e₂ = 0 :=
              le_antisymm (hex_pos e₂ (List.mem_toFinset.mpr (List.getElem_mem _)))
                (hge_out L hL' (Or.inr hkL))
            linarith [orient2D_eq_zero_of_collinear_points hpq he1_0 he2_0 hm_pq0]
        · exact hm_not_seg (convexHull_inter_line_subset_segment_of_twoSides
            (hget_H j (by omega)) (hget_H k (by omega)) hpq hu_ch hv_ch hu_pq_neg hv_pos
            hm_ch hm_pq0)
  rcases lt_or_eq_of_le hnonneg with hpos | h0
  · exact hpos
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x (mem_interiorPoints_iff.mp hx).2
    obtain ⟨u_p, hu_ball, hu_lt⟩ := exists_neg_orient2D_in_ball (x := x) hpq hr
    obtain ⟨v_p, hv_ball, hv_lt⟩ := exists_neg_orient2D_in_ball (x := x) hpq.symm hr
    have hv_gt : 0 < orient2D p q v_p := by
      have : orient2D q p v_p = -orient2D p q v_p := by rw [orient2D_eq, orient2D_eq]; ring
      have : orient2D q p x = -orient2D p q x := by rw [orient2D_eq, orient2D_eq]; ring
      linarith
    have hx_seg := convexHull_inter_line_subset_segment_of_twoSides
      (hget_H j (by omega)) (hget_H k (by omega)) hpq
      (interior_subset (hball hu_ball)) (interior_subset (hball hv_ball)) (by linarith) hv_gt
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_interiorPoints_iff.mp hx).1)) h0.symm
    have hxp : x ≠ p := fun h ↦
      (mem_hullBoundaryPoints_iff.mp (hget_H j (by omega))).2.2
        (h ▸ (mem_interiorPoints_iff.mp hx).2)
    have hxq : x ≠ q := fun h ↦
      (mem_hullBoundaryPoints_iff.mp (hget_H k (by omega))).2.2
        (h ▸ (mem_interiorPoints_iff.mp hx).2)
    have hx_open : x ∈ openSegment ℝ p q :=
      (mem_segment_iff_open_or_end.mp hx_seg).resolve_right (by rintro (h | h) <;> contradiction)
    rcases hx_open with ⟨a, b, ha, hb, hab, hcomb⟩
    have hp_le := he_le_arc j (by omega) (by omega)
    have hq_le := he_le_arc k (by omega) hkL
    have hx_e0 : orient2D e₁ e₂ x = 0 := by
      have : orient2D e₁ e₂ x ≤ 0 := by rw [← hcomb, orient2D_combo e₁ e₂ p q hab]; nlinarith
      linarith
    have hp_e0 : orient2D e₁ e₂ p = 0 := by
      rw [← hcomb, orient2D_combo e₁ e₂ p q hab] at hx_e0; nlinarith
    have hq_e0 : orient2D e₁ e₂ q = 0 := by
      rw [← hcomb, orient2D_combo e₁ e₂ p q hab] at hx_e0; nlinarith
    rcases hnot_both with hj0 | hkL_lt
    · exact hno_mid_on_e j (by omega) hj0 (by omega) hx_e0 hp_e0
    · exact hno_mid_on_e k (by omega) (by omega) hkL_lt hx_e0 hq_e0

/-! ### 3. Midpoint-Pivot Radial Slope Separation for Collinear and Non-Collinear Hull Arcs -/

private theorem lineProj_strict_mono_of_collinear_simple {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) {L : List (EuclideanSpace ℝ (Fin 2))}
    (hL_nd : L.Nodup) (hL_line : ∀ x ∈ L, orient2D a b x = 0)
    (hL_nc : ∀ (t : ℕ) (ht : t + 2 < L.length),
      SegmentsNoncrossing (L[t]'(by omega)) (L[t + 1]'(by omega))
        (L[t + 1]'(by omega)) (L[t + 2]'ht))
    (h2 : 2 ≤ L.length) (hstep0 : lineProj a b (L[0]'(by omega)) < lineProj a b (L[1]'(by omega))) :
    ∀ t (ht : t + 1 < L.length),
      lineProj a b (L[t]'(by omega)) < lineProj a b (L[t + 1]'ht) := by
  intro t; induction t with
  | zero => intro _; exact hstep0
  | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      let x₀ := L[t]'(by omega)
      let x₁ := L[t + 1]'(by omega)
      let x₂ := L[t + 2]'ht
      have hne02 : x₀ ≠ x₂ := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hL_nd).mp h; omega
      have hne12 : x₁ ≠ x₂ := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hL_nd).mp h; omega
      by_contra hle; push Not at hle
      have hlt21 : lineProj a b x₂ < lineProj a b x₁ :=
        lt_of_le_of_ne hle fun heq ↦ hne12 (eq_of_orient2D_zero_of_lineProj_eq hab
          (hL_line _ (List.getElem_mem _)) (hL_line _ (List.getElem_mem _)) heq).symm
      have hnc := hL_nc t ht
      have hmem_seg_of_proj : ∀ u v w : EuclideanSpace ℝ (Fin 2),
          orient2D a b u = 0 → orient2D a b v = 0 → orient2D a b w = 0 →
          lineProj a b u < lineProj a b w → lineProj a b w < lineProj a b v →
          w ∈ openSegment ℝ u v := by
        intro u v w hu hv hw h1 h2
        let s := (lineProj a b w - lineProj a b u) / (lineProj a b v - lineProj a b u)
        have hd : 0 < lineProj a b v - lineProj a b u := by linarith
        refine ⟨1 - s, s, by rw [sub_pos, div_lt_one hd]; linarith, div_pos (by linarith) hd,
          by ring, ?_⟩
        refine eq_of_orient2D_zero_of_lineProj_eq hab
          (by rw [orient2D_combo a b u v (by ring), hu, hv]; ring) hw ?_
        rw [lineProj_combo a b u v (by ring)]; dsimp only [s]; field_simp [hd.ne']; ring
      rcases lt_or_gt_of_ne (fun heq ↦ hne02 (eq_of_orient2D_zero_of_lineProj_eq hab
          (hL_line _ (List.getElem_mem _)) (hL_line _ (List.getElem_mem _)) heq)) with h02 | h20
      · have hw : x₂ ∈ openSegment ℝ x₀ x₁ := hmem_seg_of_proj x₀ x₁ x₂
          (hL_line _ (List.getElem_mem _)) (hL_line _ (List.getElem_mem _))
          (hL_line _ (List.getElem_mem _)) h02 hlt21
        have hmem := (segmentsNoncrossing_iff.mp hnc)
          ⟨openSegment_subset_segment ℝ _ _ hw, right_mem_segment ℝ _ _⟩
        rcases hmem.1 with h | h
        · exact hne02 h.symm
        · exact hne12 h.symm
      · have hw : x₀ ∈ openSegment ℝ x₂ x₁ := hmem_seg_of_proj x₂ x₁ x₀
          (hL_line _ (List.getElem_mem _)) (hL_line _ (List.getElem_mem _))
          (hL_line _ (List.getElem_mem _)) h20 hprev
        have hmem := (segmentsNoncrossing_iff.mp hnc)
          ⟨left_mem_segment ℝ _ _, segment_symm ℝ x₂ x₁ ▸ openSegment_subset_segment ℝ _ _ hw⟩
        rcases hmem.2 with h | h
        · have := (List.Nodup.getElem_inj_iff hL_nd).mp h; omega
        · exact hne02 h

private theorem list_strict_mono_of_adj {α : Type*} (L : List α) (f : α → ℝ)
    (hstep : ∀ t (ht : t + 1 < L.length), f (L[t]'(by omega)) < f (L[t + 1]'ht)) :
    ∀ p₁ p₂, (h12 : p₁ < p₂) → (hp₂ : p₂ < L.length) →
      f (L[p₁]'(by omega)) < f (L[p₂]'hp₂) := by
  intro p₁ p₂ h12 hp₂
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h12
  induction d with
  | zero => exact hstep p₁ hp₂
  | succ d ih => exact (ih (by omega) (by omega)).trans (hstep (p₁ + d + 1) (by omega))

private theorem orient2D_collinear_scale {a b u v z : EuclideanSpace ℝ (Fin 2)}
    (hu : orient2D a b u = 0) (hv : orient2D a b v = 0) :
    ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) * orient2D u v z =
      (lineProj a b v - lineProj a b u) * orient2D a b z := by
  rw [orient2D_eq] at hu hv ⊢
  rw [lineProj_eq, lineProj_eq, orient2D_eq]
  linear_combination
    ((b 0 - a 0) * (z 0 - v 0) + (b 1 - a 1) * (z 1 - v 1)) * hu +
    ((b 0 - a 0) * (u 0 - z 0) + (b 1 - a 1) * (u 1 - z 1)) * hv

private theorem take_rotate_segmentsNoncrossing {C_rot : List (EuclideanSpace ℝ (Fin 2))}
    (hCrot_list : IsSimplePolygonList C_rot) (r₀ m : ℕ) (hm : m ≤ C_rot.length) :
    ∀ (t : ℕ) (ht : t + 2 < ((C_rot.rotate r₀).take m).length),
      SegmentsNoncrossing (((C_rot.rotate r₀).take m)[t]'(by omega))
        (((C_rot.rotate r₀).take m)[t + 1]'(by omega))
        (((C_rot.rotate r₀).take m)[t + 1]'(by omega))
        (((C_rot.rotate r₀).take m)[t + 2]'ht) := by
  intro t ht
  have hCr_len : (C_rot.rotate r₀).length = C_rot.length := List.length_rotate C_rot r₀
  have hmlen : ((C_rot.rotate r₀).take m).length = m := by rw [List.length_take, hCr_len]; omega
  have ht_lt : t + 2 < m := by omega
  have hCr_simp : IsSimplePolygonList (C_rot.rotate r₀) :=
    (isSimplePolygonList_rotate_iff C_rot r₀).mpr hCrot_list
  have hnc_edge := hCr_simp.segmentsNoncrossing
    (i := ⟨t, by omega⟩) (j := ⟨t + 1, by omega⟩) (fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega)
  have hr1 : (finRotate (C_rot.rotate r₀).length ⟨t, by omega⟩).1 = t + 1 := by
    rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
  have hr2 : (finRotate (C_rot.rotate r₀).length ⟨t + 1, by omega⟩).1 = t + 2 := by
    rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
  simp only [polyOfList_apply, hr1, hr2] at hnc_edge
  simpa only [List.getElem_take] using hnc_edge

private theorem sq_sub_add_sq_sub_pos {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
  by_contra hle; push Not at hle
  exact hab (eq_of_coord_eq (by nlinarith) (by nlinarith)).symm

private theorem left_arc_collinear_contra {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (rot L idx j : ℕ) (hidx_L : idx + 1 < L)
    (hL : L < ((hullBoundaryCycle S).rotate rot).length) (hj_lt : j < idx)
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (hx₀_sep : (0 : ℝ) ≤ orient2D (((hullBoundaryCycle S).rotate rot)[0]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[L]'hL) x₀)
    (hx₀_ab : (0 : ℝ) < orient2D (((hullBoundaryCycle S).rotate rot)[idx]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega)) x₀)
    (hsupp_ab : ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
      (0 : ℝ) ≤ orient2D (((hullBoundaryCycle S).rotate rot)[idx]'(by omega))
        (((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega)) z)
    (h0 : orient2D (((hullBoundaryCycle S).rotate rot)[idx]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[j]'(by omega)) = 0)
    (hgt_b : ((((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega)) 0 -
        (((hullBoundaryCycle S).rotate rot)[idx]'(by omega)) 0) ^ 2 +
      ((((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega)) 1 -
        (((hullBoundaryCycle S).rotate rot)[idx]'(by omega)) 1) ^ 2 <
      lineProj (((hullBoundaryCycle S).rotate rot)[idx]'(by omega))
        (((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega))
        (((hullBoundaryCycle S).rotate rot)[j]'(by omega))) : False := by
  let C := hullBoundaryCycle S
  let C_rot := C.rotate rot
  have hlen : C_rot.length = C.length := List.length_rotate C rot
  have hL' : L < C_rot.length := hL
  rcases isSimplePolygonSeq_iff.mp (isSimplePolygonSeq_hullBoundaryCycle hnc) with
    ⟨hC_len3, hC_nd, hC_mem, hC_sr, _⟩
  have hCrot_nd : C_rot.Nodup := List.nodup_rotate.mpr hC_nd
  have hCrot_list : IsSimplePolygonList C_rot :=
    (isSimplePolygonList_rotate_iff C rot).mpr
      (isSimplePolygonList_iff.mpr ⟨hC_len3, hC_nd, hC_sr⟩)
  let a := C_rot[idx]'(by omega)
  let b := C_rot[idx + 1]'(by omega)
  have hab : a ≠ b := fun h ↦ by have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
  have hD_pos : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := sq_sub_add_sq_sub_pos hab
  have hlp_a : lineProj a b a = 0 := by rw [lineProj_eq]; ring
  have hlp_b : lineProj a b b = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by rw [lineProj_eq]; ring
  let D := C_rot.rotate idx
  have hD_len : D.length = C_rot.length := List.length_rotate C_rot idx
  let m_arc := C_rot.length - idx + j + 1
  have hm_eq : m_arc = C_rot.length - idx + j + 1 := rfl
  let L_arc := D.take m_arc
  have hL_len : L_arc.length = m_arc := by rw [List.length_take, hD_len]; omega
  have hD_0 : D[0]'(by omega) = a := by
    simp only [D, a, List.getElem_rotate, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : idx < C_rot.length)]
  have hD_1 : D[1]'(by omega) = b := by
    simp only [D, b, List.getElem_rotate]
    congr 1; rw [add_comm, Nat.mod_eq_of_lt (by omega)]
  have hD_j : D[m_arc - 1]'(by omega) = C_rot[j]'(by omega) := by
    simp only [D, List.getElem_rotate]
    congr 1
    rw [show m_arc - 1 + idx = j + C_rot.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hL_line : ∀ x ∈ L_arc, orient2D a b x = 0 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_take]
    have ht_m : t < m_arc := by omega
    have hge : 0 ≤ orient2D a b (D[t]'(by omega)) := hsupp_ab (D[t]'(by omega))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr
        (hC_mem _ (List.mem_rotate.mp (List.mem_rotate.mp (List.getElem_mem _))))))
    have hrot_eq : D[t]'(by omega) =
        (C_rot.rotate j)[(idx - j + t) % C_rot.length]'(by
          rw [List.length_rotate C_rot j]
          exact Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le L) hL')) := by
      simp only [D, List.getElem_rotate]
      congr 1
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hlt_ord : idx - j + t ≤ C_rot.length := by omega
    rcases eq_or_lt_of_le hlt_ord with heq_last | hlt_strict
    · have ht_eq : t = m_arc - 1 := by omega
      subst ht_eq; rw [hD_j]; exact h0
    · have hCr_rot : C.rotate (rot + j) = C_rot.rotate j := by
        dsimp only [C_rot]; rw [List.rotate_rotate]
      have hCrr_len : (C.rotate (rot + j)).length = C_rot.length := by
        rw [List.length_rotate, hlen]
      have hccw := hullBoundaryCycle_rotate_orient2D_nonneg hnc (rot + j)
        (a := 0) (b := idx - j) (c := idx - j + t) (Nat.zero_le _) (by omega)
        (by rw [List.length_rotate]; change idx - j + t < C.length; omega)
      have h0_eq : (C.rotate (rot + j))[0]'(by omega) = C_rot[j]'(by omega) := by
        simp only [hCr_rot, List.getElem_rotate, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : j < C_rot.length)]
      have hb_eq' : (C.rotate (rot + j))[idx - j]'(by omega) = a := by
        simp only [hCr_rot, a, List.getElem_rotate]
        congr 1; rw [show idx - j + j = idx by omega, Nat.mod_eq_of_lt (by omega)]
      have hc_eq' : (C.rotate (rot + j))[idx - j + t]'(by omega) = D[t]'(by omega) := by
        rw [hrot_eq]; simp only [hCr_rot]
        congr 1; exact (Nat.mod_eq_of_lt hlt_strict).symm
      rw [h0_eq, hb_eq', hc_eq'] at hccw
      have hsc := orient2D_collinear_scale (a := a) (b := b) (u := C_rot[j]'(by omega))
        (v := a) (z := D[t]'(by omega)) h0 (orient2D_self_outer a b)
      have hgt_b' : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 < lineProj a b (C_rot[j]'(by omega)) := hgt_b
      nlinarith [hlp_a]
  have hL_mono := lineProj_strict_mono_of_collinear_simple hab
    ((List.nodup_rotate.mpr hCrot_nd).sublist (List.take_sublist _ _)) hL_line
    (take_rotate_segmentsNoncrossing hCrot_list idx m_arc (by omega))
    (by rw [List.length_take, List.length_rotate]; omega)
    (by rw [List.getElem_take, List.getElem_take, hD_0, hD_1, hlp_a, hlp_b]; exact hD_pos)
  have hL_lt := list_strict_mono_of_adj L_arc (lineProj a b) hL_mono
  have he2_eq : L_arc[L - idx]'(by omega) = C_rot[L]'hL' := by
    rw [List.getElem_take]; simp only [D, List.getElem_rotate]
    congr 1; rw [show L - idx + idx = L by omega, Nat.mod_eq_of_lt hL']
  have he1_eq : L_arc[C_rot.length - idx]'(by omega) = C_rot[0]'(by omega) := by
    rw [List.getElem_take]; simp only [D, List.getElem_rotate]
    congr 1; rw [show C_rot.length - idx + idx = C_rot.length by omega, Nat.mod_self]
  have hlp_e2_e1 : lineProj a b (C_rot[L]'hL') < lineProj a b (C_rot[0]'(by omega)) := by
    rw [← he2_eq, ← he1_eq]; exact hL_lt (L - idx) (C_rot.length - idx) (by omega) (by omega)
  have he1_line : orient2D a b (C_rot[0]'(by omega)) = 0 :=
    he1_eq ▸ hL_line _ (List.getElem_mem (by omega))
  have he2_line : orient2D a b (C_rot[L]'hL') = 0 :=
    he2_eq ▸ hL_line _ (List.getElem_mem (by omega))
  have hsc := orient2D_collinear_scale (a := a) (b := b) (u := C_rot[0]'(by omega))
    (v := C_rot[L]'hL') (z := x₀) he1_line he2_line
  have hx₀_sep' : (0 : ℝ) ≤ orient2D (C_rot[0]'(by omega)) (C_rot[L]'hL') x₀ := hx₀_sep
  have hx₀_ab' : 0 < orient2D a b x₀ := hx₀_ab
  nlinarith

private theorem right_arc_collinear_contra {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (rot L idx j : ℕ) (hidx_L : idx + 1 < L)
    (hL : L < ((hullBoundaryCycle S).rotate rot).length) (hj_gt : idx + 1 < j) (hj2 : j ≤ L)
    (x₀ : EuclideanSpace ℝ (Fin 2))
    (hx₀_sep : (0 : ℝ) ≤ orient2D (((hullBoundaryCycle S).rotate rot)[0]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[L]'hL) x₀)
    (hx₀_ab : (0 : ℝ) < orient2D (((hullBoundaryCycle S).rotate rot)[idx]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega)) x₀)
    (hsupp_ab : ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
      (0 : ℝ) ≤ orient2D (((hullBoundaryCycle S).rotate rot)[idx]'(by omega))
        (((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega)) z)
    (h0 : orient2D (((hullBoundaryCycle S).rotate rot)[idx]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[j]'(by omega)) = 0)
    (hlt0 : lineProj (((hullBoundaryCycle S).rotate rot)[idx]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega))
      (((hullBoundaryCycle S).rotate rot)[j]'(by omega)) < 0) : False := by
  let C := hullBoundaryCycle S
  let C_rot := C.rotate rot
  have hlen : C_rot.length = C.length := List.length_rotate C rot
  have hL' : L < C_rot.length := hL
  rcases isSimplePolygonSeq_iff.mp (isSimplePolygonSeq_hullBoundaryCycle hnc) with
    ⟨hC_len3, hC_nd, hC_mem, hC_sr, _⟩
  have hCrot_nd : C_rot.Nodup := List.nodup_rotate.mpr hC_nd
  have hCrot_list : IsSimplePolygonList C_rot :=
    (isSimplePolygonList_rotate_iff C rot).mpr
      (isSimplePolygonList_iff.mpr ⟨hC_len3, hC_nd, hC_sr⟩)
  let a := C_rot[idx]'(by omega)
  let b := C_rot[idx + 1]'(by omega)
  have hab : a ≠ b := fun h ↦ by have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
  have hD_pos : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := sq_sub_add_sq_sub_pos hab
  have hlp_a : lineProj a b a = 0 := by rw [lineProj_eq]; ring
  have hlp_b : lineProj a b b = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by rw [lineProj_eq]; ring
  let D := C_rot.rotate j
  have hD_len : D.length = C_rot.length := List.length_rotate C_rot j
  let m_arc := C_rot.length - j + idx + 2
  have hm_eq : m_arc = C_rot.length - j + idx + 2 := rfl
  let L_arc := (D.take m_arc).reverse
  have htake_len : (D.take m_arc).length = m_arc := by rw [List.length_take, hD_len]; omega
  have hL_len : L_arc.length = m_arc := by rw [List.length_reverse, htake_len]
  have hD_take_line : ∀ t (ht : t < m_arc), orient2D a b (D[t]'(by omega)) = 0 := by
    intro t ht
    have hge : 0 ≤ orient2D a b (D[t]'(by omega)) := hsupp_ab (D[t]'(by omega))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr
        (hC_mem _ (List.mem_rotate.mp (List.mem_rotate.mp (List.getElem_mem _))))))
    by_cases ht_last : t = m_arc - 1
    · have hEq : D[t]'(by omega) = b := by
        simp only [D, b, List.getElem_rotate]
        congr 1; rw [show t + j = (idx + 1) + C_rot.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hEq]; exact orient2D_self_right a b
    · have hCr_rot : C.rotate (rot + (idx + 1)) = C_rot.rotate (idx + 1) := by
        dsimp only [C_rot]; rw [List.rotate_rotate]
      have hCrr_len : (C.rotate (rot + (idx + 1))).length = C_rot.length := by
        rw [List.length_rotate, hlen]
      have hccw := hullBoundaryCycle_rotate_orient2D_nonneg hnc (rot + (idx + 1))
        (a := 0) (b := j - (idx + 1)) (c := j - (idx + 1) + t) (Nat.zero_le _) (by omega)
        (by rw [List.length_rotate]; change j - (idx + 1) + t < C.length; omega)
      have h0_eq : (C.rotate (rot + (idx + 1)))[0]'(by omega) = b := by
        simp only [hCr_rot, b, List.getElem_rotate, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : idx + 1 < C_rot.length)]
      have hb_eq' : (C.rotate (rot + (idx + 1)))[j - (idx + 1)]'(by omega) =
          C_rot[j]'(by omega) := by
        simp only [hCr_rot, List.getElem_rotate]
        congr 1; rw [show j - (idx + 1) + (idx + 1) = j by omega, Nat.mod_eq_of_lt (by omega)]
      have hc_eq' : (C.rotate (rot + (idx + 1)))[j - (idx + 1) + t]'(by omega) =
          D[t]'(by omega) := by
        simp only [hCr_rot, D, List.getElem_rotate]
        congr 1; rw [show j - (idx + 1) + t + (idx + 1) = t + j by omega]
      rw [h0_eq, hb_eq', hc_eq'] at hccw
      have hsc := orient2D_collinear_scale (a := a) (b := b) (u := b)
        (v := C_rot[j]'(by omega)) (z := D[t]'(by omega)) (orient2D_self_right a b) h0
      have hlt0' : lineProj a b (C_rot[j]'(by omega)) < 0 := hlt0
      nlinarith [hlp_b]
  have hL_line : ∀ x ∈ L_arc, orient2D b a x = 0 := fun x hx ↦ by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hx)
    rw [List.getElem_take]
    have h0' := hD_take_line t (by omega)
    rw [orient2D_eq] at h0' ⊢; linarith
  have hL_nd : L_arc.Nodup :=
    List.nodup_reverse.mpr ((List.nodup_rotate.mpr hCrot_nd).sublist (List.take_sublist _ _))
  have hL_nc : ∀ (t : ℕ) (ht : t + 2 < L_arc.length),
      SegmentsNoncrossing (L_arc[t]'(by omega)) (L_arc[t + 1]'(by omega))
        (L_arc[t + 1]'(by omega)) (L_arc[t + 2]'ht) := by
    intro t ht
    simp only [L_arc, List.getElem_reverse, htake_len]
    have horig := take_rotate_segmentsNoncrossing hCrot_list j m_arc (by omega)
      (m_arc - 1 - (t + 2)) (by rw [List.length_take, List.length_rotate]; omega)
    have hi1 : m_arc - 1 - (t + 2) + 1 = m_arc - 1 - (t + 1) := by omega
    have hi2 : m_arc - 1 - (t + 2) + 2 = m_arc - 1 - t := by omega
    simp only [hi1, hi2] at horig
    exact horig.symm.swap_left.swap_right
  have hL_0 : L_arc[0]'(by omega) = b := by
    simp only [L_arc, b, List.getElem_reverse, htake_len, List.getElem_take, D, List.getElem_rotate]
    congr 1; rw [show m_arc - 1 - 0 + j = (idx + 1) + C_rot.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hL_1 : L_arc[1]'(by omega) = a := by
    simp only [L_arc, a, List.getElem_reverse, htake_len, List.getElem_take, D, List.getElem_rotate]
    congr 1; rw [show m_arc - 1 - 1 + j = idx + C_rot.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hlp_ba : ∀ z, lineProj b a z = ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) - lineProj a b z :=
    fun z ↦ by rw [lineProj_eq, lineProj_eq]; ring
  have hL_mono := lineProj_strict_mono_of_collinear_simple hab.symm hL_nd hL_line hL_nc
    (by omega) (by rw [hL_0, hL_1, hlp_ba, hlp_ba, hlp_a, hlp_b]; linarith)
  have hL_lt := list_strict_mono_of_adj L_arc (lineProj b a) hL_mono
  have he1_eq : L_arc[idx + 1]'(by omega) = C_rot[0]'(by omega) := by
    simp only [L_arc, List.getElem_reverse, htake_len, List.getElem_take, D, List.getElem_rotate]
    congr 1; rw [show m_arc - 1 - (idx + 1) + j = C_rot.length by omega, Nat.mod_self]
  have he2_eq : L_arc[idx + 1 + C_rot.length - L]'(by omega) = C_rot[L]'hL' := by
    simp only [L_arc, List.getElem_reverse, htake_len, List.getElem_take, D, List.getElem_rotate]
    congr 1; rw [show m_arc - 1 - (idx + 1 + C_rot.length - L) + j = L by omega,
      Nat.mod_eq_of_lt hL']
  have hlp_ba_lt := hL_lt (idx + 1) (idx + 1 + C_rot.length - L) (by omega) (by omega)
  rw [he1_eq, he2_eq, hlp_ba, hlp_ba] at hlp_ba_lt
  have he1_line : orient2D a b (C_rot[0]'(by omega)) = 0 := by
    have := hL_line _ (he1_eq ▸ List.getElem_mem (by omega))
    rw [orient2D_eq] at this ⊢; linarith
  have he2_line : orient2D a b (C_rot[L]'hL') = 0 := by
    have := hL_line _ (he2_eq ▸ List.getElem_mem (by omega))
    rw [orient2D_eq] at this ⊢; linarith
  have hsc := orient2D_collinear_scale (a := a) (b := b) (u := C_rot[0]'(by omega))
    (v := C_rot[L]'hL') (z := x₀) he1_line he2_line
  have hx₀_sep' : (0 : ℝ) ≤ orient2D (C_rot[0]'(by omega)) (C_rot[L]'hL') x₀ := hx₀_sep
  have hx₀_ab' : 0 < orient2D a b x₀ := hx₀_ab
  nlinarith

/-- Every hull boundary point `C_rot[j]` on the left half `0 ≤ j ≤ idx` (resp. right half
`idx + 1 ≤ j ≤ L`) lies strictly to the left (resp. right) of every interior point `x` with
`0 ≤ orient2D C_rot[0] C_rot[L] x` in radial order around the midpoint `w` of edge
`(C_rot[idx], C_rot[idx + 1])`. -/
theorem midpoint_pivot_arc_separation {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    (rot : ℕ) {L idx : ℕ} (hidx_L : idx + 1 < L)
    (hL : L < ((hullBoundaryCycle S).rotate rot).length)
    (hx_ex : ∃ x₀ ∈ interiorPoints S,
      (0 : ℝ) ≤ orient2D (((hullBoundaryCycle S).rotate rot)[0]'(by omega))
        (((hullBoundaryCycle S).rotate rot)[L]'hL) x₀) :
    let a := ((hullBoundaryCycle S).rotate rot)[idx]'(by omega)
    let b := ((hullBoundaryCycle S).rotate rot)[idx + 1]'(by omega)
    let w := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    a ≠ b ∧
    (∀ j (hj : j ≤ idx),
      (orient2D a b (((hullBoundaryCycle S).rotate rot)[j]'(by omega)) = 0 ∧
        lineProj a b (((hullBoundaryCycle S).rotate rot)[j]'(by omega)) < lineProj a b w) ∨
      ((0 : ℝ) < orient2D a b (((hullBoundaryCycle S).rotate rot)[j]'(by omega)) ∧
        ∀ x ∈ interiorPoints S,
          (0 : ℝ) ≤ orient2D (((hullBoundaryCycle S).rotate rot)[0]'(by omega))
            (((hullBoundaryCycle S).rotate rot)[L]'hL) x →
          raySlope a b w (((hullBoundaryCycle S).rotate rot)[j]'(by omega)) <
            raySlope a b w x)) ∧
    (∀ j, idx + 1 ≤ j → ∀ (hj2 : j ≤ L),
      (orient2D a b (((hullBoundaryCycle S).rotate rot)[j]'(by omega)) = 0 ∧
        lineProj a b w < lineProj a b (((hullBoundaryCycle S).rotate rot)[j]'(by omega))) ∨
      ((0 : ℝ) < orient2D a b (((hullBoundaryCycle S).rotate rot)[j]'(by omega)) ∧
        ∀ x ∈ interiorPoints S,
          (0 : ℝ) ≤ orient2D (((hullBoundaryCycle S).rotate rot)[0]'(by omega))
            (((hullBoundaryCycle S).rotate rot)[L]'hL) x →
          raySlope a b w x <
            raySlope a b w (((hullBoundaryCycle S).rotate rot)[j]'(by omega)))) := by
  intro a b w
  let C := hullBoundaryCycle S
  let C_rot := C.rotate rot
  have hlen : C_rot.length = C.length := List.length_rotate C rot
  have hL' : L < C_rot.length := hL
  have hC_simp := isSimplePolygonSeq_hullBoundaryCycle hnc
  rcases isSimplePolygonSeq_iff.mp hC_simp with ⟨hC_len3, hC_nd, hC_mem, _, hC_open⟩
  have hClen3 : 3 ≤ C.length := hC_len3
  have hCrot_nd : C_rot.Nodup := List.nodup_rotate.mpr hC_nd
  have hab : a ≠ b := fun h ↦ by
    have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
  have hD_pos : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := sq_sub_add_sq_sub_pos hab
  have hlp_a : lineProj a b a = 0 := by rw [lineProj_eq]; ring
  have hlp_b : lineProj a b b = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by rw [lineProj_eq]; ring
  have hlp_w : lineProj a b w = ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) / 2 := by
    dsimp only [w]; rw [lineProj_combo a b a b (by norm_num), hlp_a, hlp_b]; ring
  have hor_w : orient2D a b w = 0 := by
    dsimp only [w]
    rw [orient2D_combo a b a b (by norm_num), orient2D_self_outer, orient2D_self_right]; ring
  let eidx : Fin C.length := ⟨(idx + rot) % C.length, Nat.mod_lt _ (by omega)⟩
  have ha_eq : a = polyOfList C eidx := by
    rw [polyOfList_apply]; simp only [a, C, eidx, List.getElem_rotate]
  have hb_eq : b = polyOfList C (finRotate C.length eidx) := by
    have hrot : (finRotate C.length eidx).1 = ((idx + rot) % C.length + 1) % C.length :=
      finRotate_val_eq eidx
    simp only [polyOfList_apply, hrot, b, C, List.getElem_rotate]
    congr 1; conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  have hsupp_ab : ∀ z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ orient2D a b z := fun z hz ↦ by
    rw [ha_eq, hb_eq]; exact (hullBoundaryCycle_edge_spec hnc eidx).1 z hz
  have hab_open : Disjoint (openSegment ℝ a b) (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ha_eq, hb_eq]; exact hC_open eidx
  have hCrot_memS : ∀ t (ht : t < C_rot.length), C_rot[t]'ht ∈ S := fun t ht ↦
    hC_mem _ (List.mem_rotate.mp (List.getElem_mem ht))
  have hor_ab_x0 : ∀ x ∈ interiorPoints S, 0 < orient2D a b x := fun x hx ↦ by
    rw [ha_eq, hb_eq]; exact orient2D_hullBoundaryCycle_edge_pos_of_interior hnc eidx hx
  have hcol_not_between : ∀ z ∈ S, orient2D a b z = 0 → z ≠ a → z ≠ b →
      lineProj a b z < 0 ∨ (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 < lineProj a b z := by
    intro z hzS hz0 hza hzb
    by_contra hnot; push Not at hnot
    have hlt0 : 0 < lineProj a b z := lt_of_le_of_ne hnot.1 fun heq ↦
      hza (eq_of_orient2D_zero_of_lineProj_eq hab hz0 (orient2D_self_outer a b)
        (by rw [hlp_a]; exact heq.symm))
    have hlt1 : lineProj a b z < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := lt_of_le_of_ne hnot.2
      fun heq ↦ hzb (eq_of_orient2D_zero_of_lineProj_eq hab hz0 (orient2D_self_right a b)
        (by rw [hlp_b]; exact heq))
    let s := lineProj a b z / ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)
    have hz_op : z ∈ openSegment ℝ a b := by
      refine ⟨1 - s, s, by rw [sub_pos, div_lt_one hD_pos]; exact hlt1,
        div_pos hlt0 hD_pos, by ring, ?_⟩
      refine eq_of_orient2D_zero_of_lineProj_eq hab
        (by rw [orient2D_combo a b a b (by ring), orient2D_self_outer, orient2D_self_right]; ring)
        hz0 ?_
      rw [lineProj_combo a b a b (by ring), hlp_a, hlp_b]; dsimp only [s]
      field_simp [hD_pos.ne']; ring
    exact Set.disjoint_left.mp hab_open hz_op (Finset.mem_coe.mpr hzS)
  obtain ⟨x₀, hx₀I, hx₀_sep⟩ := hx_ex
  have hx₀_ab : 0 < orient2D a b x₀ := hor_ab_x0 x₀ hx₀I
  refine ⟨hab, ?_, ?_⟩
  · -- Left arc: `0 ≤ j ≤ idx`.
    intro j hj
    have hge_j : 0 ≤ orient2D a b (C_rot[j]'(by omega)) :=
      hsupp_ab _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hCrot_memS j _)))
    rcases eq_or_lt_of_le hge_j with h0 | hpos
    · left
      refine ⟨h0.symm, ?_⟩
      by_cases hje : j = idx
      · subst hje; change lineProj a b a < lineProj a b w; linarith
      · have hja : C_rot[j]'(by omega) ≠ a := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
        have hjb : C_rot[j]'(by omega) ≠ b := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
        rcases hcol_not_between _ (hCrot_memS j _) h0.symm hja hjb with hlt0 | hgt_b
        · linarith
        · exact False.elim (left_arc_collinear_contra hnc rot L idx j hidx_L hL (by omega) x₀
            hx₀_sep hx₀_ab hsupp_ab h0.symm hgt_b)
    · right
      refine ⟨hpos, fun x hxI hx_sep ↦ ?_⟩
      have hj_lt : j < idx := lt_of_le_of_ne hj fun h ↦ by
        subst h; exact hpos.ne' (orient2D_self_outer a b)
      have hor_ja : 0 < orient2D (C_rot[j]'(by omega)) a x :=
        orient2D_chord_pos_of_interior_and_sep hnc rot hj_lt (by omega) hL (Or.inr (by omega))
          hxI hx_sep
      have hor_jb : 0 < orient2D (C_rot[j]'(by omega)) b x :=
        orient2D_chord_pos_of_interior_and_sep hnc rot (by omega : j < idx + 1) (by omega) hL
          (Or.inr (by omega)) hxI hx_sep
      have hor_wjx : orient2D w (C_rot[j]'(by omega)) x < 0 := by
        have hlin : orient2D w (C_rot[j]'(by omega)) x =
            -(1 / 2 : ℝ) * orient2D (C_rot[j]'(by omega)) a x -
            (1 / 2 : ℝ) * orient2D (C_rot[j]'(by omega)) b x := by
          dsimp only [w]; rw [orient2D_eq, orient2D_eq, orient2D_eq]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        linarith
      have hrel := orient2D_eq_raySlope_sub hor_w hpos.ne' (hor_ab_x0 x hxI).ne'
      nlinarith [mul_pos hpos (hor_ab_x0 x hxI)]
  · -- Right arc: `idx + 1 ≤ j ≤ L`.
    intro j hj1 hj2
    have hge_j : 0 ≤ orient2D a b (C_rot[j]'(by omega)) :=
      hsupp_ab _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hCrot_memS j _)))
    rcases eq_or_lt_of_le hge_j with h0 | hpos
    · left
      refine ⟨h0.symm, ?_⟩
      by_cases hje : j = idx + 1
      · subst hje; change lineProj a b w < lineProj a b b; linarith
      · have hja : C_rot[j]'(by omega) ≠ a := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
        have hjb : C_rot[j]'(by omega) ≠ b := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hCrot_nd).mp h; omega
        rcases hcol_not_between _ (hCrot_memS j _) h0.symm hja hjb with hlt0 | hgt_b
        · exact False.elim (right_arc_collinear_contra hnc rot L idx j hidx_L hL (by omega) hj2 x₀
            hx₀_sep hx₀_ab hsupp_ab h0.symm hlt0)
        · linarith
    · right
      refine ⟨hpos, fun x hxI hx_sep ↦ ?_⟩
      have hj_gt : idx + 1 < j := lt_of_le_of_ne hj1 (Ne.symm fun h ↦ by
        subst h; exact hpos.ne' (orient2D_self_right a b))
      have hor_aj : 0 ≤ orient2D a (C_rot[j]'(by omega)) x := by
        by_cases hnot : 0 < idx ∨ j < L
        · exact (orient2D_chord_pos_of_interior_and_sep hnc rot (by omega : idx < j) hj2 hL
            hnot hxI hx_sep).le
        · have h0 : idx = 0 := by omega
          have hL_eq : j = L := by omega
          subst h0; subst hL_eq; exact hx_sep
      have hor_bj : 0 < orient2D b (C_rot[j]'(by omega)) x :=
        orient2D_chord_pos_of_interior_and_sep hnc rot hj_gt hj2 hL
          (Or.inl (by omega)) hxI hx_sep
      have hor_wjx : 0 < orient2D w (C_rot[j]'(by omega)) x := by
        have hlin : orient2D w (C_rot[j]'(by omega)) x =
            (1 / 2 : ℝ) * orient2D a (C_rot[j]'(by omega)) x +
            (1 / 2 : ℝ) * orient2D b (C_rot[j]'(by omega)) x := by
          dsimp only [w]; rw [orient2D_eq, orient2D_eq, orient2D_eq]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        linarith
      have hrel := orient2D_eq_raySlope_sub hor_w hpos.ne' (hor_ab_x0 x hxI).ne'
      nlinarith [mul_pos hpos (hor_ab_x0 x hxI)]

end Papers.arxiv_2303_00147
