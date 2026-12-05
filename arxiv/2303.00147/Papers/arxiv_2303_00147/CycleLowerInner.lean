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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.BridgeGeometry
import Papers.arxiv_2303_00147.CycleLowerNongen
import Papers.arxiv_2303_00147.HullEdgeReplace
import Papers.arxiv_2303_00147.PolarRayGeometry
import Papers.arxiv_2303_00147.SteinhausGeometry

/-!
# Far-From-Convex Polygonalization Lower Bound (Section 4.3, Lemma `lem:inner-ham`)

Formalizes Lemma `lem:inner-ham` of David Eppstein's *"Non-crossing Hamiltonian Paths and Cycles
in Output-Polynomial Time"* (`arXiv:2303.00147`, Section 4.3, lines 492–511), combining:

* `extend_inner_hamPath_to_simplePolygon`: connects the endpoints of a Hamiltonian path of
  `interiorPoints S` (both on `hullVertices (interiorPoints S)`) to `hullVertices S` and closes
  along `hullBoundaryCycle S` into a simple polygon on `S`.
* `exists_exp_polygonalizations_of_few_collinear_few_hull` (**Lemma `lem:inner-ham`**): combines
  Lemma `lem:nongen` on `interiorPoints S` with `extend_inner_hamPath_to_simplePolygon` and
  `steinhaus_complete` (from `SteinhausGeometry`) to show that if `S` is nonempty with at most
  `|S| / 7` points on any line and at most `|S| / 7` points on the convex hull boundary, then
  `Real.exp (c * |S|) ≤ numPolygonalizations S`.

## Main results

* `extend_inner_hamPath_to_simplePolygon`
* `exists_exp_polygonalizations_of_few_collinear_few_hull` (Lemma `lem:inner-ham`)
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Extending an Inner Hamiltonian Path to a Simple Polygon -/

private theorem exists_hullVertex_neg_orient2D {S I : Finset (EuclideanSpace ℝ (Fin 2))}
    (hI_sub : I ⊆ interiorPoints S) {q b : EuclideanSpace ℝ (Fin 2)}
    (hqI : q ∈ I) (hqb : q ≠ b) :
    ∃ h ∈ hullVertices S, orient2D q b h < 0 := by
  have hq_int := (mem_interiorPoints_iff.mp (hI_sub hqI)).2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq_int
  obtain ⟨z, hz_ball, hz_lt⟩ := exists_neg_orient2D_in_ball (x := q) hqb hr
  rw [orient2D_self_outer] at hz_lt
  by_contra hno; push Not at hno
  have hz_ch : z ∈ convexHull ℝ (hullVertices S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [convexHull_hullVertices_eq]; exact interior_subset (hball hz_ball)
  have hz_ge : 0 ≤ orient2D q b z :=
    convexHull_min (fun x hx ↦ hno x (Finset.mem_coe.mp hx)) (convex_orient2D_nonneg q b) hz_ch
  linarith

/-- Step 1 of `lem:inner-ham`: Given a non-crossing Hamiltonian path `P` of `I = interiorPoints S`
with distinct endpoints `q_P, p_I ∈ hullVertices I`, constructs a simple polygon `Q` on `S`
containing all of `I` whose restriction to `I` is exactly `P`. -/
theorem extend_inner_hamPath_to_simplePolygon {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {P : List (EuclideanSpace ℝ (Fin 2))} {q_P p_I : EuclideanSpace ℝ (Fin 2)}
    (hP_ham : IsHamiltonianPathSeq (interiorPoints S) P)
    (hqP : q_P ∈ hullVertices (interiorPoints S))
    (hpI : p_I ∈ hullVertices (interiorPoints S))
    (hqP_ne : q_P ≠ p_I) (hP_hd : P.head? = some q_P) (hP_lt : P.getLast? = some p_I) :
    ∃ Q : List (EuclideanSpace ℝ (Fin 2)),
      IsSimplePolygonSeq S Q ∧ interiorPoints S ⊆ Q.toFinset ∧
      Q.filter (fun x ↦ decide (x ∈ interiorPoints S)) = P := by
  classical
  let I := interiorPoints S
  let H := hullBoundaryPoints S
  have hI_ne : I.Nonempty := ⟨q_P, (mem_hullVertices_iff.mp hqP).1⟩
  have hnc := not_collinear_of_interiorPoints_nonempty hI_ne
  have hI2 : 2 ≤ I.card := Finset.one_lt_card.mpr
    ⟨q_P, (mem_hullVertices_iff.mp hqP).1, p_I, (mem_hullVertices_iff.mp hpI).1, hqP_ne⟩
  rcases isHamiltonianPathSeq_iff.mp hP_ham with ⟨hP_ne, hP_nc, hP_len⟩
  rcases isNoncrossingPathSeq_iff.mp hP_nc with ⟨hP_nd, hP_mem, hP_open, hP_seg⟩
  have hP_len2 : 2 ≤ P.length := by rw [hP_len]; exact hI2
  have hP0 : P[0]'(by omega) = q_P := by
    rw [List.head?_eq_some_head hP_ne, Option.some.injEq,
      List.head_eq_getElem] at hP_hd; exact hP_hd
  have hPlast : P[P.length - 1]'(by omega) = p_I := by
    rw [List.getLast?_eq_some_getLast hP_ne, Option.some.injEq, List.getLast_eq_getElem] at hP_lt
    exact hP_lt
  obtain ⟨b_q, hqb, hb_q_pos⟩ := exists_supporting_dir_of_mem_hullVertices hqP hI2
  obtain ⟨b_p, hpb, hb_p_pos⟩ := exists_supporting_dir_of_mem_hullVertices hpI hI2
  obtain ⟨h₁, hh₁_hv, hh₁_neg⟩ := exists_hullVertex_neg_orient2D (Finset.Subset.rfl : I ⊆ I)
    (mem_hullVertices_iff.mp hqP).1 hqb
  have hh₁_H : h₁ ∈ H := hullVertices_subset_hullBoundaryPoints S hh₁_hv
  have hch_I_int : convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    convexHull_min (fun x hx ↦ (mem_interiorPoints_iff.mp (Finset.mem_coe.mp hx)).2)
      (convex_convexHull ℝ _).interior
  have hI_nonneg_q : ∀ z ∈ convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ orient2D q_P b_q z :=
    convexHull_min (fun x hx ↦ by
      change 0 ≤ orient2D q_P b_q x
      by_cases hxq : x = q_P
      · rw [hxq, orient2D_self_outer]
      · exact (hb_q_pos x (Finset.mem_erase.mpr ⟨hxq, Finset.mem_coe.mp hx⟩)).le)
      (convex_orient2D_nonneg q_P b_q)
  have hI_nonneg_p : ∀ z ∈ convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ orient2D p_I b_p z :=
    convexHull_min (fun x hx ↦ by
      change 0 ≤ orient2D p_I b_p x
      by_cases hxp : x = p_I
      · rw [hxp, orient2D_self_outer]
      · exact (hb_p_pos x (Finset.mem_erase.mpr ⟨hxp, Finset.mem_coe.mp hx⟩)).le)
      (convex_orient2D_nonneg p_I b_p)
  -- Helper: any connector `(v, h)` with `v ∈ I`, `orient2D v b h < 0`, `0 ≤ orient2D v b` on `ch I`
  -- has `openSegment ℝ v h ⊆ interior (ch S) \ ch I`, disjoint from `S`, meeting `ch I` at `{v}`
  -- and `frontier (ch S)` at `{h}`.
  have hconn_props : ∀ (v b h : EuclideanSpace ℝ (Fin 2)),
      v ∈ I → h ∈ H → (∀ z ∈ convexHull ℝ (I : Set _), 0 ≤ orient2D v b z) →
      orient2D v b h < 0 →
      openSegment ℝ v h ⊆ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      Disjoint (openSegment ℝ v h) (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      segment ℝ v h ∩ convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {v} ∧
      segment ℝ v h ∩ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ {h} := by
    intro v b h hvI hhH hge hlt
    have hop_int : openSegment ℝ v h ⊆ interior (convexHull ℝ (S : Set _)) :=
      openSegment_interior_subset_interior (convex_convexHull ℝ _)
        (mem_interiorPoints_iff.mp hvI).2
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hhH).1))
    have hop_neg : ∀ z ∈ openSegment ℝ v h, orient2D v b z < 0 := by
      rintro z ⟨t₁, t₂, _, ht₂, hsum, rfl⟩
      rw [orient2D_combo v b v h hsum, orient2D_self_outer]; nlinarith
    have hdisj : Disjoint (openSegment ℝ v h) (S : Set _) := by
      rw [Set.disjoint_left]; intro z hz hzS
      have hzI : z ∈ I := mem_interiorPoints_iff.mpr ⟨Finset.mem_coe.mp hzS, hop_int hz⟩
      linarith [hop_neg z hz, hge z (subset_convexHull ℝ _ (Finset.mem_coe.mpr hzI))]
    have hinter_I : segment ℝ v h ∩ convexHull ℝ (I : Set _) ⊆ {v} := by
      intro z ⟨hz1, hz2⟩
      rcases mem_segment_iff_open_or_end.mp hz1 with hop | hzv | hzh
      · linarith [hop_neg z hop, hge z hz2]
      · exact hzv
      · linarith [hge z hz2, hzh ▸ hlt]
    have hinter_fr : segment ℝ v h ∩ frontier (convexHull ℝ (S : Set _)) ⊆ {h} := by
      intro z ⟨hz1, hz2⟩
      rcases mem_segment_iff_open_or_end.mp hz1 with hop | rfl | rfl
      · exact False.elim (hz2.2 (hop_int hop))
      · exact False.elim (hz2.2 (mem_interiorPoints_iff.mp hvI).2)
      · exact Set.mem_singleton _
    exact ⟨hop_int, hdisj, hinter_I, hinter_fr⟩
  have hP_edge_ch : ∀ (k : ℕ) (hk : k + 1 < P.length),
      segment ℝ (P[k]'(by omega)) (P[k + 1]'hk) ⊆
        convexHull ℝ (I : Set (EuclideanSpace ℝ (Fin 2))) := fun k hk ↦
    (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hP_mem _ (List.getElem_mem _))))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hP_mem _ (List.getElem_mem _))))
  have hP_edge_open_S : ∀ (k : ℕ) (hk : k + 1 < P.length),
      Disjoint (openSegment ℝ (P[k]'(by omega)) (P[k + 1]'hk))
        (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro k hk; rw [Set.disjoint_left]; intro z hz hzS
    have hz_int := hch_I_int (hP_edge_ch k hk (openSegment_subset_segment ℝ _ _ hz))
    exact Set.disjoint_left.mp (hP_open k hk) hz
      (Finset.mem_coe.mpr (mem_interiorPoints_iff.mpr ⟨Finset.mem_coe.mp hzS, hz_int⟩))
  have hc1 := hconn_props q_P b_q h₁ (mem_hullVertices_iff.mp hqP).1 hh₁_H hI_nonneg_q hh₁_neg
  by_cases hcase1 : orient2D p_I b_p h₁ < 0
  · -- **Case 1**: `h₁` connects cleanly to BOTH `q_P` and `p_I` → `Q := h₁ :: P`!
    have hc2 := hconn_props p_I b_p h₁ (mem_hullVertices_iff.mp hpI).1 hh₁_H hI_nonneg_p hcase1
    have hh₁_notI : h₁ ∉ I := fun h ↦
      (mem_hullBoundaryPoints_iff.mp hh₁_H).2.2 (mem_interiorPoints_iff.mp h).2
    have hseg_12 : segment ℝ q_P h₁ ∩ segment ℝ p_I h₁ ⊆ {h₁} := by
      intro z ⟨⟨a₁, b₁, ha₁, hb₁, hs1, hc_1⟩, ⟨a₂, b₂, ha₂, hb₂, hs2, hc_2⟩⟩
      rw [Set.mem_singleton_iff]
      by_contra hzh
      have ha1_pos : 0 < a₁ := by
        rcases eq_or_lt_of_le ha₁ with rfl | h
        · have hb1 : b₁ = 1 := by linarith
          simp [hb1] at hc_1; exact absurd hc_1.symm hzh
        · exact h
      have ha2_pos : 0 < a₂ := by
        rcases eq_or_lt_of_le ha₂ with rfl | h
        · have hb2 : b₂ = 1 := by linarith
          simp [hb2] at hc_2; exact absurd hc_2.symm hzh
        · exact h
      have hvec : a₁ • (q_P - h₁) = a₂ • (p_I - h₁) := by
        have h1 : z - h₁ = a₁ • (q_P - h₁) := by
          calc z - h₁ = a₁ • q_P + b₁ • h₁ - (a₁ + b₁) • h₁ := by rw [← hc_1, hs1, one_smul]
            _ = a₁ • (q_P - h₁) := by rw [add_smul, smul_sub]; abel
        have h2 : z - h₁ = a₂ • (p_I - h₁) := by
          calc z - h₁ = a₂ • p_I + b₂ • h₁ - (a₂ + b₂) • h₁ := by rw [← hc_2, hs2, one_smul]
            _ = a₂ • (p_I - h₁) := by rw [add_smul, smul_sub]; abel
        exact h1.symm.trans h2
      by_cases hle : a₂ ≤ a₁
      · have hq_in : q_P ∈ segment ℝ h₁ p_I := by
          refine ⟨1 - a₂ / a₁, a₂ / a₁, by rw [sub_nonneg, div_le_one ha1_pos]; exact hle,
            div_nonneg ha2_pos.le ha1_pos.le, by ring, ?_⟩
          have hscale : q_P - h₁ = (a₂ / a₁) • (p_I - h₁) := by
            rw [div_eq_inv_mul, mul_smul, ← hvec, inv_smul_smul₀ ha1_pos.ne']
          calc (1 - a₂ / a₁) • h₁ + (a₂ / a₁) • p_I
              = h₁ + (a₂ / a₁) • (p_I - h₁) := by rw [sub_smul, one_smul, smul_sub]; abel
            _ = q_P := by rw [← hscale]; abel
        have hqp_pos :=
          hb_p_pos q_P (Finset.mem_erase.mpr ⟨hqP_ne, (mem_hullVertices_iff.mp hqP).1⟩)
        rcases hq_in with ⟨t₁, t₂, ht₁, ht₂, hts, htc⟩
        have : orient2D p_I b_p q_P ≤ 0 := by
          rw [← htc, orient2D_combo p_I b_p h₁ p_I hts, orient2D_self_outer]; nlinarith
        linarith
      · have hp_in : p_I ∈ segment ℝ h₁ q_P := by
          refine ⟨1 - a₁ / a₂, a₁ / a₂, by rw [sub_nonneg, div_le_one ha2_pos]; linarith,
            div_nonneg ha1_pos.le ha2_pos.le, by ring, ?_⟩
          have hscale : p_I - h₁ = (a₁ / a₂) • (q_P - h₁) := by
            rw [div_eq_inv_mul, mul_smul, hvec, inv_smul_smul₀ ha2_pos.ne']
          calc (1 - a₁ / a₂) • h₁ + (a₁ / a₂) • q_P
              = h₁ + (a₁ / a₂) • (q_P - h₁) := by rw [sub_smul, one_smul, smul_sub]; abel
            _ = p_I := by rw [← hscale]; abel
        have hpq_pos := hb_q_pos p_I (Finset.mem_erase.mpr
          ⟨hqP_ne.symm, (mem_hullVertices_iff.mp hpI).1⟩)
        rcases hp_in with ⟨t₁, t₂, ht₁, ht₂, hts, htc⟩
        have : orient2D q_P b_q p_I ≤ 0 := by
          rw [← htc, orient2D_combo q_P b_q h₁ q_P hts, orient2D_self_outer]; nlinarith
        linarith
    let Q := h₁ :: P
    have hQ_len : Q.length = P.length + 1 := List.length_cons
    have hQ_nd : Q.Nodup := List.nodup_cons.mpr ⟨fun h ↦ hh₁_notI (hP_mem h₁ h), hP_nd⟩
    have hQ_mem : ∀ x ∈ Q, x ∈ S := fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hxP
      · exact (mem_hullBoundaryPoints_iff.mp hh₁_H).1
      · exact (mem_interiorPoints_iff.mp (hP_mem x hxP)).1
    have hQ_e0 : polyOfList Q ⟨0, by omega⟩ = h₁ ∧
        polyOfList Q (finRotate Q.length ⟨0, by omega⟩) = q_P := by
      refine ⟨by rw [polyOfList_apply]; rfl, ?_⟩
      have hrot0 : (finRotate Q.length ⟨0, by omega⟩).1 = 1 := by
        rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
      simp only [polyOfList_apply, hrot0, Q, List.getElem_cons_succ]; exact hP0
    have hQ_elast : polyOfList Q ⟨P.length, by omega⟩ = p_I ∧
        polyOfList Q (finRotate Q.length ⟨P.length, by omega⟩) = h₁ := by
      refine ⟨?_, ?_⟩
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.length ≠ 0)
        simp only [polyOfList_apply, hm, Q, List.getElem_cons_succ]
        convert hPlast using 2; omega
      · have hrotl : (finRotate Q.length ⟨P.length, by omega⟩).1 = 0 := by
          rw [finRotate_val_eq]; dsimp only
          rw [show P.length + 1 = Q.length from hQ_len.symm, Nat.mod_self]
        simp only [polyOfList_apply, hrotl, Q, List.getElem_cons_zero]
    have hQ_emid : ∀ (k : Fin Q.length) (hk0 : 0 < k.1) (hkl : k.1 < P.length),
        polyOfList Q k = P[k.1 - 1]'(by omega) ∧
        polyOfList Q (finRotate Q.length k) = P[(k.1 - 1) + 1]'(by omega) := by
      intro k hk0 hkl
      refine ⟨?_, ?_⟩
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.1 ≠ 0)
        simp only [polyOfList_apply, hm, Q, List.getElem_cons_succ, Nat.succ_sub_one]
      · have hrotk : (finRotate Q.length k).1 = k.1 + 1 := by
          rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]
        simp only [polyOfList_apply, hrotk, Q, List.getElem_cons_succ]
        congr 1; omega
    have hQ_open : ∀ k : Fin Q.length,
        Disjoint (openSegment ℝ (polyOfList Q k) (polyOfList Q (finRotate Q.length k)))
          (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro k
      have hk_lt := k.isLt
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk_eq, hQ_e0.1, hQ_e0.2, openSegment_symm]; exact hc1.2.1
      · by_cases hkl : k.1 = P.length
        · have hk_eq : k = ⟨P.length, by omega⟩ := Fin.ext hkl
          rw [hk_eq, hQ_elast.1, hQ_elast.2]; exact hc2.2.1
        · obtain ⟨h1, h2⟩ := hQ_emid k (by omega) (by omega)
          rw [h1, h2]; exact hP_edge_open_S (k.1 - 1) (by omega)
    have hQ_simp : IsSimplePolygonList Q := by
      refine isSimplePolygonList_of_segmentsNoncrossing (by omega) hQ_nd fun k₁ k₂ hk12 ↦ ?_
      have hk1_lt := k₁.isLt; have hk2_lt := k₂.isLt
      have hconn_vs_P : ∀ (v : EuclideanSpace ℝ (Fin 2)) (m : ℕ) (hm : m + 1 < P.length),
          v ∈ I → segment ℝ v h₁ ∩ convexHull ℝ (I : Set _) ⊆ {v} →
          SegmentsNoncrossing v h₁ (P[m]'(by omega)) (P[m + 1]'hm) := by
        intro v m hm hvI hinter
        rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
        have hzv : z = v := Set.mem_singleton_iff.mp (hinter ⟨hz1, hP_edge_ch m hm hz2⟩)
        subst z
        have hnot_op : v ∉ openSegment ℝ (P[m]'(by omega)) (P[m + 1]'hm) :=
          fun hop ↦ Set.disjoint_left.mp (hP_open m hm) hop (Finset.mem_coe.mpr hvI)
        exact ⟨Or.inl rfl, (mem_segment_iff_open_or_end.mp hz2).resolve_left hnot_op⟩
      by_cases h1_0 : k₁.1 = 0
      · have hk1 : k₁ = ⟨0, by omega⟩ := Fin.ext h1_0
        rw [hk1, hQ_e0.1, hQ_e0.2]
        by_cases h2_l : k₂.1 = P.length
        · have hk2 : k₂ = ⟨P.length, by omega⟩ := Fin.ext h2_l
          rw [hk2, hQ_elast.1, hQ_elast.2, segmentsNoncrossing_iff]
          intro z ⟨hz1, hz2⟩
          rw [segment_symm] at hz1
          have hzh : z = h₁ := Set.mem_singleton_iff.mp (hseg_12 ⟨hz1, hz2⟩)
          subst z; exact ⟨Or.inl rfl, Or.inr rfl⟩
        · have h2_0 : 0 < k₂.1 := Nat.pos_of_ne_zero fun h ↦ hk12 (Fin.ext (by omega))
          obtain ⟨ha, hb⟩ := hQ_emid k₂ (by omega) (by omega)
          rw [ha, hb]
          exact (hconn_vs_P q_P (k₂.1 - 1) (by omega) (mem_hullVertices_iff.mp hqP).1
            hc1.2.2.1).swap_left
      · by_cases h1_l : k₁.1 = P.length
        · have hk1 : k₁ = ⟨P.length, by omega⟩ := Fin.ext h1_l
          rw [hk1, hQ_elast.1, hQ_elast.2]
          by_cases h2_0 : k₂.1 = 0
          · have hk2 : k₂ = ⟨0, by omega⟩ := Fin.ext h2_0
            rw [hk2, hQ_e0.1, hQ_e0.2, segmentsNoncrossing_iff]
            intro z ⟨hz1, hz2⟩
            rw [segment_symm] at hz2
            have hzh : z = h₁ := Set.mem_singleton_iff.mp (hseg_12 ⟨hz2, hz1⟩)
            subst z; exact ⟨Or.inr rfl, Or.inl rfl⟩
          · obtain ⟨ha, hb⟩ := hQ_emid k₂ (by omega) (by omega)
            rw [ha, hb]
            exact hconn_vs_P p_I (k₂.1 - 1) (by omega) (mem_hullVertices_iff.mp hpI).1 hc2.2.2.1
        · obtain ⟨ha1, hb1⟩ := hQ_emid k₁ (by omega) (by omega)
          rw [ha1, hb1]
          by_cases h2_0 : k₂.1 = 0
          · have hk2 : k₂ = ⟨0, by omega⟩ := Fin.ext h2_0
            rw [hk2, hQ_e0.1, hQ_e0.2]
            exact (hconn_vs_P q_P (k₁.1 - 1) (by omega) (mem_hullVertices_iff.mp hqP).1
              hc1.2.2.1).swap_left.symm
          · by_cases h2_l : k₂.1 = P.length
            · have hk2 : k₂ = ⟨P.length, by omega⟩ := Fin.ext h2_l
              rw [hk2, hQ_elast.1, hQ_elast.2]
              exact (hconn_vs_P p_I (k₁.1 - 1) (by omega) (mem_hullVertices_iff.mp hpI).1
                hc2.2.2.1).symm
            · obtain ⟨ha2, hb2⟩ := hQ_emid k₂ (by omega) (by omega)
              rw [ha2, hb2]
              exact hP_seg (k₁.1 - 1) (k₂.1 - 1) (by omega) (by omega)
                (fun h ↦ hk12 (Fin.ext (by omega)))
    refine ⟨Q, isSimplePolygonSeq_iff.mpr
        ⟨by omega, hQ_nd, hQ_mem, (isSimplePolygonList_iff.mp hQ_simp).2.2, hQ_open⟩,
      fun x hx ↦ ?_, ?_⟩
    · have hP_tf : P.toFinset = I := Finset.eq_of_subset_of_card_le
        (fun y hy ↦ hP_mem y (List.mem_toFinset.mp hy))
        (by rw [List.toFinset_card_of_nodup hP_nd, hP_len])
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hP_tf.symm ▸ hx)))
    · have hh₁_notI' : h₁ ∉ interiorPoints S := hh₁_notI
      simp only [Q, List.filter_cons, decide_eq_false hh₁_notI', Bool.false_eq_true, ↓reduceIte]
      exact List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hP_mem x hx)
  · -- **Case 2**: `0 ≤ orient2D p_I b_p h₁`. Pick `h₂ ∈ hullVertices S` with
    -- `orient2D p_I b_p h₂ < 0` and close `P` via an arc of `hullBoundaryCycle S`!
    push Not at hcase1
    obtain ⟨h₂, hh₂_hv, hh₂_neg⟩ := exists_hullVertex_neg_orient2D (Finset.Subset.rfl : I ⊆ I)
      (mem_hullVertices_iff.mp hpI).1 hpb
    have hh₂_H : h₂ ∈ H := hullVertices_subset_hullBoundaryPoints S hh₂_hv
    have hh12_ne : h₁ ≠ h₂ := fun h ↦ by rw [h] at hcase1; linarith
    have hc2 := hconn_props p_I b_p h₂ (mem_hullVertices_iff.mp hpI).1 hh₂_H hI_nonneg_p hh₂_neg
    have hdisj_conn : Disjoint (segment ℝ q_P h₁) (segment ℝ p_I h₂) := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      rcases hz1 with ⟨a₁, b₁, ha₁, hb₁, hs1, rfl⟩
      have hqp_pos := hb_p_pos q_P (Finset.mem_erase.mpr ⟨hqP_ne, (mem_hullVertices_iff.mp hqP).1⟩)
      have hz_ge : 0 ≤ orient2D p_I b_p (a₁ • q_P + b₁ • h₁) := by
        rw [orient2D_combo p_I b_p q_P h₁ hs1]; nlinarith
      rcases hz2 with ⟨a₂, b₂, ha₂, hb₂, hs2, hcomb2⟩
      have hz_le : orient2D p_I b_p (a₁ • q_P + b₁ • h₁) ≤ 0 := by
        rw [← hcomb2, orient2D_combo p_I b_p p_I h₂ hs2, orient2D_self_outer]; nlinarith
      have hz0 : orient2D p_I b_p (a₁ • q_P + b₁ • h₁) = 0 := le_antisymm hz_le hz_ge
      rw [← hcomb2, orient2D_combo p_I b_p p_I h₂ hs2, orient2D_self_outer] at hz0
      have hb2_0 : b₂ = 0 := by nlinarith
      have hz_eq_p : a₁ • q_P + b₁ • h₁ = p_I := by
        rw [← hcomb2, hb2_0, show a₂ = 1 by linarith]; simp
      have hp_in_1 : p_I ∈ segment ℝ q_P h₁ := ⟨a₁, b₁, ha₁, hb₁, hs1, hz_eq_p⟩
      have hp_eq_q : p_I = q_P := Set.mem_singleton_iff.mp
        (hc1.2.2.1 ⟨hp_in_1, subset_convexHull ℝ _
          (Finset.mem_coe.mpr (mem_hullVertices_iff.mp hpI).1)⟩)
      exact hqP_ne hp_eq_q.symm
    let C := hullBoundaryCycle S
    have hC_simp := isSimplePolygonSeq_hullBoundaryCycle hnc
    rcases isSimplePolygonSeq_iff.mp hC_simp with ⟨hC_len3, hC_nd, hC_mem, hC_list, hC_open⟩
    have hClen3 : 3 ≤ C.length := hC_len3
    obtain ⟨i₂, hi₂, hi₂_eq⟩ := List.getElem_of_mem ((mem_hullBoundaryCycle_iff hnc).mpr hh₂_H)
    have hi₂' : i₂ < C.length := hi₂
    let C_rot := C.rotate i₂
    have hCrot_nd : C_rot.Nodup := List.nodup_rotate.mpr hC_nd
    have hCrot_0 : C_rot[0]'(by rw [List.length_rotate]; omega) = h₂ := by
      simp only [C_rot, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hi₂']; exact hi₂_eq
    obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem
      (List.mem_rotate.mpr ((mem_hullBoundaryCycle_iff hnc).mpr hh₁_H))
    have hm_lt' : m < C.length := by simpa [C_rot, List.length_rotate] using hm_lt
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      subst hm0; exact hh12_ne (hm_eq.symm.trans hCrot_0)
    let arc := C_rot.take (m + 1)
    have harc_len : arc.length = m + 1 := by
      rw [List.length_take, List.length_rotate]; omega
    have harc_nd : arc.Nodup := hCrot_nd.sublist (List.take_sublist _ _)
    have harc_H : ∀ x ∈ arc, x ∈ H := fun x hx ↦
      (mem_hullBoundaryCycle_iff hnc).mp (List.mem_rotate.mp (List.mem_of_mem_take hx))
    have harc_0 : arc[0]'(by omega) = h₂ := by
      rw [List.getElem_take]; exact hCrot_0
    have harc_last : arc[m]'(by omega) = h₁ := by
      rw [List.getElem_take]; exact hm_eq
    let Q := P ++ arc
    have hQ_len : Q.length = P.length + (m + 1) := by rw [List.length_append, harc_len]
    have hQ_nd : Q.Nodup := by
      rw [List.nodup_append]
      refine ⟨hP_nd, harc_nd, fun x hxP y hyA hxy ↦ ?_⟩
      subst hxy
      exact (mem_hullBoundaryPoints_iff.mp (harc_H x hyA)).2.2
        (mem_interiorPoints_iff.mp (hP_mem x hxP)).2
    have hQ_mem : ∀ x ∈ Q, x ∈ S := fun x hx ↦ by
      rcases List.mem_append.mp hx with h | h
      · exact (mem_interiorPoints_iff.mp (hP_mem x h)).1
      · exact (mem_hullBoundaryPoints_iff.mp (harc_H x h)).1
    -- Edge classification of `Q = P ++ arc`:
    -- (A) `k < P.length - 1`: edge `(P[k], P[k+1])` inside `ch I`
    -- (B) `k = P.length - 1`: bridge `(p_I, h₂)`
    -- (C) `P.length ≤ k < P.length + m`: edge of `C` on `frontier (ch S)`
    -- (D) `k = P.length + m`: bridge `(h₁, q_P)`
    have hQ_A : ∀ (k : Fin Q.length) (hk : k.1 < P.length - 1),
        polyOfList Q k = P[k.1]'(by omega) ∧
        polyOfList Q (finRotate Q.length k) = P[k.1 + 1]'(by omega) := fun k hk ↦ by
      refine ⟨by rw [polyOfList_apply]; simp only [Q,
        List.getElem_append_left (by omega : k.1 < P.length)], ?_⟩
      have hrot : (finRotate Q.length k).1 = k.1 + 1 := by
        rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]
      simp only [polyOfList_apply, hrot, Q,
        List.getElem_append_left (by omega : k.1 + 1 < P.length)]
    have hQ_B : polyOfList Q ⟨P.length - 1, by omega⟩ = p_I ∧
        polyOfList Q (finRotate Q.length ⟨P.length - 1, by omega⟩) = h₂ := by
      refine ⟨?_, ?_⟩
      · rw [polyOfList_apply]
        rw [List.getElem_append_left (by omega : P.length - 1 < P.length)]; exact hPlast
      · have hrot : (finRotate Q.length ⟨P.length - 1, by omega⟩).1 = P.length := by
          rw [finRotate_val_eq]; dsimp only
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
        simp only [polyOfList_apply, hrot, Q, List.getElem_append_right le_rfl, Nat.sub_self]
        exact harc_0
    have hQ_C : ∀ (k : Fin Q.length), P.length ≤ k.1 → k.1 < P.length + m →
        let idx : Fin C.length := ⟨(k.1 - P.length + i₂) % C.length, Nat.mod_lt _ (by omega)⟩
        polyOfList Q k = polyOfList C idx ∧
        polyOfList Q (finRotate Q.length k) = polyOfList C (finRotate C.length idx) := by
      intro k hk1 hk2; dsimp only
      refine ⟨?_, ?_⟩
      · rw [polyOfList_apply, polyOfList_apply]
        simp only [Q, List.getElem_append_right hk1, arc, List.getElem_take, C_rot,
          List.getElem_rotate]
      · have hrotQ : (finRotate Q.length k).1 = k.1 + 1 := by
          rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]
        have hrotC : (finRotate C.length ⟨(k.1 - P.length + i₂) % C.length,
            Nat.mod_lt _ (by omega)⟩).1 = ((k.1 - P.length + i₂) % C.length + 1) % C.length :=
          finRotate_val_eq _
        simp only [polyOfList_apply, hrotQ, hrotC, Q,
          List.getElem_append_right (by omega : P.length ≤ k.1 + 1), arc,
          List.getElem_take, C_rot, List.getElem_rotate]
        congr 1
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
    have hQ_D : polyOfList Q ⟨P.length + m, by omega⟩ = h₁ ∧
        polyOfList Q (finRotate Q.length ⟨P.length + m, by omega⟩) = q_P := by
      refine ⟨?_, ?_⟩
      · rw [polyOfList_apply, List.getElem_append_right (by omega : P.length ≤ P.length + m)]
        simp only [Nat.add_sub_cancel_left]; exact harc_last
      · have hrot : (finRotate Q.length ⟨P.length + m, by omega⟩).1 = 0 := by
          rw [finRotate_val_eq]; dsimp only
          rw [show P.length + m + 1 = Q.length by omega, Nat.mod_self]
        simp only [polyOfList_apply, hrot, Q, List.getElem_append_left (by omega : 0 < P.length)]
        exact hP0
    have hQ_open : ∀ k : Fin Q.length,
        Disjoint (openSegment ℝ (polyOfList Q k) (polyOfList Q (finRotate Q.length k)))
          (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro k
      have hk_lt := k.isLt
      by_cases h1 : k.1 < P.length - 1
      · obtain ⟨ha, hb⟩ := hQ_A k h1; rw [ha, hb]; exact hP_edge_open_S k.1 (by omega)
      · by_cases h2 : k.1 = P.length - 1
        · rw [show k = ⟨P.length - 1, by omega⟩ from Fin.ext h2, hQ_B.1, hQ_B.2]; exact hc2.2.1
        · by_cases h3 : k.1 < P.length + m
          · obtain ⟨ha, hb⟩ := hQ_C k (by omega) h3; rw [ha, hb]; exact hC_open _
          · rw [show k = ⟨P.length + m, by omega⟩ from Fin.ext (show k.1 = P.length + m by omega),
              hQ_D.1, hQ_D.2, openSegment_symm]; exact hc1.2.1
    have hQ_simp : IsSimplePolygonList Q := by
      refine isSimplePolygonList_of_segmentsNoncrossing (by omega) hQ_nd fun k₁ k₂ hk12 ↦ ?_
      have hk1_lt := k₁.isLt; have hk2_lt := k₂.isLt
      have hnc_of_sub : ∀ {a b c d : EuclideanSpace ℝ (Fin 2)} (w : EuclideanSpace ℝ (Fin 2)),
          segment ℝ a b ∩ segment ℝ c d ⊆ {w} →
          w ∈ ({a, b} : Set _) → w ∉ openSegment ℝ c d → SegmentsNoncrossing a b c d := by
        intro a b c d w hinter hw1 hnot_op
        rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
        have hzw : z = w := Set.mem_singleton_iff.mp (hinter ⟨hz1, hz2⟩)
        subst z; exact ⟨hw1, (mem_segment_iff_open_or_end.mp hz2).resolve_left hnot_op⟩
      have hnot_op_P : ∀ (j : ℕ) (hj : j + 1 < P.length) (x : EuclideanSpace ℝ (Fin 2)),
          x ∈ I → x ∉ openSegment ℝ (P[j]'(by omega)) (P[j + 1]'hj) := fun j hj x hx hop ↦
        Set.disjoint_left.mp (hP_open j hj) hop (Finset.mem_coe.mpr hx)
      have hnot_op_C : ∀ (idx : Fin C.length) (x : EuclideanSpace ℝ (Fin 2)),
          x ∈ H → x ∉ openSegment ℝ (polyOfList C idx) (polyOfList C (finRotate C.length idx)) :=
        fun idx x hx hop ↦
          Set.disjoint_left.mp (hC_open idx) hop
            (Finset.mem_coe.mpr (mem_hullBoundaryPoints_iff.mp hx).1)
      -- Classify `k₁` and `k₂` into 4 zones: A (< P.len - 1), B (= P.len - 1), C (P.len .. P.len +
      -- m - 1), D (= P.len + m).
      by_cases h1A : k₁.1 < P.length - 1
      · obtain ⟨ha1, hb1⟩ := hQ_A k₁ h1A; rw [ha1, hb1]
        by_cases h2A : k₂.1 < P.length - 1
        · obtain ⟨ha2, hb2⟩ := hQ_A k₂ h2A; rw [ha2, hb2]
          exact hP_seg k₁.1 k₂.1 (by omega) (by omega) (fun h ↦ hk12 (Fin.ext h))
        · by_cases h2B : k₂.1 = P.length - 1
          · rw [show k₂ = ⟨P.length - 1, by omega⟩ from Fin.ext h2B, hQ_B.1, hQ_B.2]
            apply SegmentsNoncrossing.symm
            exact hnc_of_sub p_I (fun z ⟨hz1, hz2⟩ ↦ hc2.2.2.1 ⟨hz1,
              hP_edge_ch k₁.1 (by omega) hz2⟩)
              (Or.inl rfl) (hnot_op_P k₁.1 (by omega) p_I (mem_hullVertices_iff.mp hpI).1)
          · by_cases h2C : k₂.1 < P.length + m
            · obtain ⟨ha2, hb2⟩ := hQ_C k₂ (by omega) h2C; rw [ha2, hb2, segmentsNoncrossing_iff]
              intro z ⟨hz1, hz2⟩
              exact False.elim (((hullBoundaryCycle_edge_spec hnc _).2.1 hz2).2
                (hch_I_int (hP_edge_ch k₁.1 (by omega) hz1)))
            · rw [show k₂ = ⟨P.length + m, by omega⟩ from
                Fin.ext (show k₂.1 = P.length + m by omega), hQ_D.1, hQ_D.2]
              apply SegmentsNoncrossing.symm
              exact hnc_of_sub q_P (fun z ⟨hz1, hz2⟩ ↦
                  hc1.2.2.1 ⟨by rw [segment_symm]; exact hz1, hP_edge_ch k₁.1 (by omega) hz2⟩)
                (Or.inr rfl) (hnot_op_P k₁.1 (by omega) q_P (mem_hullVertices_iff.mp hqP).1)
      · by_cases h1B : k₁.1 = P.length - 1
        · rw [show k₁ = ⟨P.length - 1, by omega⟩ from Fin.ext h1B, hQ_B.1, hQ_B.2]
          by_cases h2A : k₂.1 < P.length - 1
          · obtain ⟨ha2, hb2⟩ := hQ_A k₂ h2A; rw [ha2, hb2]
            exact hnc_of_sub p_I
              (fun z ⟨hz1, hz2⟩ ↦ hc2.2.2.1 ⟨hz1, hP_edge_ch k₂.1 (by omega) hz2⟩)
              (Or.inl rfl) (hnot_op_P k₂.1 (by omega) p_I (mem_hullVertices_iff.mp hpI).1)
          · by_cases h2B : k₂.1 = P.length - 1
            · exact False.elim (hk12 (Fin.ext (by omega)))
            · by_cases h2C : k₂.1 < P.length + m
              · obtain ⟨ha2, hb2⟩ := hQ_C k₂ (by omega) h2C; rw [ha2, hb2]
                exact hnc_of_sub h₂
                  (fun z ⟨hz1, hz2⟩ ↦ hc2.2.2.2 ⟨hz1, (hullBoundaryCycle_edge_spec hnc _).2.1 hz2⟩)
                  (Or.inr rfl) (hnot_op_C _ h₂ hh₂_H)
              · rw [show k₂ = ⟨P.length + m, by omega⟩ from
                  Fin.ext (show k₂.1 = P.length + m by omega), hQ_D.1, hQ_D.2,
                  segmentsNoncrossing_iff]
                intro z ⟨hz1, hz2⟩
                rw [segment_symm] at hz2
                exact False.elim (Set.disjoint_left.mp hdisj_conn hz2 hz1)
        · by_cases h1C : k₁.1 < P.length + m
          · obtain ⟨ha1, hb1⟩ := hQ_C k₁ (by omega) h1C; rw [ha1, hb1]
            by_cases h2A : k₂.1 < P.length - 1
            · obtain ⟨ha2, hb2⟩ := hQ_A k₂ h2A; rw [ha2, hb2, segmentsNoncrossing_iff]
              intro z ⟨hz1, hz2⟩
              exact False.elim (((hullBoundaryCycle_edge_spec hnc _).2.1 hz1).2
                (hch_I_int (hP_edge_ch k₂.1 (by omega) hz2)))
            · by_cases h2B : k₂.1 = P.length - 1
              · rw [show k₂ = ⟨P.length - 1, by omega⟩ from Fin.ext h2B, hQ_B.1, hQ_B.2]
                apply SegmentsNoncrossing.symm
                exact hnc_of_sub h₂
                  (fun z ⟨hz1, hz2⟩ ↦ hc2.2.2.2 ⟨hz1, (hullBoundaryCycle_edge_spec hnc _).2.1 hz2⟩)
                  (Or.inr rfl) (hnot_op_C _ h₂ hh₂_H)
              · by_cases h2C : k₂.1 < P.length + m
                · obtain ⟨ha2, hb2⟩ := hQ_C k₂ (by omega) h2C; rw [ha2, hb2]
                  have hidx_ne : (⟨(k₁.1 - P.length + i₂) % C.length, Nat.mod_lt _ (by omega)⟩ :
                      Fin C.length) ≠
                      ⟨(k₂.1 - P.length + i₂) % C.length, Nat.mod_lt _ (by omega)⟩ := by
                    intro heq
                    have hv := congrArg Fin.val heq; dsimp only at hv
                    have hlt1 : k₁.1 - P.length < C.length := by omega
                    have hlt2 : k₂.1 - P.length < C.length := by omega
                    have hs1 : ((k₁.1 - P.length + i₂) % C.length + (C.length - i₂)) % C.length =
                        k₁.1 - P.length := by
                      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                        show k₁.1 - P.length + i₂ + (C.length - i₂) =
                          k₁.1 - P.length + C.length by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
                    have hs2 : ((k₂.1 - P.length + i₂) % C.length + (C.length - i₂)) % C.length =
                        k₂.1 - P.length := by
                      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                        show k₂.1 - P.length + i₂ + (C.length - i₂) =
                          k₂.1 - P.length + C.length by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
                    rw [hv] at hs1; exact hk12 (Fin.ext (by omega))
                  have hC_sl : IsSimplePolygonList C :=
                    isSimplePolygonList_iff.mpr ⟨hC_len3, hC_nd, hC_list⟩
                  exact hC_sl.segmentsNoncrossing hidx_ne
                · rw [show k₂ = ⟨P.length + m, by omega⟩ from
                    Fin.ext (show k₂.1 = P.length + m by omega), hQ_D.1, hQ_D.2]
                  apply SegmentsNoncrossing.symm
                  exact hnc_of_sub h₁
                    (fun z ⟨hz1, hz2⟩ ↦ hc1.2.2.2
                      ⟨by rw [segment_symm]; exact hz1,
                        (hullBoundaryCycle_edge_spec hnc _).2.1 hz2⟩)
                    (Or.inl rfl) (hnot_op_C _ h₁ hh₁_H)
          · rw [show k₁ = ⟨P.length + m, by omega⟩ from
              Fin.ext (show k₁.1 = P.length + m by omega), hQ_D.1, hQ_D.2]
            by_cases h2A : k₂.1 < P.length - 1
            · obtain ⟨ha2, hb2⟩ := hQ_A k₂ h2A; rw [ha2, hb2]
              exact hnc_of_sub q_P
                (fun z ⟨hz1, hz2⟩ ↦ hc1.2.2.1
                  ⟨by rw [segment_symm]; exact hz1, hP_edge_ch k₂.1 (by omega) hz2⟩)
                (Or.inr rfl) (hnot_op_P k₂.1 (by omega) q_P (mem_hullVertices_iff.mp hqP).1)
            · by_cases h2B : k₂.1 = P.length - 1
              · rw [show k₂ = ⟨P.length - 1, by omega⟩ from Fin.ext h2B, hQ_B.1, hQ_B.2,
                  segmentsNoncrossing_iff]
                intro z ⟨hz1, hz2⟩; rw [segment_symm] at hz1
                exact False.elim (Set.disjoint_left.mp hdisj_conn hz1 hz2)
              · by_cases h2C : k₂.1 < P.length + m
                · obtain ⟨ha2, hb2⟩ := hQ_C k₂ (by omega) h2C; rw [ha2, hb2]
                  exact hnc_of_sub h₁
                    (fun z ⟨hz1, hz2⟩ ↦ hc1.2.2.2
                      ⟨by rw [segment_symm]; exact hz1,
                        (hullBoundaryCycle_edge_spec hnc _).2.1 hz2⟩)
                    (Or.inl rfl) (hnot_op_C _ h₁ hh₁_H)
                · exact False.elim (hk12 (Fin.ext (by omega)))
    refine ⟨Q, isSimplePolygonSeq_iff.mpr
        ⟨by omega, hQ_nd, hQ_mem, (isSimplePolygonList_iff.mp hQ_simp).2.2, hQ_open⟩,
      fun x hx ↦ ?_, ?_⟩
    · have hP_tf : P.toFinset = I := Finset.eq_of_subset_of_card_le
        (fun y hy ↦ hP_mem y (List.mem_toFinset.mp hy))
        (by rw [List.toFinset_card_of_nodup hP_nd, hP_len])
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (hP_tf.symm ▸ hx)))
    · rw [List.filter_append]
      have h1 : P.filter (fun x ↦ decide (x ∈ I)) = P :=
        List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hP_mem x hx)
      have h2 : arc.filter (fun x ↦ decide (x ∈ I)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by
          simp only [decide_eq_true_eq]
          exact fun hxI ↦ (mem_hullBoundaryPoints_iff.mp (harc_H x hx)).2.2
            (mem_interiorPoints_iff.mp hxI).2
      rw [h1, h2, List.append_nil]

/-! ### 4. Lemma `lem:inner-ham` (Section 4.3, L492–511) -/

/-- **Lemma `lem:inner-ham`** (Section 4.3, L492–511): There exists a universal constant `c > 0`
such that for every nonempty finite planar point set `S` with at most `|S| / 7` points on any line
and at most `|S| / 7` points on the convex hull boundary,
`Real.exp (c * |S|) ≤ numPolygonalizations S`. -/
theorem exists_exp_polygonalizations_of_few_collinear_few_hull :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
      S.Nonempty →
      (∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b →
        (S.filter (fun x ↦ orient2D a b x = 0)).card ≤ S.card / 7) →
      (hullBoundaryPoints S).card ≤ S.card / 7 →
      Real.exp (c * (S.card : ℝ)) ≤ (numPolygonalizations S : ℝ) := by
  classical
  obtain ⟨c₀, hc₀_pos, hlem_nongen⟩ := exists_exp_hamPaths_endpoints_of_few_collinear
  -- Choose `c := min (Real.log 2 / 2) (c₀ / 4)` and threshold `N₀` so for `S.card ≥ N₀`,
  -- `2 * Real.exp (c * S.card) ≤ Real.exp (c₀ * (6 * S.card / 7))`, while for `S.card < N₀`
  -- we use `3 ≤ numPolygonalizations S` (adjusting `c` by `1 / (N₀ + 1)`).
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 14 ≤ N₀ ∧ Real.log 2 ≤ (c₀ / 4) * (N₀ : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log 2 / (c₀ / 4))
    refine ⟨max 14 m, le_max_left _ _, ?_⟩
    have hc4 : 0 < c₀ / 4 := by linarith
    have hm' : Real.log 2 / (c₀ / 4) < ((max 14 m : ℕ) : ℝ) :=
      lt_of_lt_of_le hm (by exact_mod_cast le_max_right 14 m)
    rw [div_lt_iff₀ hc4] at hm'; linarith
  let c := min (c₀ / 4) (Real.log 3 / (N₀ : ℝ))
  have hc_pos : 0 < c := lt_min (by linarith)
    (div_pos (Real.log_pos (by norm_num)) (Nat.cast_pos.mpr (by omega)))
  refine ⟨c, hc_pos, fun S hS_ne hcol hhull ↦ ?_⟩
  -- `hcol` + `S.Nonempty` forces `14 ≤ S.card`!
  have hS14 : 14 ≤ S.card := by
    have hS2 : 2 ≤ S.card := by
      by_contra hlt; push Not at hlt
      obtain ⟨p, hp⟩ := hS_ne
      let q_off : EuclideanSpace ℝ (Fin 2) := p + !₂[(1 : ℝ), 0]
      have hpq : p ≠ q_off := fun h ↦ by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
        simp [q_off] at this
      have hge1 : 1 ≤ (S.filter (fun x ↦ orient2D p q_off x = 0)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, orient2D_self_outer p q_off⟩⟩
      have := hcol p q_off hpq; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hsub : ({u, v} : Finset _) ⊆ S.filter (fun x ↦ orient2D u v x = 0) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxu | hxv
      · rw [hxu]; exact Finset.mem_filter.mpr ⟨hu, orient2D_self_outer u v⟩
      · rw [hxv]; exact Finset.mem_filter.mpr ⟨hv, orient2D_self_right u v⟩
    have hge2 : 2 ≤ (S.filter (fun x ↦ orient2D u v x = 0)).card := by
      simpa [Finset.card_pair huv] using Finset.card_le_card hsub
    have := hcol u v huv; omega
  let I := interiorPoints S
  have hpart := card_interiorPoints_add_card_hullBoundaryPoints S
  have hI_card_ge : S.card - S.card / 7 ≤ I.card := by dsimp only [I]; omega
  have hI_12 : 12 ≤ I.card := by omega
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hnc := not_collinear_of_interiorPoints_nonempty hI_ne
  -- For `S.card ≤ N₀`, use `3 ≤ (hullBoundaryPoints S).card ≤ numPolygonalizations S`!
  by_cases hsmall : S.card ≤ N₀
  · have h3 : 3 ≤ numPolygonalizations S := by
      have h1 := card_hullBoundaryPoints_le_numPolygonalizations_of_inhull_pos hI_ne
      have h2 := three_le_length_hullBoundaryCycle hnc
      have htf : (hullBoundaryCycle S).toFinset = hullBoundaryPoints S := by
        ext x; rw [List.mem_toFinset, mem_hullBoundaryCycle_iff hnc]
      have h3' : (hullBoundaryCycle S).length = (hullBoundaryPoints S).card := by
        rw [← htf, List.toFinset_card_of_nodup (nodup_hullBoundaryCycle hnc)]
      omega
    have hexp_le : Real.exp (c * (S.card : ℝ)) ≤ 3 := by
      calc Real.exp (c * (S.card : ℝ))
          ≤ Real.exp ((Real.log 3 / (N₀ : ℝ)) * (N₀ : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 : c ≤ Real.log 3 / (N₀ : ℝ) := min_le_right _ _
            have h2 : (S.card : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hsmall
            nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 3),
              div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)) (Nat.cast_nonneg N₀)]
        _ = Real.exp (Real.log 3) := by
            rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr (by omega : 0 < N₀)).ne']
        _ = 3 := Real.exp_log (by norm_num)
    exact hexp_le.trans (by exact_mod_cast h3)
  · -- Large case `N₀ < S.card`: apply `lem:nongen` on `I` and Steinhaus-complete each path!
    have hI_col : ∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b →
        (I.filter (fun x ↦ orient2D a b x = 0)).card ≤ I.card / 6 := by
      intro a b hab
      have hsub : I.filter (fun x ↦ orient2D a b x = 0) ⊆
          S.filter (fun x ↦ orient2D a b x = 0) :=
        Finset.filter_subset_filter _ (fun x hx ↦ (mem_interiorPoints_iff.mp hx).1)
      have hle := (Finset.card_le_card hsub).trans (hcol a b hab)
      omega
    have hhv_ne : (hullVertices I).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨x, hx⟩ := hI_ne
      have hxch : x ∈ convexHull ℝ (hullVertices I : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [convexHull_hullVertices_eq]; exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hx)
      rw [hempty, Finset.coe_empty, convexHull_empty] at hxch; exact hxch
    obtain ⟨p_I, hp_I⟩ := hhv_ne
    obtain ⟨L_I, hLI_card, hLI_spec⟩ := hlem_nongen I hI_col p_I hp_I
    have hex_comp : ∀ P ∈ L_I, ∃ C : List (EuclideanSpace ℝ (Fin 2)),
        IsPolygonalizationSeq S C ∧
        (C.filter (fun x ↦ decide (x ∈ I))).IsRotated P := by
      intro P hP
      obtain ⟨hP_ham, hP_lt, q_P, hq_P, hP_hd⟩ := hLI_spec P hP
      obtain ⟨hqP_ne, hqP_hv⟩ := Finset.mem_erase.mp hq_P
      obtain ⟨Q, hQ_simp, hQ_I, hQ_filt⟩ :=
        extend_inner_hamPath_to_simplePolygon hP_ham hqP_hv hp_I hqP_ne hP_hd hP_lt
      obtain ⟨C, hC_poly, hC_rot⟩ := steinhaus_complete hnc hQ_simp hQ_I
      exact ⟨C, hC_poly, hQ_filt ▸ hC_rot⟩
    -- Map `P ∈ L_I` to `Polygonalization S`; each fiber has size `≤ 2`!
    let φ : {P // P ∈ L_I} → Polygonalization S := fun ⟨P, hP⟩ ↦
      Polygonalization.mk (hex_comp P hP).choose (hex_comp P hP).choose_spec.1
    -- Helper: two `Nodup` lists with the same last element that are rotations are equal.
    have hrot_eq_of_last : ∀ {l₁ l₂ : List (EuclideanSpace ℝ (Fin 2))},
        l₁.Nodup → l₁.getLast? = some p_I → l₂.getLast? = some p_I →
        l₁.IsRotated l₂ → l₁ = l₂ := by
      intro l₁ l₂ hnd₁ hlt₁ hlt₂ ⟨k, hk⟩
      subst hk
      have hne₁ : l₁ ≠ [] := by intro h; simp [h] at hlt₁
      have hne₂ : l₁.rotate k ≠ [] := by intro h; simp [h] at hlt₂
      have hpos : 0 < l₁.length := List.length_pos_of_ne_nil hne₁
      have hl1_last : l₁[l₁.length - 1]'(by omega) = p_I := by
        rw [List.getLast?_eq_some_getLast hne₁, Option.some.injEq, List.getLast_eq_getElem] at hlt₁
        exact hlt₁
      have hl2_last : l₁[(l₁.length - 1 + k) % l₁.length]'(Nat.mod_lt _ hpos) = p_I := by
        rw [List.getLast?_eq_some_getLast hne₂, Option.some.injEq, List.getLast_eq_getElem] at hlt₂
        simpa [List.length_rotate, List.getElem_rotate] using hlt₂
      have hidx_eq := (List.Nodup.getElem_inj_iff hnd₁).mp (hl2_last.trans hl1_last.symm)
      have hk_mod : k % l₁.length = 0 := by
        have h1 : (l₁.length - 1 + k % l₁.length) % l₁.length = l₁.length - 1 := by
          rw [Nat.add_mod_mod]; exact hidx_eq
        have hlt_k := Nat.mod_lt k hpos
        by_cases h0 : k % l₁.length = 0
        · exact h0
        · rw [show l₁.length - 1 + k % l₁.length = (k % l₁.length - 1) + l₁.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
      rw [← List.rotate_mod, hk_mod, List.rotate_zero]
    have hfiber_le2 : ∀ y : Polygonalization S,
        (Finset.univ.filter (fun x : {P // P ∈ L_I} ↦ φ x = y)).card ≤ 2 := by
      intro y
      by_contra hgt; push Not at hgt
      have h3 := Finset.card_le_card (Finset.Subset.rfl :
        Finset.univ.filter (fun x : {P // P ∈ L_I} ↦ φ x = y) ⊆ _)
      obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := Finset.one_lt_card.mp (by omega :
        1 < (Finset.univ.filter (fun x : {P // P ∈ L_I} ↦ φ x = y)).card)
      have hne3 : ((Finset.univ.filter (fun x : {P // P ∈ L_I} ↦ φ x =
        y)).erase x₁ |>.erase x₂).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hx₂⟩),
          Finset.card_erase_of_mem hx₁]; omega
      obtain ⟨x₃, hx₃'⟩ := hne3
      obtain ⟨h32, hx₃''⟩ := Finset.mem_erase.mp hx₃'
      obtain ⟨h31, hx₃⟩ := Finset.mem_erase.mp hx₃''
      have hsame_rot : ∀ a b : {P // P ∈ L_I}, φ a = φ b →
          a.1.IsRotated b.1 ∨ a.1.IsRotated b.1.reverse := by
        intro a b hab
        have hrot := (Polygonalization.mk_eq_mk_iff (hex_comp a.1 a.2).choose_spec.1
          (hex_comp b.1 b.2).choose_spec.1).mp hab
        have ha_r := (hex_comp a.1 a.2).choose_spec.2
        have hb_r := (hex_comp b.1 b.2).choose_spec.2
        rcases hrot with h | h
        · exact Or.inl ((ha_r.symm.trans (filter_isRotated_of_isRotated _ h)).trans hb_r)
        · have hrev : ((hex_comp b.1 b.2).choose.reverse.filter
              (fun x ↦ decide (x ∈ I))).IsRotated b.1.reverse := by
            rw [List.filter_reverse]; exact List.IsRotated.reverse hb_r
          exact Or.inr ((ha_r.symm.trans (filter_isRotated_of_isRotated _ h)).trans hrev)
      have heq12 := (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
      have heq13 := (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₃).2.symm
      have hnd1 := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp
        (hLI_spec x₁.1 x₁.2).1).2.1).1
      have hnd2 := (isNoncrossingPathSeq_iff.mp (isHamiltonianPathSeq_iff.mp
        (hLI_spec x₂.1 x₂.2).1).2.1).1
      have hlt1 := (hLI_spec x₁.1 x₁.2).2.1
      have hlt2 := (hLI_spec x₂.1 x₂.2).2.1
      have hlt3 := (hLI_spec x₃.1 x₃.2).2.1
      have h12_rev : x₁.1.IsRotated x₂.1.reverse :=
        (hsame_rot x₁ x₂ heq12).resolve_left fun hr ↦
          h12 (Subtype.ext (hrot_eq_of_last hnd1 hlt1 hlt2 hr))
      have h13_rev : x₁.1.IsRotated x₃.1.reverse :=
        (hsame_rot x₁ x₃ heq13).resolve_left fun hr ↦
          h31 (Subtype.ext (hrot_eq_of_last hnd1 hlt1 hlt3 hr).symm)
      have h23_rot : x₂.1.IsRotated x₃.1 := by
        have h := h12_rev.symm.trans h13_rev
        have h' := List.IsRotated.reverse h
        simpa [List.reverse_reverse] using h'
      exact h32 (Subtype.ext (hrot_eq_of_last hnd2 hlt2 hlt3 h23_rot).symm)
    have hcard_le : L_I.card ≤ 2 * numPolygonalizations S := by
      have hfin := Fintype.ofFinite (Polygonalization S)
      have hsum : (Finset.univ : Finset {P // P ∈ L_I}).card =
          ∑ y : Polygonalization S,
            (Finset.univ.filter (fun x : {P // P ∈ L_I} ↦ φ x = y)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t :=
          Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      have hle_sum : ∑ y : Polygonalization S,
          (Finset.univ.filter (fun x : {P // P ∈ L_I} ↦ φ x = y)).card ≤
          ∑ _y : Polygonalization S, 2 := Finset.sum_le_sum fun y _ ↦ hfiber_le2 y
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
        ← numPolygonalizations_eq, mul_comm] at hle_sum
      have hdom : (Finset.univ : Finset {P // P ∈ L_I}).card = L_I.card := by simp
      omega
    have hexp_chain : 2 * Real.exp (c * (S.card : ℝ)) ≤ Real.exp (c₀ * (I.card : ℝ)) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hc_le : c ≤ c₀ / 4 := min_le_left _ _
      have hS_gt : (N₀ : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : N₀ ≤ S.card)
      have hI_real : (S.card : ℝ) / 2 ≤ (I.card : ℝ) := by
        have hnat : S.card ≤ 2 * I.card := by omega
        have hcast : (S.card : ℝ) ≤ 2 * (I.card : ℝ) := by exact_mod_cast hnat
        linarith
      nlinarith [hN₀.2]
    have hcard_real : (L_I.card : ℝ) ≤ 2 * (numPolygonalizations S : ℝ) := by
      exact_mod_cast hcard_le
    linarith [hexp_chain.trans hLI_card]

end Papers.arxiv_2303_00147
