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
public import Papers.arxiv_2303_00147.CrossingFreeDefs
public import Papers.arxiv_2303_00147.CrossingFreeLeftEdge
public import Papers.arxiv_2303_00147.CrossingFreeTriangulation
public import Papers.arxiv_2303_00147.CrossingFreeTiling

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Stars and Euler Counts for Maximal Crossing-Free Graphs

Describes the cyclic star of edges and empty triangles around every interior vertex `v ∈ P` of a
maximal crossing-free graph `E` on `P ∪ {A, B, C}`, and establishes the exact Euler face and edge
counts by summing triangle interior angles:

* `exists_cyclic_neighbors_interior`: cyclic ordering of edges and empty triangles around `v ∈ P`.
* `card_emptyTriangles_eq`: `(emptyTriangles A B C P E).card = 2 * P.card + 1`.
* `card_edges_isMaxCF_eq`: `E.card = 3 * P.card + 3`.

## Main results

* `exists_cyclic_neighbors_interior`
* `card_emptyTriangles_eq`
* `card_edges_isMaxCF_eq`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- Helper: if two neighbors `u₁, u₂` of `v` in a crossing-free graph have equal ray angle
`arg (toComplex (u₁ - v)) = arg (toComplex (u₂ - v))`, then `u₁ = u₂`. -/
private theorem eq_of_arg_sub_eq_of_cf {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} (hcf : IsCrossingFreeGraph V E)
    {v u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (h1 : s(v, u₁) ∈ E) (h2 : s(v, u₂) ∈ E)
    (harg : (toComplex (u₁ - v)).arg = (toComplex (u₂ - v)).arg) : u₁ = u₂ := by
  have hcf' := isCrossingFreeGraph_iff.mp hcf
  have hm1 := mem_allPairs_iff.mp (hcf'.1 h1)
  have hm2 := mem_allPairs_iff.mp (hcf'.1 h2)
  have hz1 : toComplex (u₁ - v) ≠ 0 := toComplex_sub_ne_zero hm1.2.2.symm
  have hz2 : toComplex (u₂ - v) ≠ 0 := toComplex_sub_ne_zero hm2.2.2.symm
  have heq := (Complex.arg_eq_arg_iff hz1 hz2).mp harg
  let r : ℝ := ‖toComplex (u₂ - v)‖ / ‖toComplex (u₁ - v)‖
  have hr_pos : 0 < r := div_pos (norm_pos_iff.mpr hz2) (norm_pos_iff.mpr hz1)
  have hvec : u₂ - v = r • (u₁ - v) := by
    apply toComplex.injective
    rw [map_smul, Complex.real_smul]
    simpa [r] using heq.symm
  rcases lt_trichotomy r 1 with hlt | hr1 | hgt
  · exfalso
    have hu₂_open : u₂ ∈ openSegment ℝ v u₁ := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨r, ⟨hr_pos, hlt⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module]
      have h1' : (1 - r) • v + r • u₁ = v + r • (u₁ - v) := by module
      rw [h1', ← hvec]; abel
    exact Set.disjoint_left.mp (hcf'.2.1 v u₁ h1) hu₂_open (Finset.mem_coe.mpr hm2.2.1)
  · rw [hr1, one_smul] at hvec
    exact (sub_left_inj.mp hvec).symm
  · exfalso
    have hu₁_open : u₁ ∈ openSegment ℝ v u₂ := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨r⁻¹, ⟨inv_pos.mpr hr_pos, inv_lt_one_of_one_lt₀ hgt⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module]
      have h1' : (1 - r⁻¹) • v + r⁻¹ • u₂ = v + r⁻¹ • (u₂ - v) := by module
      rw [h1', hvec, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]; abel
    exact Set.disjoint_left.mp (hcf'.2.1 v u₂ h2) hu₁_open (Finset.mem_coe.mpr hm1.2.1)

/-- Helper: equal quotient arguments `(z₁ / z₀).arg = (z₂ / z₀).arg` imply `z₁.arg = z₂.arg`. -/
private theorem arg_eq_of_div_arg_eq {z₀ z₁ z₂ : ℂ} (h0 : z₀ ≠ 0) (h1 : z₁ ≠ 0) (h2 : z₂ ≠ 0)
    (h : (z₁ / z₀).arg = (z₂ / z₀).arg) : z₁.arg = z₂.arg := by
  have hq1 : z₁ / z₀ ≠ 0 := div_ne_zero h1 h0
  have hq2 : z₂ / z₀ ≠ 0 := div_ne_zero h2 h0
  have heq := (Complex.arg_eq_arg_iff hq1 hq2).mp h
  have hratio : ‖z₂ / z₀‖ / ‖z₁ / z₀‖ = ‖z₂‖ / ‖z₁‖ := by
    rw [norm_div, norm_div, div_div_div_cancel_right₀ (norm_pos_iff.mpr h0).ne']
  have hz2 : z₂ = ((‖z₂‖ / ‖z₁‖ : ℝ) : ℂ) * z₁ := by
    have hm : ((‖z₂ / z₀‖ / ‖z₁ / z₀‖ : ℝ) : ℂ) * (z₁ / z₀) = z₂ / z₀ := by
      simpa [Complex.ofReal_div] using heq
    rw [hratio] at hm
    have hm' := congrArg (· * z₀) hm
    rw [mul_assoc, div_mul_cancel₀ _ h0, div_mul_cancel₀ _ h0] at hm'
    exact hm'.symm
  rw [hz2, Complex.arg_real_mul _ (div_pos (norm_pos_iff.mpr h2) (norm_pos_iff.mpr h1))]

/-- Helper: if `{v, u, w}` is an empty triangle with `0 < orient2D v u w`, then no neighbor `u'`
of `v` in `E` can lie strictly inside the wedge `0 < orient2D v u u' ∧ 0 < orient2D v u' w`. -/
private theorem not_orient2D_wedge_of_emptyTriangle
    {A B C : EuclideanSpace ℝ (Fin 2)} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    {v u w u' : EuclideanSpace ℝ (Fin 2)}
    (ht : ({v, u, w} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ emptyTriangles A B C P E)
    (hpos : 0 < orient2D v u w) (hu' : s(v, u') ∈ E)
    (h1 : 0 < orient2D v u u') (h2 : 0 < orient2D v u' w) : False := by
  have ht' := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht)
  have huwv : 0 < orient2D u w v := by rw [orient2D_eq] at hpos ⊢; linarith
  have hwvu : 0 < orient2D w v u := by rw [orient2D_eq] at hpos ⊢; linarith
  have hbw_u : 0 < baryWeight u w v u' := by
    rw [baryWeight_eq, ← orient2D_eq]
    exact div_pos (by rw [orient2D_eq] at h2 ⊢; linarith) huwv
  have hbw_w : 0 < baryWeight w v u u' := by
    rw [baryWeight_eq, ← orient2D_eq]; exact div_pos h1 hwvu
  let d₀ := 2 * (|baryWeight v u w u' - 1| + 1)
  have hd₀_pos : 0 < d₀ := by positivity
  let δ : ℝ := min (1 / 2) (1 / d₀)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let y := AffineMap.lineMap v u' δ
  have hy_open : y ∈ openSegment ℝ v u' := by
    rw [openSegment_eq_image_lineMap]; exact ⟨δ, ⟨hδ0, hδ1⟩, rfl⟩
  have hy_int : y ∈ interior (convexHull ℝ ({v, u, w} : Set _)) := by
    rw [mem_interior_convexHull_triple_iff hpos.ne']
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [y]; rw [baryWeight_lineMap, baryWeight_self hpos.ne']
      have hle : δ ≤ 1 / d₀ := min_le_right _ _
      have hmul := (le_div_iff₀ hd₀_pos).mp hle
      have habs := neg_abs_le (baryWeight v u w u' - 1)
      dsimp only [d₀] at hmul; nlinarith only [hδ0, hmul, habs]
    · dsimp only [y]; rw [baryWeight_lineMap, baryWeight_third]; nlinarith only [hδ0, hbw_u]
    · dsimp only [y]; rw [baryWeight_lineMap, baryWeight_second]; nlinarith only [hδ0, hbw_w]
  have hcoe : (({v, u, w} : Finset _) : Set _) = {v, u, w} := by simp
  exact Set.disjoint_left.mp (ht'.2.2.2.2.2 v u' hu') hy_open (hcoe.symm ▸ hy_int)

/-- **Cyclic Star Structure Around an Interior Vertex**: For every interior vertex `v ∈ P` of a
maximal crossing-free graph `E` inside `Δ(A, B, C)`, its neighbor set admits a strictly
angle-sorted cyclic list `L` (`3 ≤ L.length`, `L.Nodup`) whose consecutive pairs `(L[i], L[i+1])`
form the exact empty triangles `{v, L[i], L[i+1]}` incident to `v`, with angles summing to `2π`. -/
theorem exists_cyclic_neighbors_interior {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hABC : 0 < orient2D A B C)
    (hP : ∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmax : IsMaxCF A B C P E) {v : EuclideanSpace ℝ (Fin 2)} (hvP : v ∈ P) :
    ∃ L : List (EuclideanSpace ℝ (Fin 2)),
      3 ≤ L.length ∧ L.Nodup ∧
      (∀ u, u ∈ L ↔ s(v, u) ∈ E) ∧
      (∀ i : Fin L.length,
        0 < orient2D v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) ∧
        ({v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} :
          Finset (EuclideanSpace ℝ (Fin 2))) ∈ emptyTriangles A B C P E) ∧
      (∀ t ∈ emptyTriangles A B C P E, v ∈ t →
        ∃! i : Fin L.length,
          t = {v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt}) ∧
      (∑ i : Fin L.length,
        triAngle v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt)) =
          2 * Real.pi := by
  classical
  let V := enclosedVerts A B C P
  have hmax' := isMaxCF_iff.mp hmax
  have hcf := isCrossingFreeGraph_iff.mp hmax'.1
  let N : Finset (EuclideanSpace ℝ (Fin 2)) := V.filter (fun u ↦ s(v, u) ∈ E)
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (toComplex (u - v)).arg
  have hN_iff : ∀ u, u ∈ N ↔ s(v, u) ∈ E := fun u ↦ by
    simp only [N, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_allPairs_iff.mp (hcf.1 h)).2.1, h⟩⟩
  have hN_ne : N.Nonempty := by
    have hv_hull : v ∈ convexHull ℝ ({A, B, C} : Set _) := interior_subset (hP v hvP)
    rw [← union_emptyTriangles_eq_convexHull hABC hP hmax] at hv_hull
    simp only [Set.mem_iUnion] at hv_hull
    obtain ⟨t, ht_T, hv_t⟩ := hv_hull
    have ht' := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)
    have hv_in_t : v ∈ t := ht'.2.2.2.2.1 v
      (mem_enclosedVerts_iff.mpr (Or.inr (Or.inr (Or.inr hvP)))) hv_t
    obtain ⟨u, hu_t, huv⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) v
    exact ⟨u, (hN_iff u).mpr (ht'.2.2.2.1 v hv_in_t u hu_t huv.symm)⟩
  let L : List (EuclideanSpace ℝ (Fin 2)) := N.toList.mergeSort (fun x y ↦ decide (θ x ≤ θ y))
  have hL_perm : L.Perm N.toList := List.mergeSort_perm _ _
  have hL_nd : L.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList N)
  have hL_mem : ∀ u, u ∈ L ↔ s(v, u) ∈ E := fun u ↦ by
    rw [hL_perm.mem_iff, Finset.mem_toList, hN_iff]
  have hL_pos : 0 < L.length := by
    obtain ⟨u, hu⟩ := hN_ne
    exact List.length_pos_of_mem ((hL_mem u).mpr ((hN_iff u).mp hu))
  have hL_sorted : L.Pairwise (fun x y ↦ θ x ≤ θ y) := by
    have hp := List.pairwise_mergeSort (le := fun x y ↦ decide (θ x ≤ θ y))
      (fun a b c hab hbc ↦
        decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total (θ a) (θ b) with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      N.toList
    exact hp.imp fun h ↦ of_decide_eq_true h
  have hL_strict : ∀ i j : Fin L.length, i < j → θ (L[i.1]'i.isLt) < θ (L[j.1]'j.isLt) := by
    intro i j hij
    have hle : θ (L[i.1]'i.isLt) ≤ θ (L[j.1]'j.isLt) := List.pairwise_iff_getElem.mp hL_sorted
      i.1 j.1 i.isLt j.isLt hij
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hu_eq : L[i.1]'i.isLt = L[j.1]'j.isLt := eq_of_arg_sub_eq_of_cf hmax'.1
      ((hL_mem _).mp (List.getElem_mem _)) ((hL_mem _).mp (List.getElem_mem _)) heq
    have := (List.Nodup.getElem_inj_iff hL_nd).mp hu_eq
    omega
  have hstep : ∀ i : Fin L.length,
      0 < orient2D v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) ∧
      ({v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} :
        Finset (EuclideanSpace ℝ (Fin 2))) ∈ emptyTriangles A B C P E := by
    intro i
    let u := L[i.1]'i.isLt
    have huv : s(v, u) ∈ E := (hL_mem u).mp (List.getElem_mem _)
    have huv_ne : u ≠ v := ((mem_allPairs_iff.mp (hcf.1 huv)).2.2).symm
    obtain ⟨q, hq_outer, hq_pos⟩ := exists_outer_left_of_interior hABC (hP v hvP) huv_ne
    have hqV : q ∈ V := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_outer
      rcases hq_outer with rfl | rfl | rfl <;> simp [V, mem_enclosedVerts_iff]
    obtain ⟨w, ⟨_, hw_pos, ht_mem⟩, _⟩ :=
      exists_unique_emptyTriangle_on_left_of_edge hmax huv ⟨q, hqV, hq_pos⟩
    have hw_E : s(v, w) ∈ E :=
      (isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_mem)).2.2.2.1 v (by simp) w (by simp)
        (fun h ↦ by rw [h, orient2D_self_outer] at hw_pos; exact lt_irrefl 0 hw_pos)
    obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem ((hL_mem w).mpr hw_E)
    let j : Fin L.length := ⟨j_nat, hj_lt⟩
    have hij_ne : i ≠ j := fun h ↦ by
      have : u = w := by dsimp only [u]; rw [← hj_eq]; congr 1; exact congrArg Fin.val h
      rw [this, orient2D_self_right] at hw_pos; exact lt_irrefl 0 hw_pos
    have hj_rot : j = finRotate L.length i := by
      have hzu : toComplex (u - v) ≠ 0 := toComplex_sub_ne_zero huv_ne
      have hzw : toComplex (w - v) ≠ 0 := toComplex_sub_ne_zero
        ((mem_allPairs_iff.mp (hcf.1 hw_E)).2.2).symm
      have him_uw : 0 < (toComplex (w - v) / toComplex (u - v)).im :=
        (im_div_toComplex_pos_iff huv_ne).mpr hw_pos
      have harg_uw_lt : (toComplex (w - v) / toComplex (u - v)).arg < Real.pi :=
        Complex.arg_lt_pi_iff.mpr (Or.inr him_uw.ne')
      have harg_div := arg_div_eq_of_im_pos hzu hzw him_uw
      have hno_between : ∀ k : Fin L.length,
          ((i < j ∧ i < k ∧ k < j) ∨ (j < i ∧ (i < k ∨ k < j))) → False := by
        intro k hk
        let u' := L[k.1]'k.isLt
        have hu'_E : s(v, u') ∈ E := (hL_mem u').mp (List.getElem_mem _)
        have hu'_ne : u' ≠ v := ((mem_allPairs_iff.mp (hcf.1 hu'_E)).2.2).symm
        have hzu' : toComplex (u' - v) ≠ 0 := toComplex_sub_ne_zero hu'_ne
        have h1_pos : 0 < orient2D v u u' := by
          rw [← im_div_toComplex_pos_iff huv_ne]
          apply im_div_pos_of_arg_diff hzu hzu'
          rcases hk with ⟨hij, hik, hkj⟩ | ⟨hji, hik | hkj⟩
          · have hlt_uw : θ u < θ w := hj_eq ▸ hL_strict i j hij
            have hlt1 : θ u < θ u' := hL_strict i k hik
            have hlt2 : θ u' < θ w := hj_eq ▸ hL_strict k j hkj
            have heq := harg_div.1 hlt_uw
            exact Or.inl ⟨by linarith, by linarith⟩
          · have hlt_wu : θ w < θ u := hj_eq ▸ hL_strict j i hji
            have hlt1 : θ u < θ u' := hL_strict i k hik
            have hlt2 : θ u' ≤ Real.pi := Complex.arg_le_pi _
            have hlt3 : -Real.pi < θ w := Complex.neg_pi_lt_arg _
            have heq := harg_div.2 hlt_wu
            exact Or.inl ⟨by linarith, by linarith⟩
          · have hlt_wu : θ w < θ u := hj_eq ▸ hL_strict j i hji
            have hlt1 : θ u' < θ w := hj_eq ▸ hL_strict k j hkj
            have heq := harg_div.2 hlt_wu
            exact Or.inr ⟨by linarith [Complex.neg_pi_lt_arg (toComplex (u' - v)),
              Complex.arg_le_pi (toComplex (u - v))], by linarith⟩
        have h2_pos : 0 < orient2D v u' w := by
          rw [← im_div_toComplex_pos_iff hu'_ne]
          apply im_div_pos_of_arg_diff hzu' hzw
          rcases hk with ⟨hij, hik, hkj⟩ | ⟨hji, hik | hkj⟩
          · have hlt_uw : θ u < θ w := hj_eq ▸ hL_strict i j hij
            have hlt1 : θ u < θ u' := hL_strict i k hik
            have hlt2 : θ u' < θ w := hj_eq ▸ hL_strict k j hkj
            have heq := harg_div.1 hlt_uw
            exact Or.inl ⟨by linarith, by linarith⟩
          · have hlt_wu : θ w < θ u := hj_eq ▸ hL_strict j i hji
            have hlt1 : θ u < θ u' := hL_strict i k hik
            have heq := harg_div.2 hlt_wu
            exact Or.inr ⟨by linarith [Complex.neg_pi_lt_arg (toComplex (w - v)),
              Complex.arg_le_pi (toComplex (u' - v))], by linarith⟩
          · have hlt_wu : θ w < θ u := hj_eq ▸ hL_strict j i hji
            have hlt1 : θ u' < θ w := hj_eq ▸ hL_strict k j hkj
            have hlt2 : -Real.pi < θ u' := Complex.neg_pi_lt_arg _
            have hlt3 : θ u ≤ Real.pi := Complex.arg_le_pi _
            have heq := harg_div.2 hlt_wu
            exact Or.inl ⟨by linarith, by linarith⟩
        exact not_orient2D_wedge_of_emptyTriangle ht_mem hw_pos hu'_E h1_pos h2_pos
      ext; rw [finRotate_val_eq]
      by_cases hi_last : i.1 + 1 < L.length
      · rw [Nat.mod_eq_of_lt hi_last]
        by_contra hne_j
        rcases lt_or_gt_of_ne hij_ne with hij | hji
        · exact hno_between ⟨i.1 + 1, hi_last⟩
            (Or.inl ⟨hij, Nat.lt_succ_self i.1, by change i.1 + 1 < j.1; omega⟩)
        · exact hno_between ⟨i.1 + 1, hi_last⟩
            (Or.inr ⟨hji, Or.inl (Nat.lt_succ_self i.1)⟩)
      · have hil : i.1 + 1 = L.length := by omega
        rw [hil, Nat.mod_self]
        by_contra hne_j
        have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hne_j
        have hji : j < i := by change j.1 < i.1; omega
        exact hno_between ⟨0, hL_pos⟩ (Or.inr ⟨hji, Or.inr hj_pos⟩)
    have hrot_eq : L[(finRotate L.length i).1]'(finRotate L.length i).isLt = w := by
      rw [← hj_rot]; exact hj_eq
    rw [hrot_eq]; exact ⟨hw_pos, ht_mem⟩
  have hsum_ang : (∑ i : Fin L.length,
      triAngle v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt)) =
      2 * Real.pi := by
    have hL2 : 2 ≤ L.length := by
      by_contra hlt; push Not at hlt
      have h1 : L.length = 1 := by omega
      have h0 := (hstep ⟨0, hL_pos⟩).1
      have hrot : (finRotate L.length ⟨0, hL_pos⟩).1 = 0 := by
        rw [finRotate_val_eq]; simp [h1]
      simp only [hrot] at h0; rw [orient2D_self_right] at h0; exact lt_irrefl 0 h0
    have hterm : ∀ i : Fin L.length,
        triAngle v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt) =
        if hlt : i.1 + 1 < L.length then
          θ (L[i.1 + 1]'hlt) - θ (L[i.1]'i.isLt)
        else
          θ (L[0]'hL_pos) - θ (L[i.1]'i.isLt) + 2 * Real.pi := by
      intro i
      have hpos := (hstep i).1
      have hu_ne : L[i.1]'i.isLt ≠ v :=
        ((mem_allPairs_iff.mp (hcf.1 ((hL_mem _).mp (List.getElem_mem _)))).2.2).symm
      have hw_ne : L[(finRotate L.length i).1]'(finRotate L.length i).isLt ≠ v :=
        ((mem_allPairs_iff.mp (hcf.1 ((hL_mem _).mp (List.getElem_mem _)))).2.2).symm
      have him := (im_div_toComplex_pos_iff hu_ne).mpr hpos
      have hd := arg_div_eq_of_im_pos
        (toComplex_sub_ne_zero hu_ne) (toComplex_sub_ne_zero hw_ne) him
      split_ifs with hlt
      · have hrot : finRotate L.length i = ⟨i.1 + 1, hlt⟩ := by
          ext; rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt hlt
        simp only [hrot] at hd ⊢
        rw [triAngle_eq]
        exact hd.1 (hL_strict i ⟨i.1 + 1, hlt⟩ (Nat.lt_succ_self i.1))
      · have hil : i.1 + 1 = L.length := by have hi := i.isLt; omega
        have hrot : finRotate L.length i = ⟨0, hL_pos⟩ := by
          ext; rw [finRotate_val_eq, hil, Nat.mod_self]
        simp only [hrot] at hd ⊢
        rw [triAngle_eq]
        exact hd.2 (hL_strict ⟨0, hL_pos⟩ i (by change 0 < i.1; omega))
    let f : ℕ → ℝ := fun k ↦ if hk : k < L.length then
      triAngle v (L[k]'hk) (L[(finRotate L.length ⟨k, hk⟩).1]'(finRotate L.length ⟨k, hk⟩).isLt)
      else 0
    have hsum_f : (∑ i : Fin L.length,
        triAngle v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt)) =
        ∑ k ∈ Finset.range L.length, f k := by
      rw [← Fin.sum_univ_eq_sum_range f L.length]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]; simp only [i.isLt, ↓reduceDIte]
    rw [hsum_f]
    have hsplit : L.length = (L.length - 1) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ]
    have hlast : f (L.length - 1) =
        θ (L[0]'hL_pos) - θ (L[L.length - 1]'(by omega)) + 2 * Real.pi := by
      dsimp only [f]
      have hlt1 : L.length - 1 < L.length := by omega
      simp only [hlt1, ↓reduceDIte]
      rw [hterm ⟨L.length - 1, hlt1⟩]
      have hnot : ¬ (L.length - 1 + 1 < L.length) := by omega
      simp only [hnot, ↓reduceDIte]
    rw [hlast]
    let g : ℕ → ℝ := fun k ↦ if hk : k < L.length then θ (L[k]'hk) else 0
    have hprefix : ∑ k ∈ Finset.range (L.length - 1), f k =
        ∑ k ∈ Finset.range (L.length - 1), (g (k + 1) - g k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < L.length - 1 := Finset.mem_range.mp hk
      have hk1 : k < L.length := by omega
      have hk2 : k + 1 < L.length := by omega
      dsimp only [f, g]
      simp only [hk1, hk2, ↓reduceDIte]
      rw [hterm ⟨k, hk1⟩]
      simp only [hk2, ↓reduceDIte]
    rw [hprefix, Finset.sum_range_sub g]
    dsimp only [g]
    have hlt_last : L.length - 1 < L.length := by omega
    simp only [hlt_last, hL_pos, ↓reduceDIte]
    ring
  have hL3 : 3 ≤ L.length := by
    by_contra hlt; push Not at hlt
    have hsum_lt : (∑ i : Fin L.length,
        triAngle v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt)) <
        (L.length : ℝ) * Real.pi := by
      calc ∑ i : Fin L.length,
            triAngle v (L[i.1]'i.isLt) (L[(finRotate L.length i).1]'(finRotate L.length i).isLt)
          < ∑ _i : Fin L.length, Real.pi :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hL_pos⟩⟩)
              fun i _ ↦ (triAngle_mem_Ioo (hstep i).1).2
        _ = (L.length : ℝ) * Real.pi := by simp
    have hle2 : (L.length : ℝ) ≤ 2 := by exact_mod_cast (show L.length ≤ 2 by omega)
    nlinarith [Real.pi_pos]
  have htri_bij : ∀ t ∈ emptyTriangles A B C P E, v ∈ t →
      ∃! i : Fin L.length,
        t = {v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} := by
    intro t ht_T hv_t
    have ht' := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)
    obtain ⟨a, b, c, _, _, _, ht_eq⟩ := Finset.card_eq_three.mp ht'.1
    have hex_uw : ∃ u w, t = {v, u, w} ∧ 0 < orient2D v u w := by
      have hv_abc : v = a ∨ v = b ∨ v = c := by
        rw [ht_eq] at hv_t; simpa only [Finset.mem_insert, Finset.mem_singleton] using hv_t
      have hcoe : (t : Set _) = {a, b, c} := by rw [ht_eq]; simp
      have hne0 : orient2D a b c ≠ 0 := by
        have := ht'.2.2.1; rwa [hcoe, collinear_triple_iff_orient2D_eq_zero] at this
      rcases hv_abc with rfl | rfl | rfl
      · rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · exact ⟨c, b, by rw [ht_eq]; ext p; simp; tauto, by rw [orient2D_swap_bc]; linarith⟩
        · exact ⟨b, c, ht_eq, hpos⟩
      · rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · exact ⟨a, c, by rw [ht_eq]; ext p; simp; tauto,
            by rw [orient2D_eq] at hneg ⊢; linarith⟩
        · exact ⟨c, a, by rw [ht_eq]; ext p; simp; tauto,
            by rw [orient2D_eq] at hpos ⊢; linarith⟩
      · rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · exact ⟨b, a, by rw [ht_eq]; ext p; simp; tauto,
            by rw [orient2D_eq] at hneg ⊢; linarith⟩
        · exact ⟨a, b, by rw [ht_eq]; ext p; simp; tauto,
            by rw [orient2D_eq] at hpos ⊢; linarith⟩
    obtain ⟨u, w, ht_vuw, hvuw_pos⟩ := hex_uw
    have hu_E : s(v, u) ∈ E := ht'.2.2.2.1 v hv_t u (by rw [ht_vuw]; simp)
      (fun h ↦ by rw [h, orient2D_self_left] at hvuw_pos; exact lt_irrefl 0 hvuw_pos)
    obtain ⟨i_nat, hi_lt, hi_eq⟩ := List.getElem_of_mem ((hL_mem u).mpr hu_E)
    let i : Fin L.length := ⟨i_nat, hi_lt⟩
    have hw_eq : w = L[(finRotate L.length i).1]'(finRotate L.length i).isLt := by
      have hw_V : w ∈ V := ht'.2.1 (by rw [ht_vuw]; simp)
      have hrot_V : L[(finRotate L.length i).1]'(finRotate L.length i).isLt ∈ V :=
        (mem_allPairs_iff.mp (hcf.1 ((hL_mem _).mp (List.getElem_mem _)))).2.1
      obtain ⟨_, _, huniq⟩ := exists_unique_emptyTriangle_on_left_of_edge hmax hu_E
        ⟨w, hw_V, hvuw_pos⟩
      have h1 := huniq w ⟨hw_V, hvuw_pos, ht_vuw ▸ ht_T⟩
      have h2 := huniq (L[(finRotate L.length i).1]'(finRotate L.length i).isLt)
        ⟨hrot_V, hi_eq ▸ (hstep i).1, hi_eq ▸ (hstep i).2⟩
      exact h1.trans h2.symm
    have hti : t = {v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt} := by
      dsimp only [i]; rw [ht_vuw, hi_eq, hw_eq]
    refine ⟨i, hti, fun i' hi' ↦ ?_⟩
    by_contra hne_i
    have hmem_i' : L[i'.1]'i'.isLt ∈ ({v, L[i.1]'i.isLt,
        L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Finset _) := by
      rw [← hti, hi']; simp
    have hmem_rot' : L[(finRotate L.length i').1]'(finRotate L.length i').isLt ∈
        ({v, L[i.1]'i.isLt,
          L[(finRotate L.length i).1]'(finRotate L.length i).isLt} : Finset _) := by
      rw [← hti, hi']; simp
    have hv_notL : v ∉ L := fun hvL ↦
      ((mem_allPairs_iff.mp (hcf.1 ((hL_mem v).mp hvL))).2.2) rfl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_i' hmem_rot'
    rcases hmem_i' with h0 | h1 | h2
    · exact hv_notL (h0 ▸ List.getElem_mem _)
    · exact hne_i (Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h1))
    · have hi'_eq : i' = finRotate L.length i :=
        Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h2)
      rcases hmem_rot' with h0' | h1' | h2'
      · exact hv_notL (h0' ▸ List.getElem_mem _)
      · have hrot2 : finRotate L.length (finRotate L.length i) = i := by
          rw [← hi'_eq]; exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h1')
        have hv1 : (finRotate L.length (finRotate L.length i)).1 = (i.1 + 2) % L.length := by
          rw [finRotate_val_eq, finRotate_val_eq, Nat.mod_add_mod]
        have hv2 : (i.1 + 2) % L.length = i.1 := by rw [← hv1, hrot2]
        have : (i.1 + 2) % L.length ≠ i.1 := by
          by_cases h : i.1 + 2 < L.length
          · rw [Nat.mod_eq_of_lt h]; omega
          · rw [show i.1 + 2 = (i.1 + 2 - L.length) + L.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]; omega
        exact this hv2
      · have hfix : finRotate L.length i' = i' := by
          rw [hi'_eq]; exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp (hi'_eq ▸ h2'))
        have hv1 : (finRotate L.length i').1 = (i'.1 + 1) % L.length := finRotate_val_eq _
        have : (i'.1 + 1) % L.length = i'.1 := by rw [← hv1, hfix]
        by_cases h : i'.1 + 1 < L.length
        · rw [Nat.mod_eq_of_lt h] at this; omega
        · rw [show i'.1 + 1 = L.length by omega, Nat.mod_self] at this; omega
  exact ⟨L, hL3, hL_nd, hL_mem, hstep, htri_bij, hsum_ang⟩

/-- Helper: angle sum and empty-triangle bijection at an outer vertex `X` of `Δ(X, Y, Z)`
(with `0 < orient2D X Y Z`). -/
private theorem sum_triAngle_at_outer {A B C X Y Z : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hmax : IsMaxCF A B C P E)
    (hXYZ : 0 < orient2D X Y Z)
    (hV_sub : (enclosedVerts A B C P : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))))
    (hXY_E : s(X, Y) ∈ E) (hXZ_E : s(X, Z) ∈ E) :
    ∃ L : List (EuclideanSpace ℝ (Fin 2)),
      2 ≤ L.length ∧ L.Nodup ∧
      (∀ u, u ∈ L ↔ s(X, u) ∈ E) ∧
      (∀ i : Fin (L.length - 1),
        0 < orient2D X (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) ∧
        ({X, L[i.1]'(by omega), L[i.1 + 1]'(by omega)} :
          Finset (EuclideanSpace ℝ (Fin 2))) ∈ emptyTriangles A B C P E) ∧
      (∀ t ∈ emptyTriangles A B C P E, X ∈ t →
        ∃! i : Fin (L.length - 1),
          t = {X, L[i.1]'(by omega), L[i.1 + 1]'(by omega)}) ∧
      (∑ i : Fin (L.length - 1),
        triAngle X (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega))) = triAngle X Y Z := by
  classical
  let V := enclosedVerts A B C P
  have hmax' := isMaxCF_iff.mp hmax
  have hcf := isCrossingFreeGraph_iff.mp hmax'.1
  have hXY_ne : Y ≠ X := fun h ↦ by rw [h, orient2D_self_left] at hXYZ; exact lt_irrefl 0 hXYZ
  have hXZ_ne : Z ≠ X := fun h ↦ by rw [h, orient2D_self_outer] at hXYZ; exact lt_irrefl 0 hXYZ
  let z₀ : ℂ := toComplex (Y - X)
  have hz₀_ne : z₀ ≠ 0 := toComplex_sub_ne_zero hXY_ne
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (toComplex (u - X) / z₀).arg
  have hφ_Y : φ Y = 0 := by dsimp only [φ, z₀]; exact Complex.arg_div_self _
  have hφ_Z : φ Z = triAngle X Y Z := (triAngle_eq X Y Z).symm
  have hφ_Z_Ioo := triAngle_mem_Ioo hXYZ
  have hφ_bounds : ∀ u ∈ V, u ≠ X → 0 ≤ φ u ∧ φ u ≤ φ Z ∧
      (φ u = 0 → s(X, u) ∈ E → u = Y) ∧ (φ u = φ Z → s(X, u) ∈ E → u = Z) := by
    intro u huV huX
    have hu_bw := (mem_convexHull_triple_iff hXYZ.ne').mp (hV_sub (Finset.mem_coe.mpr huV))
    have hYZX : 0 < orient2D Y Z X := by rw [orient2D_eq] at hXYZ ⊢; linarith
    have hZXY : 0 < orient2D Z X Y := by rw [orient2D_eq] at hXYZ ⊢; linarith
    have hor_Yu : 0 ≤ orient2D X Y u := by
      have := hu_bw.2.2; rw [baryWeight_eq, ← orient2D_eq] at this
      exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ False.elim (by linarith))
    have hor_uZ : 0 ≤ orient2D X u Z := by
      have := hu_bw.2.1; rw [baryWeight_eq, ← orient2D_eq] at this
      have h0 : 0 ≤ orient2D Z X u :=
        (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ False.elim (by linarith))
      rw [orient2D_eq] at h0 ⊢; linarith
    have him_nn : 0 ≤ (toComplex (u - X) / z₀).im := by
      dsimp only [z₀]; rw [im_div_toComplex_eq]
      exact div_nonneg hor_Yu (Complex.normSq_nonneg _)
    have hφ_nn : 0 ≤ φ u := Complex.arg_nonneg_iff.mpr him_nn
    have hzu_ne : toComplex (u - X) ≠ 0 := toComplex_sub_ne_zero huX
    have hq_ne : toComplex (u - X) / z₀ ≠ 0 := div_ne_zero hzu_ne hz₀_ne
    have hqZ_ne : toComplex (Z - X) / z₀ ≠ 0 := div_ne_zero (toComplex_sub_ne_zero hXZ_ne) hz₀_ne
    have hdiv_eq : (toComplex (Z - X) / z₀) / (toComplex (u - X) / z₀) =
        toComplex (Z - X) / toComplex (u - X) := div_div_div_cancel_right₀ hz₀_ne _ _
    have hφ_le_Z : φ u ≤ φ Z := by
      by_cases h0 : orient2D X u Z = 0
      · have hlin : ∃ r : ℝ, 0 < r ∧ u - X = r • (Z - X) := by
          have hsum := baryWeight_sum hXYZ.ne' u
          have hbw_Y : baryWeight Y Z X u = 0 := by
            rw [baryWeight_eq, ← orient2D_eq, div_eq_zero_iff]
            exact Or.inl (by rw [orient2D_eq] at h0 ⊢; linarith)
          have hrec := baryWeight_reconstruct hXYZ.ne' u
          rw [hbw_Y, zero_smul, add_zero] at hrec; rw [hbw_Y, add_zero] at hsum
          have hbw_Z_pos : 0 < baryWeight Z X Y u := lt_of_le_of_ne hu_bw.2.2 fun hz0 ↦ huX (by
            rw [← hz0, zero_smul, add_zero] at hrec; rw [← hz0, add_zero] at hsum
            rw [← hrec, hsum, one_smul])
          refine ⟨baryWeight Z X Y u, hbw_Z_pos, ?_⟩
          have hu_eq : u = X + baryWeight Z X Y u • (Z - X) := by
            conv_lhs => rw [← hrec]
            rw [show baryWeight X Y Z u = 1 - baryWeight Z X Y u by linarith]; module
          calc u - X = (X + baryWeight Z X Y u • (Z - X)) - X := congrArg (· - X) hu_eq
            _ = baryWeight Z X Y u • (Z - X) := add_sub_cancel_left _ _
        obtain ⟨r, hr_pos, hvec⟩ := hlin
        have heq : toComplex (u - X) / z₀ = (r : ℂ) * (toComplex (Z - X) / z₀) := by
          rw [hvec, map_smul, Complex.real_smul, mul_div_assoc]
        dsimp only [φ]; rw [heq, Complex.arg_real_mul _ hr_pos]
      · have hpos : 0 < orient2D X u Z := lt_of_le_of_ne hor_uZ (Ne.symm h0)
        have him : 0 < ((toComplex (Z - X) / z₀) / (toComplex (u - X) / z₀)).im := by
          rw [hdiv_eq]; exact (im_div_toComplex_pos_iff huX).mpr hpos
        by_contra hgt; push Not at hgt
        have hd := (arg_div_eq_of_im_pos hq_ne hqZ_ne him).2 hgt
        have hlt_pi := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
        have hle_pi := Complex.arg_le_pi (toComplex (u - X) / z₀)
        linarith [hφ_Z_Ioo.1]
    refine ⟨hφ_nn, hφ_le_Z, fun h0 hXu ↦ ?_, fun hZ hXu ↦ ?_⟩
    · have h1 : (toComplex (u - X) / z₀).arg = (toComplex (Y - X) / z₀).arg := by
        dsimp only [φ] at h0; rw [h0]; exact (Complex.arg_div_self z₀).symm
      exact eq_of_arg_sub_eq_of_cf hmax'.1 hXu hXY_E
        (arg_eq_of_div_arg_eq hz₀_ne hzu_ne hz₀_ne h1)
    · exact eq_of_arg_sub_eq_of_cf hmax'.1 hXu hXZ_E
        (arg_eq_of_div_arg_eq hz₀_ne hzu_ne (toComplex_sub_ne_zero hXZ_ne) hZ)
  let N : Finset (EuclideanSpace ℝ (Fin 2)) := V.filter (fun u ↦ s(X, u) ∈ E)
  have hN_iff : ∀ u, u ∈ N ↔ s(X, u) ∈ E := fun u ↦ by
    simp only [N, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_allPairs_iff.mp (hcf.1 h)).2.1, h⟩⟩
  let L : List (EuclideanSpace ℝ (Fin 2)) := N.toList.mergeSort (fun x y ↦ decide (φ x ≤ φ y))
  have hL_perm : L.Perm N.toList := List.mergeSort_perm _ _
  have hL_nd : L.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList N)
  have hL_mem : ∀ u, u ∈ L ↔ s(X, u) ∈ E := fun u ↦ by
    rw [hL_perm.mem_iff, Finset.mem_toList, hN_iff]
  have hY_in_L : Y ∈ L := (hL_mem Y).mpr hXY_E
  have hZ_in_L : Z ∈ L := (hL_mem Z).mpr hXZ_E
  have hYZ_ne : Y ≠ Z := fun h ↦ by rw [h, orient2D_self_right] at hXYZ; exact lt_irrefl 0 hXYZ
  have hL2 : 2 ≤ L.length := by
    have hcard : 2 ≤ N.card := by
      have hsub : ({Y, Z} : Finset _) ⊆ N := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact (hN_iff p).mpr hXY_E
        · exact (hN_iff p).mpr hXZ_E
      have h2 := Finset.card_le_card hsub
      rwa [Finset.card_pair hYZ_ne] at h2
    rw [hL_perm.length_eq, Finset.length_toList]; exact hcard
  have hL_sorted : L.Pairwise (fun x y ↦ φ x ≤ φ y) := by
    have hp := List.pairwise_mergeSort (le := fun x y ↦ decide (φ x ≤ φ y))
      (fun a b c hab hbc ↦
        decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b ↦ by
        rw [Bool.or_eq_true]
        rcases le_total (φ a) (φ b) with h | h
        · exact Or.inl (decide_eq_true h)
        · exact Or.inr (decide_eq_true h))
      N.toList
    exact hp.imp fun h ↦ of_decide_eq_true h
  have hφ_inj : ∀ u₁ u₂, s(X, u₁) ∈ E → s(X, u₂) ∈ E → φ u₁ = φ u₂ → u₁ = u₂ := by
    intro u₁ u₂ h1 h2 heq
    have hm1 := mem_allPairs_iff.mp (hcf.1 h1); have hm2 := mem_allPairs_iff.mp (hcf.1 h2)
    exact eq_of_arg_sub_eq_of_cf hmax'.1 h1 h2
      (arg_eq_of_div_arg_eq hz₀_ne (toComplex_sub_ne_zero hm1.2.2.symm)
        (toComplex_sub_ne_zero hm2.2.2.symm) heq)
  have hL_strict : ∀ i j : Fin L.length, i < j → φ (L[i.1]'i.isLt) < φ (L[j.1]'j.isLt) := by
    intro i j hij
    have hle : φ (L[i.1]'i.isLt) ≤ φ (L[j.1]'j.isLt) := List.pairwise_iff_getElem.mp hL_sorted
      i.1 j.1 i.isLt j.isLt hij
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hu := hφ_inj _ _ ((hL_mem _).mp (List.getElem_mem _)) ((hL_mem _).mp (List.getElem_mem _))
      heq
    have := (List.Nodup.getElem_inj_iff hL_nd).mp hu; omega
  have hL0 : L[0]'(by omega) = Y := by
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hY_in_L
    by_cases hk0 : k = 0
    · simpa [hk0] using hk_eq
    · exfalso
      have hlt := hL_strict ⟨0, by omega⟩ ⟨k, hk_lt⟩ (Nat.pos_of_ne_zero hk0)
      rw [hk_eq, hφ_Y] at hlt
      have hmem0 : L[0]'(by omega) ∈ L := List.getElem_mem (by omega)
      have hm := mem_allPairs_iff.mp (hcf.1 ((hL_mem _).mp hmem0))
      linarith [(hφ_bounds _ hm.2.1 hm.2.2.symm).1]
  have hLlast : L[L.length - 1]'(by omega) = Z := by
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hZ_in_L
    by_cases hkl : k = L.length - 1
    · simpa [hkl] using hk_eq
    · exfalso
      have hlt := hL_strict ⟨k, hk_lt⟩ ⟨L.length - 1, by omega⟩ (by change k < L.length - 1; omega)
      rw [hk_eq] at hlt
      have hmeml : L[L.length - 1]'(by omega) ∈ L := List.getElem_mem (by omega)
      have hm := mem_allPairs_iff.mp (hcf.1 ((hL_mem _).mp hmeml))
      linarith [(hφ_bounds _ hm.2.1 hm.2.2.symm).2.1]
  have hpair_ang : ∀ i j : Fin L.length, i < j →
      0 < orient2D X (L[i.1]'i.isLt) (L[j.1]'j.isLt) ∧
      triAngle X (L[i.1]'i.isLt) (L[j.1]'j.isLt) = φ (L[j.1]'j.isLt) - φ (L[i.1]'i.isLt) := by
    intro i j hij
    let u := L[i.1]'i.isLt; let w := L[j.1]'j.isLt
    have hmu := mem_allPairs_iff.mp (hcf.1 ((hL_mem u).mp (List.getElem_mem _)))
    have hmw := mem_allPairs_iff.mp (hcf.1 ((hL_mem w).mp (List.getElem_mem _)))
    have hbu := hφ_bounds u hmu.2.1 hmu.2.2.symm
    have hbw := hφ_bounds w hmw.2.1 hmw.2.2.symm
    have hlt := hL_strict i j hij
    have hq_u := div_ne_zero (toComplex_sub_ne_zero hmu.2.2.symm) hz₀_ne
    have hq_w := div_ne_zero (toComplex_sub_ne_zero hmw.2.2.symm) hz₀_ne
    have hdiv_eq : (toComplex (w - X) / z₀) / (toComplex (u - X) / z₀) =
        toComplex (w - X) / toComplex (u - X) := div_div_div_cancel_right₀ hz₀_ne _ _
    have him : 0 < ((toComplex (w - X) / z₀) / (toComplex (u - X) / z₀)).im :=
      im_div_pos_of_arg_diff hq_u hq_w (Or.inl ⟨by linarith, by linarith [hφ_Z_Ioo.2]⟩)
    have hpos : 0 < orient2D X u w := (im_div_toComplex_pos_iff hmu.2.2.symm).mp (hdiv_eq ▸ him)
    have hang := (arg_div_eq_of_im_pos hq_u hq_w him).1 hlt
    rw [hdiv_eq, ← triAngle_eq] at hang
    exact ⟨hpos, hang⟩
  have hstep : ∀ i : Fin (L.length - 1),
      0 < orient2D X (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega)) ∧
      ({X, L[i.1]'(by omega), L[i.1 + 1]'(by omega)} :
        Finset (EuclideanSpace ℝ (Fin 2))) ∈ emptyTriangles A B C P E := by
    intro i
    let u := L[i.1]'(by omega)
    have hXu : s(X, u) ∈ E := (hL_mem u).mp (List.getElem_mem _)
    have hZ_pos : 0 < orient2D X u Z := by
      have hlt : (⟨i.1, by omega⟩ : Fin L.length) < ⟨L.length - 1, by omega⟩ := by
        change i.1 < L.length - 1; omega
      simpa [hLlast] using (hpair_ang ⟨i.1, by omega⟩ ⟨L.length - 1, by omega⟩ hlt).1
    have hZV : Z ∈ V := (mem_allPairs_iff.mp (hcf.1 hXZ_E)).2.1
    obtain ⟨w, ⟨_, hw_pos, ht_mem⟩, _⟩ :=
      exists_unique_emptyTriangle_on_left_of_edge hmax hXu ⟨Z, hZV, hZ_pos⟩
    have hw_E : s(X, w) ∈ E :=
      (isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_mem)).2.2.2.1 X (by simp) w (by simp)
        (fun h ↦ by rw [h, orient2D_self_outer] at hw_pos; exact lt_irrefl 0 hw_pos)
    obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem ((hL_mem w).mpr hw_E)
    have hi_lt_j : i.1 < j_nat := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hji
      · rw [← hj_eq, orient2D_self_right] at hw_pos; exact lt_irrefl 0 hw_pos
      · have hpos' := (hpair_ang ⟨j_nat, hj_lt⟩ ⟨i.1, by omega⟩ hji).1
        rw [hj_eq, orient2D_swap_bc] at hpos'; linarith
    have hj_succ : j_nat = i.1 + 1 := by
      by_contra hne
      have h1 := (hpair_ang ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Nat.lt_succ_self i.1)).1
      have h2 :=
        (hpair_ang ⟨i.1 + 1, by omega⟩ ⟨j_nat, hj_lt⟩ (by change i.1 + 1 < j_nat; omega)).1
      rw [hj_eq] at h2
      exact not_orient2D_wedge_of_emptyTriangle ht_mem hw_pos
        ((hL_mem _).mp (List.getElem_mem _)) h1 h2
    have heq_next : L[i.1 + 1]'(by omega) = w :=
      (show L[i.1 + 1]'(by omega) = L[j_nat]'hj_lt by congr 1; exact hj_succ.symm).trans hj_eq
    rw [heq_next]; exact ⟨hw_pos, ht_mem⟩
  have hsum_ang : (∑ i : Fin (L.length - 1),
      triAngle X (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega))) = triAngle X Y Z := by
    let f : ℕ → ℝ := fun k ↦ if hk : k < L.length - 1 then
      triAngle X (L[k]'(by omega)) (L[k + 1]'(by omega)) else 0
    have hsum_f : (∑ i : Fin (L.length - 1),
        triAngle X (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega))) =
        ∑ k ∈ Finset.range (L.length - 1), f k := by
      rw [← Fin.sum_univ_eq_sum_range f (L.length - 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f]; simp only [i.isLt, ↓reduceDIte]
    rw [hsum_f]
    let g : ℕ → ℝ := fun k ↦ if hk : k < L.length then φ (L[k]'hk) else 0
    have hcongr : ∑ k ∈ Finset.range (L.length - 1), f k =
        ∑ k ∈ Finset.range (L.length - 1), (g (k + 1) - g k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < L.length - 1 := Finset.mem_range.mp hk
      have hk1 : k < L.length := by omega
      have hk2 : k + 1 < L.length := by omega
      dsimp only [f, g]
      simp only [hk_lt, hk1, hk2, ↓reduceDIte]
      exact (hpair_ang ⟨k, hk1⟩ ⟨k + 1, hk2⟩ (Nat.lt_succ_self k)).2
    rw [hcongr, Finset.sum_range_sub g]
    dsimp only [g]
    have hlt_last : L.length - 1 < L.length := by omega
    have hlt_zero : 0 < L.length := by omega
    simp only [hlt_last, hlt_zero, ↓reduceDIte, hLlast, hL0, hφ_Z, hφ_Y, sub_zero]
  have htri_bij : ∀ t ∈ emptyTriangles A B C P E, X ∈ t →
      ∃! i : Fin (L.length - 1), t = {X, L[i.1]'(by omega), L[i.1 + 1]'(by omega)} := by
    intro t ht_T hX_t
    have ht' := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)
    obtain ⟨a, b, c, _, _, _, ht_eq⟩ := Finset.card_eq_three.mp ht'.1
    have hex_uw : ∃ u w, t = {X, u, w} ∧ 0 < orient2D X u w := by
      have hX_abc : X = a ∨ X = b ∨ X = c := by
        rw [ht_eq] at hX_t; simpa only [Finset.mem_insert, Finset.mem_singleton] using hX_t
      have hcoe : (t : Set _) = {a, b, c} := by rw [ht_eq]; simp
      have hne0 : orient2D a b c ≠ 0 := by
        have := ht'.2.2.1; rwa [hcoe, collinear_triple_iff_orient2D_eq_zero] at this
      rcases hX_abc with rfl | rfl | rfl
      · rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · exact ⟨c, b, by rw [ht_eq]; ext p; simp; tauto, by rw [orient2D_swap_bc]; linarith⟩
        · exact ⟨b, c, ht_eq, hpos⟩
      · rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · exact ⟨a, c, by rw [ht_eq]; ext p; simp; tauto,
            by rw [orient2D_eq] at hneg ⊢; linarith⟩
        · exact ⟨c, a, by rw [ht_eq]; ext p; simp; tauto,
            by rw [orient2D_eq] at hpos ⊢; linarith⟩
      · rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · exact ⟨b, a, by rw [ht_eq]; ext p; simp; tauto,
            by rw [orient2D_eq] at hneg ⊢; linarith⟩
        · exact ⟨a, b, by rw [ht_eq]; ext p; simp; tauto,
            by rw [orient2D_eq] at hpos ⊢; linarith⟩
    obtain ⟨u, w, ht_Xuw, hXuw_pos⟩ := hex_uw
    have hu_E : s(X, u) ∈ E := ht'.2.2.2.1 X hX_t u (by rw [ht_Xuw]; simp)
      (fun h ↦ by rw [h, orient2D_self_left] at hXuw_pos; exact lt_irrefl 0 hXuw_pos)
    have hw_E : s(X, w) ∈ E := ht'.2.2.2.1 X hX_t w (by rw [ht_Xuw]; simp)
      (fun h ↦ by rw [h, orient2D_self_outer] at hXuw_pos; exact lt_irrefl 0 hXuw_pos)
    obtain ⟨i_nat, hi_lt, hi_eq⟩ := List.getElem_of_mem ((hL_mem u).mpr hu_E)
    obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem ((hL_mem w).mpr hw_E)
    have hi_lt_j : i_nat < j_nat := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hji
      · rw [hi_eq] at hj_eq
        rw [hj_eq, orient2D_self_right] at hXuw_pos; exact lt_irrefl 0 hXuw_pos
      · have hpos' := (hpair_ang ⟨j_nat, hj_lt⟩ ⟨i_nat, hi_lt⟩ hji).1
        rw [hi_eq, hj_eq, orient2D_swap_bc] at hpos'; linarith
    have hi_lt_sub : i_nat < L.length - 1 := by omega
    let i : Fin (L.length - 1) := ⟨i_nat, hi_lt_sub⟩
    have hw_eq : w = L[i.1 + 1]'(by omega) := by
      have hw_V : w ∈ V := ht'.2.1 (by rw [ht_Xuw]; simp)
      have hnext_V : L[i.1 + 1]'(by omega) ∈ V :=
        (mem_allPairs_iff.mp (hcf.1 ((hL_mem _).mp (List.getElem_mem _)))).2.1
      obtain ⟨_, _, huniq⟩ := exists_unique_emptyTriangle_on_left_of_edge hmax hu_E
        ⟨w, hw_V, hXuw_pos⟩
      exact (huniq w ⟨hw_V, hXuw_pos, ht_Xuw ▸ ht_T⟩).trans
        (huniq _ ⟨hnext_V, hi_eq ▸ (hstep i).1, hi_eq ▸ (hstep i).2⟩).symm
    have hti : t = {X, L[i.1]'(by omega), L[i.1 + 1]'(by omega)} := by
      dsimp only [i]; rw [ht_Xuw, hi_eq, hw_eq]
    refine ⟨i, hti, fun i' hi' ↦ ?_⟩
    have hX_notL : X ∉ L := fun hXL ↦
      ((mem_allPairs_iff.mp (hcf.1 ((hL_mem X).mp hXL))).2.2) rfl
    have hm1 : L[i'.1]'(by omega) ∈
        ({X, L[i.1]'(by omega), L[i.1 + 1]'(by omega)} : Finset _) := by
      rw [← hti, hi']; simp
    have hm2 : L[i'.1 + 1]'(by omega) ∈
        ({X, L[i.1]'(by omega), L[i.1 + 1]'(by omega)} : Finset _) := by
      rw [← hti, hi']; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h0 | h1 | h2
    · exact False.elim (hX_notL (h0 ▸ List.getElem_mem _))
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h1)
    · have hi'_eq : i'.1 = i.1 + 1 := (List.Nodup.getElem_inj_iff hL_nd).mp h2
      rcases hm2 with h0' | h1' | h2'
      · exact False.elim (hX_notL (h0' ▸ List.getElem_mem _))
      · have := (List.Nodup.getElem_inj_iff hL_nd).mp h1'; omega
      · have := (List.Nodup.getElem_inj_iff hL_nd).mp h2'; omega
  exact ⟨L, hL2, hL_nd, hL_mem, hstep, htri_bij, hsum_ang⟩

/-- Interior angle of an empty triangle `t` at vertex `v ∈ t` (0 if `v ∉ t`). -/
private noncomputable def faceAngle (t : Finset (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if h : ∃ u w, t = {v, u, w} ∧ 0 < orient2D v u w then
    triAngle v h.choose h.choose_spec.choose
  else 0

/-- Helper: two positively oriented triples `{v, u, w} = {v, u', w'}` have equal `triAngle`
at `v`. -/
private theorem triAngle_eq_of_triple_eq {v u w u' w' : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < orient2D v u w) (hpos' : 0 < orient2D v u' w')
    (heq : ({v, u, w} : Finset (EuclideanSpace ℝ (Fin 2))) = {v, u', w'}) :
    triAngle v u' w' = triAngle v u w := by
  have hu'm : u' ∈ ({v, u, w} : Finset _) := by rw [heq]; simp
  have hw'm : w' ∈ ({v, u, w} : Finset _) := by rw [heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'm hw'm
  rcases hu'm with rfl | rfl | rfl
  · rw [orient2D_self_left] at hpos'; exact False.elim (lt_irrefl 0 hpos')
  · rcases hw'm with rfl | rfl | rfl
    · rw [orient2D_self_outer] at hpos'; exact False.elim (lt_irrefl 0 hpos')
    · rw [orient2D_self_right] at hpos'; exact False.elim (lt_irrefl 0 hpos')
    · rfl
  · rcases hw'm with rfl | rfl | rfl
    · rw [orient2D_self_outer] at hpos'; exact False.elim (lt_irrefl 0 hpos')
    · rw [orient2D_swap_bc] at hpos'; linarith
    · rw [orient2D_self_right] at hpos'; exact False.elim (lt_irrefl 0 hpos')

/-- Helper: `faceAngle {v, u, w} v = triAngle v u w` whenever `0 < orient2D v u w`. -/
private theorem faceAngle_triple {v u w : EuclideanSpace ℝ (Fin 2)} (h : 0 < orient2D v u w) :
    faceAngle ({v, u, w} : Finset (EuclideanSpace ℝ (Fin 2))) v = triAngle v u w := by
  classical
  have hex : ∃ u' w', ({v, u, w} : Finset _) = {v, u', w'} ∧ 0 < orient2D v u' w' := ⟨u, w, rfl, h⟩
  dsimp only [faceAngle]
  simp only [hex, ↓reduceDIte]
  exact triAngle_eq_of_triple_eq h hex.choose_spec.choose_spec.2 hex.choose_spec.choose_spec.1

/-- **Euler Face Count**: Every maximal crossing-free straight-line graph `E` on `P ∪ {A, B, C}`
has exactly `2 * P.card + 1` empty triangles. -/
theorem card_emptyTriangles_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hABC : 0 < orient2D A B C)
    (hP : ∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmax : IsMaxCF A B C P E) :
    (emptyTriangles A B C P E).card = 2 * P.card + 1 := by
  classical
  let V := enclosedVerts A B C P
  let T := emptyTriangles A B C P E
  have hmax' := isMaxCF_iff.mp hmax
  have hAB : A ≠ B := fun h ↦ by rw [h, orient2D_self_left] at hABC; exact lt_irrefl 0 hABC
  have hBC : B ≠ C := fun h ↦ by rw [h, orient2D_self_right] at hABC; exact lt_irrefl 0 hABC
  have hCA : C ≠ A := fun h ↦ by rw [h, orient2D_self_outer] at hABC; exact lt_irrefl 0 hABC
  have hA_notP : A ∉ P := fun hA ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP A hA)
    rw [baryWeight_third] at this; exact lt_irrefl 0 this.2.1
  have hB_notP : B ∉ P := fun hB ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP B hB)
    rw [baryWeight_second] at this; exact lt_irrefl 0 this.1
  have hC_notP : C ∉ P := fun hC ↦ by
    have := (mem_interior_convexHull_triple_iff hABC.ne').mp (hP C hC)
    rw [baryWeight_third] at this; exact lt_irrefl 0 this.1
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    rcases mem_enclosedVerts_iff.mp (Finset.mem_coe.mp hx) with rfl | rfl | rfl | hp
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · exact interior_subset (hP x hp)
  have hsum_by_tri : ∑ t ∈ T, ∑ v ∈ V, (if v ∈ t then faceAngle t v else 0) =
      (T.card : ℝ) * Real.pi := by
    have htri_pi : ∀ t ∈ T, ∑ v ∈ V, (if v ∈ t then faceAngle t v else 0) = Real.pi := by
      intro t ht_T
      have ht' := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ht'.2.1]
      obtain ⟨a, b, c, _, _, _, ht_eq⟩ := Finset.card_eq_three.mp ht'.1
      have hcoe : (t : Set _) = {a, b, c} := by rw [ht_eq]; simp
      have hne0 : orient2D a b c ≠ 0 := by
        have := ht'.2.2.1; rwa [hcoe, collinear_triple_iff_orient2D_eq_zero] at this
      have hex_pos : ∃ u v w, t = {u, v, w} ∧ 0 < orient2D u v w := by
        rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · exact ⟨a, c, b, by rw [ht_eq]; ext p; simp; tauto, by rw [orient2D_swap_bc]; linarith⟩
        · exact ⟨a, b, c, ht_eq, hpos⟩
      obtain ⟨u, v, w, rfl, hpos⟩ := hex_pos
      have huv : u ≠ v := fun h ↦ by rw [h, orient2D_self_left] at hpos; exact lt_irrefl 0 hpos
      have hvw : v ≠ w := fun h ↦ by rw [h, orient2D_self_right] at hpos; exact lt_irrefl 0 hpos
      have huw : u ≠ w := fun h ↦ by rw [h, orient2D_self_outer] at hpos; exact lt_irrefl 0 hpos
      rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
        Finset.sum_singleton]
      have hpos2 : 0 < orient2D v w u := by rw [orient2D_eq] at hpos ⊢; linarith
      have hpos3 : 0 < orient2D w u v := by rw [orient2D_eq] at hpos ⊢; linarith
      have h1 : faceAngle {u, v, w} u = triAngle u v w := faceAngle_triple hpos
      have h2 : faceAngle {u, v, w} v = triAngle v w u := by
        have : ({u, v, w} : Finset _) = {v, w, u} := by ext p; simp; tauto
        rw [this]; exact faceAngle_triple hpos2
      have h3 : faceAngle {u, v, w} w = triAngle w u v := by
        have : ({u, v, w} : Finset _) = {w, u, v} := by ext p; simp; tauto
        rw [this]; exact faceAngle_triple hpos3
      rw [h1, h2, h3, ← add_assoc]; exact triAngle_sum_eq_pi hpos
    rw [Finset.sum_congr rfl htri_pi, Finset.sum_const, nsmul_eq_mul]
  have hsum_v_P : ∀ v ∈ P, ∑ t ∈ T, (if v ∈ t then faceAngle t v else 0) = 2 * Real.pi := by
    intro v hvP
    obtain ⟨L, _, _, _, hstep, hbij, hsum⟩ :=
      exists_cyclic_neighbors_interior hABC hP hmax hvP
    rw [← Finset.sum_filter, ← hsum]
    refine Finset.sum_bij
      (fun t ht ↦ (hbij t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2).choose)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have h1 := (hbij t₁ (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₁).2).choose_spec.1
        have h2 := (hbij t₂ (Finset.mem_filter.mp ht₂).1 (Finset.mem_filter.mp ht₂).2).choose_spec.1
        rw [h1, h2, heq])
      (fun i _ ↦ ⟨{v, L[i.1]'i.isLt, L[(finRotate L.length i).1]'(finRotate L.length i).isLt},
        Finset.mem_filter.mpr ⟨(hstep i).2, by simp⟩,
        ((hbij _ (hstep i).2 (by simp)).choose_spec.2 i rfl).symm⟩)
      (fun t ht ↦ by
        have h1 := (hbij t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2).choose_spec.1
        exact (congrArg (fun s ↦ faceAngle s v) h1).trans (faceAngle_triple (hstep _).1))
  have hsum_v_outer : ∀ X Y Z : EuclideanSpace ℝ (Fin 2), 0 < orient2D X Y Z →
      ({X, Y, Z} : Set _) = {A, B, C} → s(X, Y) ∈ E → s(X, Z) ∈ E →
      ∑ t ∈ T, (if X ∈ t then faceAngle t X else 0) = triAngle X Y Z := by
    intro X Y Z hXYZ hset hXY hXZ
    obtain ⟨L, _, _, _, hstep, hbij, hsum⟩ :=
      sum_triAngle_at_outer hmax hXYZ (hset.symm ▸ hV_sub) hXY hXZ
    rw [← Finset.sum_filter, ← hsum]
    refine Finset.sum_bij
      (fun t ht ↦ (hbij t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2).choose)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have h1 := (hbij t₁ (Finset.mem_filter.mp ht₁).1 (Finset.mem_filter.mp ht₁).2).choose_spec.1
        have h2 := (hbij t₂ (Finset.mem_filter.mp ht₂).1 (Finset.mem_filter.mp ht₂).2).choose_spec.1
        rw [h1, h2, heq])
      (fun i _ ↦ ⟨{X, L[i.1]'(by omega), L[i.1 + 1]'(by omega)},
        Finset.mem_filter.mpr ⟨(hstep i).2, by simp⟩,
        ((hbij _ (hstep i).2 (by simp)).choose_spec.2 i rfl).symm⟩)
      (fun t ht ↦ by
        have h1 := (hbij t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2).choose_spec.1
        exact (congrArg (fun s ↦ faceAngle s X) h1).trans (faceAngle_triple (hstep _).1))
  have hsum_by_vert : ∑ v ∈ V, ∑ t ∈ T, (if v ∈ t then faceAngle t v else 0) =
      ((2 * P.card + 1 : ℕ) : ℝ) * Real.pi := by
    have hV_eq : V = insert A (insert B (insert C P)) := by
      ext x; simp [V, mem_enclosedVerts_iff]
    rw [hV_eq, Finset.sum_insert (by simp [hAB, hCA.symm, hA_notP]),
      Finset.sum_insert (by simp [hBC, hB_notP]), Finset.sum_insert hC_notP]
    rw [hsum_v_outer A B C hABC rfl hmax'.2.1 (by rw [Sym2.eq_swap]; exact hmax'.2.2.2.1),
      hsum_v_outer B C A (by rw [orient2D_eq] at hABC ⊢; linarith)
        (by ext p; simp; tauto) hmax'.2.2.1 (by rw [Sym2.eq_swap]; exact hmax'.2.1),
      hsum_v_outer C A B (by rw [orient2D_eq] at hABC ⊢; linarith)
        (by ext p; simp; tauto) hmax'.2.2.2.1 (by rw [Sym2.eq_swap]; exact hmax'.2.2.1),
      Finset.sum_congr rfl hsum_v_P, Finset.sum_const, nsmul_eq_mul]
    have hpi_ABC := triAngle_sum_eq_pi hABC
    push_cast; linarith
  have hswap :=
    Finset.sum_comm (s := T) (t := V) (f := fun t v ↦ if v ∈ t then faceAngle t v else 0)
  rw [hsum_by_tri, hsum_by_vert] at hswap
  have hcast : (T.card : ℝ) = ((2 * P.card + 1 : ℕ) : ℝ) := mul_right_cancel₀ Real.pi_pos.ne' hswap
  exact_mod_cast hcast

/-- **Euler Edge Count**: Every maximal crossing-free straight-line graph `E` on `P ∪ {A, B, C}`
has exactly `3 * P.card + 3` edges. -/
theorem card_edges_isMaxCF_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hABC : 0 < orient2D A B C)
    (hP : ∀ p ∈ P, p ∈ interior (convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))))
    (hmax : IsMaxCF A B C P E) :
    E.card = 3 * P.card + 3 := by
  classical
  let V := enclosedVerts A B C P
  let T := emptyTriangles A B C P E
  have hmax' := isMaxCF_iff.mp hmax
  have hcf := isCrossingFreeGraph_iff.mp hmax'.1
  have hAB : A ≠ B := fun h ↦ by rw [h, orient2D_self_left] at hABC; exact lt_irrefl 0 hABC
  have hBC : B ≠ C := fun h ↦ by rw [h, orient2D_self_right] at hABC; exact lt_irrefl 0 hABC
  have hCA : C ≠ A := fun h ↦ by rw [h, orient2D_self_outer] at hABC; exact lt_irrefl 0 hABC
  let Outer : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := {s(A, B), s(B, C), s(C, A)}
  have hOuter_sub : Outer ⊆ E := by
    intro e he; simp only [Outer, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hmax'.2.1
    · exact hmax'.2.2.1
    · exact hmax'.2.2.2.1
  have hOuter_card : Outer.card = 3 := by
    have h1 : s(A, B) ≠ s(B, C) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hAB h1
      · exact hCA h1.symm
    have h2 : s(A, B) ≠ s(C, A) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hCA h1.symm
      · exact hBC h2
    have h3 : s(B, C) ≠ s(C, A) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hBC h1
      · exact hAB h1.symm
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
  let inc : Finset (EuclideanSpace ℝ (Fin 2)) → Sym2 (EuclideanSpace ℝ (Fin 2)) → Prop :=
    fun t e ↦ ∀ x ∈ e, x ∈ t
  have htri_deg : ∀ t ∈ T, (E.filter (inc t)).card = 3 := by
    intro t ht_T
    have ht' := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)
    obtain ⟨a, b, c, hab, hac, hbc, ht_eq⟩ := Finset.card_eq_three.mp ht'.1
    have hfilt : E.filter (inc t) = {s(a, b), s(b, c), s(c, a)} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      induction e using Sym2.ind with
      | _ u v =>
        constructor
        · rintro ⟨heE, hinc⟩
          have huv : u ≠ v := (mem_allPairs_iff.mp (hcf.1 heE)).2.2
          have hu : u ∈ t := hinc u (Sym2.mem_mk_left u v)
          have hv : v ∈ t := hinc v (Sym2.mem_mk_right u v)
          rw [ht_eq] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact False.elim (huv rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
          · exact False.elim (huv rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact False.elim (huv rfl)
        · rintro (h | h | h)
          · rw [h]; refine ⟨ht'.2.2.2.1 a (by rw [ht_eq]; simp) b (by rw [ht_eq]; simp) hab,
              fun x hx ↦ ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> (rw [ht_eq]; simp)
          · rw [h]; refine ⟨ht'.2.2.2.1 b (by rw [ht_eq]; simp) c (by rw [ht_eq]; simp) hbc,
              fun x hx ↦ ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> (rw [ht_eq]; simp)
          · rw [h]; refine ⟨ht'.2.2.2.1 c (by rw [ht_eq]; simp) a (by rw [ht_eq]; simp) hac.symm,
              fun x hx ↦ ?_⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;> (rw [ht_eq]; simp)
    rw [hfilt]
    have h1 : s(a, b) ≠ s(b, c) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact hac h1
    have h2 : s(a, b) ≠ s(c, a) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hac h1
      · exact hbc h2
    have h3 : s(b, c) ≠ s(c, a) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc h1
      · exact hab h1.symm
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
  have hinc_iff : ∀ u v, u ≠ v → ∀ t ∈ T, inc t s(u, v) ↔
      ∃ w, t = {u, v, w} ∧ (0 < orient2D u v w ∨ 0 < orient2D v u w) := by
    intro u v huv t ht_T
    have ht' := isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)
    constructor
    · intro hinc
      have hu : u ∈ t := hinc u (Sym2.mem_mk_left u v)
      have hv : v ∈ t := hinc v (Sym2.mem_mk_right u v)
      have hcard : (t.erase u |>.erase v).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
          Finset.card_erase_of_mem hu, ht'.1]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard
      have ht_uvw : t = {u, v, w} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hxu : x = u
        · subst hxu; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hu⟩
        · by_cases hxv : x = v
          · subst hxv; exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hv⟩
          · have : x ∈ (t.erase u).erase v ↔ x = w := by rw [hw_eq]; simp
            rw [Finset.mem_erase, Finset.mem_erase] at this
            exact ⟨fun hx ↦ Or.inr (Or.inr (this.mp ⟨hxv, hxu, hx⟩)),
              fun h ↦ by rcases h with rfl | rfl | rfl
                         · exact False.elim (hxu rfl)
                         · exact False.elim (hxv rfl)
                         · exact (this.mpr rfl).2.2⟩
      have hcoe : (t : Set _) = {u, v, w} := by rw [ht_uvw]; simp
      have hne0 : orient2D u v w ≠ 0 := by
        have := ht'.2.2.1; rwa [hcoe, collinear_triple_iff_orient2D_eq_zero] at this
      exact ⟨w, ht_uvw, by
        rcases lt_or_gt_of_ne hne0 with hneg | hpos
        · exact Or.inr (by rw [orient2D_swap_ab]; linarith)
        · exact Or.inl hpos⟩
    · rintro ⟨w, rfl, _⟩ x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
  have houter_deg : ∀ e ∈ Outer, (T.filter (fun t ↦ inc t e)).card = 1 := by
    have hside : ∀ X Y Z, 0 < orient2D X Y Z → ({X, Y, Z} : Set _) = {A, B, C} → s(X, Y) ∈ E →
        (T.filter (fun t ↦ inc t s(X, Y))).card = 1 := by
      intro X Y Z hXYZ hset hXY_E
      have hXY_ne : X ≠ Y := fun h ↦ by rw [h, orient2D_self_left] at hXYZ; exact lt_irrefl 0 hXYZ
      have hZ_V : Z ∈ V := by
        have : Z ∈ ({A, B, C} : Set _) := hset ▸ by simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
        rcases this with rfl | rfl | rfl <;> simp [V, mem_enclosedVerts_iff]
      obtain ⟨w₀, ⟨_, hw₀_pos, ht₀_T⟩, huniq⟩ :=
        exists_unique_emptyTriangle_on_left_of_edge hmax hXY_E ⟨Z, hZ_V, hXYZ⟩
      have hV_nonneg : ∀ q ∈ V, 0 ≤ orient2D X Y q := by
        intro q hqV
        have hq_hull : q ∈ convexHull ℝ ({X, Y, Z} : Set _) := by
          rw [hset]
          rcases mem_enclosedVerts_iff.mp hqV with rfl | rfl | rfl | hp
          · exact subset_convexHull ℝ _ (by simp)
          · exact subset_convexHull ℝ _ (by simp)
          · exact subset_convexHull ℝ _ (by simp)
          · exact interior_subset (hP q hp)
        have hbw := (mem_convexHull_triple_iff hXYZ.ne').mp hq_hull
        have hZXY : 0 < orient2D Z X Y := by rw [orient2D_eq] at hXYZ ⊢; linarith
        have := hbw.2.2; rw [baryWeight_eq, ← orient2D_eq] at this
        exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ False.elim (by linarith))
      have hfilt : T.filter (fun t ↦ inc t s(X, Y)) = {{X, Y, w₀}} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨ht_T, hinc⟩
          obtain ⟨w, rfl, hpos | hneg⟩ := (hinc_iff X Y hXY_ne t ht_T).mp hinc
          · have hw_V : w ∈ V :=
              (isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)).2.1 (by simp)
            rw [huniq w ⟨hw_V, hpos, ht_T⟩]
          · have hw_V : w ∈ V :=
              (isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)).2.1 (by simp)
            have := hV_nonneg w hw_V; rw [orient2D_swap_ab] at hneg; linarith
        · rintro rfl
          exact ⟨ht₀_T, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
      rw [hfilt, Finset.card_singleton]
    intro e he; simp only [Outer, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hside A B C hABC rfl hmax'.2.1
    · exact hside B C A (by rw [orient2D_eq] at hABC ⊢; linarith) (by ext p; simp; tauto)
        hmax'.2.2.1
    · exact hside C A B (by rw [orient2D_eq] at hABC ⊢; linarith) (by ext p; simp; tauto)
        hmax'.2.2.2.1
  have hinner_deg : ∀ e ∈ E \ Outer, (T.filter (fun t ↦ inc t e)).card = 2 := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heE, he_notO⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv_mem := mem_allPairs_iff.mp (hcf.1 heE)
      have huv_ne : u ≠ v := huv_mem.2.2
      have hor_P : u ∈ P ∨ v ∈ P := by
        by_contra hboth; push Not at hboth
        have huO : u = A ∨ u = B ∨ u = C := by
          rcases mem_enclosedVerts_iff.mp huv_mem.1 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact False.elim (hboth.1 h)
        have hvO : v = A ∨ v = B ∨ v = C := by
          rcases mem_enclosedVerts_iff.mp huv_mem.2.1 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact False.elim (hboth.2 h)
        apply he_notO; simp only [Outer, Finset.mem_insert, Finset.mem_singleton]
        rcases huO with rfl | rfl | rfl <;> rcases hvO with rfl | rfl | rfl
        · exact False.elim (huv_ne rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr Sym2.eq_swap)
        · exact Or.inl Sym2.eq_swap
        · exact False.elim (huv_ne rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl Sym2.eq_swap)
        · exact False.elim (huv_ne rfl)
      have hex_L : ∃ q ∈ V, 0 < orient2D u v q := by
        rcases hor_P with huP | hvP
        · obtain ⟨q, hq, hpos⟩ := exists_outer_left_of_interior hABC (hP u huP) huv_ne.symm
          refine ⟨q, ?_, hpos⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> simp [V, mem_enclosedVerts_iff]
        · have hne_ref : (2 : ℝ) • v - u ≠ v := fun h ↦ huv_ne (eq_of_coord_eq
            (by have := congrArg (fun p ↦ p 0) h; simp at this; linarith)
            (by have := congrArg (fun p ↦ p 1) h; simp at this; linarith)).symm
          obtain ⟨q', hq', hpos'⟩ := exists_outer_left_of_interior hABC (hP v hvP) hne_ref
          refine ⟨q', ?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
            rcases hq' with rfl | rfl | rfl <;> simp [V, mem_enclosedVerts_iff]
          · rw [orient2D_eq] at hpos' ⊢
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hpos'; linarith
      have hex_R : ∃ q ∈ V, 0 < orient2D v u q := by
        rcases hor_P with huP | hvP
        · have hne_ref : (2 : ℝ) • u - v ≠ u := fun h ↦ huv_ne (eq_of_coord_eq
            (by have := congrArg (fun p ↦ p 0) h; simp at this; linarith)
            (by have := congrArg (fun p ↦ p 1) h; simp at this; linarith))
          obtain ⟨q', hq', hpos'⟩ := exists_outer_left_of_interior hABC (hP u huP) hne_ref
          refine ⟨q', ?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hq'
            rcases hq' with rfl | rfl | rfl <;> simp [V, mem_enclosedVerts_iff]
          · rw [orient2D_eq] at hpos' ⊢
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hpos'; linarith
        · obtain ⟨q, hq, hpos⟩ := exists_outer_left_of_interior hABC (hP v hvP) huv_ne
          refine ⟨q, ?_, hpos⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> simp [V, mem_enclosedVerts_iff]
      obtain ⟨w₁, ⟨_, hw₁_pos, ht₁_T⟩, huniq₁⟩ :=
        exists_unique_emptyTriangle_on_left_of_edge hmax heE hex_L
      obtain ⟨w₂, ⟨_, hw₂_pos, ht₂_T⟩, huniq₂⟩ :=
        exists_unique_emptyTriangle_on_left_of_edge hmax (by rwa [Sym2.eq_swap]) hex_R
      have hne_t : ({u, v, w₁} : Finset _) ≠ {v, u, w₂} := fun h ↦ by
        have hw₁_in : w₁ ∈ ({v, u, w₂} : Finset _) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_in
        rcases hw₁_in with rfl | rfl | rfl
        · rw [orient2D_self_right] at hw₁_pos; exact lt_irrefl 0 hw₁_pos
        · rw [orient2D_self_outer] at hw₁_pos; exact lt_irrefl 0 hw₁_pos
        · rw [orient2D_swap_ab] at hw₂_pos; linarith
      have hfilt : T.filter (fun t ↦ inc t s(u, v)) = {{u, v, w₁}, {v, u, w₂}} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ht_T, hinc⟩
          obtain ⟨w, rfl, hpos | hneg⟩ := (hinc_iff u v huv_ne t ht_T).mp hinc
          · have hw_V : w ∈ V :=
              (isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)).2.1 (by simp)
            exact Or.inl (by rw [huniq₁ w ⟨hw_V, hpos, ht_T⟩])
          · have hw_V : w ∈ V :=
              (isEmptyTriangle_iff.mp (mem_emptyTriangles_iff.mp ht_T)).2.1 (by simp)
            have hswap : ({u, v, w} : Finset _) = {v, u, w} := by ext p; simp; tauto
            exact Or.inr (by rw [hswap, huniq₂ w ⟨hw_V, hneg, hswap ▸ ht_T⟩])
        · rintro (rfl | rfl)
          · exact ⟨ht₁_T, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
          · exact ⟨ht₂_T, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp⟩
      rw [hfilt, Finset.card_pair hne_t]
  have hdbl : ∑ t ∈ T, (E.filter (inc t)).card = ∑ e ∈ E, (T.filter (fun t ↦ inc t e)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl htri_deg, Finset.sum_const, smul_eq_mul] at hdbl
  have hE_split : ∑ e ∈ E, (T.filter (fun t ↦ inc t e)).card =
      ∑ e ∈ E \ Outer, (T.filter (fun t ↦ inc t e)).card +
      ∑ e ∈ Outer, (T.filter (fun t ↦ inc t e)).card := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hOuter_sub]
  rw [hE_split, Finset.sum_congr rfl hinner_deg, Finset.sum_congr rfl houter_deg,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    Finset.card_sdiff, Finset.inter_eq_left.mpr hOuter_sub] at hdbl
  simp only [hOuter_card] at hdbl
  have hT_card : T.card = 2 * P.card + 1 := card_emptyTriangles_eq hABC hP hmax
  have hE_ge3 : 3 ≤ E.card := hOuter_card ▸ Finset.card_le_card hOuter_sub
  omega

end Papers.arxiv_2303_00147
