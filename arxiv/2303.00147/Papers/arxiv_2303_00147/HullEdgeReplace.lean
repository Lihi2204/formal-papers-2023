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
public import Papers.arxiv_2303_00147.CycleEdges

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2303_00147.PathRadial

/-!
# Single-Edge Hull Replacement and Interior Non-Collinearity (Section 4.3)

Establishes non-collinearity from interior points and shows that when `interiorPoints S` is
nonempty, replacing each edge of `hullBoundaryCycle S` by a Hamiltonian path through
`interiorPoints S` yields at least `(hullBoundaryPoints S).card ≥ 3` distinct polygonalizations
of `S` (used in Lemma `lem:inner-ham` and Lemma `lem:cycle-lower` of `arXiv:2303.00147`).

## Main results

* `exists_neg_orient2D_in_ball`
* `not_collinear_of_interiorPoints_nonempty`
* `card_hullBoundaryPoints_le_numPolygonalizations_of_inhull_pos`
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-! ### 1. Non-Collinearity from Interior Points and Single-Edge Hull Replacement -/

private theorem norm_sub_sq_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private theorem norm_sub_pos_of_ne {u v : EuclideanSpace ℝ (Fin 2)} (h : u ≠ v) :
    0 < ‖u - v‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr h)

private theorem norm_sub_sq_pos_of_ne {u v : EuclideanSpace ℝ (Fin 2)} (h : u ≠ v) :
    0 < (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [← norm_sub_sq_eq]; exact sq_pos_of_pos (norm_sub_pos_of_ne h)

/-- For distinct `a ≠ b`, any open ball around `x` contains a point `z` with strictly smaller
`orient2D a b z < orient2D a b x`. -/
theorem exists_neg_orient2D_in_ball {a b x : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ Metric.ball x r, orient2D a b z < orient2D a b x := by
  let nvec : EuclideanSpace ℝ (Fin 2) := !₂[-(b 1 - a 1), b 0 - a 0]
  have hsq : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := norm_sub_sq_pos_of_ne hab.symm
  have hn_sq : ‖nvec‖ ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    have := norm_sub_sq_eq nvec 0
    simp only [sub_zero, PiLp.zero_apply, nvec, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, neg_sq] at this
    linarith
  have hn_pos : 0 < ‖nvec‖ := by
    have : 0 < ‖nvec‖ ^ 2 := by linarith
    nlinarith [norm_nonneg nvec]
  let t := r / (2 * ‖nvec‖)
  have ht : 0 < t := by positivity
  refine ⟨x - t • nvec, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.le]
    have : t * ‖nvec‖ = r / 2 := by dsimp only [t]; field_simp [hn_pos.ne']
    linarith
  · have hstep : orient2D a b (x - t • nvec) =
        orient2D a b x - t * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
      simp only [orient2D_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nvec,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hstep]; nlinarith [mul_pos ht hsq]

/-- If `interiorPoints S` is nonempty, then `S` is not collinear. -/
theorem not_collinear_of_interiorPoints_nonempty {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hI : (interiorPoints S).Nonempty) :
    ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  obtain ⟨x, hx⟩ := hI
  have hx_int : x ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (mem_interiorPoints_iff.mp hx).2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hcol_ch := collinear_convexHull_of_collinear hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol_ch
  obtain ⟨p₀, v, hv⟩ := hcol_ch
  by_cases hv0 : v = 0
  · let z : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • !₂[(1 : ℝ), 0]
    have hz_ball : z ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have h1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
      rw [h1, mul_one]; linarith
    obtain ⟨t₁, ht₁⟩ := hv x (interior_subset hx_int)
    obtain ⟨t₂, ht₂⟩ := hv z (interior_subset (hball hz_ball))
    rw [hv0, smul_zero, zero_vadd] at ht₁ ht₂
    have heq : z = x := ht₂.trans ht₁.symm
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    simp [z] at h0; linarith
  · have hne : p₀ ≠ p₀ + v := fun h ↦ hv0 (by simpa using h.symm)
    obtain ⟨z, hz_ball, hz_lt⟩ := exists_neg_orient2D_in_ball (x := x) hne hr
    obtain ⟨t₁, ht₁⟩ := hv x (interior_subset hx_int)
    obtain ⟨t₂, ht₂⟩ := hv z (interior_subset (hball hz_ball))
    have hor0 : ∀ t : ℝ, orient2D p₀ (p₀ + v) (t • v +ᵥ p₀) = 0 := fun t ↦ by
      simp only [orient2D_eq, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [ht₁, ht₂, hor0, hor0] at hz_lt
    exact lt_irrefl 0 hz_lt

private theorem orient2D_pos_of_mem_interiorPoints_of_nonneg
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {a b x : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hnonneg : ∀ p ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))), 0 ≤ orient2D a b p)
    (hx : x ∈ interiorPoints S) : 0 < orient2D a b x := by
  have hx_int := (mem_interiorPoints_iff.mp hx).2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  obtain ⟨z, hz_ball, hz_lt⟩ := exists_neg_orient2D_in_ball (x := x) hab hr
  have hz_ge := hnonneg z (interior_subset (hball hz_ball))
  linarith


/-- If `inhull S ≥ 1`, every hull-boundary edge of `hullBoundaryCycle S` can be replaced by a
non-crossing Hamiltonian path through `interiorPoints S`, yielding at least
`(hullBoundaryPoints S).card` distinct polygonalizations of `S`. -/
theorem card_hullBoundaryPoints_le_numPolygonalizations_of_inhull_pos
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hI : (interiorPoints S).Nonempty) :
    (hullBoundaryPoints S).card ≤ numPolygonalizations S := by
  classical
  have hnc := not_collinear_of_interiorPoints_nonempty hI
  let C := hullBoundaryCycle S
  have hC_simp := isSimplePolygonSeq_hullBoundaryCycle hnc
  rcases isSimplePolygonSeq_iff.mp hC_simp with ⟨hC_len3, hC_nd, hC_mem, hC_list, hC_open⟩
  have hC_card : C.length = (hullBoundaryPoints S).card := by
    have htf : C.toFinset = hullBoundaryPoints S := by
      ext x; rw [List.mem_toFinset, mem_hullBoundaryCycle_iff hnc]
    rw [← htf, List.toFinset_card_of_nodup hC_nd]
  let I := interiorPoints S
  have hHI_disj : Disjoint (hullBoundaryPoints S) I := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact (mem_hullBoundaryPoints_iff.mp hp1).2.2 (mem_interiorPoints_iff.mp hp2).2
  have hHI_un : hullBoundaryPoints S ∪ I = S := by
    ext p; rw [Finset.mem_union, mem_hullBoundaryPoints_iff, mem_interiorPoints_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      by_cases hint : p ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
      · exact Or.inr ⟨hp, hint⟩
      · exact Or.inl ⟨hp, subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp)), hint⟩
  have hC_len3' : 3 ≤ C.length := hC_len3
  have hex_poly : ∀ i : Fin C.length, ∃ Q : List (EuclideanSpace ℝ (Fin 2)),
      IsPolygonalizationSeq S Q ∧
      s(polyOfList C i, polyOfList C (finRotate C.length i)) ∉ cycleEdges Q ∧
      ∀ j : Fin C.length, j ≠ i →
        s(polyOfList C j, polyOfList C (finRotate C.length j)) ∈ cycleEdges Q := by
    intro i
    let u := polyOfList C i
    let v := polyOfList C (finRotate C.length i)
    have hu_eq : u = C[i.1]'i.isLt := polyOfList_apply C i
    have hv_eq : v = C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
      rw [show v = C[(finRotate C.length i).1] from polyOfList_apply C _]
      congr 1; exact finRotate_val_eq i
    have huv : u ≠ v := by
      intro h; rw [hu_eq, hv_eq] at h
      have hidx := (List.Nodup.getElem_inj_iff hC_nd).mp h
      exact finRotate_ne_self (by omega) i (Fin.ext (by rw [finRotate_val_eq]; exact hidx.symm))
    have hspec_i := hullBoundaryCycle_edge_spec hnc i
    have hI_pos : ∀ x ∈ I, 0 < orient2D u v x :=
      fun x hx ↦ orient2D_pos_of_mem_interiorPoints_of_nonneg huv hspec_i.1 hx
    let T : Finset (EuclideanSpace ℝ (Fin 2)) := insert u (insert v I)
    have hu_notI : u ∉ I :=
      Finset.disjoint_left.mp hHI_disj ((mem_hullBoundaryCycle_iff hnc).mp
        (hu_eq ▸ List.getElem_mem _))
    have hv_notI : v ∉ I :=
      Finset.disjoint_left.mp hHI_disj ((mem_hullBoundaryCycle_iff hnc).mp
        (hv_eq ▸ List.getElem_mem _))
    have hT_half : ∀ z ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2))),
        0 ≤ orient2D u v z ∧
        (orient2D u v z = 0 → lineProj u v u ≤ lineProj u v z ∧ lineProj u v z ≤ lineProj u v v) :=
      convexHull_min
        (t := {z | 0 ≤ orient2D u v z ∧
          (orient2D u v z = 0 → lineProj u v u ≤ lineProj u v z ∧ lineProj u v z ≤ lineProj u v v)})
        (fun z hz ↦ by
          change 0 ≤ orient2D u v z ∧
            (orient2D u v z = 0 → lineProj u v u ≤ lineProj u v z ∧ lineProj u v z ≤ lineProj u v v)
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
          · refine ⟨by rw [orient2D_self_outer], fun _ ↦ ⟨le_rfl, ?_⟩⟩
            rw [lineProj_eq, lineProj_eq]
            nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
          · rcases Finset.mem_insert.mp hz' with rfl | hzI
            · refine ⟨by rw [orient2D_self_right], fun _ ↦ ⟨?_, le_rfl⟩⟩
              rw [lineProj_eq, lineProj_eq]
              nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
            · exact ⟨(hI_pos z hzI).le, fun h0 ↦ absurd h0 (hI_pos z hzI).ne'⟩)
        (fun x hx y hy t₁ t₂ ht₁ ht₂ hsum ↦ by
          change 0 ≤ orient2D u v (t₁ • x + t₂ • y) ∧
            (orient2D u v (t₁ • x + t₂ • y) = 0 →
              lineProj u v u ≤ lineProj u v (t₁ • x + t₂ • y) ∧
              lineProj u v (t₁ • x + t₂ • y) ≤ lineProj u v v)
          rw [orient2D_combo u v x y hsum, lineProj_combo u v x y hsum]
          refine ⟨add_nonneg (mul_nonneg ht₁ hx.1) (mul_nonneg ht₂ hy.1), fun h0 ↦ ?_⟩
          rcases eq_or_lt_of_le ht₁ with rfl | ht1p
          · have ht2_1 : t₂ = 1 := by linarith
            rw [zero_mul, zero_add, ht2_1, one_mul] at h0 ⊢
            exact hy.2 h0
          · rcases eq_or_lt_of_le ht₂ with rfl | ht2p
            · have ht1_1 : t₁ = 1 := by linarith
              rw [zero_mul, add_zero, ht1_1, one_mul] at h0 ⊢
              exact hx.2 h0
            · have hx0 : orient2D u v x = 0 := by nlinarith only [ht1p, ht2p, hx.1, hy.1, h0]
              have hy0 : orient2D u v y = 0 := by nlinarith only [ht1p, ht2p, hx.1, hy.1, h0]
              have hxb := hx.2 hx0; have hyb := hy.2 hy0
              constructor
              · have hm1 := mul_le_mul_of_nonneg_left hxb.1 ht₁
                have hm2 := mul_le_mul_of_nonneg_left hyb.1 ht₂
                have hta : t₁ * lineProj u v u + t₂ * lineProj u v u = lineProj u v u := by
                  linear_combination lineProj u v u * hsum
                linarith
              · have hm1 := mul_le_mul_of_nonneg_left hxb.2 ht₁
                have hm2 := mul_le_mul_of_nonneg_left hyb.2 ht₂
                have htb : t₁ * lineProj u v v + t₂ * lineProj u v v = lineProj u v v := by
                  linear_combination lineProj u v v * hsum
                linarith)
    have hu_hvT : u ∈ hullVertices T := by
      rw [mem_hullVertices_iff]
      refine ⟨Finset.mem_insert_self u _, subset_convexHull ℝ _ (Finset.mem_coe.mpr
        (Finset.mem_insert_self u _)), fun a ha b hb ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ ↦ ?_⟩
      have h0 : t₁ * orient2D u v a + t₂ * orient2D u v b = 0 := by
        rw [← orient2D_combo u v a b hsum, hcomb, orient2D_self_outer]
      have ha0 : orient2D u v a = 0 := by
        nlinarith only [ht₁, ht₂, (hT_half a ha).1, (hT_half b hb).1, h0]
      have hb0 : orient2D u v b = 0 := by
        nlinarith only [ht₁, ht₂, (hT_half a ha).1, (hT_half b hb).1, h0]
      have hlp_comb : t₁ * lineProj u v a + t₂ * lineProj u v b = lineProj u v u := by
        rw [← lineProj_combo u v a b hsum, hcomb]
      have hlpa : lineProj u v a = lineProj u v u := by
        have h1 := ((hT_half a ha).2 ha0).1; have h2 := ((hT_half b hb).2 hb0).1
        by_contra hne
        have hlt : lineProj u v u < lineProj u v a := lt_of_le_of_ne h1 (Ne.symm hne)
        have hm1 := mul_lt_mul_of_pos_left hlt ht₁
        have hm2 := mul_le_mul_of_nonneg_left h2 ht₂.le
        have hta : t₁ * lineProj u v u + t₂ * lineProj u v u = lineProj u v u := by
          linear_combination lineProj u v u * hsum
        linarith
      exact eq_of_orient2D_zero_of_lineProj_eq huv ha0 (orient2D_self_outer u v) hlpa
    have hv_hvT : v ∈ hullVertices T := by
      rw [mem_hullVertices_iff]
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v _),
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_insert_self v _))), fun a ha b hb ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩ ↦ ?_⟩
      have h0 : t₁ * orient2D u v a + t₂ * orient2D u v b = 0 := by
        rw [← orient2D_combo u v a b hsum, hcomb, orient2D_self_right]
      have ha0 : orient2D u v a = 0 := by
        nlinarith only [ht₁, ht₂, (hT_half a ha).1, (hT_half b hb).1, h0]
      have hb0 : orient2D u v b = 0 := by
        nlinarith only [ht₁, ht₂, (hT_half a ha).1, (hT_half b hb).1, h0]
      have hlp_comb : t₁ * lineProj u v a + t₂ * lineProj u v b = lineProj u v v := by
        rw [← lineProj_combo u v a b hsum, hcomb]
      have hlpa : lineProj u v a = lineProj u v v := by
        have h1 := ((hT_half a ha).2 ha0).2; have h2 := ((hT_half b hb).2 hb0).2
        by_contra hne
        have hlt : lineProj u v a < lineProj u v v := lt_of_le_of_ne h1 hne
        have hm1 := mul_lt_mul_of_pos_left hlt ht₁
        have hm2 := mul_le_mul_of_nonneg_left h2 ht₂.le
        have htb : t₁ * lineProj u v v + t₂ * lineProj u v v = lineProj u v v := by
          linear_combination lineProj u v v * hsum
        linarith
      exact eq_of_orient2D_zero_of_lineProj_eq huv ha0 (orient2D_self_right u v) hlpa
    obtain ⟨P, hP_max, hP_hd, hP_lt⟩ :=
      exists_hamiltonianPath_endpoints_of_mem_hullVertices hu_hvT hv_hvT huv
    have hP_ham := hP_max.isHamiltonianPathSeq ⟨u, Finset.mem_insert_self u _⟩
    rcases isHamiltonianPathSeq_iff.mp hP_ham with ⟨hP_ne, hP_nc, hP_len⟩
    rcases isNoncrossingPathSeq_iff.mp hP_nc with ⟨hP_nd, hP_mem, hP_open, hP_seg⟩
    have hT_card : T.card = I.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hu_notI]),
        Finset.card_insert_of_notMem hv_notI]
    have hI_pos_card : 1 ≤ I.card := Finset.card_pos.mpr hI
    have hP_len_eq : P.length = I.card + 2 := by rw [hP_len]; exact hT_card
    have hP_len3 : 3 ≤ P.length := by omega
    have hP_tail_ne : P.tail ≠ [] := by
      cases P with | nil => simp at hP_ne | cons _ tl =>
        cases tl with | nil => simp at hP_len3 | cons _ _ => simp
    let mid := P.tail.dropLast
    have hP_decomp : P = u :: mid ++ [v] := by
      cases hP : P with
      | nil => exact False.elim (hP_ne hP)
      | cons a tl =>
          simp only [hP, List.head?_cons, Option.some.injEq] at hP_hd
          subst hP_hd
          have htl_ne : tl ≠ [] := by rw [hP] at hP_tail_ne; exact hP_tail_ne
          have htl_lt : tl.getLast htl_ne = v := by
            rw [hP] at hP_lt
            have hgl : tl.getLast? = some v := by
              cases tl with
              | nil => exact absurd rfl htl_ne
              | cons b bs => simpa [List.getLast?_cons_cons] using hP_lt
            rw [List.getLast?_eq_some_getLast htl_ne, Option.some.injEq] at hgl
            exact hgl
          have hsp := List.dropLast_append_getLast htl_ne
          rw [htl_lt] at hsp
          simp only [mid, hP, List.tail_cons, List.cons_append, hsp]
    have hmid_len : mid.length = I.card := by
      have hlen_d := congrArg List.length hP_decomp
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_d; omega
    have hmid_ne : mid ≠ [] := by intro h; simp [h] at hmid_len; omega
    have hmid_memI : ∀ x ∈ mid, x ∈ I := by
      intro x hx
      have hxP : x ∈ P := by rw [hP_decomp]; simp [hx]
      have hxT := hP_mem x hxP
      have hnd := hP_nd
      rw [hP_decomp, List.cons_append, List.nodup_cons, List.nodup_append] at hnd
      have hxu : x ≠ u := fun h ↦ hnd.1 (List.mem_append_left _ (h ▸ hx))
      have hxv : x ≠ v := fun h ↦ hnd.2.2.2 x hx v (by simp) h
      rcases Finset.mem_insert.mp hxT with rfl | hx'
      · exact False.elim (hxu rfl)
      · rcases Finset.mem_insert.mp hx' with rfl | hxI
        · exact False.elim (hxv rfl)
        · exact hxI
    let C_rot := C.rotate ((i.1 + 1) % C.length)
    have hCrot_len : C_rot.length = C.length := List.length_rotate C _
    have hCrot_0 : C_rot[0]'(by omega) = v := by
      simp only [C_rot, List.getElem_rotate, Nat.zero_add, Nat.mod_mod]; exact hv_eq.symm
    have hCrot_last : C_rot[C.length - 1]'(by omega) = u := by
      simp only [C_rot, List.getElem_rotate]
      rw [hu_eq]; congr 1
      have h1 : (C.length - 1 + (i.1 + 1) % C.length) % C.length =
          (C.length - 1 + (i.1 + 1)) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show C.length - 1 + (i.1 + 1) = i.1 + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
    let Q := C_rot ++ mid
    have hQ_len_add : Q.length = C.length + mid.length := by rw [List.length_append, hCrot_len]
    have hQ_len : Q.length = S.card := by
      rw [hQ_len_add, hC_card, hmid_len, ← Finset.card_union_of_disjoint hHI_disj, hHI_un]
    have hQ_nd : Q.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_rotate.mpr hC_nd, ?_, fun x hx1 y hx2 hxy ↦ ?_⟩
      · have hnd := hP_nd; rw [hP_decomp, List.cons_append, List.nodup_cons,
        List.nodup_append] at hnd
        exact hnd.2.1
      · subst hxy
        exact Finset.disjoint_left.mp hHI_disj
          ((mem_hullBoundaryCycle_iff hnc).mp ((List.mem_rotate).mp hx1)) (hmid_memI x hx2)
    have hQ_mem : ∀ x ∈ Q, x ∈ S := by
      intro x hx; rcases List.mem_append.mp hx with h | h
      · exact hC_mem x (List.mem_rotate.mp h)
      · exact (mem_interiorPoints_iff.mp (hmid_memI x h)).1
    -- Helper: classify every edge `k : Fin Q.length` of `Q` as either an edge of `C_rot` (`k <
    -- C.length - 1`)
    -- or an edge of `P` (`C.length - 1 ≤ k`).
    have hQ_edge_C : ∀ (k : Fin Q.length), k.1 < C.length - 1 →
        let idx : Fin C.length := ⟨(k.1 + (i.1 + 1) % C.length) % C.length, Nat.mod_lt _ (by omega)⟩
        idx ≠ i ∧
        polyOfList Q k = polyOfList C idx ∧
        polyOfList Q (finRotate Q.length k) = polyOfList C (finRotate C.length idx) := by
      intro k hk
      dsimp only
      have hk_rot : k.1 < C_rot.length := by omega
      have hk1_rot : k.1 + 1 < C_rot.length := by omega
      have hidx_ne : (⟨(k.1 + (i.1 + 1) % C.length) % C.length, Nat.mod_lt _ (by omega)⟩ :
          Fin C.length) ≠ i := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        have h1 : (k.1 + (i.1 + 1) % C.length) % C.length = (k.1 + i.1 + 1) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rw [h1] at hv
        by_cases hlt : k.1 + i.1 + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show k.1 + i.1 + 1 = (k.1 + i.1 + 1 - C.length) + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      refine ⟨hidx_ne, ?_, ?_⟩
      · rw [polyOfList_apply, polyOfList_apply]
        simp only [Q, List.getElem_append_left hk_rot, C_rot, List.getElem_rotate]
      · have hk1_Q : (finRotate Q.length k).1 = k.1 + 1 := by
          rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]
        have hrot_idx : (finRotate C.length ⟨(k.1 + (i.1 + 1) % C.length) % C.length,
            Nat.mod_lt _ (by omega)⟩).1 =
            ((k.1 + (i.1 + 1) % C.length) % C.length + 1) % C.length := finRotate_val_eq _
        simp only [polyOfList_apply, hk1_Q, hrot_idx, Q, List.getElem_append_left hk1_rot,
          C_rot, List.getElem_rotate]
        congr 1
        have hL : (k.1 + 1 + (i.1 + 1) % C.length) % C.length =
            (k.1 + i.1 + 2) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
        have hR : ((k.1 + (i.1 + 1) % C.length) % C.length + 1) % C.length =
            (k.1 + i.1 + 2) % C.length := by
          have h1 : (k.1 + (i.1 + 1) % C.length) % C.length = (k.1 + i.1 + 1) % C.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact hL.trans hR.symm
    have hQ_edge_P : ∀ (k : Fin Q.length), C.length - 1 ≤ k.1 →
        let m := k.1 - (C.length - 1)
        m + 1 < P.length ∧
        polyOfList Q k = P[m]'(by omega) ∧
        polyOfList Q (finRotate Q.length k) = P[m + 1]'(by omega) ∧
        openSegment ℝ (polyOfList Q k) (polyOfList Q (finRotate Q.length k)) ⊆
          interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
      intro k hk
      dsimp only
      have hklt := k.isLt
      have hm_lt : k.1 - (C.length - 1) + 1 < P.length := by omega
      have hP_get : ∀ j (hj : j < P.length),
          P[j]'hj = if j = 0 then u else if h2 : j - 1 < mid.length then mid[j - 1]'h2 else v := by
        intro j hj
        conv_lhs => simp only [hP_decomp]
        cases j with
        | zero => simp
        | succ j' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, List.cons_append, List.getElem_cons_succ]
            by_cases h2 : j' < mid.length
            · simp only [h2, ↓reduceDIte, List.getElem_append_left h2]
            · simp only [h2, ↓reduceDIte, List.getElem_append_right (by omega : mid.length ≤ j')]
              have hz : j' - mid.length = 0 := by omega
              simp only [hz, List.getElem_cons_zero]
      have h1 : polyOfList Q k = P[k.1 - (C.length - 1)]'(by omega) := by
        rw [polyOfList_apply, hP_get]
        by_cases hfirst : k.1 = C.length - 1
        · have hz : k.1 - (C.length - 1) = 0 := by omega
          simp only [hz, ↓reduceIte]
          simp only [Q, hfirst, List.getElem_append_left (by omega : C.length - 1 < C_rot.length)]
          exact hCrot_last
        · have hnz : k.1 - (C.length - 1) ≠ 0 := by omega
          have hmlt : k.1 - (C.length - 1) - 1 < mid.length := by omega
          simp only [hnz, hmlt, ↓reduceIte, ↓reduceDIte, Q,
            List.getElem_append_right (by omega : C_rot.length ≤ k.1)]
          congr 1; omega
      have h2 : polyOfList Q (finRotate Q.length k) = P[k.1 - (C.length - 1) + 1]'hm_lt := by
        have hrot_k : (finRotate Q.length k).1 = (k.1 + 1) % Q.length := finRotate_val_eq k
        simp only [polyOfList_apply, hrot_k]
        rw [hP_get]
        have hnz : k.1 - (C.length - 1) + 1 ≠ 0 := by omega
        simp only [hnz, ↓reduceIte]
        by_cases hlast : k.1 + 1 = Q.length
        · have hnot : ¬ (k.1 - (C.length - 1) + 1 - 1 < mid.length) := by omega
          simp only [hlast, Nat.mod_self, hnot, ↓reduceDIte, Q,
            List.getElem_append_left (by omega : 0 < C_rot.length)]
          exact hCrot_0
        · have hmod : (k.1 + 1) % Q.length = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hmlt : k.1 - (C.length - 1) + 1 - 1 < mid.length := by omega
          simp only [hmod, hmlt, ↓reduceDIte, Q,
            List.getElem_append_right (by omega : C_rot.length ≤ k.1 + 1)]
          congr 1; omega
      refine ⟨hm_lt, h1, h2, ?_⟩
      -- At least one of `P[m]` or `P[m + 1]` is in `mid ⊆ I ⊆ interior (convexHull ℝ S)`!
      have hmem_ch : ∀ x ∈ P, x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦
        subset_convexHull ℝ _ (Finset.mem_coe.mpr (by
          rcases Finset.mem_insert.mp (hP_mem x hx) with rfl | hx'
          · exact hC_mem u (hu_eq ▸ List.getElem_mem _)
          · rcases Finset.mem_insert.mp hx' with rfl | hxI
            · exact hC_mem v (hv_eq ▸ List.getElem_mem _)
            · exact (mem_interiorPoints_iff.mp hxI).1))
      rw [h1, h2]
      by_cases hm0 : k.1 - (C.length - 1) = 0
      · have hnext : P[k.1 - (C.length - 1) + 1]'hm_lt ∈ I := by
          rw [hP_get]
          have hnz : k.1 - (C.length - 1) + 1 ≠ 0 := by omega
          have hltm : k.1 - (C.length - 1) + 1 - 1 < mid.length := by omega
          simp only [hnz, hltm, ↓reduceIte, ↓reduceDIte]
          exact hmid_memI _ (List.getElem_mem _)
        rw [openSegment_symm]
        exact openSegment_interior_subset_interior (convex_convexHull ℝ _)
          (mem_interiorPoints_iff.mp hnext).2 (hmem_ch _ (List.getElem_mem _))
      · have hcur : P[k.1 - (C.length - 1)]'(by omega) ∈ I := by
          rw [hP_get]
          have hltm : k.1 - (C.length - 1) - 1 < mid.length := by omega
          simp only [hm0, hltm, ↓reduceIte, ↓reduceDIte]
          exact hmid_memI _ (List.getElem_mem _)
        exact openSegment_interior_subset_interior (convex_convexHull ℝ _)
          (mem_interiorPoints_iff.mp hcur).2 (hmem_ch _ (List.getElem_mem _))
    have hQ_open : ∀ k : Fin Q.length,
        Disjoint (openSegment ℝ (polyOfList Q k) (polyOfList Q (finRotate Q.length k)))
          (S : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro k
      by_cases hk : k.1 < C.length - 1
      · obtain ⟨_, h1, h2⟩ := hQ_edge_C k hk
        rw [h1, h2]; exact hC_open _
      · obtain ⟨hm_lt, h1, h2, hint_sub⟩ := hQ_edge_P k (by omega)
        rw [Set.disjoint_left]; intro z hz hzS
        have hz_int := hint_sub hz
        have hzI : z ∈ I := mem_interiorPoints_iff.mpr ⟨Finset.mem_coe.mp hzS, hz_int⟩
        rw [h1, h2] at hz
        exact Set.disjoint_left.mp (hP_open _ hm_lt) hz
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzI)))
    have hQ_simpList : IsSimplePolygonList Q := by
      refine isSimplePolygonList_of_segmentsNoncrossing (by omega) hQ_nd fun k₁ k₂ hk12 ↦ ?_
      by_cases h1 : k₁.1 < C.length - 1 <;> by_cases h2 : k₂.1 < C.length - 1
      · obtain ⟨_, he1a, he1b⟩ := hQ_edge_C k₁ h1
        obtain ⟨_, he2a, he2b⟩ := hQ_edge_C k₂ h2
        rw [he1a, he1b, he2a, he2b]
        have hidx_ne : (⟨(k₁.1 + (i.1 + 1) % C.length) % C.length, Nat.mod_lt _ (by omega)⟩ :
            Fin C.length) ≠
            ⟨(k₂.1 + (i.1 + 1) % C.length) % C.length, Nat.mod_lt _ (by omega)⟩ := by
          intro heq
          have hv := congrArg Fin.val heq; dsimp only at hv
          have hk12' : k₁.1 ≠ k₂.1 := fun h ↦ hk12 (Fin.ext h)
          have hsub : ((k₁.1 + (i.1 + 1) % C.length) % C.length +
              (C.length - (i.1 + 1) % C.length)) % C.length = k₁.1 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hlt_m : (i.1 + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
            rw [show k₁.1 + (i.1 + 1) % C.length + (C.length - (i.1 + 1) % C.length) =
                k₁.1 + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hsub2 : ((k₂.1 + (i.1 + 1) % C.length) % C.length +
              (C.length - (i.1 + 1) % C.length)) % C.length = k₂.1 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hlt_m : (i.1 + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
            rw [show k₂.1 + (i.1 + 1) % C.length + (C.length - (i.1 + 1) % C.length) =
                k₂.1 + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hv] at hsub; exact hk12' (hsub.symm.trans hsub2)
        have hC_sl : IsSimplePolygonList C := isSimplePolygonList_iff.mpr ⟨hC_len3', hC_nd, hC_list⟩
        exact hC_sl.segmentsNoncrossing hidx_ne
      · obtain ⟨_, he1a, he1b⟩ := hQ_edge_C k₁ h1
        obtain ⟨_, he2a, he2b, hint2⟩ := hQ_edge_P k₂ (by omega)
        rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
        have hfr1 : z ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
          (hullBoundaryCycle_edge_spec hnc _).2.1 (by rwa [← he1a, ← he1b])
        have hz_not_op2 : z ∉ openSegment ℝ (polyOfList Q k₂)
            (polyOfList Q (finRotate Q.length k₂)) := fun hop ↦ hfr1.2 (hint2 hop)
        have hz_end2 : z = polyOfList Q k₂ ∨ z = polyOfList Q (finRotate Q.length k₂) :=
          (mem_segment_iff_open_or_end.mp hz2).resolve_left hz_not_op2
        have hz_S : z ∈ S := by
          rcases hz_end2 with rfl | rfl <;>
            exact hQ_mem _ (by rw [polyOfList_apply]; exact List.getElem_mem _)
        have hz_not_op1 : z ∉ openSegment ℝ (polyOfList Q k₁)
            (polyOfList Q (finRotate Q.length k₁)) :=
          fun hop ↦ Set.disjoint_left.mp (hQ_open k₁) hop (Finset.mem_coe.mpr hz_S)
        exact ⟨(mem_segment_iff_open_or_end.mp hz1).resolve_left hz_not_op1, hz_end2⟩
      · obtain ⟨_, he1a, he1b, hint1⟩ := hQ_edge_P k₁ (by omega)
        obtain ⟨_, he2a, he2b⟩ := hQ_edge_C k₂ h2
        rw [segmentsNoncrossing_iff]; intro z ⟨hz1, hz2⟩
        have hfr2 : z ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
          (hullBoundaryCycle_edge_spec hnc _).2.1 (by rwa [← he2a, ← he2b])
        have hz_not_op1 : z ∉ openSegment ℝ (polyOfList Q k₁)
            (polyOfList Q (finRotate Q.length k₁)) := fun hop ↦ hfr2.2 (hint1 hop)
        have hz_end1 : z = polyOfList Q k₁ ∨ z = polyOfList Q (finRotate Q.length k₁) :=
          (mem_segment_iff_open_or_end.mp hz1).resolve_left hz_not_op1
        have hz_S : z ∈ S := by
          rcases hz_end1 with rfl | rfl <;>
            exact hQ_mem _ (by rw [polyOfList_apply]; exact List.getElem_mem _)
        have hz_not_op2 : z ∉ openSegment ℝ (polyOfList Q k₂)
            (polyOfList Q (finRotate Q.length k₂)) :=
          fun hop ↦ Set.disjoint_left.mp (hQ_open k₂) hop (Finset.mem_coe.mpr hz_S)
        exact ⟨hz_end1, (mem_segment_iff_open_or_end.mp hz2).resolve_left hz_not_op2⟩
      · obtain ⟨hm1, he1a, he1b, _⟩ := hQ_edge_P k₁ (by omega)
        obtain ⟨hm2, he2a, he2b, _⟩ := hQ_edge_P k₂ (by omega)
        rw [he1a, he1b, he2a, he2b]
        exact hP_seg _ _ hm1 hm2 (by intro heq; exact hk12 (Fin.ext (by omega)))
    have hQ_poly : IsPolygonalizationSeq S Q :=
      isPolygonalizationSeq_iff_isSimplePolygonSeq_and_length.mpr
        ⟨isSimplePolygonSeq_iff.mpr
          ⟨by omega, hQ_nd, hQ_mem, (isSimplePolygonList_iff.mp hQ_simpList).2.2, hQ_open⟩, hQ_len⟩
    refine ⟨Q, hQ_poly, ?_, ?_⟩
    · intro hmem_uv
      obtain ⟨k, hk, hpair⟩ := (mem_cycleEdges_getElem_iff (by omega)).mp hmem_uv
      let kf : Fin Q.length := ⟨k, hk⟩
      have hkeq : Q[k]'hk = polyOfList Q kf := (polyOfList_apply Q kf).symm
      have hk1eq : Q[(k + 1) % Q.length]'(Nat.mod_lt _ (by omega)) =
          polyOfList Q (finRotate Q.length kf) := by
        rw [polyOfList_apply]; congr 1; exact (finRotate_val_eq kf).symm
      rw [hkeq, hk1eq] at hpair
      by_cases hk_c : kf.1 < C.length - 1
      · obtain ⟨hidx_ne, he1, he2⟩ := hQ_edge_C kf hk_c
        rw [he1, he2] at hpair
        let idx : Fin C.length := ⟨(kf.1 + (i.1 + 1) % C.length) % C.length,
          Nat.mod_lt _ (by omega)⟩
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [polyOfList_apply, polyOfList_apply] at ha
          exact hidx_ne (Fin.ext ((List.Nodup.getElem_inj_iff hC_nd).mp ha))
        · rw [polyOfList_apply, polyOfList_apply] at ha hb
          have h1 : idx = finRotate C.length i :=
            Fin.ext ((List.Nodup.getElem_inj_iff hC_nd).mp ha)
          have h2 : finRotate C.length idx = i :=
            Fin.ext ((List.Nodup.getElem_inj_iff hC_nd).mp hb)
          rw [h1] at h2
          have hv := congrArg Fin.val h2
          rw [finRotate_val_eq, finRotate_val_eq, Nat.mod_add_mod] at hv
          have hi_lt := i.isLt
          by_cases hlt : i.1 + 1 + 1 < C.length
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · rw [show i.1 + 1 + 1 = (i.1 + 2 - C.length) + C.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · obtain ⟨hm_lt, he1, he2, _⟩ := hQ_edge_P kf (by omega)
        rw [he1, he2] at hpair
        have hP0 : P[0]'(by omega) = u := by simp [hP_decomp]
        have hPlast : P[P.length - 1]'(by omega) = v := by
          rw [List.getLast?_eq_some_getLast hP_ne, Option.some.injEq, List.getLast_eq_getElem]
            at hP_lt
          exact hP_lt
        dsimp only [u, v] at hP0 hPlast
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← hP0] at ha; rw [← hPlast] at hb
          have h1 := (List.Nodup.getElem_inj_iff hP_nd).mp ha
          have h2 := (List.Nodup.getElem_inj_iff hP_nd).mp hb
          omega
        · rw [← hPlast] at ha; rw [← hP0] at hb
          have h1 := (List.Nodup.getElem_inj_iff hP_nd).mp ha
          have h2 := (List.Nodup.getElem_inj_iff hP_nd).mp hb
          omega
    · intro j hji
      let k_val := (j.1 + C.length - (i.1 + 1) % C.length) % C.length
      have hk_lt : k_val < C.length - 1 := by
        have hlt_c : k_val < C.length := Nat.mod_lt _ (by omega)
        by_contra hge
        have hkeq : k_val = C.length - 1 := by omega
        have h1 : (k_val + (i.1 + 1) % C.length) % C.length = j.1 := by
          dsimp only [k_val]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hlt_m : (i.1 + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
          rw [show j.1 + C.length - (i.1 + 1) % C.length + (i.1 + 1) % C.length =
              j.1 + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        have h2 : (C.length - 1 + (i.1 + 1) % C.length) % C.length = i.1 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show C.length - 1 + (i.1 + 1) = i.1 + C.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt]
        rw [hkeq, h2] at h1
        exact hji (Fin.ext h1.symm)
      let kf : Fin Q.length := ⟨k_val, by omega⟩
      obtain ⟨_, he1, he2⟩ := hQ_edge_C kf hk_lt
      have hidx_eq : (⟨(kf.1 + (i.1 + 1) % C.length) % C.length, Nat.mod_lt _ (by omega)⟩ :
          Fin C.length) = j := by
        apply Fin.ext; dsimp only [kf, k_val]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hlt_m : (i.1 + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
        rw [show j.1 + C.length - (i.1 + 1) % C.length + (i.1 + 1) % C.length =
            j.1 + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [hidx_eq] at he1 he2
      refine (mem_cycleEdges_iff (by omega)).mpr ⟨kf.1, kf.isLt, ?_⟩
      have h1 : Q[kf.1]'kf.isLt = polyOfList Q kf := (polyOfList_apply Q kf).symm
      have h2 : Q[(kf.1 + 1) % Q.length]'(Nat.mod_lt _ (by omega)) =
          polyOfList Q (finRotate Q.length kf) := by
        rw [polyOfList_apply]; congr 1; exact (finRotate_val_eq kf).symm
      rw [h1, h2, he1, he2]
  choose Q_of hQ_poly hQ_miss hQ_hit using hex_poly
  let φ : Fin C.length → Polygonalization S := fun i ↦ Polygonalization.mk (Q_of i) (hQ_poly i)
  have hφ_inj : Function.Injective φ := by
    intro i₁ i₂ heq
    by_contra hne
    have hrot := (Polygonalization.mk_eq_mk_iff (hQ_poly i₁) (hQ_poly i₂)).mp heq
    have hedges : cycleEdges (Q_of i₁) = cycleEdges (Q_of i₂) := by
      rcases hrot with hr | hr
      · exact cycleEdges_of_isRotated hr
      · rw [cycleEdges_of_isRotated hr, cycleEdges_reverse]
    exact hQ_miss i₁ (hedges ▸ hQ_hit i₂ i₁ hne)
  rw [← hC_card, numPolygonalizations_eq]
  have := Nat.card_le_card_of_injective φ hφ_inj
  simpa [Nat.card_eq_fintype_card] using this


end Papers.arxiv_2303_00147
