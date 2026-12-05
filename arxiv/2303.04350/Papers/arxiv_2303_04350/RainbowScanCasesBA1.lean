module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.RainbowScanCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Covering-Tree Scan Cases B and A1 (`arXiv:2303.04350`, Section 4)

This module proves the first two 5-point scan cases for **Theorem 4**
and **Theorem 3**:

* `seg_right_inter_tree`, `rightmost_not_in_openSegment`, `newLeaf_not_in_openSegment`, and
  `four_sdiff_one_ordered`: reusable attachment helpers.
* `scanStep_caseB_upper`: Case B (split across `ℓ(l', l)`).
* `scanStep_caseA1`: Case A1 (point above `ℓ(l, r)`).
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

/-! ### Case B (Split Around `ℓ(l', l)`) and Case A1 (Point Above `ℓ(l, r)`) -/

section CasesBA1

/-- Helper: if `x` lies in `segment ℝ a b` with `a 0 < x 0` and `∀ u, (T.pos u) 0 ≤ c` with
`c ≤ a 0` or similar, a segment starting at a strictly rightmost vertex `vl` going rightward
meets `T.pointSet` only at `T.pos vl`. -/
theorem seg_right_inter_tree {e : ℕ} {T : GeometricTree (Fin (e + 1))} {vl : Fin (e + 1)}
    (hleft : ∀ u, u ≠ vl → (T.pos u) 0 < (T.pos vl) 0)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : (T.pos vl) 0 < q 0) :
    segment ℝ (T.pos vl) q ∩ T.pointSet = {T.pos vl} := by
  have hle : ∀ u : Fin (e + 1), (T.pos u) 0 ≤ (T.pos vl) 0 := fun u ↦ by
    by_cases hu : u = vl
    · rw [hu]
    · exact (hleft u hu).le
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz_seg, hz_T⟩
    have h1 : (T.pos vl) 0 ≤ z 0 := (x_bounds_of_mem_segment hq.le hz_seg).1
    have h2 : z 0 ≤ (T.pos vl) 0 := tree_pointSet_x_le hle hz_T
    by_contra hne
    by_cases hzq : z = q
    · linarith [congrArg (· 0) hzq]
    · have hop : z ∈ openSegment ℝ (T.pos vl) q := by
        rw [openSegment_eq_segment_sdiff (fun h ↦ hq.ne (congrArg (· 0) h))]
        exact ⟨hz_seg, by simp [hne, hzq]⟩
      linarith [(x_lt_of_mem_openSegment hq hop).1]
  · rintro rfl; exact ⟨left_mem_segment ℝ _ _, T.pos_mem_pointSet vl⟩

/-- Helper: a strictly rightmost vertex of `T` cannot lie in `openSegment` of any segment of `M`.
-/
theorem rightmost_not_in_openSegment {V : Type*} {T : GeometricTree V} {s : ℕ}
    {M : Fin s → TreeSegment V} (hM : IsSegmentPartition T M) {vl : V}
    (hleft : ∀ u, u ≠ vl → (T.pos u) 0 < (T.pos vl) 0) (i : Fin s) :
    T.pos vl ∉ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) := by
  intro hm
  have hne := ((isSegmentPartition_iff T M).mp hM).1 i |>.1
  rcases hm with ⟨a, b, ha, hb, hab, heq⟩
  have h0 := congrArg (· 0) heq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
  have hrel : a * (T.pos (M i).startV) 0 + b * (T.pos (M i).endV) 0 - (T.pos vl) 0 =
      a * ((T.pos (M i).startV) 0 - (T.pos vl) 0) +
      b * ((T.pos (M i).endV) 0 - (T.pos vl) 0) := by
    linear_combination (T.pos vl) 0 * hab
  have hs_le : (T.pos (M i).startV) 0 ≤ (T.pos vl) 0 := by
    by_cases h : (M i).startV = vl
    · rw [h]
    · exact (hleft _ h).le
  have he_le : (T.pos (M i).endV) 0 ≤ (T.pos vl) 0 := by
    by_cases h : (M i).endV = vl
    · rw [h]
    · exact (hleft _ h).le
  by_cases h1 : (M i).startV = vl
  · have h2 : (M i).endV ≠ vl := h1 ▸ hne.symm
    linarith [mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hs_le),
      mul_neg_of_pos_of_neg hb (sub_neg.mpr (hleft _ h2))]
  · linarith [mul_neg_of_pos_of_neg ha (sub_neg.mpr (hleft _ h1)),
      mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr he_le)]

/-- Helper: a point `q ∉ T_old.pointSet` attached via `attachSegAtPoint_full` is not in the
`openSegment` of any segment of `M'`. -/
theorem newLeaf_not_in_openSegment {e s : ℕ} {T : GeometricTree (Fin (e + 1))}
    {M : Fin s → TreeSegment (Fin (e + 1))} (hnc : T.IsNoncrossing) (hM : IsSegmentPartition T M)
    {v : Fin (e + 1)} {w : Fin (e + 1)}
    (hadj : T.graph.Adj w v) (hdeg : ∀ u, T.graph.Adj u v → u = w) (i : Fin s) :
    T.pos v ∉ openSegment ℝ (T.pos (M i).startV) (T.pos (M i).endV) := by
  intro hv_in
  have hnc_raw := (GeometricTree.isNoncrossing_iff T).mp hnc
  have hM_raw := (isSegmentPartition_iff T M).mp hM
  have hmem := (hM_raw.1 i).2.2.2.symm ▸ openSegment_subset_segment ℝ _ _ hv_in
  simp only [Set.mem_iUnion, exists_prop] at hmem
  rcases hmem with ⟨e₀, he₀, hze₀⟩
  induction e₀ using Sym2.ind with
  | _ a b =>
    have hab : T.graph.Adj a b := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 he₀)
    rw [GeometricTree.sym2Segment_mk] at hze₀
    have hv_ab : v = a ∨ v = b := by
      by_contra hneither; push Not at hneither
      have hop : T.pos v ∈ openSegment ℝ (T.pos a) (T.pos b) := by
        rw [openSegment_eq_segment_sdiff (fun h ↦ hab.ne (hnc_raw.2.1 h))]
        refine ⟨hze₀, ?_⟩
        rintro (h1 | h2)
        · exact hneither.1 (hnc_raw.2.1 h1)
        · exact hneither.2 (hnc_raw.2.1 h2)
      exact notMem_openSegment_edge_of_isNoncrossing hnc hab hop
    have he₀_eq : s(a, b) = s(w, v) := by
      rcases hv_ab with rfl | rfl
      · rw [hdeg b hab.symm, Sym2.eq_swap]
      · rw [hdeg a hab]
    -- Every other edge in `(M i).edges` must avoid `v`!
    -- Since `T.pos v ∈ openSegment (M i).startV (M i).endV`, there is a point of `M i` strictly
    -- beyond `T.pos v` on the opposite side of `T.pos w` from `T.pos v`.
    -- Actually even simpler: the union of all edges of `M i` is `segment startV endV`, and `s(w,v)`
    -- is the ONLY edge incident to `v`. So the union of ALL OTHER edges of `M i` is a closed set
    -- avoiding `T.pos v`, while `segment ℝ (T.pos w) (T.pos v)` only hits one side of `T.pos v`!
    have hother_no_v : ∀ e₁ ∈ (M i).edges, e₁ ≠ s(w, v) → T.pos v ∉ T.sym2Segment e₁ := by
      intro e₁ he₁ hne1 hv1
      induction e₁ using Sym2.ind with
      | _ x y =>
        have hxy : T.graph.Adj x y := (SimpleGraph.mem_edgeSet ..).mp ((hM_raw.1 i).2.1 he₁)
        rw [GeometricTree.sym2Segment_mk] at hv1
        have hnc_e := (segmentsNoncrossing_iff ..).mp (hnc_raw.2.2 x y w v hxy hadj hne1)
        have hmem_e := hnc_e ⟨hv1, right_mem_segment ℝ _ _⟩
        rcases hmem_e.1 with h1 | h1
        · have hvx : v = x := hnc_raw.2.1 h1; subst hvx
          exact hne1 (by rw [hdeg y hxy.symm, Sym2.eq_swap])
        · have hvy : v = y := hnc_raw.2.1 h1; subst hvy
          exact hne1 (by rw [hdeg x hxy])
    -- Pick a point of `segment ℝ (T.pos (M i).startV) (T.pos (M i).endV)` near `T.pos v` on the
    -- side opposite to `T.pos w`!
    have hne_end : T.pos (M i).startV ≠ T.pos (M i).endV :=
      fun h ↦ (hM_raw.1 i).1 (hnc_raw.2.1 h)
    have hne_wv : T.pos w ≠ T.pos v := fun h ↦ hadj.ne (hnc_raw.2.1 h)
    -- `T.pos w` lies on `segment startV endV`, so either `T.pos v ∈ openSegment w endV` or
    -- `T.pos v ∈ openSegment w startV`.
    have hw_in : T.pos w ∈ segment ℝ (T.pos (M i).startV) (T.pos (M i).endV) := by
      rw [← (hM_raw.1 i).2.2.2]
      refine Set.mem_biUnion (he₀_eq ▸ he₀) ?_
      rw [GeometricTree.sym2Segment_mk]
      exact left_mem_segment ℝ _ _
    -- Parameterize `segment startV endV` linearly as `startV + t • (endV - startV)`:
    set A := T.pos (M i).startV
    set B := T.pos (M i).endV
    rcases hv_in with ⟨sv, tv, hsv, htv, hstv, hv_eq⟩
    rcases hw_in with ⟨sw, tw, hsw, htw, hstw, hw_eq⟩
    have hv_p : T.pos v = A + tv • (B - A) := by
      rw [← hv_eq, show sv = 1 - tv by linarith]; module
    have hw_p : T.pos w = A + tw • (B - A) := by
      rw [← hw_eq, show sw = 1 - tw by linarith]; module
    have htv_ne_tw : tv ≠ tw := fun h ↦ hne_wv (by rw [hw_p, hv_p, h])
    -- The set `U := ⋃ e₁ ∈ (M i).edges \ {s(w, v)}, T.sym2Segment e₁` is closed and avoids `T.pos
    -- v`!
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      ⋃ e₁ ∈ ((M i).edges \ {s(w, v)}), T.sym2Segment e₁
    have hU_closed : IsClosed U := by
      have hfin : ((M i).edges \ {s(w, v)}).Finite := Set.toFinite _
      refine hfin.isClosed_biUnion fun e₁ _ ↦ ?_
      induction e₁ using Sym2.ind with
      | _ x y => rw [GeometricTree.sym2Segment_mk]; exact (isCompact_segment_fin2 _ _).isClosed
    have hv_not_U : T.pos v ∉ U := by
      simp only [U, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, exists_prop]
      rintro ⟨e₁, ⟨he₁, hne1⟩, hmem1⟩
      exact hother_no_v e₁ he₁ hne1 hmem1
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_closed.isOpen_compl (T.pos v) hv_not_U
    have hBA_pos : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_end.symm)
    -- Pick a tiny step `δ > 0` moving away from `tw` inside `(0, 1)` and within `r` of `T.pos v`!
    let δ : ℝ := min (min (tv / 2) ((1 - tv) / 2)) (r / (2 * ‖B - A‖))
    have hδ_pos : 0 < δ :=
      lt_min (lt_min (by linarith) (by linarith)) (div_pos hr_pos (by positivity))
    let t_test : ℝ := if tw < tv then tv + δ else tv - δ
    have ht_0 : 0 ≤ t_test := by
      dsimp only [t_test]; split_ifs
      · linarith
      · have : δ ≤ tv / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have ht_1 : t_test ≤ 1 := by
      dsimp only [t_test]; split_ifs
      · have : δ ≤ (1 - tv) / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
      · linarith
    let z : EuclideanSpace ℝ (Fin 2) := A + t_test • (B - A)
    have hz_in_seg : z ∈ segment ℝ A B := by
      refine ⟨1 - t_test, t_test, by linarith, ht_0, by ring, ?_⟩
      dsimp only [z]; module
    have hz_dist : dist z (T.pos v) < r := by
      rw [dist_eq_norm]
      have hsub : z - T.pos v = (t_test - tv) • (B - A) := by
        dsimp only [z]; rw [hv_p]; module
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have habs : |t_test - tv| = δ := by
        dsimp only [t_test]; split_ifs <;> simp [abs_of_pos hδ_pos]
      rw [habs]
      have hδ_r : δ ≤ r / (2 * ‖B - A‖) := min_le_right _ _
      have hmul : δ * ‖B - A‖ ≤ r / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hδ_r hBA_pos.le
        have h2 : r / (2 * ‖B - A‖) * ‖B - A‖ = r / 2 := by field_simp [hBA_pos.ne']
        linarith
      linarith
    have hz_not_U : z ∉ U := hball hz_dist
    have hz_in_wv : z ∈ segment ℝ (T.pos w) (T.pos v) := by
      rw [← (hM_raw.1 i).2.2.2] at hz_in_seg
      simp only [Set.mem_iUnion, exists_prop] at hz_in_seg
      rcases hz_in_seg with ⟨e₁, he₁, hze₁⟩
      by_cases he1_wv : e₁ = s(w, v)
      · rwa [he1_wv, GeometricTree.sym2Segment_mk] at hze₁
      · exact (hz_not_U (Set.mem_biUnion ⟨he₁, he1_wv⟩ hze₁)).elim
    rcases hz_in_wv with ⟨a1, b1, ha1, hb1, hab1, hzeq⟩
    have hcoeff : (t_test - (a1 * tw + b1 * tv)) • (B - A) = 0 := by
      have h1 : z - (a1 • T.pos w + b1 • T.pos v) = 0 := by rw [hzeq, sub_self]
      have h2 : z - (a1 • T.pos w + b1 • T.pos v) = (t_test - (a1 * tw + b1 * tv)) • (B - A) := by
        dsimp only [z]; rw [hw_p, hv_p, show a1 = 1 - b1 by linarith]; module
      rwa [h2] at h1
    have hteq : t_test = a1 * tw + b1 * tv :=
      sub_eq_zero.mp ((smul_eq_zero.mp hcoeff).resolve_right (sub_ne_zero.mpr hne_end.symm))
    dsimp only [t_test] at hteq
    split_ifs at hteq with hlt
    · have : a1 * tw + b1 * tv ≤ tv := by
        have hrel : a1 * tw + b1 * tv - tv = a1 * (tw - tv) := by linear_combination tv * hab1
        linarith [mul_nonpos_of_nonneg_of_nonpos ha1 (sub_nonpos.mpr hlt.le)]
      linarith
    · push Not at hlt
      have hgt : tv < tw := lt_of_le_of_ne hlt htv_ne_tw
      have : tv ≤ a1 * tw + b1 * tv := by
        have hrel : a1 * tw + b1 * tv - tv = a1 * (tw - tv) := by linear_combination tv * hab1
        linarith [mul_nonneg ha1 (sub_nonneg.mpr hgt.le)]
      linarith

/-- Helper: extracting the three remaining indices in `{m+1, m+2, m+3, m+4} \ {c_hi}` in
strictly increasing order. -/
theorem four_sdiff_one_ordered {k m : ℕ} (hm5 : m + 5 ≤ k) {c_hi : Fin k}
    (hc : m + 1 ≤ c_hi.1 ∧ c_hi.1 ≤ m + 4) :
    ∃ (j₁ j₂ j₃ : Fin k),
      m + 1 ≤ j₁.1 ∧ j₁ < j₂ ∧ j₂ < j₃ ∧ j₃.1 ≤ m + 4 ∧
      j₁ ≠ c_hi ∧ j₂ ≠ c_hi ∧ j₃ ≠ c_hi ∧
      (∀ i : Fin k, m + 1 ≤ i.1 → i.1 ≤ m + 4 → i = c_hi ∨ i = j₁ ∨ i = j₂ ∨ i = j₃) ∧
      (c_hi.1 < m + 4 → j₃ = ⟨m + 4, by omega⟩) := by
  have hcases : c_hi.1 = m + 1 ∨ c_hi.1 = m + 2 ∨ c_hi.1 = m + 3 ∨ c_hi.1 = m + 4 := by omega
  rcases hcases with h | h | h | h
  · refine ⟨⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩, ⟨m + 4, by omega⟩, by dsimp only; omega,
      Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), le_rfl,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun i h1 h2 ↦ ?_, fun _ ↦ rfl⟩
    by_cases hi : i.1 = m + 1
    · left; exact Fin.ext (by omega)
    · by_cases hi2 : i.1 = m + 2
      · right; left; exact Fin.ext hi2
      · by_cases hi3 : i.1 = m + 3
        · right; right; left; exact Fin.ext hi3
        · right; right; right; exact Fin.ext (by dsimp only; omega)
  · refine ⟨⟨m + 1, by omega⟩, ⟨m + 3, by omega⟩, ⟨m + 4, by omega⟩, le_rfl,
      Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), le_rfl,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun i h1 h2 ↦ ?_, fun _ ↦ rfl⟩
    by_cases hi : i.1 = m + 2
    · left; exact Fin.ext (by omega)
    · by_cases hi1 : i.1 = m + 1
      · right; left; exact Fin.ext hi1
      · by_cases hi3 : i.1 = m + 3
        · right; right; left; exact Fin.ext hi3
        · right; right; right; exact Fin.ext (by dsimp only; omega)
  · refine ⟨⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩, ⟨m + 4, by omega⟩, le_rfl,
      Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), le_rfl,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun i h1 h2 ↦ ?_, fun _ ↦ rfl⟩
    by_cases hi : i.1 = m + 3
    · left; exact Fin.ext (by omega)
    · by_cases hi1 : i.1 = m + 1
      · right; left; exact Fin.ext hi1
      · by_cases hi2 : i.1 = m + 2
        · right; right; left; exact Fin.ext hi2
        · right; right; right; exact Fin.ext (by dsimp only; omega)
  · refine ⟨⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩, le_rfl,
      Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), by dsimp only; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp only at this; omega,
      fun i h1 h2 ↦ ?_, fun hlt ↦ by omega⟩
    by_cases hi : i.1 = m + 4
    · left; exact Fin.ext (by omega)
    · by_cases hi1 : i.1 = m + 1
      · right; left; exact Fin.ext hi1
      · by_cases hi2 : i.1 = m + 2
        · right; right; left; exact Fin.ext hi2
        · right; right; right; exact Fin.ext (by dsimp only; omega)

/-- **Case B (upper half)** of the 5-point scan step (`main.tex:530`): when `c_hi` maximizes
`slope l ·` over `S₄ = {pts (m+1), ..., pts (m+4)}` with `0 < orient2 l' l c_hi` and
`0 ≤ orient2 (T.pos vl') l' l`, we extend `vl'—vl` rightward to `x = ℓ(vl', l') ∩ ℓ(l, c_hi)`
(`l' 0 < x 0 ≤ l 0`), attach `x—c_hi`, shoot `p → q` leftward for two of the remaining points,
and attach the final segment, using `+3` segments, `+≤1` fork multiplicity, and ZERO new `F`
intersections. -/
theorem scanStep_caseB_upper {k : ℕ} {hk2 : 2 ≤ k}
    {P K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P)
    (hKP : K ⊆ P) (hFP : F ⊆ P) (hKF : Disjoint K F)
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} (hpts_K : ∀ i, pts i ∈ K)
    (hpts_mono : StrictMono (fun i ↦ (pts i) 0))
    {M_Y : ℝ} (hMY_int : ∀ i j : Fin k, 0 < i.1 → i < j →
      -M_Y < lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) ∧
      lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) < M_Y)
    {m : ℕ} {hm2 : 2 ≤ m} (hm5 : m + 5 ≤ k)
    (st : RainbowScanState hk2 K F pts M_Y m hm2 (by omega))
    {c_hi : Fin k} (hc_range : m + 1 ≤ c_hi.1 ∧ c_hi.1 ≤ m + 4)
    (hc_max : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 4 → j ≠ c_hi →
      orient2 (pts ⟨m, by omega⟩) (pts c_hi) (pts j) < 0)
    (hc_above : 0 < orient2 (pts ⟨m - 1, by omega⟩) (pts ⟨m, by omega⟩) (pts c_hi))
    (hl_above : 0 ≤ orient2 (st.T.pos st.vl') (st.T.pos st.vl) (pts ⟨m, by omega⟩)) :
    Nonempty (RainbowScanState hk2 K F pts M_Y (m + 5) (by omega) hm5) := by
  classical
  set l' := pts ⟨m - 1, by omega⟩
  set l := pts ⟨m, by omega⟩
  set r := pts ⟨m + 4, by omega⟩
  set c := pts c_hi
  set x₀ := (pts ⟨0, by omega⟩) 0
  set u' := st.T.pos st.vl'
  have hl'_eq : st.T.pos st.vl = l' := st.hvl_pos
  have hu'_lt_l' : u' 0 < l' 0 := st.hleft st.vl' st.hadj.ne
  have hl'_lt_l : l' 0 < l 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_c : l 0 < c 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hx₀_lt_l : x₀ < l 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hdiv_step : ((m + 5) - 2) / 5 = (m - 2) / 5 + 1 := by omega
  -- Slopes: `slope u' l' ≤ slope l' l < slope l c`.
  have hsl1 : slope u' l' ≤ slope l' l := by
    rw [hl'_eq] at hl_above
    have h1 : 0 < l' 0 - u' 0 := sub_pos.mpr hu'_lt_l'
    have h2 : 0 < l 0 - l' 0 := sub_pos.mpr hl'_lt_l
    rw [orient2_eq] at hl_above
    simp only [slope_eq]; rw [div_le_div_iff₀ h1 h2]
    linarith [show (l' 0 - u' 0) * (l 1 - l' 1) - (l' 1 - u' 1) * (l 0 - l' 0) =
      (l' 0 - u' 0) * (l 1 - u' 1) - (l' 1 - u' 1) * (l 0 - u' 0) by ring]
  have hsl2 : slope l' l < slope l c := (orient2_pos_iff_slope_lt hl'_lt_l hl_lt_c).mp hc_above
  have hsl_lt : slope u' l' < slope l c := hsl1.trans_lt hsl2
  set x := lineInter u' l' l c
  have hD_pos : 0 < cross2 (l' - u') (c - l) := by
    rw [cross2_sub_eq_mul_slope_sub hu'_lt_l'.ne hl_lt_c.ne]
    exact mul_pos (mul_pos (sub_pos.mpr hu'_lt_l') (sub_pos.mpr hl_lt_c)) (sub_pos.mpr hsl_lt)
  have hx_on_u'l' : orient2 u' l' x = 0 := orient2_lineInter_left _ _ _ _
  have hx_on_lc : orient2 l c x = 0 := orient2_lineInter_right hD_pos.ne'
  -- Locate `l' 0 < x 0 ≤ l 0`:
  have hl'_lt_x : l' 0 < x 0 := by
    have hrel : (l' 0 - u' 0) * orient2 l c l' = (x 0 - l' 0) * cross2 (l' - u') (c - l) := by
      rw [orient2_eq] at hx_on_u'l' hx_on_lc
      simp only [orient2_eq, cross2_eq, PiLp.sub_apply]
      linear_combination -(c 0 - l 0) * hx_on_u'l' + (l' 0 - u' 0) * hx_on_lc
    have hcyc : orient2 l c l' = orient2 l' l c := by simp only [orient2_eq]; ring
    have hprod : 0 < (x 0 - l' 0) * cross2 (l' - u') (c - l) :=
      hrel ▸ mul_pos (sub_pos.mpr hu'_lt_l') (hcyc ▸ hc_above)
    exact sub_pos.mp (pos_of_mul_pos_left hprod hD_pos.le)
  have hx_le_l : x 0 ≤ l 0 := by
    have hrel : (c 0 - l 0) * orient2 u' l' l = (l 0 - x 0) * cross2 (l' - u') (c - l) := by
      rw [orient2_eq] at hx_on_u'l' hx_on_lc
      simp only [orient2_eq, cross2_eq, PiLp.sub_apply]
      linear_combination (c 0 - l 0) * hx_on_u'l' - (l' 0 - u' 0) * hx_on_lc
    rw [hl'_eq] at hl_above
    have hprod : 0 ≤ (l 0 - x 0) * cross2 (l' - u') (c - l) :=
      hrel ▸ mul_nonneg (sub_pos.mpr hl_lt_c).le hl_above
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod hD_pos)
  have hx_lt_c : x 0 < c 0 := hx_le_l.trans_lt hl_lt_c
  have hl'_mem_u'x : l' ∈ segment ℝ u' x := by
    have hor0 : orient2 u' x l' = 0 := by
      have hrel : orient2 u' x l' = -orient2 u' l' x := by simp only [orient2_eq]; ring
      rw [hrel, hx_on_u'l', neg_zero]
    exact mem_segment_of_orient2_zero hu'_lt_l'.le hl'_lt_x.le (hu'_lt_l'.trans hl'_lt_x) hor0
  have hl_mem_xc : l ∈ segment ℝ x c := by
    have hor0 : orient2 x c l = 0 := by
      have hrel : orient2 x c l = -orient2 l c x := by simp only [orient2_eq]; ring
      rw [hrel, hx_on_lc, neg_zero]
    exact mem_segment_of_orient2_zero hx_le_l hl_lt_c.le hx_lt_c hor0
  -- Step 1: `T1 := st.T.moveLeaf st.vl x` (`+0` seg, `+0` fork).
  let T1 := st.T.moveLeaf st.vl x
  have hmv1 := GeometricTree.moveLeaf_spec st.hnc st.hadj st.hdeg
    (fun u hu ↦ hl'_eq.symm ▸ st.hleft u hu) (hl'_eq.symm ▸ hl'_mem_u'x) (hl'_eq.symm ▸ hl'_lt_x)
  have hmv1_M := GeometricTree.moveLeaf_segPart st.hnc st.hM st.hadj st.hdeg
    (fun u hu ↦ hl'_eq.symm ▸ st.hleft u hu) (hl'_eq.symm ▸ hl'_mem_u'x) (hl'_eq.symm ▸ hl'_lt_x)
  have hBF1 := moveLeaf_preserve_BF st.hnc st.hadj st.hdeg
    (fun u hu ↦ hl'_eq.symm ▸ st.hleft u hu) (hl'_eq.symm ▸ hl'_mem_u'x) (hl'_eq.symm ▸ hl'_lt_x)
    st.hlast_no_F st.hF_no_vert st.hB_struct
    (fun p hp ↦ hl'_eq.symm ▸ st.hB_xrange p hp) st.hB_disj st.hB_leafK st.hB_noK st.hB_noncol
    st.hF_only_B
  have hleft1 : ∀ u, u ≠ st.vl → (T1.pos u) 0 < (T1.pos st.vl) 0 := fun u hu ↦ by
    rw [GeometricTree.moveLeaf_pos_self]; exact (hmv1.2.2 u hu).trans (hl'_eq.symm ▸ hl'_lt_x)
  -- Step 2: attach `x—c` at `st.vl` → `T2` (`s + 1` segs, `+0` fork).
  have hinter12 : segment ℝ (T1.pos st.vl) c ∩ T1.pointSet = {T1.pos st.vl} :=
    seg_right_inter_tree hleft1 (by simpa [T1] using hx_lt_c)
  have hsp2 := attachNewSegAtVertex_spec hmv1.1 hmv1_M.1
    (fun h ↦ hx_lt_c.ne (by simpa [T1] using congrArg (· 0) h)) hinter12
  let T2 := T1.addLeaf st.vl c
  let M2 := attachNewSegPart st.M st.vl
  have htf2 : totalForkMultiplicity T2 M2 = totalForkMultiplicity st.T st.M :=
    (hsp2.2.2.2.2 (rightmost_not_in_openSegment hmv1_M.1 hleft1)).trans hmv1_M.2
  have hxc_no_F : ∀ q ∈ F, q ∉ segment ℝ (T1.pos st.vl) c := by
    intro q hq hqz
    simp only [GeometricTree.moveLeaf_pos_self, T1] at hqz
    have hq_xc : orient2 x c q = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hqz
    have hq_lc : orient2 l c q = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_c.ne (congrArg (· 0) h))
        (fun h ↦ hx_lt_c.ne (congrArg (· 0) h)) hx_on_lc (orient2_self_right _ _)).mp hq_xc
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨m, by omega⟩))
      (hKP (hpts_K c_hi)) (hFP hq) (fun h ↦ hl_lt_c.ne (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m, by omega⟩) (h ▸ hq))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K c_hi) (h ▸ hq)) hq_lc
  have hBF2 := addLeaf_preserve_BF hxc_no_F hBF1.1 hBF1.2.1 hBF1.2.2.2.1 hBF1.2.2.2.2.1
    hBF1.2.2.2.2.2.1 hBF1.2.2.2.2.2.2.1 hBF1.2.2.2.2.2.2.2
    (fun p hp hEq ↦ (hBF1.2.2.1 p hp).2.ne
      (by simpa [T1] using congrArg (· 0) (congrArg T1.pos hEq)))
    (fun p hp hEq ↦ ((hBF1.2.2.1 p hp).1.ne
      (by simpa [T1] using congrArg (· 0) (congrArg T1.pos hEq))).elim)
  let B2 := st.B.image (Prod.map Fin.castSucc Fin.castSucc)
  have hT2_pts : T2.pointSet = T1.pointSet ∪ segment ℝ x c := by
    simpa [T2, T1] using hsp2.2.2.1
  have hT1_le_x : ∀ z ∈ T1.pointSet, z 0 ≤ x 0 := fun z hz ↦
    tree_pointSet_x_le (fun u ↦ by
      by_cases hu : u = st.vl
      · simp [T1, hu]
      · exact (hleft1 u hu).le.trans (by simp [T1])) hz
  have hT2_disj_below : ∀ a b : EuclideanSpace ℝ (Fin 2),
      x 0 < a 0 → x 0 < b 0 → orient2 l c a < 0 → orient2 l c b < 0 →
      segment ℝ a b ∩ T2.pointSet = ∅ := by
    intro a b ha hb hoa hob
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_ab, hz_T2⟩
    rw [hT2_pts] at hz_T2
    rcases hz_T2 with h1 | h2
    · linarith [hT1_le_x z h1, seg_x_gt_of_endpoints ha hb hz_ab]
    · have hz_lc : orient2 l c z = 0 := by
        have hxc : orient2 x c z = 0 :=
          orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) h2
        exact (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_c.ne (congrArg (· 0) h))
          (fun h ↦ hx_lt_c.ne (congrArg (· 0) h)) hx_on_lc (orient2_self_right _ _)).mp hxc
      rcases hz_ab with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
      have hlin : orient2 l c (s₁ • a + t₁ • b) = s₁ * orient2 l c a + t₁ * orient2 l c b := by
        simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination ((c 0 - l 0) * l 1 - (c 1 - l 1) * l 0) * hst₁
      rw [hlin] at hz_lc
      rcases eq_or_lt_of_le hs₁ with rfl | hs_pos
      · have ht1 : t₁ = 1 := by linarith
        subst ht1; linarith
      · linarith [mul_neg_of_pos_of_neg hs_pos hoa, mul_nonpos_of_nonneg_of_nonpos ht₁ hob.le]
  -- Extract the 3 remaining points `j₁ < j₂ < j₃` in `{m+1, m+2, m+3, m+4} \ {c_hi}`!
  obtain ⟨j₁, j₂, j₃, hj1_ge, hj12, hj23, hj3_le, hj1_ne, hj2_ne, hj3_ne, hall4, hj3_eq⟩ :=
    four_sdiff_one_ordered hm5 hc_range
  set q := pts j₁
  set p := pts j₂
  set w := pts j₃
  have hl_lt_q : l 0 < q 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hq_lt_p : q 0 < p 0 := hpts_mono hj12
  have hp_lt_w : p 0 < w 0 := hpts_mono hj23
  have hx_lt_q : x 0 < q 0 := hx_le_l.trans_lt hl_lt_q
  have hx_lt_p : x 0 < p 0 := hx_lt_q.trans hq_lt_p
  have hx_lt_w : x 0 < w 0 := hx_lt_p.trans hp_lt_w
  have hq_bel : orient2 l c q < 0 := hc_max j₁ (by omega) (by omega) hj1_ne
  have hp_bel : orient2 l c p < 0 := hc_max j₂ (by omega) (by omega) hj2_ne
  have hw_bel : orient2 l c w < 0 := hc_max j₃ (by omega) (by omega) hj3_ne
  -- Step 3: Shoot leftward ray `p → q` on `T2` and attach `f—p` via `attachSegAtPoint_full`!
  have hbar2 : segment ℝ (mkPt x₀ (-M_Y)) (mkPt x₀ M_Y) ⊆ T2.pointSet :=
    st.hbar.trans (hmv1.2.1.trans (hT2_pts ▸ Set.subset_union_left))
  have hint_pq := hMY_int j₁ j₂ (by omega) hj12
  rw [lineInterceptAt_eq] at hint_pq
  obtain ⟨f, hf_T2, hq_open, hinter_fp, hf_lt_q, hor_pqf⟩ :=
    exists_firstHit_leftRay hbar2 (hx₀_lt_l.trans hl_lt_q) hq_lt_p
      (hT2_disj_below p q hx_lt_p hx_lt_q hp_bel hq_bel) hint_pq.1 hint_pq.2
  have hfp_ne : f ≠ p := fun h ↦ (hf_lt_q.trans hq_lt_p).ne (congrArg (· 0) h)
  obtain ⟨e3, T3, M3, vp, vf, ι3, hnc3, hM3, hpts3, htf3, hvp_pos, hvf_pos, hadj_fp, hdeg_vp,
    hι3_inj, hι3_pos, hvert3, hleaf3, hnl3, hnbr3⟩ :=
    attachSegAtPoint_full hsp2.1 hsp2.2.1 hf_T2 hfp_ne hinter_fp
  have hfp_no_F : ∀ z ∈ F, z ∉ segment ℝ f p := by
    intro z hz hzf
    have hz_fp : orient2 f p z = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzf
    have hz_pq : orient2 p q z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hq_lt_p.ne' (congrArg (· 0) h))
        hfp_ne hor_pqf (orient2_self_outer _ _)).mp hz_fp
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K j₂)) (hKP (hpts_K j₁)) (hFP hz)
      (fun h ↦ hq_lt_p.ne' (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K j₂) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K j₁) (h ▸ hz)) hz_pq
  have hray3_no_B : ∀ pb ∈ B2, T2.pos pb.2 ≠ f ∧
      (T2.pos pb.1 = f → orient2 (T2.pos pb.1) (T2.pos pb.2) p ≠ 0) := by
    intro pb hpb
    have hpb_K : T2.pos pb.2 ∈ K := hBF2.2.2.2.1 pb hpb
    have hpb_lt : (T2.pos pb.2) 0 < l 0 := by
      rcases Finset.mem_image.mp hpb with ⟨pb0, hpb0, rfl⟩
      simp only [Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, T2]
      exact (hBF1.2.2.1 pb0 hpb0).2.trans_le hx_le_l
    have hne_pq_pb : orient2 p q (T2.pos pb.2) ≠ 0 :=
      orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K j₂)) (hKP (hpts_K j₁)) (hKP hpb_K)
        (fun h ↦ hq_lt_p.ne' (congrArg (· 0) h))
        (fun h ↦ (hpb_lt.trans (hl_lt_q.trans hq_lt_p)).ne' (congrArg (· 0) h))
        (fun h ↦ (hpb_lt.trans hl_lt_q).ne' (congrArg (· 0) h))
    refine ⟨fun hEq ↦ hne_pq_pb (hEq ▸ hor_pqf), fun hEq hor0 ↦ hne_pq_pb ?_⟩
    rw [hEq] at hor0
    have hor0' : orient2 f p (T2.pos pb.2) = 0 := by
      have : orient2 f p (T2.pos pb.2) = -orient2 f (T2.pos pb.2) p := by
        simp only [orient2_eq]; ring
      linarith
    exact (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hq_lt_p.ne' (congrArg (· 0) h))
      hfp_ne hor_pqf (orient2_self_outer _ _)).mp hor0'
  have hBF3 := attachFull_preserve_BF hpts3 hι3_inj hι3_pos hvert3 hleaf3 hnl3 hnbr3 hfp_no_F
    hBF2.1 hBF2.2.1 hBF2.2.2.1 hBF2.2.2.2.1 hBF2.2.2.2.2.1 hBF2.2.2.2.2.2.1 hBF2.2.2.2.2.2.2
    hray3_no_B
  let B3 := B2.image (Prod.map ι3 ι3)
  -- Step 4: attach `p—w` at `vp` → `T4` (`s + 3` segs, `+0` fork)!
  have hinter34 : segment ℝ (T3.pos vp) w ∩ T3.pointSet = {T3.pos vp} := by
    rw [hvp_pos]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz_pw, hz_T3⟩
      rw [hpts3] at hz_T3
      rcases hz_T3 with h_T2 | h_fp
      · exfalso
        have h_emp := hT2_disj_below p w hx_lt_p hx_lt_w hp_bel hw_bel
        exact Set.notMem_empty z (h_emp ▸ ⟨hz_pw, h_T2⟩)
      · have h1 : p 0 ≤ z 0 := (x_bounds_of_mem_segment hp_lt_w.le hz_pw).1
        have h2 : z 0 ≤ p 0 := (x_bounds_of_mem_segment (hf_lt_q.trans hq_lt_p).le h_fp).2
        by_contra hne
        by_cases hzw : z = w
        · linarith [congrArg (· 0) hzw]
        · have hop : z ∈ openSegment ℝ p w := by
            rw [openSegment_eq_segment_sdiff (fun h ↦ hp_lt_w.ne (congrArg (· 0) h))]
            exact ⟨hz_pw, by simp [hne, hzw]⟩
          linarith [(x_lt_of_mem_openSegment hp_lt_w hop).1]
    · rintro rfl; exact ⟨left_mem_segment ℝ _ _, hvp_pos ▸ T3.pos_mem_pointSet vp⟩
  have hsp4 := attachNewSegAtVertex_spec hnc3 hM3
    (fun h ↦ hp_lt_w.ne (hvp_pos ▸ congrArg (· 0) h)) hinter34
  let T4 := T3.addLeaf vp w
  let M4 := attachNewSegPart M3 vp
  have htf4 : totalForkMultiplicity T4 M4 = totalForkMultiplicity T3 M3 :=
    hsp4.2.2.2.2 (newLeaf_not_in_openSegment hnc3 hM3 hadj_fp hdeg_vp)
  have hpw_no_F : ∀ z ∈ F, z ∉ segment ℝ (T3.pos vp) w := by
    intro z hz hzw
    rw [hvp_pos] at hzw
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K j₂)) (hKP (hpts_K j₃)) (hFP hz)
      (fun h ↦ hp_lt_w.ne (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K j₂) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K j₃) (h ▸ hz))
      (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzw)
  have hB3_xlt : ∀ pb ∈ B3, (T3.pos pb.1) 0 < l 0 ∧ (T3.pos pb.2) 0 < l 0 := by
    intro pb hpb
    rcases Finset.mem_image.mp hpb with ⟨pb2, hpb2, rfl⟩
    rcases Finset.mem_image.mp hpb2 with ⟨pb0, hpb0, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, hι3_pos, GeometricTree.addLeaf_pos_castSucc]
    exact ⟨(hBF1.2.2.1 pb0 hpb0).1.trans_le hx_le_l, (hBF1.2.2.1 pb0 hpb0).2.trans_le hx_le_l⟩
  have hBF4 := addLeaf_preserve_BF hpw_no_F hBF3.1 hBF3.2.1 hBF3.2.2.1 hBF3.2.2.2.1
    hBF3.2.2.2.2.1 hBF3.2.2.2.2.2.1 hBF3.2.2.2.2.2.2
    (fun pb hpb hEq ↦ by
      have h1 := (hB3_xlt pb hpb).2
      have h2 := congrArg (· 0) (congrArg T3.pos hEq); rw [hvp_pos] at h2; linarith)
    (fun pb hpb hEq ↦ by
      exfalso
      have h1 := (hB3_xlt pb hpb).1
      have h2 := congrArg (· 0) (congrArg T3.pos hEq); rw [hvp_pos] at h2; linarith)
  let B4 := B3.image (Prod.map Fin.castSucc Fin.castSucc)
  have hT4_pts : T4.pointSet = T2.pointSet ∪ segment ℝ f p ∪ segment ℝ p w := by
    rw [hsp4.2.2.1, hpts3, hvp_pos]
  -- Common coverage & barrier facts for `T4`:
  have hcov4 : ∀ i : Fin k, i.1 < m + 5 → pts i ∈ T4.pointSet := by
    intro i hi
    by_cases him : i.1 < m
    · exact hT4_pts ▸ Or.inl (Or.inl (hT2_pts ▸ Or.inl (hmv1.2.1 (st.hcov i him))))
    · by_cases hi_eq : i.1 = m
      · have : i = ⟨m, by omega⟩ := Fin.ext hi_eq; rw [this]
        exact hT4_pts ▸ Or.inl (Or.inl (hT2_pts ▸ Or.inr hl_mem_xc))
      · rcases hall4 i (by omega) (by omega) with rfl | rfl | rfl | rfl
        · exact hT4_pts ▸ Or.inl (Or.inl (hT2_pts ▸ Or.inr (right_mem_segment ℝ x c)))
        · exact hT4_pts ▸ Or.inl (Or.inr (openSegment_subset_segment ℝ _ _ hq_open))
        · exact hT4_pts ▸ Or.inl (Or.inr (right_mem_segment ℝ f p))
        · exact hT4_pts ▸ Or.inr (right_mem_segment ℝ p w)
  have hbar4 : segment ℝ (mkPt x₀ (-M_Y)) (mkPt x₀ M_Y) ⊆ T4.pointSet :=
    hbar2.trans (hT4_pts ▸ Set.subset_union_left.trans Set.subset_union_left)
  have hB4_xrange : ∀ pb ∈ B4, (T4.pos pb.1) 0 < r 0 ∧ (T4.pos pb.2) 0 < r 0 := by
    intro pb hpb
    rcases Finset.mem_image.mp hpb with ⟨pb3, hpb3, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, T4]
    have hl_lt_r : l 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
    exact ⟨(hB3_xlt pb3 hpb3).1.trans hl_lt_r, (hB3_xlt pb3 hpb3).2.trans hl_lt_r⟩
  -- Now branch on `c_hi.1 < m + 4` (`w = r`, rightmost leaf is `Fin.last (e3 + 1)`) vs
  -- `c_hi.1 = m + 4` (`c = r`, rightmost leaf is `(ι3 (Fin.last (st.e + 1))).castSucc`)!
  by_cases hc_lt : c_hi.1 < m + 4
  · have hw_r : w = r := congrArg pts (hj3_eq hc_lt)
    have hc_lt_r : c 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr hc_lt)
    have hp_lt_r : p 0 < r 0 := hw_r ▸ hp_lt_w
    have hf_lt_r : f 0 < r 0 := (hf_lt_q.trans hq_lt_p).trans hp_lt_r
    have hl_lt_r : l 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
    have hT3_lt_r : ∀ u : Fin (e3 + 1), (T3.pos u) 0 < r 0 := by
      intro u
      rcases hvert3 u with h1 | h2 | ⟨i2, hi2⟩
      · rw [h1]; exact hp_lt_r
      · rw [h2]; exact hf_lt_r
      · rw [hi2]
        refine Fin.lastCases (by simpa [T2] using hc_lt_r) (fun i1 ↦ ?_) i2
        simp only [GeometricTree.addLeaf_pos_castSucc]
        exact (hT1_le_x _ (T1.pos_mem_pointSet i1)).trans_lt (hx_le_l.trans_lt hl_lt_r)
    exact ⟨{
      e := e3 + 1
      s := st.s + 3
      T := T4
      M := M4
      hnc := hsp4.1
      hM := hsp4.2.1
      hs := by rw [hdiv_step]; have := st.hs; omega
      ht := by rw [hdiv_step, htf4]; linarith [htf3, htf2, st.ht]
      hcov := hcov4
      hbar := hbar4
      vl := Fin.last (e3 + 1)
      vl' := vp.castSucc
      hvl_pos := by simp only [GeometricTree.addLeaf_pos_last, T4, hw_r, r]; congr 1
      hadj := (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      hdeg := fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff T3 vp w u).mp hu
      hleft := fun u hu ↦ Fin.lastCases (fun h ↦ (h rfl).elim)
        (fun i _ ↦ by simpa [T4] using hT3_lt_r i) u hu
      hlast_no_F := fun z hz ↦ by
        simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, hvp_pos,
          hw_r, T4]
        exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K j₂))
          (hKP (hpts_K ⟨m + 4, by omega⟩)) (hFP hz) (fun h ↦ hp_lt_r.ne (congrArg (· 0) h))
          (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K j₂) (show p ∈ F from h ▸ hz))
          (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m + 4, by omega⟩) (show r ∈ F from h ▸ hz))
      hF_no_vert := hBF4.1
      B := B4
      hB_struct := hBF4.2.1
      hB_xrange := hB4_xrange
      hB_disj := hBF4.2.2.1
      hB_leafK := hBF4.2.2.2.1
      hB_noK := hBF4.2.2.2.2.1
      hB_noncol := hBF4.2.2.2.2.2.1
      hF_only_B := hBF4.2.2.2.2.2.2 }⟩
  · have hc_eq : c_hi = ⟨m + 4, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hcr : c = r := congrArg pts hc_eq
    have hw_lt_r : w 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
    have hp_lt_r : p 0 < r 0 := hp_lt_w.trans hw_lt_r
    have hf_lt_r : f 0 < r 0 := (hf_lt_q.trans hq_lt_p).trans hp_lt_r
    have hl_lt_r : l 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
    let vc2 : Fin (st.e + 2) := Fin.last (st.e + 1)
    have hvc2_ne_f : T2.pos vc2 ≠ f := fun hEq ↦
      hf_lt_r.ne (by simpa [T2, vc2, hcr] using congrArg (· 0) hEq.symm)
    obtain ⟨w3', hw3'_adj, hw3'_uniq, hw3'_seg, hw3'_ne⟩ :=
      hleaf3 vc2 st.vl.castSucc hvc2_ne_f
        ((GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        (fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff T1 st.vl c u).mp hu)
    have hvp_ne_vc3 : vp ≠ ι3 vc2 := fun hEq ↦
      hp_lt_r.ne (by
        have := congrArg (· 0) (congrArg T3.pos hEq)
        rwa [hvp_pos, hι3_pos, show T2.pos vc2 = r by simp [T2, vc2, hcr]] at this)
    have hdeg4 : ∀ u : Fin (e3 + 2), T4.graph.Adj u (ι3 vc2).castSucc → u = w3'.castSucc := by
      intro u hu
      rw [GeometricTree.addLeaf_adj_iff] at hu
      rcases hu with ⟨a, b, rfl, hb, hab⟩ | ⟨_, hbad⟩ | ⟨_, hbad⟩
      · have hbe : b = ι3 vc2 := Fin.castSucc_injective _ hb.symm
        subst hbe; exact congrArg Fin.castSucc (hw3'_uniq a hab)
      · exact ((Fin.castSucc_lt_last _).ne hbad).elim
      · exact (hvp_ne_vc3 (Fin.castSucc_injective _ hbad).symm).elim
    have hleft4 : ∀ u : Fin (e3 + 2), u ≠ (ι3 vc2).castSucc → (T4.pos u) 0 < r 0 := by
      intro u hu
      refine Fin.lastCases (fun _ ↦ by simpa [T4] using hw_lt_r) (fun i hi ↦ ?_) u hu
      simp only [GeometricTree.addLeaf_pos_castSucc, T4]
      rcases hvert3 i with h1 | h2 | ⟨i2, hi2⟩
      · rw [h1]; exact hp_lt_r
      · rw [h2]; exact hf_lt_r
      · rw [hi2]
        refine Fin.lastCases (fun hi2' ↦ ?_) (fun i1 _ ↦ ?_) i2 hi2
        · exfalso
          have hnc3_raw := (GeometricTree.isNoncrossing_iff T3).mp hnc3
          have : i = ι3 vc2 := hnc3_raw.2.1 (hi2'.trans (hι3_pos vc2).symm)
          exact hi (congrArg Fin.castSucc this)
        · simp only [GeometricTree.addLeaf_pos_castSucc]
          exact (hT1_le_x _ (T1.pos_mem_pointSet i1)).trans_lt (hx_le_l.trans_lt hl_lt_r)
    have hlast4_no_F : ∀ z ∈ F, orient2 (T4.pos w3'.castSucc) (T4.pos (ι3 vc2).castSucc) z ≠ 0 := by
      intro z hz hor0
      simp only [GeometricTree.addLeaf_pos_castSucc, hι3_pos, T4] at hor0
      simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last,
        GeometricTree.moveLeaf_pos_self, vc2, hcr] at hw3'_seg hw3'_ne hor0
      have hor_xr : orient2 x r z = 0 := by
        have h1 : orient2 r z (T3.pos w3') = 0 := by
          have : orient2 r z (T3.pos w3') = orient2 (T3.pos w3') r z := by
            simp only [orient2_eq]; ring
          linarith
        have h2 : orient2 r z x = 0 := by
          by_contra hne
          exact ((orient2_ne_zero_of_mem_segment_ne_left
            (segment_symm ℝ x r ▸ hw3'_seg) hw3'_ne).mpr hne) h1
        have : orient2 x r z = orient2 r z x := by simp only [orient2_eq]; ring
        linarith
      have hx_lt_r : x 0 < r 0 := hcr ▸ hx_lt_c
      have hor_lr : orient2 l r z = 0 :=
        (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_r.ne (congrArg (· 0) h))
          (fun h ↦ hx_lt_r.ne (congrArg (· 0) h)) (hcr ▸ hx_on_lc)
          (orient2_self_right _ _)).mp hor_xr
      exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨m, by omega⟩))
        (hKP (hpts_K ⟨m + 4, by omega⟩)) (hFP hz) (fun h ↦ hl_lt_r.ne (congrArg (· 0) h))
        (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m, by omega⟩) (h ▸ hz))
        (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m + 4, by omega⟩) (h ▸ hz)) hor_lr
    exact ⟨{
      e := e3 + 1
      s := st.s + 3
      T := T4
      M := M4
      hnc := hsp4.1
      hM := hsp4.2.1
      hs := by rw [hdiv_step]; have := st.hs; omega
      ht := by rw [hdiv_step, htf4]; linarith [htf3, htf2, st.ht]
      hcov := hcov4
      hbar := hbar4
      vl := (ι3 vc2).castSucc
      vl' := w3'.castSucc
      hvl_pos := by simp only [GeometricTree.addLeaf_pos_castSucc, hι3_pos,
        GeometricTree.addLeaf_pos_last, T4, vc2, hcr, r]; congr 1
      hadj := (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inl ⟨w3', ι3 vc2, rfl, rfl, hw3'_adj⟩)
      hdeg := hdeg4
      hleft := hleft4
      hlast_no_F := hlast4_no_F
      hF_no_vert := hBF4.1
      B := B4
      hB_struct := hBF4.2.1
      hB_xrange := hB4_xrange
      hB_disj := hBF4.2.2.1
      hB_leafK := hBF4.2.2.2.1
      hB_noK := hBF4.2.2.2.2.1
      hB_noncol := hBF4.2.2.2.2.2.1
      hF_only_B := hBF4.2.2.2.2.2.2 }⟩

/-- **Case A1** of the 5-point scan step (`main.tex:526`): all four points `S₄` lie strictly below
`ℓ(l', l)`, and `c ∈ {pts (m+1), pts (m+2), pts (m+3)}` lies strictly above `ℓ(l, r)` and
minimizes `slope · r` among `{pts (m+1), pts (m+2), pts (m+3)}`. Setting `x = ℓ(l', l) ∩ ℓ(c, r)`,
we attach `l'—x`, `x—r`, and shoot the remaining pair `p → q` leftward, using `+3` segments,
`+≤1` fork multiplicity, and ZERO new `F` intersections. -/
theorem scanStep_caseA1 {k : ℕ} {hk2 : 2 ≤ k}
    {P K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P)
    (hKP : K ⊆ P) (hFP : F ⊆ P) (hKF : Disjoint K F)
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} (hpts_K : ∀ i, pts i ∈ K)
    (hpts_mono : StrictMono (fun i ↦ (pts i) 0))
    {M_Y : ℝ} (hMY_int : ∀ i j : Fin k, 0 < i.1 → i < j →
      -M_Y < lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) ∧
      lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) < M_Y)
    {m : ℕ} {hm2 : 2 ≤ m} (hm5 : m + 5 ≤ k)
    (st : RainbowScanState hk2 K F pts M_Y m hm2 (by omega))
    (hS4_bel : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 4 →
      orient2 (pts ⟨m - 1, by omega⟩) (pts ⟨m, by omega⟩) (pts j) < 0)
    {c_idx : Fin k} (hc_range : m + 1 ≤ c_idx.1 ∧ c_idx.1 ≤ m + 3)
    (hc_above_lr : 0 < orient2 (pts ⟨m, by omega⟩) (pts ⟨m + 4, by omega⟩) (pts c_idx))
    (hc_min_slope : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 3 → j ≠ c_idx →
      orient2 (pts c_idx) (pts ⟨m + 4, by omega⟩) (pts j) < 0) :
    Nonempty (RainbowScanState hk2 K F pts M_Y (m + 5) (by omega) hm5) := by
  classical
  set l' := pts ⟨m - 1, by omega⟩
  set l := pts ⟨m, by omega⟩
  set r := pts ⟨m + 4, by omega⟩
  set c := pts c_idx
  set x₀ := (pts ⟨0, by omega⟩) 0
  have hl'_eq : st.T.pos st.vl = l' := st.hvl_pos
  have hl'_lt_l : l' 0 < l 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_c : l 0 < c 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hc_lt_r : c 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_r : l 0 < r 0 := hl_lt_c.trans hc_lt_r
  have hx₀_lt_l : x₀ < l 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hdiv_step : ((m + 5) - 2) / 5 = (m - 2) / 5 + 1 := by omega
  -- `slope c r < slope l c < slope l' l` ⇒ `D = cross2 (l - l') (r - c) < 0`.
  have hsl_cr_lc : slope c r < slope l c := by
    have hor : orient2 l c r < 0 := by
      have : orient2 l c r = -orient2 l r c := by simp only [orient2_eq]; ring
      linarith
    exact (orient2_neg_iff_slope_lt hl_lt_c hc_lt_r).mp hor
  have hsl_lc_l'l : slope l c < slope l' l :=
    (orient2_neg_iff_slope_lt hl'_lt_l hl_lt_c).mp (hS4_bel c_idx (by omega) (by omega))
  have hsl_lt : slope c r < slope l' l := hsl_cr_lc.trans hsl_lc_l'l
  set x := lineInter l' l c r
  have hD_neg : cross2 (l - l') (r - c) < 0 := by
    rw [cross2_sub_eq_mul_slope_sub hl'_lt_l.ne hc_lt_r.ne]
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hl'_lt_l) (sub_pos.mpr hc_lt_r))
      (sub_neg.mpr hsl_lt)
  have hx_on_l'l : orient2 l' l x = 0 := orient2_lineInter_left _ _ _ _
  have hx_on_cr : orient2 c r x = 0 := orient2_lineInter_right hD_neg.ne
  -- Locate `l 0 < x 0 < c 0`:
  have hl_lt_x : l 0 < x 0 := by
    have hrel : (l 0 - l' 0) * orient2 c r l = (x 0 - l 0) * cross2 (l - l') (r - c) := by
      rw [orient2_eq] at hx_on_l'l hx_on_cr
      simp only [orient2_eq, cross2_eq, PiLp.sub_apply]
      linear_combination -(r 0 - c 0) * hx_on_l'l + (l 0 - l' 0) * hx_on_cr
    have hor_crl : orient2 c r l < 0 := by
      have : orient2 c r l = -orient2 l r c := by simp only [orient2_eq]; ring
      linarith
    have hprod : (x 0 - l 0) * cross2 (l - l') (r - c) < 0 :=
      hrel ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hl'_lt_l) hor_crl
    exact sub_pos.mp (pos_of_mul_neg_left hprod hD_neg.le)
  have hx_lt_c : x 0 < c 0 := by
    have hrel : (r 0 - c 0) * orient2 l' l c = (c 0 - x 0) * cross2 (l - l') (r - c) := by
      rw [orient2_eq] at hx_on_l'l hx_on_cr
      simp only [orient2_eq, cross2_eq, PiLp.sub_apply]
      linear_combination (r 0 - c 0) * hx_on_l'l - (l 0 - l' 0) * hx_on_cr
    have hprod : (c 0 - x 0) * cross2 (l - l') (r - c) < 0 :=
      hrel ▸ mul_neg_of_pos_of_neg (sub_pos.mpr hc_lt_r) (hS4_bel c_idx (by omega) (by omega))
    exact sub_pos.mp (pos_of_mul_neg_left hprod hD_neg.le)
  have hl'_lt_x : l' 0 < x 0 := hl'_lt_l.trans hl_lt_x
  have hx_lt_r : x 0 < r 0 := hx_lt_c.trans hc_lt_r
  have hl_mem_l'x : l ∈ segment ℝ l' x := by
    have hor0 : orient2 l' x l = 0 := by
      have hrel : orient2 l' x l = -orient2 l' l x := by simp only [orient2_eq]; ring
      rw [hrel, hx_on_l'l, neg_zero]
    exact mem_segment_of_orient2_zero hl'_lt_l.le hl_lt_x.le hl'_lt_x hor0
  have hc_mem_xr : c ∈ segment ℝ x r := by
    have hor0 : orient2 x r c = 0 := by
      have hrel : orient2 x r c = -orient2 c r x := by simp only [orient2_eq]; ring
      rw [hrel, hx_on_cr, neg_zero]
    exact mem_segment_of_orient2_zero hx_lt_c.le hc_lt_r.le hx_lt_r hor0
  -- Step 1: attach `l'—x` at `st.vl` → `T1` (`s + 1` segs, `+0` fork).
  have hleft0 : ∀ u, u ≠ st.vl → (st.T.pos u) 0 < (st.T.pos st.vl) 0 := fun u hu ↦
    hl'_eq.symm ▸ st.hleft u hu
  have hinter01 : segment ℝ (st.T.pos st.vl) x ∩ st.T.pointSet = {st.T.pos st.vl} :=
    seg_right_inter_tree hleft0 (hl'_eq.symm ▸ hl'_lt_x)
  have hsp1 := attachNewSegAtVertex_spec st.hnc st.hM
    (fun h ↦ hl'_lt_x.ne (hl'_eq ▸ congrArg (· 0) h)) hinter01
  let T1 := st.T.addLeaf st.vl x
  let M1 := attachNewSegPart st.M st.vl
  have htf1 : totalForkMultiplicity T1 M1 = totalForkMultiplicity st.T st.M :=
    hsp1.2.2.2.2 (rightmost_not_in_openSegment st.hM hleft0)
  have hl'x_no_F : ∀ q ∈ F, q ∉ segment ℝ (st.T.pos st.vl) x := by
    intro q hq hqz
    rw [hl'_eq] at hqz
    have hq_l'x : orient2 l' x q = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hqz
    have hq_l'l : orient2 l' l q = 0 :=
      (orient2_eq_zero_iff_of_collinear (fun h ↦ hl'_lt_l.ne (congrArg (· 0) h))
        (fun h ↦ hl'_lt_x.ne (congrArg (· 0) h)) hx_on_l'l).mp hq_l'x
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨m - 1, by omega⟩))
      (hKP (hpts_K ⟨m, by omega⟩)) (hFP hq) (fun h ↦ hl'_lt_l.ne (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m - 1, by omega⟩) (h ▸ hq))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m, by omega⟩) (h ▸ hq)) hq_l'l
  have hBF1 := addLeaf_preserve_BF hl'x_no_F st.hF_no_vert st.hB_struct st.hB_disj st.hB_leafK
    st.hB_noK st.hB_noncol st.hF_only_B
    (fun p hp hEq ↦ (st.hB_xrange p hp).2.ne (by rw [hEq]; exact congrArg (· 0) hl'_eq))
    (fun p hp hEq ↦ ((st.hB_xrange p hp).1.ne (by rw [hEq]; exact congrArg (· 0) hl'_eq)).elim)
  let B1 := st.B.image (Prod.map Fin.castSucc Fin.castSucc)
  let vx1 : Fin (st.e + 2) := Fin.last (st.e + 1)
  have hleft1 : ∀ u, u ≠ vx1 → (T1.pos u) 0 < (T1.pos vx1) 0 := fun u hu ↦
    Fin.lastCases (fun h ↦ (h rfl).elim) (fun i _ ↦ by
      simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, T1, vx1]
      by_cases hi : i = st.vl
      · rw [hi, hl'_eq]; exact hl'_lt_x
      · exact (st.hleft i hi).trans hl'_lt_x) u hu
  -- Step 2: attach `x—r` at `vx1` → `T2` (`s + 2` segs, `+0` fork).
  have hinter12 : segment ℝ (T1.pos vx1) r ∩ T1.pointSet = {T1.pos vx1} :=
    seg_right_inter_tree hleft1 (by simpa [T1, vx1] using hx_lt_r)
  have hsp2 := attachNewSegAtVertex_spec hsp1.1 hsp1.2.1
    (fun h ↦ hx_lt_r.ne (by simpa [T1, vx1] using congrArg (· 0) h)) hinter12
  let T2 := T1.addLeaf vx1 r
  let M2 := attachNewSegPart M1 vx1
  have htf2 : totalForkMultiplicity T2 M2 = totalForkMultiplicity st.T st.M :=
    (hsp2.2.2.2.2 (rightmost_not_in_openSegment hsp1.2.1 hleft1)).trans htf1
  have hxr_no_F : ∀ q ∈ F, q ∉ segment ℝ (T1.pos vx1) r := by
    intro q hq hqz
    simp only [GeometricTree.addLeaf_pos_last, T1, vx1] at hqz
    have hq_xr : orient2 x r q = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hqz
    have hq_cr : orient2 c r q = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
        (fun h ↦ hx_lt_r.ne (congrArg (· 0) h)) hx_on_cr (orient2_self_right _ _)).mp hq_xr
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K c_idx))
      (hKP (hpts_K ⟨m + 4, by omega⟩)) (hFP hq) (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K c_idx) (h ▸ hq))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m + 4, by omega⟩) (h ▸ hq)) hq_cr
  have hBF2 := addLeaf_preserve_BF hxr_no_F hBF1.1 hBF1.2.1 hBF1.2.2.1 hBF1.2.2.2.1
    hBF1.2.2.2.2.1 hBF1.2.2.2.2.2.1 hBF1.2.2.2.2.2.2
    (fun pb hpb hEq ↦ by
      rcases Finset.mem_image.mp hpb with ⟨p0, _, rfl⟩
      exact (Fin.castSucc_lt_last p0.2).ne hEq)
    (fun pb hpb hEq ↦ by
      rcases Finset.mem_image.mp hpb with ⟨p0, _, rfl⟩
      exact ((Fin.castSucc_lt_last p0.1).ne hEq).elim)
  let B2 := B1.image (Prod.map Fin.castSucc Fin.castSucc)
  have hT2_pts : T2.pointSet = st.T.pointSet ∪ segment ℝ l' x ∪ segment ℝ x r := by
    rw [hsp2.2.2.1, hsp1.2.2.1, hl'_eq]; simp [vx1]
  -- Extract the 2 remaining points `j₁ < j₂` in `{m+1, m+2, m+3} \ {c_idx}`!
  obtain ⟨j₁, j₂, j₃, hj1_ge, hj12, hj23, hj3_le, hj1_ne, hj2_ne, _, hall4, hj3_eq⟩ :=
    four_sdiff_one_ordered hm5 ⟨hc_range.1, by omega⟩
  have hj2_le3 : j₂.1 ≤ m + 3 := by
    have := hj3_eq (by omega)
    have h3val : j₃.1 = m + 4 := congrArg Fin.val this
    have : j₂.1 < j₃.1 := hj23
    omega
  set q := pts j₁
  set p := pts j₂
  have hl_lt_q : l 0 < q 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hq_lt_p : q 0 < p 0 := hpts_mono hj12
  have hp_lt_r : p 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl'_lt_q : l' 0 < q 0 := hl'_lt_l.trans hl_lt_q
  have hl'_lt_p : l' 0 < p 0 := hl'_lt_q.trans hq_lt_p
  have hq_bel1 : orient2 l' l q < 0 := hS4_bel j₁ (by omega) (by omega)
  have hp_bel1 : orient2 l' l p < 0 := hS4_bel j₂ (by omega) (by omega)
  have hq_bel2 : orient2 c r q < 0 := hc_min_slope j₁ (by omega) (by omega) hj1_ne
  have hp_bel2 : orient2 c r p < 0 := hc_min_slope j₂ (by omega) (by omega) hj2_ne
  -- Check `segment ℝ p q ∩ T2.pointSet = ∅`!
  have hT0_le_l' : ∀ z ∈ st.T.pointSet, z 0 ≤ l' 0 := fun z hz ↦
    tree_pointSet_x_le (fun u ↦ by
      by_cases hu : u = st.vl
      · rw [hu, hl'_eq]
      · exact (st.hleft u hu).le) hz
  have hdisj_pq : segment ℝ p q ∩ T2.pointSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_pq, hz_T2⟩
    rw [hT2_pts] at hz_T2
    rcases hz_T2 with (h0 | h1) | h2
    · linarith [hT0_le_l' z h0, seg_x_gt_of_endpoints hl'_lt_p hl'_lt_q hz_pq]
    · have hz_l'l : orient2 l' l z = 0 :=
        (orient2_eq_zero_iff_of_collinear (fun h ↦ hl'_lt_l.ne (congrArg (· 0) h))
          (fun h ↦ hl'_lt_x.ne (congrArg (· 0) h)) hx_on_l'l).mp
          (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) h1)
      rcases hz_pq with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
      have hlin : orient2 l' l (s₁ • p + t₁ • q) = s₁ * orient2 l' l p + t₁ * orient2 l' l q := by
        simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination ((l 0 - l' 0) * l' 1 - (l 1 - l' 1) * l' 0) * hst₁
      rw [hlin] at hz_l'l
      rcases eq_or_lt_of_le hs₁ with rfl | hs_pos
      · have ht1 : t₁ = 1 := by linarith
        subst ht1; linarith
      · linarith [mul_neg_of_pos_of_neg hs_pos hp_bel1,
        mul_nonpos_of_nonneg_of_nonpos ht₁ hq_bel1.le]
    · have hz_cr : orient2 c r z = 0 :=
        (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
          (fun h ↦ hx_lt_r.ne (congrArg (· 0) h)) hx_on_cr (orient2_self_right _ _)).mp
          (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) h2)
      rcases hz_pq with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
      have hlin : orient2 c r (s₁ • p + t₁ • q) = s₁ * orient2 c r p + t₁ * orient2 c r q := by
        simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination ((r 0 - c 0) * c 1 - (r 1 - c 1) * c 0) * hst₁
      rw [hlin] at hz_cr
      rcases eq_or_lt_of_le hs₁ with rfl | hs_pos
      · have ht1 : t₁ = 1 := by linarith
        subst ht1; linarith
      · linarith [mul_neg_of_pos_of_neg hs_pos hp_bel2,
        mul_nonpos_of_nonneg_of_nonpos ht₁ hq_bel2.le]
  -- Step 3: shoot leftward ray `p → q` on `T2` and attach `f—p` via `attachSegAtPoint_full`!
  have hbar2 : segment ℝ (mkPt x₀ (-M_Y)) (mkPt x₀ M_Y) ⊆ T2.pointSet :=
    st.hbar.trans (hT2_pts ▸ Set.subset_union_left.trans Set.subset_union_left)
  have hint_pq := hMY_int j₁ j₂ (by omega) hj12
  rw [lineInterceptAt_eq] at hint_pq
  obtain ⟨f, hf_T2, hq_open, hinter_fp, hf_lt_q, hor_pqf⟩ :=
    exists_firstHit_leftRay hbar2 (hx₀_lt_l.trans hl_lt_q) hq_lt_p hdisj_pq hint_pq.1 hint_pq.2
  have hfp_ne : f ≠ p := fun h ↦ (hf_lt_q.trans hq_lt_p).ne (congrArg (· 0) h)
  obtain ⟨e3, T3, M3, vp, vf, ι3, hnc3, hM3, hpts3, htf3, hvp_pos, _, _, _,
    hι3_inj, hι3_pos, hvert3, hleaf3, hnl3, hnbr3⟩ :=
    attachSegAtPoint_full hsp2.1 hsp2.2.1 hf_T2 hfp_ne hinter_fp
  have hfp_no_F : ∀ z ∈ F, z ∉ segment ℝ f p := by
    intro z hz hzf
    have hz_fp : orient2 f p z = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzf
    have hz_pq : orient2 p q z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hq_lt_p.ne' (congrArg (· 0) h))
        hfp_ne hor_pqf (orient2_self_outer _ _)).mp hz_fp
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K j₂)) (hKP (hpts_K j₁)) (hFP hz)
      (fun h ↦ hq_lt_p.ne' (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K j₂) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K j₁) (h ▸ hz)) hz_pq
  have hB2_xlt : ∀ pb ∈ B2, (T2.pos pb.1) 0 < l' 0 ∧ (T2.pos pb.2) 0 < l' 0 := by
    intro pb hpb
    rcases Finset.mem_image.mp hpb with ⟨pb1, hpb1, rfl⟩
    rcases Finset.mem_image.mp hpb1 with ⟨pb0, hpb0, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, T2, T1]
    exact st.hB_xrange pb0 hpb0
  have hray3_no_B : ∀ pb ∈ B2, T2.pos pb.2 ≠ f ∧
      (T2.pos pb.1 = f → orient2 (T2.pos pb.1) (T2.pos pb.2) p ≠ 0) := by
    intro pb hpb
    have hpb_K : T2.pos pb.2 ∈ K := hBF2.2.2.2.1 pb hpb
    have hpb_lt : (T2.pos pb.2) 0 < q 0 := (hB2_xlt pb hpb).2.trans hl'_lt_q
    have hne_pq_pb : orient2 p q (T2.pos pb.2) ≠ 0 :=
      orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K j₂)) (hKP (hpts_K j₁)) (hKP hpb_K)
        (fun h ↦ hq_lt_p.ne' (congrArg (· 0) h))
        (fun h ↦ (hpb_lt.trans hq_lt_p).ne' (congrArg (· 0) h))
        (fun h ↦ hpb_lt.ne' (congrArg (· 0) h))
    refine ⟨fun hEq ↦ hne_pq_pb (hEq ▸ hor_pqf), fun hEq hor0 ↦ hne_pq_pb ?_⟩
    rw [hEq] at hor0
    have hor0' : orient2 f p (T2.pos pb.2) = 0 := by
      have : orient2 f p (T2.pos pb.2) = -orient2 f (T2.pos pb.2) p := by
        simp only [orient2_eq]; ring
      linarith
    exact (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hq_lt_p.ne' (congrArg (· 0) h))
      hfp_ne hor_pqf (orient2_self_outer _ _)).mp hor0'
  have hBF3 := attachFull_preserve_BF hpts3 hι3_inj hι3_pos hvert3 hleaf3 hnl3 hnbr3 hfp_no_F
    hBF2.1 hBF2.2.1 hBF2.2.2.1 hBF2.2.2.2.1 hBF2.2.2.2.2.1 hBF2.2.2.2.2.2.1 hBF2.2.2.2.2.2.2
    hray3_no_B
  let B3 := B2.image (Prod.map ι3 ι3)
  let vr2 : Fin (st.e + 3) := Fin.last (st.e + 2)
  have hf_lt_r : f 0 < r 0 := (hf_lt_q.trans hq_lt_p).trans hp_lt_r
  have hvr2_ne_f : T2.pos vr2 ≠ f := fun hEq ↦
    hf_lt_r.ne (by simpa [T2, vr2] using congrArg (· 0) hEq.symm)
  obtain ⟨w3', hw3'_adj, hw3'_uniq, hw3'_seg, hw3'_ne⟩ :=
    hleaf3 vr2 vx1.castSucc hvr2_ne_f
      ((GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff T1 vx1 r u).mp hu)
  have hleft3 : ∀ u : Fin (e3 + 1), u ≠ ι3 vr2 → (T3.pos u) 0 < r 0 := by
    intro u hu
    rcases hvert3 u with h1 | h2 | ⟨i2, hi2⟩
    · rw [h1]; exact hp_lt_r
    · rw [h2]; exact hf_lt_r
    · rw [hi2]
      refine Fin.lastCases (fun hi2' ↦ ?_) (fun i1 _ ↦ ?_) i2 hi2
      · exfalso
        have hnc3_raw := (GeometricTree.isNoncrossing_iff T3).mp hnc3
        exact hu (hnc3_raw.2.1 (hi2'.trans (hι3_pos vr2).symm))
      · refine Fin.lastCases (by simpa [T2, T1] using hx_lt_r) (fun i0 ↦ ?_) i1
        simp only [GeometricTree.addLeaf_pos_castSucc]
        exact (hT0_le_l' _ (st.T.pos_mem_pointSet i0)).trans_lt (hl'_lt_l.trans hl_lt_r)
  have hlast3_no_F : ∀ z ∈ F, orient2 (T3.pos w3') (T3.pos (ι3 vr2)) z ≠ 0 := by
    intro z hz hor0
    rw [hι3_pos] at hor0
    simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last,
      vx1, vr2] at hw3'_seg hw3'_ne hor0
    have hor_xr : orient2 x r z = 0 := by
      have h1 : orient2 r z (T3.pos w3') = 0 := by
        have : orient2 r z (T3.pos w3') = orient2 (T3.pos w3') r z := by
          simp only [orient2_eq]; ring
        linarith
      have h2 : orient2 r z x = 0 := by
        by_contra hne
        exact ((orient2_ne_zero_of_mem_segment_ne_left (segment_symm ℝ x r ▸ hw3'_seg) hw3'_ne).mpr
          hne) h1
      have : orient2 x r z = orient2 r z x := by simp only [orient2_eq]; ring
      linarith
    have hor_cr : orient2 c r z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
        (fun h ↦ hx_lt_r.ne (congrArg (· 0) h)) hx_on_cr (orient2_self_right _ _)).mp hor_xr
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K c_idx))
      (hKP (hpts_K ⟨m + 4, by omega⟩)) (hFP hz) (fun h ↦ hc_lt_r.ne (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K c_idx) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m + 4, by omega⟩) (h ▸ hz)) hor_cr
  exact ⟨{
    e := e3
    s := st.s + 3
    T := T3
    M := M3
    hnc := hnc3
    hM := hM3
    hs := by rw [hdiv_step]; have := st.hs; omega
    ht := by rw [hdiv_step]; linarith [htf3, htf2, st.ht]
    hcov := fun i hi ↦ by
      rw [hpts3, hT2_pts]
      by_cases him : i.1 < m
      · exact Or.inl (Or.inl (Or.inl (st.hcov i him)))
      · by_cases hi_eq : i.1 = m
        · have : i = ⟨m, by omega⟩ := Fin.ext hi_eq; rw [this]
          exact Or.inl (Or.inl (Or.inr hl_mem_l'x))
        · rcases hall4 i (by omega) (by omega) with rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr hc_mem_xr)
          · exact Or.inr (openSegment_subset_segment ℝ _ _ hq_open)
          · exact Or.inr (right_mem_segment ℝ f p)
          · rw [hj3_eq (by omega)]
            exact Or.inl (Or.inr (right_mem_segment ℝ x r))
    hbar := hbar2.trans (hpts3 ▸ Set.subset_union_left)
    vl := ι3 vr2
    vl' := w3'
    hvl_pos := by simp only [hι3_pos, GeometricTree.addLeaf_pos_last, vr2, r]; congr 1
    hadj := hw3'_adj
    hdeg := hw3'_uniq
    hleft := hleft3
    hlast_no_F := hlast3_no_F
    hF_no_vert := hBF3.1
    B := B3
    hB_struct := hBF3.2.1
    hB_xrange := fun pb hpb ↦ by
      rcases Finset.mem_image.mp hpb with ⟨pb2, hpb2, rfl⟩
      simp only [Prod.map_fst, Prod.map_snd, hι3_pos]
      exact ⟨(hB2_xlt pb2 hpb2).1.trans (hl'_lt_l.trans hl_lt_r),
        (hB2_xlt pb2 hpb2).2.trans (hl'_lt_l.trans hl_lt_r)⟩
    hB_disj := hBF3.2.2.1
    hB_leafK := hBF3.2.2.2.1
    hB_noK := hBF3.2.2.2.2.1
    hB_noncol := hBF3.2.2.2.2.2.1
    hF_only_B := hBF3.2.2.2.2.2.2 }⟩

end CasesBA1

end Papers.arxiv_2303_04350
