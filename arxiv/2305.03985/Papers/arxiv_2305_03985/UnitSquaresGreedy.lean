module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.UnitSquares
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2.4 (Part 1): Exact-LP Bounds and One-Corner Greedy Algorithm for Unit Squares

This module provides:

* `unitSquare_cell_exactLP_approx` and `unitSquare_global_exactLP_approx`: the exact-LP
  combination bounds `16 * opt + 8` (hence `24 * opt` per cell, `216 * opt` globally) from
  Section 2.4 (`main.tex:429-448`).
* `timeMem` and `timeDedup`: step-counted `TimeM ℕ` list deduplication in `O(n^2)` steps.
* `timeMaximalSquaresBL`, `oneCornerGreedyBL`, and `oneCornerGreedy`: explicit step-counted
  `TimeM ℕ` greedy algorithm computing a minimum-size set cover in `Q_max` for any one-corner
  instance (`main.tex:425-427`) in quadratic time.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-! ### Exact-LP Combination Bounds (Section 2.4, `main.tex:429-448`) -/

/-- Exact-LP per-cell combination (`main.tex:430-446`): when `S` lies in `gridCell i j` and every
square in `Q` intersects `gridCell i j`, there exists a set cover `Z ⊆ Q` of `S` with
`memb S' Z ≤ 24 * mmgscOpt S S' Q` (in fact `≤ 16 * opt + 8` when `opt > 0`, and `0` when
`opt = 0`). -/
theorem unitSquare_cell_exactLP_approx {i j : ℤ} {S S' : Finset (Point 2)}
    {Q : Finset UnitSquare}
    (hS : ∀ p ∈ S, p ∈ gridCell i j)
    (hQ : ∀ q ∈ Q, ((q : Set (Point 2)) ∩ gridCell i j).Nonempty)
    (hcov : IsSetCover S Q) :
    ∃ Z ⊆ Q, IsSetCover S Z ∧ memb S' Z ≤ 24 * mmgscOpt S S' Q := by
  classical
  by_cases hopt0 : mmgscOpt S S' Q = 0
  · obtain ⟨Z, hZQ, hZcov, hZmemb⟩ := exists_mmgscOpt (S' := S') hcov
    exact ⟨Z, hZQ, hZcov, by omega⟩
  · obtain ⟨x, hxfeas, hxfm⟩ := exists_mmgscLPOpt (S' := S') hcov
    have hlp_le := fact_lp_le_opt (S' := S') hcov
    have hcorner_ex : ∀ k : Fin 4, ∃ Zk ⊆ cornerSquares Q i j k,
        IsSetCover (cornerPoints S Q i j x k) Zk ∧
        (memb S' Zk : ℝ) ≤ 4 * mmgscLPOpt S S' Q + 2 := by
      intro k
      have ⟨hfrac_k, hfm_k⟩ := corner_scaled_fracSetCover (i := i) (j := j) (S' := S')
        hxfeas.1.toNonneg k
      have hcov_k : IsSetCover (cornerPoints S Q i j x k) (cornerSquares Q i j k) := by
        intro p hp
        by_contra hnone
        push Not at hnone
        have h0 : fracPointMemb p (cornerSquares Q i j k) (fun q ↦ min (4 * x q) 1) = 0 := by
          rw [fracPointMemb_eq_sum]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          obtain ⟨hqk, hpq⟩ := Finset.mem_filter.mp hq
          exact (hnone q hqk hpq).elim
        linarith [hfrac_k.2 p hp]
      have hQk_bl : ∀ q ∈ cornerSquares Q i j k, cellCorner i j k ∈ q := by
        intro q hq
        obtain ⟨hqQ, hidx⟩ := mem_cornerSquares_iff.mp hq
        rw [← hidx]
        refine cellCorner_cornerIndex_mem
          (unitSquare_contains_corner_of_inter_closedGridCell ?_)
        obtain ⟨r, hrq, hrc⟩ := hQ q hqQ
        exact ⟨r, hrq, gridCell_subset_closedGridCell i j hrc⟩
      let fP := reflectPt i j k
      let fQ := reflectSq i j k
      have hcov_max : IsSetCover (cornerPoints S Q i j x k)
          (maximalSquares i j (cornerSquares Q i j k)) := by
        intro p hp
        obtain ⟨q, hqk, hpq⟩ := hcov_k p hp
        have hq_ref : fQ q ∈ (cornerSquares Q i j k).image fQ := Finset.mem_image_of_mem fQ hqk
        have hQ_ref : ∀ r ∈ (cornerSquares Q i j k).image fQ, mkPt2 i j ∈ r := by
          intro r hr
          obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr
          exact (mem_bl_reflectSq_iff i j k r₀).mpr (hQk_bl r₀ hr₀)
        obtain ⟨r', hr'max, hdom'⟩ := exists_maximal_dominating hQ_ref hq_ref
        obtain ⟨hr'img, hr'dom⟩ := mem_maximalSquares_iff.mp hr'max
        obtain ⟨q', hq'k, rfl⟩ := Finset.mem_image.mp hr'img
        have hq'max : q' ∈ maximalSquares i j (cornerSquares Q i j k) := by
          refine mem_maximalSquares_iff.mpr ⟨hq'k, fun u huk hdom_u ↦ ?_⟩
          have hdom_ref : DominatesOnCell i j (fQ q') (fQ u) := by
            intro z ⟨hz1, hz2⟩
            have hz := hdom_u ⟨(reflectPt_mem_reflectSq_iff i j k (fP z) q').mp
              (by simpa [fP, fQ, reflectPt_involutive i j k z] using hz1),
              (reflectPt_mem_closedGridCell_iff i j k z).mpr hz2⟩
            exact ⟨by simpa [fP, fQ, reflectPt_involutive i j k z] using
              (reflectPt_mem_reflectSq_iff i j k (fP z) u).mpr hz.1, hz2⟩
          have heq := hr'dom (fQ u) (Finset.mem_image_of_mem fQ huk) hdom_ref
          exact (reflectSq_involutive i j k).injective heq
        have hp_q' : p ∈ q' := by
          have hp_cl : p ∈ closedGridCell i j :=
            gridCell_subset_closedGridCell i j (hS p (mem_cornerPoints_iff.mp hp).1)
          have hmem' := hdom' ⟨(reflectPt_mem_reflectSq_iff i j k p q).mpr hpq,
            (reflectPt_mem_closedGridCell_iff i j k p).mpr hp_cl⟩
          exact (reflectPt_mem_reflectSq_iff i j k p q').mp hmem'.1
        exact ⟨q', hq'max, hp_q'⟩
      obtain ⟨Zk, hZk_min_max, _⟩ := exists_minSetCover hcov_max
      have hZk_sub_k : Zk ⊆ cornerSquares Q i j k :=
        hZk_min_max.1.trans (maximalSquares_subset i j _)
      have hZk_min : IsMinSetCover (cornerPoints S Q i j x k) (cornerSquares Q i j k) Zk := by
        refine ⟨hZk_sub_k, hZk_min_max.2.1, fun Z' hZ' hZ'cov ↦ ?_⟩
        have hex_dom : ∀ q ∈ Z', ∃ q' ∈ maximalSquares i j (cornerSquares Q i j k),
            DominatesOnCell i j q q' := by
          intro q hq
          have hQ_ref : ∀ r ∈ (cornerSquares Q i j k).image fQ, mkPt2 i j ∈ r := by
            intro r hr
            obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr
            exact (mem_bl_reflectSq_iff i j k r₀).mpr (hQk_bl r₀ hr₀)
          obtain ⟨r', hr'max, hdom'⟩ := exists_maximal_dominating hQ_ref
            (Finset.mem_image_of_mem fQ (hZ' hq))
          obtain ⟨hr'img, hr'dom⟩ := mem_maximalSquares_iff.mp hr'max
          obtain ⟨q', hq'k, rfl⟩ := Finset.mem_image.mp hr'img
          refine ⟨q', mem_maximalSquares_iff.mpr ⟨hq'k, fun u huk hdom_u ↦ ?_⟩, ?_⟩
          · have hdom_ref : DominatesOnCell i j (fQ q') (fQ u) := by
              intro z ⟨hz1, hz2⟩
              have hz := hdom_u ⟨(reflectPt_mem_reflectSq_iff i j k (fP z) q').mp
                (by simpa [fP, fQ, reflectPt_involutive i j k z] using hz1),
                (reflectPt_mem_closedGridCell_iff i j k z).mpr hz2⟩
              exact ⟨by simpa [fP, fQ, reflectPt_involutive i j k z] using
                (reflectPt_mem_reflectSq_iff i j k (fP z) u).mpr hz.1, hz2⟩
            exact (reflectSq_involutive i j k).injective
              (hr'dom (fQ u) (Finset.mem_image_of_mem fQ huk) hdom_ref)
          · intro z ⟨hz1, hz2⟩
            have hz := hdom' ⟨(reflectPt_mem_reflectSq_iff i j k z q).mpr hz1,
              (reflectPt_mem_closedGridCell_iff i j k z).mpr hz2⟩
            exact ⟨(reflectPt_mem_reflectSq_iff i j k z q').mp hz.1, hz2⟩
        choose g hgmax hgdom using hex_dom
        let Z'max := Z'.attach.image fun q ↦ g q.1 q.2
        have hZ'max_sub : Z'max ⊆ maximalSquares i j (cornerSquares Q i j k) := by
          intro r hr
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
          exact hgmax q.1 q.2
        have hZ'max_cov : IsSetCover (cornerPoints S Q i j x k) Z'max := by
          intro p hp
          obtain ⟨q, hqZ', hpq⟩ := hZ'cov p hp
          have hp_cl : p ∈ closedGridCell i j :=
            gridCell_subset_closedGridCell i j (hS p (mem_cornerPoints_iff.mp hp).1)
          exact ⟨g q hqZ', Finset.mem_image.mpr ⟨⟨q, hqZ'⟩, Finset.mem_attach _ _, rfl⟩,
            (hgdom q hqZ' ⟨hpq, hp_cl⟩).1⟩
        exact (hZk_min_max.2.2 Z'max hZ'max_sub hZ'max_cov).trans
          ((Finset.card_image_le).trans (by simp))
      have hbound := lem_onecorner_add_two_corner k (S' := S')
        (fun p hp ↦ gridCell_subset_closedGridCell i j (hS p (mem_cornerPoints_iff.mp hp).1))
        hQk_bl hZk_min hZk_min_max.1 hfrac_k
      refine ⟨Zk, hZk_min.1, hZk_min.2.1, ?_⟩
      linarith [hfm_k, hxfm]
    choose Zk hZk_sub hZk_cov hZk_memb using hcorner_ex
    let Z := Finset.univ.biUnion Zk
    refine ⟨Z, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨k, _, hqk⟩ := Finset.mem_biUnion.mp hq
      exact cornerSquares_subset Q i j k (hZk_sub k hqk)
    · intro p hp
      let k := bestCorner Q i j x p
      obtain ⟨q, hqk, hpq⟩ := hZk_cov k p (mem_cornerPoints_iff.mpr ⟨hp, rfl⟩)
      exact ⟨q, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hqk⟩, hpq⟩
    · have hreal : (memb S' Z : ℝ) ≤ 16 * (mmgscOpt S S' Q : ℝ) + 8 := by
        have hsum_nat := memb_biUnion_le S' Finset.univ Zk
        have hsum_real : (memb S' Z : ℝ) ≤ ∑ k : Fin 4, (memb S' (Zk k) : ℝ) := by
          exact_mod_cast hsum_nat
        calc (memb S' Z : ℝ)
            ≤ ∑ k : Fin 4, (memb S' (Zk k) : ℝ) := hsum_real
          _ ≤ ∑ _k : Fin 4, (4 * mmgscLPOpt S S' Q + 2) :=
              Finset.sum_le_sum fun k _ ↦ hZk_memb k
          _ = 16 * mmgscLPOpt S S' Q + 8 := by simp; ring
          _ ≤ 16 * (mmgscOpt S S' Q : ℝ) + 8 := by linarith
      have hnat : memb S' Z ≤ 16 * mmgscOpt S S' Q + 8 := by exact_mod_cast hreal
      omega

/-- Global exact-LP `216`-approximation combining Lemma 2.1 (`lem_grid`) with
`unitSquare_cell_exactLP_approx` (`main.tex:446-448`). -/
theorem unitSquare_global_exactLP_approx {S S' : Finset (Point 2)} {Q : Finset UnitSquare}
    (hcov : IsSetCover S Q) :
    ∃ Z ⊆ Q, IsSetCover S Z ∧ memb S' Z ≤ 216 * mmgscOpt S S' Q := by
  classical
  let cells := S.image cellOf
  have hcell_ex : ∀ c : ℤ × ℤ, ∃ Zc ⊆ squaresInCell Q c,
      IsSetCover (pointsInCell S c) Zc ∧
      memb S' Zc ≤ 24 * mmgscOpt (pointsInCell S c) S' (squaresInCell Q c) := by
    intro c
    have hcov_c : IsSetCover (pointsInCell S c) (squaresInCell Q c) := by
      intro p hp
      obtain ⟨hpS, hpc⟩ := mem_pointsInCell_iff.mp hp
      obtain ⟨q, hqQ, hpq⟩ := hcov p hpS
      refine ⟨q, mem_squaresInCell_iff.mpr ⟨hqQ, p, hpq, ?_⟩, hpq⟩
      have h := mem_gridCell_cellOf p
      rwa [hpc] at h
    exact unitSquare_cell_exactLP_approx
      (fun p hp ↦ by
        obtain ⟨_, hpc⟩ := mem_pointsInCell_iff.mp hp
        have h := mem_gridCell_cellOf p
        rwa [hpc] at h)
      (fun q hq ↦ (mem_squaresInCell_iff.mp hq).2) hcov_c
  choose Zc hZc_sub hZc_cov hZc_approx using hcell_ex
  have hgrid := lem_grid cells (fun p hp ↦ Finset.mem_image_of_mem cellOf hp) Zc 24
    (by norm_num) hcov (fun c _ ↦ hZc_sub c) (fun c _ ↦ hZc_cov c)
    (fun c _ ↦ by exact_mod_cast hZc_approx c)
  refine ⟨cells.biUnion Zc, hgrid.1, hgrid.2.1, ?_⟩
  have hreal : (memb S' (cells.biUnion Zc) : ℝ) ≤ (216 * mmgscOpt S S' Q : ℕ) := by
    push_cast
    linarith [hgrid.2.2]
  exact_mod_cast hreal

/-! ### Step-Counted List Deduplication Helper -/

/-- Step-counted membership test in a list using classical equality on `α`. -/
noncomputable def timeMem {α : Type} (x : α) : List α → TimeM ℕ Bool
  | [] => pure false
  | a :: l => by
    classical
    exact do
      TimeM.tick 1
      if x = a then return true else timeMem x l

private theorem ret_timeMem {α : Type} (x : α) (l : List α) :
    (timeMem x l).ret = true ↔ x ∈ l := by
  classical
  induction l with
  | nil => simp [timeMem]
  | cons a l ih =>
    unfold timeMem
    simp only [TimeM.ret_bind]
    split_ifs with h
    · subst h; simp
    · simp [ih, h]

private theorem time_timeMem_le {α : Type} (x : α) (l : List α) :
    (timeMem x l).time ≤ l.length := by
  classical
  induction l with
  | nil => simp [timeMem]
  | cons a l ih =>
    unfold timeMem
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp
    · omega

/-- Step-counted list deduplication in `≤ l.length * (l.length + 1)` steps. -/
noncomputable def timeDedup {α : Type} : List α → TimeM ℕ (List α)
  | [] => pure []
  | a :: l => do
    let rest ← timeDedup l
    let b ← timeMem a rest
    TimeM.tick 1
    return cond b rest (a :: rest)

/-- Deduplicated output of `timeDedup` has no duplicate elements. -/
theorem timeDedup_nodup {α : Type} (l : List α) : (timeDedup l).ret.Nodup := by
  induction l with
  | nil => simp [timeDedup]
  | cons a l ih =>
    simp only [timeDedup, TimeM.ret_bind, TimeM.ret_pure]
    cases hb : (timeMem a (timeDedup l).ret).ret with
    | true => exact ih
    | false =>
      have hnot : a ∉ (timeDedup l).ret := by
        intro hmem
        have := (ret_timeMem a (timeDedup l).ret).mpr hmem
        rw [hb] at this
        cases this
      exact List.nodup_cons.mpr ⟨hnot, ih⟩

/-- Membership in `(timeDedup l).ret` coincides with membership in `l`. -/
theorem timeDedup_mem_iff {α : Type} (l : List α) (x : α) :
    x ∈ (timeDedup l).ret ↔ x ∈ l := by
  induction l with
  | nil => simp [timeDedup]
  | cons a l ih =>
    simp only [timeDedup, TimeM.ret_bind, TimeM.ret_pure]
    cases hb : (timeMem a (timeDedup l).ret).ret with
    | true =>
      have ha : a ∈ (timeDedup l).ret := (ret_timeMem a _).mp hb
      simp only [Bool.cond_true, List.mem_cons]
      exact ⟨fun hx ↦ Or.inr (ih.mp hx), fun h ↦ by
        rcases h with rfl | h
        · exact ha
        · exact ih.mpr h⟩
    | false =>
      simp only [Bool.cond_false, List.mem_cons, ih]

/-- Deduplication does not increase list length. -/
theorem timeDedup_length_le {α : Type} (l : List α) : (timeDedup l).ret.length ≤ l.length := by
  induction l with
  | nil => simp [timeDedup]
  | cons a l ih =>
    simp only [timeDedup, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
    cases (timeMem a (timeDedup l).ret).ret <;> simp <;> omega

/-- Time complexity of `timeDedup`. -/
theorem timeDedup_time_le {α : Type} (l : List α) :
    (timeDedup l).time ≤ l.length * (l.length + 1) := by
  induction l with
  | nil => simp [timeDedup]
  | cons a l ih =>
    simp only [timeDedup, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
    have hm := time_timeMem_le a (timeDedup l).ret
    have hl := timeDedup_length_le l
    nlinarith

/-! ### Step-Counted One-Corner Greedy Algorithm (`main.tex:425-427`) -/

/-- Step-counted computation of `Q_max` for bottom-left corner squares in `O(|Q|^2)` steps. -/
noncomputable def timeMaximalSquaresBL (Q : List UnitSquare) : TimeM ℕ (List UnitSquare) :=
  timeFilter (fun q ↦
    timeFoldl (fun keep q' ↦ by
      classical
      exact tickRet (keep && decide (¬ (q.x ≤ q'.x ∧ q.y ≤ q'.y ∧ q' ≠ q)))) true Q) Q

private theorem ret_foldl_and {α : Type} (p : α → Bool) (acc : Bool) (l : List α) :
    l.foldl (fun b a ↦ b && p a) acc = (acc && l.all p) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

/-- `timeMaximalSquaresBL` returns exactly the maximal squares of `Q` on cell `(i, j)`. -/
theorem mem_ret_timeMaximalSquaresBL_iff {i j : ℤ} {Q : List UnitSquare}
    (hQ : ∀ q ∈ Q, mkPt2 i j ∈ q) (q : UnitSquare) :
    q ∈ (timeMaximalSquaresBL Q).ret ↔ q ∈ maximalSquares i j (toFset Q) := by
  classical
  unfold timeMaximalSquaresBL
  simp only [ret_timeFilter, List.mem_filter, ret_timeFoldl, ret_tickRet]
  rw [ret_foldl_and]
  simp only [Bool.true_and, List.all_eq_true, decide_eq_true_eq, mem_maximalSquares_iff,
    mem_toFset]
  constructor
  · rintro ⟨hqQ, hmax⟩
    refine ⟨hqQ, fun q' hq'Q hdom ↦ ?_⟩
    have hxy := (dominatesOnCell_iff_of_bl (hQ q hqQ) (hQ q' hq'Q)).mp hdom
    by_contra hne
    exact hmax q' hq'Q ⟨hxy.1, hxy.2, hne⟩
  · rintro ⟨hqQ, hmax⟩
    refine ⟨hqQ, fun q' hq'Q ⟨hx, hy, hne⟩ ↦ ?_⟩
    exact hne (hmax q' hq'Q ((dominatesOnCell_iff_of_bl (hQ q hqQ) (hQ q' hq'Q)).mpr ⟨hx, hy⟩))

/-- Time complexity of `timeMaximalSquaresBL`. -/
theorem time_timeMaximalSquaresBL_le (Q : List UnitSquare) :
    (timeMaximalSquaresBL Q).time ≤ Q.length * (2 * Q.length + 1) := by
  unfold timeMaximalSquaresBL
  refine time_timeFilter_le _ Q (2 * Q.length) fun q _ ↦ ?_
  have h := time_timeFoldl_le
    (fun keep q' ↦ by
      classical
      exact tickRet (keep && decide (¬ (q.x ≤ q'.x ∧ q.y ≤ q'.y ∧ q' ≠ q)))) true Q 1
    (fun _ _ _ ↦ by classical simp)
  omega

/-- Pick the rightmost point in a nonempty list of points in `O(|S|)` steps. -/
private noncomputable def timeRightmost (p₀ : Point 2) (S : List (Point 2)) : TimeM ℕ (Point 2) :=
  timeFoldl (fun best p ↦ by
    classical
    exact tickRet (if best 0 ≤ p 0 then p else best)) p₀ S

private theorem timeRightmost_spec (p₀ : Point 2) (S : List (Point 2)) :
    (timeRightmost p₀ S).ret ∈ p₀ :: S ∧
    ∀ p ∈ p₀ :: S, p 0 ≤ (timeRightmost p₀ S).ret 0 := by
  classical
  unfold timeRightmost
  rw [ret_timeFoldl]
  simp only [ret_tickRet]
  have hgen : ∀ (acc : Point 2) (l : List (Point 2)),
      l.foldl (fun best p ↦ if best 0 ≤ p 0 then p else best) acc ∈ acc :: l ∧
      ∀ p ∈ acc :: l, p 0 ≤ (l.foldl (fun best p ↦ if best 0 ≤ p 0 then p else best) acc) 0 := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldl_cons]
      let next := if acc 0 ≤ a 0 then a else acc
      obtain ⟨hmem, hmax⟩ := ih next
      have hnext_mem : next ∈ acc :: a :: l := by
        dsimp only [next]; split_ifs <;> simp
      refine ⟨?_, ?_⟩
      · rcases List.mem_cons.mp hmem with heq | hl
        · rwa [heq]
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · have hle : p 0 ≤ next 0 := by dsimp only [next]; split_ifs with h <;> linarith
          exact hle.trans (hmax next (List.mem_cons_self ..))
        · rcases List.mem_cons.mp hp' with rfl | hl
          · have hle : p 0 ≤ next 0 := by dsimp only [next]; split_ifs with h <;> linarith
            exact hle.trans (hmax next (List.mem_cons_self ..))
          · exact hmax p (List.mem_cons_of_mem _ hl)
  exact hgen p₀ S

private theorem timeRightmost_time_le (p₀ : Point 2) (S : List (Point 2)) :
    (timeRightmost p₀ S).time ≤ 2 * S.length := by
  unfold timeRightmost
  refine (time_timeFoldl_le _ _ _ 1 (fun _ _ _ ↦ by classical simp)).trans ?_
  omega

/-- Pick the square in `Q` containing `p` maximizing `q.y` in `O(|Q|)` steps. -/
private noncomputable def timeBestSquareY (p : Point 2) (Q : List UnitSquare) :
    TimeM ℕ (Option UnitSquare) :=
  timeFoldl (fun best q ↦ by
    classical
    exact tickRet (if p ∈ q then
      match best with
      | none => some q
      | some b => some (if b.y ≤ q.y then q else b)
    else best)) none Q

private theorem timeBestSquareY_spec (p : Point 2) (Q : List UnitSquare) :
    (∀ q ∈ Q, p ∉ q) ∧ (timeBestSquareY p Q).ret = none ∨
    ∃ q₀ ∈ Q, p ∈ q₀ ∧ (timeBestSquareY p Q).ret = some q₀ ∧
      ∀ q ∈ Q, p ∈ q → q.y ≤ q₀.y := by
  classical
  let step : Option UnitSquare → UnitSquare → Option UnitSquare := fun best q ↦
    if p ∈ q then
      match best with
      | none => some q
      | some b => some (if b.y ≤ q.y then q else b)
    else best
  have hgen : ∀ (acc : Option UnitSquare) (l : List UnitSquare),
      (match acc with
        | none => True
        | some b => p ∈ b) →
      match l.foldl step acc with
      | none => acc = none ∧ ∀ q ∈ l, p ∉ q
      | some q₀ => (acc = some q₀ ∨ q₀ ∈ l) ∧ p ∈ q₀ ∧
          (∀ b, acc = some b → b.y ≤ q₀.y) ∧ ∀ q ∈ l, p ∈ q → q.y ≤ q₀.y := by
    intro acc l hacc
    induction l generalizing acc with
    | nil =>
      simp only [List.foldl_nil]
      cases acc with
      | none => exact ⟨rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
      | some b => exact ⟨Or.inl rfl, hacc, fun _ h ↦ by cases h; exact le_rfl,
          fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons a l ih =>
      simp only [List.foldl_cons]
      by_cases hpa : p ∈ a
      · cases acc with
        | none =>
          have hstep : step none a = some a := by simp [step, hpa]
          rw [hstep]
          have h := ih (some a) hpa
          cases hret : l.foldl step (some a) with
          | none => rw [hret] at h; cases h.1
          | some q₀ =>
            rw [hret] at h
            refine ⟨Or.inr ?_, h.2.1, fun _ hc ↦ (by cases hc), fun q hq hpq ↦ ?_⟩
            · rcases h.1 with h1 | h2
              · cases h1; exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ h2
            · rcases List.mem_cons.mp hq with rfl | hl
              · exact h.2.2.1 q rfl
              · exact h.2.2.2 q hl hpq
        | some b =>
          let c := if b.y ≤ a.y then a else b
          have hstep : step (some b) a = some c := by simp [step, hpa, c]
          rw [hstep]
          have hpc : p ∈ c := by dsimp only [c]; split_ifs <;> assumption
          have h := ih (some c) hpc
          cases hret : l.foldl step (some c) with
          | none => rw [hret] at h; cases h.1
          | some q₀ =>
            rw [hret] at h
            have hbc : b.y ≤ c.y := by dsimp only [c]; split_ifs with hby <;> linarith
            have hac : a.y ≤ c.y := by dsimp only [c]; split_ifs with hby <;> linarith
            refine ⟨?_, h.2.1, fun b' hb' ↦ ?_, fun q hq hpq ↦ ?_⟩
            · rcases h.1 with h1 | h2
              · cases h1
                dsimp only [c]
                split_ifs
                · exact Or.inr (List.mem_cons_self ..)
                · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ h2)
            · cases hb'
              exact hbc.trans (h.2.2.1 c rfl)
            · rcases List.mem_cons.mp hq with rfl | hl
              · exact hac.trans (h.2.2.1 c rfl)
              · exact h.2.2.2 q hl hpq
      · have hstep : step acc a = acc := by simp [step, hpa]
        rw [hstep]
        have h := ih acc hacc
        cases hret : l.foldl step acc with
        | none =>
          rw [hret] at h
          refine ⟨h.1, fun q hq ↦ ?_⟩
          rcases List.mem_cons.mp hq with rfl | hl
          · exact hpa
          · exact h.2 q hl
        | some q₀ =>
          rw [hret] at h
          refine ⟨?_, h.2.1, h.2.2.1, fun q hq hpq ↦ ?_⟩
          · rcases h.1 with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h2)
          · rcases List.mem_cons.mp hq with rfl | hl
            · exact (hpa hpq).elim
            · exact h.2.2.2 q hl hpq
  have h := hgen none Q trivial
  unfold timeBestSquareY
  rw [ret_timeFoldl]
  simp only [ret_tickRet]
  change (∀ q ∈ Q, p ∉ q) ∧ Q.foldl step none = none ∨
    ∃ q₀ ∈ Q, p ∈ q₀ ∧ Q.foldl step none = some q₀ ∧ ∀ q ∈ Q, p ∈ q → q.y ≤ q₀.y
  cases hret : Q.foldl step none with
  | none =>
    rw [hret] at h
    exact Or.inl ⟨h.2, rfl⟩
  | some q₀ =>
    rw [hret] at h
    refine Or.inr ⟨q₀, ?_, h.2.1, rfl, h.2.2.2⟩
    rcases h.1 with h1 | h2
    · cases h1
    · exact h2

private theorem timeBestSquareY_time_le (p : Point 2) (Q : List UnitSquare) :
    (timeBestSquareY p Q).time ≤ 2 * Q.length := by
  unfold timeBestSquareY
  refine (time_timeFoldl_le _ _ _ 1 (fun _ _ _ ↦ by classical simp)).trans ?_
  omega

/-- Fuel-bounded greedy loop for the bottom-left one-corner case. -/
private noncomputable def oneCornerGreedyLoop (Qmax : List UnitSquare) :
    ℕ → List (Point 2) → TimeM ℕ (List UnitSquare)
  | 0, _ => pure []
  | _ + 1, [] => pure []
  | fuel + 1, p₀ :: Srest => do
    let p ← timeRightmost p₀ Srest
    let oq ← timeBestSquareY p Qmax
    match oq with
    | none => pure []
    | some q => do
      let Snext ← timeFilter
        (fun r ↦ by classical exact tickRet (decide (r ∉ q)))
        (p₀ :: Srest)
      let rest ← oneCornerGreedyLoop Qmax fuel Snext
      tickRet (q :: rest)

/-- Step-counted greedy algorithm computing a minimum-size set cover in `Q_max` for a
bottom-left one-corner instance (`main.tex:425-427`). -/
noncomputable def oneCornerGreedyBL (S : List (Point 2)) (Q : List UnitSquare) :
    TimeM ℕ (List UnitSquare) := do
  let Qmax ← timeMaximalSquaresBL Q
  oneCornerGreedyLoop Qmax S.length S

private theorem oneCornerGreedyLoop_spec {i j : ℤ} {Q Qmax : List UnitSquare}
    (hQ : ∀ q ∈ Q, mkPt2 i j ∈ q)
    (hQmax : ∀ q, q ∈ Qmax ↔ q ∈ maximalSquares i j (toFset Q)) :
    ∀ (fuel : ℕ) (S : List (Point 2)),
      S.length ≤ fuel →
      (∀ p ∈ S, p ∈ closedGridCell i j) →
      IsSetCover (toFset S) (toFset Q) →
      let Z := (oneCornerGreedyLoop Qmax fuel S).ret
      (∀ q ∈ Z, q ∈ Qmax) ∧
      IsSetCover (toFset S) (toFset Z) ∧
      Z.length ≤ minSetCoverSize (toFset S) (toFset Q) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro S hlen _ _
    cases S with
    | nil => simp [oneCornerGreedyLoop, isSetCover_empty_left]
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro S hlen hS hcov
    cases S with
    | nil => simp [oneCornerGreedyLoop, isSetCover_empty_left]
    | cons p₀ Srest =>
      unfold oneCornerGreedyLoop
      simp only [TimeM.ret_bind]
      set p := (timeRightmost p₀ Srest).ret
      obtain ⟨hp_mem, hp_max⟩ := timeRightmost_spec p₀ Srest
      have hpS : p ∈ toFset (p₀ :: Srest) := mem_toFset.mpr hp_mem
      have hex_max : ∃ q ∈ Qmax, p ∈ q := by
        obtain ⟨q, hqQ, hpq⟩ := hcov p hpS
        obtain ⟨q', hq'max, hdom⟩ := exists_maximal_dominating
          (fun r hr ↦ hQ r (mem_toFset.mp hr)) hqQ
        exact ⟨q', (hQmax q').mpr hq'max, (hdom ⟨hpq, hS p hp_mem⟩).1⟩
      rcases timeBestSquareY_spec p Qmax with ⟨hnone, _⟩ | ⟨q, hqQmax, hpq, hret_q, hq_maxy⟩
      · obtain ⟨q', hq', hpq'⟩ := hex_max
        exact (hnone q' hq' hpq').elim
      · rw [hret_q]
        simp only [TimeM.ret_bind, ret_tickRet, ret_timeFilter]
        set Snext := (p₀ :: Srest).filter (fun r ↦ decide (r ∉ q))
        have hSnext_sub : ∀ r ∈ Snext, r ∈ p₀ :: Srest ∧ r ∉ q := by
          intro r hr
          obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
          exact ⟨hr1, of_decide_eq_true hr2⟩
        have hSnext_lt : Snext.length < (p₀ :: Srest).length := by
          refine List.length_filter_lt_length_iff_exists.mpr ⟨p, hp_mem, ?_⟩
          simp [hpq]
        have hSnext_len : Snext.length ≤ fuel := by
          simp only [List.length_cons] at hlen hSnext_lt
          omega
        have hSnext_cov : IsSetCover (toFset Snext) (toFset Q) :=
          hcov.mono_left fun r hr ↦ mem_toFset.mpr (hSnext_sub r (mem_toFset.mp hr)).1
        obtain ⟨hZ_sub, hZ_cov, hZ_len⟩ :=
          ih Snext hSnext_len (fun r hr ↦ hS r (hSnext_sub r hr).1) hSnext_cov
        refine ⟨?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hqQmax
          · exact hZ_sub r hr'
        · intro r hr
          have hrL : r ∈ p₀ :: Srest := mem_toFset.mp hr
          by_cases hrq : r ∈ q
          · exact ⟨q, mem_toFset.mpr (List.mem_cons_self ..), hrq⟩
          · have hrN : r ∈ toFset Snext :=
              mem_toFset.mpr (List.mem_filter.mpr ⟨hrL, decide_eq_true hrq⟩)
            obtain ⟨q', hq'Z, hrq'⟩ := hZ_cov r hrN
            exact ⟨q', mem_toFset.mpr (List.mem_cons_of_mem _ (mem_toFset.mp hq'Z)), hrq'⟩
        · obtain ⟨C, hCmin, hCcard⟩ := exists_minSetCover hcov
          obtain ⟨qC, hqCC, hpqC⟩ := hCmin.2.1 p hpS
          have hqCQ : qC ∈ toFset Q := hCmin.1 hqCC
          obtain ⟨qC', hqC'max, hdomC⟩ := exists_maximal_dominating
            (fun r hr ↦ hQ r (mem_toFset.mp hr)) hqCQ
          have hpqC' : p ∈ qC' := (hdomC ⟨hpqC, hS p hp_mem⟩).1
          have hqC'_yle : qC'.y ≤ q.y := hq_maxy qC' ((hQmax qC').mpr hqC'max) hpqC'
          have hqC_yle : qC.y ≤ qC'.y :=
            ((dominatesOnCell_iff_of_bl (hQ qC (mem_toFset.mp hqCQ))
              (hQ qC' (mem_toFset.mp (maximalSquares_subset i j _ hqC'max)))).mp hdomC).2
          have hC_erase_cov : IsSetCover (toFset Snext) (C.erase qC) := by
            intro r hr
            have ⟨hrL, hrNotq⟩ := hSnext_sub r (mem_toFset.mp hr)
            obtain ⟨u, huC, hru⟩ := hCmin.2.1 r (mem_toFset.mpr hrL)
            refine ⟨u, Finset.mem_erase.mpr ⟨?_, huC⟩, hru⟩
            intro hueq
            subst hueq
            have hrx : r 0 ≤ q.x := (hp_max r hrL).trans (mem_unitSquare_iff.mp hpq).2.1
            have hry : r 1 ≤ q.y :=
              ((mem_unitSquare_iff.mp hru).2.2.2.trans hqC_yle).trans hqC'_yle
            have hqQ : q ∈ toFset Q := maximalSquares_subset i j _ ((hQmax q).mp hqQmax)
            exact hrNotq ((mem_unitSquare_of_bl_iff (hS r hrL)
              (hQ q (mem_toFset.mp hqQ))).mpr ⟨hrx, hry⟩)
          have hmin_next : minSetCoverSize (toFset Snext) (toFset Q) ≤ C.card - 1 := by
            have h1 := minSetCoverSize_le ((Finset.erase_subset qC C).trans hCmin.1) hC_erase_cov
            rw [Finset.card_erase_of_mem hqCC] at h1
            exact h1
          have hCpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨qC, hqCC⟩
          simp only [List.length_cons]
          omega

private theorem oneCornerGreedyLoop_time_le (Qmax : List UnitSquare) :
    ∀ (fuel : ℕ) (S : List (Point 2)),
      (oneCornerGreedyLoop Qmax fuel S).time ≤ fuel * (4 * S.length + 2 * Qmax.length + 1) := by
  intro fuel
  induction fuel with
  | zero => intro S; simp [oneCornerGreedyLoop]
  | succ fuel ih =>
    intro S
    cases S with
    | nil => simp [oneCornerGreedyLoop]
    | cons p₀ Srest =>
      unfold oneCornerGreedyLoop
      simp only [TimeM.time_bind]
      have h1 := timeRightmost_time_le p₀ Srest
      have h2 := timeBestSquareY_time_le (timeRightmost p₀ Srest).ret Qmax
      cases (timeBestSquareY (timeRightmost p₀ Srest).ret Qmax).ret with
      | none =>
        simp only [TimeM.time_pure, List.length_cons]
        nlinarith
      | some q =>
        simp only [TimeM.time_bind, time_tickRet]
        have h3 := time_timeFilter_le
          (fun r ↦ by classical exact tickRet (decide (r ∉ q)))
          (p₀ :: Srest) 1 (fun _ _ ↦ by classical simp)
        have hlen_next : ((timeFilter
          (fun r ↦ by classical exact tickRet (decide (r ∉ q)))
          (p₀ :: Srest)).ret).length ≤ (p₀ :: Srest).length := by
          rw [ret_timeFilter]
          exact List.length_filter_le _ _
        have h4 := ih (timeFilter
          (fun r ↦ by classical exact tickRet (decide (r ∉ q)))
          (p₀ :: Srest)).ret
        have h4' : (oneCornerGreedyLoop Qmax fuel (timeFilter
            (fun r ↦ by classical exact tickRet (decide (r ∉ q)))
            (p₀ :: Srest)).ret).time ≤
            fuel * (4 * (p₀ :: Srest).length + 2 * Qmax.length + 1) := by
          refine h4.trans ?_
          exact Nat.mul_le_mul_left fuel (by omega)
        simp only [List.length_cons] at h1 h3 h4' ⊢
        nlinarith

/-- Correctness of `oneCornerGreedyBL`: returns a minimum-size set cover contained in `Q_max`. -/
theorem oneCornerGreedyBL_spec {i j : ℤ} {S : List (Point 2)} {Q : List UnitSquare}
    (hS : ∀ p ∈ S, p ∈ closedGridCell i j)
    (hQ : ∀ q ∈ Q, mkPt2 i j ∈ q)
    (hcov : IsSetCover (toFset S) (toFset Q)) :
    toFset (oneCornerGreedyBL S Q).ret ⊆ maximalSquares i j (toFset Q) ∧
    IsMinSetCover (toFset S) (toFset Q) (toFset (oneCornerGreedyBL S Q).ret) := by
  classical
  unfold oneCornerGreedyBL
  simp only [TimeM.ret_bind]
  obtain ⟨hsub, hZcov, hlen⟩ := oneCornerGreedyLoop_spec hQ
    (mem_ret_timeMaximalSquaresBL_iff hQ) S.length S le_rfl hS hcov
  have hZmax : toFset (oneCornerGreedyLoop (timeMaximalSquaresBL Q).ret S.length S).ret ⊆
      maximalSquares i j (toFset Q) := by
    intro q hq
    exact (mem_ret_timeMaximalSquaresBL_iff hQ q).mp (hsub q (mem_toFset.mp hq))
  refine ⟨hZmax, hZmax.trans (maximalSquares_subset i j _), hZcov, fun Z' hZ' hZ'cov ↦ ?_⟩
  calc (toFset (oneCornerGreedyLoop (timeMaximalSquaresBL Q).ret S.length S).ret).card
      ≤ (oneCornerGreedyLoop (timeMaximalSquaresBL Q).ret S.length S).ret.length :=
        card_toFset_le _
    _ ≤ minSetCoverSize (toFset S) (toFset Q) := hlen
    _ ≤ Z'.card := minSetCoverSize_le hZ' hZ'cov

/-- Quadratic time bound for `oneCornerGreedyBL`. -/
theorem oneCornerGreedyBL_time_le (S : List (Point 2)) (Q : List UnitSquare) :
    (oneCornerGreedyBL S Q).time ≤ 4 * (S.length + Q.length + 1) ^ 2 := by
  unfold oneCornerGreedyBL
  simp only [TimeM.time_bind]
  have h1 := time_timeMaximalSquaresBL_le Q
  have h2 := oneCornerGreedyLoop_time_le (timeMaximalSquaresBL Q).ret S.length S
  have hlen : (timeMaximalSquaresBL Q).ret.length ≤ Q.length := by
    unfold timeMaximalSquaresBL
    rw [ret_timeFilter]
    exact List.length_filter_le _ _
  nlinarith

/-- Step-counted one-corner greedy algorithm for any corner `k : Fin 4` of cell `(i, j)` via
reflection symmetry. -/
noncomputable def oneCornerGreedy (i j : ℤ) (k : Fin 4) (S : List (Point 2))
    (Q : List UnitSquare) : TimeM ℕ (List UnitSquare) := do
  let Sref ← timeMap (fun p ↦ pure (reflectPt i j k p)) S
  let Qref ← timeMap (fun q ↦ pure (reflectSq i j k q)) Q
  let Zref ← oneCornerGreedyBL Sref Qref
  timeMap (fun q ↦ pure (reflectSq i j k q)) Zref

/-- Correctness of `oneCornerGreedy` for any corner `k : Fin 4`. -/
theorem oneCornerGreedy_spec {i j : ℤ} (k : Fin 4) {S : List (Point 2)} {Q : List UnitSquare}
    (hS : ∀ p ∈ S, p ∈ closedGridCell i j)
    (hQ : ∀ q ∈ Q, cellCorner i j k ∈ q)
    (hcov : IsSetCover (toFset S) (toFset Q)) :
    toFset (oneCornerGreedy i j k S Q).ret ⊆ maximalSquares i j (toFset Q) ∧
    IsMinSetCover (toFset S) (toFset Q) (toFset (oneCornerGreedy i j k S Q).ret) := by
  classical
  let fP := reflectPt i j k
  let fQ := reflectSq i j k
  have hfQ_inv : Function.Involutive fQ := reflectSq_involutive i j k
  unfold oneCornerGreedy
  simp only [TimeM.ret_bind, ret_timeMap, TimeM.ret_pure]
  have hSref : ∀ p ∈ S.map fP, p ∈ closedGridCell i j := by
    intro p hp
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    exact (reflectPt_mem_closedGridCell_iff i j k p₀).mpr (hS p₀ hp₀)
  have hQref : ∀ q ∈ Q.map fQ, mkPt2 i j ∈ q := by
    intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    exact (mem_bl_reflectSq_iff i j k q₀).mpr (hQ q₀ hq₀)
  have hcov_ref : IsSetCover (toFset (S.map fP)) (toFset (Q.map fQ)) := by
    intro p' hp'
    obtain ⟨p, hpS, rfl⟩ := List.mem_map.mp (mem_toFset.mp hp')
    obtain ⟨q, hqQ, hpq⟩ := hcov p (mem_toFset.mpr hpS)
    exact ⟨fQ q, mem_toFset.mpr (List.mem_map_of_mem (mem_toFset.mp hqQ)),
      (reflectPt_mem_reflectSq_iff i j k p q).mpr hpq⟩
  obtain ⟨hmax_ref, hmin_ref⟩ := oneCornerGreedyBL_spec hSref hQref hcov_ref
  set Zref := (oneCornerGreedyBL (S.map fP) (Q.map fQ)).ret
  have hZ_eq : toFset (Zref.map fQ) = (toFset Zref).image fQ := by
    ext q; simp
  rw [hZ_eq]
  have hQref_eq : toFset (Q.map fQ) = (toFset Q).image fQ := by
    ext q; simp
  have hSref_eq : toFset (S.map fP) = (toFset S).image fP := by
    ext p; simp
  rw [hQref_eq] at hmax_ref hmin_ref
  rw [hSref_eq] at hmin_ref
  have hZmax : (toFset Zref).image fQ ⊆ maximalSquares i j (toFset Q) := by
    intro q hq
    obtain ⟨r, hrZ, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hrQ, hrmax⟩ := mem_maximalSquares_iff.mp (hmax_ref hrZ)
    obtain ⟨q₀, hq₀Q, hq₀eq⟩ := Finset.mem_image.mp hrQ
    have hqeq : fQ r = q₀ := by rw [← hq₀eq, hfQ_inv q₀]
    rw [hqeq]
    refine mem_maximalSquares_iff.mpr ⟨hq₀Q, fun u huQ hdom ↦ ?_⟩
    have hdom_ref : DominatesOnCell i j r (fQ u) := by
      intro z ⟨hz1, hz2⟩
      have h1 : reflectPt i j k z ∈ q₀ := by
        have hqr : reflectSq i j k q₀ = r := hq₀eq
        exact (reflectPt_mem_reflectSq_iff i j k (reflectPt i j k z) q₀).mp
          (by simpa [reflectPt_involutive i j k z, hqr] using hz1)
      have h2 := hdom ⟨h1, (reflectPt_mem_closedGridCell_iff i j k z).mpr hz2⟩
      exact ⟨by simpa [fQ, reflectPt_involutive i j k z] using
        (reflectPt_mem_reflectSq_iff i j k (reflectPt i j k z) u).mpr h2.1, hz2⟩
    have heq := hrmax (fQ u) (Finset.mem_image_of_mem fQ huQ) hdom_ref
    rw [← hq₀eq] at heq
    exact hfQ_inv.injective heq
  refine ⟨hZmax, hZmax.trans (maximalSquares_subset i j _), ?_, fun Z' hZ'Q hZ'cov ↦ ?_⟩
  · intro p hp
    obtain ⟨r, hrZ, hpr⟩ := hmin_ref.2.1 (fP p) (Finset.mem_image_of_mem fP hp)
    exact ⟨fQ r, Finset.mem_image_of_mem fQ hrZ,
      (reflectPt_mem_reflectSq_iff i j k p (fQ r)).mp (by simpa [fQ, hfQ_inv r] using hpr)⟩
  · have hZ'ref_cov : IsSetCover ((toFset S).image fP) (Z'.image fQ) := by
      intro p' hp'
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨q, hqZ', hpq⟩ := hZ'cov p hpS
      exact ⟨fQ q, Finset.mem_image_of_mem fQ hqZ',
        (reflectPt_mem_reflectSq_iff i j k p q).mpr hpq⟩
    calc ((toFset Zref).image fQ).card = (toFset Zref).card :=
          Finset.card_image_of_injective _ hfQ_inv.injective
      _ ≤ (Z'.image fQ).card := hmin_ref.2.2 _ (Finset.image_subset_image hZ'Q) hZ'ref_cov
      _ = Z'.card := Finset.card_image_of_injective _ hfQ_inv.injective

/-- Quadratic time bound for `oneCornerGreedy`. -/
theorem oneCornerGreedy_time_le (i j : ℤ) (k : Fin 4) (S : List (Point 2))
    (Q : List UnitSquare) :
    (oneCornerGreedy i j k S Q).time ≤ 6 * (S.length + Q.length + 1) ^ 2 := by
  unfold oneCornerGreedy
  simp only [TimeM.time_bind]
  have h1 := time_timeMap_le (fun p ↦ (pure (reflectPt i j k p) : TimeM ℕ (Point 2))) S 0
    (fun _ _ ↦ by simp)
  have h2 := time_timeMap_le (fun q ↦ (pure (reflectSq i j k q) : TimeM ℕ UnitSquare)) Q 0
    (fun _ _ ↦ by simp)
  have h3 := oneCornerGreedyBL_time_le (S.map (reflectPt i j k)) (Q.map (reflectSq i j k))
  simp only [List.length_map] at h3
  have hlen_z : (oneCornerGreedyBL (S.map (reflectPt i j k))
      (Q.map (reflectSq i j k))).ret.length ≤ S.length := by
    have hloop_len : ∀ (Qm : List UnitSquare) (fuel : ℕ) (L : List (Point 2)),
        (oneCornerGreedyLoop Qm fuel L).ret.length ≤ fuel := by
      intro Qm fuel
      induction fuel with
      | zero => intro L; simp [oneCornerGreedyLoop]
      | succ fuel ih =>
        intro L
        cases L with
        | nil => simp [oneCornerGreedyLoop]
        | cons p₀ Lr =>
          unfold oneCornerGreedyLoop
          simp only [TimeM.ret_bind]
          cases (timeBestSquareY (timeRightmost p₀ Lr).ret Qm).ret with
          | none => simp
          | some q =>
            simp only [TimeM.ret_bind, ret_tickRet, List.length_cons]
            exact Nat.succ_le_succ (ih _)
    unfold oneCornerGreedyBL
    simp only [TimeM.ret_bind]
    simpa [List.length_map] using hloop_len _ (S.map (reflectPt i j k)).length _
  have h4 := time_timeMap_le (fun q ↦ (pure (reflectSq i j k q) : TimeM ℕ UnitSquare))
    (oneCornerGreedyBL (S.map (reflectPt i j k)) (Q.map (reflectSq i j k))).ret 0
    (fun _ _ ↦ by simp)
  simp only [ret_timeMap, TimeM.ret_pure] at h3 h4 ⊢
  nlinarith

end Papers.arxiv_2305_03985
