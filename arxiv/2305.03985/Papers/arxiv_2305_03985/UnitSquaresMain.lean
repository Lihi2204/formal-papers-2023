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

public import Papers.arxiv_2305_03985.UnitSquaresMWU
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.4 (Part 3) & Theorem 1.2: Global Polynomial-Time Algorithm for Unit Squares

This module combines the two-sided MWU LP solver (`UnitSquaresMWU.lean`), the one-corner greedy
rounding (`UnitSquaresGreedy.lean`), and the grid decomposition (`UnitSquares.lean`) to prove
**Theorem 1.2** (`\label{thm-square}`, `main.tex:145-147`):

* `mmgscUnitSquaresCellAlg`: per-cell `72`-approximation algorithm running in `O(n^5)` steps.
* `mmgscUnitSquaresAlg`: global `648`-approximation algorithm running in `O(n^6)` steps.
* `thm_square`: existential polynomial-time constant-approximation statement for generalized MMGSC
  with unit squares under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

private theorem ret_foldl_and'' {α : Type} (p : α → Bool) (acc : Bool) (l : List α) :
    l.foldl (fun b a ↦ b && p a) acc = (acc && l.all p) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

/-! ### Per-Cell Polynomial-Time `72`-Approximation Algorithm -/

/-- Step-counted computation of a corner `k : Fin 4` maximizing the fractional coverage of `p`
among the four corner sublists `(Q0, Q1, Q2, Q3)`. -/
private noncomputable def timeBestCorner4 (Q0 Q1 Q2 Q3 : List UnitSquare) (x : UnitSquare → ℝ)
    (p : Point 2) : TimeM ℕ (Fin 4) := by
  classical
  exact do
    let v0 ← timeSumR (fun q ↦ if p ∈ q then x q else 0) Q0
    let v1 ← timeSumR (fun q ↦ if p ∈ q then x q else 0) Q1
    let v2 ← timeSumR (fun q ↦ if p ∈ q then x q else 0) Q2
    let v3 ← timeSumR (fun q ↦ if p ∈ q then x q else 0) Q3
    let (k01, v01) : Fin 4 × ℝ := if v0 ≥ v1 then (0, v0) else (1, v1)
    let (k23, v23) : Fin 4 × ℝ := if v2 ≥ v3 then (2, v2) else (3, v3)
    tickRet (if v01 ≥ v23 then k01 else k23)

private theorem timeBestCorner4_spec {Q0 Q1 Q2 Q3 : List UnitSquare}
    (h0 : Q0.Nodup) (h1 : Q1.Nodup) (h2 : Q2.Nodup) (h3 : Q3.Nodup)
    (x : UnitSquare → ℝ) (p : Point 2) :
    let Qk : Fin 4 → Finset UnitSquare := fun k ↦ match k with
      | 0 => toFset Q0 | 1 => toFset Q1 | 2 => toFset Q2 | 3 => toFset Q3
    ∀ k : Fin 4, fracPointMemb p (Qk k) x ≤
      fracPointMemb p (Qk (timeBestCorner4 Q0 Q1 Q2 Q3 x p).ret) x := by
  classical
  intro Qk
  have hsum : ∀ (L : List UnitSquare), L.Nodup →
      (L.map fun q ↦ if p ∈ q then x q else 0).sum = fracPointMemb p (toFset L) x := by
    intro L hnd
    rw [toFset_eq_toFinset, ← List.sum_toFinset _ hnd, fracPointMemb_eq_sum, Finset.sum_filter]
  unfold timeBestCorner4
  simp only [TimeM.ret_bind, ret_timeSumR, ret_tickRet]
  rw [hsum Q0 h0, hsum Q1 h1, hsum Q2 h2, hsum Q3 h3]
  set v0 := fracPointMemb p (toFset Q0) x
  set v1 := fracPointMemb p (toFset Q1) x
  set v2 := fracPointMemb p (toFset Q2) x
  set v3 := fracPointMemb p (toFset Q3) x
  intro k
  fin_cases k <;>
  · split_ifs <;> simp only [Qk] <;> linarith

private theorem timeBestCorner4_time_le (Q0 Q1 Q2 Q3 : List UnitSquare) (x : UnitSquare → ℝ)
    (p : Point 2) :
    (timeBestCorner4 Q0 Q1 Q2 Q3 x p).time ≤
      2 * (Q0.length + Q1.length + Q2.length + Q3.length) + 4 := by
  classical
  unfold timeBestCorner4
  simp only [TimeM.time_bind, time_tickRet]
  have h0 := time_timeSumR_le (fun q ↦ if p ∈ q then x q else 0) Q0
  have h1 := time_timeSumR_le (fun q ↦ if p ∈ q then x q else 0) Q1
  have h2 := time_timeSumR_le (fun q ↦ if p ∈ q then x q else 0) Q2
  have h3 := time_timeSumR_le (fun q ↦ if p ∈ q then x q else 0) Q3
  omega

private noncomputable def filterAvoidPts (S' : List (Point 2)) (Q : List UnitSquare) :
    TimeM ℕ (List UnitSquare) :=
  timeFilter (fun q ↦
    timeFoldl (fun ok p' ↦ by classical exact tickRet (ok && decide (p' ∉ q))) true S') Q

private theorem time_filterAvoidPts_le (S' : List (Point 2)) (Q : List UnitSquare) :
    (filterAvoidPts S' Q).time ≤ Q.length * (2 * S'.length + 1) :=
  time_timeFilter_le _ Q (2 * S'.length) fun _ _ ↦
    (time_timeFoldl_le _ true S' 1 (fun _ _ _ ↦ by classical simp)).trans (by omega)

private theorem length_filterAvoidPts_le (S' : List (Point 2)) (Q : List UnitSquare) :
    (filterAvoidPts S' Q).ret.length ≤ Q.length := by
  unfold filterAvoidPts; rw [ret_timeFilter]; exact List.length_filter_le _ _

private noncomputable def filterUncovered (Q0 : List UnitSquare) (S : List (Point 2)) :
    TimeM ℕ (List (Point 2)) :=
  timeFilter (fun p ↦
    timeFoldl (fun uncov q ↦ by classical exact tickRet (uncov && decide (p ∉ q))) true Q0) S

private theorem time_filterUncovered_le (Q0 : List UnitSquare) (S : List (Point 2)) :
    (filterUncovered Q0 S).time ≤ S.length * (2 * Q0.length + 1) :=
  time_timeFilter_le _ S (2 * Q0.length) fun _ _ ↦
    (time_timeFoldl_le _ true Q0 1 (fun _ _ _ ↦ by classical simp)).trans (by omega)

/-- Per-cell step-counted polynomial-time `72`-approximation algorithm for unit squares
on deduplicated lists `(S, S', Q)` inside cell `(i, j)`. -/
noncomputable def mmgscUnitSquaresCellAlg (i j : ℤ) (S S' : List (Point 2))
    (Q : List UnitSquare) : TimeM ℕ (List UnitSquare) := do
  let Q0 ← filterAvoidPts S' Q
  let Srem ← filterUncovered Q0 S
  if Srem.isEmpty then
    return Q0
  else
    let res ← mwuSearchM S S' Q 1 Q.length
    match res with
    | none => return Q
    | some (_, x) => do
      let Qc0 ← timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = 0))) Q
      let Qc1 ← timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = 1))) Q
      let Qc2 ← timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = 2))) Q
      let Qc3 ← timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = 3))) Q
      let tagged ← timeMap (fun p ↦ do
        let k ← timeBestCorner4 Qc0 Qc1 Qc2 Qc3 x p
        return (p, k)) S
      let Sc0 ← timeMap (fun pk ↦ pure pk.1)
        (← timeFilter (fun pk ↦ tickRet (decide (pk.2 = 0))) tagged)
      let Sc1 ← timeMap (fun pk ↦ pure pk.1)
        (← timeFilter (fun pk ↦ tickRet (decide (pk.2 = 1))) tagged)
      let Sc2 ← timeMap (fun pk ↦ pure pk.1)
        (← timeFilter (fun pk ↦ tickRet (decide (pk.2 = 2))) tagged)
      let Sc3 ← timeMap (fun pk ↦ pure pk.1)
        (← timeFilter (fun pk ↦ tickRet (decide (pk.2 = 3))) tagged)
      let Z0 ← oneCornerGreedy i j 0 Sc0 Qc0
      let Z1 ← oneCornerGreedy i j 1 Sc1 Qc1
      let Z2 ← oneCornerGreedy i j 2 Sc2 Qc2
      let Z3 ← oneCornerGreedy i j 3 Sc3 Qc3
      return Z0 ++ Z1 ++ Z2 ++ Z3

/-- Correctness and `72`-approximation guarantee for `mmgscUnitSquaresCellAlg`. -/
theorem mmgscUnitSquaresCellAlg_spec {i j : ℤ} {S S' : List (Point 2)} {Q : List UnitSquare}
    (hSnd : S.Nodup) (hS'nd : S'.Nodup) (hQnd : Q.Nodup)
    (hS : ∀ p ∈ S, p ∈ gridCell i j)
    (hQ : ∀ q ∈ Q, ((q : Set (Point 2)) ∩ gridCell i j).Nonempty)
    (hcov : IsSetCover (toFset S) (toFset Q)) :
    toFset (mmgscUnitSquaresCellAlg i j S S' Q).ret ⊆ toFset Q ∧
    IsSetCover (toFset S) (toFset (mmgscUnitSquaresCellAlg i j S S' Q).ret) ∧
    memb (toFset S') (toFset (mmgscUnitSquaresCellAlg i j S S' Q).ret) ≤
      72 * mmgscOpt (toFset S) (toFset S') (toFset Q) := by
  classical
  unfold mmgscUnitSquaresCellAlg filterAvoidPts filterUncovered
  simp only [TimeM.ret_bind, ret_timeFilter, ret_timeFoldl, ret_tickRet]
  set Q0 := Q.filter (fun q ↦ S'.foldl (fun ok p' ↦ ok && decide (p' ∉ q)) true)
  set Srem := S.filter (fun p ↦ Q0.foldl (fun uncov q ↦ uncov && decide (p ∉ q)) true)
  have hQ0_mem : ∀ q, q ∈ Q0 ↔ q ∈ Q ∧ ∀ p' ∈ S', p' ∉ q := by
    intro q
    simp only [Q0, List.mem_filter, ret_foldl_and'', Bool.true_and, List.all_eq_true,
      decide_eq_true_eq]
  have hSrem_mem : ∀ p, p ∈ Srem ↔ p ∈ S ∧ ∀ q ∈ Q0, p ∉ q := by
    intro p
    simp only [Srem, List.mem_filter, ret_foldl_and'', Bool.true_and, List.all_eq_true,
      decide_eq_true_eq]
  by_cases hSem : Srem.isEmpty = true
  · simp only [hSem, ↓reduceIte, TimeM.ret_pure]
    have hSrem_nil : Srem = [] := List.isEmpty_iff.mp hSem
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      exact mem_toFset.mpr ((hQ0_mem q).mp (mem_toFset.mp hq)).1
    · intro p hp
      have hpnot : p ∉ Srem := by rw [hSrem_nil]; simp
      have hex : ∃ q ∈ Q0, p ∈ q := by
        by_contra hno
        push Not at hno
        exact hpnot ((hSrem_mem p).mpr ⟨mem_toFset.mp hp, hno⟩)
      obtain ⟨q, hq0, hpq⟩ := hex
      exact ⟨q, mem_toFset.mpr hq0, hpq⟩
    · have hm0 : memb (toFset S') (toFset Q0) = 0 := by
        rw [memb_eq_sup]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun p' hp' ↦ ?_)
        have h0 : pointMemb p' (toFset Q0) = 0 := by
          rw [pointMemb_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q hq0
          exact ((hQ0_mem q).mp (mem_toFset.mp hq0)).2 p' (mem_toFset.mp hp')
        omega
      rw [hm0]
      exact Nat.zero_le _
  · have hSemF : Srem.isEmpty = false := Bool.eq_false_iff.mpr hSem
    simp only [hSemF, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
    have hSrem_ne : Srem ≠ [] := fun h ↦ hSem (List.isEmpty_iff.mpr h)
    have hopt_pos : 1 ≤ mmgscOpt (toFset S) (toFset S') (toFset Q) := by
      by_contra h0
      have hopt0 : mmgscOpt (toFset S) (toFset S') (toFset Q) = 0 := by omega
      obtain ⟨Z, hZQ, hZcov, hZmemb⟩ := exists_mmgscOpt (S' := toFset S') hcov
      rw [hopt0] at hZmemb
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil Srem hSrem_ne
      obtain ⟨hpS, hpNoQ0⟩ := (hSrem_mem p).mp hp
      obtain ⟨q, hqZ, hpq⟩ := hZcov p (mem_toFset.mpr hpS)
      have hq0 : q ∈ Q0 := by
        refine (hQ0_mem q).mpr ⟨mem_toFset.mp (hZQ hqZ), fun p' hp' hp'q ↦ ?_⟩
        have hpm : 1 ≤ pointMemb p' Z := by
          rw [pointMemb_eq_card_filter]
          exact Finset.one_le_card.mpr ⟨q, Finset.mem_filter.mpr ⟨hqZ, hp'q⟩⟩
        have := pointMemb_le_memb (mem_toFset.mpr hp') (Z := Z)
        omega
      exact hpNoQ0 q hq0 hpq
    have hopt_lt : mmgscOpt (toFset S) (toFset S') (toFset Q) < 1 + Q.length := by
      have hle1 : mmgscOpt (toFset S) (toFset S') (toFset Q) ≤ memb (toFset S') (toFset Q) :=
        mmgscOpt_le subset_rfl hcov
      have hle2 : memb (toFset S') (toFset Q) ≤ (toFset Q).card := by
        rw [memb_eq_sup]
        exact Finset.sup_le fun p' _ ↦ by
          rw [pointMemb_eq_card_filter]
          exact Finset.card_filter_le _ _
      have hle3 : (toFset Q).card ≤ Q.length := card_toFset_le Q
      omega
    obtain ⟨M, x, hsearch, hM1, hMle, hxfrac, hxfm⟩ :=
      mwuSearchM_spec hSnd hS'nd hcov Q.length 1 le_rfl hopt_pos hopt_lt
    rw [hsearch]
    simp only [TimeM.ret_bind, ret_timeFilter, ret_timeMap, ret_tickRet, TimeM.ret_pure]
    let Qcl : Fin 4 → List UnitSquare := fun k ↦
      Q.filter (fun q ↦ decide (cornerIndex i j q = k))
    have hQcl_nd : ∀ k : Fin 4, (Qcl k).Nodup := fun k ↦ hQnd.filter _
    have hQcl_fin : ∀ k : Fin 4, toFset (Qcl k) = cornerSquares (toFset Q) i j k := by
      intro k
      ext q
      simp [Qcl, mem_cornerSquares_iff]
    let bestK : Point 2 → Fin 4 := fun p ↦ (timeBestCorner4 (Qcl 0) (Qcl 1) (Qcl 2) (Qcl 3) x p).ret
    let Scl : Fin 4 → List (Point 2) := fun k ↦
      ((S.map fun p ↦ (p, bestK p)).filter fun pk ↦ decide (pk.2 = k)).map Prod.fst
    have hScl_mem : ∀ k p, p ∈ Scl k ↔ p ∈ S ∧ bestK p = k := by
      intro k p
      simp only [Scl, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨p', k'⟩, ⟨⟨p'', hp'', heq⟩, rfl⟩, rfl⟩
        cases heq
        exact ⟨hp'', rfl⟩
      · rintro ⟨hpS, rfl⟩
        exact ⟨(p, bestK p), ⟨⟨p, hpS, rfl⟩, rfl⟩, rfl⟩
    have hcorner_bound : ∀ k : Fin 4,
        let Zk := toFset (oneCornerGreedy i j k (Scl k) (Qcl k)).ret
        Zk ⊆ cornerSquares (toFset Q) i j k ∧
        IsSetCover (toFset (Scl k)) Zk ∧
        (memb (toFset S') Zk : ℝ) ≤ 16 * (M : ℝ) + 2 := by
      intro k
      have hScl_cl : ∀ p ∈ Scl k, p ∈ closedGridCell i j := fun p hp ↦
        gridCell_subset_closedGridCell i j (hS p ((hScl_mem k p).mp hp).1)
      have hQcl_corner : ∀ q ∈ Qcl k, cellCorner i j k ∈ q := by
        intro q hq
        have hq' := (hQcl_fin k ▸ mem_toFset.mpr hq)
        obtain ⟨hqQ, hidx⟩ := mem_cornerSquares_iff.mp hq'
        rw [← hidx]
        obtain ⟨r, hrq, hrc⟩ := hQ q (mem_toFset.mp hqQ)
        exact cellCorner_cornerIndex_mem (unitSquare_contains_corner_of_inter_closedGridCell
          ⟨r, hrq, gridCell_subset_closedGridCell i j hrc⟩)
      have hfrac_k : IsFracSetCover (toFset (Scl k)) (toFset (Qcl k))
          (fun q ↦ min (4 * x q) 1) := by
        refine ⟨fun q hq ↦ ?_, fun p hp ↦ ?_⟩
        · have hqQ : q ∈ toFset Q := cornerSquares_subset (toFset Q) i j k (hQcl_fin k ▸ hq)
          have hnn := (hxfrac.1 q hqQ).1
          exact ⟨le_min (by linarith) zero_le_one, min_le_right _ _⟩
        · obtain ⟨hpS, hbk⟩ := (hScl_mem k p).mp (mem_toFset.mp hp)
          have hquarter : (1 / 4 : ℝ) ≤ fracPointMemb p (cornerSquares (toFset Q) i j k) x := by
            have hsum4 : ∑ l : Fin 4, fracPointMemb p (cornerSquares (toFset Q) i j l) x =
                fracPointMemb p (toFset Q) x := by
              rw [fracPointMemb_eq_sum]
              have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4))
                  (fun l ↦ cornerSquares (toFset Q) i j l) := by
                intro l₁ _ l₂ _ hne
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro q hq1 hq2
                exact hne ((mem_cornerSquares_iff.mp hq1).2.symm.trans
                  (mem_cornerSquares_iff.mp hq2).2)
              have hfilt : (toFset Q).filter (fun q ↦ p ∈ q) =
                  (Finset.univ : Finset (Fin 4)).biUnion
                    (fun l ↦ (cornerSquares (toFset Q) i j l).filter (fun q ↦ p ∈ q)) := by
                ext q
                simp [mem_cornerSquares_iff]
              rw [hfilt, Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun l _ ↦ fracPointMemb_eq_sum _ _ _
              · intro l₁ _ l₂ _ hne
                exact Finset.disjoint_filter_filter
                  (hdisj (Finset.mem_univ l₁) (Finset.mem_univ l₂) hne)
            have hmax : ∀ l : Fin 4,
                fracPointMemb p (cornerSquares (toFset Q) i j l) x ≤
                fracPointMemb p (cornerSquares (toFset Q) i j k) x := by
              intro l
              have hbc :=
                timeBestCorner4_spec (hQcl_nd 0) (hQcl_nd 1) (hQcl_nd 2) (hQcl_nd 3) x p l
              have hQeq : ∀ m : Fin 4, (match m with
                  | 0 => toFset (Qcl 0) | 1 => toFset (Qcl 1)
                  | 2 => toFset (Qcl 2) | 3 => toFset (Qcl 3)) =
                  cornerSquares (toFset Q) i j m := by
                intro m; fin_cases m <;> exact hQcl_fin _
              have h1 : fracPointMemb p (cornerSquares (toFset Q) i j l) x ≤
                  fracPointMemb p (cornerSquares (toFset Q) i j (bestK p)) x := by
                simpa [hQeq, bestK] using hbc
              rwa [hbk] at h1
            have hle4 : fracPointMemb p (toFset Q) x ≤
                4 * fracPointMemb p (cornerSquares (toFset Q) i j k) x := by
              calc fracPointMemb p (toFset Q) x
                  = ∑ l : Fin 4, fracPointMemb p (cornerSquares (toFset Q) i j l) x := hsum4.symm
                _ ≤ ∑ _l : Fin 4, fracPointMemb p (cornerSquares (toFset Q) i j k) x :=
                    Finset.sum_le_sum fun l _ ↦ hmax l
                _ = 4 * fracPointMemb p (cornerSquares (toFset Q) i j k) x := by simp
            linarith [hxfrac.2 p (mem_toFset.mpr hpS)]
          rw [hQcl_fin k]
          by_cases hex1 : ∃ q ∈ cornerSquares (toFset Q) i j k, p ∈ q ∧ 1 ≤ 4 * x q
          · obtain ⟨q, hqk, hpq, h4q⟩ := hex1
            rw [fracPointMemb_eq_sum]
            have hmem : q ∈ (cornerSquares (toFset Q) i j k).filter (fun r ↦ p ∈ r) :=
              Finset.mem_filter.mpr ⟨hqk, hpq⟩
            have hle := Finset.single_le_sum (f := fun r ↦ min (4 * x r) 1)
              (fun r hr ↦ by
                have hrQ := cornerSquares_subset (toFset Q) i j k (Finset.mem_filter.mp hr).1
                exact le_min (by linarith [(hxfrac.1 r hrQ).1]) zero_le_one) hmem
            rw [min_eq_right h4q] at hle
            exact hle
          · push Not at hex1
            rw [fracPointMemb_eq_sum]
            have hsum_eq : ∑ q ∈ cornerSquares (toFset Q) i j k with p ∈ q, min (4 * x q) 1 =
                4 * fracPointMemb p (cornerSquares (toFset Q) i j k) x := by
              rw [fracPointMemb_eq_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q hq ↦ ?_
              obtain ⟨hqk, hpq⟩ := Finset.mem_filter.mp hq
              exact min_eq_left (hex1 q hqk hpq).le
            rw [hsum_eq]
            linarith
      have hcov_k : IsSetCover (toFset (Scl k)) (toFset (Qcl k)) := by
        intro p hp
        by_contra hnone
        push Not at hnone
        have h0 : fracPointMemb p (toFset (Qcl k)) (fun q ↦ min (4 * x q) 1) = 0 := by
          rw [fracPointMemb_eq_sum]
          refine Finset.sum_eq_zero fun q hq ↦ ?_
          obtain ⟨hqk, hpq⟩ := Finset.mem_filter.mp hq
          exact (hnone q hqk hpq).elim
        linarith [hfrac_k.2 p hp]
      obtain ⟨hZmax, hZmin⟩ := oneCornerGreedy_spec k hScl_cl hQcl_corner hcov_k
      have hbound := lem_onecorner_add_two_corner k (S' := toFset S')
        (fun p hp ↦ hScl_cl p (mem_toFset.mp hp))
        (fun q hq ↦ hQcl_corner q (mem_toFset.mp hq))
        hZmin hZmax hfrac_k
      have hfm_le : fracMemb (toFset S') (toFset (Qcl k)) (fun q ↦ min (4 * x q) 1) ≤
          4 * fracMemb (toFset S') (toFset Q) x := by
        rw [fracMemb_le_iff
          (mul_nonneg (by norm_num) (fracMemb_nonneg fun q hq ↦ (hxfrac.1 q hq).1))]
        intro p' hp'
        rw [fracPointMemb_eq_sum]
        have hle1 : ∑ q ∈ toFset (Qcl k) with p' ∈ q, min (4 * x q) 1 ≤
            ∑ q ∈ toFset (Qcl k) with p' ∈ q, 4 * x q :=
          Finset.sum_le_sum fun q _ ↦ min_le_left _ _
        have hsub : (toFset (Qcl k)).filter (fun q ↦ p' ∈ q) ⊆
            (toFset Q).filter (fun q ↦ p' ∈ q) := by
          intro q hq
          obtain ⟨hqk, hp'q⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr
            ⟨cornerSquares_subset (toFset Q) i j k (hQcl_fin k ▸ hqk), hp'q⟩
        have hle2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun q ↦ 4 * x q)
          fun q hq _ ↦ by linarith [(hxfrac.1 q (Finset.mem_filter.mp hq).1).1]
        have h4 : ∑ q ∈ toFset Q with p' ∈ q, 4 * x q = 4 * fracPointMemb p' (toFset Q) x := by
          rw [fracPointMemb_eq_sum, Finset.mul_sum]
        have hpm := fracPointMemb_le_fracMemb (R := toFset Q) (x := x) hp'
        linarith
      refine ⟨hQcl_fin k ▸ hZmin.1, hZmin.2.1, ?_⟩
      linarith
    let Zk : Fin 4 → Finset UnitSquare := fun k ↦
      toFset (oneCornerGreedy i j k (Scl k) (Qcl k)).ret
    have hZ_eq : toFset ((oneCornerGreedy i j 0 (Scl 0) (Qcl 0)).ret ++
        (oneCornerGreedy i j 1 (Scl 1) (Qcl 1)).ret ++
        (oneCornerGreedy i j 2 (Scl 2) (Qcl 2)).ret ++
        (oneCornerGreedy i j 3 (Scl 3) (Qcl 3)).ret) =
        Finset.univ.biUnion Zk := by
      ext q
      simp only [toFset_append, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Zk]
      constructor
      · rintro (((h | h) | h) | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
        · exact ⟨3, h⟩
      · rintro ⟨k, hk⟩
        fin_cases k <;> tauto
    change toFset ((oneCornerGreedy i j 0 (Scl 0) (Qcl 0)).ret ++
        (oneCornerGreedy i j 1 (Scl 1) (Qcl 1)).ret ++
        (oneCornerGreedy i j 2 (Scl 2) (Qcl 2)).ret ++
        (oneCornerGreedy i j 3 (Scl 3) (Qcl 3)).ret) ⊆ toFset Q ∧ _
    rw [hZ_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨k, _, hqk⟩ := Finset.mem_biUnion.mp hq
      exact cornerSquares_subset (toFset Q) i j k ((hcorner_bound k).1 hqk)
    · intro p hp
      let k := bestK p
      have hpSk : p ∈ toFset (Scl k) :=
        mem_toFset.mpr ((hScl_mem k p).mpr ⟨mem_toFset.mp hp, rfl⟩)
      obtain ⟨q, hqk, hpq⟩ := (hcorner_bound k).2.1 p hpSk
      exact ⟨q, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hqk⟩, hpq⟩
    · have hreal : (memb (toFset S') (Finset.univ.biUnion Zk) : ℝ) ≤ 64 * (M : ℝ) + 8 := by
        have hsum_nat := memb_biUnion_le (toFset S') Finset.univ Zk
        have hsum_real : (memb (toFset S') (Finset.univ.biUnion Zk) : ℝ) ≤
            ∑ k : Fin 4, (memb (toFset S') (Zk k) : ℝ) := by exact_mod_cast hsum_nat
        calc (memb (toFset S') (Finset.univ.biUnion Zk) : ℝ)
            ≤ ∑ k : Fin 4, (memb (toFset S') (Zk k) : ℝ) := hsum_real
          _ ≤ ∑ _k : Fin 4, (16 * (M : ℝ) + 2) :=
              Finset.sum_le_sum fun k _ ↦ (hcorner_bound k).2.2
          _ = 64 * (M : ℝ) + 8 := by simp; ring
      have hnat : memb (toFset S') (Finset.univ.biUnion Zk) ≤ 64 * M + 8 := by exact_mod_cast hreal
      omega

/-- Polynomial `O(n^5)` time bound for `mmgscUnitSquaresCellAlg`. -/
theorem mmgscUnitSquaresCellAlg_time_le (i j : ℤ) (S S' : List (Point 2)) (Q : List UnitSquare) :
    (mmgscUnitSquaresCellAlg i j S S' Q).time ≤
      110 * (S.length + S'.length + Q.length + 1) ^ 5 := by
  unfold mmgscUnitSquaresCellAlg
  simp only [TimeM.time_bind]
  set N := S.length + S'.length + Q.length + 1
  have hN1 : 1 ≤ N := by omega
  have hN25 : N ^ 2 ≤ N ^ 5 := by
    have h1 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
    calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
      _ ≤ N ^ 2 * N ^ 3 := Nat.mul_le_mul_left _ h1
      _ = N ^ 5 := by ring
  have hQ0 := time_filterAvoidPts_le S' Q
  set Q0 := (filterAvoidPts S' Q).ret
  have hQ0_len : Q0.length ≤ Q.length := length_filterAvoidPts_le S' Q
  have hSrem := time_filterUncovered_le Q0 S
  have hpre : Q.length * (2 * S'.length + 1) + S.length * (2 * Q0.length + 1) ≤ 6 * N ^ 2 := by
    have : Q0.length ≤ N := by omega
    have : Q.length ≤ N := by omega
    have : S.length ≤ N := by omega
    have : S'.length ≤ N := by omega
    nlinarith
  split_ifs
  · simp only [TimeM.time_pure]
    omega
  · simp only [TimeM.time_bind]
    have hsearch := mwuSearchM_time_le S S' Q Q.length 1
    have hsearch' : (mwuSearchM S S' Q 1 Q.length).time ≤ 40 * N ^ 5 := by
      calc (mwuSearchM S S' Q 1 Q.length).time
          ≤ Q.length * (40 * N ^ 4) := hsearch
        _ ≤ N * (40 * N ^ 4) := Nat.mul_le_mul_right _ (by omega)
        _ = 40 * N ^ 5 := by ring
    cases (mwuSearchM S S' Q 1 Q.length).ret with
    | none =>
      simp only [TimeM.time_pure]
      omega
    | some Mx =>
      simp only [TimeM.time_bind, TimeM.time_pure]
      have hQc : ∀ k : Fin 4,
          (timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = k))) Q).time ≤
            2 * Q.length := fun k ↦ by
        refine (time_timeFilter_le _ Q 1 (fun _ _ ↦ by simp)).trans ?_
        omega
      have hQc_len : ∀ k : Fin 4,
          ((timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = k))) Q).ret).length ≤
            Q.length := fun k ↦ by
        rw [ret_timeFilter]; exact List.length_filter_le _ _
      set Qc0 := (timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = 0))) Q).ret
      set Qc1 := (timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = 1))) Q).ret
      set Qc2 := (timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = 2))) Q).ret
      set Qc3 := (timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = 3))) Q).ret
      have htagged := time_timeMap_le
        (fun p ↦ do let k ← timeBestCorner4 Qc0 Qc1 Qc2 Qc3 Mx.2 p; return (p, k))
        S (8 * Q.length + 4) fun p _ ↦ by
          simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
          have h := timeBestCorner4_time_le Qc0 Qc1 Qc2 Qc3 Mx.2 p
          have hq0 : Qc0.length ≤ Q.length := hQc_len 0
          have hq1 : Qc1.length ≤ Q.length := hQc_len 1
          have hq2 : Qc2.length ≤ Q.length := hQc_len 2
          have hq3 : Qc3.length ≤ Q.length := hQc_len 3
          omega
      set tagged := (timeMap (fun p ↦ do
        let k ← timeBestCorner4 Qc0 Qc1 Qc2 Qc3 Mx.2 p; return (p, k)) S).ret
      have htagged_len : tagged.length = S.length := by
        simp only [tagged, ret_timeMap, List.length_map]
      have hSc_filt : ∀ k : Fin 4,
          (timeFilter (fun pk : Point 2 × Fin 4 ↦ tickRet (decide (pk.2 = k)))
            tagged).time ≤ 2 * S.length := fun k ↦ by
        have h := time_timeFilter_le
          (fun pk : Point 2 × Fin 4 ↦ tickRet (decide (pk.2 = k))) tagged 1
          (fun _ _ ↦ by simp)
        omega
      have hSc_map : ∀ k : Fin 4,
          (timeMap (fun pk : Point 2 × Fin 4 ↦ (pure pk.1 : TimeM ℕ (Point 2)))
            (timeFilter (fun pk : Point 2 × Fin 4 ↦ tickRet (decide (pk.2 = k)))
              tagged).ret).time ≤ S.length := fun k ↦ by
        have h := time_timeMap_le
          (fun pk : Point 2 × Fin 4 ↦ (pure pk.1 : TimeM ℕ (Point 2)))
          (timeFilter (fun pk : Point 2 × Fin 4 ↦ tickRet (decide (pk.2 = k)))
            tagged).ret 0 (fun _ _ ↦ by simp)
        have hlen : ((timeFilter
            (fun pk : Point 2 × Fin 4 ↦ tickRet (decide (pk.2 = k)))
            tagged).ret).length ≤ S.length := by
          rw [ret_timeFilter, ← htagged_len]
          exact List.length_filter_le _ _
        omega
      have hSc_len : ∀ k : Fin 4,
          ((timeMap (fun pk : Point 2 × Fin 4 ↦ (pure pk.1 : TimeM ℕ (Point 2)))
            (timeFilter (fun pk : Point 2 × Fin 4 ↦ tickRet (decide (pk.2 = k)))
              tagged).ret).ret).length ≤ S.length := fun k ↦ by
        rw [ret_timeMap, List.length_map, ret_timeFilter, ← htagged_len]
        exact List.length_filter_le _ _
      have hG : ∀ k : Fin 4,
          (oneCornerGreedy i j k
            (timeMap (fun pk : Point 2 × Fin 4 ↦ (pure pk.1 : TimeM ℕ (Point 2)))
              (timeFilter (fun pk : Point 2 × Fin 4 ↦ tickRet (decide (pk.2 = k)))
                tagged).ret).ret
            (timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = k))) Q).ret).time ≤
            6 * N ^ 2 := fun k ↦ by
        have h := oneCornerGreedy_time_le i j k
          (timeMap (fun pk : Point 2 × Fin 4 ↦ (pure pk.1 : TimeM ℕ (Point 2)))
            (timeFilter (fun pk : Point 2 × Fin 4 ↦ tickRet (decide (pk.2 = k)))
              tagged).ret).ret
          (timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = k))) Q).ret
        have hs := hSc_len k
        have hq := hQc_len k
        have hsum_le : ((timeMap (fun pk : Point 2 × Fin 4 ↦ (pure pk.1 : TimeM ℕ (Point 2)))
              (timeFilter (fun pk : Point 2 × Fin 4 ↦ tickRet (decide (pk.2 = k)))
                tagged).ret).ret).length +
            ((timeFilter (fun q ↦ tickRet (decide (cornerIndex i j q = k))) Q).ret).length +
            1 ≤ N := by omega
        nlinarith
      have hpost_sq : (2 * Q.length + 2 * Q.length + 2 * Q.length + 2 * Q.length) +
          S.length * (8 * Q.length + 4 + 1) +
          4 * (2 * S.length + S.length) + 4 * (6 * N ^ 2) ≤ 60 * N ^ 2 := by
        have : S.length ≤ N := by omega
        have : Q.length ≤ N := by omega
        nlinarith
      refine le_trans ?_ (by linarith [hpre, hpost_sq, hN25] :
        Q.length * (2 * S'.length + 1) + (S.length * (2 * Q0.length + 1) +
          (40 * N ^ 5 + (2 * Q.length + (2 * Q.length + (2 * Q.length + (2 * Q.length +
            (S.length * (8 * Q.length + 4 + 1) +
              (2 * S.length + (S.length + (2 * S.length + (S.length +
                (2 * S.length + (S.length + (2 * S.length + (S.length +
                  (6 * N ^ 2 + (6 * N ^ 2 + (6 * N ^ 2 + (6 * N ^ 2 + 0))))))))))))))))))) ≤
          110 * N ^ 5)
      exact Nat.add_le_add hQ0 <| Nat.add_le_add hSrem <| Nat.add_le_add hsearch' <|
        Nat.add_le_add (hQc 0) <| Nat.add_le_add (hQc 1) <| Nat.add_le_add (hQc 2) <|
          Nat.add_le_add (hQc 3) <| Nat.add_le_add htagged <| Nat.add_le_add (hSc_filt 0) <|
            Nat.add_le_add (hSc_map 0) <| Nat.add_le_add (hSc_filt 1) <|
              Nat.add_le_add (hSc_map 1) <| Nat.add_le_add (hSc_filt 2) <|
                Nat.add_le_add (hSc_map 2) <| Nat.add_le_add (hSc_filt 3) <|
                  Nat.add_le_add (hSc_map 3) <| Nat.add_le_add (hG 0) <|
                    Nat.add_le_add (hG 1) <| Nat.add_le_add (hG 2) <|
                      Nat.add_le_add (hG 3) le_rfl

/-! ### Global Polynomial-Time `648`-Approximation Algorithm & Theorem 1.2 -/

/-- Global step-counted polynomial-time `648`-approximation algorithm for generalized MMGSC with
unit squares (`main.tex:145-147`). -/
noncomputable def mmgscUnitSquaresAlg (S S' : List (Point 2)) (Q : List UnitSquare) :
    TimeM ℕ (List UnitSquare) := do
  let Sd ← timeDedup S
  let S'd ← timeDedup S'
  let Qd ← timeDedup Q
  let rawCells ← timeMap (fun p ↦ pure (cellOf p)) Sd
  let cells ← timeDedup rawCells
  timeFoldl (fun acc c ↦ do
    let Sc ← timeFilter (fun p ↦ by
      classical exact tickRet (decide (cellOf p = c))) Sd
    let Qc ← timeFilter (fun q ↦ by
      classical exact tickRet (decide ((c.1 : ℝ) ≤ q.x ∧ q.x < (c.1 : ℝ) + 2 ∧
        (c.2 : ℝ) ≤ q.y ∧ q.y < (c.2 : ℝ) + 2))) Qd
    let Zc ← mmgscUnitSquaresCellAlg c.1 c.2 Sc S'd Qc
    return Zc ++ acc) [] cells

private theorem ret_foldl_append_toFset {α β : Type} [DecidableEq β] (f : α → List β)
    (acc : List β) (l : List α) :
    toFset (l.foldl (fun a x ↦ f x ++ a) acc) =
      toFset acc ∪ (toFset l).biUnion fun x ↦ toFset (f x) := by
  classical
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, toFset_append, toFset_cons, Finset.biUnion_insert]
    ext y
    simp only [Finset.mem_union]
    tauto

/-- Correctness and `648`-approximation guarantee of `mmgscUnitSquaresAlg`. -/
theorem mmgscUnitSquaresAlg_spec {S S' : List (Point 2)} {Q : List UnitSquare}
    (hcov : IsSetCover (toFset S) (toFset Q)) :
    toFset (mmgscUnitSquaresAlg S S' Q).ret ⊆ toFset Q ∧
    IsSetCover (toFset S) (toFset (mmgscUnitSquaresAlg S S' Q).ret) ∧
    memb (toFset S') (toFset (mmgscUnitSquaresAlg S S' Q).ret) ≤
      648 * mmgscOpt (toFset S) (toFset S') (toFset Q) := by
  classical
  unfold mmgscUnitSquaresAlg
  simp only [TimeM.ret_bind, ret_timeMap, TimeM.ret_pure, ret_timeFoldl, ret_timeFilter,
    ret_tickRet]
  set Sd := (timeDedup S).ret
  set S'd := (timeDedup S').ret
  set Qd := (timeDedup Q).ret
  set cells := (timeDedup (Sd.map cellOf)).ret
  have hSd_fin : toFset Sd = toFset S := by
    ext p; simp [Sd, timeDedup_mem_iff]
  have hS'd_fin : toFset S'd = toFset S' := by
    ext p; simp [S'd, timeDedup_mem_iff]
  have hQd_fin : toFset Qd = toFset Q := by
    ext q; simp [Qd, timeDedup_mem_iff]
  have hcells_fin : toFset cells = (toFset S).image cellOf := by
    ext c; simp [cells, timeDedup_mem_iff, ← hSd_fin]
  let ZcList : ℤ × ℤ → List UnitSquare := fun c ↦
    (mmgscUnitSquaresCellAlg c.1 c.2
      (Sd.filter fun p ↦ decide (cellOf p = c))
      S'd
      (Qd.filter fun q ↦ decide ((c.1 : ℝ) ≤ q.x ∧ q.x < (c.1 : ℝ) + 2 ∧
        (c.2 : ℝ) ≤ q.y ∧ q.y < (c.2 : ℝ) + 2))).ret
  have hZ_eq : toFset (cells.foldl (fun acc c ↦ ZcList c ++ acc) []) =
      (toFset cells).biUnion fun c ↦ toFset (ZcList c) := by
    simpa using ret_foldl_append_toFset ZcList [] cells
  change toFset (cells.foldl (fun acc c ↦ ZcList c ++ acc) []) ⊆ toFset Q ∧ _
  rw [hZ_eq]
  have hcell_spec : ∀ c ∈ toFset cells,
      toFset (ZcList c) ⊆ squaresInCell (toFset Q) c ∧
      IsSetCover (pointsInCell (toFset S) c) (toFset (ZcList c)) ∧
      (memb (toFset S') (toFset (ZcList c)) : ℝ) ≤
        72 * (mmgscOpt (pointsInCell (toFset S) c) (toFset S')
          (squaresInCell (toFset Q) c) : ℝ) := by
    intro c _
    set Sc := Sd.filter fun p ↦ decide (cellOf p = c)
    set Qc := Qd.filter fun q ↦ decide ((c.1 : ℝ) ≤ q.x ∧ q.x < (c.1 : ℝ) + 2 ∧
      (c.2 : ℝ) ≤ q.y ∧ q.y < (c.2 : ℝ) + 2)
    have hSc_fin : toFset Sc = pointsInCell (toFset S) c := by
      ext p
      simp [Sc, mem_pointsInCell_iff, ← hSd_fin]
    have hQc_fin : toFset Qc = squaresInCell (toFset Q) c := by
      ext q
      simp [Qc, mem_squaresInCell_iff, unitSquare_inter_gridCell_iff, ← hQd_fin]
    have hSc_in : ∀ p ∈ Sc, p ∈ gridCell c.1 c.2 := by
      intro p hp
      have hpc : cellOf p = c := of_decide_eq_true (List.mem_filter.mp hp).2
      have h := mem_gridCell_cellOf p
      rwa [hpc] at h
    have hQc_in : ∀ q ∈ Qc, ((q : Set (Point 2)) ∩ gridCell c.1 c.2).Nonempty := by
      intro q hq
      exact (unitSquare_inter_gridCell_iff c.1 c.2 q).mpr
        (of_decide_eq_true (List.mem_filter.mp hq).2)
    have hcov_c : IsSetCover (toFset Sc) (toFset Qc) := by
      rw [hSc_fin, hQc_fin]
      intro p hp
      obtain ⟨hpS, hpc⟩ := mem_pointsInCell_iff.mp hp
      obtain ⟨q, hqQ, hpq⟩ := hcov p hpS
      refine ⟨q, mem_squaresInCell_iff.mpr ⟨hqQ, p, hpq, ?_⟩, hpq⟩
      have h := mem_gridCell_cellOf p
      rwa [hpc] at h
    have hspec := mmgscUnitSquaresCellAlg_spec
      ((timeDedup_nodup S).filter _) (timeDedup_nodup S') ((timeDedup_nodup Q).filter _)
      hSc_in hQc_in hcov_c
    rw [hSc_fin, hS'd_fin, hQc_fin] at hspec
    refine ⟨hspec.1, hspec.2.1, ?_⟩
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Nat.cast_le (α := ℝ).mpr hspec.2.2
  have hgrid := lem_grid (toFset cells)
    (fun p hp ↦ hcells_fin ▸ Finset.mem_image_of_mem cellOf hp)
    (fun c ↦ toFset (ZcList c)) 72 (by norm_num) hcov
    (fun c hc ↦ (hcell_spec c hc).1)
    (fun c hc ↦ (hcell_spec c hc).2.1)
    (fun c hc ↦ (hcell_spec c hc).2.2)
  refine ⟨hgrid.1, hgrid.2.1, ?_⟩
  have hreal : (memb (toFset S') ((toFset cells).biUnion fun c ↦ toFset (ZcList c)) : ℝ) ≤
      (648 * mmgscOpt (toFset S) (toFset S') (toFset Q) : ℕ) := by
    push_cast
    linarith [hgrid.2.2]
  exact_mod_cast hreal

/-- Polynomial `O(n^6)` time bound for `mmgscUnitSquaresAlg`. -/
theorem mmgscUnitSquaresAlg_time_le (S S' : List (Point 2)) (Q : List UnitSquare) :
    (mmgscUnitSquaresAlg S S' Q).time ≤
      130 * (S.length + S'.length + Q.length + 1) ^ 6 := by
  unfold mmgscUnitSquaresAlg
  simp only [TimeM.time_bind]
  set N := S.length + S'.length + Q.length + 1
  have hN1 : 1 ≤ N := by omega
  have h1 := timeDedup_time_le S
  have h2 := timeDedup_time_le S'
  have h3 := timeDedup_time_le Q
  set Sd := (timeDedup S).ret
  set S'd := (timeDedup S').ret
  set Qd := (timeDedup Q).ret
  have hSd_len : Sd.length ≤ S.length := timeDedup_length_le S
  have hS'd_len : S'd.length ≤ S'.length := timeDedup_length_le S'
  have hQd_len : Qd.length ≤ Q.length := timeDedup_length_le Q
  have h4 := time_timeMap_le (fun p ↦ (pure (cellOf p) : TimeM ℕ (ℤ × ℤ))) Sd 0
    (fun _ _ ↦ by simp)
  have h5 := timeDedup_time_le (Sd.map cellOf)
  have hcells_len : (timeDedup (Sd.map cellOf)).ret.length ≤ S.length := by
    calc (timeDedup (Sd.map cellOf)).ret.length
        ≤ (Sd.map cellOf).length := timeDedup_length_le _
      _ = Sd.length := by simp
      _ ≤ S.length := hSd_len
  have hfold := time_timeFoldl_le
    (fun (acc : List UnitSquare) (c : ℤ × ℤ) ↦ do
      let Sc ← timeFilter (fun p ↦ by
        classical exact tickRet (decide (cellOf p = c))) Sd
      let Qc ← timeFilter (fun q ↦ by
        classical exact tickRet (decide ((c.1 : ℝ) ≤ q.x ∧ q.x < (c.1 : ℝ) + 2 ∧
          (c.2 : ℝ) ≤ q.y ∧ q.y < (c.2 : ℝ) + 2))) Qd
      let Zc ← mmgscUnitSquaresCellAlg c.1 c.2 Sc S'd Qc
      return Zc ++ acc)
    [] (timeDedup (Sd.map cellOf)).ret (114 * N ^ 5)
    (fun _ c _ ↦ by
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      have hfS := time_timeFilter_le
        (fun p ↦ by classical exact tickRet (decide (cellOf p = c))) Sd 1
        (fun _ _ ↦ by classical simp)
      have hfQ := time_timeFilter_le
        (fun q ↦ by
          classical exact tickRet (decide ((c.1 : ℝ) ≤ q.x ∧ q.x < (c.1 : ℝ) + 2 ∧
            (c.2 : ℝ) ≤ q.y ∧ q.y < (c.2 : ℝ) + 2))) Qd 1
        (fun _ _ ↦ by classical simp)
      set Sc := (timeFilter (fun p ↦ by
        classical exact tickRet (decide (cellOf p = c))) Sd).ret
      set Qc := (timeFilter (fun q ↦ by
        classical exact tickRet (decide ((c.1 : ℝ) ≤ q.x ∧ q.x < (c.1 : ℝ) + 2 ∧
          (c.2 : ℝ) ≤ q.y ∧ q.y < (c.2 : ℝ) + 2))) Qd).ret
      have hcell := mmgscUnitSquaresCellAlg_time_le c.1 c.2 Sc S'd Qc
      have hSc_le : Sc.length ≤ S.length := by
        simp only [Sc, ret_timeFilter]
        exact (List.length_filter_le _ _).trans hSd_len
      have hQc_le : Qc.length ≤ Q.length := by
        simp only [Qc, ret_timeFilter]
        exact (List.length_filter_le _ _).trans hQd_len
      have hNcell : Sc.length + S'd.length + Qc.length + 1 ≤ N := by omega
      have hpow5 : (Sc.length + S'd.length + Qc.length + 1) ^ 5 ≤ N ^ 5 :=
        Nat.pow_le_pow_left hNcell 5
      have h1N5 : N ≤ N ^ 5 := by
        have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
        calc N = N * 1 := (mul_one _).symm
          _ ≤ N * N ^ 4 := Nat.mul_le_mul_left _ h1
          _ = N ^ 5 := by ring
      omega)
  have hpre : (timeDedup S).time + (timeDedup S').time + (timeDedup Q).time +
      (timeMap (fun p ↦ (pure (cellOf p) : TimeM ℕ (ℤ × ℤ))) Sd).time +
      (timeDedup (Sd.map cellOf)).time ≤ 9 * N ^ 2 := by
    simp only [List.length_map] at h5
    have : S.length ≤ N := by omega
    have : S'.length ≤ N := by omega
    have : Q.length ≤ N := by omega
    have : Sd.length ≤ N := by omega
    nlinarith
  have hN26 : N ^ 2 ≤ N ^ 6 := by
    have h1 : 1 ≤ N ^ 4 := Nat.one_le_pow 4 N hN1
    calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
      _ ≤ N ^ 2 * N ^ 4 := Nat.mul_le_mul_left _ h1
      _ = N ^ 6 := by ring
  have hfold' : (timeDedup (Sd.map cellOf)).ret.length * (114 * N ^ 5 + 1) ≤ 114 * N ^ 6 + N := by
    have hmul : (timeDedup (Sd.map cellOf)).ret.length * (114 * N ^ 5 + 1) ≤
        N * (114 * N ^ 5 + 1) := Nat.mul_le_mul_right _ (by omega)
    calc (timeDedup (Sd.map cellOf)).ret.length * (114 * N ^ 5 + 1)
        ≤ N * (114 * N ^ 5 + 1) := hmul
      _ = 114 * N ^ 6 + N := by ring
  have hN16 : N ≤ N ^ 6 := by
    have h1 : 1 ≤ N ^ 5 := Nat.one_le_pow 5 N hN1
    calc N = N * 1 := (mul_one _).symm
      _ ≤ N * N ^ 5 := Nat.mul_le_mul_left _ h1
      _ = N ^ 6 := by ring
  have hmap_eq : (timeMap (fun p ↦ (pure (cellOf p) : TimeM ℕ (ℤ × ℤ))) Sd).ret =
      Sd.map cellOf := by
    simp [ret_timeMap]
  rw [hmap_eq]
  omega

/-- **Theorem 1.2 (`\label{thm-square}`, `main.tex:145-147`)**: There exists a polynomial-time
constant-approximation algorithm for (generalized) MMGSC with unit squares: specifically,
`mmgscUnitSquaresAlg` runs in `O((|S| + |S'| + |Q| + 1)^6)` steps and produces a set cover
`Z ⊆ Q` of `S` whose membership on `S'` is at most `648 * opt(S, S', Q)`. -/
theorem thm_square :
    ∃ (c C d : ℕ) (alg : List (Point 2) → List (Point 2) → List UnitSquare →
      TimeM ℕ (List UnitSquare)),
      0 < c ∧
      (∀ (S S' : List (Point 2)) (Q : List UnitSquare),
        (alg S S' Q).time ≤ C * (S.length + S'.length + Q.length + 1) ^ d) ∧
      (∀ (S S' : List (Point 2)) (Q : List UnitSquare),
        IsSetCover (toFset S) (toFset Q) →
        toFset (alg S S' Q).ret ⊆ toFset Q ∧
        IsSetCover (toFset S) (toFset (alg S S' Q).ret) ∧
        memb (toFset S') (toFset (alg S S' Q).ret) ≤
          c * mmgscOpt (toFset S) (toFset S') (toFset Q)) :=
  ⟨648, 130, 6, mmgscUnitSquaresAlg, by norm_num,
    fun S S' Q ↦ mmgscUnitSquaresAlg_time_le S S' Q,
    fun S S' Q hcov ↦ mmgscUnitSquaresAlg_spec hcov⟩

end Papers.arxiv_2305_03985
