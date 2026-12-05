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

public import Papers.arxiv_2305_03985.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Exact `O((n + m) log (n + m))` 1-Corner 2D Dominance Minimum Set Cover

This module formalizes an exact `O((n + m) log (n + m))` descending-`x` two-pointer sweep
algorithm (`domMinCover`) for 1-corner 2D dominance minimum set cover, together with its
anti-chain fractional-LP duality certificate (`domMinCover_spec`): for every feasible
non-negative fractional cover `w`, the returned integral cover `Z` satisfies
`|Z| ≤ ∑ j, w j`.
-/

public section

namespace Papers.arxiv_2305_03985

open Cslib.Algorithms.Lean

/-- Check whether `p.2` is already covered by the running maximum `y`-threshold `covY`. -/
private noncomputable def optCovered (p : ℝ × ℝ) : Option ℝ → Bool
  | none => false
  | some cy => decide (p.2 ≤ cy)

/-- Update the best active quadrant with maximum `y`-coordinate. -/
private noncomputable def optBestUpdate {Obj : Type} (coord : Obj → ℝ × ℝ) (q : Obj) :
    Option (ℝ × Obj) → Option (ℝ × Obj)
  | none => some ((coord q).2, q)
  | some (by_, bq) =>
    if by_ < (coord q).2 then some ((coord q).2, q) else some (by_, bq)

/-- Two-pointer descending-`x` sweep for exact 1-corner 2D dominance set cover. -/
private noncomputable def domSweep {Obj : Type} (coord : Obj → ℝ × ℝ) :
    List (ℝ × ℝ) → List Obj → Option (ℝ × Obj) → Option ℝ → List Obj → TimeM ℕ (List Obj)
  | [], _, _, _, chosen => tickRet chosen
  | p :: ps, q :: qs, best, covY, chosen =>
    if p.1 ≤ (coord q).1 then do
      TimeM.tick 1
      domSweep coord (p :: ps) qs (optBestUpdate coord q best) covY chosen
    else if optCovered p covY then do
      TimeM.tick 1
      domSweep coord ps (q :: qs) best covY chosen
    else
      match best with
      | none => do
        TimeM.tick 1
        domSweep coord ps (q :: qs) none covY chosen
      | some (by_, bq) => do
        TimeM.tick 1
        domSweep coord ps (q :: qs) (some (by_, bq)) (some by_) (bq :: chosen)
  | p :: ps, [], best, covY, chosen =>
    if optCovered p covY then do
      TimeM.tick 1
      domSweep coord ps [] best covY chosen
    else
      match best with
      | none => do
        TimeM.tick 1
        domSweep coord ps [] none covY chosen
      | some (by_, bq) => do
        TimeM.tick 1
        domSweep coord ps [] (some (by_, bq)) (some by_) (bq :: chosen)
termination_by ps qs _ _ _ => ps.length + qs.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

/-- Exact `O((n + m) log (n + m))` 1-corner 2D dominance minimum set cover algorithm. -/
noncomputable def domMinCover {Obj : Type} (coord : Obj → ℝ × ℝ)
    (pts : List (ℝ × ℝ)) (quads : List Obj) : TimeM ℕ (List Obj) := do
  let pSorted ← timeSortByKey (fun p : ℝ × ℝ ↦ -p.1) pts
  let qSorted ← timeSortByKey (fun q : Obj ↦ -(coord q).1) quads
  domSweep coord pSorted qSorted none none []

private theorem domSweep_time_le {Obj : Type} (coord : Obj → ℝ × ℝ)
    (pRest : List (ℝ × ℝ)) (qRest : List Obj)
    (best : Option (ℝ × Obj)) (covY : Option ℝ) (chosen : List Obj) :
    (domSweep coord pRest qRest best covY chosen).time ≤ pRest.length + qRest.length + 1 := by
  have hmain : ∀ (N : ℕ) (ps : List (ℝ × ℝ)) (qs : List Obj)
      (b : Option (ℝ × Obj)) (cy : Option ℝ) (ch : List Obj),
      ps.length + qs.length = N →
      (domSweep coord ps qs b cy ch).time ≤ N + 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro ps qs b cy ch hN
      cases ps with
      | nil => simp [domSweep]
      | cons p ps =>
        cases qs with
        | nil =>
          unfold domSweep
          split_ifs
          · simp only [TimeM.time_bind, TimeM.time_tick]
            have h1 := ih (ps.length + 0) (by simp at hN; omega) ps [] b cy ch rfl
            simp at hN; omega
          · rcases b with _ | ⟨by_, bq⟩
            · simp only [TimeM.time_bind, TimeM.time_tick]
              have h1 := ih (ps.length + 0) (by simp at hN; omega) ps [] none cy ch rfl
              simp at hN; omega
            · simp only [TimeM.time_bind, TimeM.time_tick]
              have h1 := ih (ps.length + 0) (by simp at hN; omega) ps [] (some (by_, bq))
                (some by_) (bq :: ch) rfl
              simp at hN; omega
        | cons q qs =>
          unfold domSweep
          split_ifs
          · simp only [TimeM.time_bind, TimeM.time_tick]
            have h1 := ih ((p :: ps).length + qs.length)
              (by simp only [List.length_cons] at hN ⊢; omega)
              (p :: ps) qs (optBestUpdate coord q b) cy ch rfl
            simp only [List.length_cons] at hN h1 ⊢; omega
          · simp only [TimeM.time_bind, TimeM.time_tick]
            have h1 := ih (ps.length + (q :: qs).length)
              (by simp only [List.length_cons] at hN ⊢; omega)
              ps (q :: qs) b cy ch rfl
            simp only [List.length_cons] at hN h1 ⊢; omega
          · rcases b with _ | ⟨by_, bq⟩
            · simp only [TimeM.time_bind, TimeM.time_tick]
              have h1 := ih (ps.length + (q :: qs).length)
                (by simp only [List.length_cons] at hN ⊢; omega)
                ps (q :: qs) none cy ch rfl
              simp only [List.length_cons] at hN h1 ⊢; omega
            · simp only [TimeM.time_bind, TimeM.time_tick]
              have h1 := ih (ps.length + (q :: qs).length)
                (by simp only [List.length_cons] at hN ⊢; omega)
                ps (q :: qs) (some (by_, bq)) (some by_) (bq :: ch) rfl
              simp only [List.length_cons] at hN h1 ⊢; omega
  exact hmain (pRest.length + qRest.length) pRest qRest best covY chosen rfl

/-- Core invariant proof for `domSweep`: returns a subset of `quads`, covers all points, and
produces an anti-chain of trigger points of length `Z.length`. -/
private theorem domSweep_spec {Obj : Type} (coord : Obj → ℝ × ℝ)
    (pts : List (ℝ × ℝ)) (quads : List Obj)
    (hcov : ∀ p ∈ pts, ∃ q ∈ quads, p.1 ≤ (coord q).1 ∧ p.2 ≤ (coord q).2)
    (pSorted : List (ℝ × ℝ)) (qSorted : List Obj)
    (hpPerm : pSorted.Perm pts) (hpSort : pSorted.Pairwise (fun a b ↦ -a.1 ≤ -b.1))
    (hqPerm : qSorted.Perm quads)
    (hqSort : qSorted.Pairwise (fun a b ↦ -(coord a).1 ≤ -(coord b).1)) :
    let Z := (domSweep coord pSorted qSorted none none []).ret
    (∀ q ∈ Z, q ∈ quads) ∧
    (∀ p ∈ pts, ∃ q ∈ Z, p.1 ≤ (coord q).1 ∧ p.2 ≤ (coord q).2) ∧
    ∃ trigs : List (ℝ × ℝ),
      trigs.length = Z.length ∧
      trigs.Nodup ∧
      (∀ t ∈ trigs, t ∈ pts) ∧
      (∀ q ∈ quads, ∀ t₁ ∈ trigs, ∀ t₂ ∈ trigs,
        t₁.1 ≤ (coord q).1 ∧ t₁.2 ≤ (coord q).2 →
        t₂.1 ≤ (coord q).1 ∧ t₂.2 ≤ (coord q).2 → t₁ = t₂) := by
  classical
  let BestInv (qDone : List Obj) : Option (ℝ × Obj) → Prop
    | none => qDone = []
    | some (by_, bq) => bq ∈ qDone ∧ (coord bq).2 = by_ ∧ ∀ q ∈ qDone, (coord q).2 ≤ by_
  let CovInv (pRest : List (ℝ × ℝ)) (chosen : List Obj) (trigs : List (ℝ × ℝ)) :
      Option ℝ → Prop
    | none => trigs = [] ∧ chosen = []
    | some cy =>
      (∃ q ∈ chosen, (coord q).2 = cy ∧ ∀ x ∈ pRest, x.1 ≤ (coord q).1) ∧
      (∀ t ∈ trigs, ∀ q ∈ quads, t.1 ≤ (coord q).1 ∧ t.2 ≤ (coord q).2 → (coord q).2 ≤ cy)
  let Post (Z : List Obj) : Prop :=
    (∀ q ∈ Z, q ∈ quads) ∧
    (∀ p ∈ pts, ∃ q ∈ Z, p.1 ≤ (coord q).1 ∧ p.2 ≤ (coord q).2) ∧
    ∃ trigs' : List (ℝ × ℝ),
      trigs'.length = Z.length ∧
      trigs'.Nodup ∧
      (∀ t ∈ trigs', t ∈ pts) ∧
      (∀ q ∈ quads, ∀ t₁ ∈ trigs', ∀ t₂ ∈ trigs',
        t₁.1 ≤ (coord q).1 ∧ t₁.2 ≤ (coord q).2 →
        t₂.1 ≤ (coord q).1 ∧ t₂.2 ≤ (coord q).2 → t₁ = t₂)
  have hinv : ∀ (N : ℕ) (pDone pRest : List (ℝ × ℝ)) (qDone qRest : List Obj)
      (best : Option (ℝ × Obj)) (covY : Option ℝ) (chosen : List Obj) (trigs : List (ℝ × ℝ)),
      pRest.length + qRest.length = N →
      pDone ++ pRest = pSorted →
      qDone ++ qRest = qSorted →
      (∀ q ∈ qDone, ∀ x ∈ pRest, x.1 ≤ (coord q).1) →
      (∀ q ∈ chosen, q ∈ qDone) →
      (∀ p ∈ pDone, ∃ q ∈ chosen, p.1 ≤ (coord q).1 ∧ p.2 ≤ (coord q).2) →
      BestInv qDone best →
      CovInv pRest chosen trigs covY →
      trigs.length = chosen.length →
      trigs.Nodup →
      (∀ t ∈ trigs, t ∈ pts) →
      (∀ q ∈ quads, ∀ t₁ ∈ trigs, ∀ t₂ ∈ trigs,
        t₁.1 ≤ (coord q).1 ∧ t₁.2 ≤ (coord q).2 →
        t₂.1 ≤ (coord q).1 ∧ t₂.2 ≤ (coord q).2 → t₁ = t₂) →
      Post (domSweep coord pRest qRest best covY chosen).ret := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro pDone pRest qDone qRest best covY chosen trigs
        hN hpCat hqCat hqDoneX hchSub hpDoneCov hbest hcovY hlen hnd htrPts hanti
      cases pRest with
      | nil =>
        rw [List.append_nil] at hpCat
        simp only [domSweep, ret_tickRet]
        refine ⟨fun q hq ↦ hqPerm.mem_iff.mp (hqCat ▸ List.mem_append_left _ (hchSub q hq)),
          fun p hp ↦ hpDoneCov p (hpCat.symm ▸ hpPerm.mem_iff.mpr hp),
          trigs, hlen, hnd, htrPts, hanti⟩
      | cons p ps =>
        have hp_in_pts : p ∈ pts := hpPerm.mem_iff.mp (hpCat ▸ by simp)
        -- Step point `p` once every `q ∈ qRest` satisfies `(coord q).1 < p.1`.
        have hstep_pt : (∀ q ∈ qRest, (coord q).1 < p.1) →
            if optCovered p covY then Post (domSweep coord ps qRest best covY chosen).ret
            else match best with
              | none => Post (domSweep coord ps qRest none covY chosen).ret
              | some (by_, bq) =>
                Post (domSweep coord ps qRest (some (by_, bq)) (some by_) (bq :: chosen)).ret := by
          intro hqRest_lt
          have hqDone_all : ∀ q ∈ quads, p.1 ≤ (coord q).1 → q ∈ qDone := by
            intro q hq hpx
            have hmem : q ∈ qDone ++ qRest := hqCat.symm ▸ hqPerm.mem_iff.mpr hq
            rcases List.mem_append.mp hmem with h1 | h2
            · exact h1
            · linarith [hqRest_lt q h2]
          by_cases hcovBool : optCovered p covY = true
          · simp only [hcovBool, ↓reduceIte]
            cases covY with
            | none => simp [optCovered] at hcovBool
            | some cy =>
              simp only [optCovered, decide_eq_true_eq] at hcovBool
              obtain ⟨⟨q₀, hq₀_ch, hq₀_y, hq₀_x⟩, htr_le⟩ := hcovY
              have hp_cov : ∃ q ∈ chosen, p.1 ≤ (coord q).1 ∧ p.2 ≤ (coord q).2 :=
                ⟨q₀, hq₀_ch, hq₀_x p (List.mem_cons_self ..), hq₀_y.symm ▸ hcovBool⟩
              exact ih (ps.length + qRest.length) (by simp only [List.length_cons] at hN; omega)
                (pDone ++ [p]) ps qDone qRest best (some cy) chosen trigs rfl
                (by simpa [List.append_assoc] using hpCat) hqCat
                (fun q hq x hx ↦ hqDoneX q hq x (List.mem_cons_of_mem _ hx)) hchSub
                (fun x hx ↦ by
                  rcases List.mem_append.mp hx with h1 | h2
                  · exact hpDoneCov x h1
                  · simp only [List.mem_singleton] at h2; exact h2 ▸ hp_cov)
                hbest
                ⟨⟨q₀, hq₀_ch, hq₀_y, fun x hx ↦ hq₀_x x (List.mem_cons_of_mem _ hx)⟩, htr_le⟩
                hlen hnd htrPts hanti
          · simp only [hcovBool, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨q_ex, hq_ex_mem, hq_ex_x, hq_ex_y⟩ := hcov p hp_in_pts
            have hq_ex_done : q_ex ∈ qDone := hqDone_all q_ex hq_ex_mem hq_ex_x
            cases best with
            | none =>
              have hqnil : qDone = [] := hbest
              rw [hqnil] at hq_ex_done
              cases hq_ex_done
            | some bybq =>
              rcases bybq with ⟨by_, bq⟩
              obtain ⟨hbq_done, hbq_y, hbq_max⟩ := hbest
              have hpy_le_by : p.2 ≤ by_ := hq_ex_y.trans (hbq_max q_ex hq_ex_done)
              have hbq_x : ∀ x ∈ p :: ps, x.1 ≤ (coord bq).1 := hqDoneX bq hbq_done
              have hold_lt_p : ∀ t ∈ trigs, ∀ q ∈ quads,
                  t.1 ≤ (coord q).1 ∧ t.2 ≤ (coord q).2 → (coord q).2 < p.2 := by
                intro t ht q hq htcov
                cases covY with
                | none =>
                  rw [hcovY.1] at ht; cases ht
                | some cy =>
                  simp only [optCovered, decide_eq_true_eq] at hcovBool
                  have hle : (coord q).2 ≤ cy := hcovY.2 t ht q hq htcov
                  linarith
              have hp_not_trigs : p ∉ trigs := by
                intro hp_tr
                linarith [hold_lt_p p hp_tr q_ex hq_ex_mem ⟨hq_ex_x, hq_ex_y⟩]
              have hcovY' : CovInv ps (bq :: chosen) (p :: trigs) (some by_) := by
                refine ⟨⟨bq, List.mem_cons_self .., hbq_y,
                  fun x hx ↦ hbq_x x (List.mem_cons_of_mem _ hx)⟩, ?_⟩
                intro t ht q hq htcov
                rcases List.mem_cons.mp ht with rfl | ht_old
                · exact hbq_max q (hqDone_all q hq htcov.1)
                · exact (hold_lt_p t ht_old q hq htcov).le.trans hpy_le_by
              have hanti' : ∀ q ∈ quads, ∀ t₁ ∈ p :: trigs, ∀ t₂ ∈ p :: trigs,
                  t₁.1 ≤ (coord q).1 ∧ t₁.2 ≤ (coord q).2 →
                  t₂.1 ≤ (coord q).1 ∧ t₂.2 ≤ (coord q).2 → t₁ = t₂ := by
                intro q hq t₁ ht₁ t₂ ht₂ h1 h2
                rcases List.mem_cons.mp ht₁ with rfl | ht₁' <;>
                rcases List.mem_cons.mp ht₂ with rfl | ht₂'
                · rfl
                · exfalso; linarith [hold_lt_p t₂ ht₂' q hq h2]
                · exfalso; linarith [hold_lt_p t₁ ht₁' q hq h1]
                · exact hanti q hq t₁ ht₁' t₂ ht₂' h1 h2
              exact ih (ps.length + qRest.length) (by simp only [List.length_cons] at hN; omega)
                (pDone ++ [p]) ps qDone qRest (some (by_, bq)) (some by_)
                (bq :: chosen) (p :: trigs) rfl
                (by simpa [List.append_assoc] using hpCat) hqCat
                (fun q hq x hx ↦ hqDoneX q hq x (List.mem_cons_of_mem _ hx))
                (fun q hq ↦ by
                  rcases List.mem_cons.mp hq with rfl | hq'
                  · exact hbq_done
                  · exact hchSub q hq')
                (fun x hx ↦ by
                  rcases List.mem_append.mp hx with h1 | h2
                  · obtain ⟨q, hq, hqx, hqy⟩ := hpDoneCov x h1
                    exact ⟨q, List.mem_cons_of_mem _ hq, hqx, hqy⟩
                  · simp only [List.mem_singleton] at h2
                    exact h2 ▸ ⟨bq, List.mem_cons_self .., hbq_x p (List.mem_cons_self ..),
                      hbq_y.symm ▸ hpy_le_by⟩)
                ⟨hbq_done, hbq_y, hbq_max⟩
                hcovY'
                (by simp [hlen])
                (List.nodup_cons.mpr ⟨hp_not_trigs, hnd⟩)
                (fun t ht ↦ by
                  rcases List.mem_cons.mp ht with rfl | ht'
                  · exact hp_in_pts
                  · exact htrPts t ht')
                hanti'
        cases qRest with
        | nil =>
          have hst := hstep_pt (fun _ h ↦ by cases h)
          unfold domSweep
          by_cases hcv : optCovered p covY = true
          · simp only [hcv, ↓reduceIte] at hst ⊢
            simpa only [TimeM.ret_bind] using hst
          · simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hst ⊢
            cases best with
            | none => simpa only [TimeM.ret_bind] using hst
            | some bybq => simpa only [TimeM.ret_bind] using hst
        | cons q qs =>
          by_cases hpx : p.1 ≤ (coord q).1
          · have hp_tail_le : ∀ x ∈ p :: ps, x.1 ≤ p.1 := by
              have hpw := (List.pairwise_append.mp (hpCat ▸ hpSort)).2.1
              have hcons := (List.pairwise_cons.mp hpw).1
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact le_rfl
              · linarith [hcons x hx']
            have hbest' : BestInv (qDone ++ [q]) (optBestUpdate coord q best) := by
              cases best with
              | none =>
                have hqnil : qDone = [] := hbest
                dsimp only [optBestUpdate, BestInv]
                refine ⟨by simp, rfl, fun r hr ↦ ?_⟩
                simp only [hqnil, List.nil_append, List.mem_singleton] at hr; rw [hr]
              | some bybq =>
                rcases bybq with ⟨by_, bq⟩
                obtain ⟨hbq_done, hbq_y, hbq_max⟩ := hbest
                simp only [optBestUpdate]
                split_ifs with hlt
                · refine ⟨by simp, rfl, fun r hr ↦ ?_⟩
                  rcases List.mem_append.mp hr with h1 | h2
                  · exact (hbq_max r h1).trans hlt.le
                  · simp only [List.mem_singleton] at h2; rw [h2]
                · refine ⟨List.mem_append_left _ hbq_done, hbq_y, fun r hr ↦ ?_⟩
                  rcases List.mem_append.mp hr with h1 | h2
                  · exact hbq_max r h1
                  · simp only [List.mem_singleton] at h2; rw [h2]; linarith
            have hrec := ih ((p :: ps).length + qs.length)
              (by simp only [List.length_cons] at hN ⊢; omega)
              pDone (p :: ps) (qDone ++ [q]) qs (optBestUpdate coord q best) covY chosen trigs rfl
              hpCat (by simpa [List.append_assoc] using hqCat)
              (fun r hr x hx ↦ by
                rcases List.mem_append.mp hr with h1 | h2
                · exact hqDoneX r h1 x hx
                · simp only [List.mem_singleton] at h2
                  exact h2 ▸ (hp_tail_le x hx).trans hpx)
              (fun r hr ↦ List.mem_append_left _ (hchSub r hr))
              hpDoneCov hbest' hcovY hlen hnd htrPts hanti
            unfold domSweep
            simpa only [hpx, ↓reduceIte, TimeM.ret_bind] using hrec
          · have hqRest_lt : ∀ r ∈ q :: qs, (coord r).1 < p.1 := by
              have hpw := (List.pairwise_append.mp (hqCat ▸ hqSort)).2.1
              have hcons := (List.pairwise_cons.mp hpw).1
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hr'
              · linarith
              · linarith [hcons r hr']
            have hst := hstep_pt hqRest_lt
            unfold domSweep
            simp only [hpx, ↓reduceIte]
            by_cases hcv : optCovered p covY = true
            · simp only [hcv, ↓reduceIte] at hst ⊢
              simpa only [TimeM.ret_bind] using hst
            · simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hst ⊢
              cases best with
              | none => simpa only [TimeM.ret_bind] using hst
              | some bybq => simpa only [TimeM.ret_bind] using hst
  exact hinv (pSorted.length + qSorted.length) [] pSorted [] qSorted none none [] [] rfl rfl rfl
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) rfl ⟨rfl, rfl⟩
    rfl List.nodup_nil (fun _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h)

/-- Correctness, fractional-LP rounding bound, and `O((n + m) log (n + m))` step bound of
`domMinCover`. -/
theorem domMinCover_spec {Obj : Type} (coord : Obj → ℝ × ℝ)
    (pts : List (ℝ × ℝ)) (quads : List Obj)
    (hcov : ∀ p ∈ pts, ∃ q ∈ quads, p.1 ≤ (coord q).1 ∧ p.2 ≤ (coord q).2) :
    let Z := (domMinCover coord pts quads).ret
    (∀ q ∈ Z, q ∈ quads) ∧
    (∀ p ∈ pts, ∃ q ∈ Z, p.1 ≤ (coord q).1 ∧ p.2 ≤ (coord q).2) ∧
    Z.length ≤ pts.length ∧
    (∀ (w : Fin quads.length → ℝ),
      (∀ j, 0 ≤ w j) →
      (∀ p ∈ pts, 1 ≤ ∑ j : Fin quads.length,
        if p.1 ≤ (coord quads[j]).1 ∧ p.2 ≤ (coord quads[j]).2 then w j else 0) →
      ((toFset Z).card : ℝ) ≤ ∑ j : Fin quads.length, w j) ∧
    (domMinCover coord pts quads).time ≤
      2 * ((pts.length + quads.length) * Nat.clog 2 (pts.length + quads.length) +
        (pts.length + quads.length)) + 5 := by
  classical
  set pSorted := (timeSortByKey (fun p : ℝ × ℝ ↦ -p.1) pts).ret
  set qSorted := (timeSortByKey (fun q : Obj ↦ -(coord q).1) quads).ret
  have hpPerm : pSorted.Perm pts := timeSortByKey_perm _ pts
  have hpSort := timeSortByKey_sorted (fun p : ℝ × ℝ ↦ -p.1) pts
  have hqPerm : qSorted.Perm quads := timeSortByKey_perm _ quads
  have hqSort := timeSortByKey_sorted (fun q : Obj ↦ -(coord q).1) quads
  have hs := domSweep_spec coord pts quads hcov pSorted qSorted hpPerm hpSort hqPerm hqSort
  have hret : (domMinCover coord pts quads).ret =
      (domSweep coord pSorted qSorted none none []).ret := by
    simp [domMinCover, pSorted, qSorted]
  obtain ⟨hsub, hzcov, trigs, htr_len, htr_nd, htr_pts, hanti⟩ := hs
  have htr_sub : toFset trigs ⊆ toFset pts := fun t ht ↦
    mem_toFset.mpr (htr_pts t (mem_toFset.mp ht))
  have hZ_len : (domMinCover coord pts quads).ret.length ≤ pts.length := by
    rw [hret, ← htr_len, ← card_toFset_of_nodup htr_nd]
    exact (Finset.card_le_card htr_sub).trans (card_toFset_le pts)
  refine ⟨by simpa only [hret] using hsub, by simpa only [hret] using hzcov, hZ_len, ?_, ?_⟩
  · intro w hw_nn hw_cov
    have hcard_le : ((toFset (domMinCover coord pts quads).ret).card : ℝ) ≤ (trigs.length : ℝ) := by
      have h1 : (toFset (domMinCover coord pts quads).ret).card ≤ trigs.length := by
        rw [htr_len, ← hret]; exact card_toFset_le _
      exact_mod_cast h1
    have htr_card : (trigs.length : ℝ) = ∑ _t ∈ toFset trigs, (1 : ℝ) := by
      simp [card_toFset_of_nodup htr_nd]
    calc ((toFset (domMinCover coord pts quads).ret).card : ℝ)
        ≤ ∑ _t ∈ toFset trigs, (1 : ℝ) := htr_card ▸ hcard_le
      _ ≤ ∑ t ∈ toFset trigs, ∑ j : Fin quads.length,
            if t.1 ≤ (coord quads[j]).1 ∧ t.2 ≤ (coord quads[j]).2 then w j else 0 :=
          Finset.sum_le_sum fun t ht ↦ hw_cov t (htr_pts t (mem_toFset.mp ht))
      _ = ∑ j : Fin quads.length, ∑ t ∈ toFset trigs,
            if t.1 ≤ (coord quads[j]).1 ∧ t.2 ≤ (coord quads[j]).2 then w j else 0 :=
          Finset.sum_comm
      _ ≤ ∑ j : Fin quads.length, w j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hex : ∃ t ∈ toFset trigs,
              t.1 ≤ (coord quads[j]).1 ∧ t.2 ≤ (coord quads[j]).2
          · obtain ⟨t₀, ht₀, hdom₀⟩ := hex
            have huniq : ∀ t ∈ toFset trigs,
                (if t.1 ≤ (coord quads[j]).1 ∧ t.2 ≤ (coord quads[j]).2 then w j else 0) =
                if t = t₀ then w j else 0 := fun t ht ↦ by
              by_cases hdom : t.1 ≤ (coord quads[j]).1 ∧ t.2 ≤ (coord quads[j]).2
              · have heq : t = t₀ := hanti quads[j] (List.getElem_mem j.2)
                  t (mem_toFset.mp ht) t₀ (mem_toFset.mp ht₀) hdom hdom₀
                subst heq
                simp only [hdom₀, and_self, ↓reduceIte]
              · have hne : t ≠ t₀ := fun h ↦ hdom (h ▸ hdom₀)
                simp only [hdom, hne, ↓reduceIte]
            rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' _ t₀]
            simp [ht₀]
          · push Not at hex
            have hzero : ∀ t ∈ toFset trigs,
                (if t.1 ≤ (coord quads[j]).1 ∧ t.2 ≤ (coord quads[j]).2 then w j else 0) = 0 := by
              intro t ht
              have hnot : ¬ (t.1 ≤ (coord quads[j]).1 ∧ t.2 ≤ (coord quads[j]).2) :=
                fun ⟨h1, h2⟩ ↦ (hex t ht h1).not_ge h2
              simp only [hnot, ↓reduceIte]
            rw [Finset.sum_eq_zero hzero]
            exact hw_nn j
  · unfold domMinCover
    simp only [TimeM.time_bind]
    have ht1 := timeSortByKey_time_le (fun p : ℝ × ℝ ↦ -p.1) pts
    have ht2 := timeSortByKey_time_le (fun q : Obj ↦ -(coord q).1) quads
    have ht3 := domSweep_time_le coord pSorted qSorted none none []
    rw [hpPerm.length_eq, hqPerm.length_eq] at ht3
    set N := pts.length + quads.length
    have hc1 : pts.length * Nat.clog 2 pts.length ≤ pts.length * Nat.clog 2 N :=
      Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))
    have hc2 : quads.length * Nat.clog 2 quads.length ≤ quads.length * Nat.clog 2 N :=
      Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (by omega))
    have hmul : pts.length * Nat.clog 2 N + quads.length * Nat.clog 2 N =
        N * Nat.clog 2 N := by ring
    change (timeSortByKey (fun p : ℝ × ℝ ↦ -p.1) pts).time +
      ((timeSortByKey (fun q : Obj ↦ -(coord q).1) quads).time +
        (domSweep coord pSorted qSorted none none []).time) ≤ _
    omega

end Papers.arxiv_2305_03985
