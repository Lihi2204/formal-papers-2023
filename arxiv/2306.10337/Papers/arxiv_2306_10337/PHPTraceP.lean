module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randal E. Bryant, "Notes on "Bounds on
   BDD-Based Bucket Elimination''", arXiv:2306.10337, https://arxiv.org/abs/2306.10337. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10337.PHPTracePSem
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Exact P-Bucket Elimination Trace on `PHPₙ`

This module proves the complete stage-by-stage execution trace of BDD-based bucket elimination on
`phpCNF n` (`2 ≤ n`) when the bucket ordering is pigeon-major (`pigeonMajorOrder n`) and the BDD
variable ordering `bddOrder` is **arbitrary**.

## Main results

* `Papers.arxiv_2306_10337.pBucket_stage_holeElim`: for `2 ≤ n` and `1 ≤ t < n`, an ROBDD
  computing `holeElimFn n t` appears in the trace of
  `runBucketElim bddOrder (pigeonMajorOrder n) (phpCNF n)`.
* `Papers.arxiv_2306_10337.pBucket_trace_classified`: for `2 ≤ n`, every ROBDD in the trace of
  `runBucketElim bddOrder (pigeonMajorOrder n) (phpCNF n)` satisfies `IsPTraceFn n u.eval`.
-/

public section

namespace Papers.arxiv_2306_10337

open Cslib.Logic.PL

/-- Exact bucket-table invariant at stage `k` of P-bucket elimination
(`0 ≤ k ≤ (n - 1) * (n + 1) + (n - 1)`). -/
private def PStageInv {n : ℕ} (hn2 : 2 ≤ n) (bddOrder : PHPVar n ≃ Fin (n * (n + 1)))
    (k : ℕ) (st : BucketState (PHPVar n) (n * (n + 1))) : Prop :=
  (∀ u ∈ st.trace, u.IsROBDD bddOrder ∧ IsPTraceFn n u.eval) ∧
  (∀ p : PHPVar n, (pigeonMajorOrder n p : ℕ) < k → st.buckets (pigeonMajorOrder n p) = []) ∧
  (∀ p : PHPVar n, k < (pigeonMajorOrder n p : ℕ) →
    st.buckets (pigeonMajorOrder n p) = (pBucketInitClauses n p).map (OBDD.ofClause bddOrder)) ∧
  (∀ (hk : k < n * (n + 1)),
    let p := (pigeonMajorOrder n).symm ⟨k, hk⟩
    if k = 0 then
      st.buckets ⟨k, hk⟩ = (pBucketInitClauses n p).map (OBDD.ofClause bddOrder)
    else
      ∃ u : OBDD (PHPVar n),
        u.IsROBDD bddOrder ∧
        u ∈ st.trace ∧
        st.buckets ⟨k, hk⟩ = u :: (pBucketInitClauses n p).map (OBDD.ofClause bddOrder) ∧
        (if p.1.val = 0 then
          ∀ σ, u.eval σ = pHole0StageFn n (by omega) p.2.val σ
        else if p.1.val + 1 < n then
          ∀ σ, u.eval σ = pStageFn n p.1 p.2.val σ
        else
          ∀ σ, u.eval σ = pLastHoleFn n (by omega) p.2.val σ))

private theorem kStop_lt {n : ℕ} (hn2 : 2 ≤ n) :
    (n - 1) * (n + 1) + (n - 1) < n * (n + 1) := by
  have h : (n - 1) * (n + 1) + (n + 1) = n * (n + 1) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- Stepping `processBucket` by one bucket under `PStageInv`. -/
private theorem pStageInv_step {n : ℕ} (hn2 : 2 ≤ n) (bddOrder : PHPVar n ≃ Fin (n * (n + 1)))
    (k : ℕ) (hk_lim : k < (n - 1) * (n + 1) + (n - 1)) :
    ∀ {st : BucketState (PHPVar n) (n * (n + 1))},
      PStageInv hn2 bddOrder k st →
      ∃ st' : BucketState (PHPVar n) (n * (n + 1)),
        processBucket bddOrder (pigeonMajorOrder n) ⟨k, Nat.lt_trans hk_lim (kStop_lt hn2)⟩ st =
          .active st' ∧
        PStageInv hn2 bddOrder (k + 1) st' := by
  intro st ⟨htrace, hlt_empty, hgt_init, hcur⟩
  have hk_stop : (n - 1) * (n + 1) + (n - 1) < n * (n + 1) := kStop_lt hn2
  have hk : k < n * (n + 1) := Nat.lt_trans hk_lim hk_stop
  have hk1 : k + 1 < n * (n + 1) := Nat.lt_of_le_of_lt hk_lim hk_stop
  set p := (pigeonMajorOrder n).symm ⟨k, hk⟩
  set p' := (pigeonMajorOrder n).symm ⟨k + 1, hk1⟩
  have hp_idx : (pigeonMajorOrder n p : ℕ) = k := by simp [p]
  have hp'_idx : (pigeonMajorOrder n p' : ℕ) = k + 1 := by simp [p']
  have hp_val : p.1.val * (n + 1) + p.2.val = k := by
    rw [← pigeonMajorOrder_apply_val, hp_idx]
  let holeBDDs : List (OBDD (PHPVar n)) :=
    (((List.finRange (n + 1)).filter (p.2 < ·)).map (phpHoleClause n p.1 p.2)).map
      (OBDD.ofClause bddOrder)
  have hhole_take_eval : ∀ r σ,
      ((holeBDDs.take r).all fun w => w.eval σ) = holeClausesPrefix n p.1 p.2 r σ := by
    intro r σ
    rw [holeClausesPrefix_eq_all]
    simp only [holeBDDs, List.map_map, ← List.map_take, List.all_map]
    congr 1
    funext x
    simp [Function.comp_def]
  have hcur_k :
      if k = 0 then
        st.buckets ⟨k, hk⟩ = (pBucketInitClauses n p).map (OBDD.ofClause bddOrder)
      else
        ∃ u : OBDD (PHPVar n),
          u.IsROBDD bddOrder ∧
          u ∈ st.trace ∧
          st.buckets ⟨k, hk⟩ = u :: (pBucketInitClauses n p).map (OBDD.ofClause bddOrder) ∧
          (if p.1.val = 0 then
            ∀ σ, u.eval σ = pHole0StageFn n (by omega) p.2.val σ
          else if p.1.val + 1 < n then
            ∀ σ, u.eval σ = pStageFn n p.1 p.2.val σ
          else
            ∀ σ, u.eval σ = pLastHoleFn n (by omega) p.2.val σ) := hcur hk
  by_cases hp1_0 : p.1.val = 0
  · -- Regime P1: Hole `0`
    have hp1_eq : p.1 = ⟨0, by omega⟩ := Fin.ext hp1_0
    have hp_pair : (⟨0, by omega⟩, p.2) = p := Prod.ext hp1_eq.symm rfl
    have hp2_k : p.2.val = k := by rw [hp1_0, zero_mul, zero_add] at hp_val; exact hp_val
    have hinit_p : (pBucketInitClauses n p).map (OBDD.ofClause bddOrder) =
        OBDD.ofClause bddOrder (phpPigeonClause n p.2) :: holeBDDs := by
      rw [pBucketInitClauses_eq_zero hp1_0, List.map_cons]
    by_cases hk0 : k = 0
    · -- `k = 0`: `p = (0, 0)`, bucket has `[Pigeon_0] ++ holeBDDs`
      have hp2_0 : p.2.val = 0 := by omega
      have hbk : st.buckets ⟨k, hk⟩ =
          OBDD.ofClause bddOrder (phpPigeonClause n p.2) :: holeBDDs := by
        split_ifs at hcur_k
        exact hcur_k.trans hinit_p
      have hp0_true : ∀ σ, pHole0StageFn n (by omega) p.2.val σ = true := fun σ => by
        rw [hp2_0, pHole0StageFn_zero]
      have hacc_eval : ∀ r σ,
          ((holeBDDs.take r).foldl (OBDD.and bddOrder)
            (OBDD.ofClause bddOrder (phpPigeonClause n p.2))).eval σ =
            (pHole0StageFn n (by omega) p.2.val σ && (phpPigeonClause n p.2).eval σ &&
              holeClausesPrefix n ⟨0, by omega⟩ p.2 r σ) := by
        intro r σ
        rw [eval_foldl_and, hhole_take_eval, hp0_true, OBDD.eval_ofClause, hp1_eq]
        simp
      have hacc_robdd : ∀ r,
          ((holeBDDs.take r).foldl (OBDD.and bddOrder)
            (OBDD.ofClause bddOrder (phpPigeonClause n p.2))).IsROBDD bddOrder :=
        fun r => isROBDD_foldl_and bddOrder (OBDD.isROBDD_ofClause bddOrder _)
          (fun w hw => by
            have := List.mem_of_mem_take hw
            simp only [holeBDDs, List.mem_map] at this
            rcases this with ⟨c, _, rfl⟩
            exact OBDD.isROBDD_ofClause bddOrder c)
      have hstay : ∀ r, 1 ≤ r → r ≤ holeBDDs.length →
          let acc := (holeBDDs.take r).foldl (OBDD.and bddOrder)
            (OBDD.ofClause bddOrder (phpPigeonClause n p.2))
          ∃ h : acc.vars.Nonempty,
            pigeonMajorOrder n (acc.bvar (pigeonMajorOrder n) h) = ⟨k, hk⟩ := by
        intro r _ _
        obtain ⟨h, hb⟩ := pHole0_acc_bvar hn2 bddOrder p.2 r (hacc_robdd r) (hacc_eval r)
        exact ⟨h, hb.trans (by rw [← hp1_eq]; exact Equiv.apply_symm_apply _ _)⟩
      set finalAcc := holeBDDs.foldl (OBDD.and bddOrder)
        (OBDD.ofClause bddOrder (phpPigeonClause n p.2))
      set v := OBDD.existsVar bddOrder ((pigeonMajorOrder n).symm ⟨k, hk⟩) finalAcc
      have hfinal_robdd : finalAcc.IsROBDD bddOrder := by
        simpa [finalAcc] using hacc_robdd holeBDDs.length
      have hv_robdd : v.IsROBDD bddOrder := OBDD.isROBDD_existsVar _ hfinal_robdd
      have hv_eval : ∀ σ, v.eval σ = pHole0StageFn n (by omega) (p.2.val + 1) σ := by
        intro σ
        rw [Bool.eq_iff_iff, OBDD.eval_existsVar _ hfinal_robdd.isOrdered]
        have hfev : ∀ τ, finalAcc.eval τ =
            (pHole0StageFn n (by omega) p.2.val τ && (phpPigeonClause n p.2).eval τ &&
              holeClausesPrefix n ⟨0, by omega⟩ p.2
                ((List.finRange (n + 1)).filter (p.2 < ·)).length τ) := by
          intro τ
          have := hacc_eval holeBDDs.length τ
          rw [List.take_length] at this
          simpa [finalAcc, holeBDDs] using this
        have hstep := exists_pHole0_step (by omega : 0 < n) p.2 σ
        rw [hp_pair] at hstep
        simpa [hfev, Bool.and_eq_true, and_assoc, p] using hstep
      have hp'_eq : p' = (⟨0, by omega⟩, ⟨1, by omega⟩) := by
        apply (pigeonMajorOrder n).injective
        apply Fin.ext
        rw [hp'_idx, pigeonMajorOrder_apply_val]
        simp [hk0]
      have hv_bvar : ∃ h : v.vars.Nonempty,
          pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) h) = ⟨k + 1, hk1⟩ := by
        obtain ⟨h, hb⟩ := pHole0_stage_bvar hn2 bddOrder ⟨1, by omega⟩ Nat.zero_lt_one hv_robdd
          (by simpa [hp2_0] using hv_eval)
        exact ⟨h, hb.trans (by rw [← hp'_eq]; exact Equiv.apply_symm_apply _ _)⟩
      obtain ⟨hv_ne, hv_idx⟩ := hv_bvar
      have hj₁_ne : pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) ≠ ⟨k, hk⟩ := by
        rw [hv_idx]; intro h; have : k + 1 = k := congrArg Fin.val h; omega
      obtain ⟨st', hproc, hbk', hbj₁', hboth', hv_tr, htr'⟩ :=
        processBucket_fold_stay bddOrder (pigeonMajorOrder n) ⟨k, hk⟩ hbk hstay hv_ne hj₁_ne
      refine ⟨st', hproc, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases htr' w hw with h1 | rfl | ⟨r, _, _, rfl⟩
        · exact htrace w h1
        · exact ⟨hv_robdd, IsPTraceFn.hole0Stage (by omega) (p.2.val + 1) hv_eval⟩
        · exact ⟨hacc_robdd r, IsPTraceFn.hole0Acc (by omega) p.2 r (hacc_eval r)⟩
      · intro q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq1 | hq2
        · omega
        · have : pigeonMajorOrder n q = ⟨k, hk⟩ := Fin.ext hq2
          rw [this]; exact hbk'
      · intro q hq
        have hne1 : pigeonMajorOrder n q ≠ ⟨k, hk⟩ :=
          fun h => by have : (pigeonMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
        have hne2 : pigeonMajorOrder n q ≠
            pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) := by
          rw [hv_idx]; intro h; have : (pigeonMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
          omega
        rw [hboth' _ hne1 hne2]
        exact hgt_init q (by omega)
      · intro hk1'
        have hk1_ne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [hk1_ne0, ↓reduceIte]
        have hidx_eq : pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) = ⟨k + 1, hk1'⟩ :=
          Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hv_idx)
        refine ⟨v, hv_robdd, hv_tr, ?_, ?_⟩
        · rw [← hidx_eq, hbj₁', hidx_eq]
          congr 1
          have := hgt_init p' (by rw [hp'_idx]; omega)
          simpa [p'] using this
        · change if p'.1.val = 0 then
              ∀ σ, v.eval σ = pHole0StageFn n (by omega) p'.2.val σ
            else if p'.1.val + 1 < n then
              ∀ σ, v.eval σ = pStageFn n p'.1 p'.2.val σ
            else
              ∀ σ, v.eval σ = pLastHoleFn n (by omega) p'.2.val σ
          have hp'1 : p'.1.val = 0 := by rw [hp'_eq]
          have hp'2 : p'.2.val = 1 := by rw [hp'_eq]
          simp only [hp'1, ↓reduceIte, hp'2]
          simpa [hp2_0] using hv_eval
    · -- `k > 0`, `p.1.val = 0`: `p = (0, s)` with `1 ≤ s ≤ n`
      simp only [hk0, ↓reduceIte, hp1_0] at hcur_k
      obtain ⟨u, hu_robdd, _, hbk_u, hu_eval⟩ := hcur_k
      have hbk : st.buckets ⟨k, hk⟩ =
          u :: OBDD.ofClause bddOrder (phpPigeonClause n p.2) :: holeBDDs := by
        rw [hbk_u, hinit_p]
      let rest := OBDD.ofClause bddOrder (phpPigeonClause n p.2) :: holeBDDs
      have hacc_eval : ∀ r, 1 ≤ r → r ≤ rest.length → ∀ σ,
          ((rest.take r).foldl (OBDD.and bddOrder) u).eval σ =
            (pHole0StageFn n (by omega) p.2.val σ && (phpPigeonClause n p.2).eval σ &&
              holeClausesPrefix n ⟨0, by omega⟩ p.2 (r - 1) σ) := by
        intro r hr1 _ σ
        cases r with
        | zero => omega
        | succ r' =>
          simp only [rest, List.take_succ_cons, List.foldl_cons, Nat.add_sub_cancel]
          rw [eval_foldl_and, hhole_take_eval, OBDD.eval_and, hu_eval, OBDD.eval_ofClause, hp1_eq]
      have hacc_robdd : ∀ r, ((rest.take r).foldl (OBDD.and bddOrder) u).IsROBDD bddOrder :=
        fun r => isROBDD_foldl_and bddOrder hu_robdd fun w hw => by
          have := List.mem_of_mem_take hw
          simp only [rest, holeBDDs, List.mem_cons, List.mem_map] at this
          rcases this with rfl | ⟨c, _, rfl⟩ <;> exact OBDD.isROBDD_ofClause bddOrder _
      have hstay : ∀ r, 1 ≤ r → r ≤ rest.length →
          let acc := (rest.take r).foldl (OBDD.and bddOrder) u
          ∃ h : acc.vars.Nonempty,
            pigeonMajorOrder n (acc.bvar (pigeonMajorOrder n) h) = ⟨k, hk⟩ := by
        intro r hr1 hr2
        obtain ⟨h, hb⟩ := pHole0_acc_bvar hn2 bddOrder p.2 (r - 1) (hacc_robdd r)
          (hacc_eval r hr1 hr2)
        exact ⟨h, hb.trans (by rw [← hp1_eq]; exact Equiv.apply_symm_apply _ _)⟩
      set finalAcc := rest.foldl (OBDD.and bddOrder) u
      set v := OBDD.existsVar bddOrder ((pigeonMajorOrder n).symm ⟨k, hk⟩) finalAcc
      have hfinal_robdd : finalAcc.IsROBDD bddOrder := by
        simpa [finalAcc] using hacc_robdd rest.length
      have hv_robdd : v.IsROBDD bddOrder := OBDD.isROBDD_existsVar _ hfinal_robdd
      have hv_eval : ∀ σ, v.eval σ = pHole0StageFn n (by omega) (p.2.val + 1) σ := by
        intro σ
        rw [Bool.eq_iff_iff, OBDD.eval_existsVar _ hfinal_robdd.isOrdered]
        have hfev : ∀ τ, finalAcc.eval τ =
            (pHole0StageFn n (by omega) p.2.val τ && (phpPigeonClause n p.2).eval τ &&
              holeClausesPrefix n ⟨0, by omega⟩ p.2
                ((List.finRange (n + 1)).filter (p.2 < ·)).length τ) := by
          intro τ
          have := hacc_eval rest.length (by simp [rest]) le_rfl τ
          rw [List.take_length] at this
          simpa [finalAcc, rest, holeBDDs] using this
        have hstep := exists_pHole0_step (by omega : 0 < n) p.2 σ
        rw [hp_pair] at hstep
        simpa [hfev, Bool.and_eq_true, and_assoc, p] using hstep
      have hv_bvar : ∃ h : v.vars.Nonempty,
          pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) h) = ⟨k + 1, hk1⟩ := by
        by_cases hsn : p.2.val < n
        · have hp'_eq : p' = (⟨0, by omega⟩, ⟨p.2.val + 1, by omega⟩) := by
            apply (pigeonMajorOrder n).injective; apply Fin.ext
            rw [hp'_idx, pigeonMajorOrder_apply_val]
            simp only [zero_mul, zero_add]
            omega
          obtain ⟨h, hb⟩ := pHole0_stage_bvar hn2 bddOrder ⟨p.2.val + 1, by omega⟩
            (Nat.succ_pos _) hv_robdd hv_eval
          exact ⟨h, hb.trans (by rw [← hp'_eq]; exact Equiv.apply_symm_apply _ _)⟩
        · have hsn_eq : p.2.val = n := by omega
          have hp'_eq : p' = (⟨1, hn2⟩, ⟨0, Nat.zero_lt_succ n⟩) := by
            apply (pigeonMajorOrder n).injective; apply Fin.ext
            rw [hp'_idx, pigeonMajorOrder_apply_val]
            simp only [one_mul, add_zero]
            omega
          have hv_elim : ∀ σ, v.eval σ = holeElimFn n 1 σ := fun σ => by
            rw [hv_eval, hsn_eq, pHole0StageFn_end]
          obtain ⟨h, hb⟩ := holeElimFn_bvar ⟨1, hn2⟩ le_rfl bddOrder hv_robdd hv_elim
          exact ⟨h, hb.trans (by rw [← hp'_eq]; exact Equiv.apply_symm_apply _ _)⟩
      obtain ⟨hv_ne, hv_idx⟩ := hv_bvar
      have hj₁_ne : pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) ≠ ⟨k, hk⟩ := by
        rw [hv_idx]; intro h; have : k + 1 = k := congrArg Fin.val h; omega
      obtain ⟨st', hproc, hbk', hbj₁', hboth', hv_tr, htr'⟩ :=
        processBucket_fold_stay bddOrder (pigeonMajorOrder n) ⟨k, hk⟩ hbk hstay hv_ne hj₁_ne
      refine ⟨st', hproc, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases htr' w hw with h1 | rfl | ⟨r, hr1, hr2, rfl⟩
        · exact htrace w h1
        · exact ⟨hv_robdd, IsPTraceFn.hole0Stage (by omega) (p.2.val + 1) hv_eval⟩
        · exact ⟨hacc_robdd r, IsPTraceFn.hole0Acc (by omega) p.2 (r - 1) (hacc_eval r hr1 hr2)⟩
      · intro q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq1 | hq2
        · have hne1 : pigeonMajorOrder n q ≠ ⟨k, hk⟩ :=
            fun h => by have : (pigeonMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
          have hne2 : pigeonMajorOrder n q ≠
              pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) := by
            rw [hv_idx]; intro h; have : (pigeonMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
            omega
          rw [hboth' _ hne1 hne2]; exact hlt_empty q hq1
        · have : pigeonMajorOrder n q = ⟨k, hk⟩ := Fin.ext hq2
          rw [this]; exact hbk'
      · intro q hq
        have hne1 : pigeonMajorOrder n q ≠ ⟨k, hk⟩ :=
          fun h => by have : (pigeonMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
        have hne2 : pigeonMajorOrder n q ≠
            pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) := by
          rw [hv_idx]; intro h; have : (pigeonMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
          omega
        rw [hboth' _ hne1 hne2]
        exact hgt_init q (by omega)
      · intro hk1'
        have hk1_ne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [hk1_ne0, ↓reduceIte]
        have hidx_eq : pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) = ⟨k + 1, hk1'⟩ :=
          Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hv_idx)
        refine ⟨v, hv_robdd, hv_tr, ?_, ?_⟩
        · rw [← hidx_eq, hbj₁', hidx_eq]
          congr 1
          have := hgt_init p' (by rw [hp'_idx]; omega)
          simpa [p'] using this
        · change if p'.1.val = 0 then
              ∀ σ, v.eval σ = pHole0StageFn n (by omega) p'.2.val σ
            else if p'.1.val + 1 < n then
              ∀ σ, v.eval σ = pStageFn n p'.1 p'.2.val σ
            else
              ∀ σ, v.eval σ = pLastHoleFn n (by omega) p'.2.val σ
          by_cases hsn : p.2.val < n
          · have hp'_eq : p' = (⟨0, by omega⟩, ⟨p.2.val + 1, by omega⟩) := by
              apply (pigeonMajorOrder n).injective; apply Fin.ext
              rw [hp'_idx, pigeonMajorOrder_apply_val]; simp only [zero_mul, zero_add]; omega
            have hp'1 : p'.1.val = 0 := by rw [hp'_eq]
            have hp'2 : p'.2.val = p.2.val + 1 := by rw [hp'_eq]
            simp only [hp'1, ↓reduceIte, hp'2]
            exact hv_eval
          · have hsn_eq : p.2.val = n := by omega
            have hp'_eq : p' = (⟨1, hn2⟩, ⟨0, Nat.zero_lt_succ n⟩) := by
              apply (pigeonMajorOrder n).injective; apply Fin.ext
              rw [hp'_idx, pigeonMajorOrder_apply_val]; simp only [one_mul, add_zero]; omega
            have hp'1 : p'.1.val = 1 := by rw [hp'_eq]
            have hp'2 : p'.2.val = 0 := by rw [hp'_eq]
            have hv_elim : ∀ σ, v.eval σ = holeElimFn n 1 σ := fun σ => by
              rw [hv_eval, hsn_eq, pHole0StageFn_end]
            simp only [hp'1, Nat.one_ne_zero, ↓reduceIte, hp'2]
            split_ifs with hlt2
            · intro σ; rw [hv_elim, pStageFn_zero, hp'1]
            · have hn1 : n - 1 = 1 := by omega
              intro σ; rw [hv_elim, pLastHoleFn_zero, hn1]
  · -- `p.1.val ≥ 1` (so `k > 0`)
    have hk_ne0 : k ≠ 0 := by
      have : 1 * (n + 1) ≤ p.1.val * (n + 1) :=
        Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hp1_0)
      omega
    have hinit_p : (pBucketInitClauses n p).map (OBDD.ofClause bddOrder) = holeBDDs := by
      rw [pBucketInitClauses_eq_ne_zero hp1_0]
    simp only [hk_ne0, ↓reduceIte, hp1_0] at hcur_k
    by_cases hp1_mid : p.1.val + 1 < n
    · -- Regime P2: Middle hole `1 ≤ p.1.val < n - 1`
      simp only [hp1_mid, ↓reduceIte] at hcur_k
      obtain ⟨u, hu_robdd, _, hbk_u, hu_eval⟩ := hcur_k
      have hbk : st.buckets ⟨k, hk⟩ = u :: holeBDDs := by rw [hbk_u, hinit_p]
      have hacc_eval : ∀ r σ,
          ((holeBDDs.take r).foldl (OBDD.and bddOrder) u).eval σ =
            (pStageFn n p.1 p.2.val σ && holeClausesPrefix n p.1 p.2 r σ) := by
        intro r σ
        rw [eval_foldl_and, hhole_take_eval, hu_eval]
      have hacc_robdd : ∀ r, ((holeBDDs.take r).foldl (OBDD.and bddOrder) u).IsROBDD bddOrder :=
        fun r => isROBDD_foldl_and bddOrder hu_robdd fun w hw => by
          have := List.mem_of_mem_take hw
          simp only [holeBDDs, List.mem_map] at this
          rcases this with ⟨c, _, rfl⟩
          exact OBDD.isROBDD_ofClause bddOrder c
      have hstay : ∀ r, 1 ≤ r → r ≤ holeBDDs.length →
          let acc := (holeBDDs.take r).foldl (OBDD.and bddOrder) u
          ∃ h : acc.vars.Nonempty,
            pigeonMajorOrder n (acc.bvar (pigeonMajorOrder n) h) = ⟨k, hk⟩ := by
        intro r _ hr2
        have hr2' : r ≤ ((List.finRange (n + 1)).filter (p.2 < ·)).length := by
          simpa [holeBDDs] using hr2
        obtain ⟨h, hb⟩ := pStage_acc_bvar p.1 (Nat.pos_of_ne_zero hp1_0) hp1_mid bddOrder p.2 r
          hr2' (hacc_robdd r) (hacc_eval r)
        exact ⟨h, hb.trans (Equiv.apply_symm_apply _ _)⟩
      set finalAcc := holeBDDs.foldl (OBDD.and bddOrder) u
      set v := OBDD.existsVar bddOrder ((pigeonMajorOrder n).symm ⟨k, hk⟩) finalAcc
      have hfinal_robdd : finalAcc.IsROBDD bddOrder := by
        simpa [finalAcc] using hacc_robdd holeBDDs.length
      have hv_robdd : v.IsROBDD bddOrder := OBDD.isROBDD_existsVar _ hfinal_robdd
      have hv_eval : ∀ σ, v.eval σ = pStageFn n p.1 (p.2.val + 1) σ := by
        intro σ
        rw [Bool.eq_iff_iff, OBDD.eval_existsVar _ hfinal_robdd.isOrdered]
        have hfev : ∀ τ, finalAcc.eval τ =
            (pStageFn n p.1 p.2.val τ &&
              holeClausesPrefix n p.1 p.2
                ((List.finRange (n + 1)).filter (p.2 < ·)).length τ) := by
          intro τ
          have := hacc_eval holeBDDs.length τ
          rw [List.take_length] at this
          simpa [finalAcc, holeBDDs] using this
        have hstep := exists_pStage_step p.1 p.2 σ
        simpa [hfev, Bool.and_eq_true, p] using hstep
      have hv_bvar : ∃ h : v.vars.Nonempty,
          pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) h) = ⟨k + 1, hk1⟩ := by
        by_cases hsn : p.2.val < n
        · have hp'_eq : p' = (p.1, ⟨p.2.val + 1, by omega⟩) := by
            apply (pigeonMajorOrder n).injective; apply Fin.ext
            rw [hp'_idx, pigeonMajorOrder_apply_val]; simp only; omega
          obtain ⟨h, hb⟩ := pStage_acc_bvar p.1 (Nat.pos_of_ne_zero hp1_0) hp1_mid bddOrder
            ⟨p.2.val + 1, by omega⟩ 0 (Nat.zero_le _) hv_robdd (by
              intro σ; rw [hv_eval, holeClausesPrefix_zero, Bool.and_true])
          exact ⟨h, hb.trans (by rw [← hp'_eq]; exact Equiv.apply_symm_apply _ _)⟩
        · have hsn_eq : p.2.val = n := by omega
          have hp'_eq : p' = (⟨p.1.val + 1, hp1_mid⟩, ⟨0, Nat.zero_lt_succ n⟩) := by
            apply (pigeonMajorOrder n).injective; apply Fin.ext
            rw [hp'_idx, pigeonMajorOrder_apply_val]; simp only; nlinarith
          have hv_elim : ∀ σ, v.eval σ = holeElimFn n (p.1.val + 1) σ := fun σ => by
            rw [hv_eval, hsn_eq, pStageFn_end]
          obtain ⟨h, hb⟩ := holeElimFn_bvar ⟨p.1.val + 1, hp1_mid⟩ (by dsimp only; omega) bddOrder
            hv_robdd hv_elim
          exact ⟨h, hb.trans (by rw [← hp'_eq]; exact Equiv.apply_symm_apply _ _)⟩
      obtain ⟨hv_ne, hv_idx⟩ := hv_bvar
      have hj₁_ne : pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) ≠ ⟨k, hk⟩ := by
        rw [hv_idx]; intro h; have : k + 1 = k := congrArg Fin.val h; omega
      obtain ⟨st', hproc, hbk', hbj₁', hboth', hv_tr, htr'⟩ :=
        processBucket_fold_stay bddOrder (pigeonMajorOrder n) ⟨k, hk⟩ hbk hstay hv_ne hj₁_ne
      refine ⟨st', hproc, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases htr' w hw with h1 | rfl | ⟨r, _, _, rfl⟩
        · exact htrace w h1
        · by_cases hsn : p.2.val < n
          · exact ⟨hv_robdd, IsPTraceFn.midAcc p.1 ⟨p.2.val + 1, by omega⟩ 0 fun σ => by
              rw [hv_eval, holeClausesPrefix_zero, Bool.and_true]⟩
          · have hsn_eq : p.2.val = n := by omega
            exact ⟨hv_robdd, IsPTraceFn.holeElim (p.1.val + 1) fun σ => by
              rw [hv_eval, hsn_eq, pStageFn_end]⟩
        · exact ⟨hacc_robdd r, IsPTraceFn.midAcc p.1 p.2 r (hacc_eval r)⟩
      · intro q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq1 | hq2
        · have hne1 : pigeonMajorOrder n q ≠ ⟨k, hk⟩ :=
            fun h => by have : (pigeonMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
          have hne2 : pigeonMajorOrder n q ≠
              pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) := by
            rw [hv_idx]; intro h; have : (pigeonMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
            omega
          rw [hboth' _ hne1 hne2]; exact hlt_empty q hq1
        · have : pigeonMajorOrder n q = ⟨k, hk⟩ := Fin.ext hq2
          rw [this]; exact hbk'
      · intro q hq
        have hne1 : pigeonMajorOrder n q ≠ ⟨k, hk⟩ :=
          fun h => by have : (pigeonMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
        have hne2 : pigeonMajorOrder n q ≠
            pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) := by
          rw [hv_idx]; intro h; have : (pigeonMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
          omega
        rw [hboth' _ hne1 hne2]
        exact hgt_init q (by omega)
      · intro hk1'
        have hk1_ne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [hk1_ne0, ↓reduceIte]
        have hidx_eq : pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) = ⟨k + 1, hk1'⟩ :=
          Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hv_idx)
        refine ⟨v, hv_robdd, hv_tr, ?_, ?_⟩
        · rw [← hidx_eq, hbj₁', hidx_eq]
          congr 1
          have := hgt_init p' (by rw [hp'_idx]; omega)
          simpa [p'] using this
        · change if p'.1.val = 0 then
              ∀ σ, v.eval σ = pHole0StageFn n (by omega) p'.2.val σ
            else if p'.1.val + 1 < n then
              ∀ σ, v.eval σ = pStageFn n p'.1 p'.2.val σ
            else
              ∀ σ, v.eval σ = pLastHoleFn n (by omega) p'.2.val σ
          by_cases hsn : p.2.val < n
          · have hp'_eq : p' = (p.1, ⟨p.2.val + 1, by omega⟩) := by
              apply (pigeonMajorOrder n).injective; apply Fin.ext
              rw [hp'_idx, pigeonMajorOrder_apply_val]; simp only; omega
            have hp'1 : p'.1 = p.1 := by rw [hp'_eq]
            have hp'2 : p'.2.val = p.2.val + 1 := by rw [hp'_eq]
            rw [hp'1, hp'2]
            simp only [hp1_0, hp1_mid, ↓reduceIte]
            exact hv_eval
          · have hsn_eq : p.2.val = n := by omega
            have hp'_eq : p' = (⟨p.1.val + 1, hp1_mid⟩, ⟨0, Nat.zero_lt_succ n⟩) := by
              apply (pigeonMajorOrder n).injective; apply Fin.ext
              rw [hp'_idx, pigeonMajorOrder_apply_val]; simp only; nlinarith
            have hp'1 : p'.1.val = p.1.val + 1 := by rw [hp'_eq]
            have hp'2 : p'.2.val = 0 := by rw [hp'_eq]
            have hv_elim : ∀ σ, v.eval σ = holeElimFn n (p.1.val + 1) σ := fun σ => by
              rw [hv_eval, hsn_eq, pStageFn_end]
            simp only [show p'.1.val ≠ 0 by omega, ↓reduceIte, hp'2]
            split_ifs with hlt2
            · intro σ; rw [hv_elim, pStageFn_zero, hp'1]
            · have hp1_last : p.1.val + 1 = n - 1 := by omega
              intro σ; rw [hv_elim, hp1_last, pLastHoleFn_zero]
    · -- Regime P3: Last hole `p.1.val = n - 1` and `p.2.val < n - 1`
      have hp1_last : p.1.val = n - 1 := by omega
      have hp1_eq : p.1 = ⟨n - 1, by omega⟩ := Fin.ext hp1_last
      have hp_pair : (⟨n - 1, by omega⟩, p.2) = p := Prod.ext hp1_eq.symm rfl
      have hp2_lt : p.2.val + 1 < n := by rw [hp1_last] at hp_val; omega
      simp only [hp1_mid, ↓reduceIte] at hcur_k
      obtain ⟨u, hu_robdd, _, hbk_u, hu_eval⟩ := hcur_k
      have hbk : st.buckets ⟨k, hk⟩ = u :: holeBDDs := by rw [hbk_u, hinit_p]
      have hacc_eval : ∀ r σ,
          ((holeBDDs.take r).foldl (OBDD.and bddOrder) u).eval σ =
            (pLastHoleFn n (by omega) p.2.val σ &&
              holeClausesPrefix n ⟨n - 1, by omega⟩ p.2 r σ) := by
        intro r σ
        rw [eval_foldl_and, hhole_take_eval, hu_eval, hp1_eq]
      have hacc_robdd : ∀ r, ((holeBDDs.take r).foldl (OBDD.and bddOrder) u).IsROBDD bddOrder :=
        fun r => isROBDD_foldl_and bddOrder hu_robdd fun w hw => by
          have := List.mem_of_mem_take hw
          simp only [holeBDDs, List.mem_map] at this
          rcases this with ⟨c, _, rfl⟩
          exact OBDD.isROBDD_ofClause bddOrder c
      have hstay : ∀ r, 1 ≤ r → r ≤ holeBDDs.length →
          let acc := (holeBDDs.take r).foldl (OBDD.and bddOrder) u
          ∃ h : acc.vars.Nonempty,
            pigeonMajorOrder n (acc.bvar (pigeonMajorOrder n) h) = ⟨k, hk⟩ := by
        intro r _ hr2
        have hr2' : r ≤ ((List.finRange (n + 1)).filter (p.2 < ·)).length := by
          simpa [holeBDDs] using hr2
        obtain ⟨h, hb⟩ := pLastHole_acc_bvar hn2 bddOrder p.2 hp2_lt r hr2'
          (hacc_robdd r) (hacc_eval r)
        exact ⟨h, hb.trans (by rw [← hp1_eq]; exact Equiv.apply_symm_apply _ _)⟩
      set finalAcc := holeBDDs.foldl (OBDD.and bddOrder) u
      set v := OBDD.existsVar bddOrder ((pigeonMajorOrder n).symm ⟨k, hk⟩) finalAcc
      have hfinal_robdd : finalAcc.IsROBDD bddOrder := by
        simpa [finalAcc] using hacc_robdd holeBDDs.length
      have hv_robdd : v.IsROBDD bddOrder := OBDD.isROBDD_existsVar _ hfinal_robdd
      have hv_eval : ∀ σ, v.eval σ = pLastHoleFn n (by omega) (p.2.val + 1) σ := by
        intro σ
        rw [Bool.eq_iff_iff, OBDD.eval_existsVar _ hfinal_robdd.isOrdered]
        have hfev : ∀ τ, finalAcc.eval τ =
            (pLastHoleFn n (by omega) p.2.val τ &&
              holeClausesPrefix n ⟨n - 1, by omega⟩ p.2
                ((List.finRange (n + 1)).filter (p.2 < ·)).length τ) := by
          intro τ
          have := hacc_eval holeBDDs.length τ
          rw [List.take_length] at this
          simpa [finalAcc, holeBDDs] using this
        have hstep := exists_pLastHole_step (by omega : 0 < n) p.2 σ
        rw [hp_pair] at hstep
        simpa [hfev, Bool.and_eq_true, p] using hstep
      have hp'_eq : p' = (⟨n - 1, by omega⟩, ⟨p.2.val + 1, by omega⟩) := by
        have hk_eq : k = (n - 1) * (n + 1) + p.2.val := by rw [← hp_val, hp1_last]
        apply (pigeonMajorOrder n).injective; apply Fin.ext
        rw [hp'_idx, pigeonMajorOrder_apply_val]; dsimp only; omega
      have hv_bvar : ∃ h : v.vars.Nonempty,
          pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) h) = ⟨k + 1, hk1⟩ := by
        have hv_dep : ∃ σ, v.eval (Function.update σ p' false) ≠
            v.eval (Function.update σ p' true) := by
          let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
          let js1 : Fin (n + 1) := ⟨p.2.val + 1, by omega⟩
          let tLast : Fin n := ⟨n - 1, by omega⟩
          let σ : PHPVar n → Bool := fun q => decide (q = (tLast, jn))
          refine ⟨σ, ?_⟩
          have hcard : ∀ b : Bool,
              (Finset.univ.filter fun j : Fin (n + 1) =>
                p.2.val + 1 ≤ j.val ∧ Function.update σ p' b (tLast, j) = true).card =
              1 + if b = true then 1 else 0 := by
            intro b
            have hset : (Finset.univ.filter fun j : Fin (n + 1) =>
                p.2.val + 1 ≤ j.val ∧ Function.update σ p' b (tLast, j) = true) =
                {jn} ∪ (if b = true then {js1} else ∅) := by
              ext j
              by_cases hj : j = js1
              · rw [hj]
                have hne : js1 ≠ jn := fun h => by
                  have : p.2.val + 1 = n := congrArg Fin.val h; omega
                cases b <;> simp [hp'_eq, js1, tLast, hne]
              · have hne : (tLast, j) ≠ p' := by
                  rw [hp'_eq]; intro h; exact hj (congrArg Prod.snd h)
                cases b <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Function.update_of_ne hne, σ, decide_eq_true_eq, Prod.ext_iff, true_and,
                  Finset.mem_union, Finset.mem_singleton, ↓reduceIte, Bool.false_eq_true,
                  Finset.union_empty, hj, or_false]
                · exact ⟨fun h => h.2, fun h => ⟨h ▸ by dsimp only [jn]; omega, h⟩⟩
                · exact ⟨fun h => h.2, fun h => ⟨h ▸ by dsimp only [jn]; omega, h⟩⟩
            rw [hset]
            cases b
            · simp
            · simp only [↓reduceIte]
              rw [Finset.card_union_of_disjoint]
              · simp
              · rw [Finset.disjoint_singleton]
                intro h; have : n = p.2.val + 1 := congrArg Fin.val h; omega
          rw [hv_eval, hv_eval, pLastHoleFn_eq_decide, pLastHoleFn_eq_decide]
          change decide (2 ≤ (Finset.univ.filter fun j : Fin (n + 1) =>
              p.2.val + 1 ≤ j.val ∧ Function.update σ p' false (tLast, j) = true).card) ≠
            decide (2 ≤ (Finset.univ.filter fun j : Fin (n + 1) =>
              p.2.val + 1 ≤ j.val ∧ Function.update σ p' true (tLast, j) = true).card)
          rw [hcard false, hcard true]
          simp
        have hv_min : ∀ y, pigeonMajorOrder n y < pigeonMajorOrder n p' →
            ∀ σ, v.eval (Function.update σ y false) = v.eval (Function.update σ y true) := by
          intro y hy σ
          rw [hv_eval, hv_eval, pLastHoleFn_eq_decide, pLastHoleFn_eq_decide]
          have hlt : y.1 ≠ ⟨n - 1, by omega⟩ ∨ y.2.val < p.2.val + 1 := by
            rw [hp'_eq, pigeonMajorOrder_lt_iff] at hy
            rcases hy with h1 | ⟨_, h2⟩
            · exact Or.inl (ne_of_lt h1)
            · exact Or.inr h2
          congr 1; congr 1; congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right fun hj => ?_
          have hne : ((⟨n - 1, by omega⟩, j) : PHPVar n) ≠ y := by
            intro h
            rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
            have h2' : j.val = y.2.val := congrArg Fin.val h2
            rcases hlt with ha | hb
            · exact ha h1.symm
            · omega
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
        obtain ⟨h, hb⟩ := bvar_eq_of_depends_and_min hv_robdd p' hv_dep hv_min
        exact ⟨h, hb.trans (Equiv.apply_symm_apply _ _)⟩
      obtain ⟨hv_ne, hv_idx⟩ := hv_bvar
      have hj₁_ne : pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) ≠ ⟨k, hk⟩ := by
        rw [hv_idx]; intro h; have : k + 1 = k := congrArg Fin.val h; omega
      obtain ⟨st', hproc, hbk', hbj₁', hboth', hv_tr, htr'⟩ :=
        processBucket_fold_stay bddOrder (pigeonMajorOrder n) ⟨k, hk⟩ hbk hstay hv_ne hj₁_ne
      refine ⟨st', hproc, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases htr' w hw with h1 | rfl | ⟨r, _, _, rfl⟩
        · exact htrace w h1
        · exact ⟨hv_robdd, IsPTraceFn.lastAcc (by omega) ⟨p.2.val + 1, by omega⟩ 0 fun σ => by
            rw [hv_eval, holeClausesPrefix_zero, Bool.and_true]⟩
        · exact ⟨hacc_robdd r, IsPTraceFn.lastAcc (by omega) p.2 r (hacc_eval r)⟩
      · intro q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq1 | hq2
        · have hne1 : pigeonMajorOrder n q ≠ ⟨k, hk⟩ :=
            fun h => by have : (pigeonMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
          have hne2 : pigeonMajorOrder n q ≠
              pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) := by
            rw [hv_idx]; intro h; have : (pigeonMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
            omega
          rw [hboth' _ hne1 hne2]; exact hlt_empty q hq1
        · have : pigeonMajorOrder n q = ⟨k, hk⟩ := Fin.ext hq2
          rw [this]; exact hbk'
      · intro q hq
        have hne1 : pigeonMajorOrder n q ≠ ⟨k, hk⟩ :=
          fun h => by have : (pigeonMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
        have hne2 : pigeonMajorOrder n q ≠
            pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) := by
          rw [hv_idx]; intro h; have : (pigeonMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
          omega
        rw [hboth' _ hne1 hne2]
        exact hgt_init q (by omega)
      · intro hk1'
        have hk1_ne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [hk1_ne0, ↓reduceIte]
        have hidx_eq : pigeonMajorOrder n (v.bvar (pigeonMajorOrder n) hv_ne) = ⟨k + 1, hk1'⟩ :=
          Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hv_idx)
        refine ⟨v, hv_robdd, hv_tr, ?_, ?_⟩
        · rw [← hidx_eq, hbj₁', hidx_eq]
          congr 1
          have := hgt_init p' (by rw [hp'_idx]; omega)
          simpa [p'] using this
        · change if p'.1.val = 0 then
              ∀ σ, v.eval σ = pHole0StageFn n (by omega) p'.2.val σ
            else if p'.1.val + 1 < n then
              ∀ σ, v.eval σ = pStageFn n p'.1 p'.2.val σ
            else
              ∀ σ, v.eval σ = pLastHoleFn n (by omega) p'.2.val σ
          have hp'1 : p'.1.val = n - 1 := by rw [hp'_eq]
          have hp'2 : p'.2.val = p.2.val + 1 := by rw [hp'_eq]
          simp only [show p'.1.val ≠ 0 by omega, show ¬ p'.1.val + 1 < n by omega, ↓reduceIte,
            hp'2]
          exact hv_eval

/-- Inductive invariant holding at every stage `k ≤ (n - 1) * (n + 1) + (n - 1)` of P-bucket
elimination on `phpCNF n` (`2 ≤ n`). -/
private theorem runBucketsUpTo_pStageInv {n : ℕ} (hn2 : 2 ≤ n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) :
    ∀ k : ℕ, k ≤ (n - 1) * (n + 1) + (n - 1) →
      ∃ st : BucketState (PHPVar n) (n * (n + 1)),
        runBucketsUpTo bddOrder (pigeonMajorOrder n) (phpCNF n) k = .active st ∧
        PStageInv hn2 bddOrder k st := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨st, hinit, hbuckets, htrace⟩ :=
      initBuckets_phpCNF_pigeonMajor (by omega : 0 < n) bddOrder
    refine ⟨st, (runBucketsUpTo_zero _ _ _).trans hinit, ?_,
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun p _ => hbuckets p, fun hk => ?_⟩
    · intro u hu
      rw [htrace, phpCNF_eq] at hu
      simp only [List.map_append, List.mem_append, List.map_map, List.mem_map,
        List.mem_finRange, true_and, List.map_flatMap, List.mem_flatMap, phpHoleCNF_eq,
        List.mem_filter, decide_eq_true_eq, Function.comp_apply] at hu
      rcases hu with ⟨j, rfl⟩ | ⟨i, j, k, hjk, rfl⟩
      · exact ⟨OBDD.isROBDD_ofClause bddOrder _,
          IsPTraceFn.pigeonClause j (fun σ => OBDD.eval_ofClause _ _ σ)⟩
      · exact ⟨OBDD.isROBDD_ofClause bddOrder _,
          IsPTraceFn.holeClause i j k hjk (fun σ => OBDD.eval_ofClause _ _ σ)⟩
    · simp only [↓reduceIte]
      have := hbuckets ((pigeonMajorOrder n).symm ⟨0, hk⟩)
      simpa using this
  | succ k ih =>
    intro hk_le
    obtain ⟨st, hprev, hinv⟩ := ih (Nat.le_of_succ_le hk_le)
    obtain ⟨st', hproc, hinv'⟩ := pStageInv_step hn2 bddOrder k (Nat.lt_of_succ_le hk_le) hinv
    have hk : k < n * (n + 1) := Nat.lt_trans (Nat.lt_of_succ_le hk_le) (kStop_lt hn2)
    exact ⟨st', (runBucketsUpTo_succ_active _ _ _ hk hprev).trans hproc, hinv'⟩

/-- **P-bucket stage theorem**: for `2 ≤ n` and `1 ≤ t < n`, running BDD-based bucket
elimination on `phpCNF n` with pigeon-major bucket ordering and ANY BDD variable ordering
produces an ROBDD computing `holeElimFn n t` in its trace. -/
theorem pBucket_stage_holeElim {n t : ℕ} (hn2 : 2 ≤ n) (ht1 : 1 ≤ t) (ht2 : t < n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) :
    ∃ u : OBDD (PHPVar n),
      u ∈ (runBucketElim bddOrder (pigeonMajorOrder n) (phpCNF n)).trace ∧
      u.IsROBDD bddOrder ∧
      ∀ σ, u.eval σ = holeElimFn n t σ := by
  have hk_le : t * (n + 1) ≤ (n - 1) * (n + 1) + (n - 1) := by
    have : t ≤ n - 1 := by omega
    nlinarith
  obtain ⟨st, hact, _, _, _, hcur⟩ := runBucketsUpTo_pStageInv hn2 bddOrder (t * (n + 1)) hk_le
  have hk_lt : t * (n + 1) < n * (n + 1) := by nlinarith
  have hk_ne0 : t * (n + 1) ≠ 0 := by nlinarith
  have hp_eq : (pigeonMajorOrder n).symm ⟨t * (n + 1), hk_lt⟩ =
      (⟨t, ht2⟩, ⟨0, Nat.zero_lt_succ n⟩) := by
    apply (pigeonMajorOrder n).injective; apply Fin.ext
    simp
  have hcur' := hcur hk_lt
  simp only [hk_ne0, ↓reduceIte, hp_eq] at hcur'
  obtain ⟨u, hu_robdd, hu_tr, _, hu_eval⟩ := hcur'
  refine ⟨u, mem_trace_runBucketElim_of_stage bddOrder (pigeonMajorOrder n) (phpCNF n)
    hk_lt.le (by simpa [hact] using hu_tr), hu_robdd, ?_⟩
  simp only [show t ≠ 0 by omega, ↓reduceIte] at hu_eval
  split_ifs at hu_eval with hmid
  · intro σ; rw [hu_eval σ, pStageFn_zero]
  · have ht_eq : t = n - 1 := by omega
    intro σ; rw [hu_eval σ, pLastHoleFn_zero, ht_eq]

/-- **Complete P-bucket trace classification**: for `2 ≤ n` and ANY BDD variable ordering
`bddOrder`, every ROBDD in the full trace of
`runBucketElim bddOrder (pigeonMajorOrder n) (phpCNF n)` is an ROBDD computing a function
satisfying `IsPTraceFn n`. -/
theorem pBucket_trace_classified {n : ℕ} (hn2 : 2 ≤ n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) :
    ∀ u ∈ (runBucketElim bddOrder (pigeonMajorOrder n) (phpCNF n)).trace,
      u.IsROBDD bddOrder ∧ IsPTraceFn n u.eval := by
  let kStop := (n - 1) * (n + 1) + (n - 1)
  have hk_lt : kStop < n * (n + 1) := kStop_lt hn2
  obtain ⟨st, hact, htrace, _, _, hcur⟩ := runBucketsUpTo_pStageInv hn2 bddOrder kStop le_rfl
  have hk_ne0 : kStop ≠ 0 := by
    have : 1 ≤ n - 1 := by omega
    dsimp only [kStop]
    omega
  have hp_eq : (pigeonMajorOrder n).symm ⟨kStop, hk_lt⟩ =
      (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
    apply (pigeonMajorOrder n).injective; apply Fin.ext
    simp [kStop]
  have hcur' := hcur hk_lt
  simp only [hk_ne0, ↓reduceIte, hp_eq, show n - 1 ≠ 0 by omega,
    show ¬ (n - 1) + 1 < n by omega] at hcur'
  obtain ⟨u, hu_robdd, _, hbk_u, hu_eval⟩ := hcur'
  have hfilt_last : ((List.finRange (n + 1)).filter ((⟨n - 1, by omega⟩ : Fin (n + 1)) < ·)) =
      [⟨n, Nat.lt_succ_self n⟩] := by
    have hnd := (List.nodup_finRange (n + 1)).filter ((⟨n - 1, by omega⟩ : Fin (n + 1)) < ·)
    have hmem : ∀ x : Fin (n + 1),
        x ∈ (List.finRange (n + 1)).filter ((⟨n - 1, by omega⟩ : Fin (n + 1)) < ·) ↔
          x = ⟨n, Nat.lt_succ_self n⟩ := by
      intro x
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Fin.lt_def,
        Fin.ext_iff]
      omega
    cases hl : (List.finRange (n + 1)).filter ((⟨n - 1, by omega⟩ : Fin (n + 1)) < ·) with
    | nil => exact absurd ((hmem _).mpr rfl) (by simp [hl])
    | cons a l =>
      have ha : a = ⟨n, Nat.lt_succ_self n⟩ := (hmem a).mp (by simp [hl])
      subst ha
      cases l with
      | nil => rfl
      | cons b l' =>
        rw [hl, List.nodup_cons] at hnd
        have hb : b = ⟨n, Nat.lt_succ_self n⟩ := (hmem b).mp (by simp [hl])
        subst hb
        exact absurd List.mem_cons_self hnd.1
  have hbk_pair : st.buckets ⟨kStop, hk_lt⟩ =
      [u, OBDD.ofClause bddOrder
        (phpHoleClause n ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩)] := by
    rw [pBucketInitClauses_eq_ne_zero (show (⟨n - 1, by omega⟩ : Fin n).val ≠ 0 by
      dsimp only; omega)] at hbk_u
    simpa [hfilt_last] using hbk_u
  have hand0 : OBDD.and bddOrder u
      (OBDD.ofClause bddOrder
        (phpHoleClause n ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩)) =
      OBDD.leaf0 := by
    apply (OBDD.eq_leaf0_iff (OBDD.isROBDD_and hu_robdd (OBDD.isROBDD_ofClause bddOrder _))).mpr
    intro σ
    rw [OBDD.eval_and, hu_eval, OBDD.eval_ofClause, Bool.and_eq_false_iff]
    by_cases h1 : σ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = true
    · by_cases h2 : σ (⟨n - 1, by omega⟩, ⟨n, Nat.lt_succ_self n⟩) = true
      · right
        rw [Bool.eq_false_iff, ne_eq, eval_phpHoleClause]
        simp [h1, h2]
      · left
        rw [pLastHoleFn_eq_decide, decide_eq_false_iff_not]
        have hsub : (Finset.univ.filter fun j : Fin (n + 1) =>
            n - 1 ≤ j.val ∧ σ (⟨n - 1, by omega⟩, j) = true) ⊆ {⟨n - 1, by omega⟩} := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_singleton, Fin.ext_iff]
          by_contra hne
          have hjn : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only at hne ⊢; omega)
          exact h2 (hjn ▸ hj.2)
        have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
        omega
    · left
      rw [pLastHoleFn_eq_decide, decide_eq_false_iff_not]
      have hsub : (Finset.univ.filter fun j : Fin (n + 1) =>
          n - 1 ≤ j.val ∧ σ (⟨n - 1, by omega⟩, j) = true) ⊆ {⟨n, Nat.lt_succ_self n⟩} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_singleton, Fin.ext_iff]
        by_contra hne
        have hj1 : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only at hne ⊢; omega)
        exact h1 (hj1 ▸ hj.2)
      have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
  have hunsat_stop :
      runBucketsUpTo bddOrder (pigeonMajorOrder n) (phpCNF n) (kStop + 1) =
        .unsat (OBDD.leaf0 :: st.trace) (st.ops + 1) := by
    rw [runBucketsUpTo_succ_active _ _ _ hk_lt hact]
    exact processBucket_pair_unsat bddOrder (pigeonMajorOrder n) ⟨kStop, hk_lt⟩ hbk_pair hand0
  have hunsat_all : ∀ k, kStop + 1 ≤ k →
      runBucketsUpTo bddOrder (pigeonMajorOrder n) (phpCNF n) k =
        .unsat (OBDD.leaf0 :: st.trace) (st.ops + 1) := by
    intro k hle
    induction hle with
    | refl => exact hunsat_stop
    | @step j _ ih => exact runBucketsUpTo_succ_unsat _ _ _ ih
  have hfinal := hunsat_all (n * (n + 1)) hk_lt
  intro w hw
  rw [runBucketElim_eq, hfinal, RunOutcome.trace_unsat, List.mem_cons] at hw
  rcases hw with rfl | hw'
  · exact ⟨OBDD.isROBDD_leaf0 bddOrder, IsPTraceFn.false (fun _ => OBDD.eval_leaf0 _)⟩
  · exact htrace w hw'

end Papers.arxiv_2306_10337
