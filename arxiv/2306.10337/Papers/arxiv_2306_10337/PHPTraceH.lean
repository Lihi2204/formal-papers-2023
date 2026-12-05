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

public import Papers.arxiv_2306_10337.PHPTraceHSem
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Exact H-Bucket Elimination Trace on `PHPₙ`

This module proves the complete stage-by-stage execution trace of BDD-based bucket elimination on
`phpCNF n` (`2 ≤ n`) when the bucket ordering is hole-major (`holeMajorOrder n`) and the BDD
variable ordering `bddOrder` is **arbitrary**.

## Main results

* `Papers.arxiv_2306_10337.hBucket_stage_pigeonElim`: for `2 ≤ n` and `1 ≤ t < n`, an ROBDD
  computing `pigeonElimFn n t` appears in the trace of
  `runBucketElim bddOrder (holeMajorOrder n) (phpCNF n)`.
* `Papers.arxiv_2306_10337.hBucket_trace_classified`: for `2 ≤ n`, every ROBDD in the trace of
  `runBucketElim bddOrder (holeMajorOrder n) (phpCNF n)` satisfies `IsHTraceFn n u.eval`.
-/

public section

namespace Papers.arxiv_2306_10337

open Cslib.Logic.PL

private theorem hStop_lt {n : ℕ} (hn2 : 2 ≤ n) : n * n < n * (n + 1) := by
  rw [Nat.mul_succ]; omega

private theorem hStop_pred_lt {n : ℕ} (hn2 : 2 ≤ n) : n * n - 1 < n * (n + 1) := by
  have := hStop_lt hn2; omega

private theorem hStop_pred_eq {n : ℕ} (hn2 : 2 ≤ n) : (n - 1) * n + (n - 1) = n * n - 1 := by
  have h1 : (n - 1) * n + n = n * n := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
  have h2 : 1 ≤ n * n := by nlinarith
  omega

/-- Exact bucket-table invariant at stage `k` of H-bucket elimination (`0 ≤ k ≤ n * n - 1`). -/
private def HStageInv {n : ℕ} (bddOrder : PHPVar n ≃ Fin (n * (n + 1)))
    (k : ℕ) (st : BucketState (PHPVar n) (n * (n + 1))) : Prop :=
  (∀ u ∈ st.trace, u.IsROBDD bddOrder ∧ IsHTraceFn n u.eval) ∧
  (∀ p : PHPVar n, (holeMajorOrder n p : ℕ) < k → st.buckets (holeMajorOrder n p) = []) ∧
  (∀ p : PHPVar n, k < (holeMajorOrder n p : ℕ) →
    st.buckets (holeMajorOrder n p) = (pBucketInitClauses n p).map (OBDD.ofClause bddOrder)) ∧
  (∀ (hk : k < n * (n + 1)),
    let p := (holeMajorOrder n).symm ⟨k, hk⟩
    if k = 0 then
      st.buckets ⟨k, hk⟩ = (pBucketInitClauses n p).map (OBDD.ofClause bddOrder)
    else
      ∃ u : OBDD (PHPVar n),
        u.IsROBDD bddOrder ∧
        u ∈ st.trace ∧
        st.buckets ⟨k, hk⟩ = u :: (pBucketInitClauses n p).map (OBDD.ofClause bddOrder) ∧
        (if p.1.val = 0 then
          ∀ σ, u.eval σ = pigeonElimFn n p.2.val σ
        else
          ∀ σ, u.eval σ = hStageFn n p.2 p.1.val σ))

/-- Stepping `processBucket` by one bucket under `HStageInv` (`k < n * n - 1`). -/
private theorem hStageInv_step {n : ℕ} (hn2 : 2 ≤ n) (bddOrder : PHPVar n ≃ Fin (n * (n + 1)))
    (k : ℕ) (hk_lim : k < n * n - 1) :
    ∀ {st : BucketState (PHPVar n) (n * (n + 1))},
      HStageInv bddOrder k st →
      ∃ st' : BucketState (PHPVar n) (n * (n + 1)),
        processBucket bddOrder (holeMajorOrder n) ⟨k, Nat.lt_trans hk_lim (hStop_pred_lt hn2)⟩ st =
          .active st' ∧
        HStageInv bddOrder (k + 1) st' := by
  intro st ⟨htrace, hlt_empty, hgt_init, hcur⟩
  have hk_stop : n * n - 1 < n * (n + 1) := hStop_pred_lt hn2
  have hk : k < n * (n + 1) := Nat.lt_trans hk_lim hk_stop
  have hk1 : k + 1 < n * (n + 1) := Nat.lt_of_le_of_lt hk_lim hk_stop
  set p := (holeMajorOrder n).symm ⟨k, hk⟩
  set p' := (holeMajorOrder n).symm ⟨k + 1, hk1⟩
  have hp_idx : (holeMajorOrder n p : ℕ) = k := by simp [p]
  have hp'_idx : (holeMajorOrder n p' : ℕ) = k + 1 := by simp [p']
  have hp_val : p.2.val * n + p.1.val = k := by
    rw [← holeMajorOrder_apply_val, hp_idx]
  have hp2_lt : p.2.val < n := by
    by_contra hge
    have h1 : n * n ≤ p.2.val * n := Nat.mul_le_mul_right n (Nat.le_of_not_lt hge)
    omega
  have hnot_last : ¬ (p.2.val = n - 1 ∧ p.1.val = n - 1) := by
    rintro ⟨h2, h1⟩
    have := hStop_pred_eq hn2
    rw [h2, h1] at hp_val
    omega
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
            ∀ σ, u.eval σ = pigeonElimFn n p.2.val σ
          else
            ∀ σ, u.eval σ = hStageFn n p.2 p.1.val σ) := hcur hk
  by_cases hk0 : k = 0
  · -- `k = 0`: `p = (0, 0)`, bucket has `[Pigeon_0] ++ holeBDDs`
    have hp1_0 : p.1.val = 0 := by
      have : p.2.val * n + p.1.val = 0 := hp_val.trans hk0
      omega
    have hp2_0 : p.2.val = 0 := by
      have : p.2.val * n = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h | h
      · exact h
      · omega
    have hp2_eq : p.2 = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hp2_0
    have hinit_p : (pBucketInitClauses n p).map (OBDD.ofClause bddOrder) =
        OBDD.ofClause bddOrder (phpPigeonClause n p.2) :: holeBDDs := by
      rw [pBucketInitClauses_eq_zero hp1_0, List.map_cons]
    have hbk : st.buckets ⟨k, hk⟩ =
        OBDD.ofClause bddOrder (phpPigeonClause n p.2) :: holeBDDs := by
      split_ifs at hcur_k
      exact hcur_k.trans hinit_p
    have hacc_eval : ∀ r σ,
        ((holeBDDs.take r).foldl (OBDD.and bddOrder)
          (OBDD.ofClause bddOrder (phpPigeonClause n p.2))).eval σ =
          (hStageFn n p.2 p.1.val σ && holeClausesPrefix n p.1 p.2 r σ) := by
      intro r σ
      rw [eval_foldl_and, hhole_take_eval, OBDD.eval_ofClause, hp1_0, hp2_eq,
        hStageFn_zero_pigeon0]
    have hacc_robdd : ∀ r,
        ((holeBDDs.take r).foldl (OBDD.and bddOrder)
          (OBDD.ofClause bddOrder (phpPigeonClause n p.2))).IsROBDD bddOrder :=
      fun r => isROBDD_foldl_and bddOrder (OBDD.isROBDD_ofClause bddOrder _) fun w hw => by
        have := List.mem_of_mem_take hw
        simp only [holeBDDs, List.mem_map] at this
        rcases this with ⟨c, _, rfl⟩
        exact OBDD.isROBDD_ofClause bddOrder c
    have hstay : ∀ r, 1 ≤ r → r ≤ holeBDDs.length →
        let acc := (holeBDDs.take r).foldl (OBDD.and bddOrder)
          (OBDD.ofClause bddOrder (phpPigeonClause n p.2))
        ∃ h : acc.vars.Nonempty,
          holeMajorOrder n (acc.bvar (holeMajorOrder n) h) = ⟨k, hk⟩ := by
      intro r _ hr2
      have hr2' : r ≤ ((List.finRange (n + 1)).filter (p.2 < ·)).length := by
        simpa [holeBDDs] using hr2
      obtain ⟨h, hb⟩ := hStage_acc_bvar hn2 bddOrder p.2 hp2_lt p.1 r hr2'
        (fun ⟨h1, h2, _⟩ => hnot_last ⟨h1, h2⟩) (hacc_robdd r) (hacc_eval r)
      exact ⟨h, hb.trans (Equiv.apply_symm_apply _ _)⟩
    set finalAcc := holeBDDs.foldl (OBDD.and bddOrder)
      (OBDD.ofClause bddOrder (phpPigeonClause n p.2))
    set v := OBDD.existsVar bddOrder ((holeMajorOrder n).symm ⟨k, hk⟩) finalAcc
    have hfinal_robdd : finalAcc.IsROBDD bddOrder := by
      simpa [finalAcc] using hacc_robdd holeBDDs.length
    have hv_robdd : v.IsROBDD bddOrder := OBDD.isROBDD_existsVar _ hfinal_robdd
    have hv_eval : ∀ σ, v.eval σ = hStageFn n p.2 (p.1.val + 1) σ := by
      intro σ
      rw [Bool.eq_iff_iff, OBDD.eval_existsVar _ hfinal_robdd.isOrdered]
      have hfev : ∀ τ, finalAcc.eval τ =
          (hStageFn n p.2 p.1.val τ &&
            holeClausesPrefix n p.1 p.2
              ((List.finRange (n + 1)).filter (p.2 < ·)).length τ) := by
        intro τ
        have := hacc_eval holeBDDs.length τ
        rw [List.take_length] at this
        simpa [finalAcc, holeBDDs] using this
      have hstep := exists_hStage_step p.2 p.1 σ
      simpa [hfev, Bool.and_eq_true, p] using hstep
    have hp'_eq : p' = (⟨1, hn2⟩, p.2) := by
      apply (holeMajorOrder n).injective; apply Fin.ext
      rw [hp'_idx, holeMajorOrder_apply_val]; dsimp only; omega
    have hv_bvar : ∃ h : v.vars.Nonempty,
        holeMajorOrder n (v.bvar (holeMajorOrder n) h) = ⟨k + 1, hk1⟩ := by
      obtain ⟨h, hb⟩ := hStage_acc_bvar hn2 bddOrder p.2 hp2_lt ⟨1, hn2⟩ 0 (Nat.zero_le _)
        (by simp) hv_robdd (fun σ => by
          rw [hv_eval, holeClausesPrefix_zero, Bool.and_true, hp1_0])
      exact ⟨h, hb.trans (by rw [← hp'_eq]; exact Equiv.apply_symm_apply _ _)⟩
    obtain ⟨hv_ne, hv_idx⟩ := hv_bvar
    have hj₁_ne : holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) ≠ ⟨k, hk⟩ := by
      rw [hv_idx]; intro h; have : k + 1 = k := congrArg Fin.val h; omega
    obtain ⟨st', hproc, hbk', hbj₁', hboth', hv_tr, htr'⟩ :=
      processBucket_fold_stay bddOrder (holeMajorOrder n) ⟨k, hk⟩ hbk hstay hv_ne hj₁_ne
    refine ⟨st', hproc, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rcases htr' w hw with h1 | rfl | ⟨r, _, _, rfl⟩
      · exact htrace w h1
      · exact ⟨hv_robdd, IsHTraceFn.stageAcc p.2 ⟨1, hn2⟩ 0 fun σ => by
          rw [hv_eval, holeClausesPrefix_zero, Bool.and_true, hp1_0]⟩
      · exact ⟨hacc_robdd r, IsHTraceFn.stageAcc p.2 p.1 r (hacc_eval r)⟩
    · intro q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq1 | hq2
      · omega
      · have : holeMajorOrder n q = ⟨k, hk⟩ := Fin.ext hq2
        rw [this]; exact hbk'
    · intro q hq
      have hne1 : holeMajorOrder n q ≠ ⟨k, hk⟩ :=
        fun h => by have : (holeMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
      have hne2 : holeMajorOrder n q ≠
          holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) := by
        rw [hv_idx]; intro h; have : (holeMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h; omega
      rw [hboth' _ hne1 hne2]
      exact hgt_init q (by omega)
    · intro hk1'
      have hk1_ne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hk1_ne0, ↓reduceIte]
      have hidx_eq : holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) = ⟨k + 1, hk1'⟩ :=
        Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hv_idx)
      refine ⟨v, hv_robdd, hv_tr, ?_, ?_⟩
      · rw [← hidx_eq, hbj₁', hidx_eq]
        congr 1
        have := hgt_init p' (by rw [hp'_idx]; omega)
        simpa [p'] using this
      · change if p'.1.val = 0 then
            ∀ σ, v.eval σ = pigeonElimFn n p'.2.val σ
          else
            ∀ σ, v.eval σ = hStageFn n p'.2 p'.1.val σ
        have hp'1 : p'.1.val = 1 := by rw [hp'_eq]
        have hp'2 : p'.2 = p.2 := by rw [hp'_eq]
        simp only [hp'1, Nat.one_ne_zero, ↓reduceIte, hp'2]
        simpa [hp1_0] using hv_eval
  · -- `k > 0`: split on `p.1.val = 0` vs `p.1.val > 0`
    simp only [hk0, ↓reduceIte] at hcur_k
    obtain ⟨u, hu_robdd, _, hbk_u, hu_eval⟩ := hcur_k
    by_cases hp1_0 : p.1.val = 0
    · -- `p = (0, t)` with `1 ≤ t < n`: bucket has `[G_t, Pigeon_t] ++ holeBDDs`
      simp only [hp1_0, ↓reduceIte] at hu_eval
      have hinit_p : (pBucketInitClauses n p).map (OBDD.ofClause bddOrder) =
          OBDD.ofClause bddOrder (phpPigeonClause n p.2) :: holeBDDs := by
        rw [pBucketInitClauses_eq_zero hp1_0, List.map_cons]
      have hbk : st.buckets ⟨k, hk⟩ =
          u :: OBDD.ofClause bddOrder (phpPigeonClause n p.2) :: holeBDDs := by
        rw [hbk_u, hinit_p]
      let rest := OBDD.ofClause bddOrder (phpPigeonClause n p.2) :: holeBDDs
      have hacc_eval : ∀ r, 1 ≤ r → r ≤ rest.length → ∀ σ,
          ((rest.take r).foldl (OBDD.and bddOrder) u).eval σ =
            (hStageFn n p.2 p.1.val σ && holeClausesPrefix n p.1 p.2 (r - 1) σ) := by
        intro r hr1 _ σ
        cases r with
        | zero => omega
        | succ r' =>
          simp only [rest, List.take_succ_cons, List.foldl_cons, Nat.add_sub_cancel]
          rw [eval_foldl_and, hhole_take_eval, OBDD.eval_and, hu_eval, OBDD.eval_ofClause,
            hp1_0, hStageFn_zero]
      have hacc_robdd : ∀ r, ((rest.take r).foldl (OBDD.and bddOrder) u).IsROBDD bddOrder :=
        fun r => isROBDD_foldl_and bddOrder hu_robdd fun w hw => by
          have := List.mem_of_mem_take hw
          simp only [rest, holeBDDs, List.mem_cons, List.mem_map] at this
          rcases this with rfl | ⟨c, _, rfl⟩ <;> exact OBDD.isROBDD_ofClause bddOrder _
      have hstay : ∀ r, 1 ≤ r → r ≤ rest.length →
          let acc := (rest.take r).foldl (OBDD.and bddOrder) u
          ∃ h : acc.vars.Nonempty,
            holeMajorOrder n (acc.bvar (holeMajorOrder n) h) = ⟨k, hk⟩ := by
        intro r hr1 hr2
        have hr2' : r - 1 ≤ ((List.finRange (n + 1)).filter (p.2 < ·)).length := by
          simp only [rest, holeBDDs, List.length_cons, List.length_map] at hr2
          omega
        obtain ⟨h, hb⟩ := hStage_acc_bvar hn2 bddOrder p.2 hp2_lt p.1 (r - 1) hr2'
          (fun ⟨h1, h2, _⟩ => hnot_last ⟨h1, h2⟩) (hacc_robdd r) (hacc_eval r hr1 hr2)
        exact ⟨h, hb.trans (Equiv.apply_symm_apply _ _)⟩
      set finalAcc := rest.foldl (OBDD.and bddOrder) u
      set v := OBDD.existsVar bddOrder ((holeMajorOrder n).symm ⟨k, hk⟩) finalAcc
      have hfinal_robdd : finalAcc.IsROBDD bddOrder := by
        simpa [finalAcc] using hacc_robdd rest.length
      have hv_robdd : v.IsROBDD bddOrder := OBDD.isROBDD_existsVar _ hfinal_robdd
      have hv_eval : ∀ σ, v.eval σ = hStageFn n p.2 (p.1.val + 1) σ := by
        intro σ
        rw [Bool.eq_iff_iff, OBDD.eval_existsVar _ hfinal_robdd.isOrdered]
        have hfev : ∀ τ, finalAcc.eval τ =
            (hStageFn n p.2 p.1.val τ &&
              holeClausesPrefix n p.1 p.2
                ((List.finRange (n + 1)).filter (p.2 < ·)).length τ) := by
          intro τ
          have := hacc_eval rest.length (by simp [rest]) le_rfl τ
          rw [List.take_length] at this
          simpa [finalAcc, rest, holeBDDs] using this
        have hstep := exists_hStage_step p.2 p.1 σ
        simpa [hfev, Bool.and_eq_true, p] using hstep
      have hp'_eq : p' = (⟨1, hn2⟩, p.2) := by
        apply (holeMajorOrder n).injective; apply Fin.ext
        rw [hp'_idx, holeMajorOrder_apply_val]; dsimp only; omega
      have hv_bvar : ∃ h : v.vars.Nonempty,
          holeMajorOrder n (v.bvar (holeMajorOrder n) h) = ⟨k + 1, hk1⟩ := by
        obtain ⟨h, hb⟩ := hStage_acc_bvar hn2 bddOrder p.2 hp2_lt ⟨1, hn2⟩ 0 (Nat.zero_le _)
          (by simp) hv_robdd (fun σ => by
            rw [hv_eval, holeClausesPrefix_zero, Bool.and_true, hp1_0])
        exact ⟨h, hb.trans (by rw [← hp'_eq]; exact Equiv.apply_symm_apply _ _)⟩
      obtain ⟨hv_ne, hv_idx⟩ := hv_bvar
      have hj₁_ne : holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) ≠ ⟨k, hk⟩ := by
        rw [hv_idx]; intro h; have : k + 1 = k := congrArg Fin.val h; omega
      obtain ⟨st', hproc, hbk', hbj₁', hboth', hv_tr, htr'⟩ :=
        processBucket_fold_stay bddOrder (holeMajorOrder n) ⟨k, hk⟩ hbk hstay hv_ne hj₁_ne
      refine ⟨st', hproc, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases htr' w hw with h1 | rfl | ⟨r, hr1, hr2, rfl⟩
        · exact htrace w h1
        · exact ⟨hv_robdd, IsHTraceFn.stageAcc p.2 ⟨1, hn2⟩ 0 fun σ => by
            rw [hv_eval, holeClausesPrefix_zero, Bool.and_true, hp1_0]⟩
        · exact ⟨hacc_robdd r, IsHTraceFn.stageAcc p.2 p.1 (r - 1) (hacc_eval r hr1 hr2)⟩
      · intro q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq1 | hq2
        · have hne1 : holeMajorOrder n q ≠ ⟨k, hk⟩ :=
            fun h => by have : (holeMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
          have hne2 : holeMajorOrder n q ≠
              holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) := by
            rw [hv_idx]; intro h; have : (holeMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
            omega
          rw [hboth' _ hne1 hne2]; exact hlt_empty q hq1
        · have : holeMajorOrder n q = ⟨k, hk⟩ := Fin.ext hq2
          rw [this]; exact hbk'
      · intro q hq
        have hne1 : holeMajorOrder n q ≠ ⟨k, hk⟩ :=
          fun h => by have : (holeMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
        have hne2 : holeMajorOrder n q ≠
            holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) := by
          rw [hv_idx]; intro h; have : (holeMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
          omega
        rw [hboth' _ hne1 hne2]
        exact hgt_init q (by omega)
      · intro hk1'
        have hk1_ne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [hk1_ne0, ↓reduceIte]
        have hidx_eq : holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) = ⟨k + 1, hk1'⟩ :=
          Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hv_idx)
        refine ⟨v, hv_robdd, hv_tr, ?_, ?_⟩
        · rw [← hidx_eq, hbj₁', hidx_eq]
          congr 1
          have := hgt_init p' (by rw [hp'_idx]; omega)
          simpa [p'] using this
        · change if p'.1.val = 0 then
              ∀ σ, v.eval σ = pigeonElimFn n p'.2.val σ
            else
              ∀ σ, v.eval σ = hStageFn n p'.2 p'.1.val σ
          have hp'1 : p'.1.val = 1 := by rw [hp'_eq]
          have hp'2 : p'.2 = p.2 := by rw [hp'_eq]
          simp only [hp'1, Nat.one_ne_zero, ↓reduceIte, hp'2]
          simpa [hp1_0] using hv_eval
    · -- `p = (s, t)` with `1 ≤ s < n`, `0 ≤ t < n`, `¬ (t = n - 1 ∧ s = n - 1)`
      simp only [hp1_0, ↓reduceIte] at hu_eval
      have hinit_p : (pBucketInitClauses n p).map (OBDD.ofClause bddOrder) = holeBDDs := by
        rw [pBucketInitClauses_eq_ne_zero hp1_0]
      have hbk : st.buckets ⟨k, hk⟩ = u :: holeBDDs := by rw [hbk_u, hinit_p]
      have hacc_eval : ∀ r σ,
          ((holeBDDs.take r).foldl (OBDD.and bddOrder) u).eval σ =
            (hStageFn n p.2 p.1.val σ && holeClausesPrefix n p.1 p.2 r σ) := by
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
            holeMajorOrder n (acc.bvar (holeMajorOrder n) h) = ⟨k, hk⟩ := by
        intro r _ hr2
        have hr2' : r ≤ ((List.finRange (n + 1)).filter (p.2 < ·)).length := by
          simpa [holeBDDs] using hr2
        obtain ⟨h, hb⟩ := hStage_acc_bvar hn2 bddOrder p.2 hp2_lt p.1 r hr2'
          (fun ⟨h1, h2, _⟩ => hnot_last ⟨h1, h2⟩) (hacc_robdd r) (hacc_eval r)
        exact ⟨h, hb.trans (Equiv.apply_symm_apply _ _)⟩
      set finalAcc := holeBDDs.foldl (OBDD.and bddOrder) u
      set v := OBDD.existsVar bddOrder ((holeMajorOrder n).symm ⟨k, hk⟩) finalAcc
      have hfinal_robdd : finalAcc.IsROBDD bddOrder := by
        simpa [finalAcc] using hacc_robdd holeBDDs.length
      have hv_robdd : v.IsROBDD bddOrder := OBDD.isROBDD_existsVar _ hfinal_robdd
      have hv_eval : ∀ σ, v.eval σ = hStageFn n p.2 (p.1.val + 1) σ := by
        intro σ
        rw [Bool.eq_iff_iff, OBDD.eval_existsVar _ hfinal_robdd.isOrdered]
        have hfev : ∀ τ, finalAcc.eval τ =
            (hStageFn n p.2 p.1.val τ &&
              holeClausesPrefix n p.1 p.2
                ((List.finRange (n + 1)).filter (p.2 < ·)).length τ) := by
          intro τ
          have := hacc_eval holeBDDs.length τ
          rw [List.take_length] at this
          simpa [finalAcc, holeBDDs] using this
        have hstep := exists_hStage_step p.2 p.1 σ
        simpa [hfev, Bool.and_eq_true, p] using hstep
      have hv_bvar : ∃ h : v.vars.Nonempty,
          holeMajorOrder n (v.bvar (holeMajorOrder n) h) = ⟨k + 1, hk1⟩ := by
        by_cases hsn : p.1.val + 1 < n
        · have hp'_eq : p' = (⟨p.1.val + 1, hsn⟩, p.2) := by
            apply (holeMajorOrder n).injective; apply Fin.ext
            rw [hp'_idx, holeMajorOrder_apply_val]; dsimp only; omega
          obtain ⟨h, hb⟩ := hStage_acc_bvar hn2 bddOrder p.2 hp2_lt ⟨p.1.val + 1, hsn⟩ 0
            (Nat.zero_le _) (by simp) hv_robdd (fun σ => by
              rw [hv_eval, holeClausesPrefix_zero, Bool.and_true])
          exact ⟨h, hb.trans (by rw [← hp'_eq]; exact Equiv.apply_symm_apply _ _)⟩
        · have hsn_eq : p.1.val + 1 = n := by omega
          have hp'_eq : p' = (⟨0, by omega⟩, ⟨p.2.val + 1, by omega⟩) := by
            apply (holeMajorOrder n).injective; apply Fin.ext
            rw [hp'_idx, holeMajorOrder_apply_val]; dsimp only; nlinarith
          have hv_elim : ∀ σ, v.eval σ = pigeonElimFn n (p.2.val + 1) σ := fun σ => by
            rw [hv_eval, hsn_eq, hStageFn_end hp2_lt]
          obtain ⟨h, hb⟩ := pigeonElimFn_bvar (by omega) ⟨p.2.val + 1, by omega⟩
            (by dsimp only; omega) bddOrder hv_robdd hv_elim
          exact ⟨h, hb.trans (by rw [← hp'_eq]; exact Equiv.apply_symm_apply _ _)⟩
      obtain ⟨hv_ne, hv_idx⟩ := hv_bvar
      have hj₁_ne : holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) ≠ ⟨k, hk⟩ := by
        rw [hv_idx]; intro h; have : k + 1 = k := congrArg Fin.val h; omega
      obtain ⟨st', hproc, hbk', hbj₁', hboth', hv_tr, htr'⟩ :=
        processBucket_fold_stay bddOrder (holeMajorOrder n) ⟨k, hk⟩ hbk hstay hv_ne hj₁_ne
      refine ⟨st', hproc, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases htr' w hw with h1 | rfl | ⟨r, _, _, rfl⟩
        · exact htrace w h1
        · by_cases hsn : p.1.val + 1 < n
          · exact ⟨hv_robdd, IsHTraceFn.stageAcc p.2 ⟨p.1.val + 1, hsn⟩ 0 fun σ => by
              rw [hv_eval, holeClausesPrefix_zero, Bool.and_true]⟩
          · have hsn_eq : p.1.val + 1 = n := by omega
            exact ⟨hv_robdd, IsHTraceFn.pigeonElim (p.2.val + 1) fun σ => by
              rw [hv_eval, hsn_eq, hStageFn_end hp2_lt]⟩
        · exact ⟨hacc_robdd r, IsHTraceFn.stageAcc p.2 p.1 r (hacc_eval r)⟩
      · intro q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq1 | hq2
        · have hne1 : holeMajorOrder n q ≠ ⟨k, hk⟩ :=
            fun h => by have : (holeMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
          have hne2 : holeMajorOrder n q ≠
              holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) := by
            rw [hv_idx]; intro h; have : (holeMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
            omega
          rw [hboth' _ hne1 hne2]; exact hlt_empty q hq1
        · have : holeMajorOrder n q = ⟨k, hk⟩ := Fin.ext hq2
          rw [this]; exact hbk'
      · intro q hq
        have hne1 : holeMajorOrder n q ≠ ⟨k, hk⟩ :=
          fun h => by have : (holeMajorOrder n q : ℕ) = k := congrArg Fin.val h; omega
        have hne2 : holeMajorOrder n q ≠
            holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) := by
          rw [hv_idx]; intro h; have : (holeMajorOrder n q : ℕ) = k + 1 := congrArg Fin.val h
          omega
        rw [hboth' _ hne1 hne2]
        exact hgt_init q (by omega)
      · intro hk1'
        have hk1_ne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        simp only [hk1_ne0, ↓reduceIte]
        have hidx_eq : holeMajorOrder n (v.bvar (holeMajorOrder n) hv_ne) = ⟨k + 1, hk1'⟩ :=
          Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val hv_idx)
        refine ⟨v, hv_robdd, hv_tr, ?_, ?_⟩
        · rw [← hidx_eq, hbj₁', hidx_eq]
          congr 1
          have := hgt_init p' (by rw [hp'_idx]; omega)
          simpa [p'] using this
        · change if p'.1.val = 0 then
              ∀ σ, v.eval σ = pigeonElimFn n p'.2.val σ
            else
              ∀ σ, v.eval σ = hStageFn n p'.2 p'.1.val σ
          by_cases hsn : p.1.val + 1 < n
          · have hp'_eq : p' = (⟨p.1.val + 1, hsn⟩, p.2) := by
              apply (holeMajorOrder n).injective; apply Fin.ext
              rw [hp'_idx, holeMajorOrder_apply_val]; dsimp only; omega
            have hp'1 : p'.1.val = p.1.val + 1 := by rw [hp'_eq]
            have hp'2 : p'.2 = p.2 := by rw [hp'_eq]
            simp only [hp'1, Nat.succ_ne_zero, ↓reduceIte, hp'2]
            exact hv_eval
          · have hsn_eq : p.1.val + 1 = n := by omega
            have hp'_eq : p' = (⟨0, by omega⟩, ⟨p.2.val + 1, by omega⟩) := by
              apply (holeMajorOrder n).injective; apply Fin.ext
              rw [hp'_idx, holeMajorOrder_apply_val]; dsimp only; nlinarith
            have hp'1 : p'.1.val = 0 := by rw [hp'_eq]
            have hp'2 : p'.2.val = p.2.val + 1 := by rw [hp'_eq]
            simp only [hp'1, ↓reduceIte, hp'2]
            intro σ; rw [hv_eval, hsn_eq, hStageFn_end hp2_lt]

/-- Inductive invariant holding at every stage `k ≤ n * n - 1` of H-bucket elimination on
`phpCNF n` (`2 ≤ n`). -/
private theorem runBucketsUpTo_hStageInv {n : ℕ} (hn2 : 2 ≤ n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) :
    ∀ k : ℕ, k ≤ n * n - 1 →
      ∃ st : BucketState (PHPVar n) (n * (n + 1)),
        runBucketsUpTo bddOrder (holeMajorOrder n) (phpCNF n) k = .active st ∧
        HStageInv bddOrder k st := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨st, hinit, hbuckets, htrace⟩ :=
      initBuckets_phpCNF_holeMajor (by omega : 0 < n) bddOrder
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
          IsHTraceFn.pigeonClause j (fun σ => OBDD.eval_ofClause _ _ σ)⟩
      · exact ⟨OBDD.isROBDD_ofClause bddOrder _,
          IsHTraceFn.holeClause i j k hjk (fun σ => OBDD.eval_ofClause _ _ σ)⟩
    · simp only [↓reduceIte]
      have := hbuckets ((holeMajorOrder n).symm ⟨0, hk⟩)
      simpa using this
  | succ k ih =>
    intro hk_le
    obtain ⟨st, hprev, hinv⟩ := ih (Nat.le_of_succ_le hk_le)
    obtain ⟨st', hproc, hinv'⟩ := hStageInv_step hn2 bddOrder k (Nat.lt_of_succ_le hk_le) hinv
    have hk : k < n * (n + 1) := Nat.lt_trans (Nat.lt_of_succ_le hk_le) (hStop_pred_lt hn2)
    exact ⟨st', (runBucketsUpTo_succ_active _ _ _ hk hprev).trans hproc, hinv'⟩

/-- **H-bucket stage theorem**: for `2 ≤ n` and `1 ≤ t < n`, running BDD-based bucket
elimination on `phpCNF n` with hole-major bucket ordering and ANY BDD variable ordering
produces an ROBDD computing `pigeonElimFn n t` in its trace. -/
theorem hBucket_stage_pigeonElim {n t : ℕ} (hn2 : 2 ≤ n) (ht1 : 1 ≤ t) (ht2 : t < n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) :
    ∃ u : OBDD (PHPVar n),
      u ∈ (runBucketElim bddOrder (holeMajorOrder n) (phpCNF n)).trace ∧
      u.IsROBDD bddOrder ∧
      ∀ σ, u.eval σ = pigeonElimFn n t σ := by
  have hk_le : t * n ≤ n * n - 1 := by
    have : t ≤ n - 1 := by omega
    have h1 : t * n ≤ (n - 1) * n := Nat.mul_le_mul_right n this
    have h2 := hStop_pred_eq hn2
    omega
  obtain ⟨st, hact, _, _, _, hcur⟩ := runBucketsUpTo_hStageInv hn2 bddOrder (t * n) hk_le
  have hk_lt : t * n < n * (n + 1) := Nat.lt_of_le_of_lt hk_le (hStop_pred_lt hn2)
  have hk_ne0 : t * n ≠ 0 := by nlinarith
  have hp_eq : (holeMajorOrder n).symm ⟨t * n, hk_lt⟩ =
      (⟨0, by omega⟩, ⟨t, by omega⟩) := by
    apply (holeMajorOrder n).injective; apply Fin.ext
    rw [Equiv.apply_symm_apply, holeMajorOrder_apply_val]
    simp
  have hcur' := hcur hk_lt
  simp only [hk_ne0, ↓reduceIte, hp_eq] at hcur'
  obtain ⟨u, hu_robdd, hu_tr, _, hu_eval⟩ := hcur'
  exact ⟨u, mem_trace_runBucketElim_of_stage bddOrder (holeMajorOrder n) (phpCNF n)
    hk_lt.le (by simpa [hact] using hu_tr), hu_robdd, hu_eval⟩

/-- **Complete H-bucket trace classification**: for `2 ≤ n` and ANY BDD variable ordering
`bddOrder`, every ROBDD in the full trace of
`runBucketElim bddOrder (holeMajorOrder n) (phpCNF n)` is an ROBDD computing a function
satisfying `IsHTraceFn n`. -/
theorem hBucket_trace_classified {n : ℕ} (hn2 : 2 ≤ n)
    (bddOrder : PHPVar n ≃ Fin (n * (n + 1))) :
    ∀ u ∈ (runBucketElim bddOrder (holeMajorOrder n) (phpCNF n)).trace,
      u.IsROBDD bddOrder ∧ IsHTraceFn n u.eval := by
  let kStop := n * n - 1
  have hk_lt : kStop < n * (n + 1) := hStop_pred_lt hn2
  have hk1_lt : n * n < n * (n + 1) := hStop_lt hn2
  have hkStop_succ : kStop + 1 = n * n := by
    have : 1 ≤ n * n := by nlinarith
    dsimp only [kStop]; omega
  obtain ⟨st, hact, htrace, _, hgt_init, hcur⟩ :=
    runBucketsUpTo_hStageInv hn2 bddOrder kStop le_rfl
  have hk_ne0 : kStop ≠ 0 := by
    have : 4 ≤ n * n := by nlinarith
    dsimp only [kStop]; omega
  have hp_eq : (holeMajorOrder n).symm ⟨kStop, hk_lt⟩ =
      (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
    apply (holeMajorOrder n).injective; apply Fin.ext
    rw [Equiv.apply_symm_apply, holeMajorOrder_apply_val]
    exact (hStop_pred_eq hn2).symm
  have hcur' := hcur hk_lt
  simp only [hk_ne0, ↓reduceIte, hp_eq, show n - 1 ≠ 0 by omega] at hcur'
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
  let clLast := OBDD.ofClause bddOrder
    (phpHoleClause n ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩)
  have hbk_pair : st.buckets ⟨kStop, hk_lt⟩ = [u, clLast] := by
    rw [pBucketInitClauses_eq_ne_zero (show (⟨n - 1, by omega⟩ : Fin n).val ≠ 0 by
      dsimp only; omega)] at hbk_u
    simpa [hfilt_last, clLast] using hbk_u
  set w := OBDD.and bddOrder u clLast
  have hw_robdd : w.IsROBDD bddOrder :=
    OBDD.isROBDD_and hu_robdd (OBDD.isROBDD_ofClause bddOrder _)
  have hw_eval : ∀ σ, w.eval σ = pigeonElimFn n n σ := fun σ => by
    rw [OBDD.eval_and, hu_eval, OBDD.eval_ofClause, hStageFn_last_and_holeClause hn2]
  have hpNext_idx : holeMajorOrder n (⟨0, by omega⟩, ⟨n, Nat.lt_succ_self n⟩) =
      ⟨n * n, hk1_lt⟩ := by
    apply Fin.ext; rw [holeMajorOrder_apply_val]; simp
  obtain ⟨hw_ne, hw_bvar⟩ := pigeonElimFn_bvar (by omega) ⟨n, Nat.lt_succ_self n⟩
    (by dsimp only; omega) bddOrder hw_robdd hw_eval
  have hw_idx : holeMajorOrder n (w.bvar (holeMajorOrder n) hw_ne) = ⟨n * n, hk1_lt⟩ :=
    hw_bvar.trans hpNext_idx
  have hw_skip : holeMajorOrder n (w.bvar (holeMajorOrder n) hw_ne) ≠ ⟨kStop, hk_lt⟩ := by
    rw [hw_idx]; intro h; have : n * n = kStop := congrArg Fin.val h; omega
  obtain ⟨st₁, hproc₁, _, hbj₁', _, htr₁'⟩ :=
    processBucket_pair_skip bddOrder (holeMajorOrder n) ⟨kStop, hk_lt⟩ hbk_pair hw_ne hw_skip
  have hact₁ : runBucketsUpTo bddOrder (holeMajorOrder n) (phpCNF n) (n * n) = .active st₁ := by
    rw [← hkStop_succ, runBucketsUpTo_succ_active _ _ _ hk_lt hact]
    exact hproc₁
  have hfilt_n : ((List.finRange (n + 1)).filter ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) < ·)) =
      [] := by
    rw [List.filter_eq_nil_iff]
    intro k _
    simp only [decide_eq_true_eq, Fin.lt_def, not_lt]
    exact Nat.le_of_lt_succ k.isLt
  have hbk_next : st₁.buckets ⟨n * n, hk1_lt⟩ =
      [w, OBDD.ofClause bddOrder (phpPigeonClause n ⟨n, Nat.lt_succ_self n⟩)] := by
    rw [← hw_idx, hbj₁', hw_idx, ← hpNext_idx, hgt_init _ (by rw [hpNext_idx]; dsimp only; omega),
      pBucketInitClauses_eq_zero rfl, hfilt_n]
    simp [w]
  have hand0 : OBDD.and bddOrder w
      (OBDD.ofClause bddOrder (phpPigeonClause n ⟨n, Nat.lt_succ_self n⟩)) = OBDD.leaf0 := by
    apply (OBDD.eq_leaf0_iff (OBDD.isROBDD_and hw_robdd (OBDD.isROBDD_ofClause bddOrder _))).mpr
    intro σ
    rw [OBDD.eval_and, hw_eval, OBDD.eval_ofClause, Bool.and_eq_false_iff]
    by_cases h : ∃ i : Fin n, σ (i, ⟨n, Nat.lt_succ_self n⟩) = true
    · left
      rcases h with ⟨i₀, hi₀⟩
      rw [pigeonElimFn_eq_decide, Nat.sub_self, decide_eq_false_iff_not, Nat.le_zero,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro hall
      exact hall (Finset.mem_univ i₀) ⟨⟨n, Nat.lt_succ_self n⟩, le_rfl, hi₀⟩
    · right
      rw [Bool.eq_false_iff, ne_eq, eval_phpPigeonClause]
      exact h
  have hunsat_stop :
      runBucketsUpTo bddOrder (holeMajorOrder n) (phpCNF n) (n * n + 1) =
        .unsat (OBDD.leaf0 :: st₁.trace) (st₁.ops + 1) := by
    rw [runBucketsUpTo_succ_active _ _ _ hk1_lt hact₁]
    exact processBucket_pair_unsat bddOrder (holeMajorOrder n) ⟨n * n, hk1_lt⟩ hbk_next hand0
  have hunsat_all : ∀ k, n * n + 1 ≤ k →
      runBucketsUpTo bddOrder (holeMajorOrder n) (phpCNF n) k =
        .unsat (OBDD.leaf0 :: st₁.trace) (st₁.ops + 1) := by
    intro k hle
    induction hle with
    | refl => exact hunsat_stop
    | @step j _ ih => exact runBucketsUpTo_succ_unsat _ _ _ ih
  have hfinal := hunsat_all (n * (n + 1)) hk1_lt
  intro z hz
  rw [runBucketElim_eq, hfinal, RunOutcome.trace_unsat, List.mem_cons] at hz
  rcases hz with rfl | hz₁
  · exact ⟨OBDD.isROBDD_leaf0 bddOrder, IsHTraceFn.false (fun _ => OBDD.eval_leaf0 _)⟩
  · rw [htr₁', List.mem_cons] at hz₁
    rcases hz₁ with rfl | hz₀
    · exact ⟨hw_robdd, IsHTraceFn.pigeonElim n hw_eval⟩
    · exact htrace z hz₀

end Papers.arxiv_2306_10337
