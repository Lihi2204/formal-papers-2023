module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Uniting General-Graph and
   Geometric-Based Radio Networks via Independence Number Parametrization", arXiv:2303.16832,
   https://arxiv.org/abs/2303.16832. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16832.CompeteSpread

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full `Compete(S)` Protocol Assembly and Correctness

This module assembles the complete distributed `Compete(S)` protocol of Peter Davies,
*Uniting General-Graph and Geometric-Based Radio Networks via Independence Number
Parametrization* (`arXiv:2303.16832`, Algorithms `alg:CC` and `alg:C-B`):

* `msgAtExt`, `unblockedWalkSpread_of_good`: deterministic walk-advance simulation showing that
  `ClusteringsGood`, `SeqSpreadGood`, and `AllICPOk` imply `UnblockedWalkSpreadProp` along
  `optWalkOf G hconn p cl`.
* `competeLargeDiamProtocol`, `competeLargeDiamRounds`, `competeLargeDiamProtocol_correct_whp`:
  4-stage precomputation followed by the multiplexed fine/background ICP loop, proven correct
  w.h.p. via `pipelining_induction` under `LargeDiamRegime`.
* `smallDiamCompeteProtocol`, `smallDiamCompeteRounds`, `smallDiamCompeteProtocol_correct_whp`:
  parameterized wrapper around `smallDiamMaxProtocol` covering the complementary small-diameter or
  large-`|S|` regime with explicit failure bound `n ^ (-c)` and round bound `(uBase n c) ^ 4 * D`.
* `exists_competeProtocol_whp`: unified existence of a `RadioProtocol` solving `Compete(S)` for
  all `n ≥ 2`, `1 ≤ D ≤ n`, `α`, `c`, `sBound` in
  `O(D * max 1 (log_D (min α n)) + sBound * D ^ 0.125 + log^{O(1)} n)` rounds w.h.p.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section DeterministicSimulation

private lemma optGt_of_optLe_right {Msg : Type*} [LinearOrder Msg] {a b c : Option Msg}
    (hle : optLe a b) (hgt : optGt c b = true) : optGt c a = true := by
  rw [optGt_iff] at hgt ⊢
  rcases hgt with ⟨m, hc, hlt⟩
  refine ⟨m, hc, fun m' hm' ↦ ?_⟩
  cases b with
  | none =>
    rw [hm'] at hle
    have hbad := optGt_of_optLe (optGt_some_none m') hle
    rw [optGt_none_left] at hbad
    cases hbad
  | some m'' =>
    rw [hm', optLe_some_iff] at hle
    exact lt_of_le_of_lt hle (hlt m'' rfl)

/-- Capped message trace extending `traceToMsgAt tr` with `some m_max` past `p.TLoop`. -/
noncomputable def msgAtExt {V Msg : Type*} {p : CompeteParams}
    (tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg) (m_max : Msg)
    (r : ℕ) (v : V) : Option Msg :=
  if r ≤ p.TLoop then traceToMsgAt tr r v else some m_max

theorem msgAtExt_of_le {V Msg : Type*} {p : CompeteParams}
    (tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg) (m_max : Msg)
    {r : ℕ} (hr : r ≤ p.TLoop) (v : V) :
    msgAtExt tr m_max r v = traceToMsgAt tr r v := by
  simp [msgAtExt, hr]

theorem msgAtExt_of_gt {V Msg : Type*} {p : CompeteParams}
    (tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg) (m_max : Msg)
    {r : ℕ} (hr : ¬ r ≤ p.TLoop) (v : V) :
    msgAtExt tr m_max r v = some m_max := by
  simp [msgAtExt, hr]

/-- **Deterministic Walk-Advance Simulation Theorem (`unblockedWalkSpread_of_good`)**:
When `ClusteringsGood`, `SeqSpreadGood`, and `AllICPOk` all hold simultaneously on a trace `tr`,
the capped message trace `msgAtExt tr m_max` satisfies `UnblockedWalkSpreadProp` along
`optWalkOf G hconn p cl` with parameters `(p.LMax, p.TStepMax, p.TBase)`. -/
theorem unblockedWalkSpread_of_good {V Msg : Type*} [Fintype V] [DecidableEq V] [LinearOrder Msg]
    {G : SimpleGraph V} (hconn : G.Connected) {n D α c sBound : ℕ}
    (h : LargeDiamRegime n D c sBound) (hcardV : Fintype.card V = n)
    (hKbg : 0 < (mkCompeteParams n D α c sBound).K_bg)
    {cl : V → PrecompClusterings (mkCompeteParams n D α c sBound)}
    (hcl : ClusteringsGood G (mkCompeteParams n D α c sBound) cl)
    {rawSeq : V → Fin (mkCompeteParams n D α c sBound).QSeq →
      scaleRange (mkCompeteParams n D α c sBound).D ×
        Fin (mkCompeteParams n D α c sBound).K_fine}
    (hseq : SeqSpreadGood G hconn (mkCompeteParams n D α c sBound) cl rawSeq)
    {initMsg : V → Option Msg} {m_max : Msg}
    (hmax : ∀ z m, initMsg z = some m → m ≤ m_max)
    {tr : Fin ((mkCompeteParams n D α c sBound).TLoop + 1) →
      V → CompeteLoopState (mkCompeteParams n D α c sBound) Msg}
    (hicp : AllICPOk G (mkCompeteParams n D α c sBound) hKbg cl rawSeq initMsg (traceToMsgAt tr)) :
    let p := mkCompeteParams n D α c sBound
    UnblockedWalkSpreadProp G (precompWeight G p cl) (optWalkOf G hconn p cl)
      p.LMax p.TStepMax p.TBase (msgAtExt tr m_max) := by
  classical
  intro p m_prev m_cur hnext x₀ y i₀ hi₀ t₀ t₁ hhold₀ hunblk htime
  by_cases ht₁_le : t₁ ≤ p.TLoop
  · -- Core case: `t₀ ≤ t₁ ≤ p.TLoop`!
    have ht₀_le : t₀ ≤ t₁ := by
      have hW0 := distW_nonneg hconn (precompWeight_nonneg G p cl)
        ((optWalkOf G hconn p cl x₀ y).getVert i₀) y
      have hTB0 : 0 ≤ p.TBase := by rw [CompeteParams.TBase_eq]; positivity
      have hTS0 : (0 : ℝ) ≤ (p.TStepMax : ℝ) := Nat.cast_nonneg _
      exact_mod_cast (by linarith : (t₀ : ℝ) ≤ (t₁ : ℝ))
    have ht₀_cap : t₀ ≤ p.TLoop := ht₀_le.trans ht₁_le
    let walk := optWalkOf G hconn p cl x₀ y
    let len := walk.length
    let target := distW G (precompWeight G p cl) (walk.getVert i₀) y
    let budget := target + p.TBase / 2
    let tbl : V × Fin p.QSeq → scaleRange p.D × Fin p.K_fine := fun slot ↦ rawSeq slot.1 slot.2
    let nq := walkSimNextQuery G p cl walk budget
    let trFn := walkSimTrans G p cl walk budget
    let stAt (m : ℕ) : WalkSimState V p := detQueryRun nq trFn tbl m (walkSimInit p i₀ t₀)
    have hlen_lt : len < n := hcardV ▸ optWalkOf_length_lt_card G hconn p cl x₀ y
    have ⟨hrBg1, _, hrFine_le, _, htFine_ge, _, hj_le_max, hlam1⟩ :=
      largeDiam_fine_bg_step_bounds (α := α) h
    have hhalf_TBase := (largeDiam_half_TBase_bounds (α := α) h).1
    have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
    have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
    have hR_pos : 0 < p.R := by rw [mkCompeteParams_R]; positivity
    have hC1_pos : 0 < p.C1 := by
      rw [CompeteParams.C1_eq]
      have : (0 : ℝ) < (p.lamAlpha : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hlam1
      positivity
    have htBg_pos : 0 < p.tBg := by
      rw [CompeteParams.tBg_eq, icpRounds_eq, icpPhaseRounds_eq, icpNumBlocks_eq]
      have : 0 < 2 * (p.R * p.L) := by have := Nat.mul_pos hR_pos (by omega : 0 < p.L); omega
      positivity
    have htFine_le_max : ∀ j ∈ scaleRange p.D, 2 * p.tFine j ≤ p.TStepMax := fun j hj ↦ by
      rw [CompeteParams.TStepMax_eq]
      have hjl := hj_le_max j hj
      have hℓ_le : p.ℓFine j ≤ p.ℓFine p.jMax := by
        rw [CompeteParams.ℓFine_eq, CompeteParams.ℓFine_eq]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hjl)
      have ht_le : p.tFine j ≤ p.tFine p.jMax := by
        rw [CompeteParams.tFine_eq, CompeteParams.tFine_eq, icpRounds_eq, icpRounds_eq,
          icpPhaseRounds_eq, icpPhaseRounds_eq, icpNumBlocks_eq, icpNumBlocks_eq]
        have hblk : (p.ℓFine j + p.L * icpGap p.L p.R) / (p.R * p.L) + 2 ≤
            (p.ℓFine p.jMax + p.L * icpGap p.L p.R) / (p.R * p.L) + 2 :=
          Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right hℓ_le _)) 2
        have hph := Nat.mul_le_mul_right (2 * (p.R * p.L)) hblk
        exact Nat.add_le_add (Nat.add_le_add hph hph) hph
      omega
    have hnext_tr : ∀ t ≤ p.TLoop, ∀ v m, traceToMsgAt tr t v = some m →
        optGt (some m) m_prev = true → optLe m_cur (some m) := fun t ht v m hm hgt ↦ by
      rw [← msgAtExt_of_le tr m_max ht v] at hm
      exact hnext t v m hm hgt
    have hunblk_tr : ∀ t, t₀ ≤ t → t ≤ t₁ →
        ∀ i, i₀ ≤ i → i ≤ len →
          optLe m_cur (traceToMsgAt tr t (walk.getVert i)) →
          (∀ j, i < j → j ≤ len → ¬ optLe m_cur (traceToMsgAt tr t (walk.getVert j))) →
          ∀ z, G.dist (walk.getVert i) z ≤ p.LMax → optLe m_prev (traceToMsgAt tr t z) := by
      intro t ht0 ht1 i hi1 hi2 hh hm z hz
      have htc : t ≤ p.TLoop := ht1.trans ht₁_le
      rw [← msgAtExt_of_le tr m_max htc] at hh ⊢
      exact hunblk t ht0 ht1 i hi1 hi2 hh
        (fun j h1 h2 hj ↦ hm j h1 h2 (by rwa [← msgAtExt_of_le tr m_max htc])) z hz
    have hst_succ : ∀ m, stAt (m + 1) =
        match nq (stAt m) with
        | none => trFn (stAt m) none
        | some slot => trFn (stAt m) (some (tbl slot)) := by
      have hgen : ∀ (m : ℕ) (s : WalkSimState V p),
          detQueryRun nq trFn tbl (m + 1) s =
            match nq (detQueryRun nq trFn tbl m s) with
            | none => trFn (detQueryRun nq trFn tbl m s) none
            | some slot => trFn (detQueryRun nq trFn tbl m s) (some (tbl slot)) := by
        intro m
        induction m with
        | zero =>
          intro s
          rw [detQueryRun_succ, detQueryRun_zero]
          cases hnq0 : nq s <;> simp [hnq0, detQueryRun_zero]
        | succ m ih =>
          intro s
          rw [detQueryRun_succ]
          conv_rhs => rw [detQueryRun_succ]
          exact ih _
      intro m; exact hgen m (walkSimInit p i₀ t₀)
    have hno_overflow : ∀ w_c : V,
        ¬ (2 * mainStepStart p (rawSeq w_c) p.QSeq ≤ p.TLoop) := by
      intro w_c hle
      have hlb_ms : ∀ k ≤ p.QSeq, k * 2 ^ p.jMin ≤ mainStepStart p (rawSeq w_c) k := by
        intro k
        induction k with
        | zero => intro _; simp [mainStepStart_zero]
        | succ k ih =>
          intro hk
          have hk' : k < p.QSeq := by omega
          rw [mainStepStart_succ_lt p (rawSeq w_c) hk', Nat.add_one_mul]
          have h1 := ih (by omega)
          have h2 : 2 ^ p.jMin ≤ p.tFine (rawSeq w_c ⟨k, hk'⟩).1.1 :=
            htFine_ge (rawSeq w_c ⟨k, hk'⟩).1.1 (rawSeq w_c ⟨k, hk'⟩).1.2
          exact Nat.add_le_add h1 h2
      have h1 := hlb_ms p.QSeq le_rfl
      have hpow_pos : 0 < 2 ^ p.jMin := Nat.two_pow_pos _
      have hqdef : p.QSeq = p.THalf / 2 ^ p.jMin + 2 := CompeteParams.QSeq_eq p
      have hgt_half : p.THalf < p.QSeq * 2 ^ p.jMin := by
        rw [hqdef]
        have hlt := Nat.lt_mul_div_succ p.THalf hpow_pos
        nlinarith only [hlt, hpow_pos]
      rw [CompeteParams.TLoop_eq] at hle
      omega
    have hwalk_pos_lt : ∀ s : WalkSimState V p, i₀ ≤ s.idx → s.idx < len →
        walkSimPos G p cl walk i₀ s < target := fun s his hlt ↦
      walkSimPos_lt_distW_of_idx_lt hconn p cl i₀ hi₀ hC1_pos s his hlt
    -- Main inductive invariant on `stAt m`:
    let SimInv (s : WalkSimState V p) : Prop :=
      i₀ ≤ s.idx ∧
      t₀ ≤ s.realClk ∧
      (∀ w, s.coarseClk w = 2 * mainStepStart p (rawSeq w) (s.coarseIdx w)) ∧
      (∀ w, s.coarseClk w ≤ s.realClk) ∧
      (∀ w q, (w, q) ∈ s.visited ↔ q.1 < s.coarseIdx w) ∧
      (s.realClk : ℝ) ≤ (t₀ : ℝ) + s.billedClk +
        (if s.needsAlign then 0 else (p.TStepMax : ℝ)) ∧
      (s.needsAlign = false → s.idx < len →
        ∀ w_c, coarseCenterOpt G p cl (walk.getVert s.idx) = some w_c →
          s.coarseClk w_c = s.realClk) ∧
      (s.realClk ≤ t₁ →
        ∃ j, min len s.idx ≤ j ∧ j ≤ len ∧
          optLe m_cur (traceToMsgAt tr s.realClk (walk.getVert j))) ∧
      (∀ w, s.coarseIdx w ≤ p.QSeq)
    have hsim : ∀ m : ℕ, SimInv (stAt m) := by
      intro m
      induction m with
      | zero =>
        have h0 : stAt 0 = walkSimInit p i₀ t₀ := detQueryRun_zero ..
        rw [h0]
        refine ⟨le_of_eq (walkSimInit_idx p i₀ t₀).symm,
          le_of_eq (walkSimInit_realClk p i₀ t₀).symm,
          fun w ↦ by rw [walkSimInit_coarseClk, walkSimInit_coarseIdx, mainStepStart_zero],
          fun w ↦ (by rw [walkSimInit_coarseClk]; exact Nat.zero_le _),
          fun w q ↦ (by rw [walkSimInit_visited, walkSimInit_coarseIdx]; simp),
          (by rw [walkSimInit_realClk, walkSimInit_billedClk, walkSimInit_needsAlign]; simp),
          fun hne ↦ (by rw [walkSimInit_needsAlign] at hne; cases hne),
          fun _ ↦ ?_,
          fun w ↦ (by rw [walkSimInit_coarseIdx]; exact Nat.zero_le _)⟩
        refine ⟨i₀, ?_, hi₀, ?_⟩
        · rw [walkSimInit_idx]; exact min_le_right _ _
        · rw [walkSimInit_realClk, ← msgAtExt_of_le tr m_max ht₀_cap]
          exact hhold₀
      | succ m ih =>
        let s := stAt m
        change SimInv s at ih
        rcases ih with ⟨hi_le, ht_ge, hcc_ms, hcc_le, hvis, hclk_bd, halign, hhold, hidx_le⟩
        rw [hst_succ m]
        change SimInv (match nq s with
          | none => trFn s none | some slot => trFn s (some (tbl slot)))
        by_cases hstop : walk.length ≤ s.idx ∨ budget ≤ s.billedClk
        · have hnq : nq s = none := walkSimNextQuery_of_stop G p cl walk budget s hstop
          have htr : trFn s none = s := walkSimTrans_of_stop G p cl walk budget s none hstop
          rw [hnq, htr]
          exact ⟨hi_le, ht_ge, hcc_ms, hcc_le, hvis, hclk_bd, halign, hhold, hidx_le⟩
        · have hs_lt : s.idx < len := by
            by_contra hge; exact hstop (Or.inl (Nat.le_of_not_lt hge))
          let v := walk.getVert s.idx
          cases hcc : coarseCenterOpt G p cl (walk.getVert s.idx) with
          | none =>
            -- Case 1: Background step!
            have hnq : nq s = none := walkSimNextQuery_of_none G p cl walk budget s hstop hcc
            rw [hnq]
            dsimp only [trFn]
            rw [walkSimTrans_of_none G p cl walk budget s none hstop hcc]
            dsimp only [SimInv]
            refine ⟨by omega, by omega, hcc_ms, fun w ↦ le_trans (hcc_le w) (Nat.le_add_right _ _),
              hvis, ?_, fun hne ↦ by simp at hne, fun hreal_le ↦ ?_, hidx_le⟩
            · simp only [↓reduceIte, add_zero]
              push_cast
              split_ifs at hclk_bd <;> linarith
            · rcases hhold (by omega) with ⟨j₀, hj₀_ge, hj₀_le, hj₀_hold⟩
              rw [min_eq_right (le_of_lt hs_lt)] at hj₀_ge
              let qbg₀ : ℕ := (s.realClk + 2 * p.tBg - 2) / (2 * p.tBg)
              have hqbg₀_lo : s.realClk ≤ 2 * qbg₀ * p.tBg + 1 := by
                have h2pos : 0 < 2 * p.tBg := by omega
                have hlt : s.realClk + 2 * p.tBg - 2 < 2 * p.tBg * (qbg₀ + 1) :=
                  Nat.lt_mul_div_succ (s.realClk + 2 * p.tBg - 2) h2pos
                have heq : 2 * p.tBg * (qbg₀ + 1) = 2 * qbg₀ * p.tBg + 2 * p.tBg := by ring
                omega
              have hqbg₀_hi : 2 * qbg₀ * p.tBg + 1 ≤ s.realClk + 2 * p.tBg := by
                have hle : qbg₀ * (2 * p.tBg) ≤ s.realClk + 2 * p.tBg - 2 :=
                  Nat.div_mul_le_self (s.realClk + 2 * p.tBg - 2) (2 * p.tBg)
                have heq : qbg₀ * (2 * p.tBg) = 2 * qbg₀ * p.tBg := by ring
                omega
              rcases hcl.bg_pool hKbg v ⟨qbg₀ % p.K_bg, Nat.mod_lt _ hKbg⟩ with ⟨off, hoff⟩
              let qbgStar : ℕ := qbg₀ + off.1
              let kbg : Fin p.K_bg := ⟨qbgStar % p.K_bg, Nat.mod_lt _ hKbg⟩
              have hkbg_eq : kbg = ⟨(qbg₀ % p.K_bg + off.1) % p.K_bg, Nat.mod_lt _ hKbg⟩ := by
                apply Fin.ext; dsimp only [kbg, qbgStar]; rw [Nat.mod_add_mod]
              have hgap_bg : HasClusterGap G (precompMIS cl)
                  (fun w ↦ ((cl w.1).bgSched kbg).cluster.shift.1) v p.rBg := by
                rw [hkbg_eq]; exact hoff
              let t_st := 2 * qbgStar * p.tBg + 1
              let t_en := t_st + 2 * p.tBg
              have ht_st_ge : s.realClk ≤ t_st := by
                have : 2 * qbg₀ * p.tBg ≤ 2 * qbgStar * p.tBg :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
                omega
              have ht_en_le : t_en ≤ s.realClk + p.TBgWin := by
                have hoff_le : off.1 + 1 ≤ p.K_win := off.2
                have hmul1 : 2 * (off.1 + 1) * p.tBg ≤ 2 * p.K_win * p.tBg :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hoff_le)
                have hlin1 : t_en = (2 * qbg₀ * p.tBg + 1) + 2 * (off.1 + 1) * p.tBg := by
                  dsimp only [t_en, t_st, qbgStar]; ring
                have hlin2 : p.TBgWin = 2 * p.tBg + 2 * p.K_win * p.tBg := by
                  rw [CompeteParams.TBgWin_eq]; ring
                omega
              have ht_st_le_t1 : t_st ≤ t₁ := by omega
              have ht_en_cap : t_en ≤ p.TLoop := by omega
              let reachSet : Finset ℕ := (Finset.range (len + 1)).filter fun j ↦
                optLe m_cur (traceToMsgAt tr t_st (walk.getVert j))
              have hreach_ne : reachSet.Nonempty :=
                ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                  optLe_trans hj₀_hold (hicp.mono s.realClk t_st ht_st_ge _)⟩⟩
              let jStar := reachSet.max' hreach_ne
              have hjStar_le : jStar ≤ len :=
                Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp
                  (Finset.max'_mem reachSet hreach_ne)).1)
              have hjStar_hold : optLe m_cur (traceToMsgAt tr t_st (walk.getVert jStar)) :=
                (Finset.mem_filter.mp (Finset.max'_mem reachSet hreach_ne)).2
              have hjStar_ge : s.idx ≤ jStar := le_trans hj₀_ge
                (Finset.le_max' reachSet j₀ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                  optLe_trans hj₀_hold (hicp.mono s.realClk t_st ht_st_ge _)⟩))
              have hjStar_max : ∀ j, jStar < j → j ≤ len →
                  ¬ optLe m_cur (traceToMsgAt tr t_st (walk.getVert j)) := fun j h1 h2 hj ↦ by
                have := Finset.le_max' reachSet j
                  (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h2), hj⟩)
                omega
              by_cases hreach_done : min len (s.idx + p.rBg) ≤ jStar
              · exact ⟨jStar, hreach_done, hjStar_le,
                  optLe_trans hjStar_hold (hicp.mono t_st (s.realClk + p.TBgWin) (by omega) _)⟩
              · have huStar_dist : G.dist v (walk.getVert jStar) ≤ p.rBg :=
                  (walk_dist_getVert_le_sub hconn walk hjStar_ge hjStar_le).trans (by omega)
                have htgt_dist : G.dist v (walk.getVert (min len (s.idx + p.rBg))) ≤ p.rBg :=
                  (walk_dist_getVert_le_sub hconn walk (by omega) (min_le_left _ _)).trans
                    (by omega)
                rcases (hcl.bg_part kbg).hasGap_interior v p.rBg hgap_bg with
                  ⟨w_b, hwb_lvl, hwb_ball⟩
                have hdist_bg_le : ∀ u, G.dist v u ≤ p.rBg → G.dist u w_b.1 ≤ p.TBg + 1 := by
                  intro u hu
                  rcases (hcl.bg_part kbg).claimed_winner u with ⟨w', hcid', _, hwin', _⟩
                  have hcid_wb := (hwb_ball u hu).1
                  have hw'_eq : w' = w_b := Subtype.ext
                    ((hcl.bg_part kbg).ids_injective (hcid'.symm.trans hcid_wb))
                  rw [hw'_eq] at hwin'
                  rcases exists_mem_mis_dist_le_one hcl.mis_maximal u with ⟨u₀, hu₀⟩
                  have hcomp := (isClusterWinner_iff ..).mp hwin' u₀
                  have hsh_R : (((cl w_b.1).bgSched kbg).cluster.shift.1 : ℝ) ≤ (p.TBg : ℝ) := by
                    exact_mod_cast hcl.bg_shift_le kbg w_b.1
                  have hu₀_R : (G.dist u u₀.1 : ℝ) ≤ 1 := by exact_mod_cast hu₀
                  have h0_R : (0 : ℝ) ≤ (((cl u₀.1).bgSched kbg).cluster.shift.1 : ℝ) :=
                    Nat.cast_nonneg _
                  exact_mod_cast (by linarith : (G.dist u w_b.1 : ℝ) ≤ (p.TBg : ℝ) + 1)
                have hu_lvl := hwb_ball (walk.getVert jStar) huStar_dist
                have ht_lvl := hwb_ball (walk.getVert (min len (s.idx + p.rBg))) htgt_dist
                have hu_le_TBg := hdist_bg_le _ huStar_dist
                have ht_le_TBg := hdist_bg_le _ htgt_dist
                have hok_bg := hicp.bg_ok qbgStar ht_en_cap w_b.1 hwb_lvl
                have hwb_prev : optLe m_prev (traceToMsgAt tr t_st w_b.1) :=
                  hunblk_tr t_st (by omega) ht_st_le_t1 jStar (by omega) hjStar_le hjStar_hold
                    hjStar_max w_b.1
                    (hu_le_TBg.trans (by rw [CompeteParams.LMax_eq]; exact le_max_right _ _))
                have hdel : optLe m_cur
                    (traceToMsgAt tr t_en (walk.getVert (min len (s.idx + p.rBg)))) := by
                  rcases optLe_or_optGt m_cur (traceToMsgAt tr t_st w_b.1) with hle_wb | hgt_wb
                  · exact optLe_trans hle_wb
                      (hok_bg.down _ _ ht_lvl.2.2 ht_le_TBg ht_lvl.1)
                  · have hgt_u : optGt (traceToMsgAt tr t_st (walk.getVert jStar))
                        (traceToMsgAt tr t_st w_b.1) = true := optGt_of_optLe hgt_wb hjStar_hold
                    rcases hok_bg.up ⟨walk.getVert jStar, G.dist (walk.getVert jStar) w_b.1,
                        hu_lvl.2.2, hu_le_TBg, hu_lvl.1, hgt_u⟩ with
                      ⟨m', ⟨z, hzm⟩, hm'gt, hm'all⟩
                    have hwb_le_m' : optGt (some m') m_prev = true :=
                      optGt_of_optLe_right hwb_prev hm'gt
                    have hcur_le : optLe m_cur (some m') :=
                      hnext_tr 0 (Nat.zero_le _) z m' (by rw [hicp.init_eq]; exact hzm) hwb_le_m'
                    exact optLe_trans hcur_le (hm'all _ _ ht_lvl.2.2 ht_le_TBg ht_lvl.1)
                exact ⟨min len (s.idx + p.rBg), le_rfl, min_le_left _ _,
                  optLe_trans hdel (hicp.mono t_en (s.realClk + p.TBgWin) ht_en_le _)⟩
          | some w_c =>
            by_cases hq : s.coarseIdx w_c < p.QSeq
            · -- Case 2 non-overflow: reveal `jk := rawSeq w_c ⟨s.coarseIdx w_c, hq⟩`!
              let qFin : Fin p.QSeq := ⟨s.coarseIdx w_c, hq⟩
              let jk := rawSeq w_c qFin
              let stepLen := 2 * p.tFine jk.1.1
              have hstep_le : stepLen ≤ p.TStepMax := htFine_le_max jk.1.1 jk.1.2
              have hnq : nq s = some (w_c, qFin) :=
                walkSimNextQuery_of_some_lt G p cl walk budget s hstop hcc hq
              rw [hnq]
              dsimp only [trFn, tbl]
              rw [walkSimTrans_of_some_lt G p cl walk budget s jk hstop hcc hq]
              change SimInv (if s.coarseClk w_c < s.realClk then
                if s.coarseClk w_c + stepLen < s.realClk then
                  { s with
                    coarseIdx := Function.update s.coarseIdx w_c (s.coarseIdx w_c + 1)
                    coarseClk := Function.update s.coarseClk w_c (s.coarseClk w_c + stepLen)
                    visited := insert (w_c, qFin) s.visited
                    needsAlign := true }
                else
                  { s with
                    realClk := s.coarseClk w_c + stepLen
                    coarseIdx := Function.update s.coarseIdx w_c (s.coarseIdx w_c + 1)
                    coarseClk := Function.update s.coarseClk w_c (s.coarseClk w_c + stepLen)
                    visited := insert (w_c, qFin) s.visited
                    needsAlign := false }
              else
                { s with
                  idx := if fineStepGoodAt G p cl v jk then s.idx + CompeteParams.rFine jk.1.1
                    else s.idx
                  realClk := s.realClk + stepLen
                  billedClk := s.billedClk + (stepLen : ℝ)
                  coarseIdx := Function.update s.coarseIdx w_c (s.coarseIdx w_c + 1)
                  coarseClk := Function.update s.coarseClk w_c (s.coarseClk w_c + stepLen)
                  visited := insert (w_c, qFin) s.visited
                  needsAlign := false })
              have hc_ms' : ∀ w,
                  Function.update s.coarseClk w_c (s.coarseClk w_c + stepLen) w =
                    2 * mainStepStart p (rawSeq w)
                      (Function.update s.coarseIdx w_c (s.coarseIdx w_c + 1) w) := fun w ↦ by
                by_cases hww : w = w_c
                · subst hww
                  simp only [Function.update_self]
                  rw [mainStepStart_succ_lt p (rawSeq w) hq, hcc_ms w]
                  dsimp only [stepLen, jk, qFin]; ring
                · simp [Function.update_of_ne hww, hcc_ms w]
              have hvis' : ∀ w q', (w, q') ∈ insert (w_c, qFin) s.visited ↔
                  q'.1 < Function.update s.coarseIdx w_c (s.coarseIdx w_c + 1) w := fun w q' ↦ by
                simp only [Finset.mem_insert, Prod.mk.injEq, hvis w q', Function.update_apply]
                by_cases hww : w = w_c
                · subst hww
                  simp only [true_and, ↓reduceIte]
                  constructor
                  · rintro (hEq | hlt)
                    · have : q'.1 = s.coarseIdx w := congrArg Fin.val hEq
                      omega
                    · omega
                  · intro hlt
                    by_cases heq : q'.1 = s.coarseIdx w
                    · left; exact Fin.ext heq
                    · right; omega
                · simp [hww]
              have hidx_le' : ∀ w,
                  Function.update s.coarseIdx w_c (s.coarseIdx w_c + 1) w ≤ p.QSeq := fun w ↦ by
                by_cases hww : w = w_c
                · subst hww; simp only [Function.update_self]; omega
                · simp [Function.update_of_ne hww, hidx_le w]
              by_cases hcatch : s.coarseClk w_c < s.realClk
              · -- Subcase 2A: catch-up step!
                simp only [hcatch, ↓reduceIte]
                have halign_true : s.needsAlign = true := by
                  cases hna : s.needsAlign
                  · exact absurd (halign hna hs_lt w_c hcc) (ne_of_lt hcatch)
                  · rfl
                rw [halign_true] at hclk_bd
                simp only [↓reduceIte, add_zero] at hclk_bd
                by_cases hstill : s.coarseClk w_c + stepLen < s.realClk
                · simp only [hstill, ↓reduceIte]
                  dsimp only [SimInv]
                  refine ⟨hi_le, ht_ge, hc_ms', fun w ↦ ?_, hvis', ?_, fun hne ↦ by simp at hne,
                    hhold, hidx_le'⟩
                  · by_cases hww : w = w_c
                    · subst hww; simp only [Function.update_self]; omega
                    · simp [Function.update_of_ne hww, hcc_le w]
                  · simp only [↓reduceIte, add_zero]; exact hclk_bd
                · simp only [hstill, ↓reduceIte]
                  dsimp only [SimInv]
                  refine ⟨hi_le, by omega, hc_ms', fun w ↦ ?_, hvis', ?_, ?_, fun hreal_le ↦ ?_,
                    hidx_le'⟩
                  · by_cases hww : w = w_c
                    · subst hww; simp only [Function.update_self]; exact le_rfl
                    · simp only [Function.update_of_ne hww]; have := hcc_le w; omega
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hreal_bd : s.coarseClk w_c + stepLen ≤ s.realClk + p.TStepMax := by omega
                    have hreal_R : ((s.coarseClk w_c + stepLen : ℕ) : ℝ) ≤
                        (s.realClk : ℝ) + (p.TStepMax : ℝ) := by exact_mod_cast hreal_bd
                    linarith
                  · intro _ _ w_c' hcc'
                    have hEq : w_c' = w_c := Option.some.inj (hcc'.symm.trans hcc)
                    subst hEq; simp
                  · rcases hhold (by omega) with ⟨j₀, hj₀_ge, hj₀_le, hj₀_hold⟩
                    exact ⟨j₀, hj₀_ge, hj₀_le,
                      optLe_trans hj₀_hold (hicp.mono s.realClk (s.coarseClk w_c + stepLen)
                        (by omega) _)⟩
              · -- Subcase 2B: aligned fine step (`s.coarseClk w_c = s.realClk`)!
                simp only [hcatch, ↓reduceIte]
                have hce_eq : s.coarseClk w_c = s.realClk :=
                  le_antisymm (hcc_le w_c) (Nat.le_of_not_lt hcatch)
                dsimp only [SimInv]
                refine ⟨by split_ifs <;> omega, by omega, hc_ms', fun w ↦ ?_, hvis', ?_, ?_,
                  fun hreal_le ↦ ?_, hidx_le'⟩
                · by_cases hww : w = w_c
                  · subst hww; simp only [Function.update_self]; omega
                  · simp only [Function.update_of_ne hww]; have := hcc_le w; omega
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  push_cast
                  split_ifs at hclk_bd <;> linarith
                · intro _ hidx_lt w_c' hcc'
                  have hdist_le : G.dist v (walk.getVert
                      (if fineStepGoodAt G p cl v jk then s.idx + CompeteParams.rFine jk.1.1
                        else s.idx)) ≤ p.RInner := by
                    split_ifs with hfg
                    · simp only [hfg, ↓reduceIte] at hidx_lt
                      exact (walk_dist_getVert_le_sub hconn walk (Nat.le_add_right _ _)
                        (le_of_lt hidx_lt)).trans (by
                        rw [Nat.add_sub_cancel_left]; exact hrFine_le jk.1.1 jk.1.2)
                    · simp only [v, SimpleGraph.dist_self, Nat.zero_le]
                  have hEq : w_c' = w_c := coarseCenterOpt_same_of_dist_le hcl hcc hcc' hdist_le
                  subst hEq; simp [hce_eq]
                · by_cases hfg : fineStepGoodAt G p cl v jk
                  · simp only [hfg, ↓reduceIte]
                    rcases hhold (by omega) with ⟨j₀, hj₀_ge, hj₀_le, hj₀_hold⟩
                    rw [min_eq_right (le_of_lt hs_lt)] at hj₀_ge
                    let t_st := s.realClk
                    let t_en := t_st + stepLen
                    have ht_st_eq : t_st = 2 * mainStepStart p (rawSeq w_c) qFin.1 := by
                      dsimp only [t_st, qFin]; rw [← hce_eq, hcc_ms w_c]
                    have ht_en_cap : t_en ≤ p.TLoop := by omega
                    let reachSet : Finset ℕ := (Finset.range (len + 1)).filter fun j ↦
                      optLe m_cur (traceToMsgAt tr t_st (walk.getVert j))
                    have hreach_ne : reachSet.Nonempty :=
                      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj₀_hold⟩⟩
                    let jStar := reachSet.max' hreach_ne
                    have hjStar_le : jStar ≤ len :=
                      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp
                        (Finset.max'_mem reachSet hreach_ne)).1)
                    have hjStar_hold : optLe m_cur (traceToMsgAt tr t_st (walk.getVert jStar)) :=
                      (Finset.mem_filter.mp (Finset.max'_mem reachSet hreach_ne)).2
                    have hjStar_ge : s.idx ≤ jStar := le_trans hj₀_ge
                      (Finset.le_max' reachSet j₀
                        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj₀_hold⟩))
                    have hjStar_max : ∀ j, jStar < j → j ≤ len →
                        ¬ optLe m_cur (traceToMsgAt tr t_st (walk.getVert j)) := fun j h1 h2 hj ↦ by
                      have := Finset.le_max' reachSet j
                        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h2), hj⟩)
                      omega
                    by_cases hreach_done : min len (s.idx + CompeteParams.rFine jk.1.1) ≤ jStar
                    · exact ⟨jStar, hreach_done, hjStar_le,
                        optLe_trans hjStar_hold (hicp.mono t_st t_en (Nat.le_add_right _ _) _)⟩
                    · have huStar_dist :
                          G.dist v (walk.getVert jStar) ≤ CompeteParams.rFine jk.1.1 :=
                        (walk_dist_getVert_le_sub hconn walk hjStar_ge hjStar_le).trans (by omega)
                      have htgt_dist : G.dist v
                          (walk.getVert (min len (s.idx + CompeteParams.rFine jk.1.1))) ≤
                          CompeteParams.rFine jk.1.1 :=
                        (walk_dist_getVert_le_sub hconn walk (by omega) (min_le_left _ _)).trans
                          (by omega)
                      rcases (hcl.fine_part jk.1 jk.2).hasGap_interior v
                          (CompeteParams.rFine jk.1.1) hfg.1 with ⟨w_f, hwf_lvl, hwf_ball⟩
                      have hv_wf_dist : G.dist v w_f.1 ≤ 100000 * p.lamAlpha * 2 ^ jk.1.1 := by
                        rcases (hcl.fine_part jk.1 jk.2).claimed_winner v with
                          ⟨w', hcid', _, hwin', _⟩
                        have hw'_eq : w' = w_f := Subtype.ext
                          ((hcl.fine_part jk.1 jk.2).ids_injective
                            (hcid'.symm.trans (hwf_ball v (by simp)).1))
                        rw [hw'_eq] at hwin'
                        have hR := hfg.2 w_f hwin'
                        exact_mod_cast hR
                      have hdist_fine_le : ∀ u, G.dist v u ≤ CompeteParams.rFine jk.1.1 →
                          G.dist u w_f.1 ≤ p.ℓFine jk.1.1 := fun u hu ↦ by
                        have htri : G.dist u w_f.1 ≤ G.dist u v + G.dist v w_f.1 :=
                          hconn.dist_triangle
                        have hsym : G.dist u v = G.dist v u := SimpleGraph.dist_comm
                        have hr_le : CompeteParams.rFine jk.1.1 ≤ 2 ^ jk.1.1 := by
                          rw [CompeteParams.rFine_eq]; exact Nat.div_le_self _ _
                        have hℓ : p.ℓFine jk.1.1 = 100002 * p.lamAlpha * 2 ^ jk.1.1 :=
                          CompeteParams.ℓFine_eq p jk.1.1
                        have h2le : 2 ^ jk.1.1 ≤ 2 * p.lamAlpha * 2 ^ jk.1.1 := by
                          have hlam1' : 1 ≤ p.lamAlpha := hlam1
                          exact Nat.le_mul_of_pos_left _ (by omega)
                        nlinarith only [htri, hsym, hu, hv_wf_dist, hr_le, hℓ, h2le]
                      have hℓ_le_LMax : p.ℓFine jk.1.1 ≤ p.LMax := by
                        rw [CompeteParams.LMax_eq]
                        refine le_trans ?_ (le_max_left _ _)
                        rw [CompeteParams.ℓFine_eq, CompeteParams.ℓFine_eq]
                        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
                          (hj_le_max jk.1.1 jk.1.2))
                      have hwc_spec := coarseCenterOpt_spec hcc
                      have hv_ball := hwf_ball v (by simp)
                      have ht_st_eq' : 2 * mainStepStart p (rawSeq w_c) qFin.1 = t_st :=
                        ht_st_eq.symm
                      have ht_en_eq' : 2 * mainStepStart p (rawSeq w_c) qFin.1 +
                          2 * p.tFine (rawSeq w_c qFin).1.1 = t_en := by
                        rw [ht_st_eq']
                      have hok_fine_raw := hicp.fine_ok w_c hwc_spec.2.1 qFin
                        (by change 2 * mainStepStart p (rawSeq w_c) qFin.1 +
                              2 * p.tFine (rawSeq w_c qFin).1.1 ≤ p.TLoop
                            rw [ht_en_eq']; exact ht_en_cap) w_f.1 hwf_lvl
                        ⟨v, G.dist v w_f.1, hv_ball.2.2, hdist_fine_le v (by simp),
                          hv_ball.1, hwc_spec.1, (hwc_spec.2.2 v (by dsimp only [v]; simp)).1⟩
                      have hok_fine : ClusterICPStepOk
                          (fun u ↦ ((cl u).fineSched jk.1 jk.2).cluster)
                          (p.ℓFine jk.1.1) w_f.1 initMsg
                          (traceToMsgAt tr t_st) (traceToMsgAt tr t_en) := by
                        change ClusterICPStepOk _ _ _ _
                          (traceToMsgAt tr (2 * mainStepStart p (rawSeq w_c) qFin.1))
                          (traceToMsgAt tr (2 * mainStepStart p (rawSeq w_c) qFin.1 +
                            2 * p.tFine (rawSeq w_c qFin).1.1)) at hok_fine_raw
                        rw [ht_st_eq'] at hok_fine_raw
                        exact hok_fine_raw
                      have hu_lvl := hwf_ball (walk.getVert jStar) huStar_dist
                      have ht_lvl := hwf_ball
                        (walk.getVert (min len (s.idx + CompeteParams.rFine jk.1.1))) htgt_dist
                      have hu_le_ℓ := hdist_fine_le _ huStar_dist
                      have ht_le_ℓ := hdist_fine_le _ htgt_dist
                      have hwf_prev : optLe m_prev (traceToMsgAt tr t_st w_f.1) :=
                        hunblk_tr t_st ht_ge (by omega) jStar (by omega) hjStar_le hjStar_hold
                          hjStar_max w_f.1 (hu_le_ℓ.trans hℓ_le_LMax)
                      have hdel : optLe m_cur (traceToMsgAt tr t_en
                          (walk.getVert (min len (s.idx + CompeteParams.rFine jk.1.1)))) := by
                        rcases optLe_or_optGt m_cur (traceToMsgAt tr t_st w_f.1) with
                          hle_wf | hgt_wf
                        · exact optLe_trans hle_wf
                            (hok_fine.down _ _ ht_lvl.2.2 ht_le_ℓ ht_lvl.1)
                        · have hgt_u : optGt (traceToMsgAt tr t_st (walk.getVert jStar))
                              (traceToMsgAt tr t_st w_f.1) = true :=
                            optGt_of_optLe hgt_wf hjStar_hold
                          rcases hok_fine.up ⟨walk.getVert jStar, G.dist (walk.getVert jStar) w_f.1,
                              hu_lvl.2.2, hu_le_ℓ, hu_lvl.1, hgt_u⟩ with
                            ⟨m', ⟨z, hzm⟩, hm'gt, hm'all⟩
                          have hwf_le_m' : optGt (some m') m_prev = true :=
                            optGt_of_optLe_right hwf_prev hm'gt
                          have hcur_le : optLe m_cur (some m') :=
                            hnext_tr 0 (Nat.zero_le _) z m' (by rw [hicp.init_eq]; exact hzm)
                              hwf_le_m'
                          exact optLe_trans hcur_le (hm'all _ _ ht_lvl.2.2 ht_le_ℓ ht_lvl.1)
                      exact ⟨min len (s.idx + CompeteParams.rFine jk.1.1), le_rfl,
                        min_le_left _ _, hdel⟩
                  · simp only [hfg, ↓reduceIte]
                    rcases hhold (by omega) with ⟨j₀, hj₀_ge, hj₀_le, hj₀_hold⟩
                    exact ⟨j₀, hj₀_ge, hj₀_le,
                      optLe_trans hj₀_hold (hicp.mono s.realClk (s.realClk + stepLen)
                        (Nat.le_add_right _ _) _)⟩
            · -- Case 2 overflow (`¬ s.coarseIdx w_c < p.QSeq`): unreachable when `s.realClk ≤ t₁`!
              have hnq : nq s = none :=
                walkSimNextQuery_of_some_ge G p cl walk budget s hstop hcc hq
              rw [hnq]
              dsimp only [trFn]
              rw [walkSimTrans_of_some_ge G p cl walk budget s none hstop hcc hq]
              refine ⟨hi₀, ht_ge, hcc_ms, hcc_le, hvis, hclk_bd,
                fun _ hlt ↦ absurd hlt (lt_irrefl _), fun hreal_le ↦ ?_, hidx_le⟩
              exfalso
              have heq_Q : s.coarseIdx w_c = p.QSeq :=
                le_antisymm (hidx_le w_c) (Nat.le_of_not_lt hq)
              have hms_le : 2 * mainStepStart p (rawSeq w_c) p.QSeq ≤ p.TLoop := by
                rw [← heq_Q, ← hcc_ms w_c]; exact (hcc_le w_c).trans (hreal_le.trans ht₁_le)
              exact hno_overflow w_c hms_le
    -- Now combine `hsim` + `hseq` via freeze-absence and potential termination!
    have hmono_idx : ∀ m, (stAt m).idx ≤ (stAt (m + 1)).idx := by
      intro m
      rw [hst_succ m]
      let s := stAt m
      change s.idx ≤
        (match nq s with | none => trFn s none | some slot => trFn s (some (tbl slot))).idx
      dsimp only [nq, trFn]
      by_cases hstop : walk.length ≤ s.idx ∨ budget ≤ s.billedClk
      · rw [walkSimNextQuery_of_stop G p cl walk budget s hstop]
        dsimp only
        rw [walkSimTrans_of_stop G p cl walk budget s none hstop]
      · have hs_lt : s.idx < len := by
          by_contra hge; exact hstop (Or.inl (Nat.le_of_not_lt hge))
        cases hcc : coarseCenterOpt G p cl (walk.getVert s.idx) with
        | none =>
          rw [walkSimNextQuery_of_none G p cl walk budget s hstop hcc]
          dsimp only
          rw [walkSimTrans_of_none G p cl walk budget s none hstop hcc]
          exact Nat.le_add_right _ _
        | some w_c =>
          by_cases hq : s.coarseIdx w_c < p.QSeq
          · rw [walkSimNextQuery_of_some_lt G p cl walk budget s hstop hcc hq]
            dsimp only
            rw [walkSimTrans_of_some_lt G p cl walk budget s _ hstop hcc hq]
            dsimp only
            split_ifs <;> dsimp only <;> omega
          · rw [walkSimNextQuery_of_some_ge G p cl walk budget s hstop hcc hq]
            dsimp only
            rw [walkSimTrans_of_some_ge G p cl walk budget s none hstop hcc hq]
            exact le_of_lt hs_lt
    have hmono_idx_le : ∀ a b, a ≤ b → (stAt a).idx ≤ (stAt b).idx := by
      intro a b hab
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        rw [ha]
      | succ b ih =>
        by_cases hEq : a = b + 1
        · subst hEq; exact le_rfl
        · exact (ih (by omega)).trans (hmono_idx b)
    have hfreeze_stay : ∀ m₀, walk.length ≤ (stAt m₀).idx ∨ budget ≤ (stAt m₀).billedClk →
        ∀ k, stAt (m₀ + k) = stAt m₀ := by
      intro m₀ hfrz k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← Nat.add_assoc, hst_succ (m₀ + k), ih]
        dsimp only [nq, trFn]
        rw [walkSimNextQuery_of_stop G p cl walk budget (stAt m₀) hfrz]
        exact walkSimTrans_of_stop G p cl walk budget (stAt m₀) none hfrz
    let Q_sim := walkSimSteps n p
    have hQ_eq : walkSimSteps (Fintype.card V) p = Q_sim := by rw [hcardV]
    have hno_freeze : ∀ m ≤ Q_sim, ¬ ((stAt m).idx < len ∧ budget ≤ (stAt m).billedClk) := by
      intro m hm ⟨hlt, hbud⟩
      have heq : stAt Q_sim = stAt m := by
        have := hfreeze_stay m (Or.inr hbud) (Q_sim - m)
        rwa [Nat.add_sub_cancel' hm] at this
      have hpos_lt : walkSimPos G p cl walk i₀ (stAt Q_sim) < target := by
        rw [heq]; exact hwalk_pos_lt (stAt m) (hsim m).1 hlt
      have hbad := hseq x₀ y i₀ hi₀ t₀ ht₀_cap
      dsimp only at hbad
      rw [hQ_eq] at hbad
      exact hbad ⟨hpos_lt, by change budget ≤ (stAt Q_sim).billedClk; rw [heq]; exact hbud⟩
    have hreal_step_le : ∀ m,
        (stAt (m + 1)).realClk ≤ (stAt m).realClk + (p.TBgWin + p.TStepMax) := by
      intro m
      rw [hst_succ m]
      let s := stAt m
      change (match nq s with
        | none => trFn s none | some slot => trFn s (some (tbl slot))).realClk ≤
        s.realClk + (p.TBgWin + p.TStepMax)
      dsimp only [nq, trFn]
      by_cases hstop : walk.length ≤ s.idx ∨ budget ≤ s.billedClk
      · rw [walkSimNextQuery_of_stop G p cl walk budget s hstop]
        dsimp only
        rw [walkSimTrans_of_stop G p cl walk budget s none hstop]; omega
      · cases hcc : coarseCenterOpt G p cl (walk.getVert s.idx) with
        | none =>
          rw [walkSimNextQuery_of_none G p cl walk budget s hstop hcc]
          dsimp only
          rw [walkSimTrans_of_none G p cl walk budget s none hstop hcc]; dsimp only; omega
        | some w_c =>
          by_cases hq : s.coarseIdx w_c < p.QSeq
          · rw [walkSimNextQuery_of_some_lt G p cl walk budget s hstop hcc hq]
            dsimp only
            rw [walkSimTrans_of_some_lt G p cl walk budget s _ hstop hcc hq]
            dsimp only
            have hstep := htFine_le_max (tbl (w_c, ⟨s.coarseIdx w_c, hq⟩)).1.1
              (tbl (w_c, ⟨s.coarseIdx w_c, hq⟩)).1.2
            split_ifs <;> dsimp only <;> omega
          · rw [walkSimNextQuery_of_some_ge G p cl walk budget s hstop hcc hq]
            dsimp only
            rw [walkSimTrans_of_some_ge G p cl walk budget s none hstop hcc hq]; dsimp only; omega
    have hreal_le_t1 : ∀ m ≤ Q_sim, (stAt m).realClk ≤ t₁ := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [show stAt 0 = walkSimInit p i₀ t₀ from detQueryRun_zero .., walkSimInit_realClk]
        exact ht₀_le
      | succ m ih =>
        intro hm
        by_cases hlen_m : walk.length ≤ (stAt m).idx
        · have heq : stAt (m + 1) = stAt m := hfreeze_stay m (Or.inl hlen_m) 1
          rw [heq]; exact ih (by omega)
        · have hlt_m : (stAt m).idx < len := Nat.lt_of_not_ge hlen_m
          have hbud_lt : (stAt m).billedClk < budget := by
            by_contra hge; exact hno_freeze m (by omega) ⟨hlt_m, le_of_not_gt hge⟩
          have hclk_bd := (hsim m).2.2.2.2.2.1
          have hreal_m : ((stAt m).realClk : ℝ) ≤
              (t₀ : ℝ) + (stAt m).billedClk + (p.TStepMax : ℝ) := by
            split_ifs at hclk_bd <;> linarith [Nat.cast_nonneg (α := ℝ) p.TStepMax]
          have hstep := hreal_step_le m
          have hstepR : ((stAt (m + 1)).realClk : ℝ) ≤
              ((stAt m).realClk : ℝ) + ((p.TBgWin + p.TStepMax : ℕ) : ℝ) := by
            exact_mod_cast hstep
          have hfin : ((stAt (m + 1)).realClk : ℝ) ≤ (t₁ : ℝ) := by
            dsimp only [budget, target] at hbud_lt
            linarith only [hreal_m, hbud_lt, hstepR, hhalf_TBase, htime]
          exact_mod_cast hfin
    -- Potential termination: `pot s := s.visited.card + min len s.idx` forces `len ≤ idx`!
    let pot (s : WalkSimState V p) : ℕ := s.visited.card + min len s.idx
    have hpot_inc : ∀ m < Q_sim, (stAt m).idx < len → pot (stAt m) + 1 ≤ pot (stAt (m + 1)) := by
      intro m hm hlt_m
      let s := stAt m
      change s.idx < len at hlt_m
      have hbud_lt : ¬ budget ≤ s.billedClk := fun hb ↦ hno_freeze m (by omega) ⟨hlt_m, hb⟩
      have hnot_stop : ¬ (walk.length ≤ s.idx ∨ budget ≤ s.billedClk) := by
        rintro (h1 | h2)
        · omega
        · exact hbud_lt h2
      rw [hst_succ m]
      change pot s + 1 ≤ pot (match nq s with
        | none => trFn s none | some slot => trFn s (some (tbl slot)))
      dsimp only [nq, trFn, pot]
      cases hcc : coarseCenterOpt G p cl (walk.getVert s.idx) with
      | none =>
        rw [walkSimNextQuery_of_none G p cl walk budget s hnot_stop hcc]
        dsimp only
        rw [walkSimTrans_of_none G p cl walk budget s none hnot_stop hcc]
        dsimp only
        have hrBg1' : 1 ≤ p.rBg := hrBg1
        omega
      | some w_c =>
        by_cases hq : s.coarseIdx w_c < p.QSeq
        · rw [walkSimNextQuery_of_some_lt G p cl walk budget s hnot_stop hcc hq]
          dsimp only
          rw [walkSimTrans_of_some_lt G p cl walk budget s _ hnot_stop hcc hq]
          dsimp only
          have hnot_mem : (w_c, (⟨s.coarseIdx w_c, hq⟩ : Fin p.QSeq)) ∉ s.visited := by
            intro hmem
            have hvis_m : ∀ w q, (w, q) ∈ s.visited ↔ q.1 < s.coarseIdx w := (hsim m).2.2.2.2.1
            have := (hvis_m w_c ⟨s.coarseIdx w_c, hq⟩).mp hmem
            dsimp only at this; omega
          have hcard_ins : (insert (w_c, (⟨s.coarseIdx w_c, hq⟩ : Fin p.QSeq)) s.visited).card =
              s.visited.card + 1 := Finset.card_insert_of_notMem hnot_mem
          split_ifs <;> dsimp only <;> simp only [hcard_ins] <;> omega
        · rw [walkSimNextQuery_of_some_ge G p cl walk budget s hnot_stop hcc hq]
          dsimp only
          rw [walkSimTrans_of_some_ge G p cl walk budget s none hnot_stop hcc hq]
          dsimp only; omega
    have hdone_end : len ≤ (stAt Q_sim).idx := by
      by_contra hlt_end
      push Not at hlt_end
      have hpot_ge : ∀ m ≤ Q_sim, m ≤ pot (stAt m) := by
        intro m
        induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m ih =>
          intro hm
          have hlt_m : (stAt m).idx < len :=
            lt_of_le_of_lt (hmono_idx_le m Q_sim (by omega)) hlt_end
          have h1 := ih (by omega)
          have h2 := hpot_inc m (by omega) hlt_m
          omega
      have hlb := hpot_ge Q_sim le_rfl
      have hvis_ub : (stAt Q_sim).visited.card ≤ n * p.QSeq := by
        calc (stAt Q_sim).visited.card ≤ Fintype.card (V × Fin p.QSeq) := Finset.card_le_univ _
          _ = n * p.QSeq := by rw [Fintype.card_prod, hcardV, Fintype.card_fin]
      have hub : pot (stAt Q_sim) < Q_sim := by
        change (stAt Q_sim).visited.card + min len (stAt Q_sim).idx < n * p.QSeq + n + 1
        have : min len (stAt Q_sim).idx ≤ len := min_le_left _ _
        omega
      omega
    -- Conclude!
    have hreal_end : (stAt Q_sim).realClk ≤ t₁ := hreal_le_t1 Q_sim le_rfl
    rcases (hsim Q_sim).2.2.2.2.2.2.2.1 hreal_end with ⟨j, hj_ge, hj_le, hj_hold⟩
    rw [min_eq_left hdone_end] at hj_ge
    have hj_eq : j = len := le_antisymm hj_le hj_ge
    subst hj_eq
    have hy : walk.getVert len = y := SimpleGraph.Walk.getVert_length walk
    rw [hy] at hj_hold
    rw [msgAtExt_of_le tr m_max ht₁_le y]
    exact optLe_trans hj_hold (hicp.mono (stAt Q_sim).realClk t₁ hreal_end y)
  · -- `p.TLoop < t₁`: `msgAtExt tr m_max t₁ y = some m_max`, immediate from soundness!
    rw [msgAtExt_of_gt tr m_max ht₁_le y]
    cases hm : m_cur with
    | none => exact optLe_none _
    | some mc =>
      rw [hm] at hhold₀
      cases hv : msgAtExt tr m_max t₀ ((optWalkOf G hconn p cl x₀ y).getVert i₀) with
      | none =>
        rw [hv] at hhold₀
        have := optGt_of_optLe (optGt_some_none mc) hhold₀
        rw [optGt_none_left] at this; cases this
      | some m0 =>
        rw [hv, optLe_some_iff] at hhold₀
        rw [optLe_some_iff]
        by_cases ht0 : t₀ ≤ p.TLoop
        · rw [msgAtExt_of_le tr m_max ht0] at hv
          rcases hicp.sound t₀ _ m0 hv with ⟨z, hz⟩
          exact hhold₀.trans (hmax z m0 hz)
        · rw [msgAtExt_of_gt tr m_max ht0] at hv
          injection hv with hveq
          exact hveq ▸ hhold₀

end DeterministicSimulation

end Papers.arxiv_2303_16832
