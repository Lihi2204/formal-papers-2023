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

public import Papers.arxiv_2303_16832.CompeteLoopDefs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Probability Trace Correctness for the Multiplexed `Compete(S)` Loop

This module proves `competeLoop_trace_correct_whp`: conditioned on any `ClusteringsGood`
clustering `cl`, any `rawSeq`, and any `DissemGood` precomputation `precomp`, the trace PMF of
`competeLoopProtocol` satisfies `AllICPOk` with failure probability at most `n ^ (-(c + 5))`.
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section LoopTraceCorrectness

/-- Generic per-step failure bound for ONE fine ICP call `(w_c, q, w_f)` on `runTrace`, proved
via `runTrace_map_pair`, `radio_causal_isolation_stutter2`, `icpProtocol_local_sound_silent`,
and `icpProtocol_correct_whp`. -/
private theorem fineStep_failure_le {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    {G : SimpleGraph V} (hconn : G.Connected) {n D α c sBound : ℕ}
    (h : LargeDiamRegime n D c sBound) (hcardV : Fintype.card V = n)
    (hKbg : 0 < (mkCompeteParams n D α c sBound).K_bg)
    {cl : V → PrecompClusterings (mkCompeteParams n D α c sBound)}
    (hcl : ClusteringsGood G (mkCompeteParams n D α c sBound) cl)
    {rawSeq : V → Fin (mkCompeteParams n D α c sBound).QSeq →
      scaleRange (mkCompeteParams n D α c sBound).D ×
        Fin (mkCompeteParams n D α c sBound).K_fine}
    {precomp : V → PrecompNodeInfo (mkCompeteParams n D α c sBound)}
    (hdis : DissemGood cl rawSeq precomp) (initMsg : V → Option Msg)
    (w_c : V) (hw_c : (cl w_c).coarseSched.cluster.interiorLvl = some 0)
    (q : Fin (mkCompeteParams n D α c sBound).QSeq)
    (ht₁ : 2 * mainStepStart (mkCompeteParams n D α c sBound) (rawSeq w_c) q.1 +
        2 * (mkCompeteParams n D α c sBound).tFine (rawSeq w_c q).1.1 ≤
      (mkCompeteParams n D α c sBound).TLoop)
    (w_f : V)
    (hw_f : ((cl w_f).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.interiorLvl = some 0)
    (hv₀ : ∃ v₀ iv₀,
      ((cl v₀).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.interiorLvl = some iv₀ ∧
      iv₀ ≤ (mkCompeteParams n D α c sBound).ℓFine (rawSeq w_c q).1.1 ∧
      ((cl v₀).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.centerId =
        ((cl w_f).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.selfId ∧
      HasClusterGap G (precompMIS cl)
        (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v₀
        (mkCompeteParams n D α c sBound).RInner ∧
      (cl v₀).coarseSched.cluster.centerId = (cl w_c).coarseSched.cluster.selfId) :
    let p := mkCompeteParams n D α c sBound
    let jk := rawSeq w_c q
    let t₀ := 2 * mainStepStart p (rawSeq w_c) q.1
    let t₁ := t₀ + 2 * p.tFine jk.1.1
    (((competeLoopProtocol p hKbg Msg).runTrace G (fun v ↦ (precomp v, initMsg v))
        p.TLoop).toOuterMeasure
      {tr | ¬ ClusterICPStepOk (fun v ↦ ((cl v).fineSched jk.1 jk.2).cluster)
        (p.ℓFine jk.1.1) w_f initMsg (traceToMsgAt tr t₀) (traceToMsgAt tr t₁)}).toReal ≤
      (3 * icpNumBlocks p.L p.R (p.ℓFine jk.1.1) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) := by
  classical
  intro p jk t₀ t₁
  let P₁ := competeLoopProtocol p hKbg Msg
  let P₂ := icpProtocol p.TMax p.B p.L p.R (p.ℓFine jk.1.1) Msg
  let init : V → PrecompNodeInfo p × Option Msg := fun v ↦ (precomp v, initMsg v)
  let infoF : V → ClusterNodeInfo p.TMax p.B := fun v ↦ ((cl v).fineSched jk.1 jk.2).cluster
  let schedF : V → ScheduleNodeInfo p.TMax p.B := fun v ↦ (cl v).fineSched jk.1 jk.2
  let ℓ := p.ℓFine jk.1.1
  let T := p.tFine jk.1.1
  -- Parameter positivity & `icpProtocol_correct_whp` prerequisites:
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hpD_eq : p.D = D := mkCompeteParams_D n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_pos : 0 < p.R := by rw [mkCompeteParams_R]; positivity
  have hRL_pos : 0 < p.R * p.L := Nat.mul_pos hR_pos (by omega)
  have htpos : ∀ j, 0 < p.tFine j := fun j ↦ by
    rw [CompeteParams.tFine_eq, icpRounds_eq, icpPhaseRounds_eq, icpNumBlocks_eq]
    have : 0 < 2 * (p.R * p.L) := by omega
    positivity
  have htBg_pos : 0 < p.tBg := by
    rw [CompeteParams.tBg_eq, icpRounds_eq, icpPhaseRounds_eq, icpNumBlocks_eq]
    have : 0 < 2 * (p.R * p.L) := by omega
    positivity
  have hcard_pow : Fintype.card V ≤ 2 ^ p.L := by
    rw [hcardV, hpL_eq]
    exact (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2))
  have hR_cond : 16 * ((p.cIn : ℝ) + 1) * Real.log (Fintype.card V) ≤ (p.R : ℝ) := by
    rw [hcardV]
    have hlog := real_log_le_L n h.hn
    have hRdef : (p.R : ℝ) = 16 * ((p.cIn : ℝ) + 2) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
      rw [mkCompeteParams_R, hpcIn_eq]; push_cast; ring
    rw [hRdef]
    have h1 : 0 ≤ 16 * ((p.cIn : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) ≤ ((Nat.clog 2 n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hlog, h1, h2]
  -- Define `A = ℓ`-interior of fine cluster `w_f`:
  let A : Finset V := Finset.univ.filter fun v : V ↦
    ∃ iv ≤ ℓ, (infoF v).interiorLvl = some iv ∧ (infoF v).centerId = (infoF w_f).selfId
  have hℓ_le_LMax : ℓ ≤ p.LMax := by
    have hj_le : jk.1.1 ≤ p.jMax := by
      rw [mkCompeteParams_jMax]
      have hmem : jk.1.1 ∈ scaleRange D := by
        let jv : ℕ := jk.1.1
        have h' : jv ∈ scaleRange p.D := jk.1.2
        rwa [hpD_eq] at h'
      exact (Nat.le_floor_iff (by
        have := largeDiam_logb2_D_ge_4000 h; linarith)).mpr (mem_scaleRange_iff.mp hmem).2.2
    rw [CompeteParams.LMax_eq]
    refine le_trans ?_ (le_max_left _ _)
    dsimp only [ℓ]; rw [CompeteParams.ℓFine_eq, CompeteParams.ℓFine_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj_le)
  -- Every vertex `z ∈ A` AND every neighbor `u` of `v ∈ A` shares `(precomp z).coarseSeq = rawSeq
  -- w_c`!
  rcases hv₀ with ⟨v₀, iv₀, hv₀_lvl, hv₀_le, hv₀_cid, hv₀_gap, hv₀_ccid⟩
  rcases hcl.coarse_part.hasGap_interior v₀ p.RInner hv₀_gap with ⟨wc', hwc'_lvl, hwc'_ball⟩
  have hwc'_eq : wc'.1 = w_c := by
    have hv₀_c := (hwc'_ball v₀ (by simp)).1
    have hsame : (cl wc'.1).coarseSched.cluster.selfId = (cl w_c).coarseSched.cluster.selfId :=
      hv₀_c.symm.trans hv₀_ccid
    exact hcl.coarse_part.ids_injective hsame
  have hdist_v₀_wf : G.dist v₀ w_f ≤ ℓ :=
    (dist_le_interiorLvl hconn (hcl.fine_part jk.1 jk.2) hw_f iv₀ v₀ hv₀_lvl hv₀_cid).trans hv₀_le
  have hseq_of_dist : ∀ z : V, G.dist v₀ z ≤ p.RInner → (precomp z).coarseSeq = rawSeq w_c := by
    intro z hdz
    rcases hwc'_ball z hdz with ⟨hcid, _, hlvl⟩
    rw [hwc'_eq] at hcid
    exact hdis.coarseSeq_eq w_c hw_c z (G.dist z wc'.1) hlvl hcid
  have hseq_A : ∀ v ∈ A, (precomp v).coarseSeq = rawSeq w_c := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨iv, hiv, hvl, hvc⟩
    have hdv : G.dist v w_f ≤ ℓ :=
      (dist_le_interiorLvl hconn (hcl.fine_part jk.1 jk.2) hw_f iv v hvl hvc).trans hiv
    have htri : G.dist v₀ v ≤ G.dist v₀ w_f + G.dist w_f v := hconn.dist_triangle
    rw [SimpleGraph.dist_comm (u := w_f) (v := v)] at htri
    refine hseq_of_dist v ?_
    rw [CompeteParams.RInner_eq]; omega
  have hseq_nb : ∀ v ∈ A, ∀ u : V, G.Adj v u → (precomp u).coarseSeq = rawSeq w_c := by
    intro v hv u hvu
    rcases (Finset.mem_filter.mp hv).2 with ⟨iv, hiv, hvl, hvc⟩
    have hdv : G.dist v w_f ≤ ℓ :=
      (dist_le_interiorLvl hconn (hcl.fine_part jk.1 jk.2) hw_f iv v hvl hvc).trans hiv
    have hdu1 : G.dist v u ≤ 1 :=
      SimpleGraph.dist_le (SimpleGraph.Walk.cons hvu SimpleGraph.Walk.nil)
    have h1 : G.dist v₀ v ≤ G.dist v₀ w_f + G.dist w_f v := hconn.dist_triangle
    have h2 : G.dist v₀ u ≤ G.dist v₀ v + G.dist v u := hconn.dist_triangle
    rw [SimpleGraph.dist_comm (u := w_f) (v := v)] at h1
    refine hseq_of_dist u ?_
    rw [CompeteParams.RInner_eq]; omega
  -- Every external neighbor `u ∉ A` of `v ∈ A` has no `interiorLvl ≤ ℓ` in fine clustering `(j,
  -- k)`!
  have hout_no_lvl : ∀ v ∈ A, ∀ u : V, G.Adj v u → u ∉ A →
      ∀ i ≤ ℓ, (infoF u).interiorLvl ≠ some i := by
    intro v hv u hvu hu i hi hul
    rcases (Finset.mem_filter.mp hv).2 with ⟨iv, _, hvl, hvc⟩
    have hadj := (hcl.fine_part jk.1 jk.2).interior_adj v u iv i hvu hvl hul
    exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, i, hi, hul, hadj.1.symm.trans hvc⟩)
  -- Express event on `runTrace` via `runTrace_map_pair` at `(t₀, t₀ + 2 * T)`:
  have ht₁' : t₀ + 2 * T ≤ p.TLoop := ht₁
  let BadPair : (V → CompeteLoopState p Msg) × (V → CompeteLoopState p Msg) → Prop :=
    fun pair ↦ ¬ ClusterICPStepOk infoF ℓ w_f initMsg
      (fun v ↦ (pair.1 v).bestMsg) (fun v ↦ (pair.2 v).bestMsg)
  have hpre_eq : {tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg |
      ¬ ClusterICPStepOk infoF ℓ w_f initMsg (traceToMsgAt tr t₀) (traceToMsgAt tr t₁)} =
      (fun tr ↦ (tr ⟨t₀, by omega⟩, tr ⟨t₀ + 2 * T, by omega⟩)) ⁻¹' {pair | BadPair pair} := by
    ext tr
    have hm0 : min t₀ p.TLoop = t₀ := min_eq_left (by omega)
    have hm1 : min t₁ p.TLoop = t₀ + 2 * T := min_eq_left ht₁'
    have hf0 : traceToMsgAt tr t₀ = fun v ↦ (tr ⟨t₀, by omega⟩ v).bestMsg := funext fun v ↦ by
      rw [traceToMsgAt_apply]; simp only [hm0]
    have hf1 : traceToMsgAt tr t₁ = fun v ↦ (tr ⟨t₀ + 2 * T, by omega⟩ v).bestMsg :=
      funext fun v ↦ by rw [traceToMsgAt_apply]; simp only [hm1]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, BadPair, hf0, hf1]
  rw [hpre_eq, ← PMF.toOuterMeasure_map_apply, P₁.runTrace_map_pair G init ht₁]
  -- Apply `toOuterMeasure_bind_failure_toReal_le` conditioned on `cfg ∈ (P₁.runState G init
  -- t₀).support`:
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (P₁.runState G init t₀)
    (fun cfg ↦ (P₁.runStateFrom G t₀ cfg (2 * T)).map fun cfg' ↦ (cfg, cfg'))
    (P₁.runState G init t₀).support
    {pair | BadPair pair}
    (by positivity : (0 : ℝ) ≤ (3 * icpNumBlocks p.L p.R ℓ : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)))
    (fun cfg hcfg _ ↦ by
      rw [PMF.toOuterMeasure_map_apply]
      let cfg₂ : V → IcpS p.TMax p.B Msg := fun v ↦ P₂.init (schedF v, (cfg v).bestMsg)
      let proj : CompeteLoopState p Msg → IcpS p.TMax p.B Msg := projMainAt p q.1 jk.1 jk.2
      -- Reachability helper: any `s₁ ∈ (P₁.runStateFrom G t₀ cfg k).support` is in `runState (t₀ +
      -- k)`:
      have hreach_tot : ∀ k s₁, s₁ ∈ (P₁.runStateFrom G t₀ cfg k).support →
          s₁ ∈ (P₁.runState G init (t₀ + k)).support := fun k s₁ hs₁ ↦ by
        rw [RadioProtocol.runState_add, PMF.mem_support_bind_iff]
        exact ⟨cfg, hcfg, hs₁⟩
      -- Helper: for any `z` with `(precomp z).coarseSeq = rawSeq w_c` and `m < T`, `s₁` at `2*m`
      -- has `mainIdx = q.1, mainLocal = m`, and `s₁'` at `2*m+1` has `¬(mainIdx = q.1 ∧ mainLocal =
      -- 0)`:
      have hcnt_even : ∀ m < T, ∀ s₁ ∈ (P₁.runStateFrom G t₀ cfg (2 * m)).support,
          ∀ z, (precomp z).coarseSeq = rawSeq w_c →
            (s₁ z).precomp = precomp z ∧ (s₁ z).mainIdx = q.1 ∧ (s₁ z).mainLocal = m := by
        intro m hm s₁ hs₁ z hz
        have hinv := competeLoop_state_invariants G p hKbg htBg_pos init (t₀ + 2 * m) s₁
          (hreach_tot (2 * m) s₁ hs₁)
        have hdiv : (t₀ + 2 * m + 1) / 2 = mainStepStart p (rawSeq w_c) q.1 + m := by
          dsimp only [t₀]; omega
        have hmc := hinv.2.1 z
        rw [hz, hdiv, mainCounter_in_step p (rawSeq w_c) htpos q.2 hm] at hmc
        exact ⟨hinv.1 z, congrArg Prod.fst hmc, congrArg Prod.snd hmc⟩
      have hcnt_odd : ∀ m < T, ∀ s₁' ∈ (P₁.runStateFrom G t₀ cfg (2 * m + 1)).support,
          ∀ z, (precomp z).coarseSeq = rawSeq w_c →
            ¬ ((s₁' z).mainIdx = q.1 ∧ (s₁' z).mainLocal = 0) := by
        intro m hm s₁' hs₁' z hz
        have hinv := competeLoop_state_invariants G p hKbg htBg_pos init (t₀ + (2 * m + 1)) s₁'
          (hreach_tot (2 * m + 1) s₁' hs₁')
        have hdiv : (t₀ + (2 * m + 1) + 1) / 2 = mainStepStart p (rawSeq w_c) q.1 + (m + 1) := by
          dsimp only [t₀]; omega
        have hmc := hinv.2.1 z
        rw [hz, hdiv] at hmc
        by_cases hlt : m + 1 < T
        · rw [mainCounter_in_step p (rawSeq w_c) htpos q.2 hlt] at hmc
          intro ⟨_, h0⟩; have := congrArg Prod.snd hmc; omega
        · have heq : m + 1 = T := by omega
          have hq_lt : q.1 < p.QSeq := q.2
          rw [heq, ← mainStepStart_succ_lt p (rawSeq w_c) q.2,
            mainCounter_at_start p (rawSeq w_c) htpos (q.1 + 1) (by omega)] at hmc
          intro ⟨hq1, _⟩; have := congrArg Prod.fst hmc; omega
      -- Helper: at end `2 * T`, for every `v ∈ A`, `optLe (P₂.output (proj (s₁ v))) (s₁
      -- v).bestMsg`!
      have hfinal_le : ∀ s₁ ∈ (P₁.runStateFrom G t₀ cfg (2 * T)).support,
          ∀ v ∈ A, optLe (P₂.output (proj (s₁ v))) (s₁ v).bestMsg := by
        intro s₁ hs₁ v hv
        have hTpos : 0 < T := htpos jk.1.1
        have h2T : 2 * T = (2 * (T - 1) + 1) + 1 := by omega
        rw [h2T, RadioProtocol.runStateFrom_succ, PMF.mem_support_bind_iff] at hs₁
        rcases hs₁ with ⟨s₁_mid, hs₁_mid, hodd_step⟩
        rw [RadioProtocol.runStateFrom_succ, PMF.mem_support_bind_iff] at hs₁_mid
        rcases hs₁_mid with ⟨s₁_pre, hs₁_pre, heven_step⟩
        have hc_pre := hcnt_even (T - 1) (by omega) s₁_pre hs₁_pre v (hseq_A v hv)
        rw [RadioProtocol.step_eq_map_pi, PMF.mem_support_map_iff] at heven_step
        rcases heven_step with ⟨c1, _, hs₁_mid_eq⟩
        rw [RadioProtocol.step_eq_map_pi, PMF.mem_support_map_iff] at hodd_step
        rcases hodd_step with ⟨c2, _, hs₁_eq⟩
        have hev_r : (t₀ + 2 * (T - 1)) % 2 = 0 := by dsimp only [t₀]; omega
        have hodd_r : (t₀ + (2 * (T - 1) + 1)) % 2 = 1 := by dsimp only [t₀]; omega
        have hmid_v : s₁_mid v = P₁.recv (t₀ + 2 * (T - 1)) (s₁_pre v) (c1 v) _ :=
          congrFun hs₁_mid_eq.symm v
        have hfin_v : s₁ v = P₁.recv (t₀ + (2 * (T - 1) + 1)) (s₁_mid v) (c2 v) _ :=
          congrFun hs₁_eq.symm v
        have hq_lt : q.1 < p.QSeq := q.2
        have hmid_main : (s₁_mid v).mainIdx = q.1 + 1 ∧ (s₁_mid v).mainLocal = 0 ∧
            optLe (P₂.output (s₁_mid v).mainSt) (s₁_mid v).bestMsg := by
          rw [hmid_v]
          dsimp only [P₁]; rw [competeLoopProtocol_recv]
          simp only [hev_r, ↓reduceIte, hc_pre.1, hc_pre.2.1, hc_pre.2.2, hq_lt, ↓reduceDIte,
            hseq_A v hv]
          have hT1 : T - 1 + 1 = p.tFine (rawSeq w_c ⟨q.1, hq_lt⟩).1.1 := by
            have hjk_eq : rawSeq w_c ⟨q.1, hq_lt⟩ = jk := rfl
            rw [hjk_eq]; dsimp only [T]; omega
          simp only [hT1, ↓reduceIte]
          exact ⟨trivial, trivial, optLe_optMax_right _ _⟩
        have hfin_eq : (s₁ v).mainIdx = q.1 + 1 ∧ (s₁ v).mainLocal = 0 ∧
            (s₁ v).mainSt = (s₁_mid v).mainSt ∧ optLe (s₁_mid v).bestMsg (s₁ v).bestMsg := by
          rw [hfin_v]
          dsimp only [P₁]; rw [competeLoopProtocol_recv]
          simp only [hodd_r, one_ne_zero, ↓reduceIte]
          by_cases hbd : (s₁_mid v).bgLocal + 1 = p.tBg
          · simp only [hbd, ↓reduceIte]
            exact ⟨hmid_main.1, hmid_main.2.1, trivial, optLe_optMax_left _ _⟩
          · simp only [hbd, ↓reduceIte]
            exact ⟨hmid_main.1, hmid_main.2.1, trivial, optLe_refl _⟩
        have hproj_eq : proj (s₁ v) = (s₁ v).mainSt := by
          dsimp only [proj]; rw [projMainAt_apply]
          have hne : ¬ ((s₁ v).mainIdx = q.1 ∧ (s₁ v).mainLocal = 0) := by
            intro ⟨h1, _⟩; omega
          simp [hne]
        rw [hproj_eq, hfin_eq.2.2.1]
        exact optLe_trans hmid_main.2.2 hfin_eq.2.2.2
      -- Apply `radio_causal_isolation_stutter2` to equate the `A`-marginal of `P₁` and `P₂`!
      have hq_lt : q.1 < p.QSeq := q.2
      have hiso : (P₁.runStateFrom G t₀ cfg (2 * T)).map (fun s (v : A) ↦ proj (s v.1)) =
          (P₂.runStateFrom G 0 cfg₂ T).map (fun s (v : A) ↦ s v.1) := by
        refine radio_causal_isolation_stutter2 P₁ P₂ t₀ T cfg cfg₂ A proj ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · -- `hinit`:
          intro v hv
          have h0 := hcnt_even 0 (htpos jk.1.1) cfg (by rw [RadioProtocol.runStateFrom_zero]; simp)
            v (hseq_A v hv)
          dsimp only [proj, cfg₂, schedF]; rw [projMainAt_apply]
          simp only [h0.2.1, h0.2.2, and_self, ↓reduceIte, h0.1, hdis.cl_eq v]
          rfl
        · -- `hcoin`:
          intro m hm s₁ hs₁ v hv
          have hc := hcnt_even m hm s₁ hs₁ v (hseq_A v hv)
          have hev_r : (t₀ + 2 * m) % 2 = 0 := by dsimp only [t₀]; omega
          dsimp only [P₁, proj]; rw [competeLoopProtocol_coin, projMainAt_apply]
          simp only [hev_r, ↓reduceIte, hc.1, hc.2.1, hc.2.2, hq_lt, ↓reduceDIte, hseq_A v hv,
            true_and]
          rfl
        · -- `hsend`:
          intro m hm s₁ hs₁ v hv c _
          have hc := hcnt_even m hm s₁ hs₁ v (hseq_A v hv)
          have hev_r : (t₀ + 2 * m) % 2 = 0 := by dsimp only [t₀]; omega
          dsimp only [P₁, proj]; rw [competeLoopProtocol_send, projMainAt_apply]
          simp only [hev_r, ↓reduceIte, hc.1, hc.2.1, hc.2.2, hq_lt, ↓reduceDIte, hseq_A v hv,
            true_and]
          rfl
        · -- `hrecv`:
          intro m hm s₁ hs₁ v hv c _ hr
          have hc := hcnt_even m hm s₁ hs₁ v (hseq_A v hv)
          have hev_r : (t₀ + 2 * m) % 2 = 0 := by dsimp only [t₀]; omega
          dsimp only [P₁, proj]; rw [competeLoopProtocol_recv, projMainAt_apply, projMainAt_apply]
          simp only [hev_r, ↓reduceIte, hc.1, hc.2.1, hc.2.2, hq_lt, ↓reduceDIte, hseq_A v hv,
            true_and]
          by_cases hdone : m + 1 = p.tFine (rawSeq w_c ⟨q.1, hq_lt⟩).1.1
          · simp only [hdone, ↓reduceIte]
            have hne : q.1 + 1 ≠ q.1 := by omega
            simp only [hne, false_and, ↓reduceIte]
            rfl
          · simp only [hdone, ↓reduceIte]
            have hne : m + 1 ≠ 0 := by omega
            simp only [hne, and_false, ↓reduceIte]
            rfl
        · -- `hsil₁`: external neighbor `u ∉ A` of `v ∈ A` is silent!
          intro m hm s₁ hs₁ v hv u hvu hu c _
          have hcu := hcnt_even m hm s₁ hs₁ u (hseq_nb v hv u hvu)
          have hev_r : (t₀ + 2 * m) % 2 = 0 := by dsimp only [t₀]; omega
          dsimp only [P₁]; rw [competeLoopProtocol_send]
          simp only [hev_r, ↓reduceIte, hcu.1, hcu.2.1, hcu.2.2, hq_lt, ↓reduceDIte,
            hseq_nb v hv u hvu]
          have hsil_lvl : ∀ i ≤ ℓ, ((precomp u).cl.fineSched jk.1 jk.2).cluster.interiorLvl ≠
              some i := by
            rw [hdis.cl_eq u]; exact hout_no_lvl v hv u hvu hu
          by_cases hm0 : m = 0
          · simp only [hm0, ↓reduceIte]
            have hr0 := RadioProtocol.LocalReachableWhen.zero
              (P := P₂) (Pmsg := fun _ ↦ True) (x₀ :=
                ((precomp u).cl.fineSched jk.1 jk.2, (s₁ u).bestMsg))
            exact (icpProtocol_local_sound_silent (fun _ ↦ True) _ _ (fun _ _ ↦ trivial)
              hr0).2.1 hsil_lvl 0 c
          · simp only [hm0, ↓reduceIte]
            have hinv := competeLoop_state_invariants G p hKbg htBg_pos init (t₀ + 2 * m) s₁
              (hreach_tot (2 * m) s₁ hs₁)
            rcases hinv.2.2.2.2.1 u (by rw [hcu.2.1]; exact q.2) (by rw [hcu.2.2]; exact hm0) with
              ⟨m₀, _, hreach⟩
            have hreach' : P₂.LocalReachableWhen (fun _ ↦ True)
                ((precomp u).cl.fineSched jk.1 jk.2, m₀) (s₁ u).mainSt := by
              have hjk_u : (precomp u).coarseSeq ⟨(s₁ u).mainIdx, by rw [hcu.2.1]; exact q.2⟩ =
                  jk := by
                rw [hseq_nb v hv u hvu]; congr 1; exact Fin.ext hcu.2.1
              have hreach2 : P₂.LocalReachableWhen
                  (fun w ↦ ∃ z, (init z).2 = some (icpWireMsg w))
                  ((precomp u).cl.fineSched jk.1 jk.2, m₀) (s₁ u).mainSt := by
                convert hreach using 2
                · exact congrArg (fun x : scaleRange p.D × Fin p.K_fine ↦ p.ℓFine x.1.1) hjk_u.symm
                · rw [hjk_u]
              exact RadioProtocol.localReachableWhen_invariant
                (fun st ↦ P₂.LocalReachableWhen (fun _ ↦ True)
                  ((precomp u).cl.fineSched jk.1 jk.2, m₀) st)
                RadioProtocol.LocalReachableWhen.zero
                (fun _ _ _ _ ih' _ ↦ RadioProtocol.LocalReachableWhen.succ ih' (fun _ _ ↦ trivial))
                hreach2
            exact (icpProtocol_local_sound_silent (fun _ ↦ True) _ _ (fun _ _ ↦ trivial)
              hreach').2.1 hsil_lvl m c
        · -- `hsil₂`: external neighbor `u ∉ A` of `v ∈ A` is silent in `P₂`!
          intro m _ s₂ hs₂ v hv u hvu hu c _
          have hr := icp_runStateFrom_local_reachable G p.TMax p.B p.L p.R ℓ schedF
            (fun z ↦ (cfg z).bestMsg) m s₂ hs₂ u
          exact (icpProtocol_local_sound_silent (fun _ ↦ True) _ _ (fun _ _ ↦ trivial) hr).2.1
            (hout_no_lvl v hv u hvu hu) m c
        · -- `hstutter`: odd rounds leave `proj` unchanged on `A`!
          intro m hm s₁' hs₁' v hv c _ _
          have hne := hcnt_odd m hm s₁' hs₁' v (hseq_A v hv)
          have hodd_r : (t₀ + 2 * m + 1) % 2 = 1 := by dsimp only [t₀]; omega
          dsimp only [P₁, proj]; rw [competeLoopProtocol_recv, projMainAt_apply, projMainAt_apply]
          simp only [hodd_r, one_ne_zero, ↓reduceIte, hne]
          by_cases hbd : (s₁' v).bgLocal + 1 = p.tBg
          · simp only [hbd, ↓reduceIte, hne]
          · simp only [hbd, ↓reduceIte, hne]
      -- Now reduce failure on `P₁.runStateFrom` to `P₂.run` via `hiso` + `hfinal_le`!
      let BadA (outA : A → Option Msg) : Prop :=
        ¬ ((∀ v : A, optLe ((cfg w_f).bestMsg) (outA v)) ∧
          ((∃ u : A, optGt ((cfg u.1).bestMsg) ((cfg w_f).bestMsg) = true) →
            ∃ m', (∃ z, (cfg z).bestMsg = some m') ∧ optGt (some m') ((cfg w_f).bestMsg) = true ∧
              ∀ v : A, optLe (some m') (outA v)))
      have hcfg_snd : ∀ z m, (cfg z).bestMsg = some m → ∃ z', initMsg z' = some m :=
        (competeLoop_state_invariants G p hKbg htBg_pos init t₀ cfg hcfg).2.2.2.1
      have hsub1 : (fun cfg' ↦ (cfg, cfg')) ⁻¹' {pair | BadPair pair} ∩
          (P₁.runStateFrom G t₀ cfg (2 * T)).support ⊆
          (fun s (v : A) ↦ P₂.output (proj (s v.1))) ⁻¹' {outA | BadA outA} := by
        intro s₁ ⟨hbad, hs₁⟩ hokA
        apply hbad
        refine ⟨fun v iv hvl hiv hvc ↦ ?_, fun ⟨u, iu, hul, hiu, huc, hgt⟩ ↦ ?_⟩
        · have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v, iv, hiv, hvl, hvc⟩
          exact optLe_trans (hokA.1 ⟨v, hvA⟩) (hfinal_le s₁ hs₁ v hvA)
        · have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, iu, hiu, hul, huc⟩
          rcases hokA.2 ⟨⟨u, huA⟩, hgt⟩ with ⟨m', ⟨z, hzm⟩, hmgt, hall⟩
          refine ⟨m', hcfg_snd z m' hzm, hmgt, fun v iv hvl hiv hvc ↦ ?_⟩
          have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ v, iv, hiv, hvl, hvc⟩
          exact optLe_trans (hall ⟨v, hvA⟩) (hfinal_le s₁ hs₁ v hvA)
      have hmeas_inter :
          (P₁.runStateFrom G t₀ cfg (2 * T)).toOuterMeasure
            ((fun cfg' ↦ (cfg, cfg')) ⁻¹' {pair | BadPair pair}) =
          (P₁.runStateFrom G t₀ cfg (2 * T)).toOuterMeasure
            ((fun cfg' ↦ (cfg, cfg')) ⁻¹' {pair | BadPair pair} ∩
              (P₁.runStateFrom G t₀ cfg (2 * T)).support) := by
        let E : Set (V → CompeteLoopState p Msg) :=
          (fun cfg' ↦ (cfg, cfg')) ⁻¹' {pair | BadPair pair}
        let Supp := (P₁.runStateFrom G t₀ cfg (2 * T)).support
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun s₁ ↦ ?_
        by_cases hs₁ : s₁ ∈ Supp
        · by_cases hb : s₁ ∈ E
          · have hbi : s₁ ∈ E ∩ Supp := ⟨hb, hs₁⟩
            rw [Set.indicator_of_mem hb, Set.indicator_of_mem hbi]
          · have hnb : s₁ ∉ E ∩ Supp := fun h ↦ hb h.1
            rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hnb]
        · have hz : P₁.runStateFrom G t₀ cfg (2 * T) s₁ = 0 := by
            simpa [Supp, PMF.mem_support_iff] using hs₁
          simp [hz]
      have hstep1 :
          ((P₁.runStateFrom G t₀ cfg (2 * T)).toOuterMeasure
            ((fun cfg' ↦ (cfg, cfg')) ⁻¹' {pair | BadPair pair})).toReal ≤
          (((P₁.runStateFrom G t₀ cfg (2 * T)).map
              (fun s (v : A) ↦ P₂.output (proj (s v.1)))).toOuterMeasure
            {outA | BadA outA}).toReal := by
        rw [hmeas_inter, PMF.toOuterMeasure_map_apply]
        exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ hsub1)
      have hmap_eq :
          (P₁.runStateFrom G t₀ cfg (2 * T)).map (fun s (v : A) ↦ P₂.output (proj (s v.1))) =
          (P₂.run G (fun v ↦ (schedF v, (cfg v).bestMsg)) T).map (fun out (v : A) ↦ out v.1) := by
        have h1 : (fun (s : V → CompeteLoopState p Msg) (v : A) ↦ P₂.output (proj (s v.1))) =
            (fun (sA : A → IcpS p.TMax p.B Msg) (v : A) ↦ P₂.output (sA v)) ∘
              (fun (s : V → CompeteLoopState p Msg) (v : A) ↦ proj (s v.1)) := rfl
        have h2 : (fun (s : V → IcpS p.TMax p.B Msg) (v : A) ↦ P₂.output (s v.1)) =
            (fun (sA : A → IcpS p.TMax p.B Msg) (v : A) ↦ P₂.output (sA v)) ∘
              (fun (s : V → IcpS p.TMax p.B Msg) (v : A) ↦ s v.1) := rfl
        rw [h1, ← PMF.map_comp, hiso, PMF.map_comp, ← h2,
          RadioProtocol.run_eq_map_runState, PMF.map_comp,
          RadioProtocol.runStateFrom_zero_eq_runState]
        rfl
      have hsub2 : (fun out (v : A) ↦ out v.1) ⁻¹' {outA | BadA outA} ⊆
          {out | ¬ ICPOk infoF ℓ (fun v ↦ (cfg v).bestMsg) out} := by
        intro out hbad hok
        apply hbad
        refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨⟨u, hu⟩, hgt⟩ ↦ ?_⟩
        · rcases (Finset.mem_filter.mp hv).2 with ⟨iv, hiv, hvl, hvc⟩
          exact hok.downward w_f hw_f v iv hvl hiv hvc
        · rcases (Finset.mem_filter.mp hu).2 with ⟨iu, hiu, hul, huc⟩
          rcases hok.advance w_f hw_f ⟨u, iu, hul, hiu, huc, hgt⟩ with ⟨m', hz, hmgt, hall⟩
          refine ⟨m', hz, hmgt, fun ⟨v, hv⟩ ↦ ?_⟩
          rcases (Finset.mem_filter.mp hv).2 with ⟨iv, hiv, hvl, hvc⟩
          exact hall v iv hvl hiv hvc
      rw [hmap_eq, PMF.toOuterMeasure_map_apply] at hstep1
      have hstep2 :
          (((P₂.run G (fun v ↦ (schedF v, (cfg v).bestMsg)) T).toOuterMeasure
            ((fun out (v : A) ↦ out v.1) ⁻¹' {outA | BadA outA}))).toReal ≤
          ((P₂.run G (fun v ↦ (schedF v, (cfg v).bestMsg)) T).toOuterMeasure
            {out | ¬ ICPOk infoF ℓ (fun v ↦ (cfg v).bestMsg) out}).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ hsub2)
      have hcard2 : 2 ≤ Fintype.card V := hcardV ▸ h.hn
      have hicp := icpProtocol_correct_whp (ℓ := ℓ) hconn hcard2 (by omega) hR_pos hcard_pow
        hR_cond (hcl.fine_part jk.1 jk.2) (hcl.fine_sched jk.1 jk.2) (fun v ↦ (cfg v).bestMsg)
      rw [hcardV] at hicp
      have hT_eq : T = icpRounds p.L p.R ℓ := CompeteParams.tFine_eq p jk.1.1
      rw [← hT_eq] at hicp
      exact hstep1.trans (hstep2.trans hicp))
  have hsupp_zero : ((P₁.runState G init t₀).toOuterMeasure
      (P₁.runState G init t₀).supportᶜ).toReal = 0 := by
    have h0 : (P₁.runState G init t₀).toOuterMeasure (P₁.runState G init t₀).supportᶜ = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      by_cases ha : a ∈ (P₁.runState G init t₀).support
      · simp [ha]
      · have hz : P₁.runState G init t₀ a = 0 := by simpa [PMF.mem_support_iff] using ha
        simp [hz]
    rw [h0, ENNReal.toReal_zero]
  linarith only [hbind, hsupp_zero]

/-- Generic per-step failure bound for ONE background ICP call `qbg` (covering ALL background
clusters `w_b` simultaneously!) on `runTrace`, proved via `runTrace_map_pair`,
`radio_causal_isolation_stutter2` with `A = Finset.univ`, and `icpProtocol_correct_whp`. -/
private theorem bgStep_failure_le {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    {G : SimpleGraph V} (hconn : G.Connected) {n D α c sBound : ℕ}
    (h : LargeDiamRegime n D c sBound) (hcardV : Fintype.card V = n)
    (hKbg : 0 < (mkCompeteParams n D α c sBound).K_bg)
    {cl : V → PrecompClusterings (mkCompeteParams n D α c sBound)}
    (hcl : ClusteringsGood G (mkCompeteParams n D α c sBound) cl)
    {rawSeq : V → Fin (mkCompeteParams n D α c sBound).QSeq →
      scaleRange (mkCompeteParams n D α c sBound).D ×
        Fin (mkCompeteParams n D α c sBound).K_fine}
    {precomp : V → PrecompNodeInfo (mkCompeteParams n D α c sBound)}
    (hdis : DissemGood cl rawSeq precomp) (initMsg : V → Option Msg)
    (qbg : ℕ)
    (ht₁ : 2 * qbg * (mkCompeteParams n D α c sBound).tBg + 1 +
        2 * (mkCompeteParams n D α c sBound).tBg ≤
      (mkCompeteParams n D α c sBound).TLoop) :
    let p := mkCompeteParams n D α c sBound
    let t₀ := 2 * qbg * p.tBg + 1
    let t₁ := t₀ + 2 * p.tBg
    let kbg : Fin p.K_bg := ⟨qbg % p.K_bg, Nat.mod_lt _ hKbg⟩
    (((competeLoopProtocol p hKbg Msg).runTrace G (fun v ↦ (precomp v, initMsg v))
        p.TLoop).toOuterMeasure
      {tr | ¬ ∀ w_b : V, ((cl w_b).bgSched kbg).cluster.interiorLvl = some 0 →
        ClusterICPStepOk (fun v ↦ ((cl v).bgSched kbg).cluster)
          (p.TBg + 1) w_b initMsg (traceToMsgAt tr t₀) (traceToMsgAt tr t₁)}).toReal ≤
      (3 * icpNumBlocks p.L p.R (p.TBg + 1) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) := by
  classical
  intro p t₀ t₁ kbg
  let P₁ := competeLoopProtocol p hKbg Msg
  let P₂ := icpProtocol p.TMax p.B p.L p.R (p.TBg + 1) Msg
  let init : V → PrecompNodeInfo p × Option Msg := fun v ↦ (precomp v, initMsg v)
  let infoB : V → ClusterNodeInfo p.TMax p.B := fun v ↦ ((cl v).bgSched kbg).cluster
  let schedB : V → ScheduleNodeInfo p.TMax p.B := fun v ↦ (cl v).bgSched kbg
  let T := p.tBg
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_pos : 0 < p.R := by rw [mkCompeteParams_R]; positivity
  have htBg_pos : 0 < T := by
    dsimp only [T]; rw [CompeteParams.tBg_eq, icpRounds_eq, icpPhaseRounds_eq, icpNumBlocks_eq]
    have : 0 < 2 * (p.R * p.L) := by have := Nat.mul_pos hR_pos (by omega : 0 < p.L); omega
    positivity
  have hcard_pow : Fintype.card V ≤ 2 ^ p.L := by
    rw [hcardV, hpL_eq]
    exact (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2))
  have hR_cond : 16 * ((p.cIn : ℝ) + 1) * Real.log (Fintype.card V) ≤ (p.R : ℝ) := by
    rw [hcardV]
    have hlog := real_log_le_L n h.hn
    have hRdef : (p.R : ℝ) = 16 * ((p.cIn : ℝ) + 2) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
      rw [mkCompeteParams_R, hpcIn_eq]; push_cast; ring
    rw [hRdef]
    have h1 : 0 ≤ 16 * ((p.cIn : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) ≤ ((Nat.clog 2 n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hlog, h1, h2]
  have ht₁' : t₀ + 2 * T ≤ p.TLoop := ht₁
  have ht₀_eq : t₀ = 2 * (qbg * T) + 1 := by dsimp only [t₀, T]; ring
  let BadPair : (V → CompeteLoopState p Msg) × (V → CompeteLoopState p Msg) → Prop :=
    fun pair ↦ ¬ ∀ w_b : V, (infoB w_b).interiorLvl = some 0 →
      ClusterICPStepOk infoB (p.TBg + 1) w_b initMsg
        (fun v ↦ (pair.1 v).bestMsg) (fun v ↦ (pair.2 v).bestMsg)
  have hpre_eq : {tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg |
      ¬ ∀ w_b : V, (infoB w_b).interiorLvl = some 0 →
        ClusterICPStepOk infoB (p.TBg + 1) w_b initMsg
          (traceToMsgAt tr t₀) (traceToMsgAt tr t₁)} =
      (fun tr ↦ (tr ⟨t₀, by omega⟩, tr ⟨t₀ + 2 * T, by omega⟩)) ⁻¹' {pair | BadPair pair} := by
    ext tr
    have hm0 : min t₀ p.TLoop = t₀ := min_eq_left (by omega)
    have hm1 : min t₁ p.TLoop = t₀ + 2 * T := min_eq_left ht₁'
    have hf0 : traceToMsgAt tr t₀ = fun v ↦ (tr ⟨t₀, by omega⟩ v).bestMsg := funext fun v ↦ by
      rw [traceToMsgAt_apply]; simp only [hm0]
    have hf1 : traceToMsgAt tr t₁ = fun v ↦ (tr ⟨t₀ + 2 * T, by omega⟩ v).bestMsg :=
      funext fun v ↦ by rw [traceToMsgAt_apply]; simp only [hm1]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, BadPair, hf0, hf1]
  rw [hpre_eq, ← PMF.toOuterMeasure_map_apply, P₁.runTrace_map_pair G init ht₁']
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
    (P₁.runState G init t₀)
    (fun cfg ↦ (P₁.runStateFrom G t₀ cfg (2 * T)).map fun cfg' ↦ (cfg, cfg'))
    (P₁.runState G init t₀).support
    {pair | BadPair pair}
    (by positivity : (0 : ℝ) ≤
      (3 * icpNumBlocks p.L p.R (p.TBg + 1) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)))
    (fun cfg hcfg _ ↦ by
      rw [PMF.toOuterMeasure_map_apply]
      let cfg₂ : V → IcpS p.TMax p.B Msg := fun v ↦ P₂.init (schedB v, (cfg v).bestMsg)
      let proj : CompeteLoopState p Msg → IcpS p.TMax p.B Msg := projBgAt p hKbg qbg
      have hreach_tot : ∀ k s₁, s₁ ∈ (P₁.runStateFrom G t₀ cfg k).support →
          s₁ ∈ (P₁.runState G init (t₀ + k)).support := fun k s₁ hs₁ ↦ by
        rw [RadioProtocol.runState_add, PMF.mem_support_bind_iff]
        exact ⟨cfg, hcfg, hs₁⟩
      have hcnt_act : ∀ m < T, ∀ s₁ ∈ (P₁.runStateFrom G t₀ cfg (2 * m)).support,
          ∀ v : V, (s₁ v).precomp = precomp v ∧ (s₁ v).bgIdx = qbg ∧ (s₁ v).bgLocal = m := by
        intro m hm s₁ hs₁ v
        have hinv := competeLoop_state_invariants G p hKbg htBg_pos init (t₀ + 2 * m) s₁
          (hreach_tot (2 * m) s₁ hs₁)
        have hdiv : (t₀ + 2 * m) / 2 = m + T * qbg := by
          have h1 : t₀ + 2 * m = 2 * (m + T * qbg) + 1 := by rw [ht₀_eq]; ring
          omega
        rcases hinv.2.2.1 v with ⟨hbi, hbl⟩
        rw [hdiv, Nat.add_mul_div_left _ _ htBg_pos, Nat.div_eq_of_lt hm, zero_add] at hbi
        rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm] at hbl
        exact ⟨hinv.1 v, hbi, hbl⟩
      have hcnt_stut : ∀ m < T, ∀ s₁' ∈ (P₁.runStateFrom G t₀ cfg (2 * m + 1)).support,
          ∀ v : V, ¬ ((s₁' v).bgIdx = qbg ∧ (s₁' v).bgLocal = 0) := by
        intro m hm s₁' hs₁' v
        have hinv := competeLoop_state_invariants G p hKbg htBg_pos init (t₀ + (2 * m + 1)) s₁'
          (hreach_tot (2 * m + 1) s₁' hs₁')
        have hdiv : (t₀ + (2 * m + 1)) / 2 = (m + 1) + T * qbg := by
          have h1 : t₀ + (2 * m + 1) = 2 * ((m + 1) + T * qbg) := by rw [ht₀_eq]; ring
          omega
        rcases hinv.2.2.1 v with ⟨hbi, hbl⟩
        by_cases hlt : m + 1 < T
        · rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at hbl
          intro ⟨_, h0⟩; omega
        · have heq : m + 1 = T := by omega
          have hmul : (t₀ + (2 * m + 1)) / 2 = (qbg + 1) * T := by
            rw [hdiv, heq, Nat.add_one_mul]; ring
          rw [hmul, Nat.mul_div_cancel _ htBg_pos] at hbi
          intro ⟨h1, _⟩; omega
      have hfinal_le : ∀ s₁ ∈ (P₁.runStateFrom G t₀ cfg (2 * T)).support,
          ∀ v : V, optLe (P₂.output (proj (s₁ v))) (s₁ v).bestMsg := by
        intro s₁ hs₁ v
        have h2T : 2 * T = (2 * (T - 1) + 1) + 1 := by omega
        rw [h2T, RadioProtocol.runStateFrom_succ, PMF.mem_support_bind_iff] at hs₁
        rcases hs₁ with ⟨s₁_mid, hs₁_mid, heven_step⟩
        rw [RadioProtocol.runStateFrom_succ, PMF.mem_support_bind_iff] at hs₁_mid
        rcases hs₁_mid with ⟨s₁_pre, hs₁_pre, hodd_step⟩
        have hc_pre := hcnt_act (T - 1) (by omega) s₁_pre hs₁_pre v
        rw [RadioProtocol.step_eq_map_pi, PMF.mem_support_map_iff] at hodd_step
        rcases hodd_step with ⟨c1, _, hs₁_mid_eq⟩
        rw [RadioProtocol.step_eq_map_pi, PMF.mem_support_map_iff] at heven_step
        rcases heven_step with ⟨c2, _, hs₁_eq⟩
        have hodd_r : (t₀ + 2 * (T - 1)) % 2 = 1 := by omega
        have hev_r : (t₀ + (2 * (T - 1) + 1)) % 2 = 0 := by omega
        have hmid_v : s₁_mid v = P₁.recv (t₀ + 2 * (T - 1)) (s₁_pre v) (c1 v) _ :=
          congrFun hs₁_mid_eq.symm v
        have hfin_v : s₁ v = P₁.recv (t₀ + (2 * (T - 1) + 1)) (s₁_mid v) (c2 v) _ :=
          congrFun hs₁_eq.symm v
        have hmid_bg : (s₁_mid v).bgIdx = qbg + 1 ∧ (s₁_mid v).bgLocal = 0 ∧
            optLe (P₂.output (s₁_mid v).bgSt) (s₁_mid v).bestMsg := by
          rw [hmid_v]
          dsimp only [P₁]; rw [competeLoopProtocol_recv]
          simp only [hodd_r, one_ne_zero, ↓reduceIte, hc_pre.2.1, hc_pre.2.2]
          have hT1 : T - 1 + 1 = p.tBg := by dsimp only [T]; omega
          simp only [hT1, ↓reduceIte]
          exact ⟨trivial, trivial, optLe_optMax_right _ _⟩
        have hfin_eq : (s₁ v).bgIdx = qbg + 1 ∧ (s₁ v).bgLocal = 0 ∧
            (s₁ v).bgSt = (s₁_mid v).bgSt ∧ optLe (s₁_mid v).bestMsg (s₁ v).bestMsg := by
          rw [hfin_v]
          dsimp only [P₁]; rw [competeLoopProtocol_recv]
          simp only [hev_r, ↓reduceIte]
          by_cases hci : (s₁_mid v).mainIdx < p.QSeq
          · simp only [hci, ↓reduceDIte]
            by_cases hmd : (s₁_mid v).mainLocal + 1 =
                p.tFine ((s₁_mid v).precomp.coarseSeq ⟨(s₁_mid v).mainIdx, hci⟩).1.1
            · simp only [hmd, ↓reduceIte]
              exact ⟨hmid_bg.1, hmid_bg.2.1, trivial, optLe_optMax_left _ _⟩
            · simp only [hmd, ↓reduceIte]
              exact ⟨hmid_bg.1, hmid_bg.2.1, trivial, optLe_refl _⟩
          · simp only [hci, ↓reduceDIte]
            exact ⟨hmid_bg.1, hmid_bg.2.1, trivial, optLe_refl _⟩
        have hproj_eq : proj (s₁ v) = (s₁ v).bgSt := by
          dsimp only [proj]; rw [projBgAt_apply]
          have hne : ¬ ((s₁ v).bgIdx = qbg ∧ (s₁ v).bgLocal = 0) := by
            intro ⟨h1, _⟩; omega
          simp [hne]
        rw [hproj_eq, hfin_eq.2.2.1]
        exact optLe_trans hmid_bg.2.2 hfin_eq.2.2.2
      -- Apply `radio_causal_isolation_stutter2` with `A = Finset.univ` (external silence vacuous!):
      let U : Finset V := Finset.univ
      have hiso : (P₁.runStateFrom G t₀ cfg (2 * T)).map
            (fun (s : V → CompeteLoopState p Msg) (v : U) ↦ proj (s v.1)) =
          (P₂.runStateFrom G 0 cfg₂ T).map (fun (s : V → IcpS p.TMax p.B Msg) (v : U) ↦ s v.1) := by
        refine radio_causal_isolation_stutter2 P₁ P₂ t₀ T cfg cfg₂ U proj
          ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro v _
          have h0 := hcnt_act 0 htBg_pos cfg (by rw [RadioProtocol.runStateFrom_zero]; simp) v
          dsimp only [proj, cfg₂, schedB]; rw [projBgAt_apply]
          simp only [h0.2.1, h0.2.2, and_self, ↓reduceIte, h0.1, hdis.cl_eq v]
          rfl
        · intro m hm s₁ hs₁ v _
          have hc := hcnt_act m hm s₁ hs₁ v
          have hodd_r : (t₀ + 2 * m) % 2 = 1 := by omega
          dsimp only [P₁, proj]; rw [competeLoopProtocol_coin, projBgAt_apply]
          simp only [hodd_r, one_ne_zero, ↓reduceIte, hc.2.1, hc.2.2, true_and]
          rfl
        · intro m hm s₁ hs₁ v _ c _
          have hc := hcnt_act m hm s₁ hs₁ v
          have hodd_r : (t₀ + 2 * m) % 2 = 1 := by omega
          dsimp only [P₁, proj]; rw [competeLoopProtocol_send, projBgAt_apply]
          simp only [hodd_r, one_ne_zero, ↓reduceIte, hc.2.1, hc.2.2, true_and]
          rfl
        · intro m hm s₁ hs₁ v _ c _ hr
          have hc := hcnt_act m hm s₁ hs₁ v
          have hodd_r : (t₀ + 2 * m) % 2 = 1 := by omega
          dsimp only [P₁, proj]; rw [competeLoopProtocol_recv, projBgAt_apply, projBgAt_apply]
          simp only [hodd_r, one_ne_zero, ↓reduceIte, hc.2.1, hc.2.2, true_and]
          by_cases hdone : m + 1 = p.tBg
          · simp only [hdone, ↓reduceIte]
            have hne : qbg + 1 ≠ qbg := by omega
            simp only [hne, false_and, ↓reduceIte]
            rfl
          · simp only [hdone, ↓reduceIte]
            have hne : m + 1 ≠ 0 := by omega
            simp only [hne, and_false, ↓reduceIte]
            rfl
        · intro _ _ _ _ _ _ u _ hu; exact absurd (Finset.mem_univ u) hu
        · intro _ _ _ _ _ _ u _ hu; exact absurd (Finset.mem_univ u) hu
        · intro m hm s₁' hs₁' v _ c _ _
          have hne := hcnt_stut m hm s₁' hs₁' v
          have hev_r : (t₀ + 2 * m + 1) % 2 = 0 := by omega
          dsimp only [P₁, proj]; rw [competeLoopProtocol_recv, projBgAt_apply, projBgAt_apply]
          simp only [hev_r, ↓reduceIte, hne]
          by_cases hci : (s₁' v).mainIdx < p.QSeq
          · simp only [hci, ↓reduceDIte]
            by_cases hmd : (s₁' v).mainLocal + 1 =
                p.tFine ((s₁' v).precomp.coarseSeq ⟨(s₁' v).mainIdx, hci⟩).1.1
            · simp only [hmd, ↓reduceIte, hne]
            · simp only [hmd, ↓reduceIte, hne]
          · simp only [hci, ↓reduceDIte, hne, ↓reduceIte]
      -- Push `hiso` down to `V → Option Msg`:
      have hiso_out :
          (P₁.runStateFrom G t₀ cfg (2 * T)).map (fun s v ↦ P₂.output (proj (s v))) =
          P₂.run G (fun v ↦ (schedB v, (cfg v).bestMsg)) T := by
        have h1 : (fun (s : V → CompeteLoopState p Msg) v ↦ P₂.output (proj (s v))) =
            (fun (f : U → IcpS p.TMax p.B Msg) v ↦
              P₂.output (f ⟨v, Finset.mem_univ v⟩)) ∘
            (fun (s : V → CompeteLoopState p Msg) (v : U) ↦ proj (s v.1)) := rfl
        have h2 : (fun (s : V → IcpS p.TMax p.B Msg) v ↦ P₂.output (s v)) =
            (fun (f : U → IcpS p.TMax p.B Msg) v ↦
              P₂.output (f ⟨v, Finset.mem_univ v⟩)) ∘
            (fun (s : V → IcpS p.TMax p.B Msg) (v : U) ↦ s v.1) := rfl
        rw [h1, ← PMF.map_comp, hiso, PMF.map_comp, ← h2, RadioProtocol.run_eq_map_runState,
          RadioProtocol.runStateFrom_zero_eq_runState]
      have hcfg_snd : ∀ z m, (cfg z).bestMsg = some m → ∃ z', initMsg z' = some m :=
        (competeLoop_state_invariants G p hKbg htBg_pos init t₀ cfg hcfg).2.2.2.1
      have hsub : (fun cfg' ↦ (cfg, cfg')) ⁻¹' {pair | BadPair pair} ∩
          (P₁.runStateFrom G t₀ cfg (2 * T)).support ⊆
          (fun s v ↦ P₂.output (proj (s v))) ⁻¹'
            {out | ¬ ICPOk infoB (p.TBg + 1) (fun v ↦ (cfg v).bestMsg) out} := by
        intro s₁ ⟨hbad, hs₁⟩ hok
        apply hbad
        intro w_b hw_b
        refine ⟨fun v iv hvl hiv hvc ↦
            optLe_trans (hok.downward w_b hw_b v iv hvl hiv hvc) (hfinal_le s₁ hs₁ v),
          fun hex ↦ ?_⟩
        rcases hok.advance w_b hw_b hex with ⟨m', ⟨z, hzm⟩, hmgt, hall⟩
        exact ⟨m', hcfg_snd z m' hzm, hmgt, fun v iv hvl hiv hvc ↦
          optLe_trans (hall v iv hvl hiv hvc) (hfinal_le s₁ hs₁ v)⟩
      have hmeas_inter :
          (P₁.runStateFrom G t₀ cfg (2 * T)).toOuterMeasure
            ((fun cfg' ↦ (cfg, cfg')) ⁻¹' {pair | BadPair pair}) =
          (P₁.runStateFrom G t₀ cfg (2 * T)).toOuterMeasure
            ((fun cfg' ↦ (cfg, cfg')) ⁻¹' {pair | BadPair pair} ∩
              (P₁.runStateFrom G t₀ cfg (2 * T)).support) := by
        let E : Set (V → CompeteLoopState p Msg) :=
          (fun cfg' ↦ (cfg, cfg')) ⁻¹' {pair | BadPair pair}
        let Supp := (P₁.runStateFrom G t₀ cfg (2 * T)).support
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun s₁ ↦ ?_
        by_cases hs₁ : s₁ ∈ Supp
        · by_cases hb : s₁ ∈ E
          · have hbi : s₁ ∈ E ∩ Supp := ⟨hb, hs₁⟩
            rw [Set.indicator_of_mem hb, Set.indicator_of_mem hbi]
          · have hnb : s₁ ∉ E ∩ Supp := fun h ↦ hb h.1
            rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hnb]
        · have hz : P₁.runStateFrom G t₀ cfg (2 * T) s₁ = 0 := by
            simpa [Supp, PMF.mem_support_iff] using hs₁
          simp [hz]
      have hstep1 :
          ((P₁.runStateFrom G t₀ cfg (2 * T)).toOuterMeasure
            ((fun cfg' ↦ (cfg, cfg')) ⁻¹' {pair | BadPair pair})).toReal ≤
          ((P₂.run G (fun v ↦ (schedB v, (cfg v).bestMsg)) T).toOuterMeasure
            {out | ¬ ICPOk infoB (p.TBg + 1) (fun v ↦ (cfg v).bestMsg) out}).toReal := by
        rw [hmeas_inter, ← hiso_out, PMF.toOuterMeasure_map_apply]
        exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ hsub)
      have hcard2 : 2 ≤ Fintype.card V := hcardV ▸ h.hn
      have hicp := icpProtocol_correct_whp (ℓ := p.TBg + 1) hconn hcard2 (by omega) hR_pos
        hcard_pow hR_cond (hcl.bg_part kbg) (hcl.bg_sched kbg) (fun v ↦ (cfg v).bestMsg)
      rw [hcardV] at hicp
      have hT_eq : T = icpRounds p.L p.R (p.TBg + 1) := CompeteParams.tBg_eq p
      rw [← hT_eq] at hicp
      exact hstep1.trans hicp)
  have hsupp_zero : ((P₁.runState G init t₀).toOuterMeasure
      (P₁.runState G init t₀).supportᶜ).toReal = 0 := by
    have h0 : (P₁.runState G init t₀).toOuterMeasure (P₁.runState G init t₀).supportᶜ = 0 := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_eq_zero_iff.mpr fun a ↦ ?_
      by_cases ha : a ∈ (P₁.runState G init t₀).support
      · simp [ha]
      · have hz : P₁.runState G init t₀ a = 0 := by simpa [PMF.mem_support_iff] using ha
        simp [hz]
    rw [h0, ENNReal.toReal_zero]
  linarith only [hbind, hsupp_zero]

/-- **Main Loop High-Probability Trace Theorem**: conditioned on any `ClusteringsGood` clustering
`cl`, any `rawSeq`, and any `DissemGood` precomputation `precomp`, the trace PMF of
`competeLoopProtocol` satisfies `AllICPOk` with failure probability at most `n ^ (-(c + 5))`. -/
theorem competeLoop_trace_correct_whp {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    {G : SimpleGraph V} (hconn : G.Connected) {n D α c sBound : ℕ}
    (h : LargeDiamRegime n D c sBound) (hcardV : Fintype.card V = n)
    (hKbg : 0 < (mkCompeteParams n D α c sBound).K_bg)
    {cl : V → PrecompClusterings (mkCompeteParams n D α c sBound)}
    (hcl : ClusteringsGood G (mkCompeteParams n D α c sBound) cl)
    {rawSeq : V → Fin (mkCompeteParams n D α c sBound).QSeq →
      scaleRange (mkCompeteParams n D α c sBound).D ×
        Fin (mkCompeteParams n D α c sBound).K_fine}
    {precomp : V → PrecompNodeInfo (mkCompeteParams n D α c sBound)}
    (hdis : DissemGood cl rawSeq precomp) (initMsg : V → Option Msg) :
    let p := mkCompeteParams n D α c sBound
    (((competeLoopProtocol p hKbg Msg).runTrace G (fun v ↦ (precomp v, initMsg v))
        p.TLoop).toOuterMeasure
      {tr | ¬ AllICPOk G p hKbg cl rawSeq initMsg (traceToMsgAt tr)}).toReal ≤
      (n : ℝ) ^ (-((c : ℝ) + 5)) := by
  classical
  intro p
  let μ := (competeLoopProtocol p hKbg Msg).runTrace G (fun v ↦ (precomp v, initMsg v)) p.TLoop
  have hn := h.hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hD1024 := largeDiam_D_ge_1024 h
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hD_le
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hpD_eq : p.D = D := mkCompeteParams_D n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_pos : 0 < p.R := by rw [mkCompeteParams_R]; positivity
  have htBg_pos : 0 < p.tBg := by
    rw [CompeteParams.tBg_eq, icpRounds_eq, icpPhaseRounds_eq, icpNumBlocks_eq]
    have : 0 < 2 * (p.R * p.L) := by have := Nat.mul_pos hR_pos (by omega : 0 < p.L); omega
    positivity
  -- Bound `p.THalf ≤ n ^ 2` (hence `p.QSeq ≤ n ^ 2` and `p.QBg ≤ n ^ 2`) and `icpNumBlocks ≤ n`:
  have hTHalf_le : (p.THalf : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    have hlam : (p.lamAlpha : ℝ) ≤ (p.L : ℝ) := by
      rw [mkCompeteParams_lamAlpha, hpL_eq]
      have h1 : Real.logb (D : ℝ) ((min α n : ℕ) : ℝ) ≤ (Nat.clog 2 n : ℝ) := by
        by_cases h0 : min α n = 0
        · simp [h0]
        · have hle_n : ((min α n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_right α n
          have hle_2 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by
            exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n
          have h2_le_D : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
          have hD_pow : (2 : ℝ) ^ (Nat.clog 2 n) ≤ (D : ℝ) ^ (Nat.clog 2 n) :=
            pow_le_pow_left₀ (by norm_num) h2_le_D _
          calc Real.logb (D : ℝ) ((min α n : ℕ) : ℝ)
              ≤ Real.logb (D : ℝ) ((D : ℝ) ^ (Nat.clog 2 n)) :=
                Real.logb_le_logb_of_le (by exact_mod_cast (by omega : 1 < D))
                  (by exact_mod_cast Nat.pos_of_ne_zero h0) (hle_n.trans (hle_2.trans hD_pow))
            _ = (Nat.clog 2 n : ℝ) := by
                rw [Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast (by omega : 1 < D)),
                  mul_one]
      have hceil : (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ)) : ℝ) ≤
          (Nat.clog 2 n : ℝ) := by
        exact_mod_cast Nat.ceil_le.mpr h1
      have hmax : (max 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ))) : ℕ) ≤
          Nat.clog 2 n + 2 := by
        have hnat : Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ)) ≤ Nat.clog 2 n := by
          exact_mod_cast hceil
        omega
      exact_mod_cast hmax
    have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
      simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
    have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
    have hD001 : (10 ^ 12 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
      have h2 : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith only [hu6000]
      have h4 : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by
        have : (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) ^ 2 * (uBase n c : ℝ) ^ 2 := by ring
        nlinarith only [this, h2]
      exact h4.trans hu4
    have hL_le_D01 : (p.L : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
      have hLu : (p.L : ℝ) ≤ (uBase n c : ℝ) := by
        rw [hpL_eq, uBase_eq]; push_cast
        nlinarith only [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n + 2), Nat.cast_nonneg (α := ℝ) c]
      exact hLu.trans ((le_self_pow₀ (by linarith only [hu6000]) (by omega)).trans hu4)
    have hC1_le : p.C1 + 1 ≤ (D : ℝ) ^ (0.02 : ℝ) := by
      rw [CompeteParams.C1_eq]
      have hmul : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.01 : ℝ) = (D : ℝ) ^ (0.02 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h108 : (10 ^ 8 : ℝ) * (p.lamAlpha : ℝ) + 1 ≤
          (10 ^ 12 : ℝ) * (p.L : ℝ) := by
        have hpL2 : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hL_ge2
        nlinarith only [hlam, hpL2]
      exact h108.trans ((mul_le_mul hD001 hL_le_D01 (by positivity) (by positivity)).trans
        (le_of_eq hmul))
    have hsB : (sBound : ℝ) ≤ (D : ℝ) ^ (0.92 : ℝ) := by
      have hs100 : (sBound : ℝ) ^ (100 : ℕ) ≤ (D : ℝ) ^ (92 : ℕ) := by exact_mod_cast h.hsBound
      have hrp := Real.rpow_le_rpow (by positivity) hs100 (by norm_num : (0 : ℝ) ≤ 1 / 100)
      rw [← Real.rpow_natCast (sBound : ℝ) 100, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_natCast (D : ℝ) 92, ← Real.rpow_mul (le_of_lt hDpos)] at hrp
      have h1 : ((100 : ℕ) : ℝ) * (1 / 100 : ℝ) = 1 := by norm_num
      have h2 : ((92 : ℕ) : ℝ) * (1 / 100 : ℝ) = (0.92 : ℝ) := by norm_num
      rwa [h1, Real.rpow_one, h2] at hrp
    have hΔ := (largeDiam_CBg_ΔPipe_ROuter_le (α := α) h).2.1
    have hTH_lt : (p.THalf : ℝ) <
        ((p.C1 + 1) * (D : ℝ) + (sBound : ℝ) * p.ΔPipe) / 2 + 3 := by
      rw [CompeteParams.THalf_eq, hpD_eq, mkCompeteParams_sBound]
      push_cast
      have hnn : 0 ≤ ((p.C1 + 1) * (D : ℝ) + (sBound : ℝ) * p.ΔPipe) / 2 := by
        have hC1n : 0 ≤ p.C1 := by rw [CompeteParams.C1_eq]; positivity
        have hΔn : 0 ≤ p.ΔPipe := by
          rw [CompeteParams.ΔPipe_eq, CompeteParams.TBase_eq, CompeteParams.CBg_eq,
            CompeteParams.C1_eq]
          positivity
        positivity
      linarith [Nat.ceil_lt_add_one hnn]
    have ht1 : (p.C1 + 1) * (D : ℝ) ≤ (D : ℝ) ^ (2 : ℕ) / 2 := by
      have hmul : (D : ℝ) ^ (0.02 : ℝ) * (D : ℝ) = (D : ℝ) ^ (1.02 : ℝ) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (D : ℝ)]
        rw [← Real.rpow_add hDpos]; norm_num
      have hle : (p.C1 + 1) * (D : ℝ) ≤ (D : ℝ) ^ (1.02 : ℝ) :=
        (mul_le_mul_of_nonneg_right hC1_le (by positivity)).trans (le_of_eq hmul)
      have hsq : (D : ℝ) ^ (1.02 : ℝ) * (D : ℝ) ^ (0.98 : ℝ) = (D : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_add hDpos, show (1.02 : ℝ) + 0.98 = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have h2 : (2 : ℝ) ≤ (D : ℝ) ^ (0.98 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (0.01 : ℝ) ≤ 0.98)
        linarith only [hD001, this]
      nlinarith only [hle, hsq, h2, Real.rpow_pos_of_pos hDpos (1.02 : ℝ)]
    have ht2 : (sBound : ℝ) * p.ΔPipe ≤ (D : ℝ) ^ (2 : ℕ) / 2 := by
      have hmul : (D : ℝ) ^ (0.92 : ℝ) * (2 * (D : ℝ) ^ (0.125 : ℝ)) =
          2 * (D : ℝ) ^ (1.045 : ℝ) := by
        have : (D : ℝ) ^ (0.92 : ℝ) * (D : ℝ) ^ (0.125 : ℝ) = (D : ℝ) ^ (1.045 : ℝ) := by
          rw [← Real.rpow_add hDpos]; norm_num
        linarith
      have hle : (sBound : ℝ) * p.ΔPipe ≤ 2 * (D : ℝ) ^ (1.045 : ℝ) :=
        (mul_le_mul hsB hΔ (by
          rw [CompeteParams.ΔPipe_eq, CompeteParams.TBase_eq, CompeteParams.CBg_eq,
            CompeteParams.C1_eq]; positivity) (by positivity)).trans (le_of_eq hmul)
      have hsq : (D : ℝ) ^ (1.045 : ℝ) * (D : ℝ) ^ (0.955 : ℝ) = (D : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_add hDpos, show (1.045 : ℝ) + 0.955 = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      have h4 : (4 : ℝ) ≤ (D : ℝ) ^ (0.955 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (0.01 : ℝ) ≤ 0.955)
        linarith only [hD001, this]
      nlinarith only [hle, hsq, h4, Real.rpow_pos_of_pos hDpos (1.045 : ℝ)]
    have hD2_ge : (100 : ℝ) ≤ (D : ℝ) ^ (2 : ℕ) := by
      have : (1024 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1024
      nlinarith only [this]
    have hDsq_n : (D : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hD_le_n 2
    linarith only [hTH_lt, ht1, ht2, hD2_ge, hDsq_n]
  have hQSeq_le : (p.QSeq : ℝ) ≤ 2 * (n : ℝ) ^ (2 : ℕ) := by
    rw [CompeteParams.QSeq_eq]
    have hdiv : p.THalf / 2 ^ p.jMin ≤ p.THalf := Nat.div_le_self _ _
    have h1 : (p.THalf / 2 ^ p.jMin + 2 : ℕ) ≤ p.THalf + 2 := by omega
    have h1R : ((p.THalf / 2 ^ p.jMin + 2 : ℕ) : ℝ) ≤ (p.THalf : ℝ) + 2 := by exact_mod_cast h1
    have hn2 : (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [this]
    linarith only [h1R, hTHalf_le, hn2]
  have hQBg_le : (p.QBg : ℝ) ≤ 2 * (n : ℝ) ^ (2 : ℕ) := by
    rw [CompeteParams.QBg_eq]
    have hdiv : p.THalf / p.tBg ≤ p.THalf := Nat.div_le_self _ _
    have h1 : (p.THalf / p.tBg + 2 : ℕ) ≤ p.THalf + 2 := by omega
    have h1R : ((p.THalf / p.tBg + 2 : ℕ) : ℝ) ≤ (p.THalf : ℝ) + 2 := by exact_mod_cast h1
    have hn2 : (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [this]
    linarith only [h1R, hTHalf_le, hn2]
  have hblk_le_n : ∀ ℓ ≤ p.LMax, (icpNumBlocks p.L p.R ℓ : ℝ) ≤ (n : ℝ) := by
    intro ℓ hℓ
    have h1 : icpNumBlocks p.L p.R ℓ ≤ icpRounds p.L p.R ℓ := by
      rw [icpRounds_eq, icpPhaseRounds_eq]
      have : 1 ≤ 2 * (p.R * p.L) := by have := Nat.mul_pos hR_pos (by omega : 0 < p.L); omega
      have hle := Nat.le_mul_of_pos_right (icpNumBlocks p.L p.R ℓ) (by omega : 0 < 2 * (p.R * p.L))
      omega
    have hub := icpRounds_le (L := p.L) (R := p.R) (ℓ := ℓ) (by omega) (by omega)
    have hcast : (icpNumBlocks p.L p.R ℓ : ℝ) ≤ 6 * (ℓ : ℝ) + (48 * p.R * p.L ^ 2 : ℝ) := by
      exact_mod_cast h1.trans hub
    have hLM := (largeDiam_LMax_le (α := α) h).2
    have h48 := largeDiam_48RL_le (α := α) h
    have hℓR : (ℓ : ℝ) ≤ (p.LMax : ℝ) := by exact_mod_cast hℓ
    have h01 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h7 : 7 * (D : ℝ) ^ (0.105 : ℝ) ≤ (D : ℝ) := by
      have hmul : (D : ℝ) ^ (0.105 : ℝ) * (D : ℝ) ^ (0.895 : ℝ) = (D : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h7' : (7 : ℝ) ≤ (D : ℝ) ^ (0.895 : ℝ) := by
        have h10 : (2 : ℝ) ^ (10 : ℕ) ≤ (D : ℝ) := by norm_num; exact_mod_cast hD1024
        have hp := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ 0.895)
        rw [← Real.rpow_natCast (2 : ℝ) 10, ← Real.rpow_mul (by norm_num)] at hp
        have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ ((10 : ℝ) * (0.895 : ℝ)) := by
          have h3 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          rw [h3]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        linarith only [hp, h8]
      nlinarith only [hmul, h7', Real.rpow_pos_of_pos hDpos (0.105 : ℝ)]
    linarith only [hcast, hLM, h48, hℓR, h01, h7, hD_le_n]
  -- Define indexed family of bad events over `FineKey ⊕ Fin p.QBg`:
  let FineKey := V × Fin p.QSeq × V
  let BadFine (key : FineKey) : Set (Fin (p.TLoop + 1) → V → CompeteLoopState p Msg) :=
    let w_c := key.1; let q := key.2.1; let w_f := key.2.2
    let jk := rawSeq w_c q
    let t₀ := 2 * mainStepStart p (rawSeq w_c) q.1
    let t₁ := t₀ + 2 * p.tFine jk.1.1
    {tr | (cl w_c).coarseSched.cluster.interiorLvl = some 0 ∧
      t₁ ≤ p.TLoop ∧
      ((cl w_f).fineSched jk.1 jk.2).cluster.interiorLvl = some 0 ∧
      (∃ v₀ iv₀, ((cl v₀).fineSched jk.1 jk.2).cluster.interiorLvl = some iv₀ ∧
        iv₀ ≤ p.ℓFine jk.1.1 ∧
        ((cl v₀).fineSched jk.1 jk.2).cluster.centerId =
          ((cl w_f).fineSched jk.1 jk.2).cluster.selfId ∧
        HasClusterGap G (precompMIS cl)
          (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v₀ p.RInner ∧
        (cl v₀).coarseSched.cluster.centerId = (cl w_c).coarseSched.cluster.selfId) ∧
      ¬ ClusterICPStepOk (fun v ↦ ((cl v).fineSched jk.1 jk.2).cluster)
        (p.ℓFine jk.1.1) w_f initMsg (traceToMsgAt tr t₀) (traceToMsgAt tr t₁)}
  let BadBg (qbg : Fin p.QBg) : Set (Fin (p.TLoop + 1) → V → CompeteLoopState p Msg) :=
    let t₀ := 2 * qbg.1 * p.tBg + 1
    let t₁ := t₀ + 2 * p.tBg
    let kbg : Fin p.K_bg := ⟨qbg.1 % p.K_bg, Nat.mod_lt _ hKbg⟩
    {tr | t₁ ≤ p.TLoop ∧
      ¬ ∀ w_b : V, ((cl w_b).bgSched kbg).cluster.interiorLvl = some 0 →
        ClusterICPStepOk (fun v ↦ ((cl v).bgSched kbg).cluster)
          (p.TBg + 1) w_b initMsg (traceToMsgAt tr t₀) (traceToMsgAt tr t₁)}
  let BadAll (idx : FineKey ⊕ Fin p.QBg) : Set (Fin (p.TLoop + 1) → V → CompeteLoopState p Msg) :=
    match idx with
    | Sum.inl key => BadFine key
    | Sum.inr qbg => BadBg qbg
  have hsub : {tr | ¬ AllICPOk G p hKbg cl rawSeq initMsg (traceToMsgAt tr)} ∩ μ.support ⊆
      ⋃ idx ∈ (Finset.univ : Finset (FineKey ⊕ Fin p.QBg)), BadAll idx := by
    intro tr ⟨hnot, htr_supp⟩
    by_contra hno
    simp only [Set.mem_iUnion, Finset.mem_univ, not_exists] at hno
    apply hnot
    have hsm := competeLoop_trace_sound_mono G p hKbg htBg_pos
      (fun v ↦ (precomp v, initMsg v)) p.TLoop htr_supp
    refine
      { init_eq := fun v ↦ by
          rw [traceToMsgAt_apply]
          have h0 : min 0 p.TLoop = 0 := min_eq_left (Nat.zero_le _)
          simp only [h0]; exact hsm.1 v
        mono := fun r₁ r₂ hr v ↦ by
          rw [traceToMsgAt_apply, traceToMsgAt_apply]
          exact hsm.2.1 (min r₁ p.TLoop) (min r₂ p.TLoop) (min_le_min_right _ hr)
            (min_le_right _ _) v
        sound := fun r v m hm ↦ by
          rw [traceToMsgAt_apply] at hm
          exact hsm.2.2 (min r p.TLoop) (min_le_right _ _) v m hm
        fine_ok := fun w_c hwc q ht₁ w_f hwf hv₀ ↦ by
          by_contra hbad
          exact hno (Sum.inl (w_c, q, w_f)) trivial ⟨hwc, ht₁, hwf, hv₀, hbad⟩
        bg_ok := fun qbg ht₁ w_b hwb ↦ by
          have hqbg_lt : qbg < p.QBg := by
            rw [CompeteParams.QBg_eq]
            have hlin : 2 * qbg * p.tBg + 1 + 2 * p.tBg = 2 * ((qbg + 1) * p.tBg) + 1 := by ring
            have h1 : (qbg + 1) * p.tBg ≤ p.THalf := by
              rw [CompeteParams.TLoop_eq] at ht₁; omega
            have h2 : qbg + 1 ≤ p.THalf / p.tBg := (Nat.le_div_iff_mul_le htBg_pos).mpr h1
            omega
          by_contra hbad
          exact hno (Sum.inr ⟨qbg, hqbg_lt⟩) trivial ⟨ht₁, fun hall ↦ hbad (hall w_b hwb)⟩ }
  -- Per-index failure probability `≤ 3 * n * n ^ (-cIn)`:
  have hidx_le : ∀ idx : FineKey ⊕ Fin p.QBg,
      (μ.toOuterMeasure (BadAll idx)).toReal ≤ 3 * (n : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) := by
    rintro (⟨w_c, q, w_f⟩ | qbg)
    · dsimp only [BadAll, BadFine]
      by_cases hcond : (cl w_c).coarseSched.cluster.interiorLvl = some 0 ∧
          2 * mainStepStart p (rawSeq w_c) q.1 + 2 * p.tFine (rawSeq w_c q).1.1 ≤ p.TLoop ∧
          ((cl w_f).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.interiorLvl = some 0 ∧
          (∃ v₀ iv₀,
            ((cl v₀).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.interiorLvl = some iv₀ ∧
            iv₀ ≤ p.ℓFine (rawSeq w_c q).1.1 ∧
            ((cl v₀).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.centerId =
              ((cl w_f).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.selfId ∧
            HasClusterGap G (precompMIS cl)
              (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v₀ p.RInner ∧
            (cl v₀).coarseSched.cluster.centerId = (cl w_c).coarseSched.cluster.selfId)
      · rcases hcond with ⟨hwc, ht₁, hwf, hv₀⟩
        have hsub_f : {tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg |
            (cl w_c).coarseSched.cluster.interiorLvl = some 0 ∧
            2 * mainStepStart p (rawSeq w_c) q.1 + 2 * p.tFine (rawSeq w_c q).1.1 ≤ p.TLoop ∧
            ((cl w_f).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.interiorLvl = some 0 ∧
            (∃ v₀ iv₀,
              ((cl v₀).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.interiorLvl = some iv₀ ∧
              iv₀ ≤ p.ℓFine (rawSeq w_c q).1.1 ∧
              ((cl v₀).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.centerId =
                ((cl w_f).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.selfId ∧
              HasClusterGap G (precompMIS cl)
                (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v₀ p.RInner ∧
              (cl v₀).coarseSched.cluster.centerId = (cl w_c).coarseSched.cluster.selfId) ∧
            ¬ ClusterICPStepOk
              (fun v ↦ ((cl v).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster)
              (p.ℓFine (rawSeq w_c q).1.1) w_f initMsg
              (traceToMsgAt tr (2 * mainStepStart p (rawSeq w_c) q.1))
              (traceToMsgAt tr (2 * mainStepStart p (rawSeq w_c) q.1 +
                2 * p.tFine (rawSeq w_c q).1.1))} ⊆
            {tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg | ¬ ClusterICPStepOk
              (fun v ↦ ((cl v).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster)
              (p.ℓFine (rawSeq w_c q).1.1) w_f initMsg
              (traceToMsgAt tr (2 * mainStepStart p (rawSeq w_c) q.1))
              (traceToMsgAt tr (2 * mainStepStart p (rawSeq w_c) q.1 +
                2 * p.tFine (rawSeq w_c q).1.1))} := fun _ hc ↦ hc.2.2.2.2
        have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
          (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hsub_f)
        have hf := fineStep_failure_le hconn h hcardV hKbg hcl hdis initMsg w_c hwc q ht₁ w_f
          hwf hv₀
        have hℓ_le : p.ℓFine (rawSeq w_c q).1.1 ≤ p.LMax := by
          have hj_le : (rawSeq w_c q).1.1 ≤ p.jMax := by
            rw [mkCompeteParams_jMax]
            have hmem : (rawSeq w_c q).1.1 ∈ scaleRange D := by
              let jv : ℕ := (rawSeq w_c q).1.1
              have h' : jv ∈ scaleRange p.D := (rawSeq w_c q).1.2
              rwa [hpD_eq] at h'
            exact (Nat.le_floor_iff (by
              have := largeDiam_logb2_D_ge_4000 h; linarith)).mpr (mem_scaleRange_iff.mp hmem).2.2
          rw [CompeteParams.LMax_eq]
          refine le_trans ?_ (le_max_left _ _)
          rw [CompeteParams.ℓFine_eq, CompeteParams.ℓFine_eq]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj_le)
        have hblk := hblk_le_n _ hℓ_le
        refine (hmono.trans hf).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith only [hblk]) (by positivity)
      · have hemp : {tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg |
            (cl w_c).coarseSched.cluster.interiorLvl = some 0 ∧
            2 * mainStepStart p (rawSeq w_c) q.1 + 2 * p.tFine (rawSeq w_c q).1.1 ≤ p.TLoop ∧
            ((cl w_f).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.interiorLvl = some 0 ∧
            (∃ v₀ iv₀,
              ((cl v₀).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.interiorLvl = some iv₀ ∧
              iv₀ ≤ p.ℓFine (rawSeq w_c q).1.1 ∧
              ((cl v₀).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.centerId =
                ((cl w_f).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster.selfId ∧
              HasClusterGap G (precompMIS cl)
                (fun w ↦ (cl w.1).coarseSched.cluster.shift.1) v₀ p.RInner ∧
              (cl v₀).coarseSched.cluster.centerId = (cl w_c).coarseSched.cluster.selfId) ∧
            ¬ ClusterICPStepOk
              (fun v ↦ ((cl v).fineSched (rawSeq w_c q).1 (rawSeq w_c q).2).cluster)
              (p.ℓFine (rawSeq w_c q).1.1) w_f initMsg
              (traceToMsgAt tr (2 * mainStepStart p (rawSeq w_c) q.1))
              (traceToMsgAt tr (2 * mainStepStart p (rawSeq w_c) q.1 +
                2 * p.tFine (rawSeq w_c q).1.1))} = ∅ := by
          ext tr; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ⟨h1, h2, h3, h4, _⟩; exact hcond ⟨h1, h2, h3, h4⟩
        rw [hemp]; simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity
    · dsimp only [BadAll, BadBg]
      by_cases ht₁ : 2 * qbg.1 * p.tBg + 1 + 2 * p.tBg ≤ p.TLoop
      · have hsub_b : {tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg |
            2 * qbg.1 * p.tBg + 1 + 2 * p.tBg ≤ p.TLoop ∧
            ¬ ∀ w_b : V, ((cl w_b).bgSched ⟨qbg.1 % p.K_bg,
              Nat.mod_lt _ hKbg⟩).cluster.interiorLvl =
              some 0 →
              ClusterICPStepOk
                (fun v ↦ ((cl v).bgSched ⟨qbg.1 % p.K_bg, Nat.mod_lt _ hKbg⟩).cluster)
                (p.TBg + 1) w_b initMsg
                (traceToMsgAt tr (2 * qbg.1 * p.tBg + 1))
                (traceToMsgAt tr (2 * qbg.1 * p.tBg + 1 + 2 * p.tBg))} ⊆
            {tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg | ¬ ∀ w_b : V,
              ((cl w_b).bgSched ⟨qbg.1 % p.K_bg, Nat.mod_lt _ hKbg⟩).cluster.interiorLvl = some 0 →
              ClusterICPStepOk
                (fun v ↦ ((cl v).bgSched ⟨qbg.1 % p.K_bg, Nat.mod_lt _ hKbg⟩).cluster)
                (p.TBg + 1) w_b initMsg
                (traceToMsgAt tr (2 * qbg.1 * p.tBg + 1))
                (traceToMsgAt tr (2 * qbg.1 * p.tBg + 1 + 2 * p.tBg))} := fun _ hc ↦ hc.2
        have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
          (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hsub_b)
        have hb := bgStep_failure_le hconn h hcardV hKbg hcl hdis initMsg qbg.1 ht₁
        have hblk := hblk_le_n (p.TBg + 1) (by rw [CompeteParams.LMax_eq]; exact le_max_right _ _)
        refine (hmono.trans hb).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith only [hblk]) (by positivity)
      · have hemp : {tr : Fin (p.TLoop + 1) → V → CompeteLoopState p Msg |
            2 * qbg.1 * p.tBg + 1 + 2 * p.tBg ≤ p.TLoop ∧
            ¬ ∀ w_b : V,
              ((cl w_b).bgSched ⟨qbg.1 % p.K_bg, Nat.mod_lt _ hKbg⟩).cluster.interiorLvl =
              some 0 →
              ClusterICPStepOk
                (fun v ↦ ((cl v).bgSched ⟨qbg.1 % p.K_bg, Nat.mod_lt _ hKbg⟩).cluster)
                (p.TBg + 1) w_b initMsg
                (traceToMsgAt tr (2 * qbg.1 * p.tBg + 1))
                (traceToMsgAt tr (2 * qbg.1 * p.tBg + 1 + 2 * p.tBg))} = ∅ := by
          ext tr; simp [ht₁]
        rw [hemp]; simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity
  -- Final union bound over all `|V|^2 * QSeq + QBg ≤ 4 * n^4` calls:
  have hmeas_inter :
      μ.toOuterMeasure {tr | ¬ AllICPOk G p hKbg cl rawSeq initMsg (traceToMsgAt tr)} =
      μ.toOuterMeasure ({tr | ¬ AllICPOk G p hKbg cl rawSeq initMsg (traceToMsgAt tr)} ∩
        μ.support) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun tr ↦ ?_
    by_cases ht : tr ∈ μ.support
    · by_cases hb : tr ∈ {tr | ¬ AllICPOk G p hKbg cl rawSeq initMsg (traceToMsgAt tr)} <;>
        simp [hb, ht]
    · have hz : μ tr = 0 := by simpa [PMF.mem_support_iff] using ht
      simp [Set.indicator_apply, hz]
  have hne_i : ∀ idx : FineKey ⊕ Fin p.QBg, μ.toOuterMeasure (BadAll idx) ≠ ⊤ := fun _ ↦
    Cslib.Probability.PMF.toOuterMeasure_ne_top μ _
  have hsum_ne : (∑ idx : FineKey ⊕ Fin p.QBg, μ.toOuterMeasure (BadAll idx)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun idx _ ↦ hne_i idx
  have hcard_tot : ((Fintype.card (FineKey ⊕ Fin p.QBg) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (4 : ℕ) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hcardV, Fintype.card_fin,
      Fintype.card_fin]
    push_cast
    have h1 : (n : ℝ) * ((p.QSeq : ℝ) * (n : ℝ)) ≤ 2 * (n : ℝ) ^ (4 : ℕ) := by
      have hmul := mul_le_mul_of_nonneg_left hQSeq_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ))
      linarith only [hmul, show (n : ℝ) * ((p.QSeq : ℝ) * (n : ℝ)) =
        (n : ℝ) ^ (2 : ℕ) * (p.QSeq : ℝ) by ring,
        show (n : ℝ) ^ (2 : ℕ) * (2 * (n : ℝ) ^ (2 : ℕ)) = 2 * (n : ℝ) ^ (4 : ℕ) by ring]
    have h2 : (p.QBg : ℝ) ≤ 2 * (n : ℝ) ^ (4 : ℕ) := by
      have hsq : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) :=
        pow_le_pow_right₀ hn1 (by omega)
      linarith only [hQBg_le, hsq]
    linarith only [h1, h2]
  calc (μ.toOuterMeasure {tr | ¬ AllICPOk G p hKbg cl rawSeq initMsg (traceToMsgAt tr)}).toReal
      = (μ.toOuterMeasure ({tr | ¬ AllICPOk G p hKbg cl rawSeq initMsg (traceToMsgAt tr)} ∩
          μ.support)).toReal := by rw [hmeas_inter]
    _ ≤ (μ.toOuterMeasure (⋃ idx ∈ (Finset.univ : Finset (FineKey ⊕ Fin p.QBg)),
          BadAll idx)).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top μ _)
          (MeasureTheory.OuterMeasure.mono _ hsub)
    _ ≤ (∑ idx : FineKey ⊕ Fin p.QBg, μ.toOuterMeasure (BadAll idx)).toReal :=
        ENNReal.toReal_mono hsum_ne (MeasureTheory.measure_biUnion_finset_le _ _)
    _ = ∑ idx : FineKey ⊕ Fin p.QBg, (μ.toOuterMeasure (BadAll idx)).toReal :=
        ENNReal.toReal_sum fun idx _ ↦ hne_i idx
    _ ≤ ∑ _idx : FineKey ⊕ Fin p.QBg, 3 * (n : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) :=
        Finset.sum_le_sum fun idx _ ↦ hidx_le idx
    _ = ((Fintype.card (FineKey ⊕ Fin p.QBg) : ℕ) : ℝ) *
          (3 * (n : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ))) := by simp [nsmul_eq_mul]
    _ ≤ (4 * (n : ℝ) ^ (4 : ℕ)) * (3 * (n : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_tot (by positivity)
    _ = 12 * (n : ℝ) ^ (5 : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    _ = 12 * (n : ℝ) ^ ((5 : ℝ) + -(p.cIn : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add hn_pos]
    _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 6)) := by
        have h12 : (12 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
          exact_mod_cast le_trans (by norm_num : 12 ≤ 1024) (le_trans hD1024 h.hD_le)
        have hexp : (n : ℝ) ^ ((5 : ℝ) + -(p.cIn : ℝ)) ≤ (n : ℝ) ^ (-((c : ℝ) + 6)) := by
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          rw [hpcIn_eq]; push_cast; linarith
        exact mul_le_mul h12 hexp (by positivity) (by positivity)
    _ = (n : ℝ) ^ (-((c : ℝ) + 5)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring

end LoopTraceCorrectness

end Papers.arxiv_2303_16832
