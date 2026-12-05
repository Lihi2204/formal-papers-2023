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

public import Papers.arxiv_2303_16832.RadioMISCore

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Independent Set in General-Graph Radio Networks (`ComputeMIS`)

This module completes the formalization of Section 4 (`sec:MIS`, `main.tex:442-650`) of Peter
Davies, *Uniting General-Graph and Geometric-Based Radio Networks via Independence Number
Parametrization* (`arXiv:2303.16832`), proving the main MIS theorem (`main.tex:643-645`):

* `RMISInv`, `rmisInv_init`, `maximal_isIndepSet_of_rmisInv`: structural MIS invariants between
  outer rounds of Algorithm `alg:RMIS`.
* `radioMIS_correct_whp`: Algorithm `alg:RMIS` (`radioMISProtocol`) outputs a maximal independent
  set (`Maximal G.IsIndepSet`) with failure probability at most `n ^ (-c)`.
* `exists_radioMIS_O_log_cube`: explicit `O(log^3 n)` time-step instantiation of
  `radioMIS_correct_whp` on any `n`-node graph (`n ≥ 2`).
-/

public section

namespace Papers.arxiv_2303_16832

open Finset MeasureTheory
open scoped ENNReal

section OneRoundAndMain

/-- Structural invariant of `alg:RMIS` between outer rounds: `inMIS` is an independent set,
MIS nodes and their neighbors are removed (`live = false`), and every removed node is dominated
by `inMIS`. -/
def RMISInv {V : Type*} (G : SimpleGraph V) (cfg : V → RMISNodeState) : Prop :=
  (∀ v, (cfg v).inMIS = true → (cfg v).live = false) ∧
  (∀ u v, G.Adj u v → (cfg u).inMIS = true → (cfg v).inMIS = false) ∧
  (∀ u v, G.Adj u v → (cfg u).inMIS = true → (cfg v).live = false) ∧
  (∀ v, (cfg v).live = false →
    (cfg v).inMIS = true ∨ ∃ u, G.Adj v u ∧ (cfg u).inMIS = true)

theorem rmisInv_init {V : Type*} (G : SimpleGraph V) :
    RMISInv G (fun _ ↦ rmisInitState) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

theorem maximal_isIndepSet_of_rmisInv {V : Type*} (G : SimpleGraph V)
    {cfg : V → RMISNodeState} (hinv : RMISInv G cfg) (hdead : ∀ v, (cfg v).live = false) :
    Maximal G.IsIndepSet {v : V | (cfg v).inMIS = true} := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv _ hadj
    have hfalse := hinv.2.1 u v hadj hu
    change (cfg v).inMIS = true at hv
    rw [hfalse] at hv; cases hv
  · intro S hSind hsub v hvS
    by_contra hv_not
    have hv_dead : (cfg v).live = false := hdead v
    rcases hinv.2.2.2 v hv_dead with hvin | ⟨u, hvu, huin⟩
    · exact hv_not hvin
    · exact hSind hvS (hsub huin) (G.ne_of_adj hvu) hvu

/-- Augmented Markov state for analyzing `alg:RMIS`: current node configuration `cur`, cumulative
good-communication flag `ok`, and chronological trace `hist` of pre- and post-removal pairs. -/
private structure RMISAugState (V : Type*) where
  cur : V → RMISNodeState
  ok : Bool
  hist : List ((V → RMISNodeState) × (V → RMISNodeState))

/-- One augmented outer round of `alg:RMIS`, tracking exact communication success and the
pre- and post-removal trace while matching `rmisOneRoundProtocol` marginally on `.cur`. -/
private noncomputable def rmisAugStep {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L R_dec T_eed : ℕ) (st : RMISAugState V) : PMF (RMISAugState V) := by
  classical
  exact
    (Cslib.Probability.PMF.pi fun u ↦
      if (st.cur u).live then bernoulliReal (rmisDesire (st.cur u)) else PMF.pure false).bind
      fun m ↦
        ((decayProtocol Unit L).run G (fun u ↦ if m u then some () else none)
          (R_dec * L)).bind fun h_join ↦
          let cfg_j := applyJoin st.cur m h_join
          let ok_join : Bool := decide (∀ v : V, (∃ u, G.Adj v u ∧ m u = true) → (h_join v).isSome)
          ((decayProtocol Unit L).run G (fun u ↦ if (cfg_j u).2 then some () else none)
            (R_dec * L)).bind fun h_rem ↦
            let cfg_post := applyRemove cfg_j h_rem
            let ok_rem : Bool :=
              decide (∀ v : V, (∃ u, G.Adj v u ∧ (cfg_j u).2 = true) → (h_rem v).isSome)
            ((eedProtocol T_eed).run G (fun u ↦ rmisOptDesire (cfg_post u))
              (L * T_eed)).map fun res ↦
              let ok_eed : Bool := decide (EEDSpec G (fun u ↦ rmisOptDesire (cfg_post u)) res)
              ⟨applyUpdate cfg_post res, st.ok && ok_join && ok_rem && ok_eed,
                st.hist ++ [(st.cur, cfg_post)]⟩

private theorem rmisAugStep_map_cur {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L R_dec T_eed : ℕ) (st : RMISAugState V) :
    (rmisAugStep G L R_dec T_eed st).map RMISAugState.cur =
      (rmisOneRoundProtocol L R_dec T_eed).run G st.cur (rmisRoundLen L R_dec T_eed) := by
  classical
  rw [rmisOneRound_run_eq G L R_dec T_eed st.cur]
  unfold rmisAugStep
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

private theorem iterBind_rmisAugStep_map_cur {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L R_dec T_eed : ℕ)
    (K : ℕ) (st0 : RMISAugState V) :
    (iterBind (rmisAugStep G L R_dec T_eed) K st0).map RMISAugState.cur =
      (radioIterate (rmisOneRoundProtocol L R_dec T_eed) (rmisRoundLen L R_dec T_eed)).run
        G st0.cur (K * rmisRoundLen L R_dec T_eed) := by
  rw [radioIterate_run_eq_iterBind _ _ (rmisRoundLen_pos L R_dec T_eed)]
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [iterBind_succ, PMF.map_bind]
    rw [← ih, PMF.bind_map]
    congr 1; funext st
    exact rmisAugStep_map_cur G L R_dec T_eed st

/-- Soundness invariant maintained on the entire support of `iterBind rmisAugStep K`. -/
private def AugSupportInv {V : Type*} [Fintype V] (G : SimpleGraph V) (K : ℕ)
    (st : RMISAugState V) : Prop :=
  ∃ hlen : st.hist.length = K,
  (st.ok = true →
    RMISInv G st.cur ∧
    (K = 0 → ∀ v, (st.cur v).level = 0) ∧
    (∀ h0 : 0 < K, ∀ v, ((st.hist[0]'(by omega)).2 v).level = 0) ∧
    (∀ i (hi : i + 1 < K),
      RMISPostStep G (st.hist[i]'(by omega)).2 (st.hist[i + 1]'(by omega)).2 ∧
      (∀ v, (IsStrongGoldenType1 G (st.hist[i]'(by omega)).2 v ∨
             IsGoldenType2 G (st.hist[i]'(by omega)).2 v) →
        IsNextRoundGolden G (st.hist[i + 1]'(by omega)).1 v)) ∧
    (∀ i (hi : i < K), ∀ v, (st.cur v).live = true → ((st.hist[i]'(by omega)).2 v).live = true) ∧
    (∀ hK : 0 < K, ∀ v, (st.cur v).live = ((st.hist[K - 1]'(by omega)).2 v).live ∧
      (((st.hist[K - 1]'(by omega)).2 v).live = true →
        ((st.cur v).level = ((st.hist[K - 1]'(by omega)).2 v).level + 1 ∨
         (st.cur v).level = ((st.hist[K - 1]'(by omega)).2 v).level - 1) ∧
        (1 ≤ rmisEffDeg G (st.hist[K - 1]'(by omega)).2 v →
          (st.cur v).level = ((st.hist[K - 1]'(by omega)).2 v).level + 1) ∧
        (rmisEffDeg G (st.hist[K - 1]'(by omega)).2 v ≤ 1 / 100 →
          (st.cur v).level = ((st.hist[K - 1]'(by omega)).2 v).level - 1))))

private theorem applyUpdate_step {V : Type*} [Fintype V] (G : SimpleGraph V)
    (cfg_post : V → RMISNodeState) (res : V → EEDResult)
    (heed : EEDSpec G (fun u ↦ rmisOptDesire (cfg_post u)) res) (v : V)
    (hlv : (cfg_post v).live = true) :
    ((applyUpdate cfg_post res v).level = (cfg_post v).level + 1 ∨
     (applyUpdate cfg_post res v).level = (cfg_post v).level - 1) ∧
    (1 ≤ rmisEffDeg G cfg_post v →
      (applyUpdate cfg_post res v).level = (cfg_post v).level + 1) ∧
    (rmisEffDeg G cfg_post v ≤ 1 / 100 →
      (applyUpdate cfg_post res v).level = (cfg_post v).level - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hr : res v with
    | high => exact Or.inl (applyUpdate_level_of_high cfg_post res hlv hr)
    | low => exact Or.inr (applyUpdate_level_of_low cfg_post res hlv hr)
  · intro hhi
    rw [rmisEffDeg_eq_effectiveDegree] at hhi
    exact applyUpdate_level_of_high cfg_post res hlv (heed.high hhi)
  · intro hlo
    rw [rmisEffDeg_eq_effectiveDegree] at hlo
    exact applyUpdate_level_of_low cfg_post res hlv (heed.low hlo)

/-- `RMISInv` is preserved across one good outer round on the support of `rmisAugStep`. -/
private theorem rmisInv_preserved {V : Type*} (G : SimpleGraph V)
    {cfg : V → RMISNodeState} (hinv : RMISInv G cfg)
    {m : V → Bool}
    {h_join h_rem : V → Option Unit}
    (hok_j : ∀ v, (∃ u, G.Adj v u ∧ m u = true) → (h_join v).isSome)
    (hok_r : ∀ v, (∃ u, G.Adj v u ∧ (applyJoin cfg m h_join u).2 = true) → (h_rem v).isSome)
    (hsupp_r : ∀ v, (h_rem v).isSome → ∃ u, G.Adj v u ∧ (applyJoin cfg m h_join u).2 = true)
    (res : V → EEDResult) :
    RMISInv G (applyUpdate (applyRemove (applyJoin cfg m h_join) h_rem) res) := by
  let cfg_j := applyJoin cfg m h_join
  let cfg_p := applyRemove cfg_j h_rem
  have hjoin_indep : ∀ u v, G.Adj u v → (cfg_j u).2 = true → (cfg_j v).2 = false := by
    intro u v huv hu
    have hmu : m u = true := by
      simp only [cfg_j, applyJoin_snd, Bool.and_eq_true] at hu; exact hu.1.2
    have hhv : (h_join v).isSome := hok_j v ⟨u, huv.symm, hmu⟩
    simp only [cfg_j, applyJoin_snd]
    cases h : h_join v with
    | none => simp [h] at hhv
    | some _ => simp
  have hjoin_no_old : ∀ u v, G.Adj u v → (cfg u).inMIS = true → (cfg_j v).2 = false := by
    intro u v huv hu
    have hlv : (cfg v).live = false := hinv.2.2.1 u v huv hu
    simp [cfg_j, hlv]
  have hinv_p : RMISInv G cfg_p := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      simp only [cfg_p, applyRemove_inMIS, applyRemove_live] at hv ⊢
      simp [hv]
    · intro u v huv hu
      simp only [cfg_p, applyRemove_inMIS, cfg_j, applyJoin_fst, Bool.or_eq_true] at hu
      simp only [cfg_p, applyRemove_inMIS, cfg_j, applyJoin_fst, Bool.or_eq_false_iff]
      rcases hu with hu_old | hu_new
      · exact ⟨hinv.2.1 u v huv hu_old, hjoin_no_old u v huv hu_old⟩
      · have hv_old : (cfg v).inMIS = false := by
          by_contra hv1
          have hvt : (cfg v).inMIS = true := by cases h : (cfg v).inMIS <;> simp_all
          have hfu := hjoin_no_old v u huv.symm hvt
          rw [hfu] at hu_new; cases hu_new
        exact ⟨hv_old, hjoin_indep u v huv hu_new⟩
    · intro u v huv hu
      simp only [cfg_p, applyRemove_inMIS, cfg_j, applyJoin_fst, Bool.or_eq_true] at hu
      simp only [cfg_p, applyRemove_live, Bool.and_eq_false_iff, Bool.not_eq_false']
      rcases hu with hu_old | hu_new
      · have hlv : (cfg v).live = false := hinv.2.2.1 u v huv hu_old
        left; simp [cfg_j, hlv]
      · right
        exact Bool.or_eq_true_iff.mpr (Or.inr (hok_r v ⟨u, huv.symm, hu_new⟩))
    · intro v hv
      simp only [cfg_p, applyRemove_live, Bool.and_eq_false_iff, Bool.not_eq_false',
        Bool.or_eq_true] at hv
      rcases hv with hlv_j | (hvin | hhr)
      · simp only [cfg_j, applyJoin_fst, Bool.and_eq_false_iff, Bool.not_eq_false'] at hlv_j
        rcases hlv_j with hlv0 | hv_joins
        · rcases hinv.2.2.2 v hlv0 with hvin0 | ⟨u, hvu, huin0⟩
          · exact Or.inl (by simp [cfg_p, cfg_j, hvin0])
          · exact Or.inr ⟨u, hvu, by simp [cfg_p, cfg_j, huin0]⟩
        · exact Or.inl (by
            simp only [cfg_p, applyRemove_inMIS, cfg_j, applyJoin_fst, Bool.or_eq_true]
            exact Or.inr hv_joins)
      · exact Or.inl (by simpa [cfg_p] using hvin)
      · rcases hsupp_r v hhr with ⟨u, hvu, huj⟩
        exact Or.inr ⟨u, hvu, by
          simp only [cfg_p, applyRemove_inMIS, cfg_j, applyJoin_fst, Bool.or_eq_true]
          exact Or.inr huj⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    rw [applyUpdate_live]
    rw [applyUpdate_inMIS] at hv
    exact hinv_p.1 v hv
  · intro u v huv hu
    rw [applyUpdate_inMIS] at hu ⊢
    exact hinv_p.2.1 u v huv hu
  · intro u v huv hu
    rw [applyUpdate_live]
    rw [applyUpdate_inMIS] at hu
    exact hinv_p.2.2.1 u v huv hu
  · intro v hv
    rw [applyUpdate_live] at hv
    rcases hinv_p.2.2.2 v hv with h1 | ⟨u, hvu, hu⟩
    · exact Or.inl (by rw [applyUpdate_inMIS]; exact h1)
    · exact Or.inr ⟨u, hvu, by rw [applyUpdate_inMIS]; exact hu⟩

/-- Inductive preservation of `AugSupportInv` on the support of `iterBind (rmisAugStep ...) K`. -/
private theorem iterBind_rmisAugStep_support_inv {V : Type*} [Fintype V]
    (G : SimpleGraph V) (L R_dec T_eed : ℕ) (K : ℕ) :
    ∀ st ∈ (iterBind (rmisAugStep G L R_dec T_eed) K
      ⟨fun _ ↦ rmisInitState, true, []⟩).support,
      AugSupportInv G K st := by
  classical
  induction K with
  | zero =>
    intro st hst
    simp only [iterBind_zero, PMF.support_pure, Set.mem_singleton_iff] at hst
    subst hst
    refine ⟨rfl, fun _ ↦ ⟨rmisInv_init G, fun _ _ ↦ rmisInitState_level, ?_, ?_, ?_, ?_⟩⟩
    · intro h0; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro h0; omega
  | succ K ih =>
    intro st' hst'
    simp only [iterBind_succ, PMF.mem_support_bind_iff] at hst'
    rcases hst' with ⟨st, hst, hstep'⟩
    rcases ih st hst with ⟨hlen0, hinv0⟩
    unfold rmisAugStep at hstep'
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hstep'
    rcases hstep' with ⟨m, _, h_join, _, h_rem, hr_supp, res, _, rfl⟩
    let cfg_j := applyJoin st.cur m h_join
    let cfg_p := applyRemove cfg_j h_rem
    have hlen : (st.hist ++ [(st.cur, cfg_p)]).length = K + 1 := by
      simp [hlen0]
    refine ⟨hlen, fun hok' ↦ ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    rcases hok' with ⟨⟨⟨hok, hok_j⟩, hok_r⟩, hok_eed⟩
    rcases hinv0 hok with ⟨hrmis, hK0, h0lev, hpost_ih, hcur_live, hlast⟩
    have hsupp_r : ∀ v, (h_rem v).isSome → ∃ u, G.Adj v u ∧ (cfg_j u).2 = true := by
      intro v hv
      rcases Option.isSome_iff_exists.mp hv with ⟨u0, hu0⟩
      rcases decayProtocol_run_heard_mem_neighbors G L _ _ hr_supp hu0 with ⟨u, hvu, hu_act⟩
      refine ⟨u, hvu, ?_⟩
      by_contra hf
      change (if (cfg_j u).2 = true then some () else none) = some u0 at hu_act
      simp [hf] at hu_act
    have hrmis' := rmisInv_preserved G hrmis hok_j hok_r hsupp_r res
    have hget_old : ∀ i (hi : i < K),
        (st.hist ++ [(st.cur, cfg_p)])[i]'(by omega) = st.hist[i]'(by omega) := fun i hi ↦
      List.getElem_append_left (by omega)
    have hget_new : (st.hist ++ [(st.cur, cfg_p)])[K]'(by omega) = (st.cur, cfg_p) := by
      rw [List.getElem_append_right (by omega)]
      simp [hlen0]
    have hcp_live : ∀ v, (cfg_p v).live = true → (st.cur v).live = true := by
      intro v hv
      simp only [cfg_p, applyRemove_live, cfg_j, applyJoin_fst, Bool.and_eq_true] at hv
      exact hv.1.1
    have hcp_lev : ∀ v, (cfg_p v).level = (st.cur v).level := fun v ↦ by
      simp [cfg_p, cfg_j]
    refine ⟨hrmis', fun h ↦ by omega, ?_, ?_, ?_, ?_⟩
    · intro _ v
      by_cases hK : K = 0
      · subst hK; rw [hget_new]; exact (hcp_lev v).trans (hK0 rfl v)
      · have hpos : 0 < K := Nat.pos_of_ne_zero hK
        rw [hget_old 0 hpos]; exact h0lev hpos v
    · intro i hi
      by_cases hiK : i + 1 < K
      · rw [hget_old i (by omega), hget_old (i + 1) hiK]
        exact hpost_ih i hiK
      · have heq : i = K - 1 := by omega
        have hKpos : 0 < K := by omega
        have hi1 : i + 1 = K := by omega
        rw [hget_old i (by omega), show (st.hist ++ [(st.cur, cfg_p)])[i + 1]'(by omega) =
          (st.cur, cfg_p) by simp only [hi1]; exact hget_new]
        subst heq
        constructor
        · refine rmisPostStep_mk (fun u hu ↦ (hlast hKpos u).1 ▸ hcp_live u hu) (fun u hu ↦ ?_)
          rw [hcp_lev u]
          exact (hlast hKpos u).2 hu
        · intro v hv
          exact isNextRoundGolden_of_postGolden G (fun u ↦ (hlast hKpos u).1)
            (fun u hu ↦ (hlast hKpos u).2 hu) hv
    · intro i hi v hv
      rw [applyUpdate_live] at hv
      by_cases hiK : i < K
      · rw [hget_old i hiK]; exact hcur_live i hiK v (hcp_live v hv)
      · have heq : i = K := by omega
        subst heq; rw [hget_new]; exact hv
    · intro _ v
      have hidx : (st.hist ++ [(st.cur, cfg_p)])[K + 1 - 1]'(by omega) = (st.cur, cfg_p) := by
        simpa only [Nat.add_sub_cancel] using hget_new
      rw [hidx]
      exact ⟨applyUpdate_live cfg_p res v, fun hl ↦ applyUpdate_step G cfg_p res hok_eed v hl⟩

/-- Per-round communication failure probability bound for `rmisAugStep`. -/
private theorem rmisAugStep_fail_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (c_sub L R_dec T_eed : ℕ)
    (hL1 : 1 ≤ L) (hL_le : L ≤ Fintype.card V) (hcard : Fintype.card V ≤ 2 ^ L)
    (hR : 16 * ((c_sub : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R_dec : ℝ))
    (hT_pos : 0 < T_eed)
    (hT : 69696 * ((c_sub : ℝ) + 2) * Real.log (Fintype.card V) ≤ (T_eed : ℝ))
    (st : RMISAugState V) (hok : st.ok = true) :
    ((rmisAugStep G L R_dec T_eed st).toOuterMeasure {st' | st'.ok ≠ true}).toReal ≤
      3 * (Fintype.card V : ℝ) ^ (-(c_sub : ℝ)) := by
  classical
  let ε : ℝ := (Fintype.card V : ℝ) ^ (-(c_sub : ℝ))
  have hε0 : 0 ≤ ε := by positivity
  let failSet : Set (RMISAugState V) := {st' | st'.ok ≠ true}
  unfold rmisAugStep
  have hstage1 : ∀ m : V → Bool,
      ((((decayProtocol Unit L).run G (fun u ↦ if m u then some () else none)
          (R_dec * L)).bind fun h_join ↦
          let cfg_j := applyJoin st.cur m h_join
          let ok_join : Bool :=
            decide (∀ v : V, (∃ u, G.Adj v u ∧ m u = true) → (h_join v).isSome)
          ((decayProtocol Unit L).run G (fun u ↦ if (cfg_j u).2 then some () else none)
            (R_dec * L)).bind fun h_rem ↦
            let cfg_post := applyRemove cfg_j h_rem
            let ok_rem : Bool :=
              decide (∀ v : V, (∃ u, G.Adj v u ∧ (cfg_j u).2 = true) → (h_rem v).isSome)
            ((eedProtocol T_eed).run G (fun u ↦ rmisOptDesire (cfg_post u))
              (L * T_eed)).map fun res ↦
              let ok_eed : Bool := decide (EEDSpec G (fun u ↦ rmisOptDesire (cfg_post u)) res)
              RMISAugState.mk (applyUpdate cfg_post res) (st.ok && ok_join && ok_rem && ok_eed)
                (st.hist ++ [(st.cur, cfg_post)])).toOuterMeasure failSet).toReal ≤ 3 * ε := by
    intro m
    let preA : Set (V → Option Unit) :=
      {h | ∀ v : V, (∃ u, G.Adj v u ∧ m u = true) → (h v).isSome}
    have hA_fail :
        (((decayProtocol Unit L).run G (fun u ↦ if m u then some () else none)
            (R_dec * L)).toOuterMeasure preAᶜ).toReal ≤ ε := by
      have hdec := decayProtocol_informs_neighbors_whp G hn c_sub L R_dec hL1 hcard hR
        (fun u ↦ if m u then some () else none)
      refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ ?_)).trans hdec
      intro h hh
      simp only [Set.mem_compl_iff, preA, Set.mem_ofPred_eq, not_forall] at hh
      rcases hh with ⟨v, ⟨u, hvu, hmu⟩, hnone⟩
      exact ⟨v, ⟨u, hvu, by simp [hmu]⟩,
        Option.isNone_iff_eq_none.mpr (Option.not_isSome_iff_eq_none.mp hnone)⟩
    have hA_cont : ∀ h_join ∈ ((decayProtocol Unit L).run G
        (fun u ↦ if m u then some () else none) (R_dec * L)).support,
        h_join ∈ preA →
        (((((decayProtocol Unit L).run G
            (fun u ↦ if (applyJoin st.cur m h_join u).2 then some () else none)
            (R_dec * L)).bind fun h_rem ↦
            let cfg_post := applyRemove (applyJoin st.cur m h_join) h_rem
            let ok_rem : Bool :=
              decide (∀ v : V, (∃ u, G.Adj v u ∧ (applyJoin st.cur m h_join u).2 = true) →
                (h_rem v).isSome)
            ((eedProtocol T_eed).run G (fun u ↦ rmisOptDesire (cfg_post u))
              (L * T_eed)).map fun res ↦
              let ok_eed : Bool := decide (EEDSpec G (fun u ↦ rmisOptDesire (cfg_post u)) res)
              RMISAugState.mk (applyUpdate cfg_post res)
                (st.ok && decide (∀ v : V, (∃ u, G.Adj v u ∧ m u = true) → (h_join v).isSome) &&
                  ok_rem && ok_eed)
                (st.hist ++ [(st.cur, cfg_post)])).toOuterMeasure failSet).toReal) ≤ 2 * ε := by
      intro h_join _ hj_ok
      let cfg_j := applyJoin st.cur m h_join
      let preB : Set (V → Option Unit) :=
        {h | ∀ v : V, (∃ u, G.Adj v u ∧ (cfg_j u).2 = true) → (h v).isSome}
      have hB_fail :
          (((decayProtocol Unit L).run G (fun u ↦ if (cfg_j u).2 then some () else none)
              (R_dec * L)).toOuterMeasure preBᶜ).toReal ≤ ε := by
        have hdec := decayProtocol_informs_neighbors_whp G hn c_sub L R_dec hL1 hcard hR
          (fun u ↦ if (cfg_j u).2 then some () else none)
        refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ ?_)).trans hdec
        intro h hh
        simp only [Set.mem_compl_iff, preB, Set.mem_ofPred_eq, not_forall] at hh
        rcases hh with ⟨v, ⟨u, hvu, huj⟩, hnone⟩
        exact ⟨v, ⟨u, hvu, by simp [huj]⟩,
          Option.isNone_iff_eq_none.mpr (Option.not_isSome_iff_eq_none.mp hnone)⟩
      have hB_cont : ∀ h_rem ∈ ((decayProtocol Unit L).run G
          (fun u ↦ if (cfg_j u).2 then some () else none) (R_dec * L)).support,
          h_rem ∈ preB →
          ((((eedProtocol T_eed).run G (fun u ↦ rmisOptDesire (applyRemove cfg_j h_rem u))
              (L * T_eed)).map fun res ↦
              let cfg_post := applyRemove cfg_j h_rem
              let ok_eed : Bool := decide (EEDSpec G (fun u ↦ rmisOptDesire (cfg_post u)) res)
              RMISAugState.mk (applyUpdate cfg_post res)
                (st.ok && decide (∀ v : V, (∃ u, G.Adj v u ∧ m u = true) → (h_join v).isSome) &&
                  decide (∀ v : V, (∃ u, G.Adj v u ∧ (cfg_j u).2 = true) → (h_rem v).isSome) &&
                  ok_eed)
                (st.hist ++ [(st.cur, cfg_post)])).toOuterMeasure failSet).toReal ≤ ε := by
        intro h_rem _ hr_ok
        let cfg_post := applyRemove cfg_j h_rem
        rw [PMF.toOuterMeasure_map_apply]
        have heed := eedProtocol_all_nodes_whp G hn c_sub (fun u ↦ rmisOptDesire (cfg_post u))
          (fun u _ h ↦ rmisOptDesire_nonneg (cfg_post u) h)
          (fun u _ h ↦ rmisOptDesire_le_half (cfg_post u) h)
          L T_eed hT_pos hcard hL_le hT
        refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ ?_)).trans heed
        intro res hres
        have hj' : decide (∀ v : V, (∃ u, G.Adj v u ∧ m u = true) → (h_join v).isSome) = true :=
          decide_eq_true hj_ok
        have hr' : decide (∀ v : V, (∃ u, G.Adj v u ∧ (cfg_j u).2 = true) →
            (h_rem v).isSome) = true := decide_eq_true hr_ok
        simp only [Set.mem_preimage, failSet, Set.mem_ofPred_eq, hok, hj', hr',
          Bool.true_and, ne_eq, decide_eq_true_eq] at hres
        exact hres
      have h2 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        ((decayProtocol Unit L).run G (fun u ↦ if (cfg_j u).2 then some () else none) (R_dec * L))
        _ preB failSet hε0 hB_cont
      linarith
    have h1 := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      ((decayProtocol Unit L).run G (fun u ↦ if m u then some () else none) (R_dec * L))
      _ preA failSet (by linarith) hA_cont
    linarith
  have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_le
    (Cslib.Probability.PMF.pi fun u ↦
      if (st.cur u).live then bernoulliReal (rmisDesire (st.cur u)) else PMF.pure false)
    _ failSet (error := ENNReal.ofReal (3 * ε))
    (fun m ↦ (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (by linarith)).mpr (hstage1 m))
  exact (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (by linarith)).mp hbind

/-- Per-vertex supermartingale bound on `iterBind rmisAugStep`: after `K` rounds, the probability
that `ok = true` and `v` is still live is at most `(64015 / 64016) ^ M` whenever
`K ≥ 7 * M + 4 * B + 2` and `75 * n ≤ 2 ^ B`. -/
private theorem rmisAug_vertex_survive_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 1 ≤ Fintype.card V) (L R_dec T_eed K B M : ℕ)
    (hB : 75 * Fintype.card V ≤ 2 ^ B) (hK : 7 * M + 4 * B + 2 ≤ K) (v : V) :
    ((iterBind (rmisAugStep G L R_dec T_eed) K
        ⟨fun _ ↦ rmisInitState, true, []⟩).toOuterMeasure
      {st | st.ok = true ∧ (st.cur v).live = true}).toReal ≤
      (64015 / 64016 : ℝ) ^ M := by
  classical
  let α : ℝ≥0∞ := ENNReal.ofReal (64016 / 64015 : ℝ)
  let gcnt (hist : List ((V → RMISNodeState) × (V → RMISNodeState))) : ℕ :=
    (hist.filter (fun p ↦ decide (IsNextRoundGolden G p.1 v))).length
  let Φ (st : RMISAugState V) : ℝ≥0∞ :=
    if st.ok = true ∧ (st.cur v).live = true then α ^ (gcnt st.hist) else 0
  have hmart : ∀ st : RMISAugState V,
      ∑' st', rmisAugStep G L R_dec T_eed st st' * Φ st' ≤ Φ st := by
    intro st
    by_cases hpre : st.ok = true ∧ (st.cur v).live = true
    · have hΦst : Φ st = α ^ (gcnt st.hist) := by simp [Φ, hpre]
      have hg_app : ∀ cfg_p : V → RMISNodeState,
          gcnt (st.hist ++ [(st.cur, cfg_p)]) =
            gcnt st.hist + if IsNextRoundGolden G st.cur v then 1 else 0 := by
        intro cfg_p
        dsimp [gcnt]
        rw [List.filter_append, List.length_append]
        by_cases hg : IsNextRoundGolden G st.cur v <;> simp [hg]
      by_cases hg : IsNextRoundGolden G st.cur v
      · have hprob_surv :
            (rmisAugStep G L R_dec T_eed st).toOuterMeasure
              {st' | st'.ok = true ∧ (st'.cur v).live = true} ≤
            ENNReal.ofReal (64015 / 64016 : ℝ) := by
          let P_m := Cslib.Probability.PMF.pi fun u ↦
            if (st.cur u).live then bernoulliReal (rmisDesire (st.cur u)) else PMF.pure false
          have hmark_ge := nextRoundGolden_removal_prob_ge G st.cur v hg
          have hcompl : (P_m.toOuterMeasure {m | ¬ MarkRemoves G v m}).toReal ≤ 64015 / 64016 := by
            have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P_m
              {m | MarkRemoves G v m}
            have hceq : ({m : V → Bool | MarkRemoves G v m})ᶜ = {m | ¬ MarkRemoves G v m} := rfl
            rw [hceq] at hadd
            linarith
          have hcompl_enn : P_m.toOuterMeasure {m | ¬ MarkRemoves G v m} ≤
              ENNReal.ofReal (64015 / 64016 : ℝ) :=
            (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              (by norm_num)).mpr hcompl
          have hkill : ∀ m ∈ P_m.support, MarkRemoves G v m →
              ((((decayProtocol Unit L).run G (fun u ↦ if m u then some () else none)
                  (R_dec * L)).bind fun h_join ↦
                  let cfg_j := applyJoin st.cur m h_join
                  let ok_join : Bool :=
                    decide (∀ w : V, (∃ u, G.Adj w u ∧ m u = true) → (h_join w).isSome)
                  ((decayProtocol Unit L).run G (fun u ↦ if (cfg_j u).2 then some () else none)
                    (R_dec * L)).bind fun h_rem ↦
                    let cfg_post := applyRemove cfg_j h_rem
                    let ok_rem : Bool :=
                      decide (∀ w : V, (∃ u, G.Adj w u ∧ (cfg_j u).2 = true) → (h_rem w).isSome)
                    ((eedProtocol T_eed).run G (fun u ↦ rmisOptDesire (cfg_post u))
                      (L * T_eed)).map fun res ↦
                      let ok_eed : Bool :=
                        decide (EEDSpec G (fun u ↦ rmisOptDesire (cfg_post u)) res)
                      RMISAugState.mk (applyUpdate cfg_post res)
                        (st.ok && ok_join && ok_rem && ok_eed)
                        (st.hist ++ [(st.cur, cfg_post)])).toOuterMeasure
                {st' | st'.ok = true ∧ (st'.cur v).live = true}) = 0 := by
            intro m hm_supp hm
            rw [PMF.toOuterMeasure_apply]
            refine tsum_eq_zero_iff.mpr fun st' ↦ ?_
            by_cases hmem : st' ∈ {st' : RMISAugState V | st'.ok = true ∧ (st'.cur v).live = true}
            · rw [Set.indicator_of_mem hmem]
              by_contra hnz
              have hsupp : st' ∈ _ := (PMF.mem_support_iff _ _).mpr hnz
              simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hsupp
              rcases hsupp with ⟨h_join, hj_supp, h_rem, _, res, _, rfl⟩
              rcases hmem with ⟨hok', hlive'⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
              rcases hok' with ⟨⟨⟨_, _⟩, hok_r⟩, _⟩
              rw [applyUpdate_live] at hlive'
              rcases markRemoves_elim hm with ⟨hmv, hnv⟩ | ⟨u, hvu, hmu, hnu⟩
              · have hjv : h_join v = none := by
                  cases h : h_join v with
                  | none => rfl
                  | some u0 =>
                    rcases decayProtocol_run_heard_mem_neighbors G L _ _ hj_supp h with
                      ⟨w, hvw, hmw⟩
                    have hmwf := hnv w hvw
                    simp [hmwf] at hmw
                simp [applyRemove_live, applyJoin_fst, applyJoin_snd, hpre.2, hmv, hjv] at hlive'
              · have hlu : (st.cur u).live = true := by
                  have h1 := (Cslib.Probability.PMF.mem_support_pi_iff _ m).mp hm_supp u
                  by_contra hnl
                  simp only [hnl, ↓reduceIte, PMF.mem_support_iff, hmu, PMF.pure_apply] at h1
                  simp at h1
                have hju : h_join u = none := by
                  cases h : h_join u with
                  | none => rfl
                  | some u0 =>
                    rcases decayProtocol_run_heard_mem_neighbors G L _ _ hj_supp h with
                      ⟨w, huw, hmw⟩
                    have hmwf := hnu w huw
                    simp [hmwf] at hmw
                have hjoins_u : (applyJoin st.cur m h_join u).2 = true := by
                  simp [hlu, hmu, hju]
                have hrv : (h_rem v).isSome := hok_r v ⟨u, hvu, hjoins_u⟩
                simp [hrv] at hlive'
            · exact Set.indicator_of_notMem hmem _
          unfold rmisAugStep
          rw [PMF.toOuterMeasure_bind_apply]
          calc ∑' m, P_m m * _
              ≤ ∑' m, ({m : V → Bool | ¬ MarkRemoves G v m}).indicator (⇑P_m) m := by
                refine tsum_le_tsum fun m ↦ ?_
                by_cases hms : m ∈ P_m.support
                · by_cases hm : MarkRemoves G v m
                  · rw [hkill m hms hm, mul_zero]; exact zero_le
                  · have hmem' : m ∈ {m : V → Bool | ¬ MarkRemoves G v m} := hm
                    rw [Set.indicator_of_mem hmem']
                    exact (mul_le_mul_of_nonneg_left
                      (Cslib.Probability.PMF.toOuterMeasure_le_one _ _) zero_le).trans (by simp)
                · have hz : P_m m = 0 := by simpa [PMF.mem_support_iff] using hms
                  simp [hz]
            _ = P_m.toOuterMeasure {m | ¬ MarkRemoves G v m} := (PMF.toOuterMeasure_apply _ _).symm
            _ ≤ ENNReal.ofReal (64015 / 64016 : ℝ) := hcompl_enn
        have hle_pt : ∀ st' ∈ (rmisAugStep G L R_dec T_eed st).support,
            Φ st' ≤ ({st' : RMISAugState V | st'.ok = true ∧ (st'.cur v).live = true}).indicator
              (fun _ ↦ α ^ (gcnt st.hist + 1)) st' := by
          intro st' hst'
          unfold rmisAugStep at hst'
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hst'
          rcases hst' with ⟨m, _, h_join, _, h_rem, _, res, _, rfl⟩
          dsimp [Φ]
          split_ifs with h1
          · rw [Set.indicator_of_mem (s := {st' : RMISAugState V |
              st'.ok = true ∧ (st'.cur v).live = true}) h1, hg_app, ite_eq_left hg]
          · rw [Set.indicator_of_notMem (s := {st' : RMISAugState V |
              st'.ok = true ∧ (st'.cur v).live = true}) h1]
        have hαmul : α * ENNReal.ofReal (64015 / 64016 : ℝ) = 1 := by
          dsimp [α]
          rw [← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        calc ∑' st', rmisAugStep G L R_dec T_eed st st' * Φ st'
            ≤ ∑' st', rmisAugStep G L R_dec T_eed st st' *
                ({st' : RMISAugState V | st'.ok = true ∧ (st'.cur v).live = true}).indicator
                  (fun _ ↦ α ^ (gcnt st.hist + 1)) st' := by
              refine tsum_le_tsum fun st' ↦ ?_
              by_cases hs : st' ∈ (rmisAugStep G L R_dec T_eed st).support
              · exact mul_le_mul_of_nonneg_left (hle_pt st' hs) zero_le
              · have hz : rmisAugStep G L R_dec T_eed st st' = 0 := by
                  simpa [PMF.mem_support_iff] using hs
                simp [hz]
          _ = α ^ (gcnt st.hist + 1) *
                (rmisAugStep G L R_dec T_eed st).toOuterMeasure
                  {st' | st'.ok = true ∧ (st'.cur v).live = true} := by
              rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
              refine tsum_congr fun st' ↦ ?_
              by_cases h1 : st' ∈ {st' : RMISAugState V | st'.ok = true ∧ (st'.cur v).live = true}
              · simp [Set.indicator_of_mem h1, mul_comm]
              · simp [Set.indicator_of_notMem h1]
          _ ≤ α ^ (gcnt st.hist + 1) * ENNReal.ofReal (64015 / 64016 : ℝ) :=
              mul_le_mul_of_nonneg_left hprob_surv zero_le
          _ = α ^ (gcnt st.hist) * (α * ENNReal.ofReal (64015 / 64016 : ℝ)) := by
              rw [pow_succ, mul_assoc]
          _ = Φ st := by rw [hαmul, mul_one, hΦst]
      · have hle : ∀ st' ∈ (rmisAugStep G L R_dec T_eed st).support, Φ st' ≤ Φ st := by
          intro st' hst'
          unfold rmisAugStep at hst'
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hst'
          rcases hst' with ⟨m, _, h_join, _, h_rem, _, res, _, rfl⟩
          rw [hΦst]
          dsimp [Φ]
          split_ifs
          · rw [hg_app, ite_eq_right fun h ↦ (hg h).elim, add_zero]
          · exact zero_le
        calc ∑' st', rmisAugStep G L R_dec T_eed st st' * Φ st'
            ≤ ∑' st', rmisAugStep G L R_dec T_eed st st' * Φ st := by
              refine tsum_le_tsum fun st' ↦ ?_
              by_cases hs : st' ∈ (rmisAugStep G L R_dec T_eed st).support
              · exact mul_le_mul_of_nonneg_left (hle st' hs) zero_le
              · have hz : rmisAugStep G L R_dec T_eed st st' = 0 := by
                  simpa [PMF.mem_support_iff] using hs
                simp [hz]
          _ = Φ st := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · have hΦ0 : Φ st = 0 := by simp [Φ, hpre]
      rw [hΦ0]
      refine le_of_eq (tsum_eq_zero_iff.mpr fun st' ↦ ?_)
      by_cases hs : st' ∈ (rmisAugStep G L R_dec T_eed st).support
      · have hΦ' : Φ st' = 0 := by
          unfold rmisAugStep at hs
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hs
          rcases hs with ⟨m, _, h_join, _, h_rem, _, res, _, rfl⟩
          have hnot' : ¬ ((st.ok &&
              decide (∀ w : V, (∃ u, G.Adj w u ∧ m u = true) → (h_join w).isSome) &&
              decide (∀ w : V, (∃ u, G.Adj w u ∧ (applyJoin st.cur m h_join u).2 = true) →
                (h_rem w).isSome) &&
              decide (EEDSpec G (fun u ↦ rmisOptDesire (applyRemove (applyJoin st.cur m h_join)
                h_rem u)) res)) = true ∧
              (applyUpdate (applyRemove (applyJoin st.cur m h_join) h_rem) res v).live = true) := by
            rintro ⟨hok', hlv'⟩
            rw [applyUpdate_live] at hlv'
            simp only [Bool.and_eq_true, applyRemove_live, applyJoin_fst] at hok' hlv'
            exact hpre ⟨hok'.1.1.1, hlv'.1.1⟩
          simp only [Φ, hnot', ↓reduceIte]
        simp [hΦ']
      · have hz : rmisAugStep G L R_dec T_eed st st' = 0 := by
          simpa [PMF.mem_support_iff] using hs
        simp [hz]
  let μ := iterBind (rmisAugStep G L R_dec T_eed) K ⟨fun _ ↦ rmisInitState, true, []⟩
  have hsuper : ∑' st, μ st * Φ st ≤ 1 := by
    have h := iterBind_supermartingale_le (rmisAugStep G L R_dec T_eed) Φ hmart K
      ⟨fun _ ↦ rmisInitState, true, []⟩
    simpa [μ, Φ, gcnt] using h
  let E : Set (RMISAugState V) := {st | st.ok = true ∧ (st.cur v).live = true}
  have hge_on_supp : ∀ st ∈ E ∩ μ.support, α ^ M ≤ Φ st := by
    intro st ⟨⟨hok, hlv⟩, hsupp⟩
    rcases iterBind_rmisAugStep_support_inv G L R_dec T_eed K st hsupp with ⟨hlen, hinv_ok⟩
    rcases hinv_ok hok with ⟨_, _, h0lev, hpost_step, hcur_live, _⟩
    let postSeq : ℕ → V → RMISNodeState := fun t ↦
      if h : t < K then (st.hist[t]'(by omega)).2 else st.cur
    have hM :
        M ≤ ((Finset.range (K - 2)).filter (fun t ↦ IsStrongGoldenType1 G (postSeq t) v)).card ∨
        M ≤ ((Finset.range (K - 2)).filter (fun t ↦ IsGoldenType2 G (postSeq t) v)).card := by
      refine many_golden_rounds G hn (K - 2) B M hB (by omega) postSeq v ?_ ?_ ?_
      · simp only [postSeq, show 0 < K by omega, ↓reduceDIte]
        exact h0lev (by omega) v
      · intro t ht
        simp only [postSeq, show t < K by omega, ↓reduceDIte]
        exact hcur_live t (by omega) v hlv
      · intro t ht
        simp only [postSeq, show t < K by omega, show t + 1 < K by omega, ↓reduceDIte]
        exact (hpost_step t (by omega)).1
    have hg_ge : M ≤ gcnt st.hist := by
      have hlist_eq : ∀ (l : List ((V → RMISNodeState) × (V → RMISNodeState))),
          (l.filter fun p ↦ decide (IsNextRoundGolden G p.1 v)).length =
          ((Finset.range l.length).filter fun j ↦
            (l[j]?).elim False (fun p ↦ IsNextRoundGolden G p.1 v)).card := by
        intro l
        induction l using List.reverseRecOn with
        | nil => simp
        | append_singleton xs x ih =>
          rw [List.filter_append, List.length_append, List.length_append, List.length_singleton,
            Finset.range_add_one, Finset.filter_insert]
          have hnot : xs.length ∉ (Finset.range xs.length).filter
              (fun j ↦ (xs[j]?).elim False (fun p ↦ IsNextRoundGolden G p.1 v)) := fun h ↦
            (Nat.lt_irrefl xs.length) (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
          have hcongr :
              (Finset.range xs.length).filter (fun j ↦
                ((xs ++ [x])[j]?).elim False (fun p ↦ IsNextRoundGolden G p.1 v)) =
              (Finset.range xs.length).filter (fun j ↦
                (xs[j]?).elim False (fun p ↦ IsNextRoundGolden G p.1 v)) := by
            refine Finset.filter_congr fun j hj ↦ ?_
            have hjlt : j < xs.length := Finset.mem_range.mp hj
            rw [List.getElem?_append_left hjlt]
          have hlast : (xs ++ [x])[xs.length]? = some x := by simp
          rw [hlast, Option.elim_some, hcongr]
          by_cases hx : IsNextRoundGolden G x.1 v
          · simp [hx, Finset.card_insert_of_notMem hnot, ih]
          · simp [hx, ih]
      let Gpost := (Finset.range (K - 2)).filter
        (fun t ↦ IsStrongGoldenType1 G (postSeq t) v ∨ IsGoldenType2 G (postSeq t) v)
      have hGpost_ge : M ≤ Gpost.card := by
        rcases hM with h1 | h2
        · exact h1.trans (Finset.card_le_card fun t ht ↦ by
            rcases Finset.mem_filter.mp ht with ⟨hr, h⟩
            exact Finset.mem_filter.mpr ⟨hr, Or.inl h⟩)
        · exact h2.trans (Finset.card_le_card fun t ht ↦ by
            rcases Finset.mem_filter.mp ht with ⟨hr, h⟩
            exact Finset.mem_filter.mpr ⟨hr, Or.inr h⟩)
      have himg_sub : Gpost.image (· + 1) ⊆ (Finset.range st.hist.length).filter fun j ↦
          (st.hist[j]?).elim False (fun p ↦ IsNextRoundGolden G p.1 v) := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
        rcases Finset.mem_filter.mp ht with ⟨htR, hpg⟩
        have htlt : t < K - 2 := Finset.mem_range.mp htR
        simp only [postSeq, show t < K by omega, ↓reduceDIte] at hpg
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [List.getElem?_eq_getElem (by omega), Option.elim_some]
        exact (hpost_step t (by omega)).2 v hpg
      have hinj : (Gpost.image (· + 1)).card = Gpost.card :=
        Finset.card_image_of_injective Gpost fun _ _ h ↦ by omega
      have hcard_eq : gcnt st.hist = ((Finset.range st.hist.length).filter fun j ↦
          (st.hist[j]?).elim False (fun p ↦ IsNextRoundGolden G p.1 v)).card := hlist_eq st.hist
      rw [hcard_eq]
      exact hGpost_ge.trans (hinj ▸ Finset.card_le_card himg_sub)
    have hα1 : (1 : ℝ≥0∞) ≤ α := by
      dsimp [α]; exact ENNReal.one_le_ofReal.mpr (by norm_num)
    simp only [Φ, hok, hlv, and_self, ↓reduceIte]
    exact pow_le_pow_right₀ hα1 hg_ge
  have hE_eq : μ.toOuterMeasure E = μ.toOuterMeasure (E ∩ μ.support) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun st ↦ ?_
    by_cases hs : st ∈ μ.support
    · by_cases he : st ∈ E
      · simp [Set.indicator_of_mem he, Set.indicator_of_mem (Set.mem_inter he hs)]
      · have hnmem : st ∉ E ∩ μ.support := fun h ↦ he h.1
        rw [Set.indicator_of_notMem he, Set.indicator_of_notMem hnmem]
    · have hz : μ st = 0 := by simpa [PMF.mem_support_iff] using hs
      by_cases he : st ∈ E <;> simp [Set.indicator, he, hs, hz]
  have hmarkov := toOuterMeasure_le_of_tsum_le μ Φ (E ∩ μ.support) (α ^ M) hge_on_supp
  have hprod_le : α ^ M * μ.toOuterMeasure E ≤ 1 := by
    rw [hE_eq]; exact hmarkov.trans hsuper
  have htoReal : (α ^ M).toReal * (μ.toOuterMeasure E).toReal ≤ 1 := by
    rw [← ENNReal.toReal_mul]
    have h1 := ENNReal.toReal_mono (ENNReal.one_ne_top) hprod_le
    simpa using h1
  have hα_toReal : (α ^ M).toReal = (64016 / 64015 : ℝ) ^ M := by
    dsimp [α]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
  rw [hα_toReal] at htoReal
  have hinv_eq : (64016 / 64015 : ℝ) ^ M * (64015 / 64016 : ℝ) ^ M = 1 := by
    rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < (64016 / 64015 : ℝ) ^ M := by positivity
  nlinarith

/-- **Main MIS Theorem (`main.tex:643-645`, Section 4)**: Algorithm `alg:RMIS`
(`radioMISProtocol`) computes a maximal independent set (`Maximal G.IsIndepSet`) in any
`n`-node general-graph radio network (`n ≥ 2`) in `O(log^3 n)` time-steps, succeeding with high
probability (`≥ 1 - n ^ (-c)`). -/
theorem radioMIS_correct_whp {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (c : ℕ)
    (L R_dec T_eed K B M c_sub : ℕ)
    (hL1 : 1 ≤ L) (hL_le : L ≤ Fintype.card V) (hcard : Fintype.card V ≤ 2 ^ L)
    (hB : 75 * Fintype.card V ≤ 2 ^ B)
    (hK : 7 * M + 4 * B + 2 ≤ K)
    (hM : 64016 * ((c : ℝ) + 2) * Real.log (Fintype.card V) ≤ (M : ℝ))
    (hR : 16 * ((c_sub : ℝ) + 1) * Real.log (Fintype.card V) ≤ (R_dec : ℝ))
    (hT_pos : 0 < T_eed)
    (hT : 69696 * ((c_sub : ℝ) + 2) * Real.log (Fintype.card V) ≤ (T_eed : ℝ))
    (hcsub : 6 * (K : ℝ) * (Fintype.card V : ℝ) ^ (-(c_sub : ℝ)) ≤
      (Fintype.card V : ℝ) ^ (-(c : ℝ))) :
    (((radioMISProtocol L R_dec T_eed).run G (fun _ ↦ ())
        (K * rmisRoundLen L R_dec T_eed)).toOuterMeasure
      {out | ¬ Maximal G.IsIndepSet {v : V | out v = true}}).toReal ≤
      (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  classical
  let μ := iterBind (rmisAugStep G L R_dec T_eed) K ⟨fun _ ↦ rmisInitState, true, []⟩
  have hrun_eq :
      (radioMISProtocol L R_dec T_eed).run G (fun _ ↦ ()) (K * rmisRoundLen L R_dec T_eed) =
      μ.map (fun st v ↦ (st.cur v).inMIS) := by
    rw [radioMISProtocol_run_eq,
      ← iterBind_rmisAugStep_map_cur G L R_dec T_eed K ⟨fun _ ↦ rmisInitState, true, []⟩,
      PMF.map_comp]
    rfl
  rw [hrun_eq, PMF.toOuterMeasure_map_apply]
  let E_fail : Set (RMISAugState V) := {st | st.ok ≠ true}
  let E_live (v : V) : Set (RMISAugState V) := {st | st.ok = true ∧ (st.cur v).live = true}
  have hsub :
      (((fun st v ↦ (st.cur v).inMIS) ⁻¹'
        {out | ¬ Maximal G.IsIndepSet {v : V | out v = true}}) ∩ μ.support) ⊆
      E_fail ∪ ⋃ v ∈ (Finset.univ : Finset V), E_live v := by
    intro st ⟨hbad, hsupp⟩
    by_cases hok : st.ok = true
    · right
      simp only [Set.mem_iUnion₂, Finset.mem_univ, E_live, Set.mem_ofPred_eq]
      by_contra hno_live
      push Not at hno_live
      have hdead : ∀ v, (st.cur v).live = false := fun v ↦ by
        have h := hno_live v trivial hok
        cases hlv : (st.cur v).live <;> simp_all
      have hrmis : RMISInv G st.cur :=
        ((iterBind_rmisAugStep_support_inv G L R_dec T_eed K st hsupp).2 hok).1
      exact hbad (maximal_isIndepSet_of_rmisInv G hrmis hdead)
    · exact Or.inl hok
  let S_bad : Set (RMISAugState V) :=
    (fun st v ↦ (st.cur v).inMIS) ⁻¹' {out | ¬ Maximal G.IsIndepSet {v : V | out v = true}}
  have hpre_eq : μ.toOuterMeasure S_bad = μ.toOuterMeasure (S_bad ∩ μ.support) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun st ↦ ?_
    by_cases hs : st ∈ μ.support
    · by_cases he : st ∈ S_bad
      · simp [Set.indicator_of_mem he, Set.indicator_of_mem (Set.mem_inter he hs)]
      · have hnmem : st ∉ S_bad ∩ μ.support := fun h ↦ he h.1
        rw [Set.indicator_of_notMem he, Set.indicator_of_notMem hnmem]
    · have hz : μ st = 0 := by simpa [PMF.mem_support_iff] using hs
      by_cases he : st ∈ S_bad <;> simp [Set.indicator, he, hs, hz]
  change (μ.toOuterMeasure S_bad).toReal ≤ _
  rw [hpre_eq]
  have hmono :
      (μ.toOuterMeasure (((fun st v ↦ (st.cur v).inMIS) ⁻¹'
          {out | ¬ Maximal G.IsIndepSet {v : V | out v = true}}) ∩ μ.support)).toReal ≤
        (μ.toOuterMeasure E_fail).toReal +
          ∑ v : V, (μ.toOuterMeasure (E_live v)).toReal := by
    have h1 :
        (μ.toOuterMeasure (((fun st v ↦ (st.cur v).inMIS) ⁻¹'
          {out | ¬ Maximal G.IsIndepSet {v : V | out v = true}}) ∩ μ.support)).toReal ≤
        (μ.toOuterMeasure (E_fail ∪ ⋃ v ∈ (Finset.univ : Finset V), E_live v)).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure hsub)
    have h2 : (μ.toOuterMeasure (E_fail ∪ ⋃ v ∈ (Finset.univ : Finset V), E_live v)).toReal ≤
        (μ.toOuterMeasure E_fail).toReal +
          (μ.toOuterMeasure (⋃ v ∈ (Finset.univ : Finset V), E_live v)).toReal :=
      ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    have h3 := Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μ Finset.univ E_live
    linarith
  have hfail_le : (μ.toOuterMeasure E_fail).toReal ≤
      (K : ℝ) * (3 * (Fintype.card V : ℝ) ^ (-(c_sub : ℝ))) :=
    iterBind_failure_le (rmisAugStep G L R_dec T_eed) (fun st ↦ st.ok = true)
      (by positivity)
      (fun st hok ↦
        rmisAugStep_fail_le G hn c_sub L R_dec T_eed hL1 hL_le hcard hR hT_pos hT st hok)
      K ⟨fun _ ↦ rmisInitState, true, []⟩ rfl
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hsurv_v : ∀ v : V,
      (μ.toOuterMeasure (E_live v)).toReal ≤ (Fintype.card V : ℝ) ^ (-((c : ℝ) + 2)) := by
    intro v
    have h1 := rmisAug_vertex_survive_le G (by omega) L R_dec T_eed K B M hB hK v
    have h2 : (64015 / 64016 : ℝ) ^ M ≤ Real.exp (-(M : ℝ) / 64016) := by
      have hbase : (64015 / 64016 : ℝ) ≤ Real.exp (-(1 / 64016 : ℝ)) := by
        linarith [one_sub_le_exp_neg (1 / 64016 : ℝ)]
      calc (64015 / 64016 : ℝ) ^ M
          ≤ (Real.exp (-(1 / 64016 : ℝ))) ^ M := pow_le_pow_left₀ (by norm_num) hbase M
        _ = Real.exp (-(M : ℝ) / 64016) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (-(M : ℝ) / 64016) ≤ (Fintype.card V : ℝ) ^ (-((c : ℝ) + 2)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      apply Real.exp_le_exp.mpr
      linarith
    exact h1.trans (h2.trans h3)
  have hsum_live : ∑ v : V, (μ.toOuterMeasure (E_live v)).toReal ≤
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
    calc ∑ v : V, (μ.toOuterMeasure (E_live v)).toReal
        ≤ ∑ _v : V, (Fintype.card V : ℝ) ^ (-((c : ℝ) + 2)) := Finset.sum_le_sum fun v _ ↦ hsurv_v v
      _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ (-((c : ℝ) + 2)) := by
          simp [nsmul_eq_mul]
      _ = (Fintype.card V : ℝ) ^ (1 : ℝ) * (Fintype.card V : ℝ) ^ (-((c : ℝ) + 2)) := by
          rw [Real.rpow_one]
      _ = (Fintype.card V : ℝ) ^ (-((c : ℝ) + 1)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ = (Fintype.card V : ℝ) ^ (-(1 : ℝ)) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
          have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
          have hinv : (Fintype.card V : ℝ) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
            rw [Real.rpow_neg_one]
            exact (inv_le_comm₀ hn_pos (by norm_num)).mpr (by linarith)
          exact mul_le_mul_of_nonneg_right hinv (by positivity)
  linarith

/-- Explicit `O(log^3 n)` round-complexity instantiation of `radioMIS_correct_whp`
(`main.tex:643-645`): for every `n ≥ 2` and target failure exponent `c : ℕ`, there exist protocol
parameters `L, R_dec, T_eed, K` whose total radio round count is bounded by
`10^12 * (c + 2)^2 * (Nat.clog 2 n)^3` and such that `radioMISProtocol L R_dec T_eed` outputs a
`Maximal G.IsIndepSet` with failure probability at most `n ^ (-c)`. -/
theorem exists_radioMIS_O_log_cube {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) (c : ℕ) :
    ∃ (L R_dec T_eed K : ℕ),
      K * rmisRoundLen L R_dec T_eed ≤
        10 ^ 12 * (c + 2) ^ 2 * (Nat.clog 2 (Fintype.card V)) ^ 3 ∧
      (((radioMISProtocol L R_dec T_eed).run G (fun _ ↦ ())
          (K * rmisRoundLen L R_dec T_eed)).toOuterMeasure
        {out | ¬ Maximal G.IsIndepSet {v : V | out v = true}}).toReal ≤
        (Fintype.card V : ℝ) ^ (-(c : ℝ)) := by
  let n := Fintype.card V
  let L := Nat.clog 2 n
  have hL1 : 1 ≤ L := by
    have : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hcard : n ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) n
  have hL_le : L ≤ n := by
    have hlt : 2 ^ (L - 1) < n := Nat.pow_pred_clog_lt_self (b := 2) (by omega)
    have hpow : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
    omega
  have hlog_le : Real.log (n : ℝ) ≤ (L : ℝ) := by
    have h1 : (n : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hcard
    have h2 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ L) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) h1
    rw [Real.log_pow] at h2
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
        _ = 1 := Real.log_exp 1
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  let B := L + 7
  have hB : 75 * n ≤ 2 ^ B := by
    calc 75 * n ≤ 128 * 2 ^ L := by nlinarith
      _ = 2 ^ 7 * 2 ^ L := by norm_num
      _ = 2 ^ B := by rw [← pow_add]; congr 1; omega
  let M := 64016 * (c + 2) * L
  let K := 7 * M + 4 * B + 2
  let c_sub := c + 25 + Nat.clog 2 (c + 2)
  let R_dec := 16 * (c_sub + 1) * L
  let T_eed := 69696 * (c_sub + 2) * L
  refine ⟨L, R_dec, T_eed, K, ?_, ?_⟩
  · have hc_log : Nat.clog 2 (c + 2) ≤ c + 2 := by
      have hlt : 2 ^ (Nat.clog 2 (c + 2) - 1) < c + 2 :=
        Nat.pow_pred_clog_lt_self (b := 2) (x := c + 2) (by omega)
      have hpow : Nat.clog 2 (c + 2) - 1 < 2 ^ (Nat.clog 2 (c + 2) - 1) := Nat.lt_two_pow_self
      omega
    have hcsub_le : c_sub + 2 ≤ 15 * (c + 2) := by omega
    have hK_le : K ≤ 500000 * (c + 2) * L := by
      dsimp [K, M, B]; nlinarith
    have hround_le : rmisRoundLen L R_dec T_eed ≤ 1500000 * (c + 2) * L ^ 2 := by
      rw [rmisRoundLen_eq]
      dsimp [R_dec, T_eed]
      have hL2 : 1 ≤ L ^ 2 := by nlinarith
      nlinarith
    calc K * rmisRoundLen L R_dec T_eed
        ≤ (500000 * (c + 2) * L) * (1500000 * (c + 2) * L ^ 2) := Nat.mul_le_mul hK_le hround_le
      _ ≤ 10 ^ 12 * (c + 2) ^ 2 * L ^ 3 := by nlinarith
  · refine radioMIS_correct_whp G hn c L R_dec T_eed K B M c_sub hL1 hL_le hcard hB le_rfl
      ?_ ?_ ?_ ?_ ?_
    · dsimp [M]; push_cast; nlinarith
    · dsimp [R_dec]; push_cast; nlinarith
    · dsimp [T_eed]; positivity
    · dsimp [T_eed]; push_cast; nlinarith
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hK_le : 6 * K ≤ 3000000 * (c + 2) * n := by
        dsimp [K, M, B]; nlinarith
      have h2_24 : 3000000 ≤ 2 ^ 24 := by norm_num
      have hc2 : c + 2 ≤ 2 ^ Nat.clog 2 (c + 2) := Nat.le_pow_clog (by norm_num) (c + 2)
      have h6K_pow : 6 * K ≤ n ^ (25 + Nat.clog 2 (c + 2)) := by
        calc 6 * K ≤ 3000000 * (c + 2) * n := hK_le
          _ ≤ 2 ^ 24 * 2 ^ Nat.clog 2 (c + 2) * n := by nlinarith
          _ = 2 ^ (24 + Nat.clog 2 (c + 2)) * n := by rw [← pow_add]
          _ ≤ n ^ (24 + Nat.clog 2 (c + 2)) * n :=
              Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn _)
          _ = n ^ (25 + Nat.clog 2 (c + 2)) := by
              rw [show 25 + Nat.clog 2 (c + 2) = (24 + Nat.clog 2 (c + 2)) + 1 by omega, pow_succ]
      have h6K_real : 6 * (K : ℝ) ≤ (n : ℝ) ^ ((25 + Nat.clog 2 (c + 2) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast h6K_pow
      calc 6 * (K : ℝ) * (n : ℝ) ^ (-(c_sub : ℝ))
          ≤ (n : ℝ) ^ ((25 + Nat.clog 2 (c + 2) : ℕ) : ℝ) * (n : ℝ) ^ (-(c_sub : ℝ)) :=
            mul_le_mul_of_nonneg_right h6K_real (by positivity)
        _ = (n : ℝ) ^ (((25 + Nat.clog 2 (c + 2) : ℕ) : ℝ) + -(c_sub : ℝ)) :=
            (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (-(c : ℝ)) := by congr 1; dsimp [c_sub]; push_cast; ring

end OneRoundAndMain

end Papers.arxiv_2303_16832
