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

public import Papers.arxiv_2303_16832.CompeteSimulation
public import Papers.arxiv_2303_16832.SmallDiamMax

import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full `Compete(S)` Protocol Assembly and Unified Correctness

This module assembles the complete distributed `Compete(S)` protocol of Peter Davies,
*Uniting General-Graph and Geometric-Based Radio Networks via Independence Number
Parametrization* (`arXiv:2303.16832`, Algorithms `alg:CC` and `alg:C-B`):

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

section LargeDiamCompete

/-- Total rounds of the large-diameter `Compete(S)` protocol (precomputation + main loop). -/
noncomputable def competeLargeDiamRounds (p : CompeteParams) : ℕ :=
  competePrecompRounds p + p.TLoop

/-- Full large-diameter `Compete(S)` protocol (`Option Msg → Option Msg`): runs Stages 1–4
precomputation while carrying each node's initial `Option Msg`, then runs `competeLoopProtocol`
for `p.TLoop` rounds. -/
noncomputable def competeLargeDiamProtocol (p : CompeteParams)
    (hS : (scaleRange p.D).Nonempty) (hKf : 0 < p.K_fine) (hKbg : 0 < p.K_bg) (hB : 0 < p.B)
    (hTfine : ∀ j ∈ scaleRange p.D, p.TFine j ≤ p.TMax) (hTbg : p.TBg ≤ p.TMax)
    (Msg : Type*) [LinearOrder Msg] :=
  (((competePrecompProtocol p hS hKf hB hTfine hTbg).withCarry (Option Msg)).comapInput
    (fun x : Option Msg ↦ ((), x))).seq (competePrecompRounds p)
    (competeLoopProtocol p hKbg Msg)

private lemma proto_pmf_ne_top {α : Type*} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt
    (by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum (fun x ↦ Set.indicator_le_self E (⇑μ) x)).trans_eq μ.tsum_coe)
    ENNReal.one_lt_top)

private lemma proto_pmf_mono {α : Type*} (μ : PMF α) {A B : Set α} (h : A ⊆ B) :
    (μ.toOuterMeasure A).toReal ≤ (μ.toOuterMeasure B).toReal :=
  ENNReal.toReal_mono (proto_pmf_ne_top μ B) (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure h)

private lemma proto_bind_toReal_eq_zero {α β : Type*} (μ : PMF α) (f : α → PMF β) (E : Set β)
    (hf : ∀ a, ((f a).toOuterMeasure E).toReal = 0) :
    ((μ.bind f).toOuterMeasure E).toReal = 0 := by
  have he : ∀ a, (f a).toOuterMeasure E = 0 := fun a ↦ by
    have h := hf a
    rw [ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (proto_pmf_ne_top _ _)
  have h0 : (μ.bind f).toOuterMeasure E = 0 := by
    rw [PMF.toOuterMeasure_bind_apply]
    refine tsum_eq_zero_iff.mpr fun a ↦ by simp [he a]
  rw [h0, ENNReal.toReal_zero]

/-- Round upper bound for `competeLargeDiamRounds`: under `LargeDiamRegime`,
`competeLargeDiamRounds p ≤ (10^8 * max 1 ⌈log_D (min α n)⌉ + 2) * D + 2 * sBound * D^0.125 + 6`. -/
theorem competeLargeDiamRounds_le {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    (competeLargeDiamRounds p : ℝ) ≤
      (10 ^ 8 * (max 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ))) : ℝ) + 2) * (D : ℝ) +
        2 * (sBound : ℝ) * (D : ℝ) ^ (0.125 : ℝ) + 6 := by
  intro p
  have hpre : (competePrecompRounds p : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast competePrecompRounds_le_D (α := α) h
  have hΔ : p.ΔPipe ≤ 2 * (D : ℝ) ^ (0.125 : ℝ) :=
    (largeDiam_CBg_ΔPipe_ROuter_le (α := α) h).2.1
  have hΔn : 0 ≤ p.ΔPipe := by
    rw [CompeteParams.ΔPipe_eq, CompeteParams.TBase_eq, CompeteParams.CBg_eq,
      CompeteParams.C1_eq]; positivity
  have hC1n : 0 ≤ p.C1 := by rw [CompeteParams.C1_eq]; positivity
  have hTH_lt : (p.THalf : ℝ) <
      ((p.C1 + 1) * (D : ℝ) + (sBound : ℝ) * p.ΔPipe) / 2 + 3 := by
    rw [CompeteParams.THalf_eq, mkCompeteParams_D, mkCompeteParams_sBound]
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity :
      0 ≤ ((p.C1 + 1) * (D : ℝ) + (sBound : ℝ) * p.ΔPipe) / 2)]
  have hTLoop : (p.TLoop : ℝ) ≤ (p.C1 + 1) * (D : ℝ) + (sBound : ℝ) * p.ΔPipe + 6 := by
    rw [CompeteParams.TLoop_eq]; push_cast; linarith
  have hsB_le : (sBound : ℝ) * p.ΔPipe ≤ 2 * (sBound : ℝ) * (D : ℝ) ^ (0.125 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg (α := ℝ) sBound)
    linarith
  have hC1_eq : p.C1 =
      10 ^ 8 * (max 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ))) : ℝ) := by
    rw [CompeteParams.C1_eq, mkCompeteParams_lamAlpha]
    push_cast; rfl
  rw [hC1_eq] at hTLoop
  push_cast at hTLoop
  unfold competeLargeDiamRounds
  push_cast
  linarith only [hpre, hTLoop, hsB_le]

/-- **Large-Diameter `Compete(S)` Correctness Theorem**:
Under `LargeDiamRegime n D c sBound`, on any connected `n`-vertex graph `G` with `G.diam = D` and
`G.indepNum ≤ α`, and any initial message assignment `initVal` with at most `sBound` active
candidates, `competeLargeDiamProtocol` informs EVERY node of the global maximum input message
(with zero fabricated messages) with failure probability at most `n ^ (-c)`. -/
theorem competeLargeDiamProtocol_correct_whp {V Msg : Type*} [Fintype V]
    [LinearOrder Msg] {G : SimpleGraph V} (hconn : G.Connected)
    {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    (hcardV : Fintype.card V = n) (hD : G.diam = D) (hα : G.indepNum ≤ α)
    (hS : (scaleRange (mkCompeteParams n D α c sBound).D).Nonempty)
    (hKf : 0 < (mkCompeteParams n D α c sBound).K_fine)
    (hKbg : 0 < (mkCompeteParams n D α c sBound).K_bg)
    (hB : 0 < (mkCompeteParams n D α c sBound).B)
    (hTfine : ∀ j ∈ scaleRange (mkCompeteParams n D α c sBound).D,
      (mkCompeteParams n D α c sBound).TFine j ≤ (mkCompeteParams n D α c sBound).TMax)
    (hTbg : (mkCompeteParams n D α c sBound).TBg ≤ (mkCompeteParams n D α c sBound).TMax)
    (initVal : V → Option Msg)
    (hScard : (Finset.univ.filter fun v ↦ (initVal v).isSome = true).card ≤ sBound) :
    let p := mkCompeteParams n D α c sBound
    (((competeLargeDiamProtocol p hS hKf hKbg hB hTfine hTbg Msg).run G initVal
        (competeLargeDiamRounds p)).toOuterMeasure
      {out | ¬ ((∀ v m, out v = some m → ∃ u, initVal u = some m) ∧
        (∀ v u, optLe (initVal u) (out v)))}).toReal ≤
      (n : ℝ) ^ (-(c : ℝ)) := by
  classical
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := by have := h.hn; positivity
  have hD1024 := largeDiam_D_ge_1024 h
  have hpD_eq : p.D = D := mkCompeteParams_D n D α c sBound
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_pos : 0 < p.R := by rw [mkCompeteParams_R]; positivity
  have htBg_pos : 0 < p.tBg := by
    rw [CompeteParams.tBg_eq, icpRounds_eq, icpPhaseRounds_eq, icpNumBlocks_eq]
    have : 0 < 2 * (p.R * p.L) := by have := Nat.mul_pos hR_pos (by omega : 0 < p.L); omega
    positivity
  let GoodOut (out : V → Option Msg) : Prop :=
    (∀ v m, out v = some m → ∃ u, initVal u = some m) ∧ (∀ v u, optLe (initVal u) (out v))
  let S : Finset V := Finset.univ.filter fun v ↦ (initVal v).isSome = true
  -- Expand `(competeLargeDiamProtocol ...).run` as a 4-stage `PMF.bind` chain:
  have hrun_eq :
      (competeLargeDiamProtocol p hS hKf hKbg hB hTfine hTbg Msg).run G initVal
        (competeLargeDiamRounds p) =
      ((stages1to2Protocol p hB hTfine hTbg).run G (fun _ ↦ ()) (stages1to2Rounds p)).bind
        fun cl ↦
          ((Cslib.Probability.PMF.pi fun _ : V ↦
              Cslib.Probability.PMF.pi fun _ : Fin p.QSeq ↦ fineStepPMF p hS hKf)).bind
            fun rawSeq ↦
              ((stage4Protocol p).run G (fun v ↦ (cl v, rawSeq v)) (stage4Rounds p)).bind
                fun precomp ↦
                  (competeLoopProtocol p hKbg Msg).run G
                    (fun v ↦ (precomp v, initVal v)) p.TLoop := by
    rw [competeLargeDiamProtocol, competeLargeDiamRounds, RadioProtocol.seq_run,
      RadioProtocol.comapInput_run, RadioProtocol.withCarry_run,
      competePrecompProtocol_run, PMF.map_bind, PMF.bind_bind]
    congr 1; funext cl
    rw [PMF.map_bind, PMF.bind_bind]
    congr 1; funext rawSeq
    rw [PMF.bind_map]
    rfl
  rw [hrun_eq]
  -- Case split on whether `S` is empty or nonempty:
  by_cases hSne : S.Nonempty
  · -- Nonempty `S`: pick a node `x₀ ∈ S` holding the global maximum message `m_max`!
    let M_set : Finset Msg := Finset.univ.biUnion fun v ↦
      match initVal v with | some m => {m} | none => ∅
    have hM_ne : M_set.Nonempty := by
      rcases hSne with ⟨u, hu⟩
      have his : (initVal u).isSome = true := (Finset.mem_filter.mp hu).2
      cases hi : initVal u with
      | none => simp [hi] at his
      | some m => exact ⟨m, Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, by simp [hi]⟩⟩
    let m_max : Msg := M_set.max' hM_ne
    have hm_max_mem : m_max ∈ M_set := Finset.max'_mem M_set hM_ne
    rcases Finset.mem_biUnion.mp hm_max_mem with ⟨x₀, _, hx₀_mem⟩
    have hx₀ : initVal x₀ = some m_max := by
      cases hi : initVal x₀ with
      | none => simp [hi] at hx₀_mem
      | some m =>
        simp only [hi, Finset.mem_singleton] at hx₀_mem
        rw [hx₀_mem]
    have hmax : ∀ z m, initVal z = some m → m ≤ m_max := fun z m hz ↦
      Finset.le_max' M_set m (Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ z, by simp [hz]⟩)
    -- Step 4 bound: given `ClusteringsGood`, `SeqSpreadGood`, `DissemGood`, `competeLoopProtocol`
    -- fails `GoodOut` with probability `≤ n ^ (-(c + 5))`!
    have hstep4 : ∀ cl, ClusteringsGood G p cl →
        ∀ rawSeq, SeqSpreadGood G hconn p cl rawSeq →
        ∀ precomp, DissemGood cl rawSeq precomp →
        (((competeLoopProtocol p hKbg Msg).run G (fun v ↦ (precomp v, initVal v))
            p.TLoop).toOuterMeasure {out | ¬ GoodOut out}).toReal ≤
          (n : ℝ) ^ (-((c : ℝ) + 5)) := by
      intro cl hcl rawSeq hseq precomp hdis
      rw [← RadioProtocol.runTrace_map_output, PMF.toOuterMeasure_map_apply]
      have hsub : (fun tr v ↦ (competeLoopProtocol p hKbg Msg).output (tr (Fin.last p.TLoop) v)) ⁻¹'
            {out | ¬ GoodOut out} ⊆
          {tr | ¬ AllICPOk G p hKbg cl rawSeq initVal (traceToMsgAt tr)} := by
        intro tr hnot hicp
        apply hnot
        have hspread := unblockedWalkSpread_of_good hconn h hcardV hKbg hcl hseq hmax hicp
        have hmsg0 : ∀ v, optLe (initVal v) (msgAtExt tr m_max 0 v) := fun v ↦ by
          rw [msgAtExt_of_le tr m_max (Nat.zero_le _) v, hicp.init_eq v]; exact optLe_refl _
        have hmono : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ v,
            optLe (msgAtExt tr m_max r₁ v) (msgAtExt tr m_max r₂ v) := by
          intro r₁ r₂ hr v
          by_cases h2 : r₂ ≤ p.TLoop
          · rw [msgAtExt_of_le tr m_max (hr.trans h2) v, msgAtExt_of_le tr m_max h2 v]
            exact hicp.mono r₁ r₂ hr v
          · rw [msgAtExt_of_gt tr m_max h2 v]
            by_cases h1 : r₁ ≤ p.TLoop
            · rw [msgAtExt_of_le tr m_max h1 v]
              cases hv : traceToMsgAt tr r₁ v with
              | none => exact optLe_none _
              | some m =>
                rw [optLe_some_iff]
                rcases hicp.sound r₁ v m hv with ⟨z, hz⟩
                exact hmax z m hz
            · rw [msgAtExt_of_gt tr m_max h1 v]; exact optLe_refl _
        have hsound : ∀ r v m, msgAtExt tr m_max r v = some m → ∃ z, initVal z = some m := by
          intro r v m hm
          by_cases hr : r ≤ p.TLoop
          · rw [msgAtExt_of_le tr m_max hr v] at hm; exact hicp.sound r v m hm
          · rw [msgAtExt_of_gt tr m_max hr v, Option.some.injEq] at hm
            exact ⟨x₀, hm ▸ hx₀⟩
        have hCbg0 : 0 ≤ p.CBg :=
          (precompWeight_nonneg G p cl x₀).trans (precompWeight_le_CBg G p cl x₀)
        have hTB0 : 0 ≤ p.TBase := by rw [CompeteParams.TBase_eq]; positivity
        have hpipe := pipelining_induction hconn (precompWeight G p cl) (C_max := p.CBg)
          (T_base := p.TBase) (precompWeight_nonneg G p cl) (precompWeight_le_CBg G p cl)
          hCbg0 hTB0 (optWalkOf G hconn p cl) (optWalkOf_weight_eq G hconn p cl)
          (L_max := p.LMax) (T_step := p.TStepMax) initVal (msgAtExt tr m_max)
          hmsg0 hmono hsound hspread hx₀
        have hout_eq : ∀ v, (competeLoopProtocol p hKbg Msg).output (tr (Fin.last p.TLoop) v) =
            traceToMsgAt tr p.TLoop v := fun v ↦ by
          rw [competeLoopProtocol_output, traceToMsgAt_apply]
          have hfin : (⟨min p.TLoop p.TLoop, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
              Fin (p.TLoop + 1)) = Fin.last p.TLoop := Fin.ext (min_self p.TLoop)
          rw [hfin]
        refine ⟨fun v m hm ↦ ?_, fun v u ↦ ?_⟩
        · dsimp only at hm; rw [hout_eq v] at hm; exact hicp.sound p.TLoop v m hm
        · dsimp only; rw [hout_eq v, ← msgAtExt_of_le tr m_max le_rfl v]
          have hTLoop_ge : distW G (precompWeight G p cl) x₀ v +
              (S.card : ℝ) * (p.TBase + (p.TStepMax : ℝ) + p.CBg * (p.LMax : ℝ) + 2) ≤
              (p.TLoop : ℝ) := by
            have hdw : distW G (precompWeight G p cl) x₀ v ≤ (p.C1 + 1) * (p.D : ℝ) := by
              rw [precompWeight_eq]
              exact hcl.coarse_distW x₀ v
            have hΔ_eq : p.TBase + (p.TStepMax : ℝ) + p.CBg * (p.LMax : ℝ) + 2 = p.ΔPipe := by
              rw [CompeteParams.ΔPipe_eq]
            have hΔn : 0 ≤ p.ΔPipe := by rw [← hΔ_eq]; positivity
            have hS_le : (S.card : ℝ) * p.ΔPipe ≤ (p.sBound : ℝ) * p.ΔPipe := by
              rw [mkCompeteParams_sBound]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hΔn
            have hTH_ge : ((p.C1 + 1) * (p.D : ℝ) + (p.sBound : ℝ) * p.ΔPipe) / 2 ≤
                (p.THalf : ℝ) := by
              rw [CompeteParams.THalf_eq]
              push_cast
              linarith [Nat.le_ceil (((p.C1 + 1) * (p.D : ℝ) + (p.sBound : ℝ) * p.ΔPipe) / 2)]
            rw [hΔ_eq, CompeteParams.TLoop_eq]; push_cast
            linarith only [hdw, hS_le, hTH_ge]
          have hgot := hpipe v p.TLoop hTLoop_ge
          cases hu : initVal u with
          | none => exact optLe_none _
          | some mu =>
            exact optLe_trans (by rw [optLe_some_iff]; exact hmax u mu hu) hgot
      exact (proto_pmf_mono _ hsub).trans (competeLoop_trace_correct_whp hconn h hcardV hKbg hcl
        hdis initVal)
    -- Chain Stages 1–2 → Stage 3 → Stage 4 → Loop via `toOuterMeasure_bind_failure_toReal_le`!
    have hstep34 : ∀ cl, ClusteringsGood G p cl →
        ∀ rawSeq, SeqSpreadGood G hconn p cl rawSeq →
        ((((stage4Protocol p).run G (fun v ↦ (cl v, rawSeq v)) (stage4Rounds p)).bind
            fun precomp ↦ (competeLoopProtocol p hKbg Msg).run G
              (fun v ↦ (precomp v, initVal v)) p.TLoop).toOuterMeasure
          {out | ¬ GoodOut out}).toReal ≤
          2 * (n : ℝ) ^ (-((c : ℝ) + 5)) := by
      intro cl hcl rawSeq hseq
      have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        ((stage4Protocol p).run G (fun v ↦ (cl v, rawSeq v)) (stage4Rounds p))
        (fun precomp ↦ (competeLoopProtocol p hKbg Msg).run G
          (fun v ↦ (precomp v, initVal v)) p.TLoop)
        {precomp | DissemGood cl rawSeq precomp} {out | ¬ GoodOut out}
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-((c : ℝ) + 5)))
        (fun precomp _ hdis ↦ hstep4 cl hcl rawSeq hseq precomp hdis)
      have hc : ({precomp | DissemGood cl rawSeq precomp} : Set _)ᶜ =
          {precomp | ¬ DissemGood cl rawSeq precomp} := rfl
      rw [hc] at hb
      have h4 := stage4Protocol_correct_whp hconn h hcardV hcl rawSeq
      linarith only [hb, h4]
    have hstep234 : ∀ cl, ClusteringsGood G p cl →
        (((Cslib.Probability.PMF.pi fun _ : V ↦
            Cslib.Probability.PMF.pi fun _ : Fin p.QSeq ↦ fineStepPMF p hS hKf).bind
          fun rawSeq ↦
            ((stage4Protocol p).run G (fun v ↦ (cl v, rawSeq v)) (stage4Rounds p)).bind
              fun precomp ↦ (competeLoopProtocol p hKbg Msg).run G
                (fun v ↦ (precomp v, initVal v)) p.TLoop).toOuterMeasure
          {out | ¬ GoodOut out}).toReal ≤
          3 * (n : ℝ) ^ (-((c : ℝ) + 5)) := by
      intro cl hcl
      have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (Cslib.Probability.PMF.pi fun _ : V ↦
          Cslib.Probability.PMF.pi fun _ : Fin p.QSeq ↦ fineStepPMF p hS hKf)
        (fun rawSeq ↦
          ((stage4Protocol p).run G (fun v ↦ (cl v, rawSeq v)) (stage4Rounds p)).bind
            fun precomp ↦ (competeLoopProtocol p hKbg Msg).run G
              (fun v ↦ (precomp v, initVal v)) p.TLoop)
        {rawSeq | SeqSpreadGood G hconn p cl rawSeq} {out | ¬ GoodOut out}
        (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ (-((c : ℝ) + 5)))
        (fun rawSeq _ hseq ↦ hstep34 cl hcl rawSeq hseq)
      have hc : ({rawSeq | SeqSpreadGood G hconn p cl rawSeq} : Set _)ᶜ =
          {rawSeq | ¬ SeqSpreadGood G hconn p cl rawSeq} := rfl
      rw [hc] at hb
      have h3 := seqSpreadGood_whp hconn h hcardV hD hα hS hKf hcl
      linarith only [hb, h3]
    have htot := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      ((stages1to2Protocol p hB hTfine hTbg).run G (fun _ ↦ ()) (stages1to2Rounds p))
      (fun cl ↦
        (Cslib.Probability.PMF.pi fun _ : V ↦
          Cslib.Probability.PMF.pi fun _ : Fin p.QSeq ↦ fineStepPMF p hS hKf).bind
        fun rawSeq ↦
          ((stage4Protocol p).run G (fun v ↦ (cl v, rawSeq v)) (stage4Rounds p)).bind
            fun precomp ↦ (competeLoopProtocol p hKbg Msg).run G
              (fun v ↦ (precomp v, initVal v)) p.TLoop)
      {cl | ClusteringsGood G p cl} {out | ¬ GoodOut out}
      (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) ^ (-((c : ℝ) + 5)))
      (fun cl _ hcl ↦ hstep234 cl hcl)
    have hc : ({cl | ClusteringsGood G p cl} : Set _)ᶜ = {cl | ¬ ClusteringsGood G p cl} := rfl
    rw [hc] at htot
    have h12 := stages1to2Protocol_correct_whp hconn h hcardV hD hB hTfine hTbg
    have h4n : 4 * (n : ℝ) ^ (-((c : ℝ) + 5)) ≤ (n : ℝ) ^ (-(c : ℝ)) := by
      have hsplit : (n : ℝ) ^ (-((c : ℝ) + 5)) = (n : ℝ) ^ (-(5 : ℝ)) * (n : ℝ) ^ (-(c : ℝ)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      have h4le : 4 * (n : ℝ) ^ (-(5 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (le_of_lt hn_pos), mul_inv_le_iff₀ (by positivity), one_mul,
          show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hn
        have hpow : (2 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) ^ (5 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hn2 5
        linarith only [hpow, show (4 : ℝ) ≤ (2 : ℝ) ^ (5 : ℕ) by norm_num]
      nlinarith only [h4le, show (0 : ℝ) ≤ (n : ℝ) ^ (-(c : ℝ)) by positivity]
    linarith only [htot, h12, h4n]
  · -- Empty `S` (`∀ v, initVal v = none`): deterministic soundness gives `0` failure!
    have hnone : ∀ v, initVal v = none := fun v ↦ by
      cases hv : initVal v with
      | none => rfl
      | some m =>
        exfalso
        exact hSne ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hv]⟩⟩
    have hzero : ∀ precomp : V → PrecompNodeInfo p,
        (((competeLoopProtocol p hKbg Msg).run G (fun v ↦ (precomp v, initVal v))
            p.TLoop).toOuterMeasure {out | ¬ GoodOut out}).toReal = 0 := fun precomp ↦ by
      have h0 : ((competeLoopProtocol p hKbg Msg).run G (fun v ↦ (precomp v, initVal v))
          p.TLoop).toOuterMeasure {out | ¬ GoodOut out} = 0 := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_eq_zero_iff.mpr fun out ↦ ?_
        by_cases hsupp : out ∈ ((competeLoopProtocol p hKbg Msg).run G
            (fun v ↦ (precomp v, initVal v)) p.TLoop).support
        · rw [RadioProtocol.run_eq_map_runState, PMF.mem_support_map_iff] at hsupp
          rcases hsupp with ⟨cfg, hcfg, rfl⟩
          have hsnd := (competeLoop_state_invariants G p hKbg htBg_pos
            (fun v ↦ (precomp v, initVal v)) p.TLoop cfg hcfg).2.2.2.1
          have hgood : GoodOut (fun v ↦ (competeLoopProtocol p hKbg Msg).output (cfg v)) := by
            refine ⟨fun v m hm ↦ ?_, fun v u ↦ by rw [hnone u]; exact optLe_none _⟩
            dsimp only at hm
            rw [competeLoopProtocol_output] at hm
            exact hsnd v m hm
          simp [hgood]
        · have hz : (competeLoopProtocol p hKbg Msg).run G
              (fun v ↦ (precomp v, initVal v)) p.TLoop out = 0 := by
            simpa [PMF.mem_support_iff] using hsupp
          simp [hz]
      rw [h0, ENNReal.toReal_zero]
    have h0 :
        ((((stages1to2Protocol p hB hTfine hTbg).run G (fun _ ↦ ()) (stages1to2Rounds p)).bind
          fun cl ↦
            ((Cslib.Probability.PMF.pi fun _ : V ↦
                Cslib.Probability.PMF.pi fun _ : Fin p.QSeq ↦ fineStepPMF p hS hKf)).bind
              fun rawSeq ↦
                ((stage4Protocol p).run G (fun v ↦ (cl v, rawSeq v)) (stage4Rounds p)).bind
                  fun precomp ↦
                    (competeLoopProtocol p hKbg Msg).run G
                      (fun v ↦ (precomp v, initVal v)) p.TLoop).toOuterMeasure
          {out | ¬ GoodOut out}).toReal = 0 :=
      proto_bind_toReal_eq_zero _ _ _ fun cl ↦
        proto_bind_toReal_eq_zero _ _ _ fun rawSeq ↦
          proto_bind_toReal_eq_zero _ _ _ fun precomp ↦ hzero precomp
    exact (le_of_eq h0).trans (by positivity)

end LargeDiamCompete

section SmallDiamAndUnifiedCompete

/-- Internal decay-reliability exponent for `smallDiamCompeteProtocol`. -/
def smallDiamCSub (c : ℕ) : ℕ := c + 20 + 3 * Nat.clog 2 (c + 12)

/-- Logarithmic scale parameter `L = clog 2 n + 2` for `smallDiamCompeteProtocol`. -/
def smallDiamL (n : ℕ) : ℕ := Nat.clog 2 n + 2

/-- Pivot repetition count `K_piv = (c + 3) * L` for `smallDiamCompeteProtocol`. -/
def smallDiamK (n c : ℕ) : ℕ := (c + 3) * smallDiamL n

/-- Bit length `B = (c_sub + 4) * L` for `smallDiamCompeteProtocol`. -/
def smallDiamB (n c : ℕ) : ℕ := (smallDiamCSub c + 4) * smallDiamL n

/-- Decay repetition count `R = 16 * (c_sub + 1) * L` for `smallDiamCompeteProtocol`. -/
def smallDiamR (n c : ℕ) : ℕ := 16 * (smallDiamCSub c + 1) * smallDiamL n

/-- Total round count of `smallDiamCompeteProtocol`. -/
def smallDiamCompeteRounds (n D c : ℕ) : ℕ :=
  smallDiamMaxRounds (smallDiamK n c) (smallDiamB n c) D (smallDiamR n c) (smallDiamL n)

/-- Parameterized small-diameter / large-`|S|` `Compete(S)` protocol. -/
noncomputable def smallDiamCompeteProtocol (n D c : ℕ) (Msg : Type*) [LinearOrder Msg] :=
  smallDiamMaxProtocol (smallDiamB n c) D (smallDiamR n c) (smallDiamL n) Msg

/-- Explicit round bound: `smallDiamCompeteRounds n D c ≤ (uBase n c) ^ 4 * D` for `1 ≤ D`. -/
theorem smallDiamCompeteRounds_le {n D c : ℕ} (hD : 1 ≤ D) :
    smallDiamCompeteRounds n D c ≤ (uBase n c) ^ 4 * D := by
  have hc_log : Nat.clog 2 (c + 12) ≤ c + 12 := by
    have hlt : 2 ^ (Nat.clog 2 (c + 12) - 1) < c + 12 :=
      Nat.pow_pred_clog_lt_self (b := 2) (x := c + 12) (by omega)
    have hpow : Nat.clog 2 (c + 12) - 1 < 2 ^ (Nat.clog 2 (c + 12) - 1) := Nat.lt_two_pow_self
    omega
  have hcsub : smallDiamCSub c ≤ 4 * (c + 15) := by unfold smallDiamCSub; omega
  have hL2 : 2 ≤ smallDiamL n := by unfold smallDiamL; omega
  have hK : smallDiamK n c ≤ (c + 15) * smallDiamL n := by
    unfold smallDiamK; exact Nat.mul_le_mul_right _ (by omega)
  have hB : smallDiamB n c + 1 ≤ 5 * (c + 15) * smallDiamL n := by
    unfold smallDiamB; nlinarith only [hcsub, hL2]
  have hR : smallDiamR n c ≤ 80 * (c + 15) * smallDiamL n := by
    unfold smallDiamR; nlinarith only [hcsub, hL2]
  have hprod : smallDiamCompeteRounds n D c ≤ 1000 * (c + 15) ^ 3 * (smallDiamL n) ^ 4 * D := by
    rw [smallDiamCompeteRounds, smallDiamMaxRounds_eq, smallDiamIterRounds_eq]
    have h1 : 1 ≤ (smallDiamB n c + 1) * D * (smallDiamR n c * smallDiamL n) := by
      have hR1 : 1 ≤ smallDiamR n c := by unfold smallDiamR; nlinarith only [hL2]
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by omega)) (Nat.mul_pos hR1 (by omega))
    have h2 : 1 + (smallDiamB n c + 1) * D * (smallDiamR n c * smallDiamL n) ≤
        2 * ((smallDiamB n c + 1) * D * (smallDiamR n c * smallDiamL n)) := by omega
    have h3 : (smallDiamB n c + 1) * (smallDiamR n c * smallDiamL n) ≤
        400 * (c + 15) ^ 2 * (smallDiamL n) ^ 3 := by
      have hmul := Nat.mul_le_mul hB (Nat.mul_le_mul_right (smallDiamL n) hR)
      calc (smallDiamB n c + 1) * (smallDiamR n c * smallDiamL n)
          ≤ (5 * (c + 15) * smallDiamL n) * (80 * (c + 15) * smallDiamL n * smallDiamL n) := hmul
        _ = 400 * (c + 15) ^ 2 * (smallDiamL n) ^ 3 := by ring
    have hrew : 1 + smallDiamB n c * (D * (smallDiamR n c * smallDiamL n)) +
          D * (smallDiamR n c * smallDiamL n) =
        1 + (smallDiamB n c + 1) * D * (smallDiamR n c * smallDiamL n) := by ring
    rw [hrew]
    calc smallDiamK n c * (1 + (smallDiamB n c + 1) * D * (smallDiamR n c * smallDiamL n))
        ≤ ((c + 15) * smallDiamL n) *
            (2 * ((smallDiamB n c + 1) * D * (smallDiamR n c * smallDiamL n))) :=
          Nat.mul_le_mul hK h2
      _ = 2 * ((c + 15) * smallDiamL n) *
            ((smallDiamB n c + 1) * (smallDiamR n c * smallDiamL n)) * D := by ring
      _ ≤ 2 * ((c + 15) * smallDiamL n) * (400 * (c + 15) ^ 2 * (smallDiamL n) ^ 3) * D := by
          gcongr
      _ = 800 * (c + 15) ^ 3 * (smallDiamL n) ^ 4 * D := by ring
      _ ≤ 1000 * (c + 15) ^ 3 * (smallDiamL n) ^ 4 * D := by gcongr; norm_num
  have hu : 1000 * (c + 15) ^ 3 * (smallDiamL n) ^ 4 ≤ (uBase n c) ^ 4 := by
    rw [uBase_eq]
    change 1000 * (c + 15) ^ 3 * (smallDiamL n) ^ 4 ≤ (200 * (c + 15) * smallDiamL n) ^ 4
    have hpow : (200 * (c + 15) * smallDiamL n) ^ 4 =
        200 ^ 4 * (c + 15) * (c + 15) ^ 3 * (smallDiamL n) ^ 4 := by ring
    rw [hpow]
    have h1000 : 1000 ≤ 200 ^ 4 * (c + 15) := by
      have : 1 ≤ c + 15 := by omega
      nlinarith
    have := Nat.mul_le_mul_right ((c + 15) ^ 3 * (smallDiamL n) ^ 4) h1000
    linarith
  exact hprod.trans (Nat.mul_le_mul_right D hu)

/-- **Small-Diameter `Compete(S)` Correctness Theorem**: on any connected `n`-vertex graph (`n ≥ 2`)
with `∀ u v, G.dist u v ≤ D` and `D ≤ n`, `smallDiamCompeteProtocol` succeeds with failure
probability at most `n ^ (-c)`. -/
theorem smallDiamCompeteProtocol_correct_whp {V Msg : Type*} [Fintype V] [LinearOrder Msg]
    {G : SimpleGraph V} (hconn : G.Connected) {n D c : ℕ} (hn : 2 ≤ n)
    (hcardV : Fintype.card V = n) (hdiam : ∀ u v : V, G.dist u v ≤ D) (hD_le : D ≤ n)
    (initVal : V → Option Msg) :
    (((smallDiamCompeteProtocol n D c Msg).run G initVal
        (smallDiamCompeteRounds n D c)).toOuterMeasure
      {out | ¬ ((∀ v m, out v = some m → ∃ u, initVal u = some m) ∧
        (∀ v u, optLe (initVal u) (out v)))}).toReal ≤
      (n : ℝ) ^ (-(c : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hL2 : 2 ≤ smallDiamL n := by unfold smallDiamL; omega
  have hL_le_2n : smallDiamL n ≤ 2 * n := by
    unfold smallDiamL
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (b := 2) (by omega)
    have hpow : Nat.clog 2 n - 1 < 2 ^ (Nat.clog 2 n - 1) := Nat.lt_two_pow_self
    omega
  have h2L_ge : 4 * n ≤ 2 ^ smallDiamL n := by
    unfold smallDiamL
    rw [pow_add]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) n
    omega
  have hcard_pow : Fintype.card V ≤ 2 ^ smallDiamL n := by rw [hcardV]; omega
  have hR_pos : 0 < smallDiamR n c := by unfold smallDiamR; positivity
  have hR_cond : 16 * ((smallDiamCSub c : ℝ) + 1) * Real.log (Fintype.card V) ≤
      (smallDiamR n c : ℝ) := by
    rw [hcardV, smallDiamR, smallDiamL]; push_cast
    have hlog := real_log_le_L n hn
    push_cast at hlog
    have h1 : 0 ≤ 16 * ((smallDiamCSub c : ℝ) + 1) := by positivity
    nlinarith only [hlog, h1]
  have hcore := smallDiamMaxProtocol_correct_whp hconn (hcardV ▸ hn) hdiam (by omega) hR_pos
    hcard_pow hR_cond initVal (K_piv := smallDiamK n c) (B := smallDiamB n c)
  rw [hcardV] at hcore
  have h2invL : (2 : ℝ) ^ (-(smallDiamL n : ℝ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, Real.rpow_neg_one]
    exact inv_anti₀ hn_pos (by exact_mod_cast (by omega : n ≤ 2 ^ smallDiamL n))
  have h2invL_4 : (2 : ℝ) ^ (-(smallDiamL n : ℝ)) ≤ (4 * (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (by exact_mod_cast h2L_ge)
  -- Term 1: `(1/2) ^ K_piv * n ≤ (1/2) * n ^ (-c)`:
  have hterm1 : (1 / 2 : ℝ) ^ smallDiamK n c * (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
    have hpow : (1 / 2 : ℝ) ^ smallDiamK n c = ((2 : ℝ) ^ (-(smallDiamL n : ℝ))) ^ (c + 3) := by
      unfold smallDiamK
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [hpow]
    have hle1 : ((2 : ℝ) ^ (-(smallDiamL n : ℝ))) ^ (c + 3) ≤
        ((4 * (n : ℝ))⁻¹) ^ (c + 3) := pow_le_pow_left₀ (by positivity) h2invL_4 _
    have hle2 : ((4 * (n : ℝ))⁻¹) ^ (c + 3) * (n : ℝ) =
        (4 : ℝ)⁻¹ ^ (c + 3) * (n : ℝ) ^ (-((c : ℝ) + 2)) := by
      rw [mul_inv, mul_pow, mul_assoc,
        show ((n : ℝ)⁻¹) ^ (c + 3) * (n : ℝ) = ((n : ℝ)⁻¹) ^ (c + 2) by
          rw [pow_succ, mul_assoc, inv_mul_cancel₀ (ne_of_gt hn_pos), mul_one],
        inv_pow (n : ℝ), ← Real.rpow_natCast (n : ℝ) (c + 2), ← Real.rpow_neg (le_of_lt hn_pos)]
      push_cast; rfl
    have h4le : (4 : ℝ)⁻¹ ^ (c + 3) ≤ (1 / 2 : ℝ) := by
      have h1 : (4 : ℝ)⁻¹ ^ (c + 3) ≤ (4 : ℝ)⁻¹ ^ (1 : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at h1; linarith
    have hn_mon : (n : ℝ) ^ (-((c : ℝ) + 2)) ≤ (n : ℝ) ^ (-(c : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc ((2 : ℝ) ^ (-(smallDiamL n : ℝ))) ^ (c + 3) * (n : ℝ)
        ≤ ((4 * (n : ℝ))⁻¹) ^ (c + 3) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = (4 : ℝ)⁻¹ ^ (c + 3) * (n : ℝ) ^ (-((c : ℝ) + 2)) := hle2
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) :=
          mul_le_mul h4le hn_mon (by positivity) (by norm_num)
  -- Term 2: `((K_piv + 1)^2 * (n + 1)) * (n^2 * 2^(-B) + (B + 1) * D * n^(-c_sub)) ≤ n^(-c) / 2`:
  have h2B : (n : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (-(smallDiamB n c : ℝ)) ≤
      (n : ℝ) ^ (-(smallDiamCSub c : ℝ)) := by
    have hpow : (2 : ℝ) ^ (-(smallDiamB n c : ℝ)) =
        ((2 : ℝ) ^ (-(smallDiamL n : ℝ))) ^ (smallDiamCSub c + 4) := by
      unfold smallDiamB
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [hpow]
    have hle1 : ((2 : ℝ) ^ (-(smallDiamL n : ℝ))) ^ (smallDiamCSub c + 4) ≤
        ((n : ℝ) ^ (-(1 : ℝ))) ^ (smallDiamCSub c + 4) :=
      pow_le_pow_left₀ (by positivity) h2invL _
    have hle2 : ((n : ℝ) ^ (-(1 : ℝ))) ^ (smallDiamCSub c + 4) =
        (n : ℝ) ^ (-((smallDiamCSub c : ℝ) + 4)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; congr 1; push_cast; ring
    have hmul : (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-((smallDiamCSub c : ℝ) + 4)) =
        (n : ℝ) ^ (-((smallDiamCSub c : ℝ) + 2)) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
    have hmon : (n : ℝ) ^ (-((smallDiamCSub c : ℝ) + 2)) ≤ (n : ℝ) ^ (-(smallDiamCSub c : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc (n : ℝ) ^ (2 : ℕ) * ((2 : ℝ) ^ (-(smallDiamL n : ℝ))) ^ (smallDiamCSub c + 4)
        ≤ (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (-((smallDiamCSub c : ℝ) + 4)) := by
          rw [← hle2]; exact mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (n : ℝ) ^ (-((smallDiamCSub c : ℝ) + 2)) := hmul
      _ ≤ (n : ℝ) ^ (-(smallDiamCSub c : ℝ)) := hmon
  have hterm2 :
      ((smallDiamK n c : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
        ((n : ℝ) ^ 2 * (2 : ℝ) ^ (-(smallDiamB n c : ℝ)) +
          ((smallDiamB n c : ℝ) + 1) * (D : ℝ) * (n : ℝ) ^ (-(smallDiamCSub c : ℝ))) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) := by
    have hc_log : Nat.clog 2 (c + 12) ≤ c + 12 := by
      have hlt : 2 ^ (Nat.clog 2 (c + 12) - 1) < c + 12 :=
        Nat.pow_pred_clog_lt_self (b := 2) (x := c + 12) (by omega)
      have hpow : Nat.clog 2 (c + 12) - 1 < 2 ^ (Nat.clog 2 (c + 12) - 1) := Nat.lt_two_pow_self
      omega
    have hK_le : smallDiamK n c + 1 ≤ 2 * (c + 12) * smallDiamL n := by
      unfold smallDiamK; nlinarith only [hL2]
    have hB_le : smallDiamB n c + 1 ≤ 8 * (c + 12) * smallDiamL n := by
      unfold smallDiamB smallDiamCSub; nlinarith only [hc_log, hL2]
    have hcoeff_nat : (smallDiamK n c + 1) ^ 2 * (n + 1) * (1 + (smallDiamB n c + 1) * D) ≤
        n ^ (19 + 3 * Nat.clog 2 (c + 12)) := by
      have hn1_le : n + 1 ≤ 2 * n := by omega
      have hB2 : 1 + (smallDiamB n c + 1) * D ≤ 17 * (c + 12) * n ^ 2 := by
        have h1 : (smallDiamB n c + 1) * D ≤ (8 * (c + 12) * (2 * n)) * n :=
          Nat.mul_le_mul (hB_le.trans (Nat.mul_le_mul_left _ hL_le_2n)) hD_le
        have h2 : 1 ≤ (c + 12) * n ^ 2 := by nlinarith only [hn]
        nlinarith only [h1, h2]
      have hK2 : (smallDiamK n c + 1) ^ 2 ≤ 16 * (c + 12) ^ 2 * n ^ 2 := by
        have h1 : smallDiamK n c + 1 ≤ 4 * (c + 12) * n := by
          have := hK_le.trans (Nat.mul_le_mul_left _ hL_le_2n); linarith
        have h2 := Nat.mul_le_mul h1 h1
        linarith [show (4 * (c + 12) * n) * (4 * (c + 12) * n) =
          16 * (c + 12) ^ 2 * n ^ 2 by ring, sq (smallDiamK n c + 1)]
      have hclog_pow : c + 12 ≤ 2 ^ Nat.clog 2 (c + 12) := Nat.le_pow_clog (by norm_num) (c + 12)
      have hcube : (c + 12) ^ 3 ≤ 2 ^ (3 * Nat.clog 2 (c + 12)) := by
        calc (c + 12) ^ 3 ≤ (2 ^ Nat.clog 2 (c + 12)) ^ 3 := Nat.pow_le_pow_left hclog_pow 3
          _ = 2 ^ (Nat.clog 2 (c + 12) * 3) := (pow_mul 2 _ 3).symm
          _ = 2 ^ (3 * Nat.clog 2 (c + 12)) := by rw [mul_comm]
      have h544 : 544 ≤ 2 ^ 14 := by norm_num
      calc (smallDiamK n c + 1) ^ 2 * (n + 1) * (1 + (smallDiamB n c + 1) * D)
          ≤ (16 * (c + 12) ^ 2 * n ^ 2) * (2 * n) * (17 * (c + 12) * n ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul hK2 hn1_le) hB2
        _ = 544 * (c + 12) ^ 3 * n ^ 5 := by ring
        _ ≤ 2 ^ 14 * 2 ^ (3 * Nat.clog 2 (c + 12)) * n ^ 5 := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h544 hcube)
        _ = 2 ^ (14 + 3 * Nat.clog 2 (c + 12)) * n ^ 5 := by rw [← pow_add]
        _ ≤ n ^ (14 + 3 * Nat.clog 2 (c + 12)) * n ^ 5 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
        _ = n ^ (19 + 3 * Nat.clog 2 (c + 12)) := by rw [← pow_add]; congr 1; omega
    have hcoeff_R : ((smallDiamK n c : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
          (1 + ((smallDiamB n c : ℝ) + 1) * (D : ℝ)) ≤
        (n : ℝ) ^ ((19 + 3 * Nat.clog 2 (c + 12) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hcoeff_nat
    have hfac : (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(smallDiamB n c : ℝ)) +
          ((smallDiamB n c : ℝ) + 1) * (D : ℝ) * (n : ℝ) ^ (-(smallDiamCSub c : ℝ)) ≤
        (1 + ((smallDiamB n c : ℝ) + 1) * (D : ℝ)) * (n : ℝ) ^ (-(smallDiamCSub c : ℝ)) := by
      linarith only [h2B]
    have hinv_le : (n : ℝ) ^ (-(1 : ℝ)) ≤ (1 / 2 : ℝ) := by
      rw [Real.rpow_neg_one]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hn)
    calc ((smallDiamK n c : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
            ((n : ℝ) ^ 2 * (2 : ℝ) ^ (-(smallDiamB n c : ℝ)) +
              ((smallDiamB n c : ℝ) + 1) * (D : ℝ) * (n : ℝ) ^ (-(smallDiamCSub c : ℝ)))
        ≤ ((smallDiamK n c : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
            ((1 + ((smallDiamB n c : ℝ) + 1) * (D : ℝ)) * (n : ℝ) ^ (-(smallDiamCSub c : ℝ))) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (((smallDiamK n c : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) *
            (1 + ((smallDiamB n c : ℝ) + 1) * (D : ℝ))) * (n : ℝ) ^ (-(smallDiamCSub c : ℝ)) := by
          ring
      _ ≤ (n : ℝ) ^ ((19 + 3 * Nat.clog 2 (c + 12) : ℕ) : ℝ) *
            (n : ℝ) ^ (-(smallDiamCSub c : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_R (by positivity)
      _ = (n : ℝ) ^ (((19 + 3 * Nat.clog 2 (c + 12) : ℕ) : ℝ) + -(smallDiamCSub c : ℝ)) :=
          (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ (-(1 : ℝ) + -(c : ℝ)) := by
          congr 1; unfold smallDiamCSub; push_cast; ring
      _ = (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-(c : ℝ)) := Real.rpow_add hn_pos _ _
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-(c : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
  exact hcore.trans (by linarith only [hterm1, hterm2])

/-- **Unified `Compete(S)` Protocol Existence Theorem**:
For all `n ≥ 2`, `1 ≤ D ≤ n`, `α`, `c`, `sBound`, and any linearly ordered message type `Msg`,
there exists a concrete radio-network protocol `P` and round count `T` (depending only on
`(n, D, α, c, sBound)`) such that:
1. `T ≤ (10^8 * max 1 ⌈log_D (min α n)⌉ + 2) * D + 2 * sBound * D^0.125 + (uBase n c)^404 + 6`
   (i.e. `O(D * max 1 (log_D α) + sBound * D^0.125 + log^{O(1)} n)` for fixed `c`);
2. On EVERY connected `n`-vertex graph `G` of diameter `D` and independence number `≤ α`, and EVERY
   input `initVal` with at most `sBound` active candidates, `P` informs every node of the global
   maximum message (with zero fabricated messages) with failure probability at most `n ^ (-c)`. -/
theorem exists_competeProtocol_whp.{u} (Msg : Type u) [LinearOrder Msg]
    (n D α c sBound : ℕ) (hn : 2 ≤ n) (hD1 : 1 ≤ D) (hD_le : D ≤ n) :
    ∃ (S : Type u) (R : Type) (M : Type u) (_ : Finite R)
      (P : RadioProtocol (Option Msg) S R M (Option Msg)) (T : ℕ),
      (T : ℝ) ≤
        (10 ^ 8 * (max 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ))) : ℝ) + 2) * (D : ℝ) +
          2 * (sBound : ℝ) * (D : ℝ) ^ (0.125 : ℝ) + (uBase n c : ℝ) ^ (404 : ℕ) + 6 ∧
      ∀ {V : Type*} [Fintype V] {G : SimpleGraph V}, G.Connected →
        Fintype.card V = n → G.diam = D → G.indepNum ≤ α →
        ∀ (initVal : V → Option Msg),
          (Finset.univ.filter fun v ↦ (initVal v).isSome = true).card ≤ sBound →
          ((P.run G initVal T).toOuterMeasure
            {out | ¬ ((∀ v m, out v = some m → ∃ u, initVal u = some m) ∧
              (∀ v u, optLe (initVal u) (out v)))}).toReal ≤
            (n : ℝ) ^ (-(c : ℝ)) := by
  by_cases hreg : competeLargeDiamThresh n c ≤ D ∧ sBound ^ 100 ≤ D ^ 92
  · -- Large-diameter / small-`|S|` regime: use `competeLargeDiamProtocol`!
    have hL : LargeDiamRegime n D c sBound := ⟨hreg.1, hreg.2, hn, hD_le⟩
    let p := mkCompeteParams n D α c sBound
    rcases mkCompeteParams_valid (α := α) hL with ⟨hS, hKf, hKbg, hB, hTfine, hTbg⟩
    refine ⟨_, _, _, inferInstance,
      competeLargeDiamProtocol p hS hKf hKbg hB hTfine hTbg Msg,
      competeLargeDiamRounds p, ?_, ?_⟩
    · have hbd := competeLargeDiamRounds_le (α := α) hL
      have hu0 : (0 : ℝ) ≤ (uBase n c : ℝ) ^ (404 : ℕ) := by positivity
      linarith only [hbd, hu0]
    · intro V _ G hconn hcardV hD hα initVal hScard
      exact competeLargeDiamProtocol_correct_whp hconn hL hcardV hD hα hS hKf hKbg hB hTfine hTbg
        initVal hScard
  · -- Complementary regime (`D < competeLargeDiamThresh n c ∨ D ^ 92 < sBound ^ 100`):
    -- use `smallDiamCompeteProtocol`!
    refine ⟨_, _, _, inferInstance,
      smallDiamCompeteProtocol n D c Msg,
      smallDiamCompeteRounds n D c, ?_, ?_⟩
    · have hsr : (smallDiamCompeteRounds n D c : ℝ) ≤ (uBase n c : ℝ) ^ (4 : ℕ) * (D : ℝ) := by
        exact_mod_cast smallDiamCompeteRounds_le (n := n) (D := D) (c := c) hD1
      have hterm1_nn : 0 ≤
          (10 ^ 8 * (max 1 (Nat.ceil (Real.logb (D : ℝ) ((min α n : ℕ) : ℝ))) : ℝ) + 2) *
            (D : ℝ) := by positivity
      have hterm2_nn : 0 ≤ 2 * (sBound : ℝ) * (D : ℝ) ^ (0.125 : ℝ) := by positivity
      have hterm3_nn : (0 : ℝ) ≤ (uBase n c : ℝ) ^ (404 : ℕ) := by positivity
      by_cases hD_sm : D < competeLargeDiamThresh n c
      · -- Sub-regime A: `D ≤ (uBase n c) ^ 400`, so `(uBase n c) ^ 4 * D ≤ (uBase n c) ^ 404`!
        have hD_le_u : (D : ℝ) ≤ (uBase n c : ℝ) ^ (400 : ℕ) := by
          rw [competeLargeDiamThresh_eq] at hD_sm
          exact_mod_cast (by omega : D ≤ (uBase n c) ^ 400)
        have hmul : (uBase n c : ℝ) ^ (4 : ℕ) * (D : ℝ) ≤ (uBase n c : ℝ) ^ (404 : ℕ) := by
          calc (uBase n c : ℝ) ^ (4 : ℕ) * (D : ℝ)
              ≤ (uBase n c : ℝ) ^ (4 : ℕ) * (uBase n c : ℝ) ^ (400 : ℕ) :=
                mul_le_mul_of_nonneg_left hD_le_u (by positivity)
            _ = (uBase n c : ℝ) ^ (404 : ℕ) := by rw [← pow_add]
        linarith only [hsr, hmul, hterm1_nn, hterm2_nn]
      · -- Sub-regime B: `competeLargeDiamThresh n c ≤ D` and `D ^ 92 < sBound ^ 100`!
        have hD_ge : competeLargeDiamThresh n c ≤ D := Nat.le_of_not_lt hD_sm
        have hS_gt : D ^ 92 < sBound ^ 100 := by
          by_contra hle; exact hreg ⟨hD_ge, Nat.le_of_not_lt hle⟩
        have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
        have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
        have hu4_le : (uBase n c : ℝ) ^ (4 : ℕ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
          have h1 : (uBase n c : ℝ) ^ (400 : ℕ) ≤ (D : ℝ) := by
            rw [competeLargeDiamThresh_eq] at hD_ge
            exact_mod_cast hD_ge
          have hrp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
          rw [← Real.rpow_natCast (uBase n c : ℝ) 400, ← Real.rpow_mul (Nat.cast_nonneg _)] at hrp
          have h4eq : ((400 : ℕ) : ℝ) * (1 / 100 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
          have h01eq : (1 / 100 : ℝ) = (0.01 : ℝ) := by norm_num
          rwa [h4eq, Real.rpow_natCast, h01eq] at hrp
        have hD92_le : (D : ℝ) ^ (0.92 : ℝ) ≤ (sBound : ℝ) := by
          have h1 : (D : ℝ) ^ (92 : ℕ) ≤ (sBound : ℝ) ^ (100 : ℕ) := by
            exact_mod_cast le_of_lt hS_gt
          have hrp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
          rw [← Real.rpow_natCast (D : ℝ) 92, ← Real.rpow_mul (le_of_lt hDpos),
            ← Real.rpow_natCast (sBound : ℝ) 100, ← Real.rpow_mul (Nat.cast_nonneg _)] at hrp
          have h92 : ((92 : ℕ) : ℝ) * (1 / 100 : ℝ) = (0.92 : ℝ) := by norm_num
          have h100 : ((100 : ℕ) : ℝ) * (1 / 100 : ℝ) = 1 := by norm_num
          rwa [h92, h100, Real.rpow_one] at hrp
        have hmul : (uBase n c : ℝ) ^ (4 : ℕ) * (D : ℝ) ≤
            (sBound : ℝ) * (D : ℝ) ^ (0.125 : ℝ) := by
          have hprod1 : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) = (D : ℝ) ^ (1.01 : ℝ) := by
            conv_lhs => arg 2; rw [← Real.rpow_one (D : ℝ)]
            rw [← Real.rpow_add hDpos]; norm_num
          have hprod2 : (D : ℝ) ^ (1.01 : ℝ) ≤ (D : ℝ) ^ (1.045 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hD1R (by norm_num)
          have hprod3 : (D : ℝ) ^ (1.045 : ℝ) = (D : ℝ) ^ (0.92 : ℝ) * (D : ℝ) ^ (0.125 : ℝ) := by
            rw [← Real.rpow_add hDpos]; norm_num
          calc (uBase n c : ℝ) ^ (4 : ℕ) * (D : ℝ)
              ≤ (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) :=
                mul_le_mul_of_nonneg_right hu4_le (le_of_lt hDpos)
            _ = (D : ℝ) ^ (1.01 : ℝ) := hprod1
            _ ≤ (D : ℝ) ^ (1.045 : ℝ) := hprod2
            _ = (D : ℝ) ^ (0.92 : ℝ) * (D : ℝ) ^ (0.125 : ℝ) := hprod3
            _ ≤ (sBound : ℝ) * (D : ℝ) ^ (0.125 : ℝ) :=
                mul_le_mul_of_nonneg_right hD92_le (by positivity)
        have hsD_nn : 0 ≤ (sBound : ℝ) * (D : ℝ) ^ (0.125 : ℝ) := by positivity
        linarith only [hsr, hmul, hsD_nn, hterm1_nn, hterm3_nn]
    · intro V _ G hconn hcardV hD _ initVal _
      have hdiam : ∀ u v : V, G.dist u v ≤ D := fun u v ↦ by
        rw [← hD]; exact dist_le_diam_of_connected hconn u v
      exact smallDiamCompeteProtocol_correct_whp hconn hn hcardV hdiam hD_le initVal

end SmallDiamAndUnifiedCompete

end Papers.arxiv_2303_16832
