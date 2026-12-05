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

public import Papers.arxiv_2303_16832.CompeteClusterPool
public import Papers.arxiv_2303_16832.RadioMIS

import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Precomputation Pipeline (Stages 1–4) for Large-Diameter `Compete(S)`

This module assembles the complete distributed precomputation pipeline of **Algorithm `alg:CC`**
(Steps 1–7) and **Algorithm `alg:C-B`** (Steps 1–2) in `arXiv:2303.16832`:

* **Stage 1 (`misPrecompProtocol`)**: `radioMISProtocol` computing an MIS `M` in `O(log^3 n)`
  rounds.
* **Stage 2a (`coarsePrecompProtocol`)**: coarse clustering `Partition(D^{-0.5}, M)` + schedule.
* **Stage 2b (`finePrecompProtocol`)**: `K_fine` independent fine clusterings + schedules at every
  scale `j ∈ scaleRange D`, widened to `TMax`.
* **Stage 2c (`bgPrecompProtocol`)**: `K_bg` independent background clusterings + schedules
  (`β = D^{-0.1}`), widened to `TMax`.
* **Stage 3 (`stage3Protocol`, `1` round)**: each node samples an independent `Q_seq`-length
  sequence of fine clusterings `(j, k) ~ fineStepPMF`.
* **Stage 4 (`stage4Protocol`)**: `downwardICPProtocol` disseminates each coarse center's sampled
  sequence to all interior nodes of its coarse cluster while preserving `(cl, rawSeq)` untouched.

We prove `competePrecompRounds_le_D` (total precomputation takes `≤ D` rounds under
`LargeDiamRegime`), `stages1to2Protocol_correct_whp` (`ClusteringsGood` holds w.h.p.), and
`stage4Protocol_correct_whp` (`DissemGood` holds w.h.p. conditioned on any `ClusteringsGood`
clustering and any sampled `rawSeq`).
-/

public section

namespace Papers.arxiv_2303_16832

open Finset Set
open scoped ENNReal

section PrecompStructuresAndStages

/-- Deterministic enumeration of the finite scale set `scaleRange D`. -/
noncomputable def scaleAt (D : ℕ) (idx : Fin (scaleRange D).card) : ℕ :=
  ((scaleRange D).orderEmbOfFin rfl) idx

theorem scaleAt_mem (D : ℕ) (idx : Fin (scaleRange D).card) :
    scaleAt D idx ∈ scaleRange D :=
  Finset.orderEmbOfFin_mem (scaleRange D) rfl idx

/-- Bijection between `Fin (scaleRange D).card` and the subtype `scaleRange D`. -/
noncomputable def scaleAtEquiv (D : ℕ) : Fin (scaleRange D).card ≃ scaleRange D :=
  Equiv.ofBijective (fun idx ↦ ⟨scaleAt D idx, scaleAt_mem D idx⟩)
    ⟨fun _ _ hab ↦ ((scaleRange D).orderEmbOfFin rfl).injective (congrArg Subtype.val hab),
     fun ⟨j, hj⟩ ↦ by
       have hmem : j ∈ Set.range ((scaleRange D).orderEmbOfFin rfl) := by
         rw [Finset.range_orderEmbOfFin]; exact hj
       rcases hmem with ⟨idx, hidx⟩
       exact ⟨idx, Subtype.ext hidx⟩⟩

theorem scaleAtEquiv_apply_val (D : ℕ) (idx : Fin (scaleRange D).card) :
    (scaleAtEquiv D idx).1 = scaleAt D idx := by
  rfl

/-- All clustering and gathering-tree schedule tables computed in Stages 1–2c at a node. -/
structure PrecompClusterings (p : CompeteParams) where
  /-- Whether this node belongs to the Stage 1 MIS `M`. -/
  inMIS : Bool
  /-- Coarse clustering and schedule (`β = D^{-0.5}`, depth cap `TCoarse`). -/
  coarseSched : ScheduleNodeInfo p.TCoarse p.B
  /-- Fine clustering and schedule pool indexed by `(j ∈ scaleRange D, k : Fin K_fine)`. -/
  fineSched : scaleRange p.D → Fin p.K_fine → ScheduleNodeInfo p.TMax p.B
  /-- Background clustering and schedule pool indexed by `k : Fin K_bg`. -/
  bgSched : Fin p.K_bg → ScheduleNodeInfo p.TMax p.B

/-- Full precomputation record held by each node at the start of the `Compete(S)` loop. -/
structure PrecompNodeInfo (p : CompeteParams) where
  /-- Stages 1–2c MIS, coarse, fine, and background schedules. -/
  cl : PrecompClusterings p
  /-- Node's own raw i.i.d. sequence drawn in Stage 3. -/
  rawSeq : Fin p.QSeq → scaleRange p.D × Fin p.K_fine
  /-- Disseminated coarse-cluster sequence received in Stage 4. -/
  coarseSeq : Fin p.QSeq → scaleRange p.D × Fin p.K_fine

/-- Single-step fine-clustering sampling PMF: pick scale `j ~ scaleWeightPMF` and index
`k ~ uniformFinPMF K_fine`. -/
noncomputable def fineStepPMF (p : CompeteParams)
    (hS : (scaleRange p.D).Nonempty) (hKf : 0 < p.K_fine) :
    PMF (scaleRange p.D × Fin p.K_fine) :=
  (scaleWeightPMF (scaleRange p.D) hS).bind fun j ↦
    (uniformFinPMF p.K_fine hKf).map fun k ↦ (j, k)

theorem fineStepPMF_eq (p : CompeteParams)
    (hS : (scaleRange p.D).Nonempty) (hKf : 0 < p.K_fine) :
    fineStepPMF p hS hKf =
      (scaleWeightPMF (scaleRange p.D) hS).bind fun j ↦
        (uniformFinPMF p.K_fine hKf).map fun k ↦ (j, k) := by
  rfl

/-- Internal confidence parameter `c_sub` for Stage 1 `radioMISProtocol`. -/
def misCSub (p : CompeteParams) : ℕ := p.cIn + 25 + Nat.clog 2 (p.cIn + 2)

/-- `Decay` repetition parameter `R_dec` for Stage 1 `radioMISProtocol`. -/
def misRDec (p : CompeteParams) : ℕ := 16 * (misCSub p + 1) * p.L

/-- Effective-degree estimation duration `T_eed` for Stage 1 `radioMISProtocol`. -/
def misTEED (p : CompeteParams) : ℕ := 69696 * (misCSub p + 2) * p.L

/-- Outer iteration count `K_mis` for Stage 1 `radioMISProtocol`. -/
def misK (p : CompeteParams) : ℕ := 7 * (64016 * (p.cIn + 2) * p.L) + 4 * (p.L + 7) + 2

/-- Total rounds of Stage 1 MIS precomputation. -/
def misPrecompRounds (p : CompeteParams) : ℕ :=
  misK p * rmisRoundLen p.L (misRDec p) (misTEED p)

/-- Stage 1 protocol: compute an MIS via `radioMISProtocol`. -/
noncomputable def misPrecompProtocol (p : CompeteParams) :=
  radioMISProtocol p.L (misRDec p) (misTEED p)

/-- Total rounds of Stage 2a coarse clustering + schedule. -/
def coarsePrecompRounds (p : CompeteParams) : ℕ :=
  partAndSchedRounds p.TCoarse p.B p.L p.R p.K_peel

/-- Stage 2a protocol: coarse clustering + schedule. -/
noncomputable def coarsePrecompProtocol (p : CompeteParams) (hB : 0 < p.B) :=
  partAndSchedProtocol p.βCoarse p.TCoarse p.TCoarse p.B p.L p.R p.K_peel hB le_rfl

/-- Per-scale fine clustering rounds (`K_fine` independent runs of `partAndSchedProtocol`). -/
noncomputable def fineScaleRounds (p : CompeteParams) (idx : Fin (scaleRange p.D).card) : ℕ :=
  p.K_fine * partAndSchedRounds (p.TFine (scaleAt p.D idx)) p.B p.L p.R p.K_peel

/-- Total rounds of Stage 2b fine clustering + schedule pool. -/
noncomputable def finePrecompRounds (p : CompeteParams) : ℕ :=
  ∑ idx : Fin (scaleRange p.D).card, fineScaleRounds p idx

/-- Stage 2b protocol: sequential over `scaleRange D`, each running `K_fine` independent fine
clusterings + schedules widened to `p.TMax`. -/
noncomputable def finePrecompProtocol (p : CompeteParams) (hB : 0 < p.B)
    (hTfine : ∀ j ∈ scaleRange p.D, p.TFine j ≤ p.TMax) :=
  (radioSeqIndex
    (fun idx : Fin (scaleRange p.D).card ↦
      radioRepeatCollect
        (partAndSchedProtocol (CompeteParams.βFine (scaleAt p.D idx))
          (p.TFine (scaleAt p.D idx)) p.TMax p.B p.L p.R p.K_peel hB
          (hTfine (scaleAt p.D idx) (scaleAt_mem p.D idx)))
        (partAndSchedRounds (p.TFine (scaleAt p.D idx)) p.B p.L p.R p.K_peel)
        p.K_fine (dfltScheduleNodeInfo p.TMax p.B))
    (fineScaleRounds p)
    (fun _ ↦ dfltScheduleNodeInfo p.TMax p.B)).mapOutput
    (fun tbl j ↦ tbl ((scaleAtEquiv p.D).symm j))

/-- Total rounds of Stage 2c background clustering + schedule pool. -/
def bgPrecompRounds (p : CompeteParams) : ℕ :=
  p.K_bg * partAndSchedRounds p.TBg p.B p.L p.R p.K_peel

/-- Stage 2c protocol: `K_bg` independent background clusterings + schedules widened to `p.TMax`. -/
noncomputable def bgPrecompProtocol (p : CompeteParams) (hB : 0 < p.B)
    (hTbg : p.TBg ≤ p.TMax) :=
  radioRepeatCollect
    (partAndSchedProtocol p.βBg p.TBg p.TMax p.B p.L p.R p.K_peel hB hTbg)
    (partAndSchedRounds p.TBg p.B p.L p.R p.K_peel)
    p.K_bg (dfltScheduleNodeInfo p.TMax p.B)

/-- Total rounds of Stages 1–2c combined. -/
noncomputable def stages1to2Rounds (p : CompeteParams) : ℕ :=
  ((misPrecompRounds p + coarsePrecompRounds p) + finePrecompRounds p) + bgPrecompRounds p

/-- Combined Stages 1–2c protocol producing `PrecompClusterings p` from `Unit`. -/
noncomputable def stages1to2Protocol (p : CompeteParams) (hB : 0 < p.B)
    (hTfine : ∀ j ∈ scaleRange p.D, p.TFine j ≤ p.TMax) (hTbg : p.TBg ≤ p.TMax) :=
  (((((((misPrecompProtocol p).mapOutput fun b ↦ (b, b)).seq (misPrecompRounds p)
          ((coarsePrecompProtocol p hB).withCarry Bool)).mapOutput
        fun cs ↦ (cs.2, (cs.2, cs.1))).seq (misPrecompRounds p + coarsePrecompRounds p)
      ((finePrecompProtocol p hB hTfine).withCarry
        (Bool × ScheduleNodeInfo p.TCoarse p.B))).mapOutput
    fun fs ↦ (fs.2.1, (fs.2.1, fs.2.2, fs.1))).seq
    ((misPrecompRounds p + coarsePrecompRounds p) + finePrecompRounds p)
    ((bgPrecompProtocol p hB hTbg).withCarry
      (Bool × ScheduleNodeInfo p.TCoarse p.B ×
        (scaleRange p.D → Fin p.K_fine → ScheduleNodeInfo p.TMax p.B)))).mapOutput
    fun out ↦
      ({ inMIS := out.2.1
         coarseSched := out.2.2.1
         fineSched := out.2.2.2
         bgSched := out.1 } : PrecompClusterings p)

/-- Stage 3 protocol (`1` silent round): each node draws an independent `QSeq`-length sequence
of fine clusterings from `fineStepPMF`, carrying its `PrecompClusterings p` untouched. -/
noncomputable def stage3Protocol (p : CompeteParams)
    (hS : (scaleRange p.D).Nonempty) (hKf : 0 < p.K_fine) :=
  localSampleProtocol
    (fun _ : PrecompClusterings p ↦
      Cslib.Probability.PMF.pi fun _ : Fin p.QSeq ↦ fineStepPMF p hS hKf)
    (fun cl seq ↦ (cl, seq))
    (fun cl ↦ (cl, fun _ ↦ (⟨hS.choose, hS.choose_spec⟩, ⟨0, hKf⟩)))

/-- Rounds of Stage 4 downward coarse-cluster sequence dissemination. -/
def stage4Rounds (p : CompeteParams) : ℕ :=
  icpPhaseRounds p.L p.R (p.TCoarse + 1)

/-- Stage 4 protocol: disseminate each coarse center's sampled `rawSeq` to all interior nodes of
its coarse cluster via `downwardICPProtocol`, preserving `(cl, rawSeq)` untouched. -/
noncomputable def stage4Protocol (p : CompeteParams) :=
  ((downwardICPProtocol p.TCoarse p.B p.L p.R (p.TCoarse + 1)
      (Fin p.QSeq → scaleRange p.D × Fin p.K_fine)
      (PrecompClusterings p × (Fin p.QSeq → scaleRange p.D × Fin p.K_fine))).comapInput
    fun pair : PrecompClusterings p × (Fin p.QSeq → scaleRange p.D × Fin p.K_fine) ↦
      (pair.1.coarseSched, some pair.2, pair)).mapOutput
    fun out ↦
      ({ cl := out.2.1
         rawSeq := out.2.2
         coarseSeq := out.1.getD out.2.2 } : PrecompNodeInfo p)

/-- Total rounds of the full 4-stage precomputation pipeline. -/
noncomputable def competePrecompRounds (p : CompeteParams) : ℕ :=
  stages1to2Rounds p + (1 + stage4Rounds p)

/-- Full 4-stage precomputation protocol (`Unit → PrecompNodeInfo p`). -/
noncomputable def competePrecompProtocol (p : CompeteParams)
    (hS : (scaleRange p.D).Nonempty) (hKf : 0 < p.K_fine) (hB : 0 < p.B)
    (hTfine : ∀ j ∈ scaleRange p.D, p.TFine j ≤ p.TMax) (hTbg : p.TBg ≤ p.TMax) :=
  (stages1to2Protocol p hB hTfine hTbg).seq (stages1to2Rounds p)
    ((stage3Protocol p hS hKf).seq 1 (stage4Protocol p))

theorem competePrecompProtocol_run {V : Type*} [Fintype V]
    (G : SimpleGraph V) (p : CompeteParams)
    (hS : (scaleRange p.D).Nonempty) (hKf : 0 < p.K_fine) (hB : 0 < p.B)
    (hTfine : ∀ j ∈ scaleRange p.D, p.TFine j ≤ p.TMax) (hTbg : p.TBg ≤ p.TMax) :
    (competePrecompProtocol p hS hKf hB hTfine hTbg).run G (fun _ ↦ ()) (competePrecompRounds p) =
    ((stages1to2Protocol p hB hTfine hTbg).run G (fun _ ↦ ()) (stages1to2Rounds p)).bind
      fun cl ↦
        ((Cslib.Probability.PMF.pi fun _ : V ↦
            Cslib.Probability.PMF.pi fun _ : Fin p.QSeq ↦ fineStepPMF p hS hKf)).bind
          fun rawSeq ↦
            (stage4Protocol p).run G (fun v ↦ (cl v, rawSeq v)) (stage4Rounds p) := by
  rw [competePrecompProtocol, competePrecompRounds, RadioProtocol.seq_run]
  congr 1; funext cl
  rw [RadioProtocol.seq_run, stage3Protocol, localSampleProtocol_run, PMF.bind_map]
  rfl

/-- Parameter-validity helpers for `mkCompeteParams` under `LargeDiamRegime`. -/
theorem mkCompeteParams_valid {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    (scaleRange p.D).Nonempty ∧ 0 < p.K_fine ∧ 0 < p.K_bg ∧ 0 < p.B ∧
    (∀ j ∈ scaleRange p.D, p.TFine j ≤ p.TMax) ∧ p.TBg ≤ p.TMax := by
  intro p
  have hD_eq : p.D = D := mkCompeteParams_D n D α c sBound
  have hDpos : (0 : ℝ) < (D : ℝ) := by have := largeDiam_D_ge_1024 h; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD_eq]; exact scaleRange_nonempty_of_largeDiam h
  · rw [mkCompeteParams_K_fine]; exact Nat.ceil_pos.mpr (by positivity)
  · rw [mkCompeteParams_K_bg]; exact Nat.ceil_pos.mpr (by positivity)
  · rw [mkCompeteParams_B]; positivity
  · intro j hj
    rw [hD_eq] at hj
    have hj_le : j ≤ p.jMax := by
      rw [mkCompeteParams_jMax]
      exact (Nat.le_floor_iff (by
        have := largeDiam_logb2_D_ge_4000 h; linarith)).mpr (mem_scaleRange_iff.mp hj).2.2
    rw [CompeteParams.TMax_eq]
    refine le_trans ?_ (le_max_left _ _)
    rw [CompeteParams.TFine_eq, CompeteParams.TFine_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj_le)
  · rw [CompeteParams.TMax_eq]; exact le_max_right _ _

end PrecompStructuresAndStages

section PrecompRoundsAndCorrectness

/-- Under `LargeDiamRegime`, the entire 4-stage precomputation finishes in at most `D` rounds. -/
theorem competePrecompRounds_le_D {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound) :
    let p := mkCompeteParams n D α c sBound
    competePrecompRounds p ≤ D := by
  intro p
  have hD1024 := largeDiam_D_ge_1024 h
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hu6000 : (6000 : ℝ) ≤ (uBase n c : ℝ) := by exact_mod_cast uBase_ge_6000 n c
  have hu1 : (1 : ℝ) ≤ (uBase n c : ℝ) := by linarith only [hu6000]
  have hu4 : (uBase n c : ℝ) ^ 4 ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    simpa [show (4 : ℝ) / 400 = (0.01 : ℝ) by norm_num] using uBase_pow_le_rpow h 4
  have hu16 : (uBase n c : ℝ) ^ 16 ≤ (D : ℝ) ^ (0.04 : ℝ) := by
    simpa [show (16 : ℝ) / 400 = (0.04 : ℝ) by norm_num] using uBase_pow_le_rpow h 16
  have hD001 : (10 ^ 12 : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
    have h2 : (36 * 10 ^ 6 : ℝ) ≤ (uBase n c : ℝ) ^ 2 := by nlinarith only [hu6000]
    have h4 : (10 ^ 12 : ℝ) ≤ (uBase n c : ℝ) ^ 4 := by
      have : (uBase n c : ℝ) ^ 4 = (uBase n c : ℝ) ^ 2 * (uBase n c : ℝ) ^ 2 := by ring
      nlinarith only [this, h2]
    exact h4.trans hu4
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hpD_eq : p.D = D := mkCompeteParams_D n D α c sBound
  have hL_u : 200 * ((p.cIn : ℝ) + 3) * (p.L : ℝ) = (uBase n c : ℝ) := by
    rw [hpcIn_eq, hpL_eq, uBase_eq]; push_cast; ring
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  -- Stage 1: `misPrecompRounds p ≤ D ^ 0.1`
  have hmis : (misPrecompRounds p : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) := by
    have hc_log : Nat.clog 2 (p.cIn + 2) ≤ p.cIn + 2 := by
      have hlt : 2 ^ (Nat.clog 2 (p.cIn + 2) - 1) < p.cIn + 2 :=
        Nat.pow_pred_clog_lt_self (b := 2) (x := p.cIn + 2) (by omega)
      have hpow : Nat.clog 2 (p.cIn + 2) - 1 < 2 ^ (Nat.clog 2 (p.cIn + 2) - 1) :=
        Nat.lt_two_pow_self
      omega
    have hcsub_le : misCSub p + 2 ≤ 15 * (p.cIn + 2) := by
      unfold misCSub; rw [hpcIn_eq] at hc_log ⊢; omega
    have hK_le : misK p ≤ 500000 * (p.cIn + 2) * p.L := by
      unfold misK; nlinarith only [hL_ge2]
    have hrl_le : rmisRoundLen p.L (misRDec p) (misTEED p) ≤ 1500000 * (p.cIn + 2) * p.L ^ 2 := by
      rw [rmisRoundLen_eq]; unfold misRDec misTEED
      have hL2 : 1 ≤ p.L ^ 2 := by nlinarith
      nlinarith
    have hnat : misPrecompRounds p ≤ 10 ^ 12 * (p.cIn + 2) ^ 2 * p.L ^ 3 := by
      unfold misPrecompRounds
      calc misK p * rmisRoundLen p.L (misRDec p) (misTEED p)
          ≤ (500000 * (p.cIn + 2) * p.L) * (1500000 * (p.cIn + 2) * p.L ^ 2) :=
            Nat.mul_le_mul hK_le hrl_le
        _ ≤ 10 ^ 12 * (p.cIn + 2) ^ 2 * p.L ^ 3 := by nlinarith
    have hR : (misPrecompRounds p : ℝ) ≤ (10 ^ 12 : ℝ) * ((p.cIn : ℝ) + 2) ^ 2 * (p.L : ℝ) ^ 3 := by
      exact_mod_cast hnat
    have h1 : ((p.cIn : ℝ) + 2) * (p.L : ℝ) ≤ (uBase n c : ℝ) := by
      have hpL : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hL_ge2
      have hc0 : (0 : ℝ) ≤ (p.cIn : ℝ) := Nat.cast_nonneg _
      nlinarith only [hL_u, hpL, hc0]
    have hL_le : (p.L : ℝ) ≤ (uBase n c : ℝ) := by
      have hc1 : (1 : ℝ) ≤ (p.cIn : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) p.cIn]
      nlinarith only [h1, hc1, show (0 : ℝ) ≤ (p.L : ℝ) by positivity]
    have hprod : ((p.cIn : ℝ) + 2) ^ 2 * (p.L : ℝ) ^ 3 ≤ (uBase n c : ℝ) ^ 3 := by
      have hsq : (((p.cIn : ℝ) + 2) * (p.L : ℝ)) ^ 2 ≤ (uBase n c : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 := mul_le_mul hsq hL_le (by positivity) (by positivity)
      linarith only [h3, show (((p.cIn : ℝ) + 2) * (p.L : ℝ)) ^ 2 * (p.L : ℝ) =
        ((p.cIn : ℝ) + 2) ^ 2 * (p.L : ℝ) ^ 3 by ring,
        show (uBase n c : ℝ) ^ 2 * (uBase n c : ℝ) = (uBase n c : ℝ) ^ 3 by ring]
    have h10_u : (10 ^ 12 : ℝ) * (uBase n c : ℝ) ^ 3 ≤ (D : ℝ) ^ (0.1 : ℝ) := by
      have hu3 : (uBase n c : ℝ) ^ 3 ≤ (D : ℝ) ^ (0.01 : ℝ) :=
        (pow_le_pow_right₀ hu1 (by omega : 3 ≤ 4)).trans hu4
      have hmul : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.01 : ℝ) = (D : ℝ) ^ (0.02 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h02 : (D : ℝ) ^ (0.02 : ℝ) ≤ (D : ℝ) ^ (0.1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      exact (mul_le_mul hD001 hu3 (by positivity) (by positivity)).trans ((le_of_eq hmul).trans h02)
    calc (misPrecompRounds p : ℝ)
        ≤ (10 ^ 12 : ℝ) * (((p.cIn : ℝ) + 2) ^ 2 * (p.L : ℝ) ^ 3) := by linarith only [hR]
      _ ≤ (10 ^ 12 : ℝ) * (uBase n c : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ (D : ℝ) ^ (0.1 : ℝ) := h10_u
  -- Stage 2a: `coarsePrecompRounds p ≤ 2 * D ^ 0.545`
  have hcoarse : (coarsePrecompRounds p : ℝ) ≤ 2 * (D : ℝ) ^ (0.545 : ℝ) := by
    have h1 := partAndSchedRounds_le (α := α) h p.TCoarse
    have hTC : (p.TCoarse : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := (largeDiam_TCoarse_le (α := α) h).1
    have h1D : (1 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    have hT1 : ((p.TCoarse + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) ^ (0.505 : ℝ) := by
      push_cast; linarith only [hTC, h1D]
    have hmul : (D : ℝ) ^ (0.04 : ℝ) * (D : ℝ) ^ (0.505 : ℝ) = (D : ℝ) ^ (0.545 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    change (partAndSchedRounds p.TCoarse p.B p.L p.R p.K_peel : ℝ) ≤ _
    calc (partAndSchedRounds p.TCoarse p.B p.L p.R p.K_peel : ℝ)
        ≤ (D : ℝ) ^ (0.04 : ℝ) * ((p.TCoarse + 1 : ℕ) : ℝ) := h1
      _ ≤ (D : ℝ) ^ (0.04 : ℝ) * (2 * (D : ℝ) ^ (0.505 : ℝ)) :=
          mul_le_mul_of_nonneg_left hT1 (by positivity)
      _ = 2 * ((D : ℝ) ^ (0.04 : ℝ) * (D : ℝ) ^ (0.505 : ℝ)) := by ring
      _ = 2 * (D : ℝ) ^ (0.545 : ℝ) := by rw [hmul]
  -- Stage 2b & 2c: each `≤ D ^ 0.40`
  have hKf_hi : (p.K_fine : ℝ) ≤ 2 * (D : ℝ) ^ (0.2 : ℝ) := by
    rw [mkCompeteParams_K_fine]
    have hlt : (Nat.ceil ((D : ℝ) ^ (0.2 : ℝ)) : ℝ) < (D : ℝ) ^ (0.2 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.2 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    linarith only [hlt, h1]
  have hKbg_hi : (p.K_bg : ℝ) ≤ 2 * (D : ℝ) ^ (0.2 : ℝ) := by
    rw [mkCompeteParams_K_bg]
    have hlt : (Nat.ceil ((D : ℝ) ^ (0.2 : ℝ)) : ℝ) < (D : ℝ) ^ (0.2 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.2 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    linarith only [hlt, h1]
  have hfine : (finePrecompRounds p : ℝ) ≤ (D : ℝ) ^ (0.4 : ℝ) := by
    unfold finePrecompRounds
    rw [Nat.cast_sum]
    have hterm : ∀ idx : Fin (scaleRange p.D).card,
        (fineScaleRounds p idx : ℝ) ≤ 4 * (D : ℝ) ^ (0.35 : ℝ) := by
      intro idx
      unfold fineScaleRounds
      rw [Nat.cast_mul]
      have h1 := partAndSchedRounds_le (α := α) h (p.TFine (scaleAt p.D idx))
      have hmem : scaleAt p.D idx ∈ scaleRange D := hpD_eq ▸ scaleAt_mem p.D idx
      have h2j : (2 : ℝ) ^ scaleAt p.D idx ≤ (D : ℝ) ^ (0.1 : ℝ) :=
        (mem_scaleRange_pow_two_bounds h hmem).2
      have hTF : ((p.TFine (scaleAt p.D idx) + 1 : ℕ) : ℝ) ≤ 2 * (D : ℝ) ^ (0.11 : ℝ) := by
        rw [CompeteParams.TFine_eq]; push_cast
        have h20 : 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) ≤ (uBase n c : ℝ) := by
          have hpL : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hL_ge2
          have hc0 : (0 : ℝ) ≤ (p.cIn : ℝ) := Nat.cast_nonneg _
          nlinarith only [hL_u, hpL, hc0]
        have hu1_01 : (uBase n c : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) :=
          (le_self_pow₀ hu1 (by omega)).trans hu4
        have hmul : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.1 : ℝ) = (D : ℝ) ^ (0.11 : ℝ) := by
          rw [← Real.rpow_add hDpos]; norm_num
        have hprod : 20 * ((p.cIn : ℝ) + 2) * (p.L : ℝ) * (2 : ℝ) ^ scaleAt p.D idx ≤
            (D : ℝ) ^ (0.11 : ℝ) :=
          (mul_le_mul (h20.trans hu1_01) h2j (by positivity) (by positivity)).trans (le_of_eq hmul)
        have h1D : (1 : ℝ) ≤ (D : ℝ) ^ (0.11 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
        linarith only [hprod, h1D]
      have hmul2 : (D : ℝ) ^ (0.2 : ℝ) * ((D : ℝ) ^ (0.04 : ℝ) * (D : ℝ) ^ (0.11 : ℝ)) =
          (D : ℝ) ^ (0.35 : ℝ) := by
        rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]; norm_num
      calc (p.K_fine : ℝ) *
            (partAndSchedRounds (p.TFine (scaleAt p.D idx)) p.B p.L p.R p.K_peel : ℝ)
          ≤ (2 * (D : ℝ) ^ (0.2 : ℝ)) * ((D : ℝ) ^ (0.04 : ℝ) * (2 * (D : ℝ) ^ (0.11 : ℝ))) :=
            mul_le_mul hKf_hi
              (h1.trans (mul_le_mul_of_nonneg_left hTF (by positivity)))
              (Nat.cast_nonneg _) (by positivity)
        _ = 4 * ((D : ℝ) ^ (0.2 : ℝ) * ((D : ℝ) ^ (0.04 : ℝ) * (D : ℝ) ^ (0.11 : ℝ))) := by ring
        _ = 4 * (D : ℝ) ^ (0.35 : ℝ) := by rw [hmul2]
    have hcard_le : ((scaleRange p.D).card : ℝ) ≤ (D : ℝ) ^ (0.01 : ℝ) := by
      rw [hpD_eq]
      have hc1 : ((scaleRange D).card : ℝ) ≤ (p.L : ℝ) := by
        rw [hpL_eq]; exact_mod_cast scaleRange_card_le_L h
      have hLu : (p.L : ℝ) ≤ (uBase n c : ℝ) := by
        have hpL : (2 : ℝ) ≤ (p.L : ℝ) := by exact_mod_cast hL_ge2
        have hc0 : (0 : ℝ) ≤ (p.cIn : ℝ) := Nat.cast_nonneg _
        nlinarith only [hL_u, hpL, hc0]
      exact hc1.trans (hLu.trans ((le_self_pow₀ hu1 (by omega)).trans hu4))
    have h4_le : 4 * (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.05 : ℝ) := by
      have hmul : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.04 : ℝ) = (D : ℝ) ^ (0.05 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h4 : (4 : ℝ) ≤ (D : ℝ) ^ (0.04 : ℝ) := by
        have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.04 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        linarith only [hD001, h1]
      nlinarith only [hmul, h4, Real.rpow_pos_of_pos hDpos (0.01 : ℝ)]
    have hmul3 : (D : ℝ) ^ (0.05 : ℝ) * (D : ℝ) ^ (0.35 : ℝ) = (D : ℝ) ^ (0.4 : ℝ) := by
      rw [← Real.rpow_add hDpos]; norm_num
    calc ∑ idx : Fin (scaleRange p.D).card, (fineScaleRounds p idx : ℝ)
        ≤ ∑ _idx : Fin (scaleRange p.D).card, 4 * (D : ℝ) ^ (0.35 : ℝ) :=
          Finset.sum_le_sum fun idx _ ↦ hterm idx
      _ = ((scaleRange p.D).card : ℝ) * (4 * (D : ℝ) ^ (0.35 : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (D : ℝ) ^ (0.01 : ℝ) * (4 * (D : ℝ) ^ (0.35 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (4 * (D : ℝ) ^ (0.01 : ℝ)) * (D : ℝ) ^ (0.35 : ℝ) := by ring
      _ ≤ (D : ℝ) ^ (0.05 : ℝ) * (D : ℝ) ^ (0.35 : ℝ) :=
          mul_le_mul_of_nonneg_right h4_le (by positivity)
      _ = (D : ℝ) ^ (0.4 : ℝ) := hmul3
  have hbg : (bgPrecompRounds p : ℝ) ≤ 2 * (D : ℝ) ^ (0.345 : ℝ) := by
    unfold bgPrecompRounds; rw [Nat.cast_mul]
    have h1 := partAndSchedRounds_le (α := α) h p.TBg
    have hTBg : ((p.TBg + 1 : ℕ) : ℝ) ≤ (D : ℝ) ^ (0.105 : ℝ) := by
      have hLMax := (largeDiam_LMax_le (α := α) h).2
      have hle : p.TBg + 1 ≤ p.LMax := by rw [CompeteParams.LMax_eq]; exact le_max_right _ _
      exact (by exact_mod_cast hle : ((p.TBg + 1 : ℕ) : ℝ) ≤ (p.LMax : ℝ)).trans hLMax
    have hmul : (D : ℝ) ^ (0.2 : ℝ) * ((D : ℝ) ^ (0.04 : ℝ) * (D : ℝ) ^ (0.105 : ℝ)) =
        (D : ℝ) ^ (0.345 : ℝ) := by
      rw [← Real.rpow_add hDpos, ← Real.rpow_add hDpos]; norm_num
    calc (p.K_bg : ℝ) * (partAndSchedRounds p.TBg p.B p.L p.R p.K_peel : ℝ)
        ≤ (2 * (D : ℝ) ^ (0.2 : ℝ)) * ((D : ℝ) ^ (0.04 : ℝ) * (D : ℝ) ^ (0.105 : ℝ)) :=
          mul_le_mul hKbg_hi
            (h1.trans (mul_le_mul_of_nonneg_left hTBg (by positivity)))
            (Nat.cast_nonneg _) (by positivity)
      _ = 2 * ((D : ℝ) ^ (0.2 : ℝ) * ((D : ℝ) ^ (0.04 : ℝ) * (D : ℝ) ^ (0.105 : ℝ))) := by ring
      _ = 2 * (D : ℝ) ^ (0.345 : ℝ) := by rw [hmul]
  -- Stage 4: `stage4Rounds p ≤ 7 * D ^ 0.505`
  have hst4 : (stage4Rounds p : ℝ) ≤ 7 * (D : ℝ) ^ (0.505 : ℝ) := by
    unfold stage4Rounds
    have hR_pos : 1 ≤ p.R := by
      have : 0 < p.R := by rw [mkCompeteParams_R]; positivity
      omega
    have hub := icpRounds_le (L := p.L) (R := p.R) (ℓ := p.TCoarse + 1) (by omega) hR_pos
    have hphase_le : icpPhaseRounds p.L p.R (p.TCoarse + 1) ≤
      icpRounds p.L p.R (p.TCoarse + 1) := by
      rw [icpRounds_eq]; omega
    have hcast : (icpPhaseRounds p.L p.R (p.TCoarse + 1) : ℝ) ≤
        6 * ((p.TCoarse + 1 : ℕ) : ℝ) + (48 * p.R * p.L ^ 2 : ℝ) := by
      have : icpPhaseRounds p.L p.R (p.TCoarse + 1) ≤
          6 * (p.TCoarse + 1) + 48 * p.R * p.L ^ 2 := hphase_le.trans hub
      exact_mod_cast this
    have h48 := largeDiam_48RL_le (α := α) h
    have hTC : (p.TCoarse : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) := (largeDiam_TCoarse_le (α := α) h).1
    have h01 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) / 2 := by
      have hmul : (D : ℝ) ^ (0.01 : ℝ) * (D : ℝ) ^ (0.495 : ℝ) = (D : ℝ) ^ (0.505 : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h2 : (2 : ℝ) ≤ (D : ℝ) ^ (0.495 : ℝ) := by
        have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.495 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        linarith only [hD001, h1]
      nlinarith only [hmul, h2, Real.rpow_pos_of_pos hDpos (0.01 : ℝ)]
    have h6 : (6 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) / 2 := by
      have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.505 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      linarith only [hD001, h1]
    push_cast at hcast
    linarith only [hcast, h48, hTC, h01, h6]
  -- Sum all stages: `≤ 15 * D ^ 0.545 ≤ D`!
  have htotR : (competePrecompRounds p : ℝ) ≤ (D : ℝ) := by
    unfold competePrecompRounds stages1to2Rounds
    push_cast
    have h10 : (D : ℝ) ^ (0.1 : ℝ) ≤ (D : ℝ) ^ (0.545 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h40 : (D : ℝ) ^ (0.4 : ℝ) ≤ (D : ℝ) ^ (0.545 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h345 : (D : ℝ) ^ (0.345 : ℝ) ≤ (D : ℝ) ^ (0.545 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h505 : (D : ℝ) ^ (0.505 : ℝ) ≤ (D : ℝ) ^ (0.545 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h1_le : (1 : ℝ) ≤ (D : ℝ) ^ (0.545 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
    have h15 : 15 * (D : ℝ) ^ (0.545 : ℝ) ≤ (D : ℝ) := by
      have hmul : (D : ℝ) ^ (0.545 : ℝ) * (D : ℝ) ^ (0.455 : ℝ) = (D : ℝ) := by
        rw [← Real.rpow_add hDpos]; norm_num
      have h15' : (15 : ℝ) ≤ (D : ℝ) ^ (0.455 : ℝ) := by
        have h1 : (D : ℝ) ^ (0.01 : ℝ) ≤ (D : ℝ) ^ (0.455 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        linarith only [hD001, h1]
      nlinarith only [hmul, h15', Real.rpow_pos_of_pos hDpos (0.545 : ℝ)]
    linarith only [hmis, hcoarse, hfine, hbg, hst4, h10, h40, h345, h505, h1_le, h15]
  exact_mod_cast htotR

/-- Realized Stage 1 MIS finset from a `PrecompClusterings` configuration. -/
def precompMIS {V : Type*} [Fintype V] {p : CompeteParams}
    (cl : V → PrecompClusterings p) : Finset V :=
  Finset.univ.filter fun v ↦ (cl v).inMIS = true

/-- Good clustering/schedule invariant achieved by Stages 1–2c w.h.p. -/
structure ClusteringsGood {V : Type*} [Fintype V] (G : SimpleGraph V) (p : CompeteParams)
    (cl : V → PrecompClusterings p) : Prop where
  /-- Stage 1 output `M = precompMIS cl` is a maximal independent set of `G`. -/
  mis_maximal : Maximal G.IsIndepSet (precompMIS cl : Set V)
  /-- Stage 2a coarse clustering satisfies `PartitionGood`. -/
  coarse_part : PartitionGood G (precompMIS cl) p.TCoarse p.B (fun v ↦ (cl v).coarseSched.cluster)
  /-- Stage 2a coarse schedule satisfies `ScheduleGood`. -/
  coarse_sched : ScheduleGood G (precompMIS cl) p.TCoarse p.B p.L
    (fun v ↦ (cl v).coarseSched.cluster) (fun v ↦ (cl v).coarseSched)
  /-- Every vertex pair `(x₀, y)` has weighted coarse distance `distW ≤ (C1 + 1) * D`. -/
  coarse_distW : ∀ x₀ y : V,
    distW G (p.vertexWeight G (precompMIS cl)
      (fun w ↦ (cl w.1).coarseSched.cluster.shift.1)) x₀ y ≤ (p.C1 + 1) * (p.D : ℝ)
  /-- Every Stage 2b fine clustering `(j, k)` satisfies `PartitionGood` (at `p.TMax`). -/
  fine_part : ∀ (j : scaleRange p.D) (k : Fin p.K_fine),
    PartitionGood G (precompMIS cl) p.TMax p.B (fun v ↦ ((cl v).fineSched j k).cluster)
  /-- Every Stage 2b fine schedule `(j, k)` satisfies `ScheduleGood` (at `p.TMax`). -/
  fine_sched : ∀ (j : scaleRange p.D) (k : Fin p.K_fine),
    ScheduleGood G (precompMIS cl) p.TMax p.B p.L
      (fun v ↦ ((cl v).fineSched j k).cluster) (fun v ↦ (cl v).fineSched j k)
  /-- At every vertex `v` and good scale `j ∈ fineGoodScales`, at least `K_fine / 2` fine
  clusterings satisfy `HasClusterGap ... (rFine j)` and have every cluster winner at distance
  `≤ 100000 * lamAlpha * 2 ^ j`. -/
  fine_pool : ∀ (v : V) (j : scaleRange p.D), j.1 ∈ fineGoodScales G (precompMIS cl) p v →
    (p.K_fine : ℝ) / 2 ≤
      (by classical
        exact ((Finset.univ.filter fun k : Fin p.K_fine ↦
          HasClusterGap G (precompMIS cl)
            (fun w ↦ ((cl w.1).fineSched j k).cluster.shift.1) v (CompeteParams.rFine j.1) ∧
          ∀ w : precompMIS cl,
            IsClusterWinner G (precompMIS cl) v
              (fun u ↦ (((cl u.1).fineSched j k).cluster.shift.1 : ℝ)) w →
            (G.dist v w.1 : ℝ) ≤ 100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j.1).card : ℝ))
  /-- Every Stage 2c background clustering `k` satisfies `PartitionGood` (at `p.TMax`). -/
  bg_part : ∀ k : Fin p.K_bg,
    PartitionGood G (precompMIS cl) p.TMax p.B (fun v ↦ ((cl v).bgSched k).cluster)
  /-- Every Stage 2c background schedule `k` satisfies `ScheduleGood` (at `p.TMax`). -/
  bg_sched : ∀ k : Fin p.K_bg,
    ScheduleGood G (precompMIS cl) p.TMax p.B p.L
      (fun v ↦ ((cl v).bgSched k).cluster) (fun v ↦ (cl v).bgSched k)
  /-- Every Stage 2c background clustering `k` has shift values bounded by `p.TBg`. -/
  bg_shift_le : ∀ (k : Fin p.K_bg) (v : V), ((cl v).bgSched k).cluster.shift.1 ≤ p.TBg
  /-- Every vertex `v` and cyclic `K_win`-window of background clusterings hits `HasClusterGap`
  at radius `rBg`. -/
  bg_pool : ∀ (hKbg : 0 < p.K_bg) (v : V) (start : Fin p.K_bg), ∃ off : Fin p.K_win,
    HasClusterGap G (precompMIS cl)
      (fun w ↦ ((cl w.1).bgSched ⟨(start.1 + off.1) % p.K_bg,
        Nat.mod_lt _ hKbg⟩).cluster.shift.1) v p.rBg

/-- Stage 4 dissemination correctness predicate: preserves `(cl, rawSeq)` at every node and
delivers each layer-0 coarse center's `rawSeq` to all interior nodes of its coarse cluster. -/
structure DissemGood {V : Type*} [Fintype V] {p : CompeteParams}
    (cl : V → PrecompClusterings p) (rawSeq : V → Fin p.QSeq → scaleRange p.D × Fin p.K_fine)
    (out : V → PrecompNodeInfo p) : Prop where
  /-- Clustering tables preserved identically. -/
  cl_eq : ∀ v, (out v).cl = cl v
  /-- Raw sequences preserved identically. -/
  rawSeq_eq : ∀ v, (out v).rawSeq = rawSeq v
  /-- Every interior node of coarse cluster `w` receives `rawSeq w`. -/
  coarseSeq_eq : ∀ w, (cl w).coarseSched.cluster.interiorLvl = some 0 →
    ∀ v i, (cl v).coarseSched.cluster.interiorLvl = some i →
      (cl v).coarseSched.cluster.centerId = (cl w).coarseSched.cluster.selfId →
      (out v).coarseSeq = rawSeq w

private lemma precomp_pmf_ne_top {α : Type*} (μ : PMF α) (E : Set α) :
    μ.toOuterMeasure E ≠ ⊤ := by
  have hle : μ.toOuterMeasure E ≤ 1 := by
    rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
    exact tsum_le_tsum fun a ↦ Set.indicator_le_self E (⇑μ) a
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

private lemma precomp_pmf_union2 {α : Type*} (μ : PMF α) (A B : Set α) :
    (μ.toOuterMeasure (A ∪ B)).toReal ≤
      (μ.toOuterMeasure A).toReal + (μ.toOuterMeasure B).toReal := by
  have hle : μ.toOuterMeasure (A ∪ B) ≤ μ.toOuterMeasure A + μ.toOuterMeasure B := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2]
  have htr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨precomp_pmf_ne_top μ A, precomp_pmf_ne_top μ B⟩) hle
  rwa [ENNReal.toReal_add (precomp_pmf_ne_top μ A) (precomp_pmf_ne_top μ B)] at htr

private lemma precomp_pmf_mono {α : Type*} (μ : PMF α) {A B : Set α} (h : A ⊆ B) :
    (μ.toOuterMeasure A).toReal ≤ (μ.toOuterMeasure B).toReal :=
  ENNReal.toReal_mono (precomp_pmf_ne_top μ B) (MeasureTheory.OuterMeasure.mono μ.toOuterMeasure h)

/-- **Stages 1–2c High-Probability Correctness Theorem**: under `LargeDiamRegime`,
`stages1to2Protocol` outputs `ClusteringsGood G p cl` with failure probability at most
`n ^ (-(c + 5))`. -/
theorem stages1to2Protocol_correct_whp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    (hcardV : Fintype.card V = n) (hD : G.diam = D)
    (hB : 0 < (mkCompeteParams n D α c sBound).B)
    (hTfine : ∀ j ∈ scaleRange (mkCompeteParams n D α c sBound).D,
      (mkCompeteParams n D α c sBound).TFine j ≤ (mkCompeteParams n D α c sBound).TMax)
    (hTbg : (mkCompeteParams n D α c sBound).TBg ≤ (mkCompeteParams n D α c sBound).TMax) :
    let p := mkCompeteParams n D α c sBound
    (((stages1to2Protocol p hB hTfine hTbg).run G (fun _ ↦ ()) (stages1to2Rounds p)).toOuterMeasure
      {cl | ¬ ClusteringsGood G p cl}).toReal ≤
      (n : ℝ) ^ (-((c : ℝ) + 5)) := by
  classical
  intro p
  have ⟨hSne, hKf_pos, hKbg_pos, _, _, _⟩ := mkCompeteParams_valid (α := α) h
  have hn := h.hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hD1024 := largeDiam_D_ge_1024 h
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hD_le
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hpD_eq : p.D = D := mkCompeteParams_D n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_pos : 0 < p.R := by rw [mkCompeteParams_R]; positivity
  have hRL_pos : 0 < p.R * p.L := Nat.mul_pos hR_pos (by omega)
  have hKbg_le_n : (p.K_bg : ℝ) ≤ (n : ℝ) := by
    have h1 : p.K_bg ≤ bgPrecompRounds p :=
      Nat.le_mul_of_pos_right _ (partAndSchedRounds_pos _ _ _ _ _)
    have h2 : bgPrecompRounds p ≤ competePrecompRounds p := by
      unfold competePrecompRounds stages1to2Rounds; omega
    exact_mod_cast (h1.trans (h2.trans (competePrecompRounds_le_D (α := α) h))).trans h.hD_le
  have hKf_le_n : (p.K_fine : ℝ) ≤ (n : ℝ) := by
    rw [mkCompeteParams_K_fine]; rw [mkCompeteParams_K_bg] at hKbg_le_n; exact hKbg_le_n
  have hL_le_n_nat : Nat.clog 2 n + 2 ≤ n := by
    have h1 : ((Nat.clog 2 n + 2 : ℕ) : ℝ) ≤ (uBase n c : ℝ) := by
      exact_mod_cast (by rw [uBase_eq]; exact Nat.le_mul_of_pos_left _ (by omega) :
        Nat.clog 2 n + 2 ≤ uBase n c)
    have h2 : (uBase n c : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 400) := by
      simpa using uBase_pow_le_rpow h 1
    have h3 : (D : ℝ) ^ ((1 : ℝ) / 400) ≤ (D : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)).trans (le_of_eq (Real.rpow_one _))
    exact_mod_cast (h1.trans (h2.trans h3)).trans hD_le_n
  have hScard_le_n : ((scaleRange p.D).card : ℝ) ≤ (n : ℝ) := by
    rw [hpD_eq]
    exact_mod_cast (scaleRange_card_le_L h).trans hL_le_n_nat
  -- Stage 1 failure probability `≤ n ^ (-cIn)`:
  have hfail1 : (((misPrecompProtocol p).run G (fun _ ↦ ()) (misPrecompRounds p)).toOuterMeasure
      {inM | ¬ Maximal G.IsIndepSet {v : V | inM v = true}}).toReal ≤
      (n : ℝ) ^ (-(p.cIn : ℝ)) := by
    have hL_le_n : p.L ≤ Fintype.card V := by rw [hcardV, hpL_eq]; exact hL_le_n_nat
    have hcard_pow : Fintype.card V ≤ 2 ^ p.L := by
      rw [hcardV, hpL_eq]
      exact (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2))
    have hB_mis : 75 * Fintype.card V ≤ 2 ^ (p.L + 7) := by
      calc 75 * Fintype.card V ≤ 128 * 2 ^ p.L := by nlinarith
        _ = 2 ^ 7 * 2 ^ p.L := by norm_num
        _ = 2 ^ (p.L + 7) := by rw [← pow_add]; congr 1; omega
    have hlog_le : Real.log (Fintype.card V : ℝ) ≤ (p.L : ℝ) := by
      rw [hcardV, hpL_eq]; exact real_log_le_L n hn
    have hcsub_bound : 6 * (misK p : ℝ) * (Fintype.card V : ℝ) ^ (-(misCSub p : ℝ)) ≤
        (Fintype.card V : ℝ) ^ (-(p.cIn : ℝ)) := by
      rw [hcardV]
      have hK_le : 6 * misK p ≤ 3000000 * (p.cIn + 2) * n := by
        unfold misK
        have : p.L ≤ n := hcardV ▸ hL_le_n
        nlinarith
      have hc2 : p.cIn + 2 ≤ 2 ^ Nat.clog 2 (p.cIn + 2) := Nat.le_pow_clog (by norm_num) _
      have h6K_pow : 6 * misK p ≤ n ^ (25 + Nat.clog 2 (p.cIn + 2)) := by
        calc 6 * misK p ≤ 3000000 * (p.cIn + 2) * n := hK_le
          _ ≤ 2 ^ 24 * 2 ^ Nat.clog 2 (p.cIn + 2) * n := by nlinarith
          _ = 2 ^ (24 + Nat.clog 2 (p.cIn + 2)) * n := by rw [← pow_add]
          _ ≤ n ^ (24 + Nat.clog 2 (p.cIn + 2)) * n :=
              Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn _)
          _ = n ^ (25 + Nat.clog 2 (p.cIn + 2)) := by
              rw [show 25 + Nat.clog 2 (p.cIn + 2) = (24 + Nat.clog 2 (p.cIn + 2)) + 1 by omega,
                pow_succ]
      have h6K_real : 6 * (misK p : ℝ) ≤ (n : ℝ) ^ ((25 + Nat.clog 2 (p.cIn + 2) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast h6K_pow
      calc 6 * (misK p : ℝ) * (n : ℝ) ^ (-(misCSub p : ℝ))
          ≤ (n : ℝ) ^ ((25 + Nat.clog 2 (p.cIn + 2) : ℕ) : ℝ) * (n : ℝ) ^ (-(misCSub p : ℝ)) :=
            mul_le_mul_of_nonneg_right h6K_real (by positivity)
        _ = (n : ℝ) ^ (((25 + Nat.clog 2 (p.cIn + 2) : ℕ) : ℝ) + -(misCSub p : ℝ)) :=
            (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (-(p.cIn : ℝ)) := by congr 1; unfold misCSub; push_cast; ring
    have hrmis := radioMIS_correct_whp G (by omega) p.cIn p.L (misRDec p) (misTEED p)
      (misK p) (p.L + 7) (64016 * (p.cIn + 2) * p.L) (misCSub p)
      (by omega) hL_le_n hcard_pow hB_mis le_rfl
      (by push_cast; nlinarith only [hlog_le, Nat.cast_nonneg (α := ℝ) p.cIn])
      (by unfold misRDec; push_cast; nlinarith only [hlog_le, Nat.cast_nonneg (α := ℝ) (misCSub p)])
      (by unfold misTEED; positivity)
      (by unfold misTEED; push_cast; nlinarith only [hlog_le, Nat.cast_nonneg (α := ℝ) (misCSub p)])
      hcsub_bound
    rw [hcardV] at hrmis
    exact hrmis
  -- Stage 2a conditional failure probability `≤ 3 * n ^ (-(c + 8))`:
  let MISGood (inM : V → Bool) : Prop := Maximal G.IsIndepSet {v : V | inM v = true}
  let CoarseGood (inM : V → Bool) (cs : V → ScheduleNodeInfo p.TCoarse p.B) : Prop :=
    let M : Finset V := Finset.univ.filter fun v ↦ inM v = true
    PartitionGood G M p.TCoarse p.B (fun v ↦ (cs v).cluster) ∧
    ScheduleGood G M p.TCoarse p.B p.L (fun v ↦ (cs v).cluster) cs ∧
    ∀ x₀ y : V,
      distW G (p.vertexWeight G M (fun w ↦ (cs w.1).cluster.shift.1)) x₀ y ≤
        (p.C1 + 1) * (p.D : ℝ)
  have hfail2a : ∀ inM, MISGood inM →
      (((coarsePrecompProtocol p hB).run G inM (coarsePrecompRounds p)).toOuterMeasure
        {cs | ¬ CoarseGood inM cs}).toReal ≤ 3 * (n : ℝ) ^ (-((c : ℝ) + 8)) := by
    intro inM hM_set
    let M : Finset V := Finset.univ.filter fun v ↦ inM v = true
    have hM_eq : (M : Set V) = {v : V | inM v = true} := by ext v; simp [M]
    have hM : Maximal G.IsIndepSet (M : Set V) := hM_eq.symm ▸ hM_set
    have hinM : ∀ v, inM v = true ↔ v ∈ M := fun v ↦ by simp [M]
    rw [coarsePrecompProtocol, coarsePrecompRounds, partAndSchedProtocol_run]
    let μP := (partitionWithInteriorProtocol p.βCoarse p.TCoarse p.B p.L p.R).run G inM
      (partitionWithInteriorRounds p.TCoarse p.B p.L p.R)
    let GoodInfo (info : V → ClusterNodeInfo p.TCoarse p.B) : Prop :=
      PartitionGood G M p.TCoarse p.B info ∧
      ∀ x₀ y : V,
        distW G (p.vertexWeight G M (fun w ↦ (info w.1).shift.1)) x₀ y ≤ (p.C1 + 1) * (p.D : ℝ)
    have hbad_info : (μP.toOuterMeasure {info | ¬ GoodInfo info}).toReal ≤
        2 * (n : ℝ) ^ (-((c : ℝ) + 8)) := by
      have hsub : {info | ¬ GoodInfo info} ⊆
          {info | ¬ PartitionGood G M p.TCoarse p.B info} ∪
          {info | ¬ ∀ x₀ y : V,
            distW G (p.vertexWeight G M (fun w ↦ (info w.1).shift.1)) x₀ y ≤
              (p.C1 + 1) * (p.D : ℝ)} := by
        intro info hnot
        by_cases h1 : PartitionGood G M p.TCoarse p.B info
        · right; intro h2; exact hnot ⟨h1, h2⟩
        · left; exact h1
      have hmono := (precomp_pmf_mono μP hsub).trans (precomp_pmf_union2 μP _ _)
      have h1 : (μP.toOuterMeasure {info | ¬ PartitionGood G M p.TCoarse p.B info}).toReal ≤
          (n : ℝ) ^ (-((c : ℝ) + 8)) :=
        (partAndSched_partition_err_le hconn hM inM hinM h hcardV p.βCoarse le_rfl).trans
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      have h2 : (μP.toOuterMeasure {info | ¬ ∀ x₀ y : V,
            distW G (p.vertexWeight G M (fun w ↦ (info w.1).shift.1)) x₀ y ≤
              (p.C1 + 1) * (p.D : ℝ)}).toReal ≤ (n : ℝ) ^ (-((c : ℝ) + 8)) := by
        have hmarg := partitionWithInteriorProtocol_marginal_shift G p.βCoarse p.TCoarse p.B p.L
          p.R hRL_pos M inM
        have hpre : {info : V → ClusterNodeInfo p.TCoarse p.B | ¬ ∀ x₀ y : V,
            distW G (p.vertexWeight G M (fun w ↦ (info w.1).shift.1)) x₀ y ≤
              (p.C1 + 1) * (p.D : ℝ)} =
          (fun info (w : M) ↦ (info w.1).shift) ⁻¹'
            {g | ¬ ∀ x₀ y : V,
              distW G (p.vertexWeight G M (fun w ↦ (g w).1)) x₀ y ≤ (p.C1 + 1) * (D : ℝ)} := by
          ext info; simp [hpD_eq]
        rw [hpre, ← PMF.toOuterMeasure_map_apply, hmarg]
        exact coarseDistW_whp hconn hM h hcardV hD
      linarith only [hmono, h1, h2]
    have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le μP
      (fun info ↦ ((buildScheduleProtocol p.TCoarse p.B p.L p.R p.K_peel hB).run G info
        (buildScheduleRounds p.TCoarse p.B p.L p.R p.K_peel)).map
        (fun sched v ↦ castScheduleNodeInfo le_rfl (sched v)))
      {info | GoodInfo info} {cs | ¬ CoarseGood inM cs}
      (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-((c : ℝ) + 8)))
      (fun info _ ⟨hpart, hdw⟩ ↦ by
        rw [PMF.toOuterMeasure_map_apply]
        have hsub : (fun sched v ↦ castScheduleNodeInfo le_rfl (sched v)) ⁻¹'
            {cs | ¬ CoarseGood inM cs} ⊆
            {sched | ¬ ScheduleGood G M p.TCoarse p.B p.L info sched} := by
          intro sched hnot hsched
          apply hnot
          have hcast_id : ∀ v, (castScheduleNodeInfo le_rfl (sched v)).cluster = info v :=
            fun v ↦ by
            rw [castScheduleNodeInfo_cluster, castClusterNodeInfo_rfl, hsched.cluster_eq v]
          have hpart' : PartitionGood G M p.TCoarse p.B
              (fun v ↦ (castScheduleNodeInfo le_rfl (sched v)).cluster) := by
            simpa [hcast_id] using hpart
          have hsched' : ScheduleGood G M p.TCoarse p.B p.L
              (fun v ↦ (castScheduleNodeInfo le_rfl (sched v)).cluster)
              (fun v ↦ castScheduleNodeInfo le_rfl (sched v)) := by
            have := hsched.castLE le_rfl
            have hci : (fun v ↦ castClusterNodeInfo le_rfl (info v)) =
                fun v ↦ (castScheduleNodeInfo le_rfl (sched v)).cluster := by
              funext v; rw [hcast_id v, castClusterNodeInfo_rfl]
            rwa [hci] at this
          have hdw' : ∀ x₀ y : V,
              distW G (p.vertexWeight G M
                (fun w ↦ (castScheduleNodeInfo le_rfl (sched w.1)).cluster.shift.1)) x₀ y ≤
                (p.C1 + 1) * (p.D : ℝ) := by
            intro x₀ y
            have heq : (fun w : M ↦ (castScheduleNodeInfo le_rfl (sched w.1)).cluster.shift.1) =
                fun w : M ↦ (info w.1).shift.1 := funext fun w ↦ by rw [hcast_id w.1]
            rw [heq]; exact hdw x₀ y
          exact ⟨hpart', hsched', hdw'⟩
        exact (ENNReal.toReal_mono (precomp_pmf_ne_top _ _)
          (MeasureTheory.OuterMeasure.mono _ hsub)).trans
          (partAndSched_schedule_err_le h hcardV le_rfl hB hpart))
    have hc : ({info | GoodInfo info} : Set _)ᶜ = {info | ¬ GoodInfo info} := rfl
    rw [hc] at hb
    linarith only [hb, hbad_info]
  -- Stage 2b conditional failure probability `≤ 3 * n ^ (-(c + 6))`:
  let FineGood (inM : V → Bool)
      (fs : V → scaleRange p.D → Fin p.K_fine → ScheduleNodeInfo p.TMax p.B) : Prop :=
    let M : Finset V := Finset.univ.filter fun v ↦ inM v = true
    (∀ (j : scaleRange p.D) (k : Fin p.K_fine),
      PartitionGood G M p.TMax p.B (fun v ↦ (fs v j k).cluster) ∧
      ScheduleGood G M p.TMax p.B p.L (fun v ↦ (fs v j k).cluster) (fun v ↦ fs v j k)) ∧
    (∀ (v : V) (j : scaleRange p.D), j.1 ∈ fineGoodScales G M p v →
      (p.K_fine : ℝ) / 2 ≤
        ((Finset.univ.filter fun k : Fin p.K_fine ↦
          HasClusterGap G M (fun w ↦ (fs w.1 j k).cluster.shift.1) v (CompeteParams.rFine j.1) ∧
          ∀ w : M,
            IsClusterWinner G M v (fun u ↦ ((fs u.1 j k).cluster.shift.1 : ℝ)) w →
            (G.dist v w.1 : ℝ) ≤ 100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j.1).card : ℝ))
  have hfail2b : ∀ inM, MISGood inM →
      (((finePrecompProtocol p hB hTfine).run G inM (finePrecompRounds p)).toOuterMeasure
        {fs | ¬ FineGood inM fs}).toReal ≤ 3 * (n : ℝ) ^ (-((c : ℝ) + 6)) := by
    intro inM hM_set
    let M : Finset V := Finset.univ.filter fun v ↦ inM v = true
    have hM_eq : (M : Set V) = {v : V | inM v = true} := by ext v; simp [M]
    have hM : Maximal G.IsIndepSet (M : Set V) := hM_eq.symm ▸ hM_set
    have hinM : ∀ v, inM v = true ↔ v ∈ M := fun v ↦ by simp [M]
    rw [finePrecompProtocol, finePrecompRounds, RadioProtocol.mapOutput_run,
      radioSeqIndex_run _ (fineScaleRounds p) (fun idx ↦ by
        unfold fineScaleRounds
        exact Nat.mul_pos hKf_pos (partAndSchedRounds_pos _ _ _ _ _)),
      PMF.map_comp, PMF.toOuterMeasure_map_apply]
    -- Per-scale bound on `idx : Fin (scaleRange p.D).card`:
    let P_scale (idx : Fin (scaleRange p.D).card) :=
      (radioRepeatCollect
        (partAndSchedProtocol (CompeteParams.βFine (scaleAt p.D idx))
          (p.TFine (scaleAt p.D idx)) p.TMax p.B p.L p.R p.K_peel hB
          (hTfine (scaleAt p.D idx) (scaleAt_mem p.D idx)))
        (partAndSchedRounds (p.TFine (scaleAt p.D idx)) p.B p.L p.R p.K_peel)
        p.K_fine (dfltScheduleNodeInfo p.TMax p.B)).run G inM (fineScaleRounds p idx)
    let ScaleOK (idx : Fin (scaleRange p.D).card)
        (out : V → Fin p.K_fine → ScheduleNodeInfo p.TMax p.B) : Prop :=
      (∀ k : Fin p.K_fine,
        PartitionGood G M p.TMax p.B (fun v ↦ (out v k).cluster) ∧
        ScheduleGood G M p.TMax p.B p.L (fun v ↦ (out v k).cluster) (fun v ↦ out v k)) ∧
      (∀ v : V, scaleAt p.D idx ∈ fineGoodScales G M p v →
        (p.K_fine : ℝ) / 2 ≤
          ((Finset.univ.filter fun k : Fin p.K_fine ↦
            HasClusterGap G M (fun w ↦ (out w.1 k).cluster.shift.1) v
              (CompeteParams.rFine (scaleAt p.D idx)) ∧
            ∀ w : M,
              IsClusterWinner G M v (fun u ↦ ((out u.1 k).cluster.shift.1 : ℝ)) w →
              (G.dist v w.1 : ℝ) ≤ 100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ scaleAt p.D idx).card : ℝ))
    have hscale_fail : ∀ idx : Fin (scaleRange p.D).card,
        ((P_scale idx).toOuterMeasure {out | ¬ ScaleOK idx out}).toReal ≤
          3 * (n : ℝ) ^ (-((c : ℝ) + 7)) := by
      intro idx
      let j := scaleAt p.D idx
      have hj_mem : j ∈ scaleRange p.D := scaleAt_mem p.D idx
      have hTj_le_TC : p.TFine j ≤ p.TCoarse := by
        have hmemD : j ∈ scaleRange D := hpD_eq ▸ hj_mem
        have h2j : (2 : ℝ) ^ j ≤ (D : ℝ) ^ (0.1 : ℝ) := (mem_scaleRange_pow_two_bounds h hmemD).2
        have hDp5 : (D : ℝ) ^ (0.5 : ℝ) ≤ (p.Dp5 : ℝ) := by
          rw [mkCompeteParams_Dp5]; exact Nat.le_ceil _
        have h01_5 : (D : ℝ) ^ (0.1 : ℝ) ≤ (D : ℝ) ^ (0.5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
        have hpow : 2 ^ j ≤ p.Dp5 := by exact_mod_cast (h2j.trans h01_5).trans hDp5
        rw [CompeteParams.TFine_eq, CompeteParams.TCoarse_eq]
        exact Nat.mul_le_mul_left _ hpow
      dsimp only [P_scale, fineScaleRounds]
      rw [radioRepeatCollect_run _ (partAndSchedRounds_pos _ _ _ _ _), PMF.toOuterMeasure_map_apply]
      simp_rw [partAndSchedProtocol_run]
      rw [pmfPi_bind]
      let μInfos := pmfPi fun _ : Fin p.K_fine ↦
        (partitionWithInteriorProtocol (CompeteParams.βFine j) (p.TFine j) p.B p.L p.R).run G inM
          (partitionWithInteriorRounds (p.TFine j) p.B p.L p.R)
      let InfosOK (infos : Fin p.K_fine → V → ClusterNodeInfo (p.TFine j) p.B) : Prop :=
        (∀ k : Fin p.K_fine, PartitionGood G M (p.TFine j) p.B (infos k)) ∧
        (∀ v : V, j ∈ fineGoodScales G M p v →
          (p.K_fine : ℝ) / 2 ≤
            ((Finset.univ.filter fun k : Fin p.K_fine ↦
              HasClusterGap G M (fun w ↦ (infos k w.1).shift.1) v (CompeteParams.rFine j) ∧
              geomClusterMaxDist G M (p.TFine j) v (fun w ↦ (infos k w.1).shift) ≤
                100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j).card : ℝ))
      have hbad_infos : (μInfos.toOuterMeasure {infos | ¬ InfosOK infos}).toReal ≤
          2 * (n : ℝ) ^ (-((c : ℝ) + 7)) := by
        have hsub : {infos | ¬ InfosOK infos} ⊆
            {infos | ∃ k : Fin p.K_fine, ¬ PartitionGood G M (p.TFine j) p.B (infos k)} ∪
            ⋃ v ∈ (Finset.univ : Finset V),
              {infos | j ∈ fineGoodScales G M p v ∧
                ((Finset.univ.filter fun k : Fin p.K_fine ↦
                  HasClusterGap G M (fun w ↦ (infos k w.1).shift.1) v (CompeteParams.rFine j) ∧
                  geomClusterMaxDist G M (p.TFine j) v (fun w ↦ (infos k w.1).shift) ≤
                    100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j).card : ℝ) < (p.K_fine : ℝ) / 2} := by
          intro infos hnot
          by_cases h1 : ∀ k, PartitionGood G M (p.TFine j) p.B (infos k)
          · right
            have h2 : ¬ ∀ v : V, j ∈ fineGoodScales G M p v →
                (p.K_fine : ℝ) / 2 ≤ _ := fun h2 ↦ hnot ⟨h1, h2⟩
            push Not at h2
            rcases h2 with ⟨v, hv, hlt⟩
            exact Set.mem_biUnion (Finset.mem_univ v) ⟨hv, hlt⟩
          · left; push Not at h1; exact h1
        have hmono := (precomp_pmf_mono μInfos hsub).trans (precomp_pmf_union2 μInfos _ _)
        have hpart_all : (μInfos.toOuterMeasure
            {infos | ∃ k : Fin p.K_fine, ¬ PartitionGood G M (p.TFine j) p.B (infos k)}).toReal ≤
            (n : ℝ) ^ (-((c : ℝ) + 7)) := by
          have hub := pmfPi_exists_bad_le (fun _ : Fin p.K_fine ↦
            (partitionWithInteriorProtocol (CompeteParams.βFine j) (p.TFine j) p.B p.L p.R).run G
              inM (partitionWithInteriorRounds (p.TFine j) p.B p.L p.R))
            (fun _ ↦ {info | ¬ PartitionGood G M (p.TFine j) p.B info})
          calc _ ≤ ∑ _k : Fin p.K_fine, (n : ℝ) ^ (-((c : ℝ) + 9)) :=
                hub.trans (Finset.sum_le_sum fun _ _ ↦
                  partAndSched_partition_err_le hconn hM inM hinM h hcardV
                    (CompeteParams.βFine j) hTj_le_TC)
            _ = (p.K_fine : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 9)) := by simp [nsmul_eq_mul]
            _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 9)) := by
                rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hKf_le_n (by positivity)
            _ = (n : ℝ) ^ (-((c : ℝ) + 8)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
            _ ≤ (n : ℝ) ^ (-((c : ℝ) + 7)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        let BadV (v : V) : Set (Fin p.K_fine → V → ClusterNodeInfo (p.TFine j) p.B) :=
          {infos | j ∈ fineGoodScales G M p v ∧
            ((Finset.univ.filter fun k : Fin p.K_fine ↦
              HasClusterGap G M (fun w ↦ (infos k w.1).shift.1) v (CompeteParams.rFine j) ∧
              geomClusterMaxDist G M (p.TFine j) v (fun w ↦ (infos k w.1).shift) ≤
                100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j).card : ℝ) < (p.K_fine : ℝ) / 2}
        have hpool_all :
            (μInfos.toOuterMeasure (⋃ v ∈ (Finset.univ : Finset V), BadV v)).toReal ≤
              (n : ℝ) ^ (-((c : ℝ) + 7)) := by
          have hne_v : ∀ v : V, μInfos.toOuterMeasure (BadV v) ≠ ⊤ := fun v ↦
            precomp_pmf_ne_top μInfos (BadV v)
          have hsum_ne : (∑ v : V, μInfos.toOuterMeasure (BadV v)) ≠ ⊤ :=
            ENNReal.sum_ne_top.mpr fun v _ ↦ hne_v v
          have hbu : (μInfos.toOuterMeasure (⋃ v ∈ (Finset.univ : Finset V), BadV v)).toReal ≤
              ∑ v : V, (μInfos.toOuterMeasure (BadV v)).toReal := by
            calc _ ≤ (∑ v : V, μInfos.toOuterMeasure (BadV v)).toReal :=
                  ENNReal.toReal_mono hsum_ne (MeasureTheory.measure_biUnion_finset_le _ _)
              _ = ∑ v : V, (μInfos.toOuterMeasure (BadV v)).toReal :=
                  ENNReal.toReal_sum fun v _ ↦ hne_v v
          have hv_le : ∀ v : V, (μInfos.toOuterMeasure (BadV v)).toReal ≤
              (n : ℝ) ^ (-((c : ℝ) + 10)) := by
            intro v
            by_cases hjg : j ∈ fineGoodScales G M p v
            · have hmarg : μInfos.map (fun infos (k : Fin p.K_fine) (w : M) ↦ (infos k w.1).shift) =
                  Cslib.Probability.PMF.pi fun _ : Fin p.K_fine ↦
                    geomShiftTruncPMF M (CompeteParams.βFine j) (p.TFine j) := by
                dsimp only [μInfos]
                rw [← pmfPi_map (f := fun _ (out : V → ClusterNodeInfo (p.TFine j) p.B) (w : M) ↦
                  (out w.1).shift)]
                have heq : (fun _ : Fin p.K_fine ↦
                    ((partitionWithInteriorProtocol (CompeteParams.βFine j) (p.TFine j)
                        p.B p.L p.R).run G inM
                      (partitionWithInteriorRounds (p.TFine j) p.B p.L p.R)).map
                      (fun out (w : M) ↦ (out w.1).shift)) =
                    fun _ : Fin p.K_fine ↦
                      geomShiftTruncPMF M (CompeteParams.βFine j) (p.TFine j) :=
                  funext fun _ ↦ partitionWithInteriorProtocol_marginal_shift G
                    (CompeteParams.βFine j) (p.TFine j) p.B p.L p.R hRL_pos M inM
                rw [heq, pmfPi_eq_pi]
              have hpre : BadV v =
                  (fun infos (k : Fin p.K_fine) (w : M) ↦ (infos k w.1).shift) ⁻¹'
                    {gs | ((Finset.univ.filter fun k : Fin p.K_fine ↦
                      HasClusterGap G M (fun w ↦ (gs k w).1) v (CompeteParams.rFine j) ∧
                      geomClusterMaxDist G M (p.TFine j) v (gs k) ≤
                        100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j).card : ℝ) < (p.K_fine : ℝ) / 2}
                          := by
                ext infos; simp [BadV, hjg]
              rw [hpre, ← PMF.toOuterMeasure_map_apply, hmarg]
              exact finePoolGood_whp hM h hcardV v hjg
            · have hemp : BadV v = ∅ := by ext infos; simp [BadV, hjg]
              rw [hemp]; simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]; positivity
          calc _ ≤ ∑ _v : V, (n : ℝ) ^ (-((c : ℝ) + 10)) :=
            hbu.trans (Finset.sum_le_sum fun v _ ↦ hv_le v)
            _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 10)) := by
                rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul, Real.rpow_one]
            _ = (n : ℝ) ^ (-((c : ℝ) + 9)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
            _ ≤ (n : ℝ) ^ (-((c : ℝ) + 7)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        linarith only [hmono, hpart_all, hpool_all]
      have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le μInfos
        (fun infos ↦ pmfPi fun k : Fin p.K_fine ↦
          ((buildScheduleProtocol (p.TFine j) p.B p.L p.R p.K_peel hB).run G (infos k)
            (buildScheduleRounds (p.TFine j) p.B p.L p.R p.K_peel)).map
            (fun sched v ↦ castScheduleNodeInfo (hTfine j hj_mem) (sched v)))
        {infos | InfosOK infos}
        ((fun tbl v k ↦ tbl k v) ⁻¹' {out | ¬ ScaleOK idx out})
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-((c : ℝ) + 7)))
        (fun infos _ ⟨hparts, hpools⟩ ↦ by
          have hsub : (fun (tbl : Fin p.K_fine → V → ScheduleNodeInfo p.TMax p.B) v k ↦ tbl k v) ⁻¹'
                {out | ¬ ScaleOK idx out} ⊆
              {tbl | ∃ k : Fin p.K_fine,
                ¬ (PartitionGood G M p.TMax p.B (fun v ↦ (tbl k v).cluster) ∧
                   ScheduleGood G M p.TMax p.B p.L (fun v ↦ (tbl k v).cluster) (tbl k) ∧
                   ∀ v, (tbl k v).cluster =
                     castClusterNodeInfo (hTfine j hj_mem) (infos k v))} := by
            intro tbl hnot
            by_contra hno
            have hall : ∀ k : Fin p.K_fine,
                PartitionGood G M p.TMax p.B (fun v ↦ (tbl k v).cluster) ∧
                ScheduleGood G M p.TMax p.B p.L (fun v ↦ (tbl k v).cluster) (tbl k) ∧
                ∀ v, (tbl k v).cluster =
                  castClusterNodeInfo (hTfine j hj_mem) (infos k v) := fun k ↦ by
              by_contra hbad; exact hno ⟨k, hbad⟩
            apply hnot
            refine ⟨fun k ↦ ⟨(hall k).1, (hall k).2.1⟩, fun v hjg ↦ ?_⟩
            have hpool_v := hpools v hjg
            have hsub_f :
                (Finset.univ.filter fun k : Fin p.K_fine ↦
                  HasClusterGap G M (fun w ↦ (infos k w.1).shift.1) v (CompeteParams.rFine j) ∧
                  geomClusterMaxDist G M (p.TFine j) v (fun w ↦ (infos k w.1).shift) ≤
                    100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j) ⊆
                (Finset.univ.filter fun k : Fin p.K_fine ↦
                  HasClusterGap G M (fun w ↦ (tbl k w.1).cluster.shift.1) v
                    (CompeteParams.rFine j) ∧
                  ∀ w : M,
                    IsClusterWinner G M v (fun u ↦ ((tbl k u.1).cluster.shift.1 : ℝ)) w →
                    (G.dist v w.1 : ℝ) ≤ 100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j) := by
              intro k hk
              rcases Finset.mem_filter.mp hk with ⟨_, hgap, hmax⟩
              have hsh : ∀ u : M, (tbl k u.1).cluster.shift.1 = (infos k u.1).shift.1 := fun u ↦ by
                rw [(hall k).2.2 u.1, castClusterNodeInfo_shift_val]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, fun w hwin ↦ ?_⟩
              · convert hgap using 1; funext u; exact hsh u
              · have hwin' : IsClusterWinner G M v (fun u ↦ ((infos k u.1).shift : ℝ)) w := by
                  convert hwin using 1; funext u; simp [hsh u]
                exact (dist_le_geomClusterMaxDist_of_isClusterWinner G M (p.TFine j) v
                  (fun u ↦ (infos k u.1).shift) hwin').trans hmax
            have hcard_le : (((Finset.univ.filter fun k : Fin p.K_fine ↦
                HasClusterGap G M (fun w ↦ (infos k w.1).shift.1) v (CompeteParams.rFine j) ∧
                geomClusterMaxDist G M (p.TFine j) v (fun w ↦ (infos k w.1).shift) ≤
                  100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j).card : ℝ)) ≤
                (((Finset.univ.filter fun k : Fin p.K_fine ↦
                  HasClusterGap G M (fun w ↦ (tbl k w.1).cluster.shift.1) v
                    (CompeteParams.rFine j) ∧
                  ∀ w : M,
                    IsClusterWinner G M v (fun u ↦ ((tbl k u.1).cluster.shift.1 : ℝ)) w →
                    (G.dist v w.1 : ℝ) ≤ 100000 * (p.lamAlpha : ℝ) * (2 : ℝ) ^ j).card : ℝ)) := by
              exact_mod_cast Finset.card_le_card hsub_f
            exact hpool_v.trans hcard_le
          let BadSc (k : Fin p.K_fine) : Set (V → ScheduleNodeInfo p.TMax p.B) :=
            {sc | ¬ (PartitionGood G M p.TMax p.B (fun v ↦ (sc v).cluster) ∧
              ScheduleGood G M p.TMax p.B p.L (fun v ↦ (sc v).cluster) sc ∧
              ∀ v, (sc v).cluster = castClusterNodeInfo (hTfine j hj_mem) (infos k v))}
          have hmono := precomp_pmf_mono (pmfPi fun k : Fin p.K_fine ↦
              ((buildScheduleProtocol (p.TFine j) p.B p.L p.R p.K_peel hB).run G (infos k)
                (buildScheduleRounds (p.TFine j) p.B p.L p.R p.K_peel)).map
                (fun sched v ↦ castScheduleNodeInfo (hTfine j hj_mem) (sched v))) hsub
          have hub := pmfPi_exists_bad_le
            (fun k : Fin p.K_fine ↦
              ((buildScheduleProtocol (p.TFine j) p.B p.L p.R p.K_peel hB).run G (infos k)
                (buildScheduleRounds (p.TFine j) p.B p.L p.R p.K_peel)).map
                (fun sched v ↦ castScheduleNodeInfo (hTfine j hj_mem) (sched v))) BadSc
          have hk_le : ∀ k : Fin p.K_fine,
              ((((buildScheduleProtocol (p.TFine j) p.B p.L p.R p.K_peel hB).run G (infos k)
                  (buildScheduleRounds (p.TFine j) p.B p.L p.R p.K_peel)).map
                (fun sched v ↦ castScheduleNodeInfo (hTfine j hj_mem) (sched v))).toOuterMeasure
                (BadSc k)).toReal ≤ (n : ℝ) ^ (-((c : ℝ) + 8)) := by
            intro k
            rw [PMF.toOuterMeasure_map_apply]
            have hsub_k :
                (fun sched v ↦ castScheduleNodeInfo (hTfine j hj_mem) (sched v)) ⁻¹' BadSc k ⊆
                {sched | ¬ ScheduleGood G M (p.TFine j) p.B p.L (infos k) sched} := by
              intro sched hnot hsched
              apply hnot
              have hceq : ∀ v, (castScheduleNodeInfo (hTfine j hj_mem) (sched v)).cluster =
                  castClusterNodeInfo (hTfine j hj_mem) (infos k v) := fun v ↦ by
                rw [castScheduleNodeInfo_cluster, hsched.cluster_eq v]
              have hpart' : PartitionGood G M p.TMax p.B
                  (fun v ↦ (castScheduleNodeInfo (hTfine j hj_mem) (sched v)).cluster) := by
                have := (hparts k).castLE (hTfine j hj_mem)
                simpa [hceq] using this
              have hsched' : ScheduleGood G M p.TMax p.B p.L
                  (fun v ↦ (castScheduleNodeInfo (hTfine j hj_mem) (sched v)).cluster)
                  (fun v ↦ castScheduleNodeInfo (hTfine j hj_mem) (sched v)) := by
                have := hsched.castLE (hTfine j hj_mem)
                simpa [hceq] using this
              exact ⟨hpart', hsched', hceq⟩
            exact (precomp_pmf_mono _ hsub_k).trans
              (partAndSched_schedule_err_le h hcardV hTj_le_TC hB (hparts k))
          calc _ ≤ ∑ _k : Fin p.K_fine, (n : ℝ) ^ (-((c : ℝ) + 8)) :=
                (hmono.trans hub).trans (Finset.sum_le_sum fun k _ ↦ hk_le k)
            _ = (p.K_fine : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 8)) := by simp [nsmul_eq_mul]
            _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 8)) := by
                rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hKf_le_n (by positivity)
            _ = (n : ℝ) ^ (-((c : ℝ) + 7)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring)
      have hc : ({infos | InfosOK infos} : Set _)ᶜ = {infos | ¬ InfosOK infos} := rfl
      rw [hc] at hb
      linarith only [hb, hbad_infos]
    have hsub_all :
        ((fun (tbl : Fin (scaleRange p.D).card → V → Fin p.K_fine → ScheduleNodeInfo p.TMax p.B)
            (v : V) (j : scaleRange p.D) ↦ tbl ((scaleAtEquiv p.D).symm j) v) ⁻¹'
          {fs | ¬ FineGood inM fs}) ⊆
        {tbl | ∃ idx : Fin (scaleRange p.D).card, ¬ ScaleOK idx (tbl idx)} := by
      intro tbl hnot
      by_contra hno
      have hall : ∀ idx : Fin (scaleRange p.D).card, ScaleOK idx (tbl idx) := fun idx ↦ by
        by_contra hbad; exact hno ⟨idx, hbad⟩
      apply hnot
      refine ⟨fun j k ↦ (hall ((scaleAtEquiv p.D).symm j)).1 k, fun v j hjg ↦ ?_⟩
      let idx := (scaleAtEquiv p.D).symm j
      have hjeq : scaleAt p.D idx = j.1 := by
        have := (scaleAtEquiv p.D).apply_symm_apply j
        exact congrArg Subtype.val this
      have hsc := (hall idx).2 v (hjeq.symm ▸ hjg)
      simpa only [hjeq] using hsc
    have hmono := precomp_pmf_mono (pmfPi P_scale) hsub_all
    have hub := pmfPi_exists_bad_le P_scale (fun idx ↦ {out | ¬ ScaleOK idx out})
    calc _ ≤ ∑ _idx : Fin (scaleRange p.D).card, 3 * (n : ℝ) ^ (-((c : ℝ) + 7)) :=
          (hmono.trans hub).trans (Finset.sum_le_sum fun idx _ ↦ hscale_fail idx)
      _ = ((scaleRange p.D).card : ℝ) * (3 * (n : ℝ) ^ (-((c : ℝ) + 7))) := by simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (1 : ℝ) * (3 * (n : ℝ) ^ (-((c : ℝ) + 7))) := by
          rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hScard_le_n (by positivity)
      _ = 3 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 7))) := by ring
      _ = 3 * (n : ℝ) ^ (-((c : ℝ) + 6)) := by rw [← Real.rpow_add hn_pos]; congr 2; ring
  -- Stage 2c conditional failure probability `≤ 3 * n ^ (-(c + 7))`:
  let BgGood (inM : V → Bool) (bs : V → Fin p.K_bg → ScheduleNodeInfo p.TMax p.B) : Prop :=
    let M : Finset V := Finset.univ.filter fun v ↦ inM v = true
    (∀ k : Fin p.K_bg,
      PartitionGood G M p.TMax p.B (fun v ↦ (bs v k).cluster) ∧
      ScheduleGood G M p.TMax p.B p.L (fun v ↦ (bs v k).cluster) (fun v ↦ bs v k) ∧
      (∀ v, (bs v k).cluster.shift.1 ≤ p.TBg)) ∧
    (∀ (hKbg : 0 < p.K_bg) (v : V) (start : Fin p.K_bg), ∃ off : Fin p.K_win,
      HasClusterGap G M (fun w ↦ (bs w.1 ⟨(start.1 + off.1) % p.K_bg,
        Nat.mod_lt _ hKbg⟩).cluster.shift.1) v p.rBg)
  have hfail2c : ∀ inM, MISGood inM →
      (((bgPrecompProtocol p hB hTbg).run G inM (bgPrecompRounds p)).toOuterMeasure
        {bs | ¬ BgGood inM bs}).toReal ≤ 3 * (n : ℝ) ^ (-((c : ℝ) + 7)) := by
    intro inM hM_set
    let M : Finset V := Finset.univ.filter fun v ↦ inM v = true
    have hM_eq : (M : Set V) = {v : V | inM v = true} := by ext v; simp [M]
    have hM : Maximal G.IsIndepSet (M : Set V) := hM_eq.symm ▸ hM_set
    have hinM : ∀ v, inM v = true ↔ v ∈ M := fun v ↦ by simp [M]
    have hTBg_le_TC : p.TBg ≤ p.TCoarse := by
      have hDp1_le : p.Dp1 ≤ p.Dp5 := by
        rw [mkCompeteParams_Dp1, mkCompeteParams_Dp5]
        exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num))
      rw [CompeteParams.TBg_eq, CompeteParams.TCoarse_eq]
      exact Nat.mul_le_mul_left _ hDp1_le
    rw [bgPrecompProtocol, bgPrecompRounds,
      radioRepeatCollect_run _ (partAndSchedRounds_pos _ _ _ _ _), PMF.toOuterMeasure_map_apply]
    simp_rw [partAndSchedProtocol_run]
    rw [pmfPi_bind]
    let μInfos := pmfPi fun _ : Fin p.K_bg ↦
      (partitionWithInteriorProtocol p.βBg p.TBg p.B p.L p.R).run G inM
        (partitionWithInteriorRounds p.TBg p.B p.L p.R)
    let InfosOK (infos : Fin p.K_bg → V → ClusterNodeInfo p.TBg p.B) : Prop :=
      (∀ k : Fin p.K_bg, PartitionGood G M p.TBg p.B (infos k)) ∧
      (∀ (v : V) (start : Fin p.K_bg), ∃ off : Fin p.K_win,
        HasClusterGap G M (fun w ↦ (infos ⟨(start.1 + off.1) % p.K_bg,
          Nat.mod_lt _ hKbg_pos⟩ w.1).shift.1) v p.rBg)
    have hbad_infos : (μInfos.toOuterMeasure {infos | ¬ InfosOK infos}).toReal ≤
        2 * (n : ℝ) ^ (-((c : ℝ) + 7)) := by
      have hsub : {infos | ¬ InfosOK infos} ⊆
          {infos | ∃ k : Fin p.K_bg, ¬ PartitionGood G M p.TBg p.B (infos k)} ∪
          {infos | ¬ ∀ (v : V) (start : Fin p.K_bg), ∃ off : Fin p.K_win,
            HasClusterGap G M (fun w ↦ (infos ⟨(start.1 + off.1) % p.K_bg,
              Nat.mod_lt _ hKbg_pos⟩ w.1).shift.1) v p.rBg} := by
        intro infos hnot
        by_cases h1 : ∀ k, PartitionGood G M p.TBg p.B (infos k)
        · right; intro h2; exact hnot ⟨h1, h2⟩
        · left; push Not at h1; exact h1
      have hmono := (precomp_pmf_mono μInfos hsub).trans (precomp_pmf_union2 μInfos _ _)
      have hpart_all : (μInfos.toOuterMeasure
          {infos | ∃ k : Fin p.K_bg, ¬ PartitionGood G M p.TBg p.B (infos k)}).toReal ≤
          (n : ℝ) ^ (-((c : ℝ) + 7)) := by
        have hub := pmfPi_exists_bad_le (fun _ : Fin p.K_bg ↦
          (partitionWithInteriorProtocol p.βBg p.TBg p.B p.L p.R).run G inM
            (partitionWithInteriorRounds p.TBg p.B p.L p.R))
          (fun _ ↦ {info | ¬ PartitionGood G M p.TBg p.B info})
        calc _ ≤ ∑ _k : Fin p.K_bg, (n : ℝ) ^ (-((c : ℝ) + 9)) :=
              hub.trans (Finset.sum_le_sum fun _ _ ↦
                partAndSched_partition_err_le hconn hM inM hinM h hcardV p.βBg hTBg_le_TC)
          _ = (p.K_bg : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 9)) := by simp [nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 9)) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hKbg_le_n (by positivity)
          _ = (n : ℝ) ^ (-((c : ℝ) + 8)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
          _ ≤ (n : ℝ) ^ (-((c : ℝ) + 7)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hpool : (μInfos.toOuterMeasure
          {infos | ¬ ∀ (v : V) (start : Fin p.K_bg), ∃ off : Fin p.K_win,
            HasClusterGap G M (fun w ↦ (infos ⟨(start.1 + off.1) % p.K_bg,
              Nat.mod_lt _ hKbg_pos⟩ w.1).shift.1) v p.rBg}).toReal ≤
          (n : ℝ) ^ (-((c : ℝ) + 7)) := by
        have hmarg : μInfos.map (fun infos (k : Fin p.K_bg) (w : M) ↦ (infos k w.1).shift) =
            Cslib.Probability.PMF.pi fun _ : Fin p.K_bg ↦ geomShiftTruncPMF M p.βBg p.TBg := by
          dsimp only [μInfos]
          rw [← pmfPi_map (f := fun _ (out : V → ClusterNodeInfo p.TBg p.B) (w : M) ↦
            (out w.1).shift)]
          have heq : (fun _ : Fin p.K_bg ↦
              ((partitionWithInteriorProtocol p.βBg p.TBg p.B p.L p.R).run G inM
                (partitionWithInteriorRounds p.TBg p.B p.L p.R)).map
                (fun out (w : M) ↦ (out w.1).shift)) =
              fun _ : Fin p.K_bg ↦ geomShiftTruncPMF M p.βBg p.TBg :=
            funext fun _ ↦ partitionWithInteriorProtocol_marginal_shift G p.βBg p.TBg p.B p.L p.R
              hRL_pos M inM
          rw [heq, pmfPi_eq_pi]
        have hpre :
            {infos : Fin p.K_bg → V → ClusterNodeInfo p.TBg p.B |
              ¬ ∀ (v : V) (start : Fin p.K_bg), ∃ off : Fin p.K_win,
                HasClusterGap G M (fun w ↦ (infos ⟨(start.1 + off.1) % p.K_bg,
                  Nat.mod_lt _ hKbg_pos⟩ w.1).shift.1) v p.rBg} =
            (fun infos (k : Fin p.K_bg) (w : M) ↦ (infos k w.1).shift) ⁻¹'
              {gs | ¬ ∀ (v : V) (start : Fin p.K_bg), ∃ off : Fin p.K_win,
                HasClusterGap G M (fun w ↦ (gs ⟨(start.1 + off.1) % p.K_bg,
                  Nat.mod_lt _ hKbg_pos⟩ w).1) v p.rBg} := by
          ext infos; rfl
        rw [hpre, ← PMF.toOuterMeasure_map_apply, hmarg]
        exact (bgPoolGood_whp hM h hcardV hKbg_pos).trans
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
      linarith only [hmono, hpart_all, hpool]
    have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le μInfos
      (fun infos ↦ pmfPi fun k : Fin p.K_bg ↦
        ((buildScheduleProtocol p.TBg p.B p.L p.R p.K_peel hB).run G (infos k)
          (buildScheduleRounds p.TBg p.B p.L p.R p.K_peel)).map
          (fun sched v ↦ castScheduleNodeInfo hTbg (sched v)))
      {infos | InfosOK infos}
      ((fun tbl v k ↦ tbl k v) ⁻¹' {bs | ¬ BgGood inM bs})
      (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (-((c : ℝ) + 7)))
      (fun infos _ ⟨hparts, hpool⟩ ↦ by
        have hsub : (fun (tbl : Fin p.K_bg → V → ScheduleNodeInfo p.TMax p.B) v k ↦ tbl k v) ⁻¹'
              {bs | ¬ BgGood inM bs} ⊆
            {tbl | ∃ k : Fin p.K_bg,
              ¬ (PartitionGood G M p.TMax p.B (fun v ↦ (tbl k v).cluster) ∧
                 ScheduleGood G M p.TMax p.B p.L (fun v ↦ (tbl k v).cluster) (tbl k) ∧
                 ∀ v, (tbl k v).cluster = castClusterNodeInfo hTbg (infos k v))} := by
          intro tbl hnot
          by_contra hno
          have hall : ∀ k : Fin p.K_bg,
              PartitionGood G M p.TMax p.B (fun v ↦ (tbl k v).cluster) ∧
              ScheduleGood G M p.TMax p.B p.L (fun v ↦ (tbl k v).cluster) (tbl k) ∧
              ∀ v, (tbl k v).cluster = castClusterNodeInfo hTbg (infos k v) := fun k ↦ by
            by_contra hbad; exact hno ⟨k, hbad⟩
          apply hnot
          refine ⟨fun k ↦ ⟨(hall k).1, (hall k).2.1, fun v ↦ ?_⟩, fun _ v start ↦ ?_⟩
          · rw [(hall k).2.2 v, castClusterNodeInfo_shift_val]
            exact Nat.lt_succ_iff.mp (infos k v).shift.2
          · rcases hpool v start with ⟨off, hoff⟩
            refine ⟨off, ?_⟩
            convert hoff using 1
            funext w
            rw [(hall ⟨(start.1 + off.1) % p.K_bg, Nat.mod_lt _ hKbg_pos⟩).2.2 w.1,
              castClusterNodeInfo_shift_val]
        let BadSc (k : Fin p.K_bg) : Set (V → ScheduleNodeInfo p.TMax p.B) :=
          {sc | ¬ (PartitionGood G M p.TMax p.B (fun v ↦ (sc v).cluster) ∧
            ScheduleGood G M p.TMax p.B p.L (fun v ↦ (sc v).cluster) sc ∧
            ∀ v, (sc v).cluster = castClusterNodeInfo hTbg (infos k v))}
        have hmono := precomp_pmf_mono (pmfPi fun k : Fin p.K_bg ↦
            ((buildScheduleProtocol p.TBg p.B p.L p.R p.K_peel hB).run G (infos k)
              (buildScheduleRounds p.TBg p.B p.L p.R p.K_peel)).map
              (fun sched v ↦ castScheduleNodeInfo hTbg (sched v))) hsub
        have hub := pmfPi_exists_bad_le
          (fun k : Fin p.K_bg ↦
            ((buildScheduleProtocol p.TBg p.B p.L p.R p.K_peel hB).run G (infos k)
              (buildScheduleRounds p.TBg p.B p.L p.R p.K_peel)).map
              (fun sched v ↦ castScheduleNodeInfo hTbg (sched v))) BadSc
        have hk_le : ∀ k : Fin p.K_bg,
            ((((buildScheduleProtocol p.TBg p.B p.L p.R p.K_peel hB).run G (infos k)
                (buildScheduleRounds p.TBg p.B p.L p.R p.K_peel)).map
              (fun sched v ↦ castScheduleNodeInfo hTbg (sched v))).toOuterMeasure
              (BadSc k)).toReal ≤ (n : ℝ) ^ (-((c : ℝ) + 8)) := by
          intro k
          rw [PMF.toOuterMeasure_map_apply]
          have hsub_k : (fun sched v ↦ castScheduleNodeInfo hTbg (sched v)) ⁻¹' BadSc k ⊆
              {sched | ¬ ScheduleGood G M p.TBg p.B p.L (infos k) sched} := by
            intro sched hnot hsched
            apply hnot
            have hceq : ∀ v, (castScheduleNodeInfo hTbg (sched v)).cluster =
                castClusterNodeInfo hTbg (infos k v) := fun v ↦ by
              rw [castScheduleNodeInfo_cluster, hsched.cluster_eq v]
            have hpart' : PartitionGood G M p.TMax p.B
                (fun v ↦ (castScheduleNodeInfo hTbg (sched v)).cluster) := by
              have := (hparts k).castLE hTbg
              simpa [hceq] using this
            have hsched' : ScheduleGood G M p.TMax p.B p.L
                (fun v ↦ (castScheduleNodeInfo hTbg (sched v)).cluster)
                (fun v ↦ castScheduleNodeInfo hTbg (sched v)) := by
              have := hsched.castLE hTbg
              simpa [hceq] using this
            exact ⟨hpart', hsched', hceq⟩
          exact (precomp_pmf_mono _ hsub_k).trans
            (partAndSched_schedule_err_le h hcardV hTBg_le_TC hB (hparts k))
        calc _ ≤ ∑ _k : Fin p.K_bg, (n : ℝ) ^ (-((c : ℝ) + 8)) :=
              (hmono.trans hub).trans (Finset.sum_le_sum fun k _ ↦ hk_le k)
          _ = (p.K_bg : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 8)) := by simp [nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-((c : ℝ) + 8)) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hKbg_le_n (by positivity)
          _ = (n : ℝ) ^ (-((c : ℝ) + 7)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring)
    have hc : ({infos | InfosOK infos} : Set _)ᶜ = {infos | ¬ InfosOK infos} := rfl
    rw [hc] at hb
    linarith only [hb, hbad_infos]
  -- Chain Stages 1 → 2a → 2b → 2c via `toOuterMeasure_bind_failure_toReal_le`:
  rw [stages1to2Protocol, stages1to2Rounds, RadioProtocol.mapOutput_run, RadioProtocol.seq_run,
    RadioProtocol.mapOutput_run, RadioProtocol.seq_run, RadioProtocol.mapOutput_run,
    RadioProtocol.seq_run, RadioProtocol.mapOutput_run, PMF.toOuterMeasure_map_apply]
  let μ1 := (misPrecompProtocol p).run G (fun _ ↦ ()) (misPrecompRounds p)
  let μ2a := (μ1.map fun inM v ↦ (inM v, inM v)).bind fun x ↦
    ((coarsePrecompProtocol p hB).withCarry Bool).run G x (coarsePrecompRounds p)
  let μ2b := (μ2a.map fun cs v ↦ ((cs v).2, ((cs v).2, (cs v).1))).bind fun x ↦
    ((finePrecompProtocol p hB hTfine).withCarry (Bool × ScheduleNodeInfo p.TCoarse p.B)).run
      G x (finePrecompRounds p)
  let G2a (x : V → ScheduleNodeInfo p.TCoarse p.B × Bool) : Prop :=
    MISGood (fun v ↦ (x v).2) ∧ CoarseGood (fun v ↦ (x v).2) (fun v ↦ (x v).1)
  let G2b (x : V → (scaleRange p.D → Fin p.K_fine → ScheduleNodeInfo p.TMax p.B) ×
      (Bool × ScheduleNodeInfo p.TCoarse p.B)) : Prop :=
    MISGood (fun v ↦ (x v).2.1) ∧ CoarseGood (fun v ↦ (x v).2.1) (fun v ↦ (x v).2.2) ∧
    FineGood (fun v ↦ (x v).2.1) (fun v ↦ (x v).1)
  have h2a_fail : (μ2a.toOuterMeasure {x | ¬ G2a x}).toReal ≤
      (n : ℝ) ^ (-(p.cIn : ℝ)) + 3 * (n : ℝ) ^ (-((c : ℝ) + 8)) := by
    dsimp only [μ2a]
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le μ1
      (fun inM ↦ ((coarsePrecompProtocol p hB).withCarry Bool).run G (fun v ↦ (inM v, inM v))
        (coarsePrecompRounds p))
      {inM | MISGood inM} {x | ¬ G2a x}
      (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) ^ (-((c : ℝ) + 8)))
      (fun inM _ hmis ↦ by
        rw [RadioProtocol.withCarry_run, PMF.toOuterMeasure_map_apply]
        have hsub : (fun out v ↦ (out v, inM v)) ⁻¹' {x | ¬ G2a x} ⊆
            {cs | ¬ CoarseGood inM cs} := fun cs hnot hc ↦ hnot ⟨hmis, hc⟩
        exact (precomp_pmf_mono _ hsub).trans (hfail2a inM hmis))
    have hc : ({inM | MISGood inM} : Set _)ᶜ = {inM | ¬ MISGood inM} := rfl
    rw [hc] at hb
    dsimp only [μ1, MISGood] at hb ⊢
    linarith only [hb, hfail1]
  have h2b_fail : (μ2b.toOuterMeasure {x | ¬ G2b x}).toReal ≤
      (n : ℝ) ^ (-(p.cIn : ℝ)) + 3 * (n : ℝ) ^ (-((c : ℝ) + 8)) +
        3 * (n : ℝ) ^ (-((c : ℝ) + 6)) := by
    dsimp only [μ2b]
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le μ2a
      (fun cs ↦ ((finePrecompProtocol p hB hTfine).withCarry
          (Bool × ScheduleNodeInfo p.TCoarse p.B)).run G
        (fun v ↦ ((cs v).2, ((cs v).2, (cs v).1))) (finePrecompRounds p))
      {x | G2a x} {x | ¬ G2b x}
      (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) ^ (-((c : ℝ) + 6)))
      (fun cs _ ⟨hmis, hco⟩ ↦ by
        rw [RadioProtocol.withCarry_run, PMF.toOuterMeasure_map_apply]
        have hsub : (fun out v ↦ (out v, ((cs v).2, (cs v).1))) ⁻¹' {x | ¬ G2b x} ⊆
            {fs | ¬ FineGood (fun v ↦ (cs v).2) fs} := fun fs hnot hf ↦ hnot ⟨hmis, hco, hf⟩
        exact (precomp_pmf_mono _ hsub).trans (hfail2b _ hmis))
    have hc : ({x | G2a x} : Set _)ᶜ = {x | ¬ G2a x} := rfl
    rw [hc] at hb
    linarith only [hb, h2a_fail]
  -- Final step: Stage 2c on `μ2b`:
  let mkCl (out : V → (Fin p.K_bg → ScheduleNodeInfo p.TMax p.B) ×
      (Bool × ScheduleNodeInfo p.TCoarse p.B ×
        (scaleRange p.D → Fin p.K_fine → ScheduleNodeInfo p.TMax p.B))) :
      V → PrecompClusterings p :=
    fun v ↦ PrecompClusterings.mk (out v).2.1 (out v).2.2.1 (out v).2.2.2 (out v).1
  rw [PMF.bind_map]
  dsimp only [Function.comp_def]
  have hb := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le μ2b
    (fun fs ↦ ((bgPrecompProtocol p hB hTbg).withCarry
        (Bool × ScheduleNodeInfo p.TCoarse p.B ×
          (scaleRange p.D → Fin p.K_fine → ScheduleNodeInfo p.TMax p.B))).run G
      (fun v ↦ ((fs v).2.1, ((fs v).2.1, (fs v).2.2, (fs v).1))) (bgPrecompRounds p))
    {x | G2b x} (mkCl ⁻¹' {cl | ¬ ClusteringsGood G p cl})
    (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ) ^ (-((c : ℝ) + 7)))
    (fun fs _ ⟨hmis, hco, hfi⟩ ↦ by
      rw [RadioProtocol.withCarry_run, PMF.toOuterMeasure_map_apply]
      have hsub : (fun out v ↦ (out v, ((fs v).2.1, (fs v).2.2, (fs v).1))) ⁻¹'
          (mkCl ⁻¹' {cl | ¬ ClusteringsGood G p cl}) ⊆
          {bs | ¬ BgGood (fun v ↦ (fs v).2.1) bs} := fun bs hnot hbg ↦ hnot
        ⟨by simpa [precompMIS] using hmis, hco.1, hco.2.1, hco.2.2,
          fun j k ↦ (hfi.1 j k).1, fun j k ↦ (hfi.1 j k).2, hfi.2,
          fun k ↦ (hbg.1 k).1, fun k ↦ (hbg.1 k).2.1, fun k ↦ (hbg.1 k).2.2, hbg.2⟩
      exact (precomp_pmf_mono _ hsub).trans (hfail2c _ hmis))
  have hc : ({x | G2b x} : Set _)ᶜ = {x | ¬ G2b x} := rfl
  rw [hc] at hb
  have h10_le : (n : ℝ) ^ (-(p.cIn : ℝ)) + 3 * (n : ℝ) ^ (-((c : ℝ) + 8)) +
      3 * (n : ℝ) ^ (-((c : ℝ) + 6)) + 3 * (n : ℝ) ^ (-((c : ℝ) + 7)) ≤
      (n : ℝ) ^ (-((c : ℝ) + 5)) := by
    have ha : (n : ℝ) ^ (-(p.cIn : ℝ)) ≤ (n : ℝ) ^ (-((c : ℝ) + 6)) := by
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      rw [hpcIn_eq]; push_cast; linarith
    have hb1 : (n : ℝ) ^ (-((c : ℝ) + 8)) ≤ (n : ℝ) ^ (-((c : ℝ) + 6)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hc1 : (n : ℝ) ^ (-((c : ℝ) + 7)) ≤ (n : ℝ) ^ (-((c : ℝ) + 6)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h10n : 10 * (n : ℝ) ^ (-((c : ℝ) + 6)) ≤ (n : ℝ) ^ (-((c : ℝ) + 5)) := by
      have hsplit : (n : ℝ) ^ (-((c : ℝ) + 6)) =
          (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-((c : ℝ) + 5)) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      have h10 : 10 * (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg_one, mul_inv_le_iff₀ hn_pos, one_mul]
        exact_mod_cast le_trans (by norm_num : 10 ≤ 1024) (le_trans hD1024 h.hD_le)
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (-((c : ℝ) + 5)) := by positivity
      nlinarith only [h10, hnn]
    linarith only [ha, hb1, hc1, h10n]
  linarith only [hb, h2b_fail, h10_le]

/-- **Stage 4 High-Probability Correctness Theorem**: conditioned on any `ClusteringsGood`
clustering configuration `cl` and ANY sampled `rawSeq`, `stage4Protocol` produces `DissemGood`
with failure probability at most `n ^ (-(c + 5))`. -/
theorem stage4Protocol_correct_whp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {n D α c sBound : ℕ} (h : LargeDiamRegime n D c sBound)
    (hcardV : Fintype.card V = n)
    {cl : V → PrecompClusterings (mkCompeteParams n D α c sBound)}
    (hcl : ClusteringsGood G (mkCompeteParams n D α c sBound) cl)
    (rawSeq : V → Fin (mkCompeteParams n D α c sBound).QSeq →
      scaleRange (mkCompeteParams n D α c sBound).D ×
        Fin (mkCompeteParams n D α c sBound).K_fine) :
    let p := mkCompeteParams n D α c sBound
    (((stage4Protocol p).run G (fun v ↦ (cl v, rawSeq v)) (stage4Rounds p)).toOuterMeasure
      {out | ¬ DissemGood cl rawSeq out}).toReal ≤
      (n : ℝ) ^ (-((c : ℝ) + 5)) := by
  intro p
  have hn := h.hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hD1024 := largeDiam_D_ge_1024 h
  have hD_le_n : (D : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.hD_le
  have hpL_eq : p.L = Nat.clog 2 n + 2 := mkCompeteParams_L n D α c sBound
  have hpcIn_eq : p.cIn = c + 12 := mkCompeteParams_cIn n D α c sBound
  have hL_ge2 : 2 ≤ p.L := by rw [hpL_eq]; exact Nat.le_add_left 2 (Nat.clog 2 n)
  have hR_pos : 0 < p.R := by rw [mkCompeteParams_R]; positivity
  have hcard_pow : Fintype.card V ≤ 2 ^ p.L := by
    rw [hcardV, hpL_eq]
    exact (Nat.le_pow_clog (by norm_num : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ 2))
  have hR_cond : 16 * ((p.cIn : ℝ) + 1) * Real.log (Fintype.card V) ≤ (p.R : ℝ) := by
    rw [hcardV]
    have hlog := real_log_le_L n hn
    have hRdef : (p.R : ℝ) = 16 * ((p.cIn : ℝ) + 2) * ((Nat.clog 2 n + 2 : ℕ) : ℝ) := by
      rw [mkCompeteParams_R, hpcIn_eq]; push_cast; ring
    rw [hRdef]
    have h1 : 0 ≤ 16 * ((p.cIn : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) ≤ ((Nat.clog 2 n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hlog, h1, h2]
  rw [stage4Protocol, stage4Rounds, RadioProtocol.mapOutput_run, RadioProtocol.comapInput_run,
    PMF.toOuterMeasure_map_apply]
  have hsub :
      (fun (out : V → Option (Fin p.QSeq → scaleRange p.D × Fin p.K_fine) ×
            (PrecompClusterings p × (Fin p.QSeq → scaleRange p.D × Fin p.K_fine))) v ↦
        ({ cl := (out v).2.1
           rawSeq := (out v).2.2
           coarseSeq := (out v).1.getD (out v).2.2 } : PrecompNodeInfo p)) ⁻¹'
        {out | ¬ DissemGood cl rawSeq out} ⊆
      {out | ¬ ((∀ v, (out v).2 = (cl v, rawSeq v)) ∧
        (∀ v m, (out v).1 = some m →
          ∃ w, (cl w).coarseSched.cluster.interiorLvl = some 0 ∧
            (cl v).coarseSched.cluster.centerId = (cl w).coarseSched.cluster.selfId ∧
            some (rawSeq w) = some m) ∧
        (∀ w, (cl w).coarseSched.cluster.interiorLvl = some 0 →
          ∀ v i, (cl v).coarseSched.cluster.interiorLvl = some i → i ≤ p.TCoarse + 1 →
            (cl v).coarseSched.cluster.centerId = (cl w).coarseSched.cluster.selfId →
            (out v).1 = some (rawSeq w)))} := by
    intro out hnot ⟨hcar, _, hdel⟩
    apply hnot
    refine ⟨fun v ↦ congrArg Prod.fst (hcar v), fun v ↦ congrArg Prod.snd (hcar v),
      fun w hw v i hvi hcid ↦ ?_⟩
    have hi_le : i ≤ p.TCoarse + 1 := (hcl.coarse_part.interior_nonBoundary v i hvi).2
    have hval := hdel w hw v i hvi hi_le hcid
    simp [hval]
  let μ4 := (downwardICPProtocol p.TCoarse p.B p.L p.R (p.TCoarse + 1)
      (Fin p.QSeq → scaleRange p.D × Fin p.K_fine)
      (PrecompClusterings p × (Fin p.QSeq → scaleRange p.D × Fin p.K_fine))).run G
    (fun v ↦ ((cl v).coarseSched, some (rawSeq v), (cl v, rawSeq v)))
    (icpPhaseRounds p.L p.R (p.TCoarse + 1))
  have hmono := precomp_pmf_mono μ4 hsub
  have hdown := downwardICPProtocol_correct_whp (ℓ := p.TCoarse + 1) hconn (by omega) (by omega)
    hR_pos hcard_pow hR_cond hcl.coarse_part hcl.coarse_sched (fun v ↦ some (rawSeq v))
    (fun v ↦ (cl v, rawSeq v))
  rw [hcardV] at hdown
  dsimp only [Function.comp_def]
  refine (hmono.trans hdown).trans ?_
  have hblk_le : (icpNumBlocks p.L p.R (p.TCoarse + 1) : ℝ) ≤ (n : ℝ) := by
    have h1 : icpNumBlocks p.L p.R (p.TCoarse + 1) ≤ icpPhaseRounds p.L p.R (p.TCoarse + 1) := by
      rw [icpPhaseRounds_eq]
      have : 1 ≤ 2 * (p.R * p.L) := by have := Nat.mul_pos hR_pos (by omega : 0 < p.L); omega
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : icpPhaseRounds p.L p.R (p.TCoarse + 1) ≤ competePrecompRounds p := by
      unfold competePrecompRounds stage4Rounds; omega
    have h3 : competePrecompRounds p ≤ D := competePrecompRounds_le_D (α := α) h
    exact (by exact_mod_cast (h1.trans (h2.trans h3)) : _ ≤ (D : ℝ)).trans hD_le_n
  calc (icpNumBlocks p.L p.R (p.TCoarse + 1) : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ))
      ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(p.cIn : ℝ)) := by
        rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hblk_le (by positivity)
    _ = (n : ℝ) ^ ((1 : ℝ) + -(p.cIn : ℝ)) := (Real.rpow_add hn_pos _ _).symm
    _ ≤ (n : ℝ) ^ (-((c : ℝ) + 5)) := by
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        rw [hpcIn_eq]; push_cast; linarith

end PrecompRoundsAndCorrectness

end Papers.arxiv_2303_16832
