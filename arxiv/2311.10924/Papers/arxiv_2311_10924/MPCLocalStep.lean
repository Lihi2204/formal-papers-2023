module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PoissonBinomial
public import Papers.arxiv_2311_10924.Defs
public import Papers.arxiv_2311_10924.MPCModel
public import Papers.arxiv_2311_10924.MPCPhase
public import Papers.arxiv_2311_10924.MPCStep
public import Papers.arxiv_2311_10924.MPCTrace
import Papers.arxiv_2311_10924.DigraphConcentration
import Papers.arxiv_2311_10924.Sampling
import Papers.arxiv_2311_10924.SetSample
import Papers.arxiv_2311_10924.SinglePassCore
import Papers.arxiv_2311_10924.SinglePassLemmas

/-!
# Local Step Analysis Helpers for MPC Theorems 5.1 and 5.2

Provides the step-level memory/slice bounds, pause and peel invariant preservation lemmas, and the
Branch 4 (`Set-Sample` + edge-progress) failure-probability bound used by the unified
supermartingale analysis in `MPCAnalysis.lean`.

## Main results

* `Papers.arxiv_2311_10924.mpc_mem_step_bounds`: batch, slice, and sampling-fraction bounds from
  the memory budget.
* `Papers.arxiv_2311_10924.goodMPCLocalTrace_pause`, `goodMPCLocalTrace_peel`: deterministic
  preservation of `GoodMPCLocalTrace` on pause and peel transitions.
* `Papers.arxiv_2311_10924.mpc_local_branch4_fail_le`: Branch 4 one-step failure bound
  `≤ 4 / n⁶ + 1 / n⁷`.
-/

public section

namespace Papers.arxiv_2311_10924

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

section MPCAnalysisHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- From the single memory inequality `(K + R) · (12 n ξ / (1 - ε)²) ≤ fetchCap`, deduce all
auxiliary batch, budget-slice, and sampling-fraction bounds used inside each MPC phase. -/
theorem mpc_mem_step_bounds {n n_cap R fetchCap : ℕ} {ε : ℝ}
    (hn2 : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1) (hcap1 : 1 ≤ n_cap) (hcap2n : n_cap ≤ 2 * n)
    (hmem : ((maxPeelSteps n ε + R : ℕ) : ℝ) *
      (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) ≤ (fetchCap : ℝ)) :
    let K := maxPeelSteps n ε
    let n_A := mpcBatchSize n_cap n ε
    let L := fetchCap / K - n_A
    (n_A : ℝ) ≤ 4 * (n : ℝ) * threshold n ε ∧
    2 * K * n_A ≤ fetchCap ∧
    0 < L ∧
    K * (n_A + L) ≤ fetchCap ∧
    (fetchCap : ℝ) / (3 * (K : ℝ)) ≤ (L : ℝ) ∧
    2 * (n_A : ℝ) / (ε * (1 - ε)) ≤ (fetchCap : ℝ) ∧
    4 * (n_cap : ℝ) * threshold n ε / (1 - ε) ^ 2 ≤ (2 * fetchCap : ℝ) := by
  intro K n_A L
  have h1ε : 0 < 1 - ε := by linarith
  have h1ε_le : (1 - ε) ^ 2 ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
  have hxi_nn : 0 ≤ threshold n ε := threshold_nonneg (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK_pos : 0 < K := maxPeelSteps_pos n ε
  have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
  have hnA_pos : 0 < n_A := mpcBatchSize_pos n_cap n ε
  have hnA_le : (n_A : ℝ) ≤ 4 * (n : ℝ) * threshold n ε := by
    have h1 := mpcBatchSize_le_two_mul hcap1 hn2 hε0 hε1
    have h2 : (n_cap : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcap2n
    nlinarith
  have h12_ge : 12 * (n : ℝ) * threshold n ε ≤ 12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1ε)]
    exact mul_le_of_le_one_right (by positivity) h1ε_le
  have hKR_ge_K : (K : ℝ) ≤ ((K + R : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right K R
  have h2KnA_r : (2 * K * n_A : ℝ) ≤ (fetchCap : ℝ) := by
    calc (2 * K * n_A : ℝ)
        ≤ 2 * (K : ℝ) * (4 * (n : ℝ) * threshold n ε) := by
          have : (0 : ℝ) ≤ 2 * (K : ℝ) := by positivity
          nlinarith
      _ = (K : ℝ) * (8 * (n : ℝ) * threshold n ε) := by ring
      _ ≤ (K : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [show 0 ≤ (n : ℝ) * threshold n ε from by positivity]
      _ ≤ ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
          mul_le_mul_of_nonneg_right hKR_ge_K (by positivity)
      _ ≤ (fetchCap : ℝ) := hmem
  have h2KnA : 2 * K * n_A ≤ fetchCap := by exact_mod_cast h2KnA_r
  have hq_ge : 2 * n_A ≤ fetchCap / K := by
    rw [Nat.le_div_iff_mul_le hK_pos]; linarith
  have hL_pos : 0 < L := by dsimp only [L]; omega
  have hKnAL : K * (n_A + L) ≤ fetchCap := by
    have hsum : n_A + L = fetchCap / K := by dsimp only [L]; omega
    rw [hsum]; exact Nat.mul_div_le fetchCap K
  have hL_lb : (fetchCap : ℝ) / (3 * (K : ℝ)) ≤ (L : ℝ) := by
    have hlt : fetchCap < K * (fetchCap / K + 1) := Nat.lt_mul_div_succ fetchCap hK_pos
    have h3 : fetchCap ≤ 3 * K * L := by
      have hq2 : 2 ≤ fetchCap / K := by omega
      have hL2 : fetchCap / K ≤ 2 * L := by dsimp only [L]; omega
      have hq1 : 2 * (fetchCap / K + 1) ≤ 3 * (fetchCap / K) := by omega
      have h1 : 2 * fetchCap < 2 * (K * (fetchCap / K + 1)) := by omega
      have h2 : 2 * (K * (fetchCap / K + 1)) = K * (2 * (fetchCap / K + 1)) := by ring
      have h4 : K * (2 * (fetchCap / K + 1)) ≤ K * (3 * (fetchCap / K)) :=
        Nat.mul_le_mul_left K hq1
      have h5 : K * (3 * (fetchCap / K)) ≤ K * (3 * (2 * L)) :=
        Nat.mul_le_mul_left K (Nat.mul_le_mul_left 3 hL2)
      have h6 : K * (3 * (2 * L)) = 2 * (3 * K * L) := by ring
      omega
    rw [div_le_iff₀ (by positivity)]
    have h3r : (fetchCap : ℝ) ≤ ((3 * K * L : ℕ) : ℝ) := Nat.cast_le.2 h3
    push_cast at h3r; linarith
  have hinv_le_K : 1 / ε ≤ (K : ℝ) := by
    have hlog_n : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hlog_1p_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    have hlog_1p_le : Real.log (1 + ε) ≤ ε := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ε by linarith)
      linarith
    have hlb : 1 / ε ≤ 2 * Real.logb (1 + ε) (n : ℝ) := by
      rw [Real.logb, div_le_iff₀ hε0]
      have h1 : 2 * (Real.log (n : ℝ) / Real.log (1 + ε)) * ε =
          (2 * Real.log (n : ℝ) * ε) / Real.log (1 + ε) := by ring
      rw [h1, le_div_iff₀ hlog_1p_pos]
      have h2n : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
      nlinarith
    have hfl : 2 * Real.logb (1 + ε) (n : ℝ) < (K : ℝ) := two_mul_logb_lt_maxPeelSteps n ε
    exact hlb.trans hfl.le
  have hpA_bound : 2 * (n_A : ℝ) / (ε * (1 - ε)) ≤ (fetchCap : ℝ) := by
    calc 2 * (n_A : ℝ) / (ε * (1 - ε))
        ≤ 2 * (4 * (n : ℝ) * threshold n ε) / (ε * (1 - ε)) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = (1 / ε) * (8 * (n : ℝ) * threshold n ε / (1 - ε)) := by
          field_simp [hε0.ne', h1ε.ne']; ring
      _ ≤ (K : ℝ) * (8 * (n : ℝ) * threshold n ε / (1 - ε)) :=
          mul_le_mul_of_nonneg_right hinv_le_K (by positivity)
      _ ≤ (K : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ h1ε (sq_pos_of_pos h1ε)]
          have hsq : (1 - ε) ^ 2 ≤ 1 - ε := by
            rw [sq]; exact mul_le_of_le_one_right h1ε.le (by linarith)
          nlinarith [show 0 ≤ (n : ℝ) * threshold n ε from by positivity]
      _ ≤ ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
          mul_le_mul_of_nonneg_right hKR_ge_K (by positivity)
      _ ≤ (fetchCap : ℝ) := hmem
  have h4cap : 4 * (n_cap : ℝ) * threshold n ε / (1 - ε) ^ 2 ≤ (2 * fetchCap : ℝ) := by
    have h1 : 4 * (n_cap : ℝ) * threshold n ε / (1 - ε) ^ 2 ≤
        12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have : (n_cap : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcap2n
      nlinarith
    have h2 : 12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 ≤ (fetchCap : ℝ) := by
      calc 12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2
          = 1 * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := (one_mul _).symm
        _ ≤ ((K + R : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
            mul_le_mul_of_nonneg_right (hK_r.trans hKR_ge_K) (by positivity)
        _ ≤ (fetchCap : ℝ) := hmem
    linarith [show (0 : ℝ) ≤ (fetchCap : ℝ) from Nat.cast_nonneg _]
  exact ⟨hnA_le, h2KnA, hL_pos, hKnAL, hL_lb, hpA_bound, h4cap⟩

/-- Helper: preserving `GoodMPCLocalTrace` on any pause transition that absorbs a subset `U` of
remaining edges (`remBudget → 0`, `paused → true`, `randSteps → randSteps + 1`). -/
theorem goodMPCLocalTrace_pause (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {fetchCap n_cap L remOther r t : ℕ} {E_rel0 : Finset (V × V)} {targetM : ℝ}
    {lt : MPCLocalTrace V}
    (hgood : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt)
    (hE_rel0_sub : E_rel0 ⊆ edgeFinset G)
    (hnp : lt.cs.paused = false)
    {E'_new E_rem_new : Finset (V × V)}
    (hE'new_sub : E'_new ⊆ edgesBetween G lt.cs.S lt.cs.T)
    (hdisj_new : Disjoint E'_new E_rem_new)
    (hpart_new : E'_new ∪ (E_rem_new ∩ edgesBetween G lt.cs.S lt.cs.T) =
      edgesBetween G lt.cs.S lt.cs.T)
    (hErem_sub : E_rem_new ⊆ lt.cs.E_rem)
    (hErem_card : E_rem_new.card = remOther)
    (hE'new_card : (E'_new.card : ℝ) ≤
      ((lt.randSteps + 1 : ℕ) : ℝ) *
        (12 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2))
    (hpeak_step : lt.cs.E'.card + lt.cs.remBudget ≤ 3 * fetchCap)
    (htarget : ((E_rem_new ∩ edgesBetween G lt.cs.S lt.cs.T).card : ℝ) ≤ targetM) :
    GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
      { lt with
        cs :=
          { lt.cs with
            E' := E'_new
            E_rem := E_rem_new
            remBudget := 0
            peakLocalEdges := max lt.cs.peakLocalEdges (lt.cs.E'.card + lt.cs.remBudget)
            paused := true }
        randSteps := lt.randSteps + 1 } := by
  have _ := hE_rel0_sub
  rcases hgood with ⟨h0S, h0T, hEndS, hEndT, hsub, hprod, hrand, _, _, hErem0,
    hScap, hTcap, _, _, _, hbest0, hbest_le, hhalt, _, hdeg, _, hpeak, _, _⟩
  simp only [hnp, Bool.false_eq_true, ↓reduceIte, add_zero] at hrand
  refine ⟨h0S, h0T, hEndS, hEndT, hsub, hprod, ?_, Nat.zero_le _, by simp [hErem_card],
    hErem_sub.trans hErem0, hScap, hTcap, hE'new_sub, hdisj_new, hpart_new, hbest0, hbest_le,
    hhalt, fun _ ↦ rfl, hdeg, hE'new_card, max_le hpeak hpeak_step, Or.inl htarget,
    fun h ↦ by cases h⟩
  simp only [↓reduceIte]; omega

omit [Fintype V] in
/-- Next `MPCLocalTrace` produced by Branch 4 when `x` relevant edges fit within the remaining
budget. -/
@[expose] noncomputable def mpcLocalPeelNext (c ε : ℝ) (n_A : ℕ) (lt : MPCLocalTrace V)
    (E'_1 H₁ : Finset (V × V)) (x : ℕ) (s₁ : List (V × V)) (best : Finset V × Finset V × ℝ) :
    MPCLocalTrace V :=
  let cs := lt.cs
  let sp := splitAfterCount (cs.S ×ˢ cs.T) x s₁
  let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
  let H := H₁ ∪ H₂
  let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
  let hist := appendHist lt.histLen lt.histS lt.histT next.1 next.2
  { cs :=
      { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1, bestEst := best.2.2,
        E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
        E_rem := sp.2.toFinset, remBudget := cs.remBudget - n_A - sp.1.length,
        peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
        paused := false, halted := false }
    histLen := lt.histLen + 1, histS := hist.1, histT := hist.2,
    localPeelCount := lt.localPeelCount + 1, randSteps := lt.randSteps + 1 }

/-- Helper: preserving `GoodMPCLocalTrace` on a Branch 4 peeling step (`vsetsUpdate` on `H₁ ∪ H₂`,
incrementing `histLen`, `localPeelCount`, and `randSteps` by `1`). -/
theorem goodMPCLocalTrace_peel (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {fetchCap n_cap L remOther r t : ℕ} {E_rel0 : Finset (V × V)} {targetM : ℝ}
    {lt : MPCLocalTrace V}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hcap2n : n_cap ≤ 2 * Fintype.card V)
    (hgood : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt)
    (hE_rel0_sub : E_rel0 ⊆ edgeFinset G)
    (hnp : lt.cs.paused = false) (hnh : lt.cs.halted = false)
    (hSne : lt.cs.S.Nonempty) (hTne : lt.cs.T.Nonempty)
    {E_A : Finset (V × V)} (hEA_sub : E_A ⊆ lt.cs.E_rem)
    (hEA_card : E_A.card = mpcBatchSize n_cap (Fintype.card V) ε)
    (hnA_le4 : (mpcBatchSize n_cap (Fintype.card V) ε : ℝ) ≤
      4 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε)
    (hnA_le_bud : mpcBatchSize n_cap (Fintype.card V) ε ≤ lt.cs.remBudget)
    (hrem1 : lt.cs.remBudget - mpcBatchSize n_cap (Fintype.card V) ε ≤ (lt.cs.E_rem \ E_A).card)
    {H₁ : Finset (V × V)} {x : ℕ} {s₁ : List (V × V)}
    (hs1n : s₁.Nodup) (hs1f : s₁.toFinset = lt.cs.E_rem \ E_A)
    (htake : x ≤ ((s₁.take (lt.cs.remBudget - mpcBatchSize n_cap (Fintype.card V) ε)).filter
      fun e ↦ decide (e ∈ lt.cs.S ×ˢ lt.cs.T)).length)
    {best : Finset V × Finset V × ℝ}
    (hbest_ge_old : lt.cs.bestEst ≤ best.2.2)
    (hbest_ge_dens : ((1 - ε) / (1 + ε)) * density G lt.cs.S lt.cs.T ≤ best.2.2)
    (hbest_le_dens : best.2.2 ≤ density G best.1 best.2.1)
    (hpeak_step : lt.cs.E'.card + lt.cs.remBudget ≤ 3 * fetchCap)
    (hHcard : ((H₁ ∪ ((splitAfterCount (lt.cs.S ×ˢ lt.cs.T) x s₁).1.filter
        fun e ↦ decide (e ∈ lt.cs.S ×ˢ lt.cs.T)).toFinset).card : ℝ) ≤
      (1 + ε) ^ 2 * ((n_cap : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2))
    (hHS : ∀ u ∈ peelSetS (digraphOfEdges (H₁ ∪
        ((splitAfterCount (lt.cs.S ×ˢ lt.cs.T) x s₁).1.filter
          fun e ↦ decide (e ∈ lt.cs.S ×ˢ lt.cs.T)).toFinset)) ε lt.cs.S lt.cs.T,
      (outDegIn G u lt.cs.T : ℝ) ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) *
        (((edgesBetween G lt.cs.S lt.cs.T).card : ℝ) / (lt.cs.S.card : ℝ)))
    (hHT : ∀ v ∈ peelSetT (digraphOfEdges (H₁ ∪
        ((splitAfterCount (lt.cs.S ×ˢ lt.cs.T) x s₁).1.filter
          fun e ↦ decide (e ∈ lt.cs.S ×ˢ lt.cs.T)).toFinset)) ε lt.cs.S lt.cs.T,
      (inDegIn G lt.cs.S v : ℝ) ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) *
        (((edgesBetween G lt.cs.S lt.cs.T).card : ℝ) / (lt.cs.T.card : ℝ)))
    (hprog_next :
      ((((splitAfterCount (lt.cs.S ×ˢ lt.cs.T) x s₁).2.toFinset ∩
        edgesBetween G
          (vsetsUpdate (digraphOfEdges (H₁ ∪ ((splitAfterCount (lt.cs.S ×ˢ lt.cs.T) x s₁).1.filter
            fun e ↦ decide (e ∈ lt.cs.S ×ˢ lt.cs.T)).toFinset)) c ε lt.cs.S lt.cs.T).1
          (vsetsUpdate (digraphOfEdges (H₁ ∪ ((splitAfterCount (lt.cs.S ×ˢ lt.cs.T) x s₁).1.filter
            fun e ↦ decide (e ∈ lt.cs.S ×ˢ lt.cs.T)).toFinset)) c ε lt.cs.S lt.cs.T).2).card : ℝ) ≤
          targetM) ∨
      fetchCap - (t + 1) * (mpcBatchSize n_cap (Fintype.card V) ε + L) ≤
        lt.cs.remBudget - mpcBatchSize n_cap (Fintype.card V) ε -
          (splitAfterCount (lt.cs.S ×ˢ lt.cs.T) x s₁).1.length) :
    GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
      (mpcLocalPeelNext c ε (mpcBatchSize n_cap (Fintype.card V) ε) lt
        (lt.cs.E' ∪ E_A.filter fun e ↦ e.1 ∈ lt.cs.S ∧ e.2 ∈ lt.cs.T) H₁ x s₁ best) := by
  unfold mpcLocalPeelNext
  let cs := lt.cs
  let n_A := mpcBatchSize n_cap (Fintype.card V) ε
  let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
  let E'_1 := cs.E' ∪ E_A_rel
  let sp := splitAfterCount (cs.S ×ˢ cs.T) x s₁
  let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
  let H := H₁ ∪ H₂
  let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
  let hist := appendHist lt.histLen lt.histS lt.histT next.1 next.2
  rcases hgood with ⟨h0S, h0T, hEndS, hEndT, hsub, hprod, hrand, hbud, hother, hErem0,
    hScap, hTcap, hE'sub, hdisj, hpart, hbest0, _, _, _, hdeg, hE'card, hpeak, _, ht_peel⟩
  set n := Fintype.card V
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hxi_nn : 0 ≤ threshold n ε :=
    threshold_nonneg (hSne.card_pos.trans_le (Finset.card_le_univ _))
  have hSpos : (0 : ℝ) < (cs.S.card : ℝ) := Nat.cast_pos.2 hSne.card_pos
  have hTpos : (0 : ℝ) < (cs.T.card : ℝ) := Nat.cast_pos.2 hTne.card_pos
  have hsqrt_pos : 0 < Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ)) :=
    Real.sqrt_pos.2 (mul_pos hSpos hTpos)
  have hnext_sub := vsetsUpdate_subset (digraphOfEdges H) c ε cs.S cs.T
  have hErem_subG : cs.E_rem ⊆ edgeFinset G := hErem0.trans hE_rel0_sub
  have hErem1_subG : cs.E_rem \ E_A ⊆ edgeFinset G := Finset.sdiff_subset.trans hErem_subG
  have hEA_rel_eq : E_A_rel = E_A ∩ (cs.E_rem ∩ edgesBetween G cs.S cs.T) := by
    ext e; simp only [E_A_rel, Finset.mem_filter, Finset.mem_inter, mem_edgesBetween]
    exact ⟨fun ⟨heA, h1, h2⟩ ↦ ⟨heA, hEA_sub heA, h1, h2,
      mem_edgeFinset.1 (hErem_subG (hEA_sub heA))⟩,
      fun ⟨heA, _, h1, h2, _⟩ ↦ ⟨heA, h1, h2⟩⟩
  have hpart1 : E'_1 ∪ ((cs.E_rem \ E_A) ∩ edgesBetween G cs.S cs.T) =
      edgesBetween G cs.S cs.T := by
    ext e
    simp only [Finset.mem_union, E'_1, hEA_rel_eq, Finset.mem_inter, Finset.mem_sdiff]
    conv_rhs => rw [← hpart]
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ((h | ⟨_, h1, h2⟩) | ⟨⟨h1, _⟩, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · by_cases heA : e ∈ E_A
        · exact Or.inl (Or.inr ⟨heA, h1, h2⟩)
        · exact Or.inr ⟨⟨h1, heA⟩, h2⟩
  have happ := splitAfterCount_append (cs.S ×ˢ cs.T) x s₁
  have hda := List.nodup_append.1 (happ.symm ▸ hs1n)
  have hsp2_sub : sp.2.toFinset ⊆ cs.E_rem \ E_A := fun e he ↦
    hs1f ▸ List.mem_toFinset.2 (happ ▸ List.mem_append_right _ (List.mem_toFinset.1 he))
  have hH2_sub_sp1 : H₂ ⊆ sp.1.toFinset := fun e he ↦
    List.mem_toFinset.2 (List.mem_of_mem_filter (List.mem_toFinset.1 he))
  have hsp1_disj_sp2 : Disjoint sp.1.toFinset sp.2.toFinset := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact hda.2.2 e (List.mem_toFinset.1 h1) e (List.mem_toFinset.1 h2) rfl
  have hH2_sub_E : H₂ ⊆ edgesBetween G cs.S cs.T := fun e he ↦ by
    have hm := List.mem_filter.1 (List.mem_toFinset.1 he)
    have he1 : e ∈ cs.E_rem \ E_A := hs1f ▸ List.mem_toFinset.2 (happ ▸ List.mem_append_left _ hm.1)
    have hprod := Finset.mem_product.1 (of_decide_eq_true hm.2)
    exact mem_edgesBetween.2 ⟨hprod.1, hprod.2, mem_edgeFinset.1 (hErem1_subG he1)⟩
  have hE'1_sub_E : E'_1 ⊆ edgesBetween G cs.S cs.T := by
    rw [show E'_1 = cs.E' ∪ E_A_rel from rfl, hEA_rel_eq]
    exact Finset.union_subset hE'sub (Finset.inter_subset_right.trans Finset.inter_subset_right)
  have hE'new_sub : ((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2) ⊆
      edgesBetween G next.1 next.2 := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨h1, h2, h3⟩
    exact mem_edgesBetween.2 ⟨h2, h3,
      (mem_edgesBetween.1 (Finset.union_subset hE'1_sub_E hH2_sub_E h1)).2.2⟩
  have hdisj_new : Disjoint ((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2)
      sp.2.toFinset := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_union.1 (Finset.mem_filter.1 h1).1 with hE1 | hH2
    · have he_rem1 : e ∈ cs.E_rem \ E_A := hsp2_sub h2
      rcases Finset.mem_union.1 hE1 with hE' | hEA
      · exact Finset.disjoint_left.1 hdisj hE' (Finset.mem_sdiff.1 he_rem1).1
      · exact (Finset.mem_sdiff.1 he_rem1).2 (Finset.mem_filter.1 hEA).1
    · exact Finset.disjoint_left.1 hsp1_disj_sp2 (hH2_sub_sp1 hH2) h2
  have hpart_new : ((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2) ∪
      (sp.2.toFinset ∩ edgesBetween G next.1 next.2) = edgesBetween G next.1 next.2 := by
    refine Finset.Subset.antisymm (Finset.union_subset hE'new_sub Finset.inter_subset_right) ?_
    intro e he
    rcases mem_edgesBetween.1 he with ⟨h1, h2, h3⟩
    have heST : e ∈ edgesBetween G cs.S cs.T :=
      mem_edgesBetween.2 ⟨hnext_sub.1 h1, hnext_sub.2 h2, h3⟩
    rw [← hpart1, Finset.mem_union] at heST
    rcases heST with hE1 | hA1
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hE1, h1, h2⟩)
    · have he_s1 : e ∈ s₁ := List.mem_toFinset.1 (hs1f.symm ▸ (Finset.mem_inter.1 hA1).1)
      rw [← happ, List.mem_append] at he_s1
      rcases he_s1 with hsp1 | hsp2
      · have heH2 : e ∈ H₂ := List.mem_toFinset.2 (List.mem_filter.2
          ⟨hsp1, decide_eq_true (Finset.mem_product.2 ⟨hnext_sub.1 h1, hnext_sub.2 h2⟩)⟩)
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ heH2, h1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨List.mem_toFinset.2 hsp2, he⟩)
  have hs1len : s₁.length = (cs.E_rem \ E_A).card := by
    rw [← hs1f, List.toFinset_card_of_nodup hs1n]
  have hsp_tk := splitAfterCount_take_of_le (cs.S ×ˢ cs.T) x (cs.remBudget - n_A) s₁ htake
  have hlen_sum : sp.1.length + sp.2.length = s₁.length := by rw [← List.length_append, happ]
  have hsp2_card : sp.2.toFinset.card = sp.2.length := List.toFinset_card_of_nodup hda.2.1
  have hErem1_card : (cs.E_rem \ E_A).card = cs.E_rem.card - n_A := by
    rw [Finset.card_sdiff_of_subset hEA_sub, hEA_card]
  have hprod_new : ((next.1.card * next.2.card : ℕ) : ℝ) <
      (n : ℝ) ^ 2 / (1 + ε) ^ (lt.localPeelCount + 1) := by
    have hlt1 := vsetsUpdate_prod_card_lt (digraphOfEdges H) (c := c) hε0 hSne hTne
    have hprev : ((cs.S.card * cs.T.card : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / (1 + ε) ^ lt.localPeelCount := by
      rcases hprod with h0 | hlt0
      · rw [h0, pow_zero, div_one]
        have h1 : cs.S.card ≤ n := Finset.card_le_univ cs.S
        have h2 : cs.T.card ≤ n := Finset.card_le_univ cs.T
        have h1r : (cs.S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 h1
        have h2r : (cs.T.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 h2
        rw [Nat.cast_mul, sq]; exact mul_le_mul h1r h2r (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact hlt0.le
    calc ((next.1.card * next.2.card : ℕ) : ℝ)
        < ((cs.S.card * cs.T.card : ℕ) : ℝ) / (1 + ε) := hlt1
      _ ≤ ((n : ℝ) ^ 2 / (1 + ε) ^ lt.localPeelCount) / (1 + ε) :=
          div_le_div_of_nonneg_right hprev h1p.le
      _ = (n : ℝ) ^ 2 / (1 + ε) ^ (lt.localPeelCount + 1) := by rw [div_div, ← pow_succ]
  have hE'new_card : (((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2).card : ℝ) ≤
      ((lt.randSteps + 1 : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := by
    have h1p2 : (1 + ε) ^ 2 ≤ 4 := by nlinarith
    have hH2_le_H : (H₂.card : ℝ) ≤ (H.card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card Finset.subset_union_right)
    have hH2_le : (H₂.card : ℝ) ≤ 8 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
      have hcap_r : (n_cap : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcap2n
      calc (H₂.card : ℝ)
          ≤ (1 + ε) ^ 2 * ((n_cap : ℝ) * threshold n ε / (1 - ε) ^ 2) := hH2_le_H.trans hHcard
        _ ≤ 4 * ((n_cap : ℝ) * threshold n ε / (1 - ε) ^ 2) :=
            mul_le_mul_of_nonneg_right h1p2 (by positivity)
        _ ≤ 4 * ((2 * (n : ℝ)) * threshold n ε / (1 - ε) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcap_r hxi_nn) (sq_nonneg _))
              (by norm_num)
        _ = 8 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by ring
    have h4div : 4 * (n : ℝ) * threshold n ε ≤ 4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h1ε)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h1ε.le (by linarith))
    have hle_nat : ((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2).card ≤
        cs.E'.card + n_A + H₂.card := by
      have h1 := Finset.card_filter_le (E'_1 ∪ H₂) (fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2)
      have h2 := Finset.card_union_le E'_1 H₂
      have h3 := Finset.card_union_le cs.E' E_A_rel
      have h4 : E_A_rel.card ≤ E_A.card := Finset.card_filter_le _ _
      dsimp only [E'_1, cs, n_A, n] at h1 h2 h3 h4 hEA_card ⊢; omega
    have hle_r : (((E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2).card : ℝ) ≤
        (cs.E'.card : ℝ) + (n_A : ℝ) + (H₂.card : ℝ) := by exact_mod_cast hle_nat
    have hadd12 : 4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 +
        8 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 =
        12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by ring
    push_cast; linarith
  have hrand_new : lt.randSteps + 1 ≤ lt.localPeelCount + 1 + r + (if false =
    true then 1 else 0) := by
    simp only [hnp, Bool.false_eq_true, ↓reduceIte, add_zero] at hrand ⊢; omega
  have hbud_new : cs.remBudget - n_A - sp.1.length ≤ sp.2.toFinset.card := by
    dsimp only [cs, n_A, n, sp] at hbud hother hErem1_card hsp_tk hrem1 hnA_le_bud
    dsimp only [cs, n_A, n, sp] at hs1len hlen_sum hsp2_card ⊢
    omega
  have hother_new : sp.2.toFinset.card - (cs.remBudget - n_A - sp.1.length) = remOther := by
    dsimp only [cs, n_A, n, sp] at hbud hother hErem1_card hsp_tk hrem1 hnA_le_bud
    dsimp only [cs, n_A, n, sp] at hs1len hlen_sum hsp2_card ⊢
    omega
  refine ⟨by simp [h0S], by simp [h0T],
    by simp, by simp, ?_, Or.inr hprod_new, hrand_new,
    hbud_new, hother_new, (hsp2_sub.trans Finset.sdiff_subset).trans hErem0,
    (Finset.card_le_card hnext_sub.1).trans hScap, (Finset.card_le_card hnext_sub.2).trans hTcap,
    hE'new_sub, hdisj_new, hpart_new, hbest0.trans hbest_ge_old, hbest_le_dens,
    (fun h ↦ by cases h), (fun h ↦ by cases h), ?_, hE'new_card, max_le hpeak hpeak_step, ?_,
    fun _ _ _ _ ↦ Nat.succ_le_succ (ht_peel hnp hnh hSne hTne)⟩
  · intro j hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hjl | rfl
    · dsimp only [hist]
      rw [appendHist_fst_of_ne _ _ _ _ _ (by omega), appendHist_fst_of_ne _ _ _ _ _ (by omega),
        appendHist_snd_of_ne _ _ _ _ _ (by omega), appendHist_snd_of_ne _ _ _ _ _ (by omega)]
      exact hsub j hjl
    · dsimp only [hist]
      rw [appendHist_fst_self, appendHist_snd_self, appendHist_fst_of_ne _ _ _ _ _ (by omega),
        appendHist_snd_of_ne _ _ _ _ _ (by omega), hEndS, hEndT]
      exact hnext_sub
  · intro j hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hjl | rfl
    · dsimp only [hist]
      rw [appendHist_fst_of_ne _ _ _ _ _ (by omega), appendHist_fst_of_ne _ _ _ _ _ (by omega),
        appendHist_snd_of_ne _ _ _ _ _ (by omega), appendHist_snd_of_ne _ _ _ _ _ (by omega)]
      rcases hdeg j hjl with ⟨hTeq, hu⟩ | ⟨hSeq, hv⟩
      · exact Or.inl ⟨hTeq, fun u hu1 hu2 ↦
          (hu u hu1 hu2).trans (mul_le_mul_of_nonneg_left hbest_ge_old (by positivity))⟩
      · exact Or.inr ⟨hSeq, fun v hv1 hv2 ↦
          (hv v hv1 hv2).trans (mul_le_mul_of_nonneg_left hbest_ge_old (by positivity))⟩
    · dsimp only [hist]
      rw [appendHist_fst_self, appendHist_snd_self, appendHist_fst_of_ne _ _ _ _ _ (by omega),
        appendHist_snd_of_ne _ _ _ _ _ (by omega), hEndS, hEndT]
      have hdens_le : density G cs.S cs.T ≤ ((1 + ε) / (1 - ε)) * best.2.2 := by
        have h1 := mul_le_mul_of_nonneg_left hbest_ge_dens (show 0 ≤
          (1 + ε) / (1 - ε) by positivity)
        have hcancel : (1 + ε) / (1 - ε) * ((1 - ε) / (1 + ε) * density G cs.S cs.T) =
            density G cs.S cs.T := by field_simp [h1ε.ne', h1p.ne']
        linarith
      by_cases hge : (cs.S.card : ℝ) ≥ c * (cs.T.card : ℝ)
      · left
        have hupd := vsetsUpdate_of_ge (digraphOfEdges H) (ε := ε) hge
        refine ⟨by rw [hupd], fun u huS huNot ↦ ?_⟩
        rw [show next.1 = cs.S \ peelSetS (digraphOfEdges H) ε cs.S cs.T by
          dsimp only [next]; rw [hupd]] at huNot
        have hpeel : u ∈ peelSetS (digraphOfEdges H) ε cs.S cs.T := by
          by_contra h; exact huNot (Finset.mem_sdiff.2 ⟨huS, h⟩)
        have hdeg_u := hHS u hpeel
        have hsq : Real.sqrt c * Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ)) ≤
          (cs.S.card : ℝ) := by
          rw [← Real.sqrt_mul hc.le, Real.sqrt_le_left hSpos.le]
          calc c * ((cs.S.card : ℝ) * (cs.T.card : ℝ)) =
            (cs.S.card : ℝ) * (c * (cs.T.card : ℝ)) := by
                ring
            _ ≤ (cs.S.card : ℝ) * (cs.S.card : ℝ) := mul_le_mul_of_nonneg_left hge hSpos.le
            _ = (cs.S.card : ℝ) ^ 2 := (sq _).symm
        calc Real.sqrt c * (outDegIn G u cs.T : ℝ)
            ≤ Real.sqrt c * (((1 + ε) ^ 4 / (1 - ε) ^ 2) *
                (((edgesBetween G cs.S cs.T).card : ℝ) / (cs.S.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hdeg_u (Real.sqrt_nonneg c)
          _ = ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((edgesBetween G cs.S cs.T).card : ℝ) *
                (Real.sqrt c / (cs.S.card : ℝ)) := by ring
          _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((edgesBetween G cs.S cs.T).card : ℝ) *
                (1 / Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_div_iff₀ hSpos hsqrt_pos, one_mul]; exact hsq
          _ = ((1 + ε) ^ 4 / (1 - ε) ^ 2) * density G cs.S cs.T := by rw [density_eq_div]; ring
          _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * (((1 + ε) / (1 - ε)) * best.2.2) :=
              mul_le_mul_of_nonneg_left hdens_le (by positivity)
          _ = ((1 + ε) ^ 5 / (1 - ε) ^ 3) * best.2.2 := by field_simp [h1ε.ne']
      · right
        have hlt : (cs.S.card : ℝ) < c * (cs.T.card : ℝ) := lt_of_not_ge hge
        have hupd := vsetsUpdate_of_lt (digraphOfEdges H) (ε := ε) hlt
        refine ⟨by rw [hupd], fun v hvT hvNot ↦ ?_⟩
        rw [show next.2 = cs.T \ peelSetT (digraphOfEdges H) ε cs.S cs.T by
          dsimp only [next]; rw [hupd]] at hvNot
        have hpeel : v ∈ peelSetT (digraphOfEdges H) ε cs.S cs.T := by
          by_contra h; exact hvNot (Finset.mem_sdiff.2 ⟨hvT, h⟩)
        have hdeg_v := hHT v hpeel
        have hsq : Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ)) ≤
          Real.sqrt c * (cs.T.card : ℝ) := by
          calc Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ))
              ≤ Real.sqrt (c * (cs.T.card : ℝ) * (cs.T.card : ℝ)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlt.le hTpos.le)
            _ = Real.sqrt c * (cs.T.card : ℝ) := by
                rw [mul_assoc, Real.sqrt_mul hc.le, Real.sqrt_mul_self hTpos.le]
        calc (1 / Real.sqrt c) * (inDegIn G cs.S v : ℝ)
            ≤ (1 / Real.sqrt c) * (((1 + ε) ^ 4 / (1 - ε) ^ 2) *
                (((edgesBetween G cs.S cs.T).card : ℝ) / (cs.T.card : ℝ))) :=
              mul_le_mul_of_nonneg_left hdeg_v (by positivity)
          _ = ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((edgesBetween G cs.S cs.T).card : ℝ) *
                (1 / (Real.sqrt c * (cs.T.card : ℝ))) := by ring
          _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * ((edgesBetween G cs.S cs.T).card : ℝ) *
                (1 / Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact one_div_le_one_div_of_le hsqrt_pos hsq
          _ = ((1 + ε) ^ 4 / (1 - ε) ^ 2) * density G cs.S cs.T := by rw [density_eq_div]; ring
          _ ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) * (((1 + ε) / (1 - ε)) * best.2.2) :=
              mul_le_mul_of_nonneg_left hdens_le (by positivity)
          _ = ((1 + ε) ^ 5 / (1 - ε) ^ 3) * best.2.2 := by field_simp [h1ε.ne']
  · rcases hprog_next with hle | hbud_next
    · exact Or.inl hle
    · exact Or.inr ⟨rfl, hbud_next⟩

/-- Private helper: deterministic Branch 4 good-trace step from `H ∈ GoodH` and progress bounds. -/
private theorem mpc_local_branch4_mkTrace_good (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {fetchCap n_cap L remOther r t : ℕ} {E_rel0 : Finset (V × V)} {targetM : ℝ}
    {lt : MPCLocalTrace V}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hcap2n : n_cap ≤ 2 * Fintype.card V)
    (hnAL_le : mpcBatchSize n_cap (Fintype.card V) ε + L ≤
      fetchCap - t * (mpcBatchSize n_cap (Fintype.card V) ε + L))
    (hgood : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt)
    (hE_rel0_sub : E_rel0 ⊆ edgeFinset G)
    (hnp : lt.cs.paused = false) (hnh : lt.cs.halted = false)
    (hSne : lt.cs.S.Nonempty) (hTne : lt.cs.T.Nonempty)
    (hpeak_step : lt.cs.E'.card + lt.cs.remBudget ≤ 3 * fetchCap)
    (hnA_le4 : (mpcBatchSize n_cap (Fintype.card V) ε : ℝ) ≤
      4 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε)
    (htarget_prog :
      4 * (n_cap : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) ^ 2 * (L : ℝ)) *
        (E_rel0.card : ℝ) ≤ targetM)
    {E_A : Finset (V × V)} (hEA_sub : E_A ⊆ lt.cs.E_rem)
    (hEA_card : E_A.card = mpcBatchSize n_cap (Fintype.card V) ε)
    (hnA_le_bud : mpcBatchSize n_cap (Fintype.card V) ε ≤ lt.cs.remBudget)
    (hrem1 : lt.cs.remBudget - mpcBatchSize n_cap (Fintype.card V) ε ≤ (lt.cs.E_rem \ E_A).card)
    {best : Finset V × Finset V × ℝ}
    (hbest_ge_old : lt.cs.bestEst ≤ best.2.2)
    (hbest_ge_dens : ((1 - ε) / (1 + ε)) * density G lt.cs.S lt.cs.T ≤ best.2.2)
    (hbest_le_dens : best.2.2 ≤ density G best.1 best.2.1)
    {H₁ : Finset (V × V)} {x : ℕ} {s₁ : List (V × V)}
    (hs1n : s₁.Nodup) (hs1f : s₁.toFinset = lt.cs.E_rem \ E_A)
    (hgoodH : let cs := lt.cs
      let H := H₁ ∪ ((splitAfterCount (cs.S ×ˢ cs.T) x s₁).1.filter
        fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
      (∀ u ∈ peelSetS (digraphOfEdges H) ε cs.S cs.T,
        (outDegIn G u cs.T : ℝ) ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) *
          (((edgesBetween G cs.S cs.T).card : ℝ) / (cs.S.card : ℝ))) ∧
      (∀ v ∈ peelSetT (digraphOfEdges H) ε cs.S cs.T,
        (inDegIn G cs.S v : ℝ) ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) *
          (((edgesBetween G cs.S cs.T).card : ℝ) / (cs.T.card : ℝ))) ∧
      (H.card : ℝ) ≤ (1 + ε) ^ 2 *
        ((n_cap : ℝ) * threshold (Fintype.card V) ε / (1 - ε) ^ 2))
    (hgoodP : let cs := lt.cs
      let n := Fintype.card V
      let n_A := mpcBatchSize n_cap n ε
      let E_rem1 := cs.E_rem \ E_A
      let A₁ := E_rem1 ∩ edgesBetween G cs.S cs.T
      let remB1 := cs.remBudget - n_A
      (x : ℝ) ≤ 2 * (n_cap : ℝ) * threshold n ε / (1 - ε) ∧
      (L ≤ remB1 →
        4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤
          (A₁.card : ℝ) →
        x ≤ ((s₁.take L).filter fun e ↦ decide (e ∈ A₁)).length)) :
    let cs := lt.cs
    let n := Fintype.card V
    let n_A := mpcBatchSize n_cap n ε
    let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
    let remB1 := cs.remBudget - n_A
    let E'_1 := cs.E' ∪ E_A_rel
    GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
      (if x ≤ ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length then
        mpcLocalPeelNext c ε n_A lt E'_1 H₁ x s₁ best
      else
        let E_add := ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
        { lt with
          cs :=
            { cs with
              E' := E'_1 ∪ E_add, E_rem := (s₁.drop remB1).toFinset, remBudget := 0,
              peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
              paused := true }
          randSteps := lt.randSteps + 1 }) := by
  intro cs n n_A E_A_rel remB1 E'_1
  have hgood_copy := hgood
  rcases hgood with ⟨_, _, _, _, _, _, _, _, hother, hErem0, _, _,
    hE'sub, hdisj, hpart, _, _, _, _, _, hE'card, _, hprog, _⟩
  set E_rem1 := cs.E_rem \ E_A
  set A₁ := E_rem1 ∩ edgesBetween G cs.S cs.T
  have h1ε : 0 < 1 - ε := by linarith
  have hErem_subG : cs.E_rem ⊆ edgeFinset G := hErem0.trans hE_rel0_sub
  have hErem1_subG : E_rem1 ⊆ edgeFinset G := Finset.sdiff_subset.trans hErem_subG
  have hEA_rel_eq : E_A_rel = E_A ∩ (cs.E_rem ∩ edgesBetween G cs.S cs.T) := by
    ext e; simp only [E_A_rel, Finset.mem_filter, Finset.mem_inter, mem_edgesBetween]
    exact ⟨fun ⟨heA, h1, h2⟩ ↦ ⟨heA, hEA_sub heA, h1, h2,
      mem_edgeFinset.1 (hErem_subG (hEA_sub heA))⟩,
      fun ⟨heA, _, h1, h2, _⟩ ↦ ⟨heA, h1, h2⟩⟩
  have hdisj1 : Disjoint E'_1 A₁ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have he1 := (Finset.mem_inter.1 h2).1
    rcases Finset.mem_union.1 h1 with hE' | hEA
    · exact Finset.disjoint_left.1 hdisj hE' (Finset.mem_sdiff.1 he1).1
    · exact (Finset.mem_sdiff.1 he1).2 (Finset.mem_filter.1 hEA).1
  have hpart1 : E'_1 ∪ A₁ = edgesBetween G cs.S cs.T := by
    ext e
    simp only [Finset.mem_union, E'_1, hEA_rel_eq, A₁, E_rem1, Finset.mem_inter, Finset.mem_sdiff]
    conv_rhs => rw [← hpart]
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ((h | ⟨_, h1, h2⟩) | ⟨⟨h1, _⟩, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · by_cases heA : e ∈ E_A
        · exact Or.inl (Or.inr ⟨heA, h1, h2⟩)
        · exact Or.inr ⟨⟨h1, heA⟩, h2⟩
  have hfilt_congr : ∀ m : ℕ,
      ((s₁.take m).filter fun e ↦ decide (e ∈ A₁)) =
      ((s₁.take m).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)) := fun m ↦ by
    refine List.filter_congr fun e he ↦ ?_
    have he1 : e ∈ E_rem1 := hs1f ▸ List.mem_toFinset.2 (List.mem_of_mem_take he)
    have heG : G.Adj e.1 e.2 := mem_edgeFinset.1 (hErem1_subG he1)
    simp only [A₁, Finset.mem_inter, mem_edgesBetween, Finset.mem_product, he1, heG,
      true_and, and_true]
  have hErem1_le0 : (E_rem1.card : ℝ) ≤ (E_rel0.card : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card (Finset.sdiff_subset.trans hErem0))
  by_cases htake : x ≤ ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length
  · rw [ite_eq_left htake]
    refine goodMPCLocalTrace_peel G hc hε0 hε1 hcap2n hgood_copy hE_rel0_sub hnp hnh hSne hTne
      hEA_sub hEA_card hnA_le4 hnA_le_bud hrem1 hs1n hs1f htake hbest_ge_old
      hbest_ge_dens hbest_le_dens hpeak_step hgoodH.2.2 hgoodH.1 hgoodH.2.1 ?_
    set H_cur := H₁ ∪ ((splitAfterCount (cs.S ×ˢ cs.T) x s₁).1.filter
      fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
    have hns := vsetsUpdate_subset (digraphOfEdges H_cur) c ε cs.S cs.T
    rcases hprog with hleft | ⟨_, hbud_t⟩
    · left
      have happ := splitAfterCount_append (cs.S ×ˢ cs.T) x s₁
      have hsp2_sub : (splitAfterCount (cs.S ×ˢ cs.T) x s₁).2.toFinset ⊆ cs.E_rem := fun e he ↦
        Finset.sdiff_subset (hs1f ▸ List.mem_toFinset.2
          (happ ▸ List.mem_append_right _ (List.mem_toFinset.1 he)))
      have hsub_A : (splitAfterCount (cs.S ×ˢ cs.T) x s₁).2.toFinset ∩
          edgesBetween G (vsetsUpdate (digraphOfEdges H_cur) c ε cs.S cs.T).1
            (vsetsUpdate (digraphOfEdges H_cur) c ε cs.S cs.T).2 ⊆
          cs.E_rem ∩ edgesBetween G cs.S cs.T := by
        intro e he
        rcases Finset.mem_inter.1 he with ⟨h1, h2⟩
        rcases mem_edgesBetween.1 h2 with ⟨ha, hb, hab⟩
        exact Finset.mem_inter.2 ⟨hsp2_sub h1, mem_edgesBetween.2 ⟨hns.1 ha, hns.2 hb, hab⟩⟩
      exact (Nat.cast_le.2 (Finset.card_le_card hsub_A)).trans hleft
    · by_cases hA1_big :
          4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤
          (A₁.card : ℝ)
      · have hL_le : L ≤ remB1 := by
          dsimp only [remB1, cs, n, n_A] at hbud_t hnAL_le ⊢; omega
        right
        have hleL : x ≤ ((s₁.take L).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length := by
          rw [← hfilt_congr L]; exact hgoodP.2 hL_le hA1_big
        have hsp_len := splitAfterCount_fst_length_le_of_take_filter (cs.S ×ˢ cs.T) x L s₁ hleL
        have hstep_sub : (t + 1) * (n_A + L) = t * (n_A + L) + (n_A + L) := by ring
        dsimp only [remB1, cs, n, n_A] at hbud_t hnAL_le hsp_len hstep_sub ⊢; omega
      · left
        have hA1_lt : (A₁.card : ℝ) ≤ targetM := by
          have hlt1 : (A₁.card : ℝ) <
              4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) :=
            lt_of_not_ge hA1_big
          have hfac_nn : 0 ≤ 4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
              (threshold_nonneg (by omega))) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          calc (A₁.card : ℝ)
              ≤ 4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) :=
                hlt1.le
            _ ≤ 4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rel0.card : ℝ) :=
                mul_le_mul_of_nonneg_left hErem1_le0 hfac_nn
            _ ≤ targetM := htarget_prog
        have happ := splitAfterCount_append (cs.S ×ˢ cs.T) x s₁
        have hsp2_sub1 : (splitAfterCount (cs.S ×ˢ cs.T) x s₁).2.toFinset ⊆ E_rem1 := fun e he ↦
          hs1f ▸ List.mem_toFinset.2 (happ ▸ List.mem_append_right _ (List.mem_toFinset.1 he))
        have hsub_A1 : (splitAfterCount (cs.S ×ˢ cs.T) x s₁).2.toFinset ∩
            edgesBetween G (vsetsUpdate (digraphOfEdges H_cur) c ε cs.S cs.T).1
              (vsetsUpdate (digraphOfEdges H_cur) c ε cs.S cs.T).2 ⊆ A₁ := by
          intro e he
          rcases Finset.mem_inter.1 he with ⟨h1, h2⟩
          rcases mem_edgesBetween.1 h2 with ⟨ha, hb, hab⟩
          exact Finset.mem_inter.2 ⟨hsp2_sub1 h1, mem_edgesBetween.2 ⟨hns.1 ha, hns.2 hb, hab⟩⟩
        exact (Nat.cast_le.2 (Finset.card_le_card hsub_A1)).trans hA1_lt
  · rw [ite_eq_right htake]
    set E_add := ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
    have hEadd_sub : E_add ⊆ edgesBetween G cs.S cs.T := fun e he ↦ by
      have hm := List.mem_filter.1 (List.mem_toFinset.1 he)
      have he1 : e ∈ E_rem1 := hs1f ▸ List.mem_toFinset.2 (List.mem_of_mem_take hm.1)
      have hpr := Finset.mem_product.1 (of_decide_eq_true hm.2)
      exact mem_edgesBetween.2 ⟨hpr.1, hpr.2, mem_edgeFinset.1 (hErem1_subG he1)⟩
    have hE'1_sub : E'_1 ⊆ edgesBetween G cs.S cs.T :=
      Finset.union_subset hE'sub
        (hEA_rel_eq ▸ Finset.inter_subset_right.trans Finset.inter_subset_right)
    have happ_td := List.take_append_drop remB1 s₁
    have hda_td := List.nodup_append.1 (happ_td.symm ▸ hs1n)
    have hdrop_sub1 : (s₁.drop remB1).toFinset ⊆ E_rem1 := fun e he ↦
      hs1f ▸ List.mem_toFinset.2 (List.mem_of_mem_drop (List.mem_toFinset.1 he))
    have hdisj_td : Disjoint (s₁.take remB1).toFinset (s₁.drop remB1).toFinset := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact hda_td.2.2 e (List.mem_toFinset.1 h1) e (List.mem_toFinset.1 h2) rfl
    have hdisj_new : Disjoint (E'_1 ∪ E_add) (s₁.drop remB1).toFinset := by
      rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_union.1 h1 with hE1 | hEA
      · exact Finset.disjoint_left.1 hdisj1 hE1 (Finset.mem_inter.2 ⟨hdrop_sub1 h2, hE'1_sub hE1⟩)
      · exact Finset.disjoint_left.1 hdisj_td
          (List.mem_toFinset.2 (List.mem_of_mem_filter (List.mem_toFinset.1 hEA))) h2
    have hpart_new : (E'_1 ∪ E_add) ∪ ((s₁.drop remB1).toFinset ∩ edgesBetween G cs.S cs.T) =
        edgesBetween G cs.S cs.T := by
      refine Finset.Subset.antisymm
        (Finset.union_subset (Finset.union_subset hE'1_sub hEadd_sub)
          Finset.inter_subset_right) ?_
      intro e he
      rw [← hpart1, Finset.mem_union] at he
      rcases he with hE1 | hA1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hE1)
      · have he_s1 : e ∈ s₁ := List.mem_toFinset.1 (hs1f.symm ▸ (Finset.mem_inter.1 hA1).1)
        rw [← happ_td, List.mem_append] at he_s1
        rcases he_s1 with htk | hdrp
        · rcases mem_edgesBetween.1 (Finset.mem_inter.1 hA1).2 with ⟨h1, h2, _⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.2
            (List.mem_filter.2 ⟨htk, decide_eq_true (Finset.mem_product.2 ⟨h1, h2⟩)⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_inter.2
            ⟨List.mem_toFinset.2 hdrp, (Finset.mem_inter.1 hA1).2⟩)
    have hs1len : s₁.length = E_rem1.card := by rw [← hs1f, List.toFinset_card_of_nodup hs1n]
    have hErem1_card : E_rem1.card = cs.E_rem.card - n_A := by
      rw [Finset.card_sdiff_of_subset hEA_sub, hEA_card]
    have hdrop_card : (s₁.drop remB1).toFinset.card = remOther := by
      rw [List.toFinset_card_of_nodup hda_td.2.1, List.length_drop, hs1len, hErem1_card]
      dsimp only [remB1, cs, n, n_A] at hother hnA_le_bud ⊢; omega
    have hEadd_lt_x : E_add.card < x := by
      have h1 : E_add.card = ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length :=
        List.toFinset_card_of_nodup (hda_td.1.filter _)
      rw [h1]; exact lt_of_not_ge htake
    have hE'new_card : ((E'_1 ∪ E_add).card : ℝ) ≤
        ((lt.randSteps + 1 : ℕ) : ℝ) * (12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2) := by
      have hle_nat : (E'_1 ∪ E_add).card ≤ cs.E'.card + n_A + x := by
        have h1 := Finset.card_union_le E'_1 E_add
        have h2 := Finset.card_union_le cs.E' E_A_rel
        have h3 : E_A_rel.card ≤ E_A.card := Finset.card_filter_le _ _
        dsimp only [E'_1, cs, n, n_A] at h1 h2 h3 hEA_card hEadd_lt_x ⊢; omega
      have hle_r : ((E'_1 ∪ E_add).card : ℝ) ≤ (cs.E'.card : ℝ) + (n_A : ℝ) + (x : ℝ) := by
        exact_mod_cast hle_nat
      have hcap_r : (n_cap : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcap2n
      have hxi_nn : 0 ≤ threshold n ε := threshold_nonneg (by omega)
      have hnn : 0 ≤ (n : ℝ) * threshold n ε := mul_nonneg (Nat.cast_nonneg _) hxi_nn
      have hx_le8 : (x : ℝ) ≤ 8 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
        calc (x : ℝ) ≤ 2 * (n_cap : ℝ) * threshold n ε / (1 - ε) := hgoodP.1
          _ ≤ 2 * (2 * (n : ℝ)) * threshold n ε / (1 - ε) :=
              div_le_div_of_nonneg_right (by nlinarith only [hcap_r, hxi_nn]) h1ε.le
          _ ≤ 8 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
              rw [div_le_div_iff₀ h1ε (sq_pos_of_pos h1ε)]
              have hsq : (1 - ε) ^ 2 ≤ 1 - ε := by
                rw [sq]; exact mul_le_of_le_one_right h1ε.le (by linarith only [hε0])
              nlinarith only [hsq, h1ε, hnn]
      have h4div : 4 * (n : ℝ) * threshold n ε ≤ 4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos h1ε)]
        exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          hxi_nn) (pow_le_one₀ h1ε.le (by linarith only [hε0]))
      have hadd12 : 4 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 +
          8 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 =
          12 * (n : ℝ) * threshold n ε / (1 - ε) ^ 2 := by ring
      push_cast; linarith only [hE'card, hle_r, hnA_le4, hx_le8, h4div, hadd12]
    have htarget : (((s₁.drop remB1).toFinset ∩ edgesBetween G cs.S cs.T).card : ℝ) ≤
      targetM := by
      rcases hprog with hleft | ⟨_, hbud_t⟩
      · exact (Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter
          (hdrop_sub1.trans Finset.sdiff_subset) Finset.Subset.rfl))).trans hleft
      · have hL_le : L ≤ remB1 := by
          dsimp only [remB1, cs, n, n_A] at hbud_t hnAL_le ⊢; omega
        have hA1_lt : (A₁.card : ℝ) <
            4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) := by
          by_contra hbig
          push Not at hbig
          have hleL : x ≤ ((s₁.take L).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length := by
            rw [← hfilt_congr L]; exact hgoodP.2 hL_le hbig
          have hpref : (s₁.take L).filter (fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)) <+:
              (s₁.take remB1).filter (fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)) := by
            have hp : s₁.take L <+: s₁.take remB1 := by
              have heq : s₁.take L = (s₁.take remB1).take L := by
                rw [List.take_take, min_eq_left hL_le]
              rw [heq]; exact List.take_prefix L (s₁.take remB1)
            exact hp.filter _
          exact htake (hleL.trans hpref.length_le)
        have hfac_nn : 0 ≤ 4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) :=
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            (threshold_nonneg (by omega))) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        calc (((s₁.drop remB1).toFinset ∩ edgesBetween G cs.S cs.T).card : ℝ)
            ≤ (A₁.card : ℝ) := Nat.cast_le.2 (Finset.card_le_card
              (Finset.inter_subset_inter hdrop_sub1 Finset.Subset.rfl))
          _ ≤ 4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) :=
              hA1_lt.le
          _ ≤ 4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rel0.card : ℝ) :=
              mul_le_mul_of_nonneg_left hErem1_le0 hfac_nn
          _ ≤ targetM := htarget_prog
    exact goodMPCLocalTrace_pause G hgood_copy hE_rel0_sub hnp
      (Finset.union_subset hE'1_sub hEadd_sub) hdisj_new hpart_new
      (hdrop_sub1.trans Finset.sdiff_subset) hdrop_card hE'new_card hpeak_step htarget

/-- Helper: Branch 4 failure-probability bound given a good batch `E_A`. -/
theorem mpc_local_branch4_fail_le (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} {fetchCap n_cap L remOther r t : ℕ} {E_rel0 : Finset (V × V)} {targetM : ℝ}
    {lt : MPCLocalTrace V}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) (hn2 : 2 ≤ Fintype.card V)
    (hcap1 : 1 ≤ n_cap) (hcap2n : n_cap ≤ 2 * Fintype.card V)
    (hL_pos : 0 < L)
    (hnAL_le : mpcBatchSize n_cap (Fintype.card V) ε + L ≤
      fetchCap - t * (mpcBatchSize n_cap (Fintype.card V) ε + L))
    (hgood : GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM t lt)
    (hE_rel0_sub : E_rel0 ⊆ edgeFinset G)
    (hnp : lt.cs.paused = false) (hnh : lt.cs.halted = false)
    (hSne : lt.cs.S.Nonempty) (hTne : lt.cs.T.Nonempty)
    (hpeak_step : lt.cs.E'.card + lt.cs.remBudget ≤ 3 * fetchCap)
    (hfetch_lt_rem : fetchCap < remOther)
    (hnA_le4 : (mpcBatchSize n_cap (Fintype.card V) ε : ℝ) ≤
      4 * (Fintype.card V : ℝ) * threshold (Fintype.card V) ε)
    (hpA_fetch : 2 * (mpcBatchSize n_cap (Fintype.card V) ε : ℝ) / (ε * (1 - ε)) ≤
      (fetchCap : ℝ))
    (htarget_prog :
      4 * (n_cap : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) ^ 2 * (L : ℝ)) *
        (E_rel0.card : ℝ) ≤ targetM)
    {E_A : Finset (V × V)} (hEA_sub : E_A ⊆ lt.cs.E_rem)
    (hEA_card : E_A.card = mpcBatchSize n_cap (Fintype.card V) ε)
    (hnA_le_bud : mpcBatchSize n_cap (Fintype.card V) ε ≤ lt.cs.remBudget)
    (hrem1 : lt.cs.remBudget - mpcBatchSize n_cap (Fintype.card V) ε ≤ (lt.cs.E_rem \ E_A).card)
    (hge2xi : 2 * threshold (Fintype.card V) ε ≤
      ((E_A.filter fun e ↦ e.1 ∈ lt.cs.S ∧ e.2 ∈ lt.cs.T).card : ℝ))
    (hAt_lo : (1 - ε) * (((E_A.filter fun e ↦ e.1 ∈ lt.cs.S ∧ e.2 ∈ lt.cs.T).card : ℝ)) /
        ((mpcBatchSize n_cap (Fintype.card V) ε : ℝ) / (lt.cs.E_rem.card : ℝ)) ≤
      ((lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T).card : ℝ))
    (hAt_hi : ((lt.cs.E_rem ∩ edgesBetween G lt.cs.S lt.cs.T).card : ℝ) ≤
      (1 + ε) * (((E_A.filter fun e ↦ e.1 ∈ lt.cs.S ∧ e.2 ∈ lt.cs.T).card : ℝ)) /
        ((mpcBatchSize n_cap (Fintype.card V) ε : ℝ) / (lt.cs.E_rem.card : ℝ)))
    (hp : let cs := lt.cs
      let n_A := mpcBatchSize n_cap (Fintype.card V) ε
      let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
      let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (cs.E_rem.card : ℝ) +
        (cs.E'.card : ℝ)
      let p_raw := (n_cap : ℝ) * threshold (Fintype.card V) ε / ((1 - ε) * s_est)
      p_raw < 1 ∧ 0 ≤ p_raw) :
    let cs := lt.cs
    let n := Fintype.card V
    let n_A := mpcBatchSize n_cap n ε
    let E_A_rel := E_A.filter fun e ↦ e.1 ∈ cs.S ∧ e.2 ∈ cs.T
    let E_rem1 := cs.E_rem \ E_A
    let remB1 := cs.remBudget - n_A
    let E'_1 := cs.E' ∪ E_A_rel
    let s_est := (1 - ε) * ((E_A_rel.card : ℝ) / (n_A : ℝ)) * (cs.E_rem.card : ℝ) + (cs.E'.card : ℝ)
    let p_raw := (n_cap : ℝ) * threshold n ε / ((1 - ε) * s_est)
    let p : I := ⟨p_raw, hp.2, hp.1.le⟩
    let n_est := Nat.floor (s_est - (E'_1.card : ℝ))
    let est := s_est / Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ))
    let best := if est > cs.bestEst then (cs.S, cs.T, est)
      else (cs.bestS, cs.bestT, cs.bestEst)
    (((bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
      (poissonBinomial (List.replicate n_est p)).bind fun x ↦
        (uniformStreamPMF E_rem1).map fun s₁ ↦
          if x ≤ ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length then
            let sp := splitAfterCount (cs.S ×ˢ cs.T) x s₁
            let H₂ := (sp.1.filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
            let H := H₁ ∪ H₂
            let next := vsetsUpdate (digraphOfEdges H) c ε cs.S cs.T
            let hist := appendHist lt.histLen lt.histS lt.histT next.1 next.2
            ({ cs :=
                { S := next.1, T := next.2, bestS := best.1, bestT := best.2.1,
                  bestEst := best.2.2,
                  E' := (E'_1 ∪ H₂).filter fun e ↦ e.1 ∈ next.1 ∧ e.2 ∈ next.2,
                  E_rem := sp.2.toFinset, remBudget := remB1 - sp.1.length,
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                  paused := false, halted := false }
               histLen := lt.histLen + 1, histS := hist.1, histT := hist.2,
               localPeelCount := lt.localPeelCount + 1, randSteps := lt.randSteps + 1 } :
                MPCLocalTrace V)
          else
            let E_add := ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
            { lt with
              cs :=
                { cs with
                  E' := E'_1 ∪ E_add, E_rem := (s₁.drop remB1).toFinset, remBudget := 0,
                  peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
                  paused := true }
              randSteps := lt.randSteps + 1 }).toOuterMeasure
      {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
          lt'}).toReal ≤
      4 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by
  intro cs n n_A E_A_rel E_rem1 remB1 E'_1 s_est p_raw p n_est est best
  have hgood_copy := hgood
  rcases hgood with ⟨_, _, _, _, _, _, _, hbud, hother, hErem0, hScap, hTcap,
    hE'sub, hdisj, hpart, _, hbest_le, _, _, _, hE'card, _, hprog, _⟩
  have h1ε : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hxi_ge30 : 30 ≤ threshold n ε := by
    rw [threshold_eq]
    have hlog : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hdiv : 60 * Real.log (n : ℝ) ≤ 60 * Real.log (n : ℝ) / ε ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hε0)).2 (by nlinarith)
    linarith
  have hnA_pos : (0 : ℝ) < (n_A : ℝ) := Nat.cast_pos.2 (mpcBatchSize_pos n_cap n ε)
  have hErem_gt_fetch : fetchCap < cs.E_rem.card := by dsimp only [cs]; omega
  have hErem_pos : (0 : ℝ) < (cs.E_rem.card : ℝ) := by
    exact_mod_cast (Nat.zero_le fetchCap).trans_lt hErem_gt_fetch
  set p_A := (n_A : ℝ) / (cs.E_rem.card : ℝ)
  have hpA_pos : 0 < p_A := div_pos hnA_pos hErem_pos
  have hpA_lt : p_A < ε * (1 - ε) / 2 := by
    have h1 : 2 * (n_A : ℝ) / (ε * (1 - ε)) < (cs.E_rem.card : ℝ) :=
      hpA_fetch.trans_lt (Nat.cast_lt.2 hErem_gt_fetch)
    rw [div_lt_iff₀ (by positivity)] at h1
    dsimp only [p_A]; rw [div_lt_iff₀ hErem_pos]; linarith
  set A_t := cs.E_rem ∩ edgesBetween G cs.S cs.T
  set A₁ := E_rem1 ∩ edgesBetween G cs.S cs.T
  have hErem_subG : cs.E_rem ⊆ edgeFinset G := hErem0.trans hE_rel0_sub
  have hErem1_subG : E_rem1 ⊆ edgeFinset G := Finset.sdiff_subset.trans hErem_subG
  have hEA_rel_eq : E_A_rel = E_A ∩ A_t := by
    ext e; simp only [E_A_rel, A_t, Finset.mem_filter, Finset.mem_inter, mem_edgesBetween]
    exact ⟨fun ⟨heA, h1, h2⟩ ↦ ⟨heA, hEA_sub heA, h1, h2,
      mem_edgeFinset.1 (hErem_subG (hEA_sub heA))⟩,
      fun ⟨heA, _, h1, h2, _⟩ ↦ ⟨heA, h1, h2⟩⟩
  set a : ℝ := (E_A_rel.card : ℝ)
  have ha_ge60 : 60 ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hs_eq : s_est = (1 - ε) * (a / p_A) + (cs.E'.card : ℝ) := by
    dsimp only [s_est, a, p_A]; field_simp [hnA_pos.ne', hErem_pos.ne']
  have hs_pos : 0 < s_est := by rw [hs_eq]; positivity
  have hcard_part : ((edgesBetween G cs.S cs.T).card : ℝ) = (cs.E'.card : ℝ) + (A_t.card : ℝ) := by
    have hdj : Disjoint cs.E' A_t := hdisj.mono_right Finset.inter_subset_left
    have := Finset.card_union_of_disjoint hdj
    rw [hpart] at this; exact_mod_cast this
  have hs_hi : s_est ≤ ((edgesBetween G cs.S cs.T).card : ℝ) := by
    rw [hcard_part, hs_eq]
    have h1 : (1 - ε) * (a / p_A) = (1 - ε) * a / p_A := by ring
    linarith [hAt_lo]
  have hs_lo : ((1 - ε) / (1 + ε)) * ((edgesBetween G cs.S cs.T).card : ℝ) ≤ s_est := by
    rw [hcard_part, hs_eq]
    have hE'le : ((1 - ε) / (1 + ε)) * (cs.E'.card : ℝ) ≤ (cs.E'.card : ℝ) := by
      have h1 : (1 - ε) / (1 + ε) ≤ 1 := (div_le_one h1p).2 (by linarith)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    have hAle : ((1 - ε) / (1 + ε)) * (A_t.card : ℝ) ≤ (1 - ε) * (a / p_A) := by
      have h1 := mul_le_mul_of_nonneg_left hAt_hi (show 0 ≤ (1 - ε) / (1 + ε) by positivity)
      have hc1 : (1 - ε) / (1 + ε) * ((1 + ε) * a / p_A) = (1 - ε) * (a / p_A) := by
        field_simp [h1p.ne']
      linarith
    linarith
  have hA1_eq : A₁ = A_t \ E_A_rel := by
    rw [hEA_rel_eq]; ext e; simp only [A₁, E_rem1, A_t, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, fun h ↦ h2 h.1⟩,
      fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, fun heA ↦ h2 ⟨heA, h1, h3⟩⟩, h3⟩⟩
  have hA1_card_add : A₁.card + E_A_rel.card = A_t.card := by
    rw [hA1_eq]; exact Finset.card_sdiff_add_card_eq_card (hEA_rel_eq ▸ Finset.inter_subset_right)
  have hE'1_card : E'_1.card = cs.E'.card + E_A_rel.card :=
    Finset.card_union_of_disjoint
      (hdisj.mono_right (Finset.filter_subset _ _ |>.trans hEA_sub))
  have hdisj1 : Disjoint E'_1 A₁ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have he1 := (Finset.mem_inter.1 h2).1
    rcases Finset.mem_union.1 h1 with hE' | hEA
    · exact Finset.disjoint_left.1 hdisj hE' (Finset.mem_sdiff.1 he1).1
    · exact (Finset.mem_sdiff.1 he1).2 (Finset.mem_filter.1 hEA).1
  have hpart1 : E'_1 ∪ A₁ = edgesBetween G cs.S cs.T := by
    ext e; simp only [Finset.mem_union, E'_1, hEA_rel_eq, A₁, E_rem1, A_t, Finset.mem_inter,
      Finset.mem_sdiff]
    conv_rhs => rw [← hpart]
    simp only [Finset.mem_union, A_t, Finset.mem_inter]
    constructor
    · rintro ((h | ⟨_, h1, h2⟩) | ⟨⟨h1, _⟩, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · by_cases heA : e ∈ E_A
        · exact Or.inl (Or.inr ⟨heA, h1, h2⟩)
        · exact Or.inr ⟨⟨h1, heA⟩, h2⟩
  have hsub_s : s_est - (E'_1.card : ℝ) = (1 - ε - p_A) * (a / p_A) := by
    rw [hs_eq, hE'1_card, Nat.cast_add]
    have : a = p_A * (a / p_A) := (mul_div_cancel₀ a hpA_pos.ne').symm
    linarith
  have hsub_le_A1 : s_est - (E'_1.card : ℝ) ≤ (A₁.card : ℝ) := by
    have hA1_sub : (A₁.card : ℝ) = (A_t.card : ℝ) - a := by
      have : (A₁.card : ℝ) + a = (A_t.card : ℝ) := by dsimp only [a]; exact_mod_cast hA1_card_add
      linarith
    rw [hA1_sub, hs_eq, hE'1_card, Nat.cast_add]
    have h1 : (1 - ε) * (a / p_A) = (1 - ε) * a / p_A := by ring
    linarith [hAt_lo]
  have hsub_ge : (1 - ε) ^ 2 * (a / p_A) + 1 ≤ s_est - (E'_1.card : ℝ) := by
    rw [hsub_s]
    have h60 : (1 : ℝ) ≤ (ε * (1 - ε) / 2) * (a / p_A) := by
      have hrat : (1 : ℝ) < (ε * (1 - ε) / 2) / p_A := (one_lt_div hpA_pos).2 hpA_lt
      have heq : (ε * (1 - ε) / 2) * (a / p_A) = a * ((ε * (1 - ε) / 2) / p_A) := by ring
      rw [heq]
      calc (1 : ℝ) ≤ 60 * 1 := by norm_num
        _ ≤ a * ((ε * (1 - ε) / 2) / p_A) := mul_le_mul ha_ge60 hrat.le zero_le_one ha_pos.le
    have hcoeff : (1 - ε) ^ 2 + ε * (1 - ε) / 2 ≤ 1 - ε - p_A := by
      have hid : (1 - ε) ^ 2 + ε * (1 - ε) / 2 = 1 - ε - ε * (1 - ε) / 2 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ a / p_A by positivity)
    have hdist : ((1 - ε) ^ 2 + ε * (1 - ε) / 2) * (a / p_A) =
        (1 - ε) ^ 2 * (a / p_A) + (ε * (1 - ε) / 2) * (a / p_A) := by ring
    linarith
  have hn_est_pos : 0 < n_est :=
    Nat.floor_pos.2 (by linarith [show (0 : ℝ) ≤ (1 - ε) ^ 2 * (a / p_A) by positivity])
  have hn_est_le : n_est ≤ A₁.card := Nat.floor_le_of_le hsub_le_A1
  have hn_est_frac : (1 - ε) ^ 2 / (1 + ε) * (A₁.card : ℝ) ≤ (n_est : ℝ) := by
    have hfl : s_est - (E'_1.card : ℝ) - 1 ≤ (n_est : ℝ) := (Nat.sub_one_lt_floor _).le
    have hA1_le_At : (A₁.card : ℝ) ≤ (A_t.card : ℝ) := by
      exact_mod_cast (by omega : A₁.card ≤ A_t.card)
    have hAt_a : (A_t.card : ℝ) / (1 + ε) ≤ a / p_A := by
      rw [div_le_iff₀ h1p]
      have : (1 + ε) * a / p_A = a / p_A * (1 + ε) := by ring
      linarith [hAt_hi]
    calc (1 - ε) ^ 2 / (1 + ε) * (A₁.card : ℝ)
        ≤ (1 - ε) ^ 2 / (1 + ε) * (A_t.card : ℝ) :=
          mul_le_mul_of_nonneg_left hA1_le_At (by positivity)
      _ = (1 - ε) ^ 2 * ((A_t.card : ℝ) / (1 + ε)) := by ring
      _ ≤ (1 - ε) ^ 2 * (a / p_A) := mul_le_mul_of_nonneg_left hAt_a (by positivity)
      _ ≤ (n_est : ℝ) := by linarith
  have hn_est_mean : (n_est : ℝ) * (p : ℝ) ≤ (n_cap : ℝ) * threshold n ε / (1 - ε) := by
    have h1 : (n_est : ℝ) ≤ s_est :=
      (Nat.floor_le (by linarith [show (0 : ℝ) ≤ (1 - ε) ^ 2 * (a / p_A) by positivity])).trans
        (by linarith [show (0 : ℝ) ≤ (E'_1.card : ℝ) from Nat.cast_nonneg _])
    calc (n_est : ℝ) * (p : ℝ) ≤ s_est * ((n_cap : ℝ) * threshold n ε / ((1 - ε) * s_est)) :=
          mul_le_mul_of_nonneg_right h1 hp.2
      _ = (n_cap : ℝ) * threshold n ε / (1 - ε) := by field_simp [h1ε.ne', hs_pos.ne']
  have hsqrt_pos : 0 < Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ)) :=
    Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.2 hSne.card_pos) (Nat.cast_pos.2 hTne.card_pos))
  have hest_le_dens : est ≤ density G cs.S cs.T := by
    dsimp only [est]; rw [density_eq_div]; exact div_le_div_of_nonneg_right hs_hi hsqrt_pos.le
  have hest_ge_dens : ((1 - ε) / (1 + ε)) * density G cs.S cs.T ≤ est := by
    dsimp only [est]; rw [density_eq_div]
    calc ((1 - ε) / (1 + ε)) * (((edgesBetween G cs.S cs.T).card : ℝ) /
            Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ)))
        = (((1 - ε) / (1 + ε)) * ((edgesBetween G cs.S cs.T).card : ℝ)) /
            Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ)) := by ring
      _ ≤ s_est / Real.sqrt ((cs.S.card : ℝ) * (cs.T.card : ℝ)) :=
          div_le_div_of_nonneg_right hs_lo hsqrt_pos.le
  have hbest_ge_old : cs.bestEst ≤ best.2.2 := by dsimp only [best]; split_ifs <;> linarith
  have hbest_ge_est : est ≤ best.2.2 := by dsimp only [best]; split_ifs <;> linarith
  have hbest_le_dens : best.2.2 ≤ density G best.1 best.2.1 := by
    dsimp only [best]; split_ifs
    · exact hest_le_dens
    · exact hbest_le
  -- Joint product measure over `(H₁, x, s₁)` and union bound of `B_H` and `B_P`:
  let μ_joint : PMF (Finset (V × V) × ℕ × List (V × V)) :=
    (bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
      (poissonBinomial (List.replicate n_est p)).bind fun x ↦
        (uniformStreamPMF E_rem1).map fun s₁ ↦ (H₁, x, s₁)
  let mkTrace : Finset (V × V) × ℕ × List (V × V) → MPCLocalTrace V := fun ⟨H₁, x, s₁⟩ ↦
    if x ≤ ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).length then
      mpcLocalPeelNext c ε n_A lt E'_1 H₁ x s₁ best
    else
      let E_add := ((s₁.take remB1).filter fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
      { lt with
        cs :=
          { cs with
            E' := E'_1 ∪ E_add, E_rem := (s₁.drop remB1).toFinset, remBudget := 0,
            peakLocalEdges := max cs.peakLocalEdges (cs.E'.card + cs.remBudget),
            paused := true }
        randSteps := lt.randSteps + 1 }
  have hlaw : ((bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
      (poissonBinomial (List.replicate n_est p)).bind fun x ↦
        (uniformStreamPMF E_rem1).map fun s₁ ↦ mkTrace (H₁, x, s₁)) = μ_joint.map mkTrace := by
    dsimp only [μ_joint]; rw [PMF.map_bind]
    congr 1; funext H₁; rw [PMF.map_bind]
    congr 1; funext x; rw [PMF.map_comp]; rfl
  let GoodH : Set (Finset (V × V)) :=
    {H | (∀ u ∈ peelSetS (digraphOfEdges H) ε cs.S cs.T,
        (outDegIn G u cs.T : ℝ) ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) *
          (((edgesBetween G cs.S cs.T).card : ℝ) / (cs.S.card : ℝ))) ∧
      (∀ v ∈ peelSetT (digraphOfEdges H) ε cs.S cs.T,
        (inDegIn G cs.S v : ℝ) ≤ ((1 + ε) ^ 4 / (1 - ε) ^ 2) *
          (((edgesBetween G cs.S cs.T).card : ℝ) / (cs.T.card : ℝ))) ∧
      (H.card : ℝ) ≤ (1 + ε) ^ 2 * ((n_cap : ℝ) * threshold n ε / (1 - ε) ^ 2)}
  let B_H : Set (Finset (V × V) × ℕ × List (V × V)) :=
    {z | z.1 ∪ ((splitAfterCount (cs.S ×ˢ cs.T) z.2.1 z.2.2).1.filter
      fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset ∉ GoodH}
  let B_P : Set (Finset (V × V) × ℕ × List (V × V)) :=
    {z | ¬ ((z.2.1 : ℝ) ≤ 2 * (n_cap : ℝ) * threshold n ε / (1 - ε) ∧
      (L ≤ remB1 →
        4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤
          (A₁.card : ℝ) →
        z.2.1 ≤ ((z.2.2.take L).filter fun e ↦ decide (e ∈ A₁)).length))}
  have hfail_BH : (μ_joint.toOuterMeasure B_H).toReal ≤ 2 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by
    let toH : Finset (V × V) × ℕ × List (V × V) → Finset (V × V) := fun z ↦
      z.1 ∪ ((splitAfterCount (cs.S ×ˢ cs.T) z.2.1 z.2.2).1.filter
        fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset
    have hmapH : μ_joint.map toH = setSamplePMF E'_1 A₁ n_est p := by
      rw [← stream_setSample_marginal G hErem1_subG n_est p]
      dsimp only [μ_joint]; rw [PMF.map_bind]
      congr 1; funext H₁; rw [PMF.map_bind]
      congr 1; funext x; rw [PMF.map_comp]; rfl
    have hpre : B_H = toH ⁻¹' GoodHᶜ := rfl
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hmapH]
    exact mpc_setSample_step_fail_le G hSne hTne hScap hTcap hdisj1 hpart1
      hn_est_pos hn_est_le hε0 hε1 hn2 hs_pos hs_lo hs_hi hn_est_frac p rfl
  have hfail_BP : (μ_joint.toOuterMeasure B_P).toReal ≤ 2 / (n : ℝ) ^ 6 := by
    let toXS : Finset (V × V) × ℕ × List (V × V) → ℕ × List (V × V) := fun z ↦ z.2
    have hmapXS : μ_joint.map toXS =
        (poissonBinomial (List.replicate n_est p)).bind fun x ↦
          (uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁) := by
      dsimp only [μ_joint]; rw [PMF.map_bind]
      have hconst : ∀ H₁ : Finset (V × V),
          ((poissonBinomial (List.replicate n_est p)).bind fun x ↦
            (uniformStreamPMF E_rem1).map fun s₁ ↦ (H₁, x, s₁)).map toXS =
          (poissonBinomial (List.replicate n_est p)).bind fun x ↦
            (uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁) := fun H₁ ↦ by
        rw [PMF.map_bind]; congr 1; funext x; rw [PMF.map_comp]; rfl
      simp_rw [hconst]
      ext xs; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    by_cases hL_le : L ≤ remB1
    · have hL_E : L ≤ E_rem1.card := hL_le.trans hrem1
      have hpre : B_P = toXS ⁻¹' {xs | ¬ ((xs.1 : ℝ) ≤ 2 * (n_cap : ℝ) * threshold n ε / (1 - ε) ∧
          (4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤
              (A₁.card : ℝ) →
            xs.1 ≤ ((xs.2.take L).filter fun e ↦ decide (e ∈ A₁)).length))} := by
        ext z; simp only [B_P, toXS, Set.mem_preimage, Set.mem_ofPred_eq, hL_le, forall_true_left]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hmapXS]
      exact mpc_progress_step_fail_le Finset.inter_subset_left hn2 hcap1 hε0 hε1 p
        hn_est_mean hL_pos hL_E
    · have hpre : B_P = (fun z : Finset (V × V) × ℕ × List (V × V) ↦ z.2.1) ⁻¹'
          {x : ℕ | 2 * (n_cap : ℝ) * threshold n ε / (1 - ε) < (x : ℝ)} := by
        ext z; simp only [B_P, Set.mem_preimage, Set.mem_ofPred_eq, hL_le, false_implies,
          and_true, not_le]
      have hmapX : μ_joint.map (fun z ↦ z.2.1) = poissonBinomial (List.replicate n_est p) := by
        have h1 : (fun z : Finset (V × V) × ℕ × List (V × V) ↦ z.2.1) = Prod.fst ∘ toXS := rfl
        rw [h1, ← PMF.map_comp, hmapXS, PMF.map_bind]
        have h2 : ∀ x : ℕ, ((uniformStreamPMF E_rem1).map fun s₁ ↦ (x, s₁)).map Prod.fst =
            PMF.pure x := fun x ↦ by
          rw [PMF.map_comp]; ext y; rw [PMF.map_apply, PMF.pure_apply]
          by_cases hy : y = x
          · rw [ite_eq_left hy]; simp only [Function.comp_apply, hy, ↓reduceIte, PMF.tsum_coe]
          · rw [ite_eq_right hy]; simp only [Function.comp_apply, hy, ↓reduceIte, tsum_zero]
        simp_rw [h2, PMF.bind_pure]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hmapX]
      have hcap1_r : (1 : ℝ) ≤ (n_cap : ℝ) := by exact_mod_cast hcap1
      have hxi_m : threshold n ε ≤ (n_cap : ℝ) * threshold n ε / (1 - ε) := by
        rw [le_div_iff₀ h1ε]; nlinarith only [hε0, hcap1_r, hxi_ge30]
      have h20 := poissonBinomial_replicate_upper_fail_le hn2 hε0 hε1 p hxi_m hn_est_mean
      have hsub : {x : ℕ | 2 * (n_cap : ℝ) * threshold n ε / (1 - ε) < (x : ℝ)} ⊆
          {x : ℕ | (1 + ε) * ((n_cap : ℝ) * threshold n ε / (1 - ε)) ≤ (x : ℝ)} := fun x hx ↦ by
        change 2 * (n_cap : ℝ) * threshold n ε / (1 - ε) < (x : ℝ) at hx
        change (1 + ε) * ((n_cap : ℝ) * threshold n ε / (1 - ε)) ≤ (x : ℝ)
        have h1 : (1 + ε) * ((n_cap : ℝ) * threshold n ε / (1 - ε)) ≤
            2 * (n_cap : ℝ) * threshold n ε / (1 - ε) := by
          have : 2 * (n_cap : ℝ) * threshold n ε / (1 - ε) =
              2 * ((n_cap : ℝ) * threshold n ε / (1 - ε)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith only [hε1])
            (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hxi_ge30])) h1ε.le)
        linarith only [hx, h1]
      have h20_le : (1 : ℝ) / (n : ℝ) ^ 20 ≤ 2 / (n : ℝ) ^ 6 := by
        have h1 : (1 : ℝ) / (n : ℝ) ^ 20 ≤ 1 / (n : ℝ) ^ 6 :=
          one_div_le_one_div_of_le (pow_pos hn_pos 6)
            (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by omega))
        have h2 : (1 : ℝ) / (n : ℝ) ^ 6 ≤ 2 / (n : ℝ) ^ 6 :=
          div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hn_pos.le 6)
        exact h1.trans h2
      exact (toOuterMeasure_toReal_le_of_support_subset _ fun x _ hx ↦ hsub hx).trans
        (h20.trans h20_le)
  have hcov : ∀ z ∈ μ_joint.support,
      z ∈ mkTrace ⁻¹' {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0
        targetM (t + 1) lt'} →
      z ∈ B_H ∪ B_P := by
    rintro ⟨H₁, x, s₁⟩ hz hbad
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hgoodH : H₁ ∪ ((splitAfterCount (cs.S ×ˢ cs.T) x s₁).1.filter
        fun e ↦ decide (e ∈ cs.S ×ˢ cs.T)).toFinset ∈ GoodH := not_not.1 hnot.1
    have hgoodP : (x : ℝ) ≤ 2 * (n_cap : ℝ) * threshold n ε / (1 - ε) ∧
        (L ≤ remB1 →
          4 * (n_cap : ℝ) * threshold n ε / ((1 - ε) ^ 2 * (L : ℝ)) * (E_rem1.card : ℝ) ≤
            (A₁.card : ℝ) →
          x ≤ ((s₁.take L).filter fun e ↦ decide (e ∈ A₁)).length) := not_not.1 hnot.2
    have hs1_supp : s₁ ∈ (uniformStreamPMF E_rem1).support := by
      simp only [μ_joint, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
      rcases hz with ⟨_, _, _, _, s₁', hs₁', heq⟩
      exact (Prod.mk.inj (Prod.mk.inj heq).2).2 ▸ hs₁'
    rcases (mem_support_uniformStreamPMF E_rem1).1 hs1_supp with ⟨hs1n, hs1f⟩
    exact hbad (mpc_local_branch4_mkTrace_good G hc hε0 hε1 hn2 hcap2n hnAL_le hgood_copy
      hE_rel0_sub hnp hnh hSne hTne hpeak_step hnA_le4 htarget_prog hEA_sub hEA_card hnA_le_bud
      hrem1 hbest_ge_old (hest_ge_dens.trans hbest_ge_est) hbest_le_dens hs1n hs1f hgoodH hgoodP)
  change (((bernoulliSubsetPMF E'_1 p).bind fun H₁ ↦
      (poissonBinomial (List.replicate n_est p)).bind fun x ↦
        (uniformStreamPMF E_rem1).map fun s₁ ↦ mkTrace (H₁, x, s₁)).toOuterMeasure
      {lt' | ¬ GoodMPCLocalTrace G c ε fetchCap n_cap L remOther r E_rel0 targetM (t + 1)
          lt'}).toReal ≤ 4 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7
  rw [hlaw, PMF.toOuterMeasure_map_apply]
  have hmono := toOuterMeasure_toReal_le_of_support_subset μ_joint hcov
  have hunion := toOuterMeasure_union_toReal_le μ_joint B_H B_P
  have hadd : (2 : ℝ) / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 + 2 / (n : ℝ) ^ 6 =
      4 / (n : ℝ) ^ 6 + 1 / (n : ℝ) ^ 7 := by ring
  linarith only [hmono, hunion, hfail_BH, hfail_BP, hadd]

end MPCAnalysisHelpers

end Papers.arxiv_2311_10924

end
