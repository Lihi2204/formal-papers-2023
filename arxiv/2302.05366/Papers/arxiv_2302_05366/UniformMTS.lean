module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05366.UniformMTSDefs
public import Mathlib.NumberTheory.Harmonic.Defs
import CslibFrontier.Foundations.NumberTheory.Harmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform MTS Competitiveness Bounds and Counterexample (`thm:unifmts`, `intro-theorem:unif-mts`)

This module proves the main results for Section 4 (`main.tex:717-751`) of `arXiv:2302.05366`:

1. **`2 / α + 2` upper bound (`unifMTS_expectedCost_le_inv_alpha`)**: matches the `2 / α + 2`
   branch of `thm:unifmts` verbatim.
2. **`2 * H_{n - 1} + 2` upper bound (`unifMTS_expectedCost_le_harmonic`)**: sharp harmonic upper
   bound for `UnifMTS` with `O_{LTS}`.
3. **Repaired main theorems (`unifMTS_competitive_repaired`,
   `intro_unifMTS_competitive_repaired`)**: `UnifMTS` with `O_{LTS}` is
   `min (2 * H_{n - 1} + 2) (2 / α + 2)`-competitive for all `n ≥ 1` and `0 ≤ α ≤ 1`.
4. **Counterexample to the literal `2 * H_n` branch (`unifMTS_not_two_mul_harmonic_competitive`)**:
   on `Fin 2` (`n = 2`, `2 * H_2 = 3`), repeating `[(9/10, 0), (1/10, 9/10), (1/100, 1/10)]`
   forces deterministic cost `(381/100) * m` against `OPT ≤ (101/100) * m` for every `α ∈ [0, 1]`.
-/

open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2302_05366

open Cslib.Probability.PMF

/-! ### Part 1: `2 / α + 2` upper bound -/

section InvAlphaBound

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

private theorem tsum_pure_mul_mts {α : Type*} (a : α) (f : α → ℝ≥0∞) :
    (∑' x, PMF.pure a x * f x) = f a := by
  rw [tsum_eq_single a (fun x hx => by simp [PMF.pure_apply, hx])]
  simp

private theorem mix_same_mts {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : ℝ≥0∞) :
    ENNReal.ofReal α * x + ENNReal.ofReal (1 - α) * x = x := by
  rw [← add_mul, ← ENNReal.ofReal_add hα0 (by linarith)]
  norm_num

private noncomputable def phiAlpha (α : ℝ) (acc : S → ℝ≥0) (cur : S)
    (rs : List (S → ℝ≥0)) : ℝ≥0∞ :=
  ((1 - acc cur : ℝ≥0) : ℝ≥0∞) +
    (if outlastCount acc rs cur = 0 then 0 else 2 / ENNReal.ofReal α) +
    (2 / ENNReal.ofReal α + 2) * (remPhases acc rs : ℝ≥0∞)

private theorem expectedAdditiveFrom_le_phiAlpha (s₀ : S) {α : ℝ} (hαpos : 0 < α) (hα1 : α ≤ 1) :
    ∀ (remReqs pastReqs : List (S → ℝ≥0)) (pastAns : List S),
      runPhaseAcc pastReqs (pastAns.getLastD s₀) < 1 →
      expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
        α hαpos.le hα1 pastReqs remReqs pastAns ≤
      phiAlpha α (runPhaseAcc pastReqs) (pastAns.getLastD s₀) remReqs := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns _
    rw [expectedAdditiveFrom_nil]
    exact bot_le
  | cons r rs ih =>
    intro pastReqs pastAns hcur_lt
    set acc := runPhaseAcc pastReqs with hacc_def
    set cur := pastAns.getLastD s₀ with hcur_def
    have hih_apply : ∀ s', (phaseStep acc r).1 s' < 1 →
        expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
          α hαpos.le hα1 (pastReqs ++ [r]) rs (pastAns ++ [s']) ≤
        phiAlpha α (phaseStep acc r).1 s' rs := by
      intro s' hs'
      have h := ih (pastReqs ++ [r]) (pastAns ++ [s'])
      have hlast : (pastAns ++ [s']).getLastD s₀ = s' := by simp
      rw [runPhaseAcc_append_singleton, ← hacc_def, hlast] at h
      exact h hs'
    rw [expectedAdditiveFrom_cons, tsum_mixPMF_mul]
    simp only [mtsStepCostFn_eq, ← hcur_def]
    by_cases hstay : acc cur + r cur < 1
    · have hU : (unsatStates acc r).Nonempty :=
        ⟨cur, mem_unsatStates_iff.mpr hstay⟩
      have hstep_eq : phaseStep acc r = (fun s => acc s + r s, 0) := phaseStep_of_nonempty hU
      have hstay' : runPhaseAcc pastReqs (pastAns.getLastD s₀) + r (pastAns.getLastD s₀) < 1 := by
        rwa [← hacc_def, ← hcur_def]
      have hrand : (unifMTSAlg s₀).randStep pastReqs r pastAns = PMF.pure cur := by
        simpa only [← hcur_def] using unifMTSAlg_step_stay hstay'
      have horc : (oracleLTS s₀).oracleStep pastReqs r rs pastAns = PMF.pure cur := by
        simpa only [← hcur_def] using oracleLTS_step_stay (futReqs := rs) hstay'
      rw [hrand, horc, tsum_pure_mul_mts, mix_same_mts hαpos.le hα1]
      have hcost : (mtsStepCost cur r cur : ℝ≥0∞) = (r cur : ℝ≥0∞) := by
        rw [mtsStepCost_self]
      rw [hcost]
      have hacc' : (phaseStep acc r).1 cur = acc cur + r cur := by rw [hstep_eq]
      have hih' := hih_apply cur (hacc' ▸ hstay)
      have hrem : remPhases acc (r :: rs) = remPhases (phaseStep acc r).1 rs := by
        rw [remPhases_cons, hstep_eq, zero_add]
      have hout : (if outlastCount (phaseStep acc r).1 rs cur = 0 then (0 : ℝ≥0∞)
          else 2 / ENNReal.ofReal α) ≤
          (if outlastCount acc (r :: rs) cur = 0 then 0 else 2 / ENNReal.ofReal α) := by
        have hle := outlastCount_stay_le acc r rs hstay
        rw [hstep_eq]
        dsimp only
        split_ifs with h1 h2
        · exact le_rfl
        · exact bot_le
        · exfalso; omega
        · exact le_rfl
      calc (r cur : ℝ≥0∞) + expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀)
            (oracleLTS s₀) α hαpos.le hα1 (pastReqs ++ [r]) rs (pastAns ++ [cur])
          ≤ (r cur : ℝ≥0∞) + phiAlpha α (phaseStep acc r).1 cur rs := add_le_add_right hih' _
        _ = ((r cur : ℝ≥0∞) + ((1 - (acc cur + r cur) : ℝ≥0) : ℝ≥0∞)) +
              (if outlastCount (phaseStep acc r).1 rs cur = 0 then 0
                else 2 / ENNReal.ofReal α) +
              (2 / ENNReal.ofReal α + 2) * (remPhases (phaseStep acc r).1 rs : ℝ≥0∞) := by
            unfold phiAlpha; rw [hacc']; ring
        _ ≤ phiAlpha α acc cur (r :: rs) := by
            unfold phiAlpha
            rw [mts_stay_diff hstay, hrem]
            exact add_le_add_left (add_le_add_right hout _) _
    · by_cases hU : (unsatStates acc r).Nonempty
      · have hstep_eq : phaseStep acc r = (fun s => acc s + r s, 0) := phaseStep_of_nonempty hU
        have hrem : remPhases acc (r :: rs) = remPhases (phaseStep acc r).1 rs := by
          rw [remPhases_cons, hstep_eq, zero_add]
        have hout_ne0 : outlastCount acc (r :: rs) cur ≠ 0 := by
          have h1 := card_unsat_le_outlastCount acc r rs hstay
          have hpos := Finset.card_pos.mpr hU
          omega
        have hstay' : ¬ (runPhaseAcc pastReqs (pastAns.getLastD s₀) +
            r (pastAns.getLastD s₀) < 1) := by
          rwa [← hacc_def, ← hcur_def]
        have hrand : (unifMTSAlg s₀).randStep pastReqs r pastAns =
            uniformOfFinset (unsatStates acc r) hU := by
          simpa only [← hacc_def] using unifMTSAlg_step_mid hstay' (by rwa [← hacc_def])
        let sStar := ltsPick acc r rs hU
        have horc : (oracleLTS s₀).oracleStep pastReqs r rs pastAns = PMF.pure sStar := by
          simpa only [← hacc_def, sStar] using
            oracleLTS_step_mid (futReqs := rs) hstay' (by rwa [← hacc_def])
        rw [hrand, horc, tsum_pure_mul_mts]
        have hsStar_mem : sStar ∈ unsatStates acc r := (ltsPick_spec acc r rs hU).1
        have hsStar_lt : (phaseStep acc r).1 sStar < 1 := by
          rw [hstep_eq]; exact (Finset.mem_filter.mp hsStar_mem).2
        have h_orc : (mtsStepCost cur r sStar : ℝ≥0∞) +
            expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
              α hαpos.le hα1 (pastReqs ++ [r]) rs (pastAns ++ [sStar]) ≤
            2 + (2 / ENNReal.ofReal α + 2) * (remPhases acc (r :: rs) : ℝ≥0∞) := by
          have hih' := hih_apply sStar hsStar_lt
          have hzero : outlastCount (phaseStep acc r).1 rs sStar = 0 := by
            rw [hstep_eq]; exact outlastCount_ltsPick acc r rs hU
          calc _ ≤ (mtsStepCost cur r sStar : ℝ≥0∞) + phiAlpha α (phaseStep acc r).1 sStar rs :=
                add_le_add_right hih' _
            _ = ((mtsStepCost cur r sStar : ℝ≥0∞) + ((1 - (acc sStar + r sStar) : ℝ≥0) : ℝ≥0∞)) +
                  (2 / ENNReal.ofReal α + 2) * (remPhases acc (r :: rs) : ℝ≥0∞) := by
                unfold phiAlpha; rw [hzero, hrem, hstep_eq]; simp [add_assoc]
            _ ≤ 2 + (2 / ENNReal.ofReal α + 2) * (remPhases acc (r :: rs) : ℝ≥0∞) :=
                add_le_add_left (mts_mid_step_le_two hsStar_mem) _
        have h_rand : (∑' s', uniformOfFinset (unsatStates acc r) hU s' *
            ((mtsStepCost cur r s' : ℝ≥0∞) +
              expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
                α hαpos.le hα1 (pastReqs ++ [r]) rs (pastAns ++ [s']))) ≤
            2 + 2 / ENNReal.ofReal α +
              (2 / ENNReal.ofReal α + 2) * (remPhases acc (r :: rs) : ℝ≥0∞) := by
          refine tsum_pmf_mul_le_of_support _ fun s' hs'_sup => ?_
          have hs' : s' ∈ unsatStates acc r := (mem_support_uniformOfFinset_iff _ _).mp hs'_sup
          have hs'_lt : (phaseStep acc r).1 s' < 1 := by
            rw [hstep_eq]; exact (Finset.mem_filter.mp hs').2
          have hih' := hih_apply s' hs'_lt
          have hif : (if outlastCount (phaseStep acc r).1 rs s' = 0 then (0 : ℝ≥0∞)
              else 2 / ENNReal.ofReal α) ≤ 2 / ENNReal.ofReal α := by
            split_ifs
            · exact bot_le
            · exact le_rfl
          calc _ ≤ (mtsStepCost cur r s' : ℝ≥0∞) + phiAlpha α (phaseStep acc r).1 s' rs :=
                add_le_add_right hih' _
            _ = ((mtsStepCost cur r s' : ℝ≥0∞) + ((1 - (acc s' + r s') : ℝ≥0) : ℝ≥0∞)) +
                  (if outlastCount (phaseStep acc r).1 rs s' = 0 then 0
                    else 2 / ENNReal.ofReal α) +
                  (2 / ENNReal.ofReal α + 2) * (remPhases acc (r :: rs) : ℝ≥0∞) := by
                unfold phiAlpha; rw [hrem, hstep_eq]; dsimp only; ring
            _ ≤ 2 + 2 / ENNReal.ofReal α +
                  (2 / ENNReal.ofReal α + 2) * (remPhases acc (r :: rs) : ℝ≥0∞) :=
                add_le_add_left (add_le_add (mts_mid_step_le_two hs') hif) _
        have ha0 : ENNReal.ofReal α ≠ 0 := by
          simp [ENNReal.ofReal_eq_zero, not_le.mpr hαpos]
        have hmix_alg :
            ENNReal.ofReal α * (2 : ℝ≥0∞) +
              ENNReal.ofReal (1 - α) * (2 + 2 / ENNReal.ofReal α) =
            2 / ENNReal.ofReal α := by
          have h1 : ENNReal.ofReal α * (2 / ENNReal.ofReal α) = 2 := by
            rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel ha0 ENNReal.ofReal_ne_top,
              mul_one]
          calc ENNReal.ofReal α * 2 + ENNReal.ofReal (1 - α) * (2 + 2 / ENNReal.ofReal α)
              = (ENNReal.ofReal α * 2 + ENNReal.ofReal (1 - α) * 2) +
                  ENNReal.ofReal (1 - α) * (2 / ENNReal.ofReal α) := by ring
            _ = 2 + ENNReal.ofReal (1 - α) * (2 / ENNReal.ofReal α) := by
                rw [mix_same_mts hαpos.le hα1]
            _ = ENNReal.ofReal α * (2 / ENNReal.ofReal α) +
                  ENNReal.ofReal (1 - α) * (2 / ENNReal.ofReal α) := by
                conv_lhs => arg 1; rw [← h1]
            _ = 2 / ENNReal.ofReal α := mix_same_mts hαpos.le hα1 _
        set tail := (2 / ENNReal.ofReal α + 2) * (remPhases acc (r :: rs) : ℝ≥0∞)
        calc ENNReal.ofReal α * _ + ENNReal.ofReal (1 - α) * _
            ≤ ENNReal.ofReal α * (2 + tail) +
                ENNReal.ofReal (1 - α) * (2 + 2 / ENNReal.ofReal α + tail) :=
              add_le_add (mul_le_mul_right h_orc _) (mul_le_mul_right h_rand _)
          _ = (ENNReal.ofReal α * 2 + ENNReal.ofReal (1 - α) * (2 + 2 / ENNReal.ofReal α)) +
                (ENNReal.ofReal α * tail + ENNReal.ofReal (1 - α) * tail) := by ring
          _ = 2 / ENNReal.ofReal α + tail := by
              rw [hmix_alg, mix_same_mts hαpos.le hα1]
          _ ≤ phiAlpha α acc cur (r :: rs) := by
              unfold phiAlpha
              simp only [hout_ne0, ↓reduceIte]
              exact add_le_add_left (le_add_left le_rfl) _
      · have hfull : ∀ t, 1 ≤ acc t + r t := by
          intro t
          by_contra hlt
          exact hU ⟨t, mem_unsatStates_iff.mpr (lt_of_not_ge hlt)⟩
        have hstay' : ¬ (runPhaseAcc pastReqs (pastAns.getLastD s₀) +
            r (pastAns.getLastD s₀) < 1) := by
          rwa [← hacc_def, ← hcur_def]
        have hrand : (unifMTSAlg s₀).randStep pastReqs r pastAns = PMF.pure (minCostState r) :=
          unifMTSAlg_step_end hstay' (by rwa [← hacc_def])
        have horc : (oracleLTS s₀).oracleStep pastReqs r rs pastAns =
            PMF.pure (minCostState r) :=
          oracleLTS_step_end hstay' (by rwa [← hacc_def])
        rw [hrand, horc, tsum_pure_mul_mts, mix_same_mts hαpos.le hα1]
        set δStar := Finset.univ.sup' Finset.univ_nonempty (satFrac acc r)
        set m : ℝ≥0 := minTaskCost r
        set q : ℕ := Nat.floor ((1 - δStar) * m)
        have hsmin_lt : (phaseStep acc r).1 (minCostState r) < 1 := by
          rw [phaseStep_of_not_nonempty hU]
          dsimp only
          rw [(minCostState_spec r).1]
          exact rem'_mul_minTaskCost_lt_one
        have hih' := hih_apply (minCostState r) hsmin_lt
        have hrem_eq : remPhases acc (r :: rs) = 1 + q + remPhases (phaseStep acc r).1 rs := by
          rw [remPhases_cons, phaseStep_of_not_nonempty hU]
        have hstep_stay := mts_end_step_le cur hU
        have hif_next : (if outlastCount (phaseStep acc r).1 rs (minCostState r) = 0 then (0 : ℝ≥0∞)
            else 2 / ENNReal.ofReal α) ≤ 2 / ENNReal.ofReal α := by
          split_ifs
          · exact bot_le
          · exact le_rfl
        set C := (2 / ENNReal.ofReal α + 2)
        have h1leC : (1 : ℝ≥0∞) ≤ C := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (le_add_left le_rfl)
        have hqle : (q : ℝ≥0∞) ≤ C * (q : ℝ≥0∞) := by
          simpa [one_mul] using mul_le_mul_left h1leC (q : ℝ≥0∞)
        have hδ_bound : ((δStar * m : ℝ≥0) : ℝ≥0∞) ≤
            ((1 - acc cur : ℝ≥0) : ℝ≥0∞) +
              if outlastCount acc (r :: rs) cur = 0 then 0 else 2 / ENNReal.ofReal α := by
          by_cases hzero : outlastCount acc (r :: rs) cur = 0
          · simp only [hzero, ↓reduceIte, add_zero]
            exact_mod_cast deltaStar_mul_minTaskCost_le_of_outlastCount_zero hcur_lt hfull hzero
          · simp only [hzero, ↓reduceIte]
            have hle1 : ((δStar * m : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
              exact_mod_cast deltaStar_mul_minTaskCost_le_one hfull
            have h1_le_div : (1 : ℝ≥0∞) ≤ 2 / ENNReal.ofReal α := by
              have hle : ENNReal.ofReal α ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hα1
              calc (1 : ℝ≥0∞) = 1 / 1 := (div_one 1).symm
                _ ≤ 2 / ENNReal.ofReal α := ENNReal.div_le_div (by norm_num) hle
            exact (hle1.trans h1_le_div).trans (le_add_left le_rfl)
        calc (mtsStepCost cur r (minCostState r) : ℝ≥0∞) +
              expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
                α hαpos.le hα1 (pastReqs ++ [r]) rs (pastAns ++ [minCostState r])
            ≤ (mtsStepCost cur r (minCostState r) : ℝ≥0∞) +
                phiAlpha α (phaseStep acc r).1 (minCostState r) rs := add_le_add_right hih' _
          _ = ((mtsStepCost cur r (minCostState r) : ℝ≥0∞) +
                ((1 - (phaseStep acc r).1 (minCostState r) : ℝ≥0) : ℝ≥0∞)) +
              (if outlastCount (phaseStep acc r).1 rs (minCostState r) = 0 then 0
                else 2 / ENNReal.ofReal α) +
              C * (remPhases (phaseStep acc r).1 rs : ℝ≥0∞) := by unfold phiAlpha; ring
          _ ≤ (2 + (δStar * m : ℝ≥0) + (q : ℝ≥0∞)) + 2 / ENNReal.ofReal α +
              C * (remPhases (phaseStep acc r).1 rs : ℝ≥0∞) :=
              add_le_add_left (add_le_add hstep_stay hif_next) _
          _ = (δStar * m : ℝ≥0) + C + (q : ℝ≥0∞) +
              C * (remPhases (phaseStep acc r).1 rs : ℝ≥0∞) := by simp only [C]; ring
          _ ≤ (δStar * m : ℝ≥0) + C + C * (q : ℝ≥0∞) +
              C * (remPhases (phaseStep acc r).1 rs : ℝ≥0∞) :=
              add_le_add_left (add_le_add_right hqle _) _
          _ = (δStar * m : ℝ≥0) + C * (remPhases acc (r :: rs) : ℝ≥0∞) := by
              rw [hrem_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
          _ ≤ phiAlpha α acc cur (r :: rs) := by
              unfold phiAlpha
              exact add_le_add_left hδ_bound _

/-- **`2 / α + 2` upper bound**: for `0 < α ≤ 1`, `UnifMTS` with `O_{LTS}` incurs expected cost at
most `(2 / α + 2) * OPT(σ) + (1 + 2 / α)`. -/
theorem unifMTS_expectedCost_le_inv_alpha (s₀ : S) {α : ℝ} (hαpos : 0 < α) (hα1 : α ≤ 1)
    (σ : List (S → ℝ≥0)) :
    expectedCost (unifMTSGame S s₀) (unifMTSAlg s₀) (oracleLTS s₀) α hαpos.le hα1 σ ≤
      (2 / ENNReal.ofReal α + 2) * (unifMTSGame S s₀).optCost σ +
        (1 + 2 / ENNReal.ofReal α) := by
  rw [unifMTSGame_expectedCost_eq]
  have h := expectedAdditiveFrom_le_phiAlpha s₀ hαpos hα1 σ [] []
    (by rw [runPhaseAcc_nil]; norm_num)
  simp only [List.getLastD_nil, runPhaseAcc_nil] at h
  have hif : (if outlastCount (fun _ => (0 : ℝ≥0)) σ s₀ = 0 then (0 : ℝ≥0∞)
      else 2 / ENNReal.ofReal α) ≤ 2 / ENNReal.ofReal α := by
    split_ifs
    · exact bot_le
    · exact le_rfl
  calc expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
        α hαpos.le hα1 [] σ []
      ≤ phiAlpha α (fun _ => 0) s₀ σ := h
    _ = 1 + (if outlastCount (fun _ => (0 : ℝ≥0)) σ s₀ = 0 then 0 else 2 / ENNReal.ofReal α) +
          (2 / ENNReal.ofReal α + 2) * (remPhases (fun _ => 0) σ : ℝ≥0∞) := by
        unfold phiAlpha; simp
    _ ≤ 1 + 2 / ENNReal.ofReal α +
          (2 / ENNReal.ofReal α + 2) * (unifMTSGame S s₀).optCost σ :=
        add_le_add (add_le_add_right hif 1) (mul_le_mul_right (remPhases_le_optCost s₀ σ) _)
    _ = (2 / ENNReal.ofReal α + 2) * (unifMTSGame S s₀).optCost σ +
          (1 + 2 / ENNReal.ofReal α) := add_comm _ _

end InvAlphaBound

/-! ### Part 2: `2 * H_{n-1} + 2` harmonic upper bound -/

section HarmonicBound

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

private theorem sum_range_harmonic :
    ∀ u : ℕ, (∑ m ∈ Finset.range u, (harmonic m : ℚ)) + (u : ℚ) = (u : ℚ) * harmonic u := by
  intro u
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, harmonic_succ, Nat.cast_add, Nat.cast_one]
    have hu1 : ((u : ℚ) + 1) ≠ 0 := by positivity
    calc (∑ m ∈ Finset.range u, (harmonic m : ℚ)) + harmonic u + ((u : ℚ) + 1)
        = ((∑ m ∈ Finset.range u, (harmonic m : ℚ)) + (u : ℚ)) + harmonic u + 1 := by ring
      _ = (u : ℚ) * harmonic u + harmonic u + 1 := by rw [ih]
      _ = ((u : ℚ) + 1) * harmonic u + ((u : ℚ) + 1) * (((u : ℚ) + 1)⁻¹) := by
          rw [mul_inv_cancel₀ hu1]; ring
      _ = ((u : ℚ) + 1) * (harmonic u + ((u : ℚ) + 1)⁻¹) := by ring

private theorem harmonic_mono {a b : ℕ} (h : a ≤ b) : (harmonic a : ℚ) ≤ harmonic b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [harmonic_succ]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

private theorem sum_harmonic_gt_le {α β : Type*} [LinearOrder β] :
    ∀ (n : ℕ) (U : Finset α) (f : α → β), U.card = n →
      (∑ s ∈ U, (harmonic (U.filter (fun t => f s < f t)).card : ℚ)) ≤
        ∑ m ∈ Finset.range U.card, (harmonic m : ℚ) := by
  let _ : DecidableEq α := Classical.decEq α
  intro n
  induction n with
  | zero =>
    intro U f hcard
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro U f hcard
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s₀, hs₀U, hs₀min⟩ := Finset.exists_min_image U f hne
    have hcard_er : (U.erase s₀).card = k := by
      rw [Finset.card_erase_of_mem hs₀U, hcard]; omega
    have hih := ih (U.erase s₀) f hcard_er
    rw [hcard_er] at hih
    have hs₀_le : (U.filter (fun t => f s₀ < f t)).card ≤ k := by
      have hsub : U.filter (fun t => f s₀ < f t) ⊆ U.erase s₀ := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htU, hlt⟩
        exact Finset.mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ hlt), htU⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq hcard_er)
    have hfilt_eq : ∀ s ∈ U.erase s₀,
        U.filter (fun t => f s < f t) = (U.erase s₀).filter (fun t => f s < f t) := by
      intro s hs
      have hsU : s ∈ U := Finset.mem_of_mem_erase hs
      ext t
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨htU, hlt⟩
        refine ⟨⟨fun h => ?_, htU⟩, hlt⟩
        subst h
        exact not_lt_of_ge (hs₀min s hsU) hlt
      · rintro ⟨⟨_, htU⟩, hlt⟩
        exact ⟨htU, hlt⟩
    rw [← Finset.add_sum_erase U _ hs₀U, hcard, Finset.sum_range_succ, add_comm]
    have hsum_eq : (∑ s ∈ U.erase s₀, (harmonic (U.filter (fun t => f s < f t)).card : ℚ)) =
        ∑ s ∈ U.erase s₀, (harmonic ((U.erase s₀).filter (fun t => f s < f t)).card : ℚ) :=
      Finset.sum_congr rfl fun s hs => by rw [hfilt_eq s hs]
    rw [hsum_eq]
    exact add_le_add hih (harmonic_mono hs₀_le)

private noncomputable def phiHarm (acc : S → ℝ≥0) (cur : S) (rs : List (S → ℝ≥0)) : ℝ≥0∞ :=
  ((1 - acc cur : ℝ≥0) : ℝ≥0∞) +
    2 * ENNReal.ofReal (harmonic (outlastCount acc rs cur)) +
    (2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) + 2) * (remPhases acc rs : ℝ≥0∞)

private theorem expectedAdditiveFrom_le_phiHarm (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (remReqs pastReqs : List (S → ℝ≥0)) (pastAns : List S),
      runPhaseAcc pastReqs (pastAns.getLastD s₀) < 1 →
      expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
        α hα0 hα1 pastReqs remReqs pastAns ≤
      phiHarm (runPhaseAcc pastReqs) (pastAns.getLastD s₀) remReqs := by
  intro remReqs
  induction remReqs with
  | nil =>
    intro pastReqs pastAns _
    rw [expectedAdditiveFrom_nil]
    exact bot_le
  | cons r rs ih =>
    intro pastReqs pastAns hcur_lt
    set acc := runPhaseAcc pastReqs with hacc_def
    set cur := pastAns.getLastD s₀ with hcur_def
    have hih_apply : ∀ s', (phaseStep acc r).1 s' < 1 →
        expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
          α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [s']) ≤
        phiHarm (phaseStep acc r).1 s' rs := by
      intro s' hs'
      have h := ih (pastReqs ++ [r]) (pastAns ++ [s'])
      have hlast : (pastAns ++ [s']).getLastD s₀ = s' := by simp
      rw [runPhaseAcc_append_singleton, ← hacc_def, hlast] at h
      exact h hs'
    rw [expectedAdditiveFrom_cons, tsum_mixPMF_mul]
    simp only [mtsStepCostFn_eq, ← hcur_def]
    set C_H := 2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) + 2
    by_cases hstay : acc cur + r cur < 1
    · have hU : (unsatStates acc r).Nonempty :=
        ⟨cur, mem_unsatStates_iff.mpr hstay⟩
      have hstep_eq : phaseStep acc r = (fun s => acc s + r s, 0) := phaseStep_of_nonempty hU
      have hstay' : runPhaseAcc pastReqs (pastAns.getLastD s₀) + r (pastAns.getLastD s₀) < 1 := by
        rwa [← hacc_def, ← hcur_def]
      have hrand : (unifMTSAlg s₀).randStep pastReqs r pastAns = PMF.pure cur := by
        simpa only [← hcur_def] using unifMTSAlg_step_stay hstay'
      have horc : (oracleLTS s₀).oracleStep pastReqs r rs pastAns = PMF.pure cur := by
        simpa only [← hcur_def] using oracleLTS_step_stay (futReqs := rs) hstay'
      rw [hrand, horc, tsum_pure_mul_mts, mix_same_mts hα0 hα1]
      have hcost : (mtsStepCost cur r cur : ℝ≥0∞) = (r cur : ℝ≥0∞) := by
        rw [mtsStepCost_self]
      rw [hcost]
      have hacc' : (phaseStep acc r).1 cur = acc cur + r cur := by rw [hstep_eq]
      have hih' := hih_apply cur (hacc' ▸ hstay)
      have hrem : remPhases acc (r :: rs) = remPhases (phaseStep acc r).1 rs := by
        rw [remPhases_cons, hstep_eq, zero_add]
      have hharm : ENNReal.ofReal (harmonic (outlastCount (phaseStep acc r).1 rs cur)) ≤
          ENNReal.ofReal (harmonic (outlastCount acc (r :: rs) cur)) := by
        rw [hstep_eq]
        dsimp only
        exact ENNReal.ofReal_le_ofReal (by
          exact_mod_cast harmonic_mono (outlastCount_stay_le acc r rs hstay))
      calc (r cur : ℝ≥0∞) + expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀)
            (oracleLTS s₀) α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [cur])
          ≤ (r cur : ℝ≥0∞) + phiHarm (phaseStep acc r).1 cur rs := add_le_add_right hih' _
        _ = ((r cur : ℝ≥0∞) + ((1 - (acc cur + r cur) : ℝ≥0) : ℝ≥0∞)) +
              2 * ENNReal.ofReal (harmonic (outlastCount (phaseStep acc r).1 rs cur)) +
              C_H * (remPhases (phaseStep acc r).1 rs : ℝ≥0∞) := by
            unfold phiHarm; rw [hacc']; ring
        _ ≤ phiHarm acc cur (r :: rs) := by
            unfold phiHarm
            rw [mts_stay_diff hstay, hrem]
            exact add_le_add_left (add_le_add_right (mul_le_mul_right hharm 2) _) _
    · by_cases hU : (unsatStates acc r).Nonempty
      · have hstep_eq : phaseStep acc r = (fun s => acc s + r s, 0) := phaseStep_of_nonempty hU
        have hrem : remPhases acc (r :: rs) = remPhases (phaseStep acc r).1 rs := by
          rw [remPhases_cons, hstep_eq, zero_add]
        have hu_le : (unsatStates acc r).card ≤ outlastCount acc (r :: rs) cur :=
          card_unsat_le_outlastCount acc r rs hstay
        have hu_pos : 0 < (unsatStates acc r).card := Finset.card_pos.mpr hU
        have hHu_le : ENNReal.ofReal (harmonic (unsatStates acc r).card) ≤
            ENNReal.ofReal (harmonic (outlastCount acc (r :: rs) cur)) :=
          ENNReal.ofReal_le_ofReal (by exact_mod_cast harmonic_mono hu_le)
        have hstay' : ¬ (runPhaseAcc pastReqs (pastAns.getLastD s₀) +
            r (pastAns.getLastD s₀) < 1) := by
          rwa [← hacc_def, ← hcur_def]
        have hrand : (unifMTSAlg s₀).randStep pastReqs r pastAns =
            uniformOfFinset (unsatStates acc r) hU := by
          simpa only [← hacc_def] using unifMTSAlg_step_mid hstay' (by rwa [← hacc_def])
        let sStar := ltsPick acc r rs hU
        have horc : (oracleLTS s₀).oracleStep pastReqs r rs pastAns = PMF.pure sStar := by
          simpa only [← hacc_def, sStar] using
            oracleLTS_step_mid (futReqs := rs) hstay' (by rwa [← hacc_def])
        rw [hrand, horc, tsum_pure_mul_mts]
        have hsStar_mem : sStar ∈ unsatStates acc r := (ltsPick_spec acc r rs hU).1
        have hsStar_lt : (phaseStep acc r).1 sStar < 1 := by
          rw [hstep_eq]; exact (Finset.mem_filter.mp hsStar_mem).2
        have hone_le_Hu : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (harmonic (unsatStates acc r).card) := by
          have h1 : (1 : ℚ) ≤ harmonic (unsatStates acc r).card :=
            one_le_harmonic (Nat.ne_of_gt hu_pos)
          have h1r : (1 : ℝ) ≤ (harmonic (unsatStates acc r).card : ℝ) := by exact_mod_cast h1
          simpa using ENNReal.ofReal_le_ofReal h1r
        have h_orc : (mtsStepCost cur r sStar : ℝ≥0∞) +
            expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
              α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [sStar]) ≤
            2 * ENNReal.ofReal (harmonic (unsatStates acc r).card) +
              C_H * (remPhases acc (r :: rs) : ℝ≥0∞) := by
          have hih' := hih_apply sStar hsStar_lt
          have hzero : outlastCount (phaseStep acc r).1 rs sStar = 0 := by
            rw [hstep_eq]; exact outlastCount_ltsPick acc r rs hU
          calc _ ≤ (mtsStepCost cur r sStar : ℝ≥0∞) + phiHarm (phaseStep acc r).1 sStar rs :=
                add_le_add_right hih' _
            _ = ((mtsStepCost cur r sStar : ℝ≥0∞) + ((1 - (acc sStar + r sStar) : ℝ≥0) : ℝ≥0∞)) +
                  C_H * (remPhases acc (r :: rs) : ℝ≥0∞) := by
                unfold phiHarm
                rw [hzero, hrem, hstep_eq]
                simp only [C_H, harmonic_zero, Rat.cast_zero, ENNReal.ofReal_zero, mul_zero,
                  add_zero, add_assoc]
            _ ≤ 2 * 1 + C_H * (remPhases acc (r :: rs) : ℝ≥0∞) := by
                rw [mul_one]; exact add_le_add_left (mts_mid_step_le_two hsStar_mem) _
            _ ≤ 2 * ENNReal.ofReal (harmonic (unsatStates acc r).card) +
                  C_H * (remPhases acc (r :: rs) : ℝ≥0∞) :=
                add_le_add_left (mul_le_mul_right hone_le_Hu 2) _
        have h_rand : (∑' s', uniformOfFinset (unsatStates acc r) hU s' *
            ((mtsStepCost cur r s' : ℝ≥0∞) +
              expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
                α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [s']))) ≤
            2 * ENNReal.ofReal (harmonic (unsatStates acc r).card) +
              C_H * (remPhases acc (r :: rs) : ℝ≥0∞) := by
          set U := unsatStates acc r
          set tail := C_H * (remPhases acc (r :: rs) : ℝ≥0∞)
          have htsum_eq : (∑' s', uniformOfFinset U hU s' *
              ((mtsStepCost cur r s' : ℝ≥0∞) +
                expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
                  α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [s']))) ≤
              ∑ s' ∈ U, (U.card : ℝ≥0∞)⁻¹ *
                (2 + 2 * ENNReal.ofReal (harmonic (outlastCount (fun t => acc t + r t) rs s')) +
                  tail) := by
            rw [tsum_eq_sum (s := U) (fun x hx => by simp [uniformOfFinset_apply, hx])]
            refine Finset.sum_le_sum fun s' hs' => ?_
            simp only [uniformOfFinset_apply, hs', ↓reduceIte]
            refine mul_le_mul_right ?_ _
            have hs'_lt : (phaseStep acc r).1 s' < 1 := by
              rw [hstep_eq]; exact (Finset.mem_filter.mp hs').2
            have hih' := hih_apply s' hs'_lt
            calc _ ≤ (mtsStepCost cur r s' : ℝ≥0∞) + phiHarm (phaseStep acc r).1 s' rs :=
                  add_le_add_right hih' _
              _ = ((mtsStepCost cur r s' : ℝ≥0∞) + ((1 - (acc s' + r s') : ℝ≥0) : ℝ≥0∞)) +
                    2 * ENNReal.ofReal (harmonic (outlastCount (fun t => acc t + r t) rs s')) +
                    tail := by
                  unfold phiHarm
                  simp only [tail, C_H, hrem, hstep_eq]
                  ring
              _ ≤ 2 + 2 * ENNReal.ofReal (harmonic (outlastCount (fun t => acc t + r t) rs s')) +
                    tail := add_le_add_left (add_le_add_left (mts_mid_step_le_two hs') _) _
          have hsum_out :
              (∑ s' ∈ U, (2 + 2 * ENNReal.ofReal
                (harmonic (outlastCount (fun t => acc t + r t) rs s')))) ≤
              (U.card : ℝ≥0∞) * (2 * ENNReal.ofReal (harmonic U.card)) := by
            have hfilt_eq : ∀ s' ∈ U,
                outlastCount (fun t => acc t + r t) rs s' =
                  (U.filter (fun t =>
                    satTime (acc s' + r s') rs s' < satTime (acc t + r t) rs t)).card := by
              intro s' _
              exact outlastCount_add_eq_card_filter acc r rs s'
            have hq_sum := sum_harmonic_gt_le U.card U (fun s => satTime (acc s + r s) rs s) rfl
            have hq_id := sum_range_harmonic U.card
            have hq_tot :
                (∑ s' ∈ U, ((2 : ℚ) + 2 * harmonic (outlastCount (fun t => acc t + r t) rs s'))) ≤
                  (U.card : ℚ) * (2 * harmonic U.card) := by
              have h1 : (∑ s' ∈ U, (harmonic (outlastCount (fun t => acc t + r t) rs s') : ℚ)) ≤
                  ∑ m ∈ Finset.range U.card, (harmonic m : ℚ) := by
                have heq : (∑ s' ∈ U,
                    (harmonic (outlastCount (fun t => acc t + r t) rs s') : ℚ)) =
                    ∑ s' ∈ U, (harmonic (U.filter (fun t =>
                      satTime (acc s' + r s') rs s' < satTime (acc t + r t) rs t)).card : ℚ) :=
                  Finset.sum_congr rfl fun s' hs' => by rw [hfilt_eq s' hs']
                rw [heq]; exact hq_sum
              calc (∑ s' ∈ U,
                    ((2 : ℚ) + 2 * harmonic (outlastCount (fun t => acc t + r t) rs s')))
                  = 2 * ((∑ s' ∈ U, (harmonic (outlastCount (fun t => acc t + r t) rs s') : ℚ)) +
                      (U.card : ℚ)) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
                    ring
                _ ≤ 2 * ((∑ m ∈ Finset.range U.card, (harmonic m : ℚ)) + (U.card : ℚ)) :=
                    mul_le_mul_of_nonneg_left (add_le_add_left h1 _) (by norm_num)
                _ = 2 * ((U.card : ℚ) * harmonic U.card) := by rw [hq_id]
                _ = (U.card : ℚ) * (2 * harmonic U.card) := by ring
            have h_lhs_eq :
                (∑ s' ∈ U, ((2 : ℝ≥0∞) + 2 * ENNReal.ofReal
                  (harmonic (outlastCount (fun t => acc t + r t) rs s')))) =
                ENNReal.ofReal ((∑ s' ∈ U,
                  ((2 : ℚ) + 2 * harmonic (outlastCount (fun t => acc t + r t) rs s')) : ℚ) :
                  ℝ) := by
              rw [Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
              · refine Finset.sum_congr rfl fun s' _ => ?_
                have hnn :
                    (0 : ℝ) ≤ (harmonic (outlastCount (fun t => acc t + r t) rs s') : ℝ) := by
                  exact_mod_cast harmonic_nonneg _
                rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
                  ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) hnn),
                  ENNReal.ofReal_mul (by norm_num)]
                norm_num
              · intro s' _
                have hnn : (0 : ℚ) ≤ harmonic (outlastCount (fun t => acc t + r t) rs s') :=
                  harmonic_nonneg _
                exact_mod_cast (by linarith : (0 : ℚ) ≤ 2 + 2 * harmonic _)
            have h_rhs_eq :
                (U.card : ℝ≥0∞) * (2 * ENNReal.ofReal (harmonic U.card)) =
                ENNReal.ofReal (((U.card : ℚ) * (2 * harmonic U.card) : ℚ) : ℝ) := by
              have hnn : (0 : ℝ) ≤ (harmonic U.card : ℝ) := by exact_mod_cast harmonic_nonneg _
              rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat,
                ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_natCast]
              norm_num
            rw [h_lhs_eq, h_rhs_eq]
            exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hq_tot)
          have hU_ne0 : (U.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu_pos)
          have hU_top : (U.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          calc _ ≤ ∑ s' ∈ U, (U.card : ℝ≥0∞)⁻¹ *
                ((2 + 2 * ENNReal.ofReal (harmonic (outlastCount (fun t => acc t + r t) rs s'))) +
                  tail) := htsum_eq
            _ = (U.card : ℝ≥0∞)⁻¹ *
                  ((∑ s' ∈ U, (2 + 2 * ENNReal.ofReal
                    (harmonic (outlastCount (fun t => acc t + r t) rs s')))) +
                  (U.card : ℝ≥0∞) * tail) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            _ ≤ (U.card : ℝ≥0∞)⁻¹ *
                  ((U.card : ℝ≥0∞) * (2 * ENNReal.ofReal (harmonic U.card)) +
                  (U.card : ℝ≥0∞) * tail) :=
                mul_le_mul_right (add_le_add_left hsum_out _) _
            _ = (U.card : ℝ≥0∞)⁻¹ * (U.card : ℝ≥0∞) *
                  (2 * ENNReal.ofReal (harmonic U.card) + tail) := by ring
            _ = 2 * ENNReal.ofReal (harmonic U.card) + tail := by
                rw [ENNReal.inv_mul_cancel hU_ne0 hU_top, one_mul]
        calc ENNReal.ofReal α * _ + ENNReal.ofReal (1 - α) * _
            ≤ ENNReal.ofReal α * (2 * ENNReal.ofReal (harmonic (unsatStates acc r).card) +
                  C_H * (remPhases acc (r :: rs) : ℝ≥0∞)) +
              ENNReal.ofReal (1 - α) * (2 * ENNReal.ofReal (harmonic (unsatStates acc r).card) +
                  C_H * (remPhases acc (r :: rs) : ℝ≥0∞)) :=
              add_le_add (mul_le_mul_right h_orc _) (mul_le_mul_right h_rand _)
          _ = 2 * ENNReal.ofReal (harmonic (unsatStates acc r).card) +
                C_H * (remPhases acc (r :: rs) : ℝ≥0∞) := mix_same_mts hα0 hα1 _
          _ ≤ 2 * ENNReal.ofReal (harmonic (outlastCount acc (r :: rs) cur)) +
                C_H * (remPhases acc (r :: rs) : ℝ≥0∞) :=
              add_le_add_left (mul_le_mul_right hHu_le 2) _
          _ ≤ phiHarm acc cur (r :: rs) := by
              unfold phiHarm
              exact add_le_add_left (le_add_left le_rfl) _
      · have hfull : ∀ t, 1 ≤ acc t + r t := by
          intro t
          by_contra hlt
          exact hU ⟨t, mem_unsatStates_iff.mpr (lt_of_not_ge hlt)⟩
        have hstay' : ¬ (runPhaseAcc pastReqs (pastAns.getLastD s₀) +
            r (pastAns.getLastD s₀) < 1) := by
          rwa [← hacc_def, ← hcur_def]
        have hrand : (unifMTSAlg s₀).randStep pastReqs r pastAns = PMF.pure (minCostState r) :=
          unifMTSAlg_step_end hstay' (by rwa [← hacc_def])
        have horc : (oracleLTS s₀).oracleStep pastReqs r rs pastAns =
            PMF.pure (minCostState r) :=
          oracleLTS_step_end hstay' (by rwa [← hacc_def])
        rw [hrand, horc, tsum_pure_mul_mts, mix_same_mts hα0 hα1]
        set δStar := Finset.univ.sup' Finset.univ_nonempty (satFrac acc r)
        set m : ℝ≥0 := minTaskCost r
        set q : ℕ := Nat.floor ((1 - δStar) * m)
        have hsmin_lt : (phaseStep acc r).1 (minCostState r) < 1 := by
          rw [phaseStep_of_not_nonempty hU]
          dsimp only
          rw [(minCostState_spec r).1]
          exact rem'_mul_minTaskCost_lt_one
        have hih' := hih_apply (minCostState r) hsmin_lt
        have hrem_eq : remPhases acc (r :: rs) = 1 + q + remPhases (phaseStep acc r).1 rs := by
          rw [remPhases_cons, phaseStep_of_not_nonempty hU]
        have hstep_stay := mts_end_step_le cur hU
        have hH_next : ENNReal.ofReal (harmonic (outlastCount (phaseStep acc r).1 rs
            (minCostState r))) ≤ ENNReal.ofReal (harmonic (Fintype.card S - 1)) :=
          ENNReal.ofReal_le_ofReal (by exact_mod_cast harmonic_mono (outlastCount_lt_card _ _ _))
        have h1leC : (1 : ℝ≥0∞) ≤ C_H := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans (le_add_left le_rfl)
        have hqle : (q : ℝ≥0∞) ≤ C_H * (q : ℝ≥0∞) := by
          simpa [one_mul] using mul_le_mul_left h1leC (q : ℝ≥0∞)
        have hδ_bound : ((δStar * m : ℝ≥0) : ℝ≥0∞) ≤
            ((1 - acc cur : ℝ≥0) : ℝ≥0∞) +
              2 * ENNReal.ofReal (harmonic (outlastCount acc (r :: rs) cur)) := by
          by_cases hzero : outlastCount acc (r :: rs) cur = 0
          · have h1 : ((δStar * m : ℝ≥0) : ℝ≥0∞) ≤ ((1 - acc cur : ℝ≥0) : ℝ≥0∞) := by
              exact_mod_cast deltaStar_mul_minTaskCost_le_of_outlastCount_zero hcur_lt hfull hzero
            exact h1.trans (le_add_right le_rfl)
          · have hle1 : ((δStar * m : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
              exact_mod_cast deltaStar_mul_minTaskCost_le_one hfull
            have h1_le_H : (1 : ℝ≥0∞) ≤
                2 * ENNReal.ofReal (harmonic (outlastCount acc (r :: rs) cur)) := by
              have h1q : (1 : ℚ) ≤ harmonic (outlastCount acc (r :: rs) cur) :=
                one_le_harmonic hzero
              have h1r : (1 : ℝ) ≤ (harmonic (outlastCount acc (r :: rs) cur) : ℝ) := by
                exact_mod_cast h1q
              have h1e : (1 : ℝ≥0∞) ≤
                  ENNReal.ofReal (harmonic (outlastCount acc (r :: rs) cur)) := by
                simpa using ENNReal.ofReal_le_ofReal h1r
              calc (1 : ℝ≥0∞) ≤ 2 * 1 := by norm_num
                _ ≤ 2 * ENNReal.ofReal (harmonic (outlastCount acc (r :: rs) cur)) :=
                  mul_le_mul_right h1e 2
            exact (hle1.trans h1_le_H).trans (le_add_left le_rfl)
        calc (mtsStepCost cur r (minCostState r) : ℝ≥0∞) +
              expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀)
                α hα0 hα1 (pastReqs ++ [r]) rs (pastAns ++ [minCostState r])
            ≤ (mtsStepCost cur r (minCostState r) : ℝ≥0∞) +
                phiHarm (phaseStep acc r).1 (minCostState r) rs := add_le_add_right hih' _
          _ = ((mtsStepCost cur r (minCostState r) : ℝ≥0∞) +
                ((1 - (phaseStep acc r).1 (minCostState r) : ℝ≥0) : ℝ≥0∞)) +
              2 * ENNReal.ofReal (harmonic (outlastCount (phaseStep acc r).1 rs (minCostState r))) +
              C_H * (remPhases (phaseStep acc r).1 rs : ℝ≥0∞) := by unfold phiHarm; ring
          _ ≤ (2 + (δStar * m : ℝ≥0) + (q : ℝ≥0∞)) +
              2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) +
              C_H * (remPhases (phaseStep acc r).1 rs : ℝ≥0∞) :=
              add_le_add_left (add_le_add hstep_stay (mul_le_mul_right hH_next 2)) _
          _ = (δStar * m : ℝ≥0) + C_H + (q : ℝ≥0∞) +
              C_H * (remPhases (phaseStep acc r).1 rs : ℝ≥0∞) := by simp only [C_H]; ring
          _ ≤ (δStar * m : ℝ≥0) + C_H + C_H * (q : ℝ≥0∞) +
              C_H * (remPhases (phaseStep acc r).1 rs : ℝ≥0∞) :=
              add_le_add_left (add_le_add_right hqle _) _
          _ = (δStar * m : ℝ≥0) + C_H * (remPhases acc (r :: rs) : ℝ≥0∞) := by
              rw [hrem_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
          _ ≤ phiHarm acc cur (r :: rs) := by
              unfold phiHarm
              exact add_le_add_left hδ_bound _

/-- **`2 * H_{n-1} + 2` upper bound**: for any `0 ≤ α ≤ 1`, `UnifMTS` with `O_{LTS}` incurs
expected cost at most `(2 * H_{n-1} + 2) * OPT(σ) + (1 + 2 * H_{n-1})`. -/
theorem unifMTS_expectedCost_le_harmonic (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σ : List (S → ℝ≥0)) :
    expectedCost (unifMTSGame S s₀) (unifMTSAlg s₀) (oracleLTS s₀) α hα0 hα1 σ ≤
      (2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) + 2) * (unifMTSGame S s₀).optCost σ +
        (1 + 2 * ENNReal.ofReal (harmonic (Fintype.card S - 1))) := by
  rw [unifMTSGame_expectedCost_eq]
  have h := expectedAdditiveFrom_le_phiHarm s₀ hα0 hα1 σ [] []
    (by rw [runPhaseAcc_nil]; norm_num)
  simp only [List.getLastD_nil, runPhaseAcc_nil] at h
  have hH : ENNReal.ofReal (harmonic (outlastCount (fun _ => (0 : ℝ≥0)) σ s₀)) ≤
      ENNReal.ofReal (harmonic (Fintype.card S - 1)) :=
    ENNReal.ofReal_le_ofReal (by exact_mod_cast harmonic_mono (outlastCount_lt_card _ _ _))
  calc expectedAdditiveFrom (mtsStepCostFn s₀) (unifMTSAlg s₀) (oracleLTS s₀) α hα0 hα1 [] σ []
      ≤ phiHarm (fun _ => 0) s₀ σ := h
    _ = 1 + 2 * ENNReal.ofReal (harmonic (outlastCount (fun _ => (0 : ℝ≥0)) σ s₀)) +
          (2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) + 2) *
            (remPhases (fun _ => 0) σ : ℝ≥0∞) := by unfold phiHarm; simp
    _ ≤ 1 + 2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) +
          (2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) + 2) *
            (unifMTSGame S s₀).optCost σ :=
        add_le_add (add_le_add_right (mul_le_mul_right hH 2) 1)
          (mul_le_mul_right (remPhases_le_optCost s₀ σ) _)
    _ = (2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) + 2) *
          (unifMTSGame S s₀).optCost σ +
          (1 + 2 * ENNReal.ofReal (harmonic (Fintype.card S - 1))) := add_comm _ _

end HarmonicBound

/-! ### Repaired Main Uniform MTS Theorems (`thm:unifmts` & `intro-theorem:unif-mts`) -/

section MainUniformMTS

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

/-- **Repaired Theorem `thm:unifmts` (`main.tex:717-720`)**:
For any finite nonempty state space `S` (`n = Fintype.card S`) and any infusion parameter
`0 ≤ α ≤ 1`, `UnifMTS` with `O_{LTS}` has competitive ratio at most
`min (2 * H_{n - 1} + 2) (2 / α + 2)` against an oblivious adversary.
(The literal `2 * H_n` branch in `main.tex:718` is false for `UnifMTS` as defined at
`main.tex:713`; see `unifMTS_not_two_mul_harmonic_competitive`.) -/
theorem unifMTS_competitive_repaired (s₀ : S) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsCompetitive (unifMTSGame S s₀) (unifMTSAlg s₀) (oracleLTS s₀) α hα0 hα1
      (min (2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) + 2)
        (2 / ENNReal.ofReal α + 2)) := by
  set cH := 2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) + 2
  set cA := 2 / ENNReal.ofReal α + 2
  have hbH : 1 + 2 * ENNReal.ofReal (harmonic (Fintype.card S - 1)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩
  rcases eq_or_lt_of_le hα0 with rfl | hαpos
  · have hdiv : (2 : ℝ≥0∞) / ENNReal.ofReal 0 = ⊤ := by
      rw [ENNReal.ofReal_zero]; exact ENNReal.div_zero (by norm_num)
    have hmin : min cH cA = cH := by simp only [cA, hdiv, top_add, min_eq_left le_top]
    rw [hmin]
    exact ⟨_, hbH, fun σ => unifMTS_expectedCost_le_harmonic s₀ hα0 hα1 σ⟩
  · rcases le_total cH cA with hle | hle
    · rw [min_eq_left hle]
      exact ⟨_, hbH, fun σ => unifMTS_expectedCost_le_harmonic s₀ hα0 hα1 σ⟩
    · rw [min_eq_right hle]
      have ha0 : ENNReal.ofReal α ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hαpos]
      refine ⟨1 + 2 / ENNReal.ofReal α, ?_,
        fun σ => unifMTS_expectedCost_le_inv_alpha s₀ hαpos hα1 σ⟩
      exact ENNReal.add_ne_top.mpr ⟨by norm_num, ENNReal.div_ne_top (by norm_num) ha0⟩

/-- **Repaired Theorem `intro-theorem:unif-mts` (`main.tex:274-279`)**:
On `n`-state uniform MTS instances (`n > 0`), `UnifMTS` with `O_{LTS}` is
`min (2 * H_{n - 1} + 2) (2 / α + 2)`-competitive. -/
theorem intro_unifMTS_competitive_repaired (n : ℕ) (s₀ : Fin n)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let _ : Nonempty (Fin n) := ⟨s₀⟩
    IsCompetitive (unifMTSGame (Fin n) s₀) (unifMTSAlg s₀) (oracleLTS s₀) α hα0 hα1
      (min (2 * ENNReal.ofReal (harmonic (n - 1)) + 2) (2 / ENNReal.ofReal α + 2)) := by
  let _ : Nonempty (Fin n) := ⟨s₀⟩
  simpa only [Fintype.card_fin] using unifMTS_competitive_repaired (S := Fin n) s₀ hα0 hα1

end MainUniformMTS

/-! ### Counterexample to literal `2 H_n` branch of `thm:unifmts` (`main.tex:717-720`) -/

section Counterexample

private noncomputable def ceTask1 : Fin 2 → ℝ≥0 := fun i => if i = 0 then (9 / 10 : ℝ≥0) else 0
private noncomputable def ceTask2 : Fin 2 → ℝ≥0 := fun i =>
  if i = 0 then (1 / 10 : ℝ≥0) else (9 / 10 : ℝ≥0)
private noncomputable def ceTask3 : Fin 2 → ℝ≥0 := fun i =>
  if i = 0 then (1 / 100 : ℝ≥0) else (1 / 10 : ℝ≥0)

private noncomputable def ceBlock : List (Fin 2 → ℝ≥0) := [ceTask1, ceTask2, ceTask3]

private noncomputable def ceSeq : ℕ → List (Fin 2 → ℝ≥0)
  | 0 => []
  | m + 1 => ceBlock ++ ceSeq m

private theorem ce_phaseStep1 :
    phaseStep (fun _ : Fin 2 => (0 : ℝ≥0)) ceTask1 = (ceTask1, 0) := by
  have hU : (unsatStates (fun _ : Fin 2 => (0 : ℝ≥0)) ceTask1).Nonempty := by
    refine ⟨0, mem_unsatStates_iff.mpr ?_⟩
    norm_num [ceTask1]
  rw [phaseStep_of_nonempty hU]
  simp only [zero_add]

private theorem ce_unsat2 : unsatStates ceTask1 ceTask2 = {1} := by
  ext i
  rw [mem_unsatStates_iff, Finset.mem_singleton]
  fin_cases i
  · simp [ceTask1, ceTask2]; norm_num
  · simp [ceTask1, ceTask2]; norm_num

private theorem ce_phaseStep2 :
    phaseStep ceTask1 ceTask2 = (fun i => if i = 0 then (1 : ℝ≥0) else (9 / 10 : ℝ≥0), 0) := by
  have hU : (unsatStates ceTask1 ceTask2).Nonempty := by rw [ce_unsat2]; simp
  rw [phaseStep_of_nonempty hU]
  congr 1
  ext i
  fin_cases i
  · simp [ceTask1, ceTask2]; norm_num
  · simp [ceTask1, ceTask2]

private theorem ce_phaseStep3 :
    phaseStep (fun i : Fin 2 => if i = 0 then (1 : ℝ≥0) else (9 / 10 : ℝ≥0)) ceTask3 =
      (fun _ => 0, 1) := by
  set acc2 : Fin 2 → ℝ≥0 := fun i => if i = 0 then 1 else 9 / 10
  have hU : ¬ (unsatStates acc2 ceTask3).Nonempty := by
    rintro ⟨i, hi⟩
    have hlt := mem_unsatStates_iff.mp hi
    fin_cases i
    · dsimp only [acc2, ceTask3] at hlt; norm_num at hlt
    · dsimp only [acc2, ceTask3] at hlt; norm_num at hlt
  have h9 : ¬ (1 : ℝ≥0) ≤ 9 / 10 := by norm_num
  have hδ1 : satFrac acc2 ceTask3 1 = 1 := by
    rw [satFrac_of_not_ge_one (by simpa [acc2] using h9)]
    simp only [acc2, ceTask3, Fin.isValue, one_ne_zero, ↓reduceIte]
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub (le_of_not_ge h9)]
    norm_num
  have hδ : Finset.univ.sup' Finset.univ_nonempty (satFrac acc2 ceTask3) = 1 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      fin_cases i
      · rw [satFrac_of_ge_one (by simp [acc2])]; exact bot_le
      · exact hδ1.le
    · rw [← hδ1]
      exact Finset.le_sup' (satFrac acc2 ceTask3) (Finset.mem_univ 1)
  rw [phaseStep_of_not_nonempty hU]
  simp only [hδ, tsub_self, zero_mul, Nat.floor_zero, add_zero]
  congr 1
  ext i
  split_ifs <;> simp

private theorem ce_minCostState3 : minCostState ceTask3 = (0 : Fin 2) := by
  have hle := (minCostState_spec ceTask3).2 0
  generalize h : minCostState ceTask3 = s at hle
  fin_cases s
  · rfl
  · dsimp only [ceTask3] at hle
    have hleR : ((1 / 10 : ℝ≥0) : ℝ) ≤ ((1 / 100 : ℝ≥0) : ℝ) := by
      exact_mod_cast (by simpa using hle : (1 / 10 : ℝ≥0) ≤ 1 / 100)
    exfalso
    norm_num at hleR

private theorem ce_expectedAdditive_eq (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (m : ℕ) (pastReqs : List (Fin 2 → ℝ≥0)) (pastAns : List (Fin 2)),
      runPhaseAcc pastReqs = (fun _ => 0) →
      pastAns.getLastD 0 = 0 →
      expectedAdditiveFrom (mtsStepCostFn (0 : Fin 2)) (unifMTSAlg 0) (oracleLTS 0)
        α hα0 hα1 pastReqs (ceSeq m) pastAns =
      (m : ℝ≥0∞) * (((381 / 100 : ℝ≥0) : ℝ≥0∞)) := by
  intro m
  induction m with
  | zero =>
    intro pastReqs pastAns _ _
    simp [ceSeq, expectedAdditiveFrom_nil]
  | succ m ih =>
    intro pastReqs pastAns hacc0 hlast0
    simp only [ceSeq, ceBlock, List.cons_append, List.nil_append]
    have h1lt : runPhaseAcc pastReqs 0 + ceTask1 0 < 1 := by
      rw [hacc0]; norm_num [ceTask1]
    have h1lt' : runPhaseAcc pastReqs (pastAns.getLastD 0) +
        ceTask1 (pastAns.getLastD 0) < 1 := by
      rwa [hlast0]
    have hrand1 : (unifMTSAlg (0 : Fin 2)).randStep pastReqs ceTask1 pastAns = PMF.pure 0 := by
      simpa only [hlast0] using unifMTSAlg_step_stay h1lt'
    have horc1 : (oracleLTS (0 : Fin 2)).oracleStep pastReqs ceTask1
        (ceTask2 :: ceTask3 :: ceSeq m) pastAns = PMF.pure 0 := by
      simpa only [hlast0] using oracleLTS_step_stay (futReqs := ceTask2 :: ceTask3 :: ceSeq m) h1lt'
    rw [expectedAdditiveFrom_cons, tsum_mixPMF_mul, hrand1, horc1, tsum_pure_mul_mts,
      mix_same_mts hα0 hα1]
    have hacc1 : runPhaseAcc (pastReqs ++ [ceTask1]) = ceTask1 := by
      rw [runPhaseAcc_append_singleton, hacc0, ce_phaseStep1]
    have hlast1 : (pastAns ++ [(0 : Fin 2)]).getLastD 0 = 0 := by simp
    have h2not : ¬ (runPhaseAcc (pastReqs ++ [ceTask1]) 0 + ceTask2 0 < 1) := by
      rw [hacc1]; norm_num [ceTask1, ceTask2]
    have h2not' : ¬ (runPhaseAcc (pastReqs ++ [ceTask1]) ((pastAns ++ [0]).getLastD 0) +
        ceTask2 ((pastAns ++ [0]).getLastD 0) < 1) := by
      rwa [hlast1]
    have hU2_eq : unsatStates (runPhaseAcc (pastReqs ++ [ceTask1])) ceTask2 = {1} := by
      rw [hacc1, ce_unsat2]
    have hU2 : (unsatStates (runPhaseAcc (pastReqs ++ [ceTask1])) ceTask2).Nonempty := by
      rw [hU2_eq]; simp
    have hrand2 : (unifMTSAlg (0 : Fin 2)).randStep (pastReqs ++ [ceTask1]) ceTask2
        (pastAns ++ [0]) = PMF.pure 1 := by
      rw [unifMTSAlg_step_mid h2not' hU2]
      ext x
      by_cases hx : x = 1 <;> simp [hU2_eq, uniformOfFinset_apply, PMF.pure_apply, hx]
    have hlts2 : ltsPick (runPhaseAcc (pastReqs ++ [ceTask1])) ceTask2 (ceTask3 :: ceSeq m) hU2 =
        1 := by
      have hm := (ltsPick_spec (runPhaseAcc (pastReqs ++ [ceTask1])) ceTask2
        (ceTask3 :: ceSeq m) hU2).1
      rw [hU2_eq, Finset.mem_singleton] at hm
      exact hm
    have horc2 : (oracleLTS (0 : Fin 2)).oracleStep (pastReqs ++ [ceTask1]) ceTask2
        (ceTask3 :: ceSeq m) (pastAns ++ [0]) = PMF.pure 1 := by
      rw [oracleLTS_step_mid h2not' hU2, hlts2]
    rw [expectedAdditiveFrom_cons, tsum_mixPMF_mul, hrand2, horc2, tsum_pure_mul_mts,
      mix_same_mts hα0 hα1]
    have hacc2 : runPhaseAcc (pastReqs ++ [ceTask1] ++ [ceTask2]) =
        (fun i : Fin 2 => if i = 0 then (1 : ℝ≥0) else (9 / 10 : ℝ≥0)) := by
      rw [runPhaseAcc_append_singleton, hacc1, ce_phaseStep2]
    have hlast2 : (pastAns ++ [0] ++ [(1 : Fin 2)]).getLastD 0 = 1 := by simp
    have h3not : ¬ (runPhaseAcc (pastReqs ++ [ceTask1] ++ [ceTask2]) 1 + ceTask3 1 < 1) := by
      rw [hacc2]; norm_num [ceTask3]
    have h3not' : ¬ (runPhaseAcc (pastReqs ++ [ceTask1] ++ [ceTask2])
        ((pastAns ++ [0] ++ [1]).getLastD 0) +
        ceTask3 ((pastAns ++ [0] ++ [1]).getLastD 0) < 1) := by
      rwa [hlast2]
    have hU3 : ¬ (unsatStates (runPhaseAcc (pastReqs ++ [ceTask1] ++ [ceTask2]))
        ceTask3).Nonempty := by
      rw [hacc2]
      rintro ⟨i, hi⟩
      have hlt := mem_unsatStates_iff.mp hi
      fin_cases i
      · dsimp only [ceTask3] at hlt; norm_num at hlt
      · dsimp only [ceTask3] at hlt; norm_num at hlt
    have hrand3 : (unifMTSAlg (0 : Fin 2)).randStep (pastReqs ++ [ceTask1] ++ [ceTask2]) ceTask3
        (pastAns ++ [0] ++ [1]) = PMF.pure 0 := by
      rw [unifMTSAlg_step_end h3not' hU3, ce_minCostState3]
    have horc3 : (oracleLTS (0 : Fin 2)).oracleStep (pastReqs ++ [ceTask1] ++ [ceTask2]) ceTask3
        (ceSeq m) (pastAns ++ [0] ++ [1]) = PMF.pure 0 := by
      rw [oracleLTS_step_end h3not' hU3, ce_minCostState3]
    rw [expectedAdditiveFrom_cons, tsum_mixPMF_mul, hrand3, horc3, tsum_pure_mul_mts,
      mix_same_mts hα0 hα1]
    have hacc3 : runPhaseAcc (pastReqs ++ [ceTask1] ++ [ceTask2] ++ [ceTask3]) = fun _ => 0 := by
      rw [runPhaseAcc_append_singleton, hacc2, ce_phaseStep3]
    have hih := ih (pastReqs ++ [ceTask1] ++ [ceTask2] ++ [ceTask3])
      (pastAns ++ [0] ++ [1] ++ [0]) hacc3 (by simp)
    rw [hih]
    have hc1 : mtsStepCostFn (0 : Fin 2) pastReqs ceTask1 pastAns 0 = ((9 / 10 : ℝ≥0) : ℝ≥0∞) := by
      rw [mtsStepCostFn_eq, hlast0, mtsStepCost_self]
      simp [ceTask1]
    have hc2 : mtsStepCostFn (0 : Fin 2) (pastReqs ++ [ceTask1]) ceTask2 (pastAns ++ [0]) 1 =
        ((19 / 10 : ℝ≥0) : ℝ≥0∞) := by
      rw [mtsStepCostFn_eq, hlast1, mtsStepCost_eq, unifDist_of_ne (by decide)]
      simp only [ceTask2]
      norm_cast
      norm_num
    have hc3 : mtsStepCostFn (0 : Fin 2) (pastReqs ++ [ceTask1] ++ [ceTask2]) ceTask3
        (pastAns ++ [0] ++ [1]) 0 = ((101 / 100 : ℝ≥0) : ℝ≥0∞) := by
      rw [mtsStepCostFn_eq, hlast2, mtsStepCost_eq, unifDist_of_ne (by decide)]
      simp only [ceTask3]
      norm_cast
      norm_num
    rw [hc1, hc2, hc3, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have h3 : ((9 / 10 : ℝ≥0) : ℝ≥0∞) + ((19 / 10 : ℝ≥0) : ℝ≥0∞) +
        ((101 / 100 : ℝ≥0) : ℝ≥0∞) = ((381 / 100 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_add, ← ENNReal.coe_add]
      congr 1
      norm_num
    rw [← add_assoc, ← add_assoc, h3, add_comm]

private theorem ce_optCost_le (m : ℕ) :
    (unifMTSGame (Fin 2) 0).optCost (ceSeq m) ≤ (m : ℝ≥0∞) * ((101 / 100 : ℝ≥0) : ℝ≥0∞) := by
  have hsched : ∀ k, mtsScheduleCost (0 : Fin 2) (ceSeq k) (List.replicate (3 * k) 0) =
      (k : ℝ≥0) * (101 / 100 : ℝ≥0) := by
    intro k
    induction k with
    | zero => rw [ceSeq, mtsScheduleCost_nil]; simp
    | succ k ih =>
      have hrep : List.replicate (3 * (k + 1)) (0 : Fin 2) =
          0 :: 0 :: 0 :: List.replicate (3 * k) 0 := by
        have : 3 * (k + 1) = (3 * k) + 3 := by omega
        rw [this]
        rfl
      rw [ceSeq, ceBlock, hrep]
      simp only [List.cons_append, List.nil_append, mtsScheduleCost_cons, mtsStepCost_self,
        ih, ceTask1, ceTask2, ceTask3, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
  have hlen : (List.replicate (3 * m) (0 : Fin 2)).length = (ceSeq m).length := by
    rw [List.length_replicate]
    induction m with
    | zero => simp [ceSeq]
    | succ k ih => simp only [ceSeq, ceBlock, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢; omega
  calc (unifMTSGame (Fin 2) 0).optCost (ceSeq m)
      ≤ (mtsScheduleCost (0 : Fin 2) (ceSeq m) (List.replicate (3 * m) 0) : ℝ≥0∞) :=
        unifMTSGame_optCost_le hlen
    _ = (m : ℝ≥0∞) * ((101 / 100 : ℝ≥0) : ℝ≥0∞) := by
        rw [hsched m, ENNReal.coe_mul, ENNReal.coe_natCast]

/-- **Counterexample to the literal `2 H_n` branch of `thm:unifmts` (`main.tex:717-720`)**:
For every infusion parameter `0 ≤ α ≤ 1`, `UnifMTS` with `O_{LTS}` on `Fin 2` (`2 * H_2 = 3`) is
NOT `min (2 * H_2) (2 / α + 2)`-competitive: repeating the 3-task block
`[(9/10, 0), (1/10, 9/10), (1/100, 1/10)]` forces deterministic cost `(381/100) * m` against
`OPT ≤ (101/100) * m` (`381/100 > 3 * 101/100 = 303/100`). -/
theorem unifMTS_not_two_mul_harmonic_competitive {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ¬ IsCompetitive (unifMTSGame (Fin 2) 0) (unifMTSAlg 0) (oracleLTS 0) α hα0 hα1
      (min (2 * ENNReal.ofReal (harmonic 2)) (2 / ENNReal.ofReal α + 2)) := by
  rintro ⟨b, hb_top, hb⟩
  have h2H2 : 2 * ENNReal.ofReal (harmonic 2) = 3 := by
    have hh2 : (harmonic 2 : ℚ) = 3 / 2 := by simp [harmonic]; norm_num
    have hh2r : ((harmonic 2 : ℚ) : ℝ) = 3 / 2 := by rw [hh2]; norm_num
    rw [hh2r, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hmin_le : min (2 * ENNReal.ofReal (harmonic 2)) (2 / ENNReal.ofReal α + 2) ≤ 3 :=
    (min_le_left _ _).trans (le_of_eq h2H2)
  set m : ℕ := Nat.floor (b.toReal * 2) + 2
  have hspec := hb (ceSeq m)
  rw [unifMTSGame_expectedCost_eq, ce_expectedAdditive_eq α hα0 hα1 m [] [] rfl rfl] at hspec
  have hupper : min (2 * ENNReal.ofReal (harmonic 2)) (2 / ENNReal.ofReal α + 2) *
      (unifMTSGame (Fin 2) 0).optCost (ceSeq m) + b ≤
      (m : ℝ≥0∞) * ((303 / 100 : ℝ≥0) : ℝ≥0∞) + b := by
    refine add_le_add_left ?_ b
    calc min (2 * ENNReal.ofReal (harmonic 2)) (2 / ENNReal.ofReal α + 2) *
          (unifMTSGame (Fin 2) 0).optCost (ceSeq m)
        ≤ 3 * ((m : ℝ≥0∞) * ((101 / 100 : ℝ≥0) : ℝ≥0∞)) :=
          mul_le_mul' hmin_le (ce_optCost_le m)
      _ = (m : ℝ≥0∞) * (3 * ((101 / 100 : ℝ≥0) : ℝ≥0∞)) := by ring
      _ = (m : ℝ≥0∞) * ((303 / 100 : ℝ≥0) : ℝ≥0∞) := by
          congr 1
          rw [show (3 : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) by norm_num, ← ENNReal.coe_mul]
          congr 1
          norm_num
  have hcomb := hspec.trans hupper
  have hreal : ((m : ℝ) * (381 / 100 : ℝ)) ≤ (m : ℝ) * (303 / 100 : ℝ) + b.toReal := by
    have hfin_r : (m : ℝ≥0∞) * ((303 / 100 : ℝ≥0) : ℝ≥0∞) + b ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top, hb_top⟩
    have hto := ENNReal.toReal_mono hfin_r hcomb
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top)
      hb_top, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.coe_toReal, ENNReal.coe_toReal] at hto
    simpa [NNReal.coe_div, NNReal.coe_ofNat] using hto
  have hm_ge : b.toReal * 2 < (m : ℝ) := by
    have h1 : b.toReal * 2 < (Nat.floor (b.toReal * 2) : ℝ) + 1 :=
      Nat.lt_floor_add_one (b.toReal * 2)
    have hm_cast : (m : ℝ) = (Nat.floor (b.toReal * 2) : ℝ) + 2 := by simp [m]
    linarith
  have hb_nn : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  linarith

/-- Non-vacuity witness for Section 4 on `Fin 3`, initial state `0`, and `α = 1 / 2`. -/
theorem unifMTS_nonvacuous :
    IsCompetitive (unifMTSGame (Fin 3) 0) (unifMTSAlg 0) (oracleLTS 0)
      (1 / 2) (by norm_num) (by norm_num)
      (min (2 * ENNReal.ofReal (harmonic 2) + 2) (2 / ENNReal.ofReal (1 / 2) + 2)) ∧
    ¬ IsCompetitive (unifMTSGame (Fin 2) 0) (unifMTSAlg 0) (oracleLTS 0)
      (1 / 2) (by norm_num) (by norm_num)
      (min (2 * ENNReal.ofReal (harmonic 2)) (2 / ENNReal.ofReal (1 / 2) + 2)) :=
  ⟨intro_unifMTS_competitive_repaired 3 0 (by norm_num) (by norm_num),
    unifMTS_not_two_mul_harmonic_competitive (by norm_num) (by norm_num)⟩

end Counterexample

end Papers.arxiv_2302_05366
