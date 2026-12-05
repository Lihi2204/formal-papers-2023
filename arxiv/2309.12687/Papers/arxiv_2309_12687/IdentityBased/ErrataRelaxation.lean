module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12687.IdentityBased.Relaxation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Counterexamples for Identity-Based Relaxation Discrepancies

This module provides compiling Lean counterexamples on canonical model objects verifying the three
statement discrepancies in the relaxation derivations of `revised_identity.tex` and
`revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`).

## Main declarations

- `thetaRelaxation`, `relaxPartition`, `relaxPrefix`, `erratum_eq_Wab_T2`,
  `erratum_Yabt_lower_bound`.
- `erratum_paperG1_ne_g1Fun`, `unobservedPartition`, `unobservedPrefix`,
  `erratum_sup_pf_ST_Yabt_wi_unobserved`.
- `erratum_Yab_vs_Yba_not_strict`.

## Source correspondence

From `revised_identity.tex` and
`revised_appendix_identitybased.tex` (`arXiv:2309.12687v1`): `\label{eq:Wab_T2}`,
`\label{Yabt_lower_bound}`, `\label{eq:g_gamma}`, `\label{lemma:sup_pf_ST_Yabt_wi}`, and
`\label{Yab_vs_Yba}`.
-/

@[expose] public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2309_12687

/-! ### Counterexample to `\label{eq:Wab_T2}` and `\label{Yabt_lower_bound}` -/

section RelaxationLowerBoundErratum

/-- Weight sequence for `thetaRelaxation`: `θ(0) = 0`, `θ(1) = 9/10`, and geometric tail
`(9/100) * (1/10)^k` for `k + 2`. -/
noncomputable def thetaRelaxNN (n : ℕ) : ℝ≥0 :=
  match n with
  | 0 => 0
  | 1 => 9 / 10
  | k + 2 => (9 / 100) * (1 / 10) ^ k

/-- Prior `θ : PMF ℕ` supported strictly on `ℕ_+` (`θ(0) = 0`, `θ(1) = 9/10`, and geometric tail
`θ(k + 2) = (9 / 100) * (1 / 10)^k`). -/
noncomputable def thetaRelaxation : PMF ℕ :=
  ⟨fun n ↦ (thetaRelaxNN n : ℝ≥0∞), by
    have hgeom : HasSum (fun k : ℕ ↦ (thetaRelaxNN (k + 2) : ℝ)) (1 / 10) := by
      have h1 : HasSum (fun k : ℕ ↦ (1 / 10 : ℝ) ^ k) (1 - 1 / 10)⁻¹ :=
        hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 := h1.mul_left (9 / 100 : ℝ)
      have hval : (9 / 100 : ℝ) * (1 - 1 / 10)⁻¹ = 1 / 10 := by norm_num
      simpa only [thetaRelaxNN, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat, hval] using h2
    have hreal : HasSum (fun n : ℕ ↦ (thetaRelaxNN n : ℝ)) ((1 : ℝ≥0) : ℝ) := by
      have hsum2 : (∑ i ∈ Finset.range 2, (thetaRelaxNN i : ℝ)) = 9 / 10 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        dsimp only [thetaRelaxNN]
        norm_num
      have h1 : (1 / 10 : ℝ) + ∑ i ∈ Finset.range 2, (thetaRelaxNN i : ℝ) = ((1 : ℝ≥0) : ℝ) := by
        rw [hsum2]; norm_num
      rw [← h1]
      exact (hasSum_nat_add_iff 2).mp hgeom
    rw [← ENNReal.coe_one]
    exact ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp hreal)⟩

theorem thetaRelaxation_apply (n : ℕ) :
    thetaRelaxation n = (thetaRelaxNN n : ℝ≥0∞) := rfl

theorem thetaRelaxation_zero : thetaRelaxation 0 = 0 := by
  rw [thetaRelaxation_apply]; rfl

theorem thetaRelaxation_pos {n : ℕ} (hn : 1 ≤ n) : 0 < thetaRelaxation n := by
  rw [thetaRelaxation_apply, ENNReal.coe_pos]
  rcases n with _ | _ | k
  · omega
  · norm_num [thetaRelaxNN]
  · dsimp only [thetaRelaxNN]; positivity

theorem thetaRelaxation_one_toReal : (thetaRelaxation 1).toReal = 9 / 10 := by
  rw [thetaRelaxation_apply, ENNReal.coe_toReal]
  dsimp only [thetaRelaxNN]
  norm_num

/-- Non-degenerate ordered partition `[2, 1]` on `2` communities. -/
def relaxPartition : CommunityPartition 2 where
  sizes := ![2, 1]
  pos j := by fin_cases j <;> simp
  mode := 0
  mode_strict j hj := by fin_cases j <;> simp_all

theorem relaxPartition_ordered : IsOrdered relaxPartition := by
  refine ⟨fun i j hij ↦ ?_, rfl⟩
  fin_cases i <;> fin_cases j <;> simp_all [relaxPartition]

/-- Observation prefix of length `12` with `S = ![1, 1]` and `repNum = 1`. -/
def relaxPrefix : Fin 12 → Fin 2 × Bool :=
  fun s ↦ if s.1 = 0 then (0, true) else if s.1 = 1 then (1, true) else (0, false)

theorem relaxPrefix_realized :
    ∃ traj : ℕ → PopMember relaxPartition.sizes,
      (fun s : Fin 12 ↦ obsFromMember relaxPartition.sizes traj s.1) = relaxPrefix := by
  let traj : ℕ → PopMember relaxPartition.sizes := fun s ↦
    if s = 0 then ⟨0, ⟨0, by decide⟩⟩
    else if s = 1 then ⟨1, ⟨0, by decide⟩⟩
    else ⟨0, ⟨0, by decide⟩⟩
  refine ⟨traj, ?_⟩
  ext s
  · fin_cases s <;> rfl
  · fin_cases s <;> decide

theorem relaxPrefix_distinctTotal : prefixDistinctTotal relaxPrefix = ![1, 1] := by
  ext j
  fin_cases j <;> decide

theorem relaxPrefix_repNum : repNum relaxPrefix = 1 := by
  have hprod : (∏ s : Fin 12, if (relaxPrefix s).2 then 1 else prefixDistinctBefore relaxPrefix s) =
      1 := by
    decide
  rw [repNum_def, hprod, Nat.cast_one]

theorem relaxPrefix_likelihood_pos : 0 < idLikelihood relaxPartition.sizes relaxPrefix := by
  rw [idLikelihood_eq_repNum_mul, relaxPrefix_repNum, one_mul, relaxPrefix_distinctTotal]
  exact idLikelihoodNumNoRep_pos (fun j ↦ by fin_cases j <;> decide) (by decide)

private lemma truncSupport_one_ones :
    truncSupport 1 (![1, 1] : Fin 2 → ℕ) = {![1, 1]} := by
  ext d'
  rw [Finset.mem_singleton, mem_truncSupport]
  refine ⟨fun hd ↦ ?_, fun hd j ↦ ?_⟩
  · ext j
    have h0 := hd j
    simp only [one_mul] at h0
    omega
  · rw [hd, one_mul]
    exact ⟨by fin_cases j <;> decide, le_rfl, le_rfl⟩

theorem truncAvgNum_relaxPrefix :
    truncAvgNum 1 thetaRelaxation (![1, 1] : Fin 2 → ℕ) 12 = 81 / 409600 := by
  rw [truncAvgNum_def, truncSupport_one_ones, Finset.sum_singleton]
  have hno : idLikelihoodNumNoRep (![1, 1] : Fin 2 → ℕ) ![1, 1] 12 = 1 / 4096 := by
    rw [idLikelihoodNumNoRep_def]
    norm_num [Fin.prod_univ_two, Fin.sum_univ_two]
  have hpr : priorD thetaRelaxation (![1, 1] : Fin 2 → ℕ) = 81 / 100 := by
    rw [priorD_def, Fin.prod_univ_two]
    change (thetaRelaxation 1).toReal * (thetaRelaxation 1).toReal = 81 / 100
    rw [thetaRelaxation_one_toReal]
    norm_num
  rw [hno, hpr]
  norm_num

private lemma idLikelihoodNumNoRep_ones_le_of_ne {d' : Fin 2 → ℕ} (hne : d' ≠ ![1, 1]) :
    idLikelihoodNumNoRep (![1, 1] : Fin 2 → ℕ) d' 12 ≤ 1 / 236196 := by
  by_cases hpos : ∀ j : Fin 2, 1 ≤ d' j
  · have hsum3 : (3 : ℝ) ≤ (d' 0 : ℝ) + (d' 1 : ℝ) := by
      have h0 := hpos 0
      have h1 := hpos 1
      have hnot : ¬ (d' 0 = 1 ∧ d' 1 = 1) := by
        rintro ⟨ha, hb⟩
        apply hne
        ext j
        fin_cases j <;> simp [ha, hb]
      exact_mod_cast (by omega : 3 ≤ d' 0 + d' 1)
    have hprod_le : (d' 0 : ℝ) * (d' 1 : ℝ) * 4 ≤ ((d' 0 : ℝ) + (d' 1 : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((d' 0 : ℝ) - (d' 1 : ℝ))]
    have hpow_le : (3 : ℝ) ^ 10 ≤ ((d' 0 : ℝ) + (d' 1 : ℝ)) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hsum3 10
    have hmul : (d' 0 : ℝ) * (d' 1 : ℝ) * 236196 ≤ ((d' 0 : ℝ) + (d' 1 : ℝ)) ^ 12 := by
      calc (d' 0 : ℝ) * (d' 1 : ℝ) * 236196
          = ((d' 0 : ℝ) * (d' 1 : ℝ) * 4) * (3 : ℝ) ^ 10 := by norm_num; ring
        _ ≤ ((d' 0 : ℝ) + (d' 1 : ℝ)) ^ 2 * ((d' 0 : ℝ) + (d' 1 : ℝ)) ^ 10 :=
            mul_le_mul hprod_le hpow_le (by positivity) (by positivity)
        _ = ((d' 0 : ℝ) + (d' 1 : ℝ)) ^ 12 := by ring
    rw [idLikelihoodNumNoRep_def, Fin.prod_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Finset.range_one, Finset.prod_singleton, Nat.cast_zero, sub_zero, Nat.cast_add]
    have hden_pos : (0 : ℝ) < ((d' 0 : ℝ) + (d' 1 : ℝ)) ^ 12 := by positivity
    rw [div_le_div_iff₀ hden_pos (by norm_num), one_mul]
    exact hmul
  · push Not at hpos
    obtain ⟨j, hj⟩ := hpos
    have hlt : d' j < (![1, 1] : Fin 2 → ℕ) j := by
      have hs : (![1, 1] : Fin 2 → ℕ) j = 1 := by fin_cases j <;> decide
      omega
    rw [idLikelihoodNumNoRep_eq_zero_of_lt ⟨j, hlt⟩ 12]
    norm_num

private lemma idT1_relaxPrefix_le :
    idT1 thetaRelaxation (![1, 1] : Fin 2 → ℕ) 12 ≤ Real.log (81 / 409600) + 1 / 100 := by
  let S : Fin 2 → ℕ := ![1, 1]
  let f : (Fin 2 → ℕ) → ℝ := fun d' ↦ idLikelihoodNumNoRep S d' 12 * priorD thetaRelaxation d'
  let g : (Fin 2 → ℕ) → ℝ := fun d' ↦
    priorD thetaRelaxation d' / 236196 +
      if d' = S then f S - priorD thetaRelaxation S / 236196 else 0
  have hf_le : ∀ d' : Fin 2 → ℕ, f d' ≤ g d' := fun d' ↦ by
    by_cases hd : d' = S
    · simp [g, hd]
    · simp only [g, hd, ↓reduceIte, add_zero]
      rw [div_eq_mul_one_div, mul_comm _ (1 / 236196)]
      exact mul_le_mul_of_nonneg_right (idLikelihoodNumNoRep_ones_le_of_ne hd)
        (priorD_nonneg thetaRelaxation d')
  have hsum1 : Summable fun d' : Fin 2 → ℕ ↦ priorD thetaRelaxation d' / 236196 :=
    (summable_priorD 2 thetaRelaxation).div_const 236196
  have hsum2 : Summable fun d' : Fin 2 → ℕ ↦
      if d' = S then f S - priorD thetaRelaxation S / 236196 else 0 :=
    summable_of_ne_finset_zero (s := {S}) fun d' hd' ↦ by
      simp [Finset.mem_singleton.not.mp hd']
  have hsum_f : Summable f := by
    refine ((summable_idLikelihood_mul_priorD thetaRelaxation relaxPrefix).div_const
      (repNum relaxPrefix)).congr fun d' ↦ ?_
    rw [idLikelihood_eq_repNum_mul, relaxPrefix_distinctTotal, relaxPrefix_repNum, one_mul, div_one]
  have hfS : f S = 81 / 409600 := by
    simpa [f, truncAvgNum_def, truncSupport_one_ones] using truncAvgNum_relaxPrefix
  have hpS : priorD thetaRelaxation S = 81 / 100 := by
    rw [priorD_def, Fin.prod_univ_two]
    change (thetaRelaxation 1).toReal * (thetaRelaxation 1).toReal = 81 / 100
    rw [thetaRelaxation_one_toReal]
    norm_num
  have htsum_le : ∑' d' : Fin 2 → ℕ, f d' ≤ (101 / 100) * (81 / 409600) := by
    calc ∑' d' : Fin 2 → ℕ, f d'
        ≤ ∑' d' : Fin 2 → ℕ, g d' := hsum_f.tsum_le_tsum hf_le (hsum1.add hsum2)
      _ = (∑' d' : Fin 2 → ℕ, priorD thetaRelaxation d' / 236196) +
            ∑' d' : Fin 2 → ℕ, if d' = S then f S - priorD thetaRelaxation S / 236196 else 0 :=
          hsum1.tsum_add hsum2
      _ = 1 / 236196 + (f S - priorD thetaRelaxation S / 236196) := by
          rw [tsum_div_const, tsum_priorD_eq_one, tsum_ite_eq]
      _ ≤ (101 / 100) * (81 / 409600) := by rw [hfS, hpS]; norm_num
  have hpos : 0 < ∑' d' : Fin 2 → ℕ, f d' := by
    refine lt_of_lt_of_le (by rw [hfS]; norm_num : 0 < f S) (hsum_f.le_tsum S fun d' _ ↦ ?_)
    refine mul_nonneg ?_ (priorD_nonneg thetaRelaxation d')
    by_cases hS : ∀ j, S j ≤ d' j
    · exact idLikelihoodNumNoRep_nonneg hS 12
    · push Not at hS; rw [idLikelihoodNumNoRep_eq_zero_of_lt hS 12]
  have hlog : idT1 thetaRelaxation S 12 ≤ Real.log ((101 / 100) * (81 / 409600)) :=
    Real.log_le_log hpos htsum_le
  rw [Real.log_mul (by norm_num) (by norm_num)] at hlog
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]

private lemma idT2_relaxPrefix_ge : -12 * Real.log 2 ≤ idT2 (![1, 1] : Fin 2 → ℕ) 0 1 12 := by
  let S : Fin 2 → ℕ := ![1, 1]
  have hbdd : BddAbove {x : ℝ | ∃ d' : Fin 2 → ℕ, (∀ j, 1 ≤ d' j) ∧ (∀ j, S j ≤ d' j) ∧
      d' 0 ≤ d' 1 ∧
      x = (∑ j : Fin 2, ∑ l ∈ Finset.range (S j), Real.log ((d' j : ℝ) - (l : ℝ))) -
        (12 : ℝ) * Real.log (∑ i : Fin 2, (d' i : ℝ))} := by
    refine ⟨0, ?_⟩
    rintro x ⟨d', hd'pos, hd', _, rfl⟩
    have hno : idLikelihoodNumNoRep S d' 12 ≤ 1 := by
      have hid := idLikelihood_le_one (t := 12) d' relaxPrefix
      rwa [idLikelihood_eq_repNum_mul, relaxPrefix_repNum, one_mul, relaxPrefix_distinctTotal]
        at hid
    have hexp : Real.exp ((∑ j : Fin 2, ∑ l ∈ Finset.range (S j), Real.log ((d' j : ℝ) - (l : ℝ))) -
        (12 : ℝ) * Real.log (∑ i : Fin 2, (d' i : ℝ))) = idLikelihoodNumNoRep S d' 12 := by
      have hN : 0 < ∑ i : Fin 2, (d' i : ℝ) :=
        Finset.sum_pos' (fun _ _ ↦ Nat.cast_nonneg _)
          ⟨0, Finset.mem_univ 0, Nat.cast_pos.mpr (hd'pos 0)⟩
      have hfac : ∀ j : Fin 2, ∀ l ∈ Finset.range (S j), 0 < (d' j : ℝ) - (l : ℝ) := fun j l hl ↦ by
        have : (l : ℝ) < d' j := Nat.cast_lt.mpr (lt_of_lt_of_le (Finset.mem_range.mp hl) (hd' j))
        linarith
      rw [Real.exp_sub, Real.exp_sum, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
        Real.exp_log hN, ← Nat.cast_sum, idLikelihoodNumNoRep_def]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun l hl ↦ Real.exp_log (hfac j l hl)
    rw [← Real.exp_le_one_iff, hexp]
    exact hno
  refine le_csSup hbdd ⟨S, fun j ↦ by fin_cases j <;> decide, fun _ ↦ le_rfl, le_rfl, ?_⟩
  simp [S, Fin.sum_univ_two]
  norm_num

private lemma gammaZero_relaxPrefix_lt :
    gammaZero (![1, 1] : Fin 2 → ℕ) 0 1 12 < 1 / 32 := by
  let S : Fin 2 → ℕ := ![1, 1]
  have hS : ∀ j : Fin 2, 1 ≤ S j := fun j ↦ by fin_cases j <;> decide
  have hγ₀ := gammaZero_spec (K := 2) (t := 12) le_rfl hS (by decide : (0 : Fin 2) ≠ 1)
    (by rw [Fin.sum_univ_two]; decide)
  have hg_val : g1Fun S 0 1 (1 / 32) = (330 / 31 : ℝ) * Real.log 2 := by
    have hobs : obsSet S = Finset.univ := obsSet_eq_univ_of_pos fun j ↦ hS j
    have hU : ((obsSet S).erase 0).erase 1 = ∅ := by rw [hobs]; decide
    have hr : rFun (S 0) (S 1) (1 / 32) = 4 * (1 / 32) := by
      rw [rFun_def]
      norm_num [S]
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [g1Fun_def, hU, hr]
    have hlog : Real.log (1 / (1 / 32 : ℝ)) = 5 * Real.log 2 := by
      rw [show (1 / (1 / 32 : ℝ)) = 2 ^ 5 by norm_num, Real.log_pow]
      norm_num
    simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Finset.sum_empty,
      Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, zero_div, zero_add]
    rw [hlog]
    ring
  have hg_lt : g1Fun S 0 1 (1 / 32) < (12 : ℝ) := by
    rw [hg_val]
    linarith [Real.log_two_lt_d9]
  have hroot : g1Fun S 0 1 (gammaZero S 0 1 12) = 12 := by simpa using hγ₀.2
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · linarith [hroot, heq ▸ hg_lt]
  · have hanti := lemma_g_gamma hS (0 : Fin 2) 1 ⟨by norm_num, by norm_num⟩ hγ₀.1 hlt
    linarith [hroot, hg_lt]

private lemma paperFt_relaxPrefix_lt :
    paperFt (![1, 1] : Fin 2 → ℕ) 12 (dOpt (![1, 1] : Fin 2 → ℕ) 0 1
      (gammaZero (![1, 1] : Fin 2 → ℕ) 0 1 12)) < -1 / 2 - 12 * Real.log 2 := by
  let S : Fin 2 → ℕ := ![1, 1]
  have hS : ∀ j : Fin 2, 1 ≤ S j := fun j ↦ by fin_cases j <;> decide
  set γ₀ := gammaZero S 0 1 12
  have hγ₀ := gammaZero_spec (K := 2) (t := 12) le_rfl hS (by decide : (0 : Fin 2) ≠ 1)
    (by rw [Fin.sum_univ_two]; decide)
  have hγ_lt : γ₀ < 1 / 32 := gammaZero_relaxPrefix_lt
  have hD_eq : ∀ j : Fin 2, dOpt S 0 1 γ₀ j = (1 + γ₀) / (1 - γ₀) := fun j ↦ by
    rw [dOpt_eq_dUnconstrained_of_eq (by decide) hγ₀.1 j, dUnconstrained_def]
    fin_cases j <;> simp [S, γ₀]
  set D : ℝ := (1 + γ₀) / (1 - γ₀)
  have hD_gt : 1 < D := by
    rw [one_lt_div (sub_pos.mpr hγ₀.1.2)]
    linarith [hγ₀.1.1]
  have hD_le : D ≤ 33 / 31 := by
    have h1 : D = -1 + 2 / (1 - γ₀) := by
      dsimp only [D]
      rw [show (1 + γ₀) = -(1 - γ₀) + 2 by ring, add_div, neg_div,
        div_self (sub_pos.mpr hγ₀.1.2).ne']
    have h2 : (33 / 31 : ℝ) = -1 + 2 / (1 - 1 / 32) := by norm_num
    rw [h1, h2]
    exact add_le_add_right (div_le_div_of_nonneg_left zero_le_two (by norm_num) (by linarith)) _
  have hint_le : ∫ v in (-1 : ℝ)..1, Real.log (D - v) ≤
      ∫ v in (-1 : ℝ)..1, Real.log (33 / 31 - v) := by
    have hcont : ∀ c : ℝ, 1 < c →
        IntervalIntegrable (fun v : ℝ ↦ Real.log (c - v)) volume (-1) 1 := fun c hc ↦
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by norm_num)]
        exact ContinuousOn.log (continuous_const.sub continuous_id).continuousOn fun v hv ↦ by
          linarith [hv.2])
    exact intervalIntegral.integral_mono_on (by norm_num) (hcont D hD_gt)
      (hcont (33 / 31) (by norm_num)) fun v hv ↦ Real.log_le_log (by linarith [hv.2]) (by linarith)
  have hint_33 : ∫ v in (-1 : ℝ)..1, Real.log (33 / 31 - v) =
      (382 / 31 : ℝ) * Real.log 2 - 2 * Real.log 31 - 2 := by
    rw [intervalIntegral.integral_comp_sub_left Real.log (33 / 31 : ℝ), integral_log]
    have hl1 : Real.log (33 / 31 - (-1 : ℝ)) = 6 * Real.log 2 - Real.log 31 := by
      rw [show (33 / 31 - (-1 : ℝ)) = 2 ^ 6 / 31 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have hl2 : Real.log (33 / 31 - (1 : ℝ)) = Real.log 2 - Real.log 31 := by
      rw [show (33 / 31 - (1 : ℝ)) = 2 / 31 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    rw [hl1, hl2]
    ring
  have hlog31 : Real.log 2 + Real.log 3 + Real.log 5 < Real.log 31 := by
    have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    rw [← h30]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hint_lt : ∫ v in (-1 : ℝ)..1, Real.log (D - v) < -1 / 4 := by
    have h1 : (382 / 31 : ℝ) * Real.log 2 - 2 * Real.log 31 - 2 < -1 / 4 := by
      linarith [Real.log_two_lt_d9, Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9,
        hlog31]
    exact hint_le.trans_lt (hint_33 ▸ h1)
  have hobs : obsSet S = Finset.univ := obsSet_eq_univ_of_pos fun j ↦ hS j
  have hlog_sum : 12 * Real.log 2 < 12 * Real.log (∑ i : Fin 2, dOpt S 0 1 γ₀ i) := by
    rw [Fin.sum_univ_two, hD_eq 0, hD_eq 1]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log zero_lt_two (by linarith)) (by norm_num)
  rw [paperFt_def, hobs, Fin.sum_univ_two, hD_eq 0, hD_eq 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one]
  change (∫ v in (-1 : ℝ)..1, Real.log (D - v)) + (∫ v in (-1 : ℝ)..1, Real.log (D - v)) -
      12 * Real.log (∑ i : Fin 2, dOpt S 0 1 γ₀ i) < -1 / 2 - 12 * Real.log 2
  linarith

/-- Counterexample refuting `\label{eq:Wab_T2}`: for `S = ![1, 1]` and `t = 12`, the continuous
relaxation supremum `paperFt` at `dOpt S 0 1 (gammaZero S 0 1 12)` is strictly smaller than
`idT2`. -/
theorem erratum_eq_Wab_T2 :
    paperFt (![1, 1] : Fin 2 → ℕ) 12
        (dOpt (![1, 1] : Fin 2 → ℕ) 0 1 (gammaZero (![1, 1] : Fin 2 → ℕ) 0 1 12)) <
      idT2 (![1, 1] : Fin 2 → ℕ) 0 1 12 :=
  paperFt_relaxPrefix_lt.trans_le (by linarith [idT2_relaxPrefix_ge])

/-- Counterexample refuting `\label{Yabt_lower_bound}`: for a positive-likelihood observation
prefix `relaxPrefix` of length `12` (`S = ![1, 1]`, `α = 1`, and `ℕ_+`-supported prior
`thetaRelaxation` with `thetaRelaxation 0 = 0` and `∀ i ≥ 1, 0 < thetaRelaxation i`),
`W_{0,1}(12) < Y_{0,1}(12)`. -/
theorem erratum_Yabt_lower_bound :
    thetaRelaxation 0 = 0 ∧ (∀ i : ℕ, 1 ≤ i → 0 < thetaRelaxation i) ∧
    idWStat thetaRelaxation 0 1 relaxPrefix <
      idYab 1 thetaRelaxation (prefixDistinctTotal relaxPrefix) 0 1 12 := by
  refine ⟨thetaRelaxation_zero, fun _ h ↦ thetaRelaxation_pos h, ?_⟩
  have hprior : ∃ d₀ : Fin 2 → ℕ, (∀ j, prefixDistinctTotal relaxPrefix j ≤ d₀ j) ∧
      0 < priorD thetaRelaxation d₀ ∧ ∃ j, 0 < d₀ j :=
    ⟨![1, 1], fun j ↦ by rw [relaxPrefix_distinctTotal],
      priorD_pos fun j ↦ thetaRelaxation_pos (by fin_cases j <;> decide), ⟨0, by decide⟩⟩
  have hrep : 0 < repNum relaxPrefix := by rw [relaxPrefix_repNum]; norm_num
  rw [idWStat_eq_idT1_sub_idT2 (by decide) hrep hprior, relaxPrefix_distinctTotal, idYab_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, le_rfl, ↓reduceIte, truncAvgNum_relaxPrefix]
  linarith [idT1_relaxPrefix_le, idT2_relaxPrefix_ge, paperFt_relaxPrefix_lt]

end RelaxationLowerBoundErratum

/-! ### Counterexample for `K^{(t)} < K` (`paperG1` and `\label{lemma:sup_pf_ST_Yabt_wi}`) -/

section UnobservedCommunitiesErratum

/-- Literal paper formula `paperG1` disagrees with `g1Fun` when an unobserved community belongs to
`{a, b}` (`S = ![1, 1, 0]`, `a = 0`, `b = 2`). -/
theorem erratum_paperG1_ne_g1Fun :
    paperG1 (![1, 1, 0] : Fin 3 → ℕ) 0 2 (1 / 2) ≠
      g1Fun (![1, 1, 0] : Fin 3 → ℕ) 0 2 (1 / 2) := by
  let S : Fin 3 → ℕ := ![1, 1, 0]
  have hobs : obsSet S = {0, 1} := by decide
  have hcard : obsCard S = 2 := by rw [obsCard_def, hobs]; decide
  have hU : ((obsSet S).erase 0).erase 2 = {1} := by rw [hobs]; decide
  rw [paperG1_def, g1Fun_def, hU, hcard]
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat, sub_self,
    mul_zero, add_zero, mul_one]
  intro heq
  have hpos_log : 0 < Real.log (1 / (1 / 2 : ℝ)) := by
    rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num]
    exact Real.log_pos one_lt_two
  have hmul := congrArg (· / Real.log (1 / (1 / 2 : ℝ))) heq
  simp only [mul_div_cancel_left₀ _ hpos_log.ne'] at hmul
  have hlt : (↑(![1, 1, 0] 1 : ℕ) : ℝ) / (1 - 1 / 2) <
      ((↑(![1, 1, 0] 1 : ℕ) : ℝ) + 1 / 2) / (1 - 1 / 2) :=
    div_lt_div_of_pos_right (by linarith) (by norm_num)
  linarith

/-- Ordered partition `[2, 1, 1]` realizing an unobserved community at `t = 5`. -/
def unobservedPartition : CommunityPartition 3 where
  sizes := ![2, 1, 1]
  pos j := by fin_cases j <;> simp
  mode := 0
  mode_strict j hj := by fin_cases j <;> simp_all

/-- Positive-likelihood prefix of length `5` with `S = ![1, 1, 0]` (`∑ S + K^{(t)} = 4 < 5`). -/
def unobservedPrefix : Fin 5 → Fin 3 × Bool :=
  fun s ↦ if s.1 = 0 then (0, true) else if s.1 = 1 then (1, true) else (0, false)

theorem unobservedPrefix_distinctTotal : prefixDistinctTotal unobservedPrefix = ![1, 1, 0] := by
  ext j
  fin_cases j <;> decide

theorem unobservedPrefix_likelihood_pos :
    0 < idLikelihood unobservedPartition.sizes unobservedPrefix := by
  have hrep : repNum unobservedPrefix = 1 := by
    have hprod : (∏ s : Fin 5,
        if (unobservedPrefix s).2 then 1 else prefixDistinctBefore unobservedPrefix s) = 1 := by
      decide
    rw [repNum_def, hprod, Nat.cast_one]
  rw [idLikelihood_eq_repNum_mul, hrep, one_mul, unobservedPrefix_distinctTotal]
  exact idLikelihoodNumNoRep_pos (fun j ↦ by fin_cases j <;> decide) (by decide)

/-- Counterexample refuting `\label{lemma:sup_pf_ST_Yabt_wi}` when `K^{(t)} < K`: for `K = 3`,
`S = ![1, 1, 0]`, `a = 0, b = 1`, `t = 5` (`5 > 2 + 2 = ∑ S + K^{(t)}`), there exists a unique root
`γ₀ ∈ (0, 1)` of `paperG1 S 0 1 γ = 5`, yet `paperFt S 5` is strictly larger at a feasible point
`d''` (`∀ j, S j < d'' j` and `d'' 0 ≤ d'' 1`) obtained by halving `dOpt S 0 1 γ₀ 2`. -/
theorem erratum_sup_pf_ST_Yabt_wi_unobserved :
    let S : Fin 3 → ℕ := ![1, 1, 0]
    (∑ j : Fin 3, S j) + obsCard S < 5 ∧
    (∃! γ₀ ∈ Set.Ioo (0 : ℝ) 1, paperG1 S 0 1 γ₀ = 5) ∧
    (∃ γ₀ ∈ Set.Ioo (0 : ℝ) 1, paperG1 S 0 1 γ₀ = 5 ∧
      ∃ d'' : Fin 3 → ℝ, (∀ j, (S j : ℝ) < d'' j) ∧ d'' 0 ≤ d'' 1 ∧
        paperFt S 5 (dOpt S 0 1 γ₀) < paperFt S 5 d'') := by
  let S : Fin 3 → ℕ := ![1, 1, 0]
  have hobs : obsSet S = {0, 1} := by decide
  have hcard : obsCard S = 2 := by rw [obsCard_def, hobs]; decide
  have hmargin : (∑ j : Fin 3, S j) + obsCard S < 5 := by
    rw [hcard, Fin.sum_univ_three]
    decide
  have hU : ((obsSet S).erase 0).erase 1 = ∅ := by rw [hobs]; decide
  have hformula : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      paperG1 S 0 1 γ = 2 * Real.log (1 / γ) * ((1 + γ) / (1 - γ)) := fun γ hγ ↦ by
    have hr : rFun (S 0) (S 1) γ = 4 * γ := by
      rw [rFun_def]
      simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [show 4 * γ ^ 2 * (1 + 1 + 1 + 1 * 1) = (4 * γ) ^ 2 by ring]
      exact Real.sqrt_sq (by linarith [hγ.1])
    rw [paperG1_def, hU, hcard, hr]
    have h1p : 1 + γ ≠ 0 := by linarith [hγ.1]
    have h1m : 1 - γ ≠ 0 := (sub_pos.mpr hγ.2).ne'
    have h1m2 : 1 - γ ^ 2 ≠ 0 := by nlinarith [hγ.1, hγ.2]
    simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Finset.sum_empty,
      Nat.cast_ofNat, sub_self, mul_zero, add_zero, zero_div, zero_add]
    field_simp [h1p, h1m, h1m2]
    ring
  let phi : ℝ → ℝ := fun γ ↦ 2 * Real.log (1 / γ) * ((1 + γ) / (1 - γ))
  have hcont : ContinuousOn phi (Set.Icc (1 / 8 : ℝ) (1 / 2)) := by
    intro γ hγ
    have hγpos : 0 < γ := by linarith [hγ.1]
    have h1m : 1 - γ ≠ 0 := by linarith [hγ.2]
    have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (1 / x)) γ :=
      (Real.continuousAt_log (one_div_ne_zero hγpos.ne')).comp
        (continuousAt_const.div continuousAt_id hγpos.ne')
    have hfrac : ContinuousAt (fun x : ℝ ↦ (1 + x) / (1 - x)) γ :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1m
    exact ((continuousAt_const.mul hlog).mul hfrac).continuousWithinAt
  have hphi_left : (5 : ℝ) < phi (1 / 8) := by
    have hlog : Real.log (1 / (1 / 8 : ℝ)) = 3 * Real.log 2 := by
      rw [show (1 / (1 / 8 : ℝ)) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [show phi (1 / 8) = 2 * Real.log (1 / (1 / 8 : ℝ)) * ((1 + 1 / 8) / (1 - 1 / 8)) from rfl,
      hlog]
    linarith [Real.log_two_gt_d9]
  have hphi_right : phi (1 / 2) < (5 : ℝ) := by
    have hlog : Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by norm_num
    rw [show phi (1 / 2) = 2 * Real.log (1 / (1 / 2 : ℝ)) * ((1 + 1 / 2) / (1 - 1 / 2)) from rfl,
      hlog]
    linarith [Real.log_two_lt_d9]
  obtain ⟨γ₀, hγ₀_icc, hγ₀_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2) hcont ⟨hphi_right.le, hphi_left.le⟩
  have hγ₀_mem : γ₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hγ₀_icc.1], by linarith [hγ₀_icc.2]⟩
  have hphi_anti : StrictAntiOn phi (Set.Ioo (0 : ℝ) 1) := by
    let S2 : Fin 2 → ℕ := ![1, 1]
    have hS2 : ∀ j : Fin 2, 1 ≤ S2 j := fun j ↦ by fin_cases j <;> decide
    have heq_on : Set.EqOn phi (g1Fun S2 0 1) (Set.Ioo 0 1) := fun γ hγ ↦ by
      have hobs2 : obsSet S2 = Finset.univ := obsSet_eq_univ_of_pos fun j ↦ hS2 j
      have hU2 : ((obsSet S2).erase 0).erase 1 = ∅ := by rw [hobs2]; decide
      have hr : rFun (S2 0) (S2 1) γ = 4 * γ := by
        rw [rFun_def]
        simp only [S2, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, sub_self, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        rw [show 4 * γ ^ 2 * (1 + 1 + 1 + 1 * 1) = (4 * γ) ^ 2 by ring]
        exact Real.sqrt_sq (by linarith [hγ.1])
      rw [g1Fun_def, hU2, hr]
      have h1p : 1 + γ ≠ 0 := by linarith [hγ.1]
      have h1m : 1 - γ ≠ 0 := (sub_pos.mpr hγ.2).ne'
      have h1m2 : 1 - γ ^ 2 ≠ 0 := by nlinarith [hγ.1, hγ.2]
      simp only [S2, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Finset.sum_empty,
        Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, zero_div, zero_add]
      dsimp only [phi]
      field_simp [h1p, h1m, h1m2]
      ring
    exact (lemma_g_gamma hS2 0 1).congr heq_on.symm
  have huniq : ∀ γ : ℝ, γ ∈ Set.Ioo (0 : ℝ) 1 ∧ paperG1 S 0 1 γ = 5 → γ = γ₀ := by
    rintro γ ⟨hγ, hval⟩
    apply hphi_anti.injOn hγ hγ₀_mem
    dsimp only [phi]
    rw [← hformula γ hγ, hval, ← hγ₀_eq]
  have hpaper_eq : paperG1 S 0 1 γ₀ = 5 := by rw [hformula γ₀ hγ₀_mem]; exact hγ₀_eq
  let d'' : Fin 3 → ℝ := fun j ↦ if j = 2 then dOpt S 0 1 γ₀ 2 / 2 else dOpt S 0 1 γ₀ j
  have hS2_zero : S 2 = 0 := by decide
  have hd_gt2 : (0 : ℝ) < dOpt S 0 1 γ₀ 2 := by
    simpa [hS2_zero] using dOpt_gt_S S 0 1 hγ₀_mem 2
  have hd''_gt : ∀ j : Fin 3, (S j : ℝ) < d'' j := fun j ↦ by
    fin_cases j
    · dsimp only [d'']; rw [ite_eq_right (by decide)]; exact dOpt_gt_S S 0 1 hγ₀_mem 0
    · dsimp only [d'']; rw [ite_eq_right (by decide)]; exact dOpt_gt_S S 0 1 hγ₀_mem 1
    · change (S 2 : ℝ) < dOpt S 0 1 γ₀ 2 / 2
      rw [hS2_zero, Nat.cast_zero]
      linarith
  have hd''_ab : d'' 0 ≤ d'' 1 := by
    have h0 : d'' 0 = dOpt S 0 1 γ₀ 0 := by dsimp only [d'']; rw [ite_eq_right (by decide)]
    have h1 : d'' 1 = dOpt S 0 1 γ₀ 1 := by dsimp only [d'']; rw [ite_eq_right (by decide)]
    rw [h0, h1, dOpt_eq_comm]
  have hsum_pos : 0 < ∑ i : Fin 3, d'' i :=
    Finset.sum_pos (fun j _ ↦ lt_of_le_of_lt (Nat.cast_nonneg _) (hd''_gt j)) ⟨0, Finset.mem_univ 0⟩
  have hsum_lt : ∑ i : Fin 3, d'' i < ∑ i : Fin 3, dOpt S 0 1 γ₀ i := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : d'' 0 = dOpt S 0 1 γ₀ 0 := by dsimp only [d'']; rw [ite_eq_right (by decide)]
    have h1 : d'' 1 = dOpt S 0 1 γ₀ 1 := by dsimp only [d'']; rw [ite_eq_right (by decide)]
    have h2 : d'' 2 = dOpt S 0 1 γ₀ 2 / 2 := by dsimp only [d'']; rw [ite_eq_left rfl]
    rw [h0, h1, h2]
    linarith
  have hft_lt : paperFt S 5 (dOpt S 0 1 γ₀) < paperFt S 5 d'' := by
    have hsum_int : ∑ j ∈ obsSet S, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (d'' j - v) =
        ∑ j ∈ obsSet S, ∫ v in (-1 : ℝ)..(S j : ℝ), Real.log (dOpt S 0 1 γ₀ j - v) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj2 : j ≠ 2 := by
        rw [hobs] at hj
        rintro rfl
        revert hj
        decide
      dsimp only [d'']
      rw [ite_eq_right hj2]
    rw [paperFt_def, paperFt_def, hsum_int]
    exact sub_lt_sub_left
      (mul_lt_mul_of_pos_left (Real.log_lt_log hsum_pos hsum_lt) (by norm_num)) _
  exact ⟨hmargin, ⟨γ₀, ⟨hγ₀_mem, hpaper_eq⟩, huniq⟩, γ₀, hγ₀_mem, hpaper_eq, d'', hd''_gt,
    hd''_ab, hft_lt⟩

end UnobservedCommunitiesErratum

/-! ### Counterexample to strict `\label{Yab_vs_Yba}` -/

section StrictYabVsYbaErratum

/-- Counterexample refuting strict `Y_{a,b}(t) > Y_{b,a}(t)` under `S_a ≥ S_b`
(`\label{Yab_vs_Yba}`): when `S = ![1, 1]` and `t = 5`, `S_0 = S_1` and `∑ S + obsCard S < 5`, yet
`idYab α θ S 0 1 5 = idYab α θ S 1 0 5` for every `α : ℕ` and `θ : PMF ℕ`. -/
theorem erratum_Yab_vs_Yba_not_strict (α : ℕ) (θ : PMF ℕ) :
    let S : Fin 2 → ℕ := ![1, 1]
    (∀ j, 1 ≤ S j) ∧ S 1 ≤ S 0 ∧ (∑ j : Fin 2, S j) + obsCard S < 5 ∧
      idYab α θ S 0 1 5 = idYab α θ S 1 0 5 ∧
      ¬ (idYab α θ S 1 0 5 < idYab α θ S 0 1 5) := by
  let S : Fin 2 → ℕ := ![1, 1]
  have hS : ∀ j : Fin 2, 1 ≤ S j := fun j ↦ by fin_cases j <;> decide
  have hcard : obsCard S = 2 := obsCard_eq_of_pos fun j ↦ hS j
  have hmargin : (∑ j : Fin 2, S j) + obsCard S < 5 := by
    rw [hcard, Fin.sum_univ_two]
    decide
  have h01 := idYab_eq_unconstrained_of_le (K := 2) le_rfl α θ hS (by decide : (0 : Fin 2) ≠ 1)
    (by decide : S 0 ≤ S 1) (by rw [Fin.sum_univ_two]; decide : ∑ j : Fin 2, S j + 2 < 5)
  have h10 := idYab_eq_unconstrained_of_le (K := 2) le_rfl α θ hS (by decide : (1 : Fin 2) ≠ 0)
    (by decide : S 1 ≤ S 0) (by rw [Fin.sum_univ_two]; decide : ∑ j : Fin 2, S j + 2 < 5)
  have heq : idYab α θ S 0 1 5 = idYab α θ S 1 0 5 := h01.trans h10.symm
  exact ⟨hS, by decide, hmargin, heq, not_lt_of_ge heq.le⟩

end StrictYabVsYbaErratum

end Papers.arxiv_2309_12687
