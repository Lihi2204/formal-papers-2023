module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.SuccessiveConvex
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2304_07161.Feasibility

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Efficiency Maximization, Penalty Duality, and SCA Convergence

Formalizes Section III of Mohammadi, Vu, Ngo, and Matthaiou (`arXiv:2304.07161v1`,
`ArXiv.tex`).
-/

public section

namespace Papers.arxiv_2304_07161

open Filter Optimization Topology

noncomputable section

/-! ### 1. Binary Mode Penalty, Auxiliary Chain, and Problem Equivalences -/

section Equivalences
variable {d : CellFreeDimensions}

private lemma ap_pos (d : CellFreeDimensions) : (0 : ℝ) < (d.numAPs : ℝ) :=
  Nat.cast_pos.mpr d.numAPs_pos

private lemma ant_pos (d : CellFreeDimensions) : (0 : ℝ) < (d.numAntennas : ℝ) :=
  Nat.cast_pos.mpr d.numAntennas_pos

/-- Nonnegativity of `modePenalty` on relaxed modes `0 ≤ a_m, b_m ≤ 1`. -/
theorem modePenalty_nonneg_of_isRelaxedMode {x : NAFDVariables d} (hx : IsRelaxedMode x) :
    0 ≤ modePenalty x := by
  rw [isRelaxedMode_iff] at hx; rw [modePenalty_def]
  exact add_nonneg (Finset.sum_nonneg fun m _ ↦ sub_sq_nonneg_of_mem_Icc (hx m).1)
    (Finset.sum_nonneg fun m _ ↦ sub_sq_nonneg_of_mem_Icc (hx m).2)

/-- Characterization `modePenalty x = 0 ↔ IsBinaryMode x` under `IsRelaxedMode x`. -/
theorem modePenalty_eq_zero_iff_isBinaryMode {x : NAFDVariables d} (hx : IsRelaxedMode x) :
    modePenalty x = 0 ↔ IsBinaryMode x := by
  rw [isRelaxedMode_iff] at hx
  rw [modePenalty_def, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun m _ ↦ sub_sq_nonneg_of_mem_Icc (hx m).1)
    (Finset.sum_nonneg fun m _ ↦ sub_sq_nonneg_of_mem_Icc (hx m).2),
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sub_sq_nonneg_of_mem_Icc (hx m).1),
    Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sub_sq_nonneg_of_mem_Icc (hx m).2),
    isBinaryMode_iff]
  simp only [Finset.mem_univ, true_implies, sub_sq_eq_zero_iff, forall_and]

/-- Equivalence `modePenalty x ≤ 0 ↔ IsBinaryMode x` under `IsRelaxedMode x`. -/
theorem modePenalty_nonpos_iff_isBinaryMode {x : NAFDVariables d} (hx : IsRelaxedMode x) :
    modePenalty x ≤ 0 ↔ IsBinaryMode x :=
  ⟨fun h ↦ (modePenalty_eq_zero_iff_isBinaryMode hx).mp
      (le_antisymm h (modePenalty_nonneg_of_isRelaxedMode hx)),
    fun h ↦ ((modePenalty_eq_zero_iff_isBinaryMode hx).mpr h).le⟩

/-- Binary mode implies relaxed box mode. -/
theorem isBinaryMode_isRelaxedMode {x : NAFDVariables d} (hx : IsBinaryMode x) :
    IsRelaxedMode x := by
  rw [isBinaryMode_iff] at hx; rw [isRelaxedMode_iff]; intro m
  rcases hx m with ⟨ha | ha, hb | hb⟩ <;> simp [ha, hb]

/-- On binary modes, `IsFeasibleBase` implies `IsFeasibleRelaxedBase`. -/
theorem isFeasibleBase_to_isFeasibleRelaxedBase {c : ChannelStatistics d} {x : NAFDVariables d}
    (hbin : IsBinaryMode x) (hb : IsFeasibleBase c x) : IsFeasibleRelaxedBase c x := by
  have hrel := isBinaryMode_isRelaxedMode hbin
  rw [isBinaryMode_iff] at hbin; rw [isFeasibleBase_iff] at hb; rw [isFeasibleRelaxedBase_iff]
  refine ⟨hrel, hb.1, hb.2.1, fun m k ↦ ?_, hb.2.2.2.1, hb.2.2.2.2⟩
  rcases (hbin m).1 with ha0 | ha1
  · rw [ha0, hb.2.2.1 m ha0 k]; norm_num
  · rw [ha1]
    have hle := le_trans (Finset.single_le_sum (fun k' _ ↦ mul_nonneg (gammaDL_nonneg c m k')
      (sq_nonneg _)) (Finset.mem_univ k)) (hb.2.2.2.1 m)
    have hN := ant_pos d
    calc (d.numAntennas : ℝ) * gammaDL c m k * (x.theta m k) ^ 2
        = (d.numAntennas : ℝ) * (gammaDL c m k * (x.theta m k) ^ 2) := by ring
      _ ≤ (d.numAntennas : ℝ) * (1 / (d.numAntennas : ℝ)) := mul_le_mul_of_nonneg_left hle hN.le
      _ = 1 := mul_one_div_cancel hN.ne'

/-- When all `betaDL > 0`, binary `IsFeasibleBase` and binary `IsFeasibleRelaxedBase` coincide. -/
theorem isBinaryMode_and_isFeasibleBase_iff {c : ChannelStatistics d}
    (hpos : ∀ m k, 0 < c.betaDL m k) (x : NAFDVariables d) :
    (IsBinaryMode x ∧ IsFeasibleBase c x) ↔ (IsBinaryMode x ∧ IsFeasibleRelaxedBase c x) := by
  refine ⟨fun ⟨hbin, hb⟩ ↦ ⟨hbin, isFeasibleBase_to_isFeasibleRelaxedBase hbin hb⟩, ?_⟩
  rintro ⟨hbin, hr⟩; rw [isFeasibleRelaxedBase_iff] at hr
  refine ⟨hbin, (isFeasibleBase_iff c x).mpr
    ⟨hr.2.1, hr.2.2.1, fun m ha0 k ↦ ?_, hr.2.2.2.2.1, hr.2.2.2.2.2⟩⟩
  have hle := hr.2.2.2.1 m k; rw [ha0] at hle
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle
    (mul_pos (ant_pos d) (gammaDL_pos_of_pos c m k (hpos m k)))) (sq_nonneg _))

private lemma logb_two_le_logb_two {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (1 + x) ≤ Real.logb 2 (1 + y) := by
  rw [Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
    (Real.log_pos (by norm_num)).le

private def zeroOffTheta (x : NAFDVariables d) : NAFDVariables d :=
  { x with theta := fun m k ↦ if x.a m = 0 then 0 else x.theta m k }

private lemma zeroOffTheta_isFeasibleBase {c : ChannelStatistics d} {x : NAFDVariables d}
    (hr : IsFeasibleRelaxedBase c x) :
    IsFeasibleBase c (zeroOffTheta x) ∧
      (∀ k, dlSE d c (zeroOffTheta x) k = dlSE d c x k) ∧
      (∀ l, ulSE d c (zeroOffTheta x) l = ulSE d c x l) := by
  rw [isFeasibleRelaxedBase_iff] at hr; have hN := ant_pos d
  have hth_eq : ∀ m k, x.a m = 0 → gammaDL c m k * (x.theta m k) ^ 2 = 0 := fun m k ha0 ↦ by
    have hle := hr.2.2.2.1 m k; rw [ha0] at hle
    nlinarith [mul_nonneg (gammaDL_nonneg c m k) (sq_nonneg (x.theta m k))]
  have hth_mul : ∀ m k, (zeroOffTheta x).theta m k * gammaDL c m k = x.theta m k * gammaDL c m k :=
    fun m k ↦ by
      dsimp [zeroOffTheta]; split_ifs with ha0
      · rcases mul_eq_zero.mp (hth_eq m k ha0) with hg | hs
        · simp [hg]
        · simp [sq_eq_zero_iff.mp hs]
      · rfl
  have hth_sq : ∀ m k, ((zeroOffTheta x).theta m k) ^ 2 * gammaDL c m k =
      (x.theta m k) ^ 2 * gammaDL c m k := fun m k ↦ by
    dsimp [zeroOffTheta]; split_ifs with ha0
    · rw [sq, zero_mul, zero_mul, mul_comm, hth_eq m k ha0]
    · rfl
  refine ⟨(isFeasibleBase_iff c _).mpr ⟨hr.2.1,
    fun m k ↦ by dsimp [zeroOffTheta]; split_ifs <;> [exact le_rfl; exact hr.2.2.1 m k],
    fun m ha0 k ↦ by have ha0' : x.a m = 0 := ha0; simp only [zeroOffTheta, ha0', ↓reduceIte],
    fun m ↦ le_trans (Finset.sum_le_sum fun k _ ↦ by
      dsimp [zeroOffTheta]; split_ifs
      · rw [sq, mul_zero, mul_zero]; exact mul_nonneg (gammaDL_nonneg c m k) (sq_nonneg _)
      · exact le_rfl) (hr.2.2.2.2.1 m),
    hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩, fun k ↦ ?_, fun l ↦ ?_⟩
  · rw [dlSE_def, dlSE_def, dlSINR_def, dlSINR_def, dlSignalStrength_def, dlSignalStrength_def,
      dlInterferencePlusNoise_def, dlInterferencePlusNoise_def]
    have h1 : (∑ m, (zeroOffTheta x).theta m k * gammaDL c m k) =
        ∑ m, x.theta m k * gammaDL c m k := Finset.sum_congr rfl fun m _ ↦ hth_mul m k
    have h2 : (∑ k', ∑ m, ((zeroOffTheta x).theta m k') ^ 2 * c.betaDL m k * gammaDL c m k') =
        ∑ k', ∑ m, (x.theta m k') ^ 2 * c.betaDL m k * gammaDL c m k' :=
      Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun m _ ↦ by
        linarith [congr_arg (c.betaDL m k * ·) (hth_sq m k')]
    rw [h1, h2]; rfl
  · rw [ulSE_def, ulSE_def, ulSINR_def, ulSINR_def, ulSignalNum_def, ulSignalNum_def,
      ulInterferencePlusNoise_def, ulInterferencePlusNoise_def]
    have h3 : (∑ m, ∑ i, ∑ k, x.b m * ((zeroOffTheta x).theta i k) ^ 2 *
          (x.alpha m l) ^ 2 * gammaUL c m l * c.betaAP m i * gammaDL c i k) =
        ∑ m, ∑ i, ∑ k, x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
          gammaUL c m l * c.betaAP m i * gammaDL c i k :=
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ by
          linarith [congr_arg (x.b m * (x.alpha m l) ^ 2 * gammaUL c m l * c.betaAP m i * ·)
            (hth_sq i k)]
    have hb : (zeroOffTheta x).b = x.b := rfl
    have hvar : (zeroOffTheta x).varsigma = x.varsigma := rfl
    have hal : (zeroOffTheta x).alpha = x.alpha := rfl
    rw [hb, hvar, hal, h3]

private lemma ulInterferencePlusNoise_nonneg (c : ChannelStatistics d) {x : NAFDVariables d}
    (hb : ∀ m, 0 ≤ x.b m) (hvar : ∀ q, 0 ≤ x.varsigma q) (l : Fin d.numULUsers) :
    0 ≤ ulInterferencePlusNoise c x l := by
  rw [ulInterferencePlusNoise_def]
  have hcDL := mul_nonneg c.dlMaxPower_pos.le (ant_pos d).le
  exact add_nonneg (add_nonneg (mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hb m) (hvar q))
      (sq_nonneg _)) (c.betaUL_nonneg m q)) (gammaUL_nonneg c m l)))
    (mul_nonneg hcDL (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (hb m) (sq_nonneg _)) (sq_nonneg _)) (gammaUL_nonneg c m l)) (c.betaAP_nonneg m i))
        (gammaDL_nonneg c i k))))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (hb m) (sq_nonneg _))
      (gammaUL_nonneg c m l))

private lemma ulSurrogateDenom_nonneg (c : ChannelStatistics d) {aux : UplinkAuxVariables d}
    (hnn : IsNonnegAux aux) (l : Fin d.numULUsers) :
    0 ≤ ulSurrogateDenom c aux l := by
  rw [isNonnegAux_iff] at hnn; rw [ulSurrogateDenom_def]
  have hcDL := mul_nonneg c.dlMaxPower_pos.le (ant_pos d).le
  exact add_nonneg (add_nonneg (mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (c.betaUL_nonneg m q))
      (gammaUL_nonneg c m l)))
    (mul_nonneg hcDL (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (hnn.2.2.2.2.2.2.2 m i l k)
        (c.betaAP_nonneg m i)) (gammaUL_nonneg c m l)) (gammaDL_nonneg c i k))))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn.2.2.2.2.2.1 m l) (gammaUL_nonneg c m l))

/-- Auxiliary chain bounds: under `0 ≤ x.alpha`, `ulSurrogateNum ≤ √(ulSignalNum)`,
`ulInterferencePlusNoise ≤ ulSurrogateDenom`, and `ulSurrogateSE ≤ ulSE`. -/
theorem ulSurrogateSE_le_ulSE_of_nonneg_alpha {c : ChannelStatistics d} {x : NAFDVariables d}
    {aux : UplinkAuxVariables d} (hx : IsFeasibleRelaxedBase c x) (hnn : IsNonnegAux aux)
    (haux : IsUplinkAuxFeasible x aux) (halpha : ∀ m l, 0 ≤ x.alpha m l) (l : Fin d.numULUsers) :
    ulSurrogateNum c aux l ≤ Real.sqrt (ulSignalNum c x l) ∧
      ulInterferencePlusNoise c x l ≤ ulSurrogateDenom c aux l ∧
      ulSurrogateSE d c aux l ≤ ulSE d c x l := by
  have hnn0 := hnn; rw [isFeasibleRelaxedBase_iff] at hx
  have hrel := hx.1; rw [isRelaxedMode_iff] at hrel
  rw [isNonnegAux_iff] at hnn; rw [isUplinkAuxFeasible_iff] at haux
  have hbm : ∀ m, 0 ≤ x.b m := fun m ↦ (hrel m).2.1
  have hvar : ∀ q, 0 ≤ x.varsigma q := fun q ↦ (hx.2.2.2.2.2.1 q).1
  have hcUL := mul_nonneg (ant_pos d).le c.ulMaxPower_pos.le
  have hcDL := mul_nonneg c.dlMaxPower_pos.le (ant_pos d).le
  have hterm_num : ∀ m, aux.omegaTilde m l ≤ Real.sqrt (x.b m * x.varsigma l) * x.alpha m l :=
    fun m ↦ le_trans (haux.2.2.1 m l)
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (haux.1 m l)) (halpha m l))
  have hnum : ulSurrogateNum c aux l ≤ Real.sqrt (ulSignalNum c x l) := by
    rw [ulSurrogateNum_def, ulSignalNum_def, Real.sqrt_mul hcUL,
      Real.sqrt_sq (Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (halpha m l)) (gammaUL_nonneg c m l))]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (hterm_num m) (gammaUL_nonneg c m l)) (Real.sqrt_nonneg _)
  have hhat_sq : ∀ m q, x.b m * x.varsigma q * (x.alpha m l) ^ 2 ≤ (aux.omegaHat m l q) ^ 2 := by
    intro m q
    have h1 := Real.sqrt_le_iff.mpr ⟨hnn.2.1 m q, haux.2.1 m q⟩
    have h2 := le_trans (mul_le_mul_of_nonneg_right h1 (halpha m l)) (haux.2.2.2.1 m l q)
    have h3 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (halpha m l)) h2 2
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg (hbm m) (hvar q))] at h3
  have hal_hat : ∀ m, x.b m * (x.alpha m l) ^ 2 ≤ aux.alphaHat m l := fun m ↦
    le_trans (mul_le_mul_of_nonneg_left (haux.2.2.2.2.1 m l) (hbm m)) (haux.2.2.2.2.2.1 m l)
  have heta_hat : ∀ m i k, x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 ≤ aux.etaHat m i l k :=
    fun m i k ↦ by
      have h1 := mul_le_mul (hal_hat m) (haux.2.2.2.2.2.2.1 i k) (sq_nonneg _) (hnn.2.2.2.2.2.1 m l)
      linarith [haux.2.2.2.2.2.2.2 m i l k]
  have hden : ulInterferencePlusNoise c x l ≤ ulSurrogateDenom c aux l := by
    rw [ulInterferencePlusNoise_def, ulSurrogateDenom_def]
    refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_right (hal_hat m) (gammaUL_nonneg c m l))
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun q _ ↦
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hhat_sq m q) (c.betaUL_nonneg m q))
          (gammaUL_nonneg c m l)) c.ulMaxPower_pos.le
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun k _ ↦ ?_) hcDL
      linarith [mul_le_mul_of_nonneg_right (heta_hat m i k) (mul_nonneg
        (mul_nonneg (gammaUL_nonneg c m l) (c.betaAP_nonneg m i)) (gammaDL_nonneg c i k))]
  have hnum_nn : 0 ≤ ulSurrogateNum c aux l := by
    rw [ulSurrogateNum_def]; exact mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn.2.2.1 m l) (gammaUL_nonneg c m l))
  have hsig_nn : 0 ≤ ulSignalNum c x l := by
    rw [ulSignalNum_def]; exact mul_nonneg hcUL (sq_nonneg _)
  have hden_nn := ulInterferencePlusNoise_nonneg c hbm hvar l
  have hsinr : (ulSurrogateNum c aux l) ^ 2 / ulSurrogateDenom c aux l ≤ ulSINR c x l := by
    rw [ulSINR_def]
    by_cases hs0 : ulSurrogateNum c aux l = 0
    · rw [hs0, sq, zero_mul, zero_div]; exact div_nonneg hsig_nn hden_nn
    · have hnum_sq : (ulSurrogateNum c aux l) ^ 2 ≤ ulSignalNum c x l := by
        have hsq := pow_le_pow_left₀ hnum_nn hnum 2; rwa [Real.sq_sqrt hsig_nn] at hsq
      by_cases hden0 : ulInterferencePlusNoise c x l = 0
      · have hzero : ∀ m, x.b m * (x.alpha m l) ^ 2 * gammaUL c m l = 0 := fun m ↦ by
          have hsum0 : ∑ m', x.b m' * (x.alpha m' l) ^ 2 * gammaUL c m' l = 0 := by
            rw [ulInterferencePlusNoise_def] at hden0
            have ha1 := mul_nonneg c.ulMaxPower_pos.le
              (Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
                Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ mul_nonneg (mul_nonneg (mul_nonneg
                  (mul_nonneg (hbm m) (hvar q)) (sq_nonneg (x.alpha m l))) (c.betaUL_nonneg m q))
                  (gammaUL_nonneg c m l))
            have ha2 := mul_nonneg hcDL (Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
              Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
                Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ mul_nonneg (mul_nonneg (mul_nonneg
                  (mul_nonneg (mul_nonneg (hbm m) (sq_nonneg (x.theta i k)))
                    (sq_nonneg (x.alpha m l))) (gammaUL_nonneg c m l)) (c.betaAP_nonneg m i))
                  (gammaDL_nonneg c i k))
            have ha3 := Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
              mul_nonneg (mul_nonneg (hbm m) (sq_nonneg (x.alpha m l))) (gammaUL_nonneg c m l)
            linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ ↦
            mul_nonneg (mul_nonneg (hbm m') (sq_nonneg _)) (gammaUL_nonneg c m' l))).mp hsum0 m
            (Finset.mem_univ m)
        have hsurr0 : ulSurrogateNum c aux l = 0 := by
          rw [ulSurrogateNum_def]
          rw [Finset.sum_eq_zero fun m _ ↦ by
            rcases mul_eq_zero.mp (hzero m) with hba | hg
            · have hle : aux.omegaTilde m l ≤ 0 := (hterm_num m).trans_eq <| by
                rcases mul_eq_zero.mp hba with hb0 | ha0
                · simp [hb0]
                · simp [sq_eq_zero_iff.mp ha0]
              rw [le_antisymm hle (hnn.2.2.1 m l), zero_mul]
            · simp [hg], mul_zero]
        exact absurd hsurr0 hs0
      · exact div_le_div₀ hsig_nn hnum_sq (lt_of_le_of_ne hden_nn (Ne.symm hden0)) hden
  refine ⟨hnum, hden, ?_⟩
  rw [ulSurrogateSE_def, ulSE_def]
  exact mul_le_mul_of_nonneg_left
    (logb_two_le_logb_two (div_nonneg (sq_nonneg _) (ulSurrogateDenom_nonneg c hnn0 l)) hsinr)
    (prelogFactor_pos d).le

/-- Positive-part `alpha` lift: any `IsFeasibleSERelax` point induces a relaxed point with
`0 ≤ alpha`, unchanged `dlSE`, `ulSurrogateSE ≤ ulSE`, and the same mode penalty. -/
theorem exists_nonneg_alpha_lift_of_isFeasibleSERelax {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {p : SEPenaltyPoint d}
    (hp : IsFeasibleSERelax d c sUL sDL p) :
    ∃ xPos : NAFDVariables d, IsFeasibleRelaxedBase c xPos ∧
      xPos.a = p.x.a ∧ xPos.b = p.x.b ∧ modePenalty xPos = modePenalty p.x ∧
      (∀ m l, 0 ≤ xPos.alpha m l) ∧ (∀ k, dlSE d c xPos k = dlSE d c p.x k) ∧
      (∀ l, ulSurrogateSE d c p.aux l ≤ ulSE d c xPos l) := by
  rw [isFeasibleSERelax_iff] at hp; obtain ⟨hrelB, hnn, haux, _⟩ := hp
  have hnn0 := hnn; rw [isFeasibleRelaxedBase_iff] at hrelB
  rw [isNonnegAux_iff] at hnn; rw [isUplinkAuxFeasible_iff] at haux
  let xPos : NAFDVariables d := { p.x with alpha := fun m l ↦ max 0 (p.x.alpha m l) }
  have hrelPos : IsRelaxedMode xPos := by
    have h1 := hrelB.1; rw [isRelaxedMode_iff] at h1 ⊢; exact h1
  have hal_sq : ∀ m l, |xPos.alpha m l| ^ 2 ≤ 1 := fun m l ↦ by
    dsimp [xPos]; rcases le_total 0 (p.x.alpha m l) with h | h
    · rw [max_eq_right h]; exact hrelB.2.2.2.2.2.2 m l
    · rw [max_eq_left h]; norm_num
  have hxPos : IsFeasibleRelaxedBase c xPos := (isFeasibleRelaxedBase_iff c xPos).mpr
    ⟨hrelPos, hrelB.2.1, hrelB.2.2.1, hrelB.2.2.2.1, hrelB.2.2.2.2.1, hrelB.2.2.2.2.2.1, hal_sq⟩
  have hauxPos : IsUplinkAuxFeasible xPos p.aux := (isUplinkAuxFeasible_iff xPos p.aux).mpr
    ⟨haux.1, haux.2.1,
      fun m l ↦ by
        dsimp [xPos]; exact le_trans (haux.2.2.1 m l)
          (mul_le_mul_of_nonneg_left (le_max_right 0 (p.x.alpha m l)) (hnn.1 m l)),
      fun m l q ↦ by
        dsimp [xPos]; rcases le_total 0 (p.x.alpha m l) with h | h
        · rw [max_eq_right h]; exact haux.2.2.2.1 m l q
        · rw [max_eq_left h, mul_zero]; exact hnn.2.2.2.1 m l q,
      fun m l ↦ by
        dsimp [xPos]; rcases le_total 0 (p.x.alpha m l) with h | h
        · rw [max_eq_right h]; exact haux.2.2.2.2.1 m l
        · rw [max_eq_left h]; norm_num; exact hnn.2.2.2.2.1 m l,
      haux.2.2.2.2.2.1, haux.2.2.2.2.2.2.1, haux.2.2.2.2.2.2.2⟩
  refine ⟨xPos, hxPos, rfl, rfl, by rw [modePenalty_def, modePenalty_def],
    fun _ _ ↦ le_max_left _ _, fun k ↦ by
      rw [dlSE_def, dlSE_def, dlSINR_def, dlSINR_def, dlSignalStrength_def, dlSignalStrength_def,
        dlInterferencePlusNoise_def, dlInterferencePlusNoise_def],
    fun l ↦ (ulSurrogateSE_le_ulSE_of_nonneg_alpha hxPos hnn0 hauxPos
      (fun _ _ ↦ le_max_left _ _) l).2.2⟩

/-- Canonical lift from `IsFeasibleSE` to `IsFeasibleSEBinary` via `|alpha|` and
`canonicalUplinkAux`. -/
theorem canonicalUplinkAux_isFeasibleSEBinary {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {x : NAFDVariables d}
    (hx : IsFeasibleSE d c sUL sDL x) :
    ∃ p : SEPenaltyPoint d, IsFeasibleSEBinary d c sUL sDL p ∧
      -(∑ l, p.qUL l) - (∑ k, p.qDL k) ≤ -sumSE d c x := by
  rw [isFeasibleSE_iff] at hx; obtain ⟨hbin0, hbase, hqU, hqD⟩ := hx
  rw [isFeasibleBase_iff] at hbase
  let xAbs : NAFDVariables d := { x with alpha := fun m l ↦ |x.alpha m l| }
  have hbin : IsBinaryMode xAbs := by rw [isBinaryMode_iff] at hbin0 ⊢; exact hbin0
  have hbAbs : IsFeasibleBase c xAbs := (isFeasibleBase_iff c xAbs).mpr
    ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
      fun m l ↦ by simpa [xAbs] using hbase.2.2.2.2.2 m l⟩
  have hrel := isBinaryMode_isRelaxedMode hbin; rw [isRelaxedMode_iff] at hrel
  have hbm : ∀ m, 0 ≤ xAbs.b m := fun m ↦ (hrel m).2.1
  have hvar : ∀ q, 0 ≤ xAbs.varsigma q := fun q ↦ (hbase.2.2.2.2.1 q).1
  have hcUL := mul_nonneg (ant_pos d).le c.ulMaxPower_pos.le
  have hden_eq_all : ∀ l, ulInterferencePlusNoise c xAbs l = ulInterferencePlusNoise c x l :=
    fun l ↦ by simp only [ulInterferencePlusNoise_def, xAbs, sq_abs]
  have hul_le : ∀ l, ulSE d c x l ≤ ulSE d c xAbs l := fun l ↦ by
    rw [ulSE_def, ulSE_def]
    refine mul_le_mul_of_nonneg_left (logb_two_le_logb_two ?_ ?_) (prelogFactor_pos d).le
    · rw [ulSINR_def, ← hden_eq_all l]
      exact div_nonneg (by rw [ulSignalNum_def]; exact mul_nonneg hcUL (sq_nonneg _))
        (ulInterferencePlusNoise_nonneg c hbm hvar l)
    · rw [ulSINR_def, ulSINR_def, ← hden_eq_all l]
      refine div_le_div_of_nonneg_right ?_ (ulInterferencePlusNoise_nonneg c hbm hvar l)
      rw [ulSignalNum_def, ulSignalNum_def]
      refine mul_le_mul_of_nonneg_left ?_ hcUL
      have habs : |∑ m, Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l| ≤
          ∑ m, Real.sqrt (xAbs.b m * xAbs.varsigma l) * xAbs.alpha m l * gammaUL c m l :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun m _ ↦ by
          dsimp [xAbs]; rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (gammaUL_nonneg c m l)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at hsq
  have haux_nn : IsNonnegAux (canonicalUplinkAux xAbs) := by
    rw [isNonnegAux_iff]
    refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ ↦ ?_,
      fun _ _ ↦ ?_, fun m _ ↦ ?_, fun _ _ ↦ ?_, fun m _ _ _ ↦ ?_⟩
    · simp only [canonicalUplinkAux_omega]; exact Real.sqrt_nonneg _
    · simp only [canonicalUplinkAux_omegaBar]; exact Real.sqrt_nonneg _
    · simp only [canonicalUplinkAux_omegaTilde, xAbs]
      exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    · simp only [canonicalUplinkAux_omegaHat, xAbs]
      exact mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    · simp only [canonicalUplinkAux_alphaTilde]; exact sq_nonneg _
    · simp only [canonicalUplinkAux_alphaHat]; exact mul_nonneg (hbm m) (sq_nonneg _)
    · simp only [canonicalUplinkAux_etaBar]; exact sq_nonneg _
    · simp only [canonicalUplinkAux_etaHat]
      exact mul_nonneg (mul_nonneg (hbm m) (sq_nonneg _)) (sq_nonneg _)
  have haux_feas : IsUplinkAuxFeasible xAbs (canonicalUplinkAux xAbs) := by
    rw [isUplinkAuxFeasible_iff]
    refine ⟨fun m l ↦ ?_, fun m q ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ ↦ ?_,
      fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ _ _ ↦ ?_⟩
    · simp only [canonicalUplinkAux_omega]; exact (Real.sq_sqrt (mul_nonneg (hbm m) (hvar l))).le
    · simp only [canonicalUplinkAux_omegaBar]; exact (Real.sq_sqrt (mul_nonneg (hbm m) (hvar q))).ge
    · simp only [canonicalUplinkAux_omega, canonicalUplinkAux_omegaTilde]; exact le_rfl
    · simp only [canonicalUplinkAux_omegaBar, canonicalUplinkAux_omegaHat]; exact le_rfl
    · simp only [canonicalUplinkAux_alphaTilde]; exact le_rfl
    · simp only [canonicalUplinkAux_alphaTilde, canonicalUplinkAux_alphaHat]; exact le_rfl
    · simp only [canonicalUplinkAux_etaBar]; exact le_rfl
    · simp only [canonicalUplinkAux_alphaHat, canonicalUplinkAux_etaBar, canonicalUplinkAux_etaHat]
      exact le_rfl
  have hsurr_eq : ∀ l, ulSurrogateSE d c (canonicalUplinkAux xAbs) l = ulSE d c xAbs l := fun l ↦ by
    rw [ulSurrogateSE_def, ulSE_def, ulSINR_def]
    have hn : (ulSurrogateNum c (canonicalUplinkAux xAbs) l) ^ 2 = ulSignalNum c xAbs l := by
      simp only [ulSurrogateNum_def, canonicalUplinkAux_omegaTilde, ulSignalNum_def, mul_pow,
        Real.sq_sqrt hcUL]
    have hd : ulSurrogateDenom c (canonicalUplinkAux xAbs) l =
        ulInterferencePlusNoise c xAbs l := by
      simp only [ulSurrogateDenom_def, canonicalUplinkAux_omegaHat, canonicalUplinkAux_etaHat,
        canonicalUplinkAux_alphaHat, ulInterferencePlusNoise_def]
      have hs1 : (∑ m, ∑ q, (Real.sqrt (xAbs.b m * xAbs.varsigma q) * xAbs.alpha m l) ^ 2 *
            c.betaUL m q * gammaUL c m l) =
          ∑ m, ∑ q, xAbs.b m * xAbs.varsigma q * (xAbs.alpha m l) ^ 2 *
            c.betaUL m q * gammaUL c m l :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (hbm m) (hvar q))]
      have hs2 : (∑ m, ∑ i, ∑ k, xAbs.b m * (xAbs.alpha m l) ^ 2 * (xAbs.theta i k) ^ 2 *
            c.betaAP m i * gammaUL c m l * gammaDL c i k) =
          ∑ m, ∑ i, ∑ k, xAbs.b m * (xAbs.theta i k) ^ 2 * (xAbs.alpha m l) ^ 2 *
            gammaUL c m l * c.betaAP m i * gammaDL c i k :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs1, hs2]
    rw [hn, hd]
  have hdl_eq : ∀ k, dlSE d c xAbs k = dlSE d c x k := fun k ↦ by
    rw [dlSE_def, dlSE_def, dlSINR_def, dlSINR_def, dlSignalStrength_def, dlSignalStrength_def,
      dlInterferencePlusNoise_def, dlInterferencePlusNoise_def]
  let p : SEPenaltyPoint d := ⟨xAbs, ulSE d c xAbs, dlSE d c xAbs, canonicalUplinkAux xAbs⟩
  refine ⟨p, (isFeasibleSEBinary_iff d c sUL sDL p).mpr
    ⟨(isFeasibleSERelax_iff d c sUL sDL p).mpr
      ⟨isFeasibleBase_to_isFeasibleRelaxedBase hbin hbAbs, haux_nn, haux_feas,
        fun l ↦ (hsurr_eq l).ge, fun l ↦ le_trans (hqU l) (hul_le l),
        fun _ ↦ le_rfl, fun k ↦ (hqD k).trans_eq (hdl_eq k).symm⟩,
      (modePenalty_nonpos_iff_isBinaryMode (isBinaryMode_isRelaxedMode hbin)).mpr hbin⟩, ?_⟩
  simp only [p, sumSE_def]
  have hsDL : ∑ k, dlSE d c xAbs k = ∑ k, dlSE d c x k := Finset.sum_congr rfl fun k _ ↦ hdl_eq k
  have hsUL : ∑ l, ulSE d c x l ≤ ∑ l, ulSE d c xAbs l := Finset.sum_le_sum fun l _ ↦ hul_le l
  linarith

/-- Global upper bounds on `dlSE` and `ulSurrogateSE` on `IsFeasibleSERelax`, yielding `BddBelow`
for `sePenaltyLagrangian` whenever `0 ≤ lam`. -/
theorem bddBelow_sePenaltyLagrangian_isFeasibleSERelax {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow ((sePenaltyLagrangian d lam) '' {p | IsFeasibleSERelax d c sUL sDL p}) := by
  have hN := ant_pos d; have hM := ap_pos d
  let bDL : ℝ := ∑ k, prelogFactor d *
    Real.logb 2 (1 + (d.numAntennas : ℝ) * c.dlMaxPower * (d.numAPs : ℝ) * ∑ m, gammaDL c m k)
  let bUL : ℝ := ∑ l, prelogFactor d *
    Real.logb 2 (1 + (d.numAntennas : ℝ) * c.ulMaxPower * (d.numAPs : ℝ) * ∑ m, gammaUL c m l)
  refine ⟨-(bUL + bDL), ?_⟩
  rintro _ ⟨p, hp0, rfl⟩
  have hp := (isFeasibleSERelax_iff d c sUL sDL p).mp hp0
  obtain ⟨hrelB, _, _, hqU_le, _, hqD_le, _⟩ := hp
  rw [isFeasibleRelaxedBase_iff] at hrelB; have hrel := hrelB.1; rw [isRelaxedMode_iff] at hrel
  rw [sePenaltyLagrangian_def]
  have hpen : 0 ≤ lam * modePenalty p.x :=
    mul_nonneg hlam (modePenalty_nonneg_of_isRelaxedMode hrelB.1)
  have hdl_le : ∀ k, p.qDL k ≤ prelogFactor d * Real.logb 2
      (1 + (d.numAntennas : ℝ) * c.dlMaxPower * (d.numAPs : ℝ) * ∑ m, gammaDL c m k) := fun k ↦ by
    refine le_trans (hqD_le k) ?_; rw [dlSE_def]
    refine mul_le_mul_of_nonneg_left (logb_two_le_logb_two ?_ ?_) (prelogFactor_pos d).le
    · rw [dlSINR_def]; exact div_nonneg (sq_nonneg _)
        (dlInterferencePlusNoise_pos c p.x (fun l ↦ (hrelB.2.2.2.2.2.1 l).1) k).le
    · rw [dlSINR_def]
      have hden1 : 1 ≤ dlInterferencePlusNoise c p.x k := by
        rw [dlInterferencePlusNoise_def]
        have ha := mul_nonneg (mul_nonneg c.dlMaxPower_pos.le hN.le)
          (Finset.sum_nonneg fun k' (_ : k' ∈ Finset.univ) ↦
            Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
              mul_nonneg (mul_nonneg (sq_nonneg (p.x.theta m k')) (c.betaDL_nonneg m k))
                (gammaDL_nonneg c m k'))
        have hb := mul_nonneg c.ulMaxPower_pos.le
          (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦
            mul_nonneg (hrelB.2.2.2.2.2.1 l).1 (c.betaDU_nonneg k l))
        linarith
      refine (div_le_self (sq_nonneg _) hden1).trans ?_
      rw [dlSignalStrength_def, mul_pow, mul_pow, Real.sq_sqrt c.dlMaxPower_pos.le]
      have hcs : (∑ m : Fin d.numAPs, p.x.theta m k * gammaDL c m k) ^ 2 ≤
          (d.numAPs : ℝ) * ∑ m : Fin d.numAPs, (p.x.theta m k * gammaDL c m k) ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq
          (s := Finset.univ) (f := fun m : Fin d.numAPs ↦ p.x.theta m k * gammaDL c m k)
      have hterm : ∀ m, (d.numAntennas : ℝ) * (p.x.theta m k * gammaDL c m k) ^ 2 ≤
          gammaDL c m k := fun m ↦ by
        have h2 := (hrelB.2.2.2.1 m k).trans (hrel m).1.2
        calc (d.numAntennas : ℝ) * (p.x.theta m k * gammaDL c m k) ^ 2
            = gammaDL c m k * ((d.numAntennas : ℝ) * gammaDL c m k * (p.x.theta m k) ^ 2) := by
              ring
          _ ≤ gammaDL c m k * 1 := mul_le_mul_of_nonneg_left h2 (gammaDL_nonneg c m k)
          _ = gammaDL c m k := mul_one _
      calc (d.numAntennas : ℝ) ^ 2 * c.dlMaxPower * (∑ m, p.x.theta m k * gammaDL c m k) ^ 2
          ≤ (d.numAntennas : ℝ) ^ 2 * c.dlMaxPower *
              ((d.numAPs : ℝ) * ∑ m, (p.x.theta m k * gammaDL c m k) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (mul_nonneg (sq_nonneg _) c.dlMaxPower_pos.le)
        _ = (d.numAntennas : ℝ) * c.dlMaxPower * (d.numAPs : ℝ) *
              ((d.numAntennas : ℝ) * ∑ m, (p.x.theta m k * gammaDL c m k) ^ 2) := by ring
        _ = (d.numAntennas : ℝ) * c.dlMaxPower * (d.numAPs : ℝ) *
              ∑ m, (d.numAntennas : ℝ) * (p.x.theta m k * gammaDL c m k) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (d.numAntennas : ℝ) * c.dlMaxPower * (d.numAPs : ℝ) * ∑ m, gammaDL c m k :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ hterm m)
              (mul_nonneg (mul_nonneg hN.le c.dlMaxPower_pos.le) hM.le)
  obtain ⟨xPos, hxPos, _, _, _, _, _, hul_pos⟩ := exists_nonneg_alpha_lift_of_isFeasibleSERelax hp0
  rw [isFeasibleRelaxedBase_iff] at hxPos
  have hrelP := hxPos.1; rw [isRelaxedMode_iff] at hrelP
  have hbm : ∀ m, 0 ≤ xPos.b m := fun m ↦ (hrelP m).2.1
  have hvar : ∀ q, 0 ≤ xPos.varsigma q := fun q ↦ (hxPos.2.2.2.2.2.1 q).1
  have hcUL := mul_nonneg hN.le c.ulMaxPower_pos.le
  have hul_le : ∀ l, p.qUL l ≤ prelogFactor d * Real.logb 2
      (1 + (d.numAntennas : ℝ) * c.ulMaxPower * (d.numAPs : ℝ) * ∑ m, gammaUL c m l) := fun l ↦ by
    refine le_trans (hqU_le l) (le_trans (hul_pos l) ?_); rw [ulSE_def]
    refine mul_le_mul_of_nonneg_left (logb_two_le_logb_two ?_ ?_) (prelogFactor_pos d).le
    · rw [ulSINR_def, ulSignalNum_def]
      exact div_nonneg (mul_nonneg hcUL (sq_nonneg _))
        (ulInterferencePlusNoise_nonneg c hbm hvar l)
    · rw [ulSINR_def]
      by_cases hd0 : ulInterferencePlusNoise c xPos l = 0
      · rw [hd0, div_zero]; exact mul_nonneg (mul_nonneg hcUL hM.le)
          (Finset.sum_nonneg fun m _ ↦ gammaUL_nonneg c m l)
      · have hd_pos := lt_of_le_of_ne (ulInterferencePlusNoise_nonneg c hbm hvar l) (Ne.symm hd0)
        have hden_ge : ∑ m, xPos.b m * (xPos.alpha m l) ^ 2 * gammaUL c m l ≤
            ulInterferencePlusNoise c xPos l := by
          rw [ulInterferencePlusNoise_def]
          have ha1 := mul_nonneg c.ulMaxPower_pos.le
            (Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
              Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ mul_nonneg (mul_nonneg (mul_nonneg
                (mul_nonneg (hbm m) (hvar q)) (sq_nonneg (xPos.alpha m l))) (c.betaUL_nonneg m q))
                (gammaUL_nonneg c m l))
          have ha2 := mul_nonneg (mul_nonneg c.dlMaxPower_pos.le hN.le)
            (Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
              Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
                Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ mul_nonneg (mul_nonneg (mul_nonneg
                  (mul_nonneg (mul_nonneg (hbm m) (sq_nonneg (xPos.theta i k)))
                    (sq_nonneg (xPos.alpha m l))) (gammaUL_nonneg c m l)) (c.betaAP_nonneg m i))
                  (gammaDL_nonneg c i k))
          linarith
        rw [div_le_iff₀ hd_pos]
        rw [ulSignalNum_def]
        have hcs : (∑ m : Fin d.numAPs,
              Real.sqrt (xPos.b m * xPos.varsigma l) * xPos.alpha m l * gammaUL c m l) ^ 2 ≤
            (d.numAPs : ℝ) * ∑ m : Fin d.numAPs,
              (Real.sqrt (xPos.b m * xPos.varsigma l) * xPos.alpha m l * gammaUL c m l) ^ 2 := by
          simpa [Finset.card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq
            (s := Finset.univ) (f := fun m : Fin d.numAPs ↦
              Real.sqrt (xPos.b m * xPos.varsigma l) * xPos.alpha m l * gammaUL c m l)
        have hsum_le : ∑ m,
            (Real.sqrt (xPos.b m * xPos.varsigma l) * xPos.alpha m l * gammaUL c m l) ^ 2 ≤
            (∑ m, gammaUL c m l) * ulInterferencePlusNoise c xPos l := by
          calc ∑ m, (Real.sqrt (xPos.b m * xPos.varsigma l) * xPos.alpha m l * gammaUL c m l) ^ 2
              = ∑ m, xPos.varsigma l * gammaUL c m l *
                  (xPos.b m * (xPos.alpha m l) ^ 2 * gammaUL c m l) :=
                Finset.sum_congr rfl fun m _ ↦ by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (hbm m) (hvar l))]; ring
            _ ≤ ∑ m, (∑ m', gammaUL c m' l) *
                  (xPos.b m * (xPos.alpha m l) ^ 2 * gammaUL c m l) :=
                Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
                  (le_trans (mul_le_of_le_one_left (gammaUL_nonneg c m l) (hxPos.2.2.2.2.2.1 l).2)
                    (Finset.single_le_sum (fun m' _ ↦ gammaUL_nonneg c m' l) (Finset.mem_univ m)))
                  (mul_nonneg (mul_nonneg (hbm m) (sq_nonneg _)) (gammaUL_nonneg c m l))
            _ = (∑ m', gammaUL c m' l) * ∑ m, xPos.b m * (xPos.alpha m l) ^ 2 * gammaUL c m l :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (∑ m', gammaUL c m' l) * ulInterferencePlusNoise c xPos l :=
                mul_le_mul_of_nonneg_left hden_ge
                  (Finset.sum_nonneg fun m' _ ↦ gammaUL_nonneg c m' l)
        calc (d.numAntennas : ℝ) * c.ulMaxPower *
              (∑ m, Real.sqrt (xPos.b m * xPos.varsigma l) * xPos.alpha m l * gammaUL c m l) ^ 2
            ≤ (d.numAntennas : ℝ) * c.ulMaxPower * ((d.numAPs : ℝ) * ∑ m,
                (Real.sqrt (xPos.b m * xPos.varsigma l) * xPos.alpha m l * gammaUL c m l) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs hcUL
          _ ≤ (d.numAntennas : ℝ) * c.ulMaxPower * ((d.numAPs : ℝ) *
                ((∑ m, gammaUL c m l) * ulInterferencePlusNoise c xPos l)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le hM.le) hcUL
          _ = (d.numAntennas : ℝ) * c.ulMaxPower * (d.numAPs : ℝ) * (∑ m, gammaUL c m l) *
                ulInterferencePlusNoise c xPos l := by ring
  linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hul_le l,
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hdl_le k]

/-- Exact equivalence of optimal values across `\eqref{P:SE}`, `\eqref{P:SE:equi}`, and
`\eqref{P:SE:equi:3}`. -/
theorem optimalValue_equivalence_SE {c : ChannelStatistics d}
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    (hFeas : ∃ x, IsFeasibleSE d c sUL sDL x) :
    sInf ((fun t : NAFDVariables d × (Fin d.numULUsers → ℝ) × (Fin d.numDLUsers → ℝ) ↦
        -(∑ l, t.2.1 l) - (∑ k, t.2.2 k)) ''
        {t | IsFeasibleSEEqui d c sUL sDL t.1 t.2.1 t.2.2}) =
      -sSup ((sumSE d c) '' {x | IsFeasibleSE d c sUL sDL x}) ∧
    sInf ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
        {p | IsFeasibleSEBinary d c sUL sDL p}) =
      -sSup ((sumSE d c) '' {x | IsFeasibleSE d c sUL sDL x}) := by
  obtain ⟨x₀, hx₀⟩ := hFeas
  have hBddBin : BddBelow ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
      {p | IsFeasibleSEBinary d c sUL sDL p}) := by
    obtain ⟨B, hB⟩ := bddBelow_sePenaltyLagrangian_isFeasibleSERelax
      (d := d) (c := c) (sUL := sUL) (sDL := sDL) (lam := 0) le_rfl
    refine ⟨B, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have h1 := hB ⟨p, ((isFeasibleSEBinary_iff d c sUL sDL p).mp hp).1, rfl⟩
    rw [sePenaltyLagrangian_def, zero_mul, add_zero] at h1
    exact h1
  have hBin_to_SE : ∀ p, IsFeasibleSEBinary d c sUL sDL p →
      ∃ x, IsFeasibleSE d c sUL sDL x ∧ -sumSE d c x ≤ -(∑ l, p.qUL l) - (∑ k, p.qDL k) := by
    intro p hp; have hpb := (isFeasibleSEBinary_iff d c sUL sDL p).mp hp
    obtain ⟨xPos, hxPos, _, _, hpen_eq, _, hdl_eq, hul_le⟩ :=
      exists_nonneg_alpha_lift_of_isFeasibleSERelax hpb.1
    have hxPosR := (isFeasibleRelaxedBase_iff c xPos).mp hxPos
    have hrel := (isFeasibleSERelax_iff d c sUL sDL p).mp hpb.1
    have hbinPos := (modePenalty_nonpos_iff_isBinaryMode hxPosR.1).mp (hpen_eq.trans_le hpb.2)
    let xClean := zeroOffTheta xPos
    obtain ⟨hbClean, hdlClean, hulClean⟩ := zeroOffTheta_isFeasibleBase hxPos
    have hbinClean : IsBinaryMode xClean := by rw [isBinaryMode_iff] at hbinPos ⊢; exact hbinPos
    refine ⟨xClean, (isFeasibleSE_iff d c sUL sDL xClean).mpr ⟨hbinClean, hbClean,
      fun l ↦ le_trans (hrel.2.2.2.2.1 l) (le_trans (hrel.2.2.2.1 l)
        ((hul_le l).trans_eq (hulClean l).symm)),
      fun k ↦ le_trans (hrel.2.2.2.2.2.2 k) (le_trans (hrel.2.2.2.2.2.1 k)
        ((hdl_eq k).symm.trans (hdlClean k).symm).le)⟩, ?_⟩
    rw [sumSE_def]
    linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
        le_trans (hrel.2.2.2.1 l) ((hul_le l).trans_eq (hulClean l).symm),
      Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
        le_trans (hrel.2.2.2.2.2.1 k) ((hdl_eq k).symm.trans (hdlClean k).symm).le]
  have hBddSup : BddAbove ((sumSE d c) '' {x | IsFeasibleSE d c sUL sDL x}) := by
    obtain ⟨Bbin, hBbin⟩ := hBddBin; refine ⟨-Bbin, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨p, hp, hle⟩ := canonicalUplinkAux_isFeasibleSEBinary hx
    linarith [hBbin ⟨p, hp, rfl⟩]
  have hBddEqui : BddBelow ((fun t : NAFDVariables d × (Fin d.numULUsers → ℝ) ×
        (Fin d.numDLUsers → ℝ) ↦ -(∑ l, t.2.1 l) - (∑ k, t.2.2 k)) ''
        {t | IsFeasibleSEEqui d c sUL sDL t.1 t.2.1 t.2.2}) := by
    obtain ⟨UB, hUB⟩ := hBddSup; refine ⟨-UB, ?_⟩
    rintro _ ⟨⟨x, qU, qD⟩, ht0, rfl⟩
    have ht := (isFeasibleSEEqui_iff d c sUL sDL x qU qD).mp ht0
    have hx : IsFeasibleSE d c sUL sDL x := (isFeasibleSE_iff d c sUL sDL x).mpr
      ⟨ht.1, ht.2.1, fun l ↦ le_trans (ht.2.2.2.1 l) (ht.2.2.1 l),
        fun k ↦ le_trans (ht.2.2.2.2.2 k) (ht.2.2.2.2.1 k)⟩
    have h1 : sumSE d c x ≤ UB := hUB ⟨x, hx, rfl⟩
    have hsU : ∑ l, qU l ≤ ∑ l, ulSE d c x l := Finset.sum_le_sum fun l _ ↦ ht.2.2.1 l
    have hsD : ∑ k, qD k ≤ ∑ k, dlSE d c x k := Finset.sum_le_sum fun k _ ↦ ht.2.2.2.2.1 k
    rw [sumSE_def] at h1; dsimp only; linarith
  obtain ⟨p₀, hp₀, _⟩ := canonicalUplinkAux_isFeasibleSEBinary hx₀
  have hx₀' := (isFeasibleSE_iff d c sUL sDL x₀).mp hx₀
  have ht₀ : IsFeasibleSEEqui d c sUL sDL x₀ (ulSE d c x₀) (dlSE d c x₀) :=
    (isFeasibleSEEqui_iff d c sUL sDL x₀ _ _).mpr
      ⟨hx₀'.1, hx₀'.2.1, fun _ ↦ le_rfl, hx₀'.2.2.1, fun _ ↦ le_rfl, hx₀'.2.2.2⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [le_neg]; refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; have hx' := (isFeasibleSE_iff d c sUL sDL x).mp hx
    have ht : IsFeasibleSEEqui d c sUL sDL x (ulSE d c x) (dlSE d c x) :=
      (isFeasibleSEEqui_iff d c sUL sDL x _ _).mpr
        ⟨hx'.1, hx'.2.1, fun _ ↦ le_rfl, hx'.2.2.1, fun _ ↦ le_rfl, hx'.2.2.2⟩
    have hle := csInf_le hBddEqui ⟨⟨x, ulSE d c x, dlSE d c x⟩, ht, rfl⟩
    rw [sumSE_def]; linarith
  · refine le_csInf ⟨_, ⟨⟨x₀, ulSE d c x₀, dlSE d c x₀⟩, ht₀, rfl⟩⟩ ?_
    rintro _ ⟨⟨x, qU, qD⟩, ht0, rfl⟩
    have ht := (isFeasibleSEEqui_iff d c sUL sDL x qU qD).mp ht0
    have hx : IsFeasibleSE d c sUL sDL x := (isFeasibleSE_iff d c sUL sDL x).mpr
      ⟨ht.1, ht.2.1, fun l ↦ le_trans (ht.2.2.2.1 l) (ht.2.2.1 l),
        fun k ↦ le_trans (ht.2.2.2.2.2 k) (ht.2.2.2.2.1 k)⟩
    have hs := le_csSup hBddSup ⟨x, hx, rfl⟩
    have hsU : ∑ l, qU l ≤ ∑ l, ulSE d c x l := Finset.sum_le_sum fun l _ ↦ ht.2.2.1 l
    have hsD : ∑ k, qD k ≤ ∑ k, dlSE d c x k := Finset.sum_le_sum fun k _ ↦ ht.2.2.2.2.1 k
    rw [sumSE_def] at hs; dsimp only; linarith
  · rw [le_neg]; refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨p, hp, hle⟩ := canonicalUplinkAux_isFeasibleSEBinary hx
    linarith [csInf_le hBddBin ⟨p, hp, rfl⟩]
  · refine le_csInf ⟨_, ⟨p₀, hp₀, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩; obtain ⟨x, hx, hle⟩ := hBin_to_SE p hp
    linarith [le_csSup hBddSup ⟨x, hx, rfl⟩]

end Equivalences

/-! ### 2. Coordinate Vector Space `ιSE d` and Compactness of `IsFeasibleSERelaxCompact` -/

/-- Coordinate index type for primary NAFD variables `(a, b, theta, varsigma, alpha)`. -/
abbrev ιNAFD (d : CellFreeDimensions) : Type :=
  Fin d.numAPs ⊕ Fin d.numAPs ⊕ (Fin d.numAPs × Fin d.numDLUsers) ⊕ Fin d.numULUsers ⊕
    (Fin d.numAPs × Fin d.numULUsers)

/-- Coordinate index type for uplink auxiliary variables `UplinkAuxVariables d`. -/
abbrev ιUplinkAux (d : CellFreeDimensions) : Type :=
  (Fin d.numAPs × Fin d.numULUsers) ⊕ (Fin d.numAPs × Fin d.numULUsers) ⊕
    (Fin d.numAPs × Fin d.numULUsers) ⊕
    (Fin d.numAPs × Fin d.numULUsers × Fin d.numULUsers) ⊕
    (Fin d.numAPs × Fin d.numULUsers) ⊕ (Fin d.numAPs × Fin d.numULUsers) ⊕
    (Fin d.numAPs × Fin d.numDLUsers) ⊕
    (Fin d.numAPs × Fin d.numAPs × Fin d.numULUsers × Fin d.numDLUsers)

/-- Finite coordinate index type for `SEPenaltyPoint d`, equipping `ιSE d → ℝ` with canonical
finite-dimensional Banach space structure. -/
abbrev ιSE (d : CellFreeDimensions) : Type :=
  ιNAFD d ⊕ Fin d.numULUsers ⊕ Fin d.numDLUsers ⊕ ιUplinkAux d

/-- Coordinate map from `SEPenaltyPoint d` into the normed space `ιSE d → ℝ`. -/
def toSEVec {d : CellFreeDimensions} (p : SEPenaltyPoint d) : ιSE d → ℝ
  | Sum.inl (Sum.inl m) => p.x.a m
  | Sum.inl (Sum.inr (Sum.inl m)) => p.x.b m
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl (m, k)))) => p.x.theta m k
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) => p.x.varsigma l
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, l))))) => p.x.alpha m l
  | Sum.inr (Sum.inl l) => p.qUL l
  | Sum.inr (Sum.inr (Sum.inl k)) => p.qDL k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l)))) => p.aux.omega m l
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, q))))) => p.aux.omegaBar m q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l)))))) => p.aux.omegaTilde m l
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l, q))))))) =>
      p.aux.omegaHat m l q
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l)))))))) =>
      p.aux.alphaTilde m l
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (m, l))))))))) => p.aux.alphaHat m l
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (i, k)))))))))) => p.aux.etaBar i k
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (m, i, l, k)))))))))) => p.aux.etaHat m i l k

/-- Inverse coordinate map reconstructing `SEPenaltyPoint d` from `ιSE d → ℝ`. -/
def fromSEVec {d : CellFreeDimensions} (v : ιSE d → ℝ) : SEPenaltyPoint d where
  x :=
    { a := fun m ↦ v (Sum.inl (Sum.inl m))
      b := fun m ↦ v (Sum.inl (Sum.inr (Sum.inl m)))
      theta := fun m k ↦ v (Sum.inl (Sum.inr (Sum.inr (Sum.inl (m, k)))))
      varsigma := fun l ↦ v (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))))
      alpha := fun m l ↦ v (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, l)))))) }
  qUL := fun l ↦ v (Sum.inr (Sum.inl l))
  qDL := fun k ↦ v (Sum.inr (Sum.inr (Sum.inl k)))
  aux :=
    { omega := fun m l ↦ v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l)))))
      omegaBar := fun m q ↦ v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, q))))))
      omegaTilde := fun m l ↦ v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l)))))))
      omegaHat := fun m l q ↦
        v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l, q))))))))
      alphaTilde := fun m l ↦
        v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l)))))))))
      alphaHat := fun m l ↦ v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inl (m, l))))))))))
      etaBar := fun i k ↦ v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inl (i, k)))))))))))
      etaHat := fun m i l k ↦ v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr (Sum.inr (Sum.inr (m, i, l, k))))))))))) }

section VecAPI
variable {d : CellFreeDimensions}

@[simp] theorem fromSEVec_toSEVec (p : SEPenaltyPoint d) : fromSEVec (toSEVec p) = p := by
  cases p; rename_i x qU qD aux; cases x; cases aux; rfl

@[simp] theorem toSEVec_fromSEVec (v : ιSE d → ℝ) : toSEVec (fromSEVec v) = v := by
  ext idx
  rcases idx with (m | m | ⟨m, k⟩ | l | ⟨m, l⟩) | l | k |
    (⟨m, l⟩ | ⟨m, q⟩ | ⟨m, l⟩ | ⟨m, l, q⟩ | ⟨m, l⟩ | ⟨m, l⟩ | ⟨i, k⟩ | ⟨m, i, l, k⟩) <;> rfl

/-- Equivalence `SEPenaltyPoint d ≃ (ιSE d → ℝ)`. -/
def seVecEquiv (d : CellFreeDimensions) : SEPenaltyPoint d ≃ (ιSE d → ℝ) where
  toFun := toSEVec
  invFun := fromSEVec
  left_inv := fromSEVec_toSEVec
  right_inv := toSEVec_fromSEVec

@[simp] theorem seVecEquiv_apply (p : SEPenaltyPoint d) : seVecEquiv d p = toSEVec p := by rfl
@[simp] theorem seVecEquiv_symm_apply (v : ιSE d → ℝ) : (seVecEquiv d).symm v = fromSEVec v := by
  rfl

-- Coordinate simp lemmas for `fromSEVec` (used across continuity, convexity, and calculus proofs).
@[simp] theorem fromSEVec_a (v : ιSE d → ℝ) (m : Fin d.numAPs) :
    (fromSEVec v).x.a m = v (Sum.inl (Sum.inl m)) := by rfl
@[simp] theorem fromSEVec_b (v : ιSE d → ℝ) (m : Fin d.numAPs) :
    (fromSEVec v).x.b m = v (Sum.inl (Sum.inr (Sum.inl m))) := by rfl
@[simp] theorem fromSEVec_theta (v : ιSE d → ℝ) (m : Fin d.numAPs) (k : Fin d.numDLUsers) :
    (fromSEVec v).x.theta m k = v (Sum.inl (Sum.inr (Sum.inr (Sum.inl (m, k))))) := by rfl
@[simp] theorem fromSEVec_varsigma (v : ιSE d → ℝ) (l : Fin d.numULUsers) :
    (fromSEVec v).x.varsigma l = v (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))) := by rfl
@[simp] theorem fromSEVec_alpha (v : ιSE d → ℝ) (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    (fromSEVec v).x.alpha m l = v (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, l)))))) := by
  rfl
@[simp] theorem fromSEVec_qUL (v : ιSE d → ℝ) (l : Fin d.numULUsers) :
    (fromSEVec v).qUL l = v (Sum.inr (Sum.inl l)) := by rfl
@[simp] theorem fromSEVec_qDL (v : ιSE d → ℝ) (k : Fin d.numDLUsers) :
    (fromSEVec v).qDL k = v (Sum.inr (Sum.inr (Sum.inl k))) := by rfl
@[simp] theorem fromSEVec_omega (v : ιSE d → ℝ) (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    (fromSEVec v).aux.omega m l = v (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l))))) := by rfl
@[simp] theorem fromSEVec_omegaBar (v : ιSE d → ℝ) (m : Fin d.numAPs) (q : Fin d.numULUsers) :
    (fromSEVec v).aux.omegaBar m q =
      v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, q)))))) := by rfl
@[simp] theorem fromSEVec_omegaTilde (v : ιSE d → ℝ) (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    (fromSEVec v).aux.omegaTilde m l =
      v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l))))))) := by rfl
@[simp] theorem fromSEVec_omegaHat (v : ιSE d → ℝ) (m : Fin d.numAPs) (l q : Fin d.numULUsers) :
    (fromSEVec v).aux.omegaHat m l q =
      v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l, q)))))))) := by rfl
@[simp] theorem fromSEVec_alphaTilde (v : ιSE d → ℝ) (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    (fromSEVec v).aux.alphaTilde m l =
      v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, l))))))))) := by
  rfl
@[simp] theorem fromSEVec_alphaHat (v : ιSE d → ℝ) (m : Fin d.numAPs) (l : Fin d.numULUsers) :
    (fromSEVec v).aux.alphaHat m l = v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inl (m, l)))))))))) := by rfl
@[simp] theorem fromSEVec_etaBar (v : ιSE d → ℝ) (i : Fin d.numAPs) (k : Fin d.numDLUsers) :
    (fromSEVec v).aux.etaBar i k = v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, k))))))))))) := by rfl
@[simp] theorem fromSEVec_etaHat (v : ιSE d → ℝ) (m i : Fin d.numAPs)
    (l : Fin d.numULUsers) (k : Fin d.numDLUsers) :
    (fromSEVec v).aux.etaHat m i l k = v (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (m, i, l, k))))))))))) := by rfl

private lemma contDiff_coord (idx : ιSE d) : ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ v idx) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιSE d ↦ ℝ) idx).contDiff

/-- Smoothness (`ContDiff ℝ ⊤`) of `dlSignalStrength` in `ιSE d → ℝ`. -/
theorem contDiff_dlSignalStrength (c : ChannelStatistics d) (k : Fin d.numDLUsers) :
    ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ dlSignalStrength c (fromSEVec v).x k) := by
  simp only [dlSignalStrength_def, fromSEVec_theta]
  exact contDiff_const.mul (ContDiff.sum fun m _ ↦ (contDiff_coord _).mul contDiff_const)

/-- Smoothness (`ContDiff ℝ ⊤`) of `dlInterferencePlusNoise` in `ιSE d → ℝ`. -/
theorem contDiff_dlInterferencePlusNoise (c : ChannelStatistics d) (k : Fin d.numDLUsers) :
    ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ dlInterferencePlusNoise c (fromSEVec v).x k) := by
  simp only [dlInterferencePlusNoise_def, fromSEVec_theta, fromSEVec_varsigma]
  exact ((contDiff_const.mul (ContDiff.sum fun k' _ ↦ ContDiff.sum fun m _ ↦
    (((contDiff_coord _).pow 2).mul contDiff_const).mul contDiff_const)).add
    (contDiff_const.mul (ContDiff.sum fun l _ ↦ (contDiff_coord _).mul contDiff_const))).add
    contDiff_const

/-- Smoothness (`ContDiff ℝ ⊤`) of `ulSurrogateNum` in `ιSE d → ℝ`. -/
theorem contDiff_ulSurrogateNum (c : ChannelStatistics d) (l : Fin d.numULUsers) :
    ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ ulSurrogateNum c (fromSEVec v).aux l) := by
  simp only [ulSurrogateNum_def, fromSEVec_omegaTilde]
  exact contDiff_const.mul (ContDiff.sum fun m _ ↦ (contDiff_coord _).mul contDiff_const)

/-- Smoothness (`ContDiff ℝ ⊤`) of `ulSurrogateDenom` in `ιSE d → ℝ`. -/
theorem contDiff_ulSurrogateDenom (c : ChannelStatistics d) (l : Fin d.numULUsers) :
    ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ ulSurrogateDenom c (fromSEVec v).aux l) := by
  simp only [ulSurrogateDenom_def, fromSEVec_omegaHat, fromSEVec_etaHat, fromSEVec_alphaHat]
  exact ((contDiff_const.mul (ContDiff.sum fun m _ ↦ ContDiff.sum fun q _ ↦
    (((contDiff_coord _).pow 2).mul contDiff_const).mul contDiff_const)).add
    (contDiff_const.mul (ContDiff.sum fun m _ ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun k _ ↦
      (((contDiff_coord _).mul contDiff_const).mul contDiff_const).mul contDiff_const))).add
    (ContDiff.sum fun m _ ↦ (contDiff_coord _).mul contDiff_const)

/-- Smoothness (`ContDiff ℝ ⊤`) of `modePenalty` in `ιSE d → ℝ`. -/
theorem contDiff_modePenalty :
    ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ modePenalty (fromSEVec v).x) := by
  simp only [modePenalty_def, fromSEVec_a, fromSEVec_b]
  exact (ContDiff.sum fun m _ ↦ (contDiff_coord _).sub ((contDiff_coord _).pow 2)).add
    (ContDiff.sum fun m _ ↦ (contDiff_coord _).sub ((contDiff_coord _).pow 2))

/-- Smoothness (`ContDiff ℝ ⊤`) of `effectiveCircuitAndTxPower` in `ιSE d → ℝ` (exported for EE). -/
theorem contDiff_effectiveCircuitAndTxPower (c : ChannelStatistics d) (cp : CircuitPowerRates d) :
    ContDiff ℝ ⊤ (fun v : ιSE d → ℝ ↦ effectiveCircuitAndTxPower d c cp (fromSEVec v).x) := by
  simp only [effectiveCircuitAndTxPower_def, fromSEVec_theta, fromSEVec_varsigma, fromSEVec_a,
    fromSEVec_b]
  exact ((((ContDiff.sum fun m _ ↦ contDiff_const.mul (ContDiff.sum fun k _ ↦
    contDiff_const.mul ((contDiff_coord _).pow 2))).add
    (ContDiff.sum fun l _ ↦ contDiff_const.mul (contDiff_coord _))).add contDiff_const).add
    (ContDiff.sum fun m _ ↦ (contDiff_coord _).mul contDiff_const)).add
    (ContDiff.sum fun m _ ↦ (contDiff_coord _).mul contDiff_const)

/-- Exact dimension count of `ιUplinkAux d` when `K_u = K_d = K`. -/
theorem card_ιUplinkAux {d : CellFreeDimensions} {K : ℕ}
    (hKu : d.numULUsers = K) (hKd : d.numDLUsers = K) :
    Fintype.card (ιUplinkAux d) =
      6 * d.numAPs * K + d.numAPs * K ^ 2 + d.numAPs ^ 2 * K ^ 2 := by
  dsimp only [ιUplinkAux]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hKu, hKd]
  ring

/-- Exact dimension count of the coordinate space `ιSE d → ℝ` when `K_d = K_u = K` (note:
`2M + 3K + 8MK + MK^2 + M^2K^2`, whereas `\eqref{sec:SEsolution}` states `9MK` by counting an
extra `MK` term). -/
theorem card_ιSE {d : CellFreeDimensions} {K : ℕ}
    (hKu : d.numULUsers = K) (hKd : d.numDLUsers = K) :
    Fintype.card (ιSE d) =
      2 * d.numAPs + 3 * K + 8 * d.numAPs * K + d.numAPs * K ^ 2 +
        d.numAPs ^ 2 * K ^ 2 := by
  dsimp only [ιSE, ιNAFD, ιUplinkAux]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hKu, hKd]
  ring

end VecAPI

end

end Papers.arxiv_2304_07161
