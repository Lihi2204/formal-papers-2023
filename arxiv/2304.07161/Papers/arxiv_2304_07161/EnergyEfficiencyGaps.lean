module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2304_07161.EnergyEfficiency

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 2 Strong Duality Counterexamples (Unregularized and Compact Finite-λ)

Formalizes the two concrete counterexamples accompanying Proposition 2 of Mohammadi, Vu, Ngo, and
Matthaiou (`arXiv:2304.07161v1`), verified under standard Lean axioms:

1. `exists_strong_duality_gap_ee_unregularized`: without compactification (`\delta \le \Phi_\ell`
   and box bounds), even when `0 < effectiveCircuitPowerFloor d cp`, taking `b_0 = \varepsilon \to
   0^+` keeps the uplink surrogate rate positive and constant while `a_0 = 1 - \varepsilon \to 1`
   achieves the full downlink rate, creating a strict gap `sup_{\lambda \ge 0} inf < p^*` and
   for every `\lambda \ge 0`.
2. `exists_finite_lambda_gap_ee_compact`: even on the compactified domain `IsFeasibleEERelaxCompact`
   where asymptotic strong duality holds (`proposition2_compact_strong_duality`), quadratic penalty
   growth `C(\varepsilon) \le 2\varepsilon^2` paired with linear objective improvement
   `-\Delta t(\varepsilon) \le -c_1 \varepsilon` produces a strict finite-`\lambda` duality gap
   and rules out exact binary minimizers for every `\lambda \ge 0` via
   `Optimization.strict_duality_gap_of_quadratic_penalty_growth`.
-/

public section

namespace Papers.arxiv_2304_07161

open Filter Optimization Topology

noncomputable section

section Helpers

private lemma logb_two_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (1 + x) ≤ Real.logb 2 (1 + y) :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

private lemma nonnegAlphaLiftEE_here {d : CellFreeDimensions} {c : ChannelStatistics d}
    (cp : CircuitPowerRates d) {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    {p : SEPenaltyPoint d} (hp : IsFeasibleSERelax d c sUL sDL p) :
    let xPos : NAFDVariables d := { p.x with alpha := fun m l ↦ max 0 (p.x.alpha m l) }
    IsFeasibleRelaxedBase c xPos ∧ modePenalty xPos = modePenalty p.x ∧
      (∀ k, dlSE d c xPos k = dlSE d c p.x k) ∧
      (∀ l, ulSurrogateSE d c p.aux l ≤ ulSE d c xPos l) ∧
      effectiveCircuitAndTxPower d c cp xPos = effectiveCircuitAndTxPower d c cp p.x := by
  intro xPos; rw [isFeasibleSERelax_iff] at hp; obtain ⟨hrel0, hnn0, haux0, _⟩ := hp
  have hrel := (isFeasibleRelaxedBase_iff c p.x).mp hrel0
  have hnn := (isNonnegAux_iff p.aux).mp hnn0
  have haux := (isUplinkAuxFeasible_iff p.x p.aux).mp haux0
  have hxPos : IsFeasibleRelaxedBase c xPos := (isFeasibleRelaxedBase_iff c xPos).mpr
    ⟨(isRelaxedMode_iff xPos).mpr ((isRelaxedMode_iff p.x).mp hrel.1),
      hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, fun m l ↦ by
        dsimp [xPos]; rcases le_total 0 (p.x.alpha m l) with h | h
        · rw [max_eq_right h]; exact hrel.2.2.2.2.2.2 m l
        · rw [max_eq_left h]; norm_num⟩
  have hauxPos : IsUplinkAuxFeasible xPos p.aux := (isUplinkAuxFeasible_iff xPos p.aux).mpr
    ⟨haux.1, haux.2.1, fun m l ↦ (haux.2.2.1 m l).trans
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
  refine ⟨hxPos, by rw [modePenalty_def, modePenalty_def], fun k ↦ by
      rw [dlSE_def, dlSE_def, dlSINR_def, dlSINR_def, dlSignalStrength_def, dlSignalStrength_def,
        dlInterferencePlusNoise_def, dlInterferencePlusNoise_def],
    fun l ↦ (ulSurrogateSE_le_ulSE_of_nonneg_alpha hxPos hnn0 hauxPos
      (fun _ _ ↦ le_max_left _ _) l).2.2,
    by rw [effectiveCircuitAndTxPower_def, effectiveCircuitAndTxPower_def]⟩

end Helpers

section UnregularizedGap

private abbrev gapDim1 : CellFreeDimensions :=
  ⟨1, 1, 1, 1, 4, 2, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by norm_num, by norm_num⟩

private abbrev gapChan1 : ChannelStatistics gapDim1 :=
  ⟨1 / 2, 1, 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 0,
    by norm_num, by norm_num, by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ rfl⟩

private abbrev gapCP1 : CircuitPowerRates gapDim1 :=
  ⟨fun _ ↦ 1, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 100, fun _ ↦ 0,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num, by norm_num, fun _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩

private lemma gapChan1_eval :
    prelogFactor gapDim1 = 1 / 2 ∧ (∀ m k, gammaDL gapChan1 m k = 1 / 2) ∧
      (∀ m l, gammaUL gapChan1 m l = 1 / 2) ∧ (∀ m l, gapChan1.betaUL m l = 1) ∧
      (∀ k l, gapChan1.betaDU k l = 1) ∧ (∀ m k, gapChan1.betaDL m k = 1) ∧
      (∀ m i, gapChan1.betaAP m i = 0) :=
  ⟨by rw [prelogFactor_def]; norm_num, fun _ _ ↦ by rw [gammaDL_def]; norm_num,
   fun _ _ ↦ by rw [gammaUL_def]; norm_num, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
   fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma gapCP1_floor : effectiveCircuitPowerFloor gapDim1 gapCP1 = 100 := by
  simp [effectiveCircuitPowerFloor_def, fixedUEPower_def, gapCP1]

private lemma gapCP1_power_eq (x : NAFDVariables gapDim1) :
    effectiveCircuitAndTxPower gapDim1 gapChan1 gapCP1 x =
      (1 / 2 : ℝ) * (x.theta 0 0) ^ 2 + x.varsigma 0 + 100 := by
  obtain ⟨_, hgDL, _, _, _, _, _⟩ := gapChan1_eval
  rw [effectiveCircuitAndTxPower_def, fixedUEPower_def]
  simp only [Fin.sum_univ_one, Nat.cast_one, hgDL]; ring

private lemma gap1_unreg_binary_se_bound {p : SEPenaltyPoint gapDim1}
    (hp : IsFeasibleSEBinary gapDim1 gapChan1 (fun _ ↦ 0) (fun _ ↦ 0) p) :
    p.qUL 0 + p.qDL 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (5 / 4) := by
  obtain ⟨hpre, hgDL, hgUL, _, _, _, _⟩ := gapChan1_eval
  have hpB := (isFeasibleSEBinary_iff _ _ _ _ _).mp hp
  have hpR := (isFeasibleSERelax_iff _ _ _ _ _).mp hpB.1
  obtain ⟨xPos, hxPos, _, _, hpen_eq, _, hdl_eq, hul_le⟩ :=
    exists_nonneg_alpha_lift_of_isFeasibleSERelax hpB.1
  have hxPos' := (isFeasibleRelaxedBase_iff _ _).mp hxPos
  have hbinPos := (modePenalty_nonpos_iff_isBinaryMode hxPos'.1).mp (hpen_eq.trans_le hpB.2)
  have hqU_le := (hpR.2.2.2.1 0).trans (hul_le 0)
  have hqD_le := (hpR.2.2.2.2.2.1 0).trans_eq (hdl_eq 0).symm
  have hv_mem := hxPos'.2.2.2.2.2.1 0
  rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num]
  rcases ((isBinaryMode_iff _).mp hbinPos 0).1 with ha0 | ha1
  · have hb1 : xPos.b 0 = 1 := by linarith [hxPos'.2.1 0]
    have hth0 : xPos.theta 0 0 = 0 := by
      have hle := hxPos'.2.2.2.1 0 0; rw [ha0, hgDL] at hle
      have hAnt : (gapDim1.numAntennas : ℝ) = 1 := by norm_num
      rw [hAnt] at hle; exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hdl0 : dlSE gapDim1 gapChan1 xPos 0 = 0 := by
      simp [dlSE_def, dlSINR_def, dlSignalStrength_def, hth0]
    have hul_le_uBin : ulSE gapDim1 gapChan1 xPos 0 ≤
        (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 4) := by
      rw [ulSE_def, hpre, ulSINR_def, ulSignalNum_def, ulInterferencePlusNoise_def]
      simp only [Fin.sum_univ_one, Nat.cast_one, hb1, hgUL, hgDL, one_mul, mul_one, mul_zero,
        zero_mul, add_zero]
      refine mul_le_mul_of_nonneg_left (logb_two_one_add_le (div_nonneg (by positivity)
        (by have := hv_mem.1; positivity)) ?_) (by norm_num)
      by_cases hal0 : xPos.alpha 0 0 = 0
      · simp [hal0]
      · have h0 := hv_mem.1
        rw [div_le_iff₀ (by positivity), mul_pow, mul_pow, Real.sq_sqrt h0]
        nlinarith [sq_nonneg (xPos.alpha 0 0), hv_mem.2]
    linarith
  · have hb0 : xPos.b 0 = 0 := by linarith [hxPos'.2.1 0]
    have hul0 : ulSE gapDim1 gapChan1 xPos 0 = 0 := by
      simp [ulSE_def, ulSINR_def, ulSignalNum_def, hb0]
    have hdl_le_uBin : dlSE gapDim1 gapChan1 xPos 0 ≤
        (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 4) := by
      rw [dlSE_def, hpre]
      refine mul_le_mul_of_nonneg_left (logb_two_one_add_le ?_ ?_) (by norm_num)
      · rw [dlSINR_def]; exact div_nonneg (sq_nonneg _)
          (dlInterferencePlusNoise_pos gapChan1 xPos (fun l ↦ (hxPos'.2.2.2.2.2.1 l).1) 0).le
      · rw [dlSINR_def, dlSignalStrength_def, dlInterferencePlusNoise_def]
        simp only [Fin.sum_univ_one, Nat.cast_one, hgDL, one_mul, mul_one, Real.sqrt_one]
        have hth_sq : (xPos.theta 0 0) ^ 2 ≤ 2 := by
          have hle := hxPos'.2.2.2.2.1 0
          simp only [Fin.sum_univ_one, hgDL, Nat.cast_one, div_one] at hle; linarith
        have h0 := hv_mem.1
        rw [div_le_iff₀ (by positivity), mul_pow]; linarith [hth_sq]
    linarith

private lemma gap1_unreg_ee_binary_bound {p : EEPenaltyPoint gapDim1}
    (hp : IsFeasibleEEBinary gapDim1 gapChan1 gapCP1 (fun _ ↦ 0) (fun _ ↦ 0) p) :
    p.t ≤ ((1 / 2 : ℝ) * Real.logb 2 (5 / 4)) / 100 := by
  have hpB := (isFeasibleEEBinary_iff _ _ _ _ _ _).mp hp
  have hpE := (isFeasibleEERelax_iff _ _ _ _ _ _).mp hpB.1
  have hse_le := gap1_unreg_binary_se_bound ((isFeasibleSEBinary_iff _ _ _ _ _).mpr ⟨hpE.1, hpB.2⟩)
  have hrelB := ((isFeasibleSERelax_iff _ _ _ _ _).mp hpE.1).1
  have hpHat_ge : (100 : ℝ) ≤ p.pHat :=
    gapCP1_floor ▸ (effectiveCircuitAndTxPower_ge_floor gapCP1 hrelB).trans hpE.2.2
  have ht_mul : p.t * p.pHat ≤ (1 / 2 : ℝ) * Real.logb 2 (5 / 4) := by
    have h1 := hpE.2.1; rw [Fin.sum_univ_one, Fin.sum_univ_one] at h1
    change p.t * p.pHat ≤ 1 * p.se.qUL 0 + 1 * p.se.qDL 0 at h1; linarith
  have huBin_nn : 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (5 / 4) :=
    mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by norm_num))
  rcases le_or_gt p.t 0 with ht0 | ht0
  · exact ht0.trans (div_nonneg huBin_nn (by norm_num))
  · exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr (by nlinarith)

private abbrev gap1XBin : NAFDVariables gapDim1 :=
  { a := fun _ ↦ 1, b := fun _ ↦ 0, theta := fun _ _ ↦ Real.sqrt 2,
    varsigma := fun _ ↦ 0, alpha := fun _ _ ↦ 0 }

private abbrev gap1EEPBin : EEPenaltyPoint gapDim1 :=
  canonicalEEPenaltyPoint gapDim1 gapChan1 gapCP1 gap1XBin

private lemma gap1EEPBin_feas :
    IsFeasibleEEBinary gapDim1 gapChan1 gapCP1 (fun _ ↦ 0) (fun _ ↦ 0) gap1EEPBin := by
  obtain ⟨_, hgDL, _, _, _, _, _⟩ := gapChan1_eval
  have hx : IsFeasibleEE gapDim1 gapChan1 (fun _ ↦ 0) (fun _ ↦ 0) gap1XBin :=
    (isFeasibleEE_iff _ _ _ _ _).mpr ((isFeasibleSE_iff _ _ _ _ _).mpr
      ⟨(isBinaryMode_iff _).mpr fun _ ↦ ⟨Or.inr rfl, Or.inl rfl⟩,
       (isFeasibleBase_iff _ _).mpr ⟨fun _ ↦ by norm_num, fun _ _ ↦ Real.sqrt_nonneg _,
         fun _ h _ ↦ by norm_num at h,
         fun _ ↦ by simp [hgDL, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)],
         fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ by norm_num⟩,
       fun l ↦ ulSE_nonneg gapChan1 (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) l,
       fun k ↦ dlSE_nonneg gapChan1 (fun _ ↦ le_rfl) k⟩)
  exact (canonicalEEPenaltyPoint_isFeasibleEEBinary gapCP1 hx (by rw [gapCP1_floor]; norm_num)).1

private abbrev gap1XEps (ε : ℝ) : NAFDVariables gapDim1 :=
  { a := fun _ ↦ 1 - ε, b := fun _ ↦ ε, theta := fun _ _ ↦ Real.sqrt (2 * (1 - ε)),
    varsigma := fun _ ↦ 1, alpha := fun _ _ ↦ 1 }

private abbrev gap1AuxEps (ε : ℝ) : UplinkAuxVariables gapDim1 :=
  { omega := fun _ _ ↦ Real.sqrt ε, omegaBar := fun _ _ ↦ Real.sqrt ε,
    omegaTilde := fun _ _ ↦ Real.sqrt ε, omegaHat := fun _ _ _ ↦ Real.sqrt ε,
    alphaTilde := fun _ _ ↦ 1, alphaHat := fun _ _ ↦ ε,
    etaBar := fun _ _ ↦ 2 * (1 - ε), etaHat := fun _ _ _ _ ↦ 2 * ε * (1 - ε) }

private abbrev gap1PEps (ε : ℝ) : SEPenaltyPoint gapDim1 :=
  ⟨gap1XEps ε, fun _ ↦ (1 / 2 : ℝ) * Real.logb 2 (5 / 4),
    fun k ↦ dlSE gapDim1 gapChan1 (gap1XEps ε) k, gap1AuxEps ε⟩

private abbrev gap1EEPEps (ε : ℝ) : EEPenaltyPoint gapDim1 :=
  ⟨gap1PEps ε,
    ((1 / 2 : ℝ) * Real.logb 2 (5 / 4) + dlSE gapDim1 gapChan1 (gap1XEps ε) 0) / 102, 102⟩

private lemma gap1EEPEps_feas {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsFeasibleEERelax gapDim1 gapChan1 gapCP1 (fun _ ↦ 0) (fun _ ↦ 0) (gap1EEPEps ε) := by
  obtain ⟨hpre, hgDL, hgUL, _, _, _, _⟩ := gapChan1_eval
  have hsq : Real.sqrt (2 * (1 - ε)) ^ 2 = 2 * (1 - ε) := Real.sq_sqrt (by linarith)
  have hεsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
  have hSER : IsFeasibleSERelax gapDim1 gapChan1 (fun _ ↦ 0) (fun _ ↦ 0) (gap1PEps ε) := by
    refine (isFeasibleSERelax_iff _ _ _ _ _).mpr ⟨(isFeasibleRelaxedBase_iff _ _).mpr
      ⟨(isRelaxedMode_iff _).mpr fun _ ↦ ⟨⟨by linarith, by linarith⟩, hε0.le, hε1.le⟩,
        fun _ ↦ by ring, fun _ _ ↦ Real.sqrt_nonneg _,
        fun _ _ ↦ by simp only [Nat.cast_one, one_mul, hgDL, hsq]; linarith,
        fun _ ↦ by simp only [Fin.sum_univ_one, hgDL, Nat.cast_one, div_one, hsq]; linarith,
        fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ by norm_num⟩,
     (isNonnegAux_iff _).mpr ⟨fun _ _ ↦ Real.sqrt_nonneg _, fun _ _ ↦ Real.sqrt_nonneg _,
      fun _ _ ↦ Real.sqrt_nonneg _, fun _ _ _ ↦ Real.sqrt_nonneg _, fun _ _ ↦ zero_le_one,
      fun _ _ ↦ hε0.le, fun _ _ ↦ by dsimp; linarith,
      fun _ _ _ _ ↦ mul_nonneg (by linarith) (by linarith)⟩,
     (isUplinkAuxFeasible_iff _ _).mpr
      ⟨fun _ _ ↦ by simp [hεsq], fun _ _ ↦ by simp [hεsq],
       fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
       fun _ _ ↦ by rw [hsq], fun _ _ _ _ ↦ le_of_eq (by dsimp; ring)⟩,
     fun _ ↦ by
       rw [ulSurrogateSE_def, hpre, ulSurrogateNum_def, ulSurrogateDenom_def]
       simp only [Fin.sum_univ_one, Nat.cast_one, hgUL, hgDL]
       have hN : (Real.sqrt (1 * 1) * (Real.sqrt ε * (1 / 2))) ^ 2 = ε / 4 := by
         rw [mul_one, Real.sqrt_one, one_mul, mul_pow, hεsq]; ring
       have hD : 1 * (Real.sqrt ε ^ 2 * 1 * (1 / 2)) +
           1 * 1 * (2 * ε * (1 - ε) * 0 * (1 / 2) * (1 / 2)) + ε * (1 / 2) = ε := by
         rw [hεsq]; ring
       rw [hN, hD, show (ε / 4) / ε = 1 / 4 from by field_simp,
         show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num],
     fun _ ↦ mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by norm_num)),
     fun _ ↦ le_rfl, fun k ↦ dlSE_nonneg gapChan1 (fun _ ↦ zero_le_one) k⟩
  refine (isFeasibleEERelax_iff _ _ _ _ _ _).mpr ⟨hSER, ?_, ?_⟩
  · simp only [Fin.sum_univ_one, one_mul]; rw [div_mul_cancel₀ _ (by norm_num)]
  · rw [gapCP1_power_eq]; simp only [hsq]; linarith

/-- Concrete counterexample to the unregularized Proposition 2 (`\eqref{P:EE:fullbh:3}` without
compactification), even when `0 < effectiveCircuitPowerFloor d cp`: for all `\lambda \ge 0` (and
`\sup_{\lambda \ge 0}`), there is a strict duality gap because `b_0 = \varepsilon \to 0^+` keeps
`\widetilde{\mathcal{S}}_{\ul,0}` constant while `a_0 = 1 - \varepsilon \to 1` achieves the full
DL rate at bounded total power `102 - \varepsilon \le 102` and vanishing penalty
`modePenalty = 2(\varepsilon - \varepsilon^2) \to 0`. -/
theorem exists_strong_duality_gap_ee_unregularized :
    ∃ (d : CellFreeDimensions) (c : ChannelStatistics d) (cp : CircuitPowerRates d)
      (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ),
      0 < effectiveCircuitPowerFloor d cp ∧
      {p | IsFeasibleEEBinary d c cp sUL sDL p}.Nonempty ∧
      (∀ lam ≥ 0,
        sInf ((eePenaltyLagrangian d lam) '' {p | IsFeasibleEERelax d c cp sUL sDL p}) <
          sInf ((fun p : EEPenaltyPoint d ↦ -p.t) ''
            {p | IsFeasibleEEBinary d c cp sUL sDL p})) ∧
      sSup ((fun lam : ℝ ↦
          sInf ((eePenaltyLagrangian d lam) '' {p | IsFeasibleEERelax d c cp sUL sDL p})) ''
            Set.Ici 0) <
        sInf ((fun p : EEPenaltyPoint d ↦ -p.t) ''
          {p | IsFeasibleEEBinary d c cp sUL sDL p}) := by
  let sUL : Fin gapDim1.numULUsers → ℝ := fun _ ↦ 0
  let sDL : Fin gapDim1.numDLUsers → ℝ := fun _ ↦ 0
  let uBin : ℝ := (1 / 2 : ℝ) * Real.logb 2 (5 / 4)
  let uDL_lim : ℝ := (1 / 2 : ℝ) * Real.logb 2 (7 / 6)
  have hFloor : 0 < effectiveCircuitPowerFloor gapDim1 gapCP1 := by rw [gapCP1_floor]; norm_num
  have hBinInf_ge : -(uBin / 100) ≤ sInf ((fun p : EEPenaltyPoint gapDim1 ↦ -p.t) ''
      {p | IsFeasibleEEBinary gapDim1 gapChan1 gapCP1 sUL sDL p}) :=
    le_csInf ⟨_, ⟨gap1EEPBin, gap1EEPBin_feas, rfl⟩⟩ fun _ ⟨_, hp, hy⟩ ↦
      hy ▸ neg_le_neg (gap1_unreg_ee_binary_bound hp)
  have huBin_lt_two : uBin < 2 * uDL_lim := by
    dsimp [uBin, uDL_lim]
    have h1 : Real.log (5 / 4) < Real.log ((7 / 6 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Nat.cast_ofNat] at h1
    have hd := div_lt_div_of_pos_right h1 (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    rw [mul_div_assoc] at hd; simp only [Real.logb]; linarith
  have hpos : 0 < uDL_lim := mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
  let mid : ℝ := (-(uBin + uDL_lim) / 102 + -(uBin / 100)) / 2
  have hMid_gt : -(uBin + uDL_lim) / 102 < mid := by dsimp [mid]; linarith
  have hMid_lt : mid < -(uBin / 100) := by dsimp [mid]; linarith
  obtain ⟨hpre, hgDL, _, _, _, _, _⟩ := gapChan1_eval
  have hLag_le : ∀ lam ≥ 0,
      sInf ((eePenaltyLagrangian gapDim1 lam) ''
        {p | IsFeasibleEERelax gapDim1 gapChan1 gapCP1 sUL sDL p}) ≤ mid := by
    intro lam hlam
    have hBdd := bddBelow_eePenaltyLagrangian_isFeasibleEERelax
      (d := gapDim1) (c := gapChan1) gapCP1 (sUL := sUL) (sDL := sDL) hFloor hlam
    have hTend_dl : Filter.Tendsto (fun ε : ℝ ↦ dlSE gapDim1 gapChan1 (gap1XEps ε) 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds uDL_lim) := by
      let fDL : ℝ → ℝ := fun ε ↦ (1 / 2 : ℝ) * Real.logb 2 (1 + (1 - ε) / (2 * (3 - ε)))
      have hc : ContinuousAt fDL 0 := by
        refine continuousAt_const.mul (ContinuousAt.comp (g := Real.logb 2)
          (f := fun ε : ℝ ↦ 1 + (1 - ε) / (2 * (3 - ε))) ?_ ?_)
        · rw [show (Real.logb 2) = fun t ↦ Real.log t / Real.log 2 from rfl]
          exact (Real.continuousAt_log (by norm_num)).div_const _
        · exact continuousAt_const.add ((continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by simp))
      refine ((show fDL 0 = uDL_lim by dsimp [fDL, uDL_lim]; congr 2; norm_num) ▸
        hc.continuousWithinAt.tendsto).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε ⟨_, hε1⟩
      have hsq : Real.sqrt (2 * (1 - ε)) ^ 2 = 2 * (1 - ε) := Real.sq_sqrt (by linarith)
      rw [dlSE_def, hpre, dlSINR_def, dlSignalStrength_def, dlInterferencePlusNoise_def]
      simp only [Fin.sum_univ_one, Nat.cast_one, hgDL, fDL, Real.sqrt_one, one_mul, mul_pow, hsq]
      congr 2; have hne : (3 - ε : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hTend_pen : Filter.Tendsto (fun ε : ℝ ↦ lam * modePenalty (gap1XEps ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [show (fun ε : ℝ ↦ lam * modePenalty (gap1XEps ε)) = fun ε ↦ lam * (2 * (ε - ε ^ 2)) by
        ext ε; simp only [modePenalty_def, Fin.sum_univ_one]; ring]
      simpa using (by fun_prop :
        ContinuousAt (fun ε : ℝ ↦ lam * (2 * (ε - ε ^ 2))) 0).continuousWithinAt.tendsto
    have hTend_lag : Filter.Tendsto (fun ε : ℝ ↦ eePenaltyLagrangian gapDim1 lam (gap1EEPEps ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(uBin + uDL_lim) / 102)) := by
      rw [show (fun ε : ℝ ↦ eePenaltyLagrangian gapDim1 lam (gap1EEPEps ε)) =
        fun ε ↦ (-(uBin + dlSE gapDim1 gapChan1 (gap1XEps ε) 0) / 102) +
          lam * modePenalty (gap1XEps ε) by
        ext ε; rw [eePenaltyLagrangian_def]; dsimp only [uBin]; ring]
      simpa using ((((tendsto_const_nhds (x := uBin)).add hTend_dl).neg).div_const 102).add
        hTend_pen
    obtain ⟨ε, hε_lt, hε_mem⟩ :=
      ((hTend_lag.eventually (gt_mem_nhds hMid_gt)).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
    exact (csInf_le hBdd ⟨gap1EEPEps ε, gap1EEPEps_feas hε_mem.1 hε_mem.2, rfl⟩).trans hε_lt.le
  refine ⟨gapDim1, gapChan1, gapCP1, sUL, sDL, hFloor, ⟨gap1EEPBin, gap1EEPBin_feas⟩,
    fun lam hlam ↦ (hLag_le lam hlam).trans_lt (hMid_lt.trans_le hBinInf_ge), ?_⟩
  have hSup_le : sSup ((fun lam : ℝ ↦ sInf ((eePenaltyLagrangian gapDim1 lam) ''
      {p | IsFeasibleEERelax gapDim1 gapChan1 gapCP1 sUL sDL p})) '' Set.Ici 0) ≤ mid :=
    csSup_le ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨lam, hlam, hy⟩ ↦ hy ▸ hLag_le lam hlam
  exact hSup_le.trans_lt (hMid_lt.trans_le hBinInf_ge)

end UnregularizedGap

section CompactFiniteLambdaGap

private abbrev gapDim2EE : CellFreeDimensions :=
  ⟨2, 1, 1, 1, 4, 2, 1, 1 / 1000, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by norm_num, by norm_num⟩

private abbrev gapChan2EE : ChannelStatistics gapDim2EE :=
  ⟨1 / 2, 10, 1, fun m _ ↦ if m.val = 0 then 1 else 0, fun _ _ ↦ 1, fun _ _ ↦ 0,
    fun _ _ ↦ 0, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ by split_ifs <;> norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩

private abbrev gapCP2 : CircuitPowerRates gapDim2EE :=
  ⟨fun _ ↦ 1, 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num, by norm_num, fun _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩

private lemma gapChan2EE_eval :
    prelogFactor gapDim2EE = 1 / 2 ∧
      gammaDL gapChan2EE 0 0 = 1 / 2 ∧ gammaDL gapChan2EE 1 0 = 0 ∧
      (∀ m l, gammaUL gapChan2EE m l = 1 / 2) ∧ (∀ m l, gapChan2EE.betaUL m l = 1) ∧
      (∀ k l, gapChan2EE.betaDU k l = 0) ∧
      (∀ m k, gapChan2EE.betaDL m k = if m.val = 0 then 1 else 0) ∧
      (∀ m i, gapChan2EE.betaAP m i = 0) :=
  ⟨by rw [prelogFactor_def]; norm_num, by rw [gammaDL_def]; norm_num,
   by rw [gammaDL_def]; norm_num, fun _ _ ↦ by rw [gammaUL_def]; norm_num,
   fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma gapCP2_floor : effectiveCircuitPowerFloor gapDim2EE gapCP2 = 1 := by
  simp [effectiveCircuitPowerFloor_def, fixedUEPower_def, gapCP2]

private lemma gapCP2_power_eq (x : NAFDVariables gapDim2EE) :
    effectiveCircuitAndTxPower gapDim2EE gapChan2EE gapCP2 x =
      1 + (5 * (x.theta 0 0) ^ 2 + x.varsigma 0) / 1000 := by
  obtain ⟨_, hgDL0, hgDL1, _, _, _, _, _⟩ := gapChan2EE_eval
  rw [effectiveCircuitAndTxPower_def, fixedUEPower_def]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgDL0, hgDL1]; ring

private lemma gap2_ulSINR_le {xPos : NAFDVariables gapDim2EE}
    (hxPos : IsFeasibleRelaxedBase gapChan2EE xPos) {cCS : ℝ} (hc : 0 ≤ cCS)
    (hCS : (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 +
        Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0) ^ 2 ≤
      cCS * xPos.varsigma 0 *
        (xPos.b 0 * xPos.alpha 0 0 ^ 2 + xPos.b 1 * xPos.alpha 1 0 ^ 2)) :
    0 ≤ ulSINR gapChan2EE xPos 0 ∧
      ulSINR gapChan2EE xPos 0 ≤ cCS * xPos.varsigma 0 / (2 * (xPos.varsigma 0 + 1)) := by
  obtain ⟨_, _, _, hgUL, _, _, _, _⟩ := gapChan2EE_eval
  have hxPos' := (isFeasibleRelaxedBase_iff _ _).mp hxPos
  have hm0 := ((isRelaxedMode_iff _).mp hxPos'.1 0).2
  have hm1 := ((isRelaxedMode_iff _).mp hxPos'.1 1).2
  have hv0_nn := (hxPos'.2.2.2.2.2.1 0).1
  set A := xPos.b 0 * xPos.alpha 0 0 ^ 2 + xPos.b 1 * xPos.alpha 1 0 ^ 2
  have hA_nn : 0 ≤ A := add_nonneg (mul_nonneg hm0.1 (sq_nonneg _)) (mul_nonneg hm1.1 (sq_nonneg _))
  have hnum_eq : ulSignalNum gapChan2EE xPos 0 =
      (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 +
        Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0) ^ 2 / 4 := by
    rw [ulSignalNum_def, Fin.sum_univ_two]; simp only [Nat.cast_one, hgUL]; ring
  have hden_eq : ulInterferencePlusNoise gapChan2EE xPos 0 = A * (xPos.varsigma 0 + 1) / 2 := by
    rw [ulInterferencePlusNoise_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgUL]
    dsimp [A]; ring
  rw [ulSINR_def, hnum_eq, hden_eq]
  refine ⟨div_nonneg (by positivity) (by positivity), ?_⟩
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hsq0 : (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 +
        Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0) ^ 2 = 0 :=
      le_antisymm (hCS.trans_eq (by rw [← hA0, mul_zero])) (sq_nonneg _)
    rw [hsq0, zero_div, zero_div]; positivity
  · rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith

private lemma half_logb_sub_ge {A B lb : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlb : lb ≤ 1 - (A / B)⁻¹) :
    (1 / (2 * Real.log 2)) * lb ≤ (1 / 2 : ℝ) * Real.logb 2 A - (1 / 2 : ℝ) * Real.logb 2 B := by
  rw [← mul_sub, ← Real.logb_div hA.ne' hB.ne', Real.logb]
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 := hlb.trans (Real.one_sub_inv_le_log_of_pos (div_pos hA hB))
  have h2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)) hln2.le
  linarith [show (1 / 2 : ℝ) * lb / Real.log 2 = 1 / (2 * Real.log 2) * lb by ring,
    show (1 / 2 : ℝ) * Real.log (A / B) / Real.log 2 =
      (1 / 2 : ℝ) * (Real.log (A / B) / Real.log 2) by ring]

private lemma gap2_binary_case_a0 {xPos : NAFDVariables gapDim2EE}
    (hxPos : IsFeasibleRelaxedBase gapChan2EE xPos) (ha0 : xPos.a 0 = 0) :
    (1011 / 1000 : ℝ) * (ulSE gapDim2EE gapChan2EE xPos 0 + dlSE gapDim2EE gapChan2EE xPos 0) ≤
      (1 / 2 : ℝ) * Real.logb 2 (20 / 11) := by
  obtain ⟨hpre, hgDL0, hgDL1, _, _, _, _, _⟩ := gapChan2EE_eval
  have hxPos' := (isFeasibleRelaxedBase_iff _ _).mp hxPos
  have hAnt : (gapDim2EE.numAntennas : ℝ) = 1 := by norm_num
  have hth0 : xPos.theta 0 0 = 0 := by
    have hle := hxPos'.2.2.2.1 0 0; rw [ha0, hAnt, hgDL0] at hle
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hdl_zero : dlSE gapDim2EE gapChan2EE xPos 0 = 0 := by
    simp [dlSE_def, dlSINR_def, dlSignalStrength_def, Fin.sum_univ_two, hth0, hgDL1]
  have hm0 := ((isRelaxedMode_iff _).mp hxPos'.1 0).2.1
  have hm1 := ((isRelaxedMode_iff _).mp hxPos'.1 1).2.1
  have hv0 := hxPos'.2.2.2.2.2.1 0
  have hcs : (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 +
      Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0) ^ 2 ≤
      2 * xPos.varsigma 0 * (xPos.b 0 * xPos.alpha 0 0 ^ 2 + xPos.b 1 * xPos.alpha 1 0 ^ 2) := by
    have h1 : (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 +
        Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0) ^ 2 ≤
        2 * ((Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0) ^ 2 +
        (Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0) ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 -
        Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hm0 hv0.1),
      Real.sq_sqrt (mul_nonneg hm1 hv0.1)] at h1; linarith
  obtain ⟨hsinr_nn, hsinr_le⟩ := gap2_ulSINR_le hxPos (by norm_num : (0 : ℝ) ≤ 2) hcs
  have hsinr_half : ulSINR gapChan2EE xPos 0 ≤ 1 / 2 :=
    hsinr_le.trans ((div_le_iff₀ (by linarith [hv0.1])).mpr (by linarith [hv0.2]))
  have hul_le_half : ulSE gapDim2EE gapChan2EE xPos 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (3 / 2) := by
    rw [ulSE_def, hpre, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (logb_two_one_add_le hsinr_nn hsinr_half) (by norm_num)
  have hlog_cmp : Real.logb 2 (3 / 2) ≤ (3 / 4 : ℝ) * Real.logb 2 (20 / 11) := by
    have hpow : Real.log ((3 / 2 : ℝ) ^ 4) ≤ Real.log ((20 / 11 : ℝ) ^ 3) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    have hd := div_le_div_of_nonneg_right hpow (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    simp only [Nat.cast_ofNat, mul_div_assoc] at hd; simp only [Real.logb]; linarith
  have hlog20_nn : 0 ≤ Real.logb 2 (20 / 11) := Real.logb_nonneg (by norm_num) (by norm_num)
  rw [hdl_zero, add_zero]; nlinarith

private lemma gap2_binary_case_a1 {xPos : NAFDVariables gapDim2EE}
    (hxPos : IsFeasibleRelaxedBase gapChan2EE xPos) (ha1 : xPos.a 0 = 1) :
    (1011 / 1000 : ℝ) * (ulSE gapDim2EE gapChan2EE xPos 0 + dlSE gapDim2EE gapChan2EE xPos 0) ≤
      (1 + (5 * (xPos.theta 0 0) ^ 2 + xPos.varsigma 0) / 1000) *
        ((1 / 2 : ℝ) * Real.logb 2 (20 / 11)) := by
  obtain ⟨hpre, hgDL0, hgDL1, _, _, _, _, _⟩ := gapChan2EE_eval
  have hxPos' := (isFeasibleRelaxedBase_iff _ _).mp hxPos
  have hAnt : (gapDim2EE.numAntennas : ℝ) = 1 := by norm_num
  have hb0 : xPos.b 0 = 0 := by linarith [hxPos'.2.1 0]
  set u : ℝ := (xPos.theta 0 0) ^ 2; set v : ℝ := xPos.varsigma 0
  have hu_nn : 0 ≤ u := sq_nonneg _
  have hu_le : u ≤ 2 := by
    have hle := hxPos'.2.2.2.2.1 0; rw [Fin.sum_univ_one, hgDL0, hAnt] at hle; dsimp [u]; linarith
  have hv_nn : 0 ≤ v := (hxPos'.2.2.2.2.2.1 0).1
  have hv_le : v ≤ 1 := (hxPos'.2.2.2.2.2.1 0).2
  have hm1 := ((isRelaxedMode_iff _).mp hxPos'.1 1).2.1
  have hcs1 : (Real.sqrt (xPos.b 0 * v) * xPos.alpha 0 0 +
      Real.sqrt (xPos.b 1 * v) * xPos.alpha 1 0) ^ 2 ≤
      1 * v * (xPos.b 0 * xPos.alpha 0 0 ^ 2 + xPos.b 1 * xPos.alpha 1 0 ^ 2) := by
    rw [hb0, zero_mul, Real.sqrt_zero, zero_mul, zero_add, mul_pow,
      Real.sq_sqrt (mul_nonneg hm1 hv_nn)]; ring_nf; rfl
  obtain ⟨hsinr_nn, hsinr_le⟩ := gap2_ulSINR_le hxPos zero_le_one hcs1
  have hul_le : ulSE gapDim2EE gapChan2EE xPos 0 ≤
      (1 / 2 : ℝ) * Real.logb 2 ((2 + 3 * v) / (2 + 2 * v)) := by
    rw [ulSE_def, hpre, show (2 + 3 * v) / (2 + 2 * v) = 1 + 1 * v / (2 * (v + 1)) by
      have : (2 + 2 * v : ℝ) ≠ 0 := by linarith
      have : (2 * (v + 1) : ℝ) ≠ 0 := by linarith
      field_simp; ring]
    exact mul_le_mul_of_nonneg_left (logb_two_one_add_le hsinr_nn hsinr_le) (by norm_num)
  have hdl_eq : dlSE gapDim2EE gapChan2EE xPos 0 =
      (1 / 2 : ℝ) * Real.logb 2 ((2 + 15 * u) / (2 + 10 * u)) := by
    rw [dlSE_def, hpre, dlSINR_def]
    have hsig : dlSignalStrength gapChan2EE xPos 0 ^ 2 = 5 / 2 * u := by
      rw [dlSignalStrength_def, Fin.sum_univ_two]
      simp only [hAnt, hgDL0, hgDL1, mul_zero, add_zero, one_mul]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; dsimp [u]; ring
    have hden : dlInterferencePlusNoise gapChan2EE xPos 0 = 1 + 5 * u := by
      rw [dlInterferencePlusNoise_def, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [hAnt, hgDL0, hgDL1, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      dsimp [u]; ring
    rw [hsig, hden]; congr 2
    have : (1 + 5 * u : ℝ) ≠ 0 := by linarith
    have : (2 + 10 * u : ℝ) ≠ 0 := by linarith
    field_simp; ring
  set K : ℝ := 1 / (2 * Real.log 2)
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hK_nn : 0 ≤ K := by positivity
  have hdl_gap : K * ((5 / 352) * (2 - u)) ≤
      (1 / 2 : ℝ) * Real.logb 2 (16 / 11) - dlSE gapDim2EE gapChan2EE xPos 0 := by
    rw [hdl_eq]
    refine half_logb_sub_ge (by norm_num) (div_pos (by linarith) (by linarith)) ?_
    have h1 : (2 + 10 * u : ℝ) ≠ 0 := by linarith
    have h2 : (2 + 15 * u : ℝ) ≠ 0 := by linarith
    rw [show 1 - ((16 / 11 : ℝ) / ((2 + 15 * u) / (2 + 10 * u)))⁻¹ =
      5 * (2 - u) / (16 * (2 + 10 * u)) by field_simp; ring, le_div_iff₀ (by linarith)]
    nlinarith
  have hul_gap : K * ((1 / 10) * (1 - v)) ≤
      (1 / 2 : ℝ) * Real.logb 2 (5 / 4) - ulSE gapDim2EE gapChan2EE xPos 0 := by
    have hstep := half_logb_sub_ge (A := 5 / 4) (B := (2 + 3 * v) / (2 + 2 * v)) (by norm_num)
      (div_pos (by linarith) (by linarith)) (lb := (1 / 10 : ℝ) * (1 - v)) (by
      have h1 : (2 + 2 * v : ℝ) ≠ 0 := by linarith
      have h2 : (2 + 3 * v : ℝ) ≠ 0 := by linarith
      have h3 : (1 + v : ℝ) ≠ 0 := by linarith
      rw [show 1 - ((5 / 4 : ℝ) / ((2 + 3 * v) / (2 + 2 * v)))⁻¹ = (1 - v) / (5 * (1 + v)) by
        field_simp; ring, le_div_iff₀ (by linarith)]
      nlinarith)
    linarith
  have hopt_eq : (1 / 2 : ℝ) * Real.logb 2 (5 / 4) + (1 / 2 : ℝ) * Real.logb 2 (16 / 11) =
      (1 / 2 : ℝ) * Real.logb 2 (20 / 11) := by
    rw [← mul_add, ← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
  have hopt_ub : (1 / 2 : ℝ) * Real.logb 2 (20 / 11) ≤ K * (9 / 11) := by
    rw [Real.logb, show (1 / 2 : ℝ) * (Real.log (20 / 11) / Real.log 2) =
      K * Real.log (20 / 11) by dsimp [K]; ring]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)) hK_nn
  have hcomb : (5 * (2 - u) / 1000 + (1 - v) / 1000) * ((1 / 2 : ℝ) * Real.logb 2 (20 / 11)) ≤
      (1011 / 1000 : ℝ) * (K * ((5 / 352) * (2 - u) + (1 / 10) * (1 - v))) :=
    (mul_le_mul_of_nonneg_left hopt_ub (by linarith)).trans (by nlinarith)
  nlinarith [hopt_eq, hdl_gap, hul_gap]

private lemma gap2_ee_binary_bound {p : EEPenaltyPoint gapDim2EE}
    (hp : IsFeasibleEEBinaryCompact gapDim2EE gapChan2EE gapCP2 (fun _ ↦ 0) (fun _ ↦ 0)
      1 2 1 2 p) :
    p.t ≤ ((1 / 2 : ℝ) * Real.logb 2 (5 / 4) + (1 / 2 : ℝ) * Real.logb 2 (16 / 11)) /
      (1011 / 1000) := by
  have hpB := (isFeasibleEEBinaryCompact_iff _ _ _ _ _ _ _ _ _ _).mp hp
  have hpC := (isFeasibleEERelaxCompact_iff _ _ _ _ _ _ _ _ _ _).mp hpB.1
  have hpE := (isFeasibleEERelax_iff _ _ _ _ _ _).mp hpC.1
  have hpSERC := (isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mp hpC.2.1
  have hpSER := (isFeasibleSERelax_iff _ _ _ _ _).mp hpSERC.1
  obtain ⟨hxPos, hpen_eq, hdl_eq, hul_le, hp_pos_eq⟩ := nonnegAlphaLiftEE_here gapCP2 hpSERC.1
  let xPos : NAFDVariables gapDim2EE :=
    { p.se.x with alpha := fun m l ↦ max 0 (p.se.x.alpha m l) }
  have hxPos' := (isFeasibleRelaxedBase_iff _ _).mp hxPos
  have hbinPos := (modePenalty_nonpos_iff_isBinaryMode hxPos'.1).mp (hpen_eq.trans_le hpB.2)
  have hpHat_ge_one : (1 : ℝ) ≤ p.pHat := hpC.2.2.2.1
  have hpHat_ge_pow : 1 + (5 * (xPos.theta 0 0) ^ 2 + xPos.varsigma 0) / 1000 ≤ p.pHat := by
    rw [← gapCP2_power_eq xPos, hp_pos_eq]; exact hpE.2.2
  have ht_mul : p.t * p.pHat ≤
      ulSE gapDim2EE gapChan2EE xPos 0 + dlSE gapDim2EE gapChan2EE xPos 0 := by
    have h1 := hpE.2.1; rw [Fin.sum_univ_one, Fin.sum_univ_one] at h1
    change p.t * p.pHat ≤ 1 * p.se.qUL 0 + 1 * p.se.qDL 0 at h1
    linarith [hpSER.2.2.2.1 0, hul_le 0, hpSER.2.2.2.2.2.1 0, hdl_eq 0]
  let optSE : ℝ := (1 / 2 : ℝ) * Real.logb 2 (5 / 4) + (1 / 2 : ℝ) * Real.logb 2 (16 / 11)
  have hopt_eq : optSE = (1 / 2 : ℝ) * Real.logb 2 (20 / 11) := by
    dsimp [optSE]; rw [← mul_add, ← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
  have hopt_nn : 0 ≤ optSE := by
    rw [hopt_eq]; exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by norm_num))
  have hmain : (1011 / 1000 : ℝ) *
      (ulSE gapDim2EE gapChan2EE xPos 0 + dlSE gapDim2EE gapChan2EE xPos 0) ≤
      p.pHat * optSE := by
    rcases ((isBinaryMode_iff xPos).mp hbinPos 0).1 with ha0 | ha1
    · exact (gap2_binary_case_a0 hxPos ha0).trans
        (by rw [← hopt_eq]; exact le_mul_of_one_le_left hopt_nn hpHat_ge_one)
    · exact (gap2_binary_case_a1 hxPos ha1).trans
        (by rw [← hopt_eq]; exact mul_le_mul_of_nonneg_right hpHat_ge_pow hopt_nn)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1011 / 1000)]
  exact le_of_mul_le_mul_left (by nlinarith : p.pHat * (p.t * (1011 / 1000)) ≤ p.pHat * optSE)
    (by linarith)

private abbrev gap2XOpt : NAFDVariables gapDim2EE :=
  { a := fun m ↦ if m.val = 0 then 1 else 0, b := fun m ↦ if m.val = 0 then 0 else 1,
    theta := fun m _ ↦ if m.val = 0 then Real.sqrt 2 else 0,
    varsigma := fun _ ↦ 1, alpha := fun m _ ↦ if m.val = 0 then 0 else 1 }

private abbrev gap2EEPOpt : EEPenaltyPoint gapDim2EE :=
  canonicalEEPenaltyPoint gapDim2EE gapChan2EE gapCP2 gap2XOpt

private lemma gap2XOpt_abs_alpha :
    (fun m l ↦ |gap2XOpt.alpha m l|) = gap2XOpt.alpha := by
  ext m l; fin_cases m <;> norm_num

private lemma gap2EEPOpt_t :
    gap2EEPOpt.t =
      ((1 / 2 : ℝ) * Real.logb 2 (5 / 4) + (1 / 2 : ℝ) * Real.logb 2 (16 / 11)) /
        (1011 / 1000) := by
  obtain ⟨hpre, hgDL0, hgDL1, hgUL, _, _, _, _⟩ := gapChan2EE_eval
  have hD : dlSE gapDim2EE gapChan2EE gap2XOpt 0 = (1 / 2 : ℝ) * Real.logb 2 (16 / 11) := by
    rw [dlSE_def, hpre, dlSINR_def, dlSignalStrength_def, dlInterferencePlusNoise_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgDL0, hgDL1, Fin.val_zero,
      Fin.val_one, ↓reduceIte, one_ne_zero]
    congr 2; rw [mul_zero, add_zero, one_mul, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  have hU : ulSE gapDim2EE gapChan2EE gap2XOpt 0 = (1 / 2 : ℝ) * Real.logb 2 (5 / 4) := by
    rw [ulSE_def, hpre, ulSINR_def, ulSignalNum_def, ulInterferencePlusNoise_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgUL, hgDL0, hgDL1, Fin.val_zero,
      Fin.val_one, ↓reduceIte, one_ne_zero]
    congr 2; norm_num
  have hP : effectiveCircuitAndTxPower gapDim2EE gapChan2EE gapCP2 gap2XOpt = 1011 / 1000 := by
    rw [gapCP2_power_eq]; simp; norm_num
  rw [canonicalEEPenaltyPoint_t, gap2XOpt_abs_alpha, sumSE_def, Fin.sum_univ_one,
    Fin.sum_univ_one, hD, hU, hP, show (1 : ℝ) * _ = _ from one_mul _]

private lemma gap2EEPOpt_feas :
    IsFeasibleEEBinaryCompact gapDim2EE gapChan2EE gapCP2 (fun _ ↦ 0) (fun _ ↦ 0)
      1 2 1 2 gap2EEPOpt := by
  obtain ⟨_, hgDL0, hgDL1, hgUL, _, _, _, _⟩ := gapChan2EE_eval
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : IsFeasibleEE gapDim2EE gapChan2EE (fun _ ↦ 0) (fun _ ↦ 0) gap2XOpt :=
    (isFeasibleEE_iff _ _ _ _ _).mpr ((isFeasibleSE_iff _ _ _ _ _).mpr
      ⟨(isBinaryMode_iff _).mpr fun m ↦ by fin_cases m <;> simp,
       (isFeasibleBase_iff _ _).mpr ⟨fun m ↦ by fin_cases m <;> norm_num,
         fun m _ ↦ by fin_cases m <;> [exact Real.sqrt_nonneg 2; exact le_rfl],
         fun m h k ↦ by fin_cases m <;> [simp at h; rfl],
         fun m ↦ by rw [Fin.sum_univ_one]; fin_cases m <;> simp [hgDL0, hgDL1, h2],
         fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun m _ ↦ by fin_cases m <;> norm_num⟩,
       fun l ↦ ulSE_nonneg gapChan2EE (fun m ↦ by fin_cases m <;> norm_num)
         (fun _ ↦ zero_le_one) l,
       fun k ↦ dlSE_nonneg gapChan2EE (fun _ ↦ zero_le_one) k⟩)
  have hpB := (isFeasibleEEBinary_iff _ _ _ _ _ _).mp
    (canonicalEEPenaltyPoint_isFeasibleEEBinary gapCP2 hx (by rw [gapCP2_floor]; norm_num)).1
  have ht_nn : 0 ≤ gap2EEPOpt.t := by
    rw [gap2EEPOpt_t]; refine div_nonneg (add_nonneg ?_ ?_) (by norm_num) <;>
      exact mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (by norm_num))
  refine (isFeasibleEEBinaryCompact_iff _ _ _ _ _ _ _ _ _ _).mpr
    ⟨(isFeasibleEERelaxCompact_iff _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hpB.1, (isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mpr
        ⟨((isFeasibleEERelax_iff _ _ _ _ _ _).mp hpB.1).1, fun l ↦ ?_, (isCompactAuxBox_iff _ _).mpr
          ⟨fun m _ ↦ ?_, fun m _ ↦ ?_, fun m _ _ ↦ ?_, fun m _ ↦ ?_, fun m _ ↦ ?_,
            fun i _ ↦ ?_, fun m i _ _ ↦ ?_⟩⟩, ht_nn, ?_, ?_⟩, hpB.2⟩
  all_goals simp only [canonicalEEPenaltyPoint_se, canonicalEEPenaltyPoint_pHat, gap2XOpt_abs_alpha]
  · rw [Fin.eq_zero l, ulSurrogateDenom_def]; simp only [Fin.sum_univ_two, Fin.sum_univ_one,
      Nat.cast_one, hgUL, hgDL0, hgDL1, canonicalUplinkAux_omegaHat, canonicalUplinkAux_etaHat,
      canonicalUplinkAux_alphaHat]; norm_num
  · fin_cases m <;> [exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; norm_num]
  · simp only [canonicalUplinkAux_omegaBar]; fin_cases m <;> norm_num
  · simp only [canonicalUplinkAux_omegaHat]; fin_cases m <;> norm_num
  · simp only [canonicalUplinkAux_alphaTilde]; fin_cases m <;> norm_num
  · simp only [canonicalUplinkAux_alphaHat]; fin_cases m <;> norm_num
  · simp only [canonicalUplinkAux_etaBar]; fin_cases i <;> simp [h2]
  · simp only [canonicalUplinkAux_etaHat]; fin_cases m <;> fin_cases i <;> simp [h2]
  · rw [gapCP2_power_eq]; simp; norm_num
  · rw [gapCP2_power_eq]; simp; norm_num

private abbrev gap2XEps (ε : ℝ) : NAFDVariables gapDim2EE :=
  { a := fun m ↦ if m.val = 0 then 1 - ε ^ 2 else 0,
    b := fun m ↦ if m.val = 0 then ε ^ 2 else 1,
    theta := fun m _ ↦ if m.val = 0 then Real.sqrt (2 * (1 - ε ^ 2)) else 0,
    varsigma := fun _ ↦ 1, alpha := fun _ _ ↦ 1 }

private abbrev gap2AuxEps (ε : ℝ) : UplinkAuxVariables gapDim2EE :=
  { omega := fun m _ ↦ if m.val = 0 then ε else 1,
    omegaBar := fun m _ ↦ if m.val = 0 then ε else 1,
    omegaTilde := fun m _ ↦ if m.val = 0 then ε else 1,
    omegaHat := fun m _ _ ↦ if m.val = 0 then ε else 1,
    alphaTilde := fun _ _ ↦ 1, alphaHat := fun m _ ↦ if m.val = 0 then ε ^ 2 else 1,
    etaBar := fun i _ ↦ if i.val = 0 then 2 * (1 - ε ^ 2) else 0,
    etaHat := fun m i _ _ ↦ (if m.val = 0 then ε ^ 2 else 1) *
      (if i.val = 0 then 2 * (1 - ε ^ 2) else 0) }

private abbrev gap2PEps (ε : ℝ) : SEPenaltyPoint gapDim2EE :=
  ⟨gap2XEps ε, fun l ↦ ulSurrogateSE gapDim2EE gapChan2EE (gap2AuxEps ε) l,
    fun k ↦ dlSE gapDim2EE gapChan2EE (gap2XEps ε) k, gap2AuxEps ε⟩

private abbrev gap2EEPEps (ε : ℝ) : EEPenaltyPoint gapDim2EE :=
  ⟨gap2PEps ε, ((gap2PEps ε).qUL 0 + (gap2PEps ε).qDL 0) / (1011 / 1000), 1011 / 1000⟩

private lemma gap2EEPEps_feas {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IsFeasibleEERelaxCompact gapDim2EE gapChan2EE gapCP2 (fun _ ↦ 0) (fun _ ↦ 0)
      1 2 1 2 (gap2EEPEps ε) := by
  obtain ⟨_, hgDL0, hgDL1, hgUL, _, _, _⟩ := gapChan2EE_eval
  have hε_sq1 : ε ^ 2 < 1 / 4 := by nlinarith
  have h2sq : Real.sqrt (2 * (1 - ε ^ 2)) ^ 2 = 2 * (1 - ε ^ 2) := Real.sq_sqrt (by linarith)
  have hω : ∀ m : Fin gapDim2EE.numAPs, 0 ≤ if m.val = 0 then ε else 1 := fun m ↦ by
    fin_cases m <;> [exact hε0.le; exact zero_le_one]
  have hη : ∀ i : Fin gapDim2EE.numAPs, 0 ≤ if i.val = 0 then 2 * (1 - ε ^ 2) else 0 :=
    fun i ↦ by fin_cases i <;> [exact mul_nonneg (by norm_num) (by linarith); exact le_rfl]
  have hNn_aux : IsNonnegAux (gap2AuxEps ε) := (isNonnegAux_iff _).mpr
    ⟨fun m _ ↦ hω m, fun m _ ↦ hω m, fun m _ ↦ hω m, fun m _ _ ↦ hω m, fun _ _ ↦ zero_le_one,
     fun m _ ↦ by fin_cases m <;> [exact sq_nonneg ε; exact zero_le_one],
     fun i _ ↦ hη i,
     fun m i _ _ ↦ mul_nonneg (by fin_cases m <;> [exact sq_nonneg _; exact zero_le_one]) (hη i)⟩
  have hDen1 : ∀ l, 1 ≤ ulSurrogateDenom gapChan2EE (gap2AuxEps ε) l := fun l ↦ by
    rw [Fin.eq_zero l, ulSurrogateDenom_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgUL, hgDL0, hgDL1,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    nlinarith [sq_nonneg ε]
  have h0 : (0 ≤ 1 - ε ^ 2 ∧ 1 - ε ^ 2 ≤ 1) ∧ (0 ≤ ε ^ 2 ∧ ε ^ 2 ≤ 1) :=
    ⟨⟨by linarith, by linarith [sq_nonneg ε]⟩, sq_nonneg ε, by linarith⟩
  have hSER : IsFeasibleSERelax gapDim2EE gapChan2EE (fun _ ↦ 0) (fun _ ↦ 0) (gap2PEps ε) :=
    (isFeasibleSERelax_iff _ _ _ _ _).mpr
      ⟨(isFeasibleRelaxedBase_iff _ _).mpr
        ⟨(isRelaxedMode_iff _).mpr fun m ↦ by fin_cases m <;> [simpa using h0; simp],
         fun m ↦ by dsimp; fin_cases m <;> simp,
         fun m _ ↦ by fin_cases m <;> [exact Real.sqrt_nonneg _; exact le_rfl],
         fun m k ↦ by
           rw [Fin.eq_zero k]; fin_cases m <;>
             [simp only [Nat.cast_one, Fin.zero_eta, Fin.isValue, ↓reduceIte, one_mul, hgDL0,
               h2sq]; simp [hgDL1]]; linarith,
         fun m ↦ by
           rw [Fin.sum_univ_one]; fin_cases m <;>
             [simp only [Nat.cast_one, Fin.zero_eta, Fin.isValue, ↓reduceIte, hgDL0, h2sq];
               simp [hgDL1]]; nlinarith [sq_nonneg ε],
         fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ by norm_num⟩,
       hNn_aux,
       (isUplinkAuxFeasible_iff _ _).mpr
        ⟨fun m _ ↦ by fin_cases m <;> simp, fun m _ ↦ by fin_cases m <;> simp,
         fun m _ ↦ by fin_cases m <;> simp, fun m _ _ ↦ by fin_cases m <;> simp,
         fun _ _ ↦ by simp, fun m _ ↦ by fin_cases m <;> simp,
         fun i _ ↦ by fin_cases i <;> [simp only [↓reduceIte, h2sq, le_rfl]; simp],
         fun _ _ _ _ ↦ le_rfl⟩,
       fun _ ↦ le_rfl,
       fun l ↦ by
         dsimp; rw [ulSurrogateSE_def]
         exact mul_nonneg (prelogFactor_pos _).le (Real.logb_nonneg (by norm_num)
           (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by linarith [hDen1 l])))),
       fun _ ↦ le_rfl, fun k ↦ dlSE_nonneg gapChan2EE (fun _ ↦ zero_le_one) k⟩
  have hSERC : IsFeasibleSERelaxCompact gapDim2EE gapChan2EE (fun _ ↦ 0) (fun _ ↦ 0) 1 2
      (gap2PEps ε) := (isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mpr
    ⟨hSER, hDen1, (isCompactAuxBox_iff _ _).mpr
      ⟨fun m _ ↦ by fin_cases m <;>
         [exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg ε]⟩; norm_num],
       fun m _ ↦ by fin_cases m <;> [simp only [↓reduceIte]; simp]; linarith,
       fun m _ _ ↦ by fin_cases m <;> [simp only [↓reduceIte]; simp]; linarith,
       fun _ _ ↦ by norm_num,
       fun m _ ↦ by fin_cases m <;> [simp only [↓reduceIte]; simp]; nlinarith,
       fun i _ ↦ by fin_cases i <;> [simp only [↓reduceIte]; simp]; nlinarith [sq_nonneg ε],
       fun m i _ _ ↦ by fin_cases m <;> fin_cases i <;> simp <;> nlinarith [sq_nonneg ε]⟩⟩
  have hSER' := (isFeasibleSERelax_iff _ _ _ _ _).mp hSER
  refine (isFeasibleEERelaxCompact_iff _ _ _ _ _ _ _ _ _ _).mpr
    ⟨(isFeasibleEERelax_iff _ _ _ _ _ _).mpr ⟨hSER,
      by simp only [Fin.sum_univ_one, one_mul]; exact (div_mul_cancel₀ _ (by norm_num)).le,
      by rw [gapCP2_power_eq]; simp only [Fin.val_zero, ↓reduceIte, h2sq]; nlinarith [sq_nonneg ε]⟩,
    hSERC, div_nonneg (add_nonneg (hSER'.2.2.2.2.1 0) (hSER'.2.2.2.2.2.2 0)) (by norm_num),
    by norm_num, by norm_num⟩

private lemma gap2EEPEps_growth {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    modePenalty (gap2EEPEps ε).se.x ≤ 2 * ε ^ 2 ∧
      -(gap2EEPEps ε).t ≤
        -(((1 / 2 : ℝ) * Real.logb 2 (5 / 4) + (1 / 2 : ℝ) * Real.logb 2 (16 / 11)) /
          (1011 / 1000)) -
          ((1000 / 1011 : ℝ) * (1 / 16) / Real.log 2) * ε := by
  obtain ⟨hpre, hgDL0, hgDL1, hgUL, _, _, _, _⟩ := gapChan2EE_eval
  have hε_sq1 : ε ^ 2 < 1 / 4 := by nlinarith
  have hC_le : modePenalty (gap2EEPEps ε).se.x ≤ 2 * ε ^ 2 := by
    rw [modePenalty_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    nlinarith [pow_nonneg hε0.le 4]
  let uUL0 : ℝ := (1 / 2 : ℝ) * Real.logb 2 (5 / 4)
  let uDL0 : ℝ := (1 / 2 : ℝ) * Real.logb 2 (16 / 11)
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hUL_gain : (ε / 8 : ℝ) / Real.log 2 ≤ (gap2PEps ε).qUL 0 - uUL0 := by
    have hnum : ulSurrogateNum gapChan2EE (gap2AuxEps ε) 0 = (1 + ε) / 2 := by
      rw [ulSurrogateNum_def, Fin.sum_univ_two]
      simp only [Nat.cast_one, hgUL, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      rw [mul_one, Real.sqrt_one]; ring
    have hden : ulSurrogateDenom gapChan2EE (gap2AuxEps ε) 0 = 1 + ε ^ 2 := by
      rw [ulSurrogateDenom_def]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgUL, hgDL0, hgDL1,
        Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      ring
    dsimp [gap2PEps, uUL0]; rw [ulSurrogateSE_def, hpre, hnum, hden, ← mul_sub,
      ← Real.logb_div (ne_of_gt (by positivity)) (by norm_num)]
    have hrat : (1 + ((1 + ε) / 2) ^ 2 / (1 + ε ^ 2)) / (5 / 4) =
        1 + (2 * ε) / (5 * (1 + ε ^ 2)) := by field_simp; ring
    have hd : 1 + (2 * ε) / (5 * (1 + ε ^ 2)) =
        (5 + 2 * ε + 5 * ε ^ 2) / (5 * (1 + ε ^ 2)) := by
      rw [one_add_div (by positivity)]; ring
    have hlog : ε / 4 ≤ Real.log (1 + (2 * ε) / (5 * (1 + ε ^ 2))) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + 2 * ε / (5 * (1 + ε ^ 2)))
      have h2 : ε / 4 ≤ 1 - (1 + (2 * ε) / (5 * (1 + ε ^ 2)))⁻¹ := by
        rw [hd, inv_div, one_sub_div (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ε]
      linarith
    rw [hrat, Real.logb, mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hln2.le
  have hDL_loss : uDL0 - (gap2PEps ε).qDL 0 ≤ (ε ^ 2 / 8 : ℝ) / Real.log 2 := by
    have hsig : dlSignalStrength gapChan2EE (gap2XEps ε) 0 ^ 2 = 5 * (1 - ε ^ 2) := by
      rw [dlSignalStrength_def, Fin.sum_univ_two]
      simp only [Nat.cast_one, hgDL0, hgDL1, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      rw [mul_zero, add_zero, one_mul, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by nlinarith : 0 ≤ 2 * (1 - ε ^ 2))]; ring
    have hden : dlInterferencePlusNoise gapChan2EE (gap2XEps ε) 0 = 11 - 10 * ε ^ 2 := by
      rw [dlInterferencePlusNoise_def, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [Nat.cast_one, hgDL0, hgDL1, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
      rw [Real.sq_sqrt (by nlinarith : 0 ≤ 2 * (1 - ε ^ 2))]; ring
    dsimp [gap2PEps, uDL0]; rw [dlSE_def, hpre, dlSINR_def, hsig, hden]
    have hpos1 : (0 : ℝ) < 11 - 10 * ε ^ 2 := by nlinarith
    have hpos2 : (0 : ℝ) < 16 - 15 * ε ^ 2 := by nlinarith
    have hne1 : (11 - 10 * ε ^ 2 : ℝ) ≠ 0 := hpos1.ne'
    have hne2 : (16 - 15 * ε ^ 2 : ℝ) ≠ 0 := hpos2.ne'
    have hsum : 1 + (5 * (1 - ε ^ 2)) / (11 - 10 * ε ^ 2) =
        (16 - 15 * ε ^ 2) / (11 - 10 * ε ^ 2) := by rw [one_add_div hne1]; ring
    have hrat : (16 / 11 : ℝ) / (1 + (5 * (1 - ε ^ 2)) / (11 - 10 * ε ^ 2)) =
        1 + (5 * ε ^ 2) / (11 * (16 - 15 * ε ^ 2)) := by rw [hsum]; field_simp; ring
    have harg_pos : 0 < 1 + (5 * (1 - ε ^ 2)) / (11 - 10 * ε ^ 2) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by nlinarith) hpos1.le)
    rw [← mul_sub, ← Real.logb_div (by norm_num) harg_pos.ne', hrat, Real.logb]
    have hpos : 0 < 1 + (5 * ε ^ 2) / (11 * (16 - 15 * ε ^ 2)) := by positivity
    have hlog : Real.log (1 + (5 * ε ^ 2) / (11 * (16 - 15 * ε ^ 2))) ≤ ε ^ 2 / 4 := by
      have h1 := Real.log_le_sub_one_of_pos hpos
      have h2 : (5 * ε ^ 2) / (11 * (16 - 15 * ε ^ 2)) ≤ ε ^ 2 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg ε]
      linarith
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hln2.le
  refine ⟨hC_le, ?_⟩
  have hdiv_diff := div_le_div_of_nonneg_right (by nlinarith : ε ^ 2 / 8 ≤ ε / 16) hln2.le
  have hgain_sum : (ε / 16 : ℝ) / Real.log 2 ≤
      ((gap2PEps ε).qUL 0 + (gap2PEps ε).qDL 0) - (uUL0 + uDL0) := by
    linarith [show (ε / 8 : ℝ) / Real.log 2 - (ε / 16 : ℝ) / Real.log 2 =
      (ε / 16 : ℝ) / Real.log 2 by ring]
  have hdiv_1011 := div_le_div_of_nonneg_right hgain_sum (by norm_num : (0 : ℝ) ≤ 1011 / 1000)
  change -(((gap2PEps ε).qUL 0 + (gap2PEps ε).qDL 0) / (1011 / 1000)) ≤
    -((uUL0 + uDL0) / (1011 / 1000)) - ((1000 / 1011 : ℝ) * (1 / 16) / Real.log 2) * ε
  linarith [show ((ε / 16 : ℝ) / Real.log 2) / (1011 / 1000) =
    ((1000 / 1011 : ℝ) * (1 / 16) / Real.log 2) * ε by ring]

private lemma image_fromEEVec_eq_here {d : CellFreeDimensions} {α : Type*}
    (g : EEPenaltyPoint d → α) (P : EEPenaltyPoint d → Prop) :
    (fun v : ιEE d → ℝ ↦ g (fromEEVec v)) '' {v | P (fromEEVec v)} = g '' {p | P p} := by
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, hy⟩ ↦ ⟨fromEEVec v, hv, hy⟩,
    fun ⟨p, hp, hy⟩ ↦ ⟨toEEVec p, by simpa [fromEEVec_toEEVec] using hp,
      by simpa [fromEEVec_toEEVec] using hy⟩⟩

/-- Concrete counterexample showing that even on the compactified domain
`\mathcal{H}_{\delta, R, \delta_P, R_P}` (`IsFeasibleEERelaxCompact`), Proposition 2's
finite-`\lambda` exact penalty claim fails for EVERY finite `\lambda \ge 0`, because quadratic
penalty growth `C(\varepsilon) \le 2\varepsilon^2` coexists with linear objective improvement
`-\Delta t(\varepsilon) \le -\Omega(\varepsilon)`. -/
theorem exists_finite_lambda_gap_ee_compact :
    ∃ (d : CellFreeDimensions) (c : ChannelStatistics d) (cp : CircuitPowerRates d)
      (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ)
      (δ R δP RP : ℝ),
      0 < δ ∧ 0 ≤ R ∧ 0 < δP ∧ δP ≤ RP ∧
      {p | IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p}.Nonempty ∧
      ∀ lam ≥ 0,
        sInf ((eePenaltyLagrangian d lam) ''
            {p | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p}) <
          sInf ((fun p : EEPenaltyPoint d ↦ -p.t) ''
            {p | IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p}) ∧
        ∀ p, IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p →
          ¬ IsMinOn (eePenaltyLagrangian d lam)
              {p | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p} p := by
  let sUL : Fin gapDim2EE.numULUsers → ℝ := fun _ ↦ 0
  let sDL : Fin gapDim2EE.numDLUsers → ℝ := fun _ ↦ 0
  let pStarValEE : ℝ :=
    -(((1 / 2 : ℝ) * Real.logb 2 (5 / 4) + (1 / 2 : ℝ) * Real.logb 2 (16 / 11)) / (1011 / 1000))
  have hpStar_eq : sInf ((fun p : EEPenaltyPoint gapDim2EE ↦ -p.t) ''
      {p | IsFeasibleEEBinaryCompact gapDim2EE gapChan2EE gapCP2 sUL sDL 1 2 1 2 p}) =
      pStarValEE := by
    have hBdd : BddBelow ((fun p : EEPenaltyPoint gapDim2EE ↦ -p.t) ''
        {p | IsFeasibleEEBinaryCompact gapDim2EE gapChan2EE gapCP2 sUL sDL 1 2 1 2 p}) :=
      ⟨pStarValEE, by rintro _ ⟨p, hp, rfl⟩; exact neg_le_neg (gap2_ee_binary_bound hp)⟩
    exact le_antisymm
      ((csInf_le hBdd ⟨gap2EEPOpt, gap2EEPOpt_feas, rfl⟩).trans_eq (congr_arg Neg.neg gap2EEPOpt_t))
      (le_csInf ⟨_, ⟨gap2EEPOpt, gap2EEPOpt_feas, rfl⟩⟩ fun _ ⟨_, hp, hy⟩ ↦
        hy ▸ neg_le_neg (gap2_ee_binary_bound hp))
  let S : Set (ιEE gapDim2EE → ℝ) :=
    {v | IsFeasibleEERelaxCompact gapDim2EE gapChan2EE gapCP2 sUL sDL 1 2 1 2 (fromEEVec v)}
  let f : (ιEE gapDim2EE → ℝ) → ℝ := fun v ↦ -(fromEEVec v).t
  let C : (ιEE gapDim2EE → ℝ) → ℝ := fun v ↦ modePenalty (fromEEVec v).se.x
  have hS : IsCompact S := isCompact_isFeasibleEERelaxCompact gapChan2EE gapCP2 sUL sDL
    zero_lt_one zero_lt_one
  have hf : ContinuousOn f S := by
    simp only [f, fromEEVec_t]; exact (continuous_apply (Sum.inr (Sum.inl ()))).neg.continuousOn
  have hC : ContinuousOn C S := by
    simp only [C, fromEEVec_se]
    exact (contDiff_modePenalty.continuous.comp
      (continuous_pi fun i ↦ continuous_apply (Sum.inl i))).continuousOn
  have hC_nn : ∀ v ∈ S, 0 ≤ C v := fun _ hv ↦ by
    rw [Set.mem_ofPred_eq, isFeasibleEERelaxCompact_iff, isFeasibleEERelax_iff,
      isFeasibleSERelax_iff, isFeasibleRelaxedBase_iff] at hv
    exact modePenalty_nonneg_of_isRelaxedMode hv.1.1.1.1
  have hImgBin : f '' {v ∈ S | C v ≤ 0} =
      (fun p : EEPenaltyPoint gapDim2EE ↦ -p.t) ''
        {p | IsFeasibleEEBinaryCompact gapDim2EE gapChan2EE gapCP2 sUL sDL 1 2 1 2 p} := by
    rw [show {v ∈ S | C v ≤ 0} = {v | IsFeasibleEEBinaryCompact gapDim2EE gapChan2EE gapCP2
        sUL sDL 1 2 1 2 (fromEEVec v)} by ext v; simp [isFeasibleEEBinaryCompact_iff, S, C]]
    exact image_fromEEVec_eq_here (fun p ↦ -p.t) _
  have hfBin_eq : sInf (f '' {v ∈ S | C v ≤ 0}) = pStarValEE := hImgBin ▸ hpStar_eq
  have hGap := Optimization.strict_duality_gap_of_quadratic_penalty_growth hS hf hC hC_nn
    ⟨1 / 2, by norm_num, (1000 / 1011 : ℝ) * (1 / 16) / Real.log 2, by positivity,
      2, by norm_num, fun ε ↦ toEEVec (gap2EEPEps ε), fun ε ⟨hε0, hε1⟩ ↦
        ⟨by simpa only [S, Set.mem_ofPred_eq, fromEEVec_toEEVec] using gap2EEPEps_feas hε0 hε1,
          by simpa only [C, fromEEVec_toEEVec] using (gap2EEPEps_growth hε0 hε1).1,
          by simpa only [f, fromEEVec_toEEVec, hfBin_eq] using (gap2EEPEps_growth hε0 hε1).2⟩⟩
  have hLag_fn : ∀ lam : ℝ, (fun v ↦ f v + lam * C v) =
      fun v ↦ eePenaltyLagrangian gapDim2EE lam (fromEEVec v) := fun lam ↦ by
    ext; rw [eePenaltyLagrangian_def]
  refine ⟨gapDim2EE, gapChan2EE, gapCP2, sUL, sDL, 1, 2, 1, 2, zero_lt_one, by norm_num,
    zero_lt_one, by norm_num, ⟨gap2EEPOpt, gap2EEPOpt_feas⟩, fun lam hlam ↦ ?_⟩
  obtain ⟨hLt, hNotMin⟩ := hGap lam hlam
  rw [hLag_fn lam, image_fromEEVec_eq_here, hImgBin] at hLt
  refine ⟨hLt, fun p hp hMin ↦ ?_⟩
  have hp' := (isFeasibleEEBinaryCompact_iff _ _ _ _ _ _ _ _ _ _).mp hp
  refine hNotMin (toEEVec p)
    (by simpa only [S, Set.mem_ofPred_eq, fromEEVec_toEEVec] using hp'.1)
    (by simpa only [C, fromEEVec_toEEVec] using hp'.2) ?_
  rw [hLag_fn lam]; intro v hv
  dsimp only [Set.mem_ofPred_eq]; rw [fromEEVec_toEEVec]; exact hMin hv

end CompactFiniteLambdaGap

end

end Papers.arxiv_2304_07161
