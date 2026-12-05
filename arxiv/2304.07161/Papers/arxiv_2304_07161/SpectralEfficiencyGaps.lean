module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2304_07161.SpectralEfficiencyDuality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 1 Spectral Efficiency Penalty Duality Counterexamples

Formalizes concrete genuine-carrier counterexamples showing that both the unregularized
Proposition 1 (`\eqref{Strong:Dualitly:hold}` without `\delta \le \Phi_\ell`) and the
finite-`\lambda` exact penalty claim on `\mathcal{F}_{\delta, R}` fail for every `\lambda \ge 0`
in Mohammadi, Vu, Ngo, and Matthaiou (`arXiv:2304.07161v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_07161

open Filter Optimization Topology

noncomputable section

section GapCounterexamples

section LocalHelpers
variable {d : CellFreeDimensions}

private lemma logb_two_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (1 + x) ≤ Real.logb 2 (1 + y) :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

private lemma logb_two_one_add_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ prelogFactor d * Real.logb 2 (1 + x) :=
  mul_nonneg (prelogFactor_pos d).le (Real.logb_nonneg (by norm_num) (by linarith))

private lemma ulInterferencePlusNoise_nonneg_of (c : ChannelStatistics d) {x : NAFDVariables d}
    (hb : ∀ m, 0 ≤ x.b m) (hv : ∀ q, 0 ≤ x.varsigma q) (l : Fin d.numULUsers) :
    0 ≤ ulInterferencePlusNoise c x l := by
  rw [ulInterferencePlusNoise_def]
  exact add_nonneg (add_nonneg (mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hb m) (hv q))
      (sq_nonneg _)) (c.betaUL_nonneg m q)) (gammaUL_nonneg c m l)))
    (mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (Nat.cast_nonneg _)) (Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (hb m) (sq_nonneg _)) (sq_nonneg _)) (gammaUL_nonneg c m l))
        (c.betaAP_nonneg m i)) (gammaDL_nonneg c i k))))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (hb m) (sq_nonneg _))
      (gammaUL_nonneg c m l))

private lemma ulSurrogateDenom_nonneg_of (c : ChannelStatistics d) {aux : UplinkAuxVariables d}
    (hnn : IsNonnegAux aux) (l : Fin d.numULUsers) : 0 ≤ ulSurrogateDenom c aux l := by
  rw [isNonnegAux_iff] at hnn; rw [ulSurrogateDenom_def]
  exact add_nonneg (add_nonneg (mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (c.betaUL_nonneg m q))
      (gammaUL_nonneg c m l)))
    (mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (Nat.cast_nonneg _)) (Finset.sum_nonneg fun m _ ↦
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (hnn.2.2.2.2.2.2.2 m i l k) (c.betaAP_nonneg m i)) (gammaUL_nonneg c m l))
        (gammaDL_nonneg c i k))))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn.2.2.2.2.2.1 m l) (gammaUL_nonneg c m l))

private lemma ulSurrogateSE_canonical_eq {c : ChannelStatistics d} {x : NAFDVariables d}
    (hx_b : ∀ m, 0 ≤ x.b m) (hx_v : ∀ q, 0 ≤ x.varsigma q) :
    ∀ l, ulSurrogateSE d c (canonicalUplinkAux x) l = ulSE d c x l := fun l ↦ by
  rw [ulSurrogateSE_def, ulSE_def, ulSINR_def]
  have hn : (ulSurrogateNum c (canonicalUplinkAux x) l) ^ 2 = ulSignalNum c x l := by
    simp only [ulSurrogateNum_def, canonicalUplinkAux_omegaTilde, ulSignalNum_def, mul_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) c.ulMaxPower_pos.le)]
  have hd : ulSurrogateDenom c (canonicalUplinkAux x) l = ulInterferencePlusNoise c x l := by
    simp only [ulSurrogateDenom_def, canonicalUplinkAux_omegaHat, canonicalUplinkAux_etaHat,
      canonicalUplinkAux_alphaHat, ulInterferencePlusNoise_def]
    congr 3
    · exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (hx_b m) (hx_v q))]
    · exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hn, hd]

private lemma canonical_aux_feas_of_nonneg {c : ChannelStatistics d} {x : NAFDVariables d}
    (hb : ∀ m, 0 ≤ x.b m) (hv : ∀ q, 0 ≤ x.varsigma q) (ha : ∀ m l, 0 ≤ x.alpha m l) :
    IsNonnegAux (canonicalUplinkAux x) ∧ IsUplinkAuxFeasible x (canonicalUplinkAux x) ∧
      ∀ l, ulSurrogateSE d c (canonicalUplinkAux x) l = ulSE d c x l :=
  ⟨(isNonnegAux_iff _).mpr ⟨fun _ _ ↦ by simp [Real.sqrt_nonneg],
    fun _ _ ↦ by simp [Real.sqrt_nonneg],
    fun m l ↦ by simp [mul_nonneg (Real.sqrt_nonneg _) (ha m l)],
    fun m l _ ↦ by simp [mul_nonneg (Real.sqrt_nonneg _) (ha m l)], fun _ _ ↦ by simp [sq_nonneg],
    fun m _ ↦ by simp [mul_nonneg (hb m) (sq_nonneg _)], fun _ _ ↦ by simp [sq_nonneg],
    fun m _ _ _ ↦ by simp [mul_nonneg (mul_nonneg (hb m) (sq_nonneg _)) (sq_nonneg _)]⟩,
   (isUplinkAuxFeasible_iff _ _).mpr
    ⟨fun m l ↦ by simp [(Real.sq_sqrt (mul_nonneg (hb m) (hv l))).le],
     fun m q ↦ by simp [(Real.sq_sqrt (mul_nonneg (hb m) (hv q))).ge],
     fun _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
     fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩,
   ulSurrogateSE_canonical_eq hb hv⟩

private lemma bddBelow_seBinary_obj (c : ChannelStatistics d) (sUL : Fin d.numULUsers → ℝ)
    (sDL : Fin d.numDLUsers → ℝ) :
    BddBelow ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
      {p | IsFeasibleSEBinary d c sUL sDL p}) := by
  obtain ⟨B, hB⟩ := bddBelow_sePenaltyLagrangian_isFeasibleSERelax
    (d := d) (c := c) (sUL := sUL) (sDL := sDL) (lam := 0) le_rfl
  refine ⟨B, ?_⟩; rintro _ ⟨p, hp, rfl⟩
  have h1 := hB ⟨p, ((isFeasibleSEBinary_iff _ _ _ _ _).mp hp).1, rfl⟩
  rwa [sePenaltyLagrangian_def, zero_mul, add_zero] at h1

private lemma image_fromSEVec_eq {α : Type*} (g : SEPenaltyPoint d → α)
    (P : SEPenaltyPoint d → Prop) :
    (fun v : ιSE d → ℝ ↦ g (fromSEVec v)) '' {v | P (fromSEVec v)} = g '' {p | P p} := by
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, hy⟩ ↦ ⟨fromSEVec v, hv, hy⟩, fun ⟨p, hp, hy⟩ ↦
    ⟨toSEVec p, by simpa [fromSEVec_toSEVec] using hp, by simpa [fromSEVec_toSEVec] using hy⟩⟩

private lemma toSEVec_mem_fromSEVec {P : SEPenaltyPoint d → Prop} {p : SEPenaltyPoint d}
    (hp : P p) : toSEVec p ∈ {v : ιSE d → ℝ | P (fromSEVec v)} := by
  simpa only [Set.mem_ofPred_eq, fromSEVec_toSEVec] using hp

private lemma isMinOn_toSEVec {P : SEPenaltyPoint d → Prop} {g : SEPenaltyPoint d → ℝ}
    {p : SEPenaltyPoint d} (h : IsMinOn g {q | P q} p) :
    IsMinOn (fun v : ιSE d → ℝ ↦ g (fromSEVec v)) {v | P (fromSEVec v)} (toSEVec p) :=
  fun v hv ↦ by
    change g (fromSEVec (toSEVec p)) ≤ g (fromSEVec v); rw [fromSEVec_toSEVec]; exact h hv

private lemma continuous_modePenalty_fromSEVec :
    Continuous (fun v : ιSE d → ℝ ↦ modePenalty (fromSEVec v).x) :=
  contDiff_modePenalty.continuous

private lemma continuous_seObj_fromSEVec :
    Continuous (fun v : ιSE d → ℝ ↦ -(∑ l, (fromSEVec v).qUL l) - ∑ k, (fromSEVec v).qDL k) := by
  simp only [fromSEVec_qUL, fromSEVec_qDL]
  exact (continuous_finsetSum _ fun l _ ↦ continuous_apply (Sum.inr (Sum.inl l))).neg.sub
    (continuous_finsetSum _ fun k _ ↦ continuous_apply (Sum.inr (Sum.inr (Sum.inl k))))

end LocalHelpers

private abbrev gapDim1 : CellFreeDimensions :=
  ⟨1, 1, 1, 1, 4, 2, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by norm_num, by norm_num⟩

private abbrev gapChan1 : ChannelStatistics gapDim1 :=
  ⟨1 / 2, 1, 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 0,
    by norm_num, by norm_num, by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ rfl⟩

private lemma gapChan1_eval :
    prelogFactor gapDim1 = 1 / 2 ∧ (∀ m k, gammaDL gapChan1 m k = 1 / 2) ∧
      (∀ m l, gammaUL gapChan1 m l = 1 / 2) ∧ (∀ m l, gapChan1.betaUL m l = 1) ∧
      (∀ k l, gapChan1.betaDU k l = 1) ∧ (∀ m k, gapChan1.betaDL m k = 1) ∧
      (∀ m i, gapChan1.betaAP m i = 0) :=
  ⟨by rw [prelogFactor_def]; norm_num, fun _ _ ↦ by rw [gammaDL_def]; norm_num,
   fun _ _ ↦ by rw [gammaUL_def]; norm_num, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
   fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma gap1_unreg_binary_bound {p : SEPenaltyPoint gapDim1}
    (hp : IsFeasibleSEBinary gapDim1 gapChan1 (fun _ ↦ 0) (fun _ ↦ 0) p) :
    p.qUL 0 + p.qDL 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 4) := by
  obtain ⟨hpre, hgDL, hgUL, _, _, _, _⟩ := gapChan1_eval
  have hpB := (isFeasibleSEBinary_iff _ _ _ _ _).mp hp
  have hpR := (isFeasibleSERelax_iff _ _ _ _ _).mp hpB.1
  obtain ⟨xPos, hxPos, _, _, hpen_eq, _, hdl_eq, hul_le⟩ :=
    exists_nonneg_alpha_lift_of_isFeasibleSERelax hpB.1
  have hxPos' := (isFeasibleRelaxedBase_iff _ _).mp hxPos
  have hbinPos := (modePenalty_nonpos_iff_isBinaryMode hxPos'.1).mp (hpen_eq.trans_le hpB.2)
  have hqU_le := (hpR.2.2.2.1 0).trans (hul_le 0)
  have hqD_le := (hpR.2.2.2.2.2.1 0).trans_eq (hdl_eq 0).symm
  rcases ((isBinaryMode_iff _).mp hbinPos 0).1 with ha0 | ha1
  · have hb1 : xPos.b 0 = 1 := by linarith [hxPos'.2.1 0]
    have hth0 : xPos.theta 0 0 = 0 := by
      have hle := hxPos'.2.2.2.1 0 0; rw [ha0, hgDL] at hle
      exact sq_eq_zero_iff.mp (le_antisymm
        (by linarith [show (gapDim1.numAntennas : ℝ) = 1 by norm_num]) (sq_nonneg _))
    have hdl0 : dlSE gapDim1 gapChan1 xPos 0 = 0 := by
      simp [dlSE_def, dlSINR_def, dlSignalStrength_def, hth0]
    have hul_le_uBin : ulSE gapDim1 gapChan1 xPos 0 ≤
        (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 4) := by
      rw [ulSE_def, hpre]
      refine mul_le_mul_of_nonneg_left (logb_two_one_add_le ?_ ?_) (by norm_num)
      · rw [ulSINR_def, ulSignalNum_def]
        exact div_nonneg (by positivity) (ulInterferencePlusNoise_nonneg_of gapChan1
          (fun m ↦ ((isRelaxedMode_iff _).mp hxPos'.1 m).2.1)
          (fun l ↦ (hxPos'.2.2.2.2.2.1 l).1) 0)
      · rw [ulSINR_def, ulSignalNum_def, ulInterferencePlusNoise_def]
        simp only [Fin.sum_univ_one, Nat.cast_one, hb1, hgUL, hgDL]
        have hv_mem := hxPos'.2.2.2.2.2.1 0
        by_cases hal0 : xPos.alpha 0 0 = 0
        · simp [hal0]
        · have h1 : 0 < xPos.alpha 0 0 ^ 2 * (1 / 2) := by positivity
          have h2 : 0 ≤ xPos.varsigma 0 * xPos.alpha 0 0 ^ 2 * (1 / 2) :=
            mul_nonneg (mul_nonneg hv_mem.1 (sq_nonneg _)) (by norm_num)
          have hden_pos : 0 < 1 * (1 * xPos.varsigma 0 * xPos.alpha 0 0 ^ 2 * 1 * (1 / 2)) +
              1 * 1 * (1 * xPos.theta 0 0 ^ 2 * xPos.alpha 0 0 ^ 2 * (1 / 2) * 0 * (1 / 2)) +
              1 * xPos.alpha 0 0 ^ 2 * (1 / 2) := by linarith
          rw [div_le_iff₀ hden_pos]
          have hrw :
              1 * 1 * (Real.sqrt (1 * xPos.varsigma 0) * xPos.alpha 0 0 * (1 / 2)) ^ 2 =
              xPos.varsigma 0 * (xPos.alpha 0 0) ^ 2 * (1 / 4) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hv_mem.1])]; ring
          nlinarith [sq_nonneg (xPos.alpha 0 0)]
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
        simp only [Fin.sum_univ_one, Nat.cast_one, hgDL]
        have hth_sq : (xPos.theta 0 0) ^ 2 ≤ 2 := by
          have hle := hxPos'.2.2.2.2.1 0; simp only [Fin.sum_univ_one, hgDL, Nat.cast_one] at hle
          linarith
        have hvar0 := (hxPos'.2.2.2.2.2.1 0).1
        have hden_pos : 0 < 1 * 1 * (xPos.theta 0 0 ^ 2 * 1 * (1 / 2)) +
            1 * (xPos.varsigma 0 * 1) + 1 := by linarith [sq_nonneg (xPos.theta 0 0)]
        rw [div_le_iff₀ hden_pos]
        have hrw : (1 * Real.sqrt 1 * (xPos.theta 0 0 * (1 / 2))) ^ 2 =
            xPos.theta 0 0 ^ 2 / 4 := by simp [mul_pow]; ring
        linarith
    linarith

private def gap1XBin : NAFDVariables gapDim1 :=
  { a := fun _ ↦ 1, b := fun _ ↦ 0, theta := fun _ _ ↦ Real.sqrt 2,
    varsigma := fun _ ↦ 0, alpha := fun _ _ ↦ 0 }

private def gap1PBin : SEPenaltyPoint gapDim1 :=
  ⟨gap1XBin, fun _ ↦ 0, fun k ↦ dlSE gapDim1 gapChan1 gap1XBin k, canonicalUplinkAux gap1XBin⟩

private def gap1XEps (ε : ℝ) : NAFDVariables gapDim1 :=
  { a := fun _ ↦ 1 - ε, b := fun _ ↦ ε, theta := fun _ _ ↦ Real.sqrt (2 * (1 - ε)),
    varsigma := fun _ ↦ 1, alpha := fun _ _ ↦ 1 }

private def gap1AuxEps (ε : ℝ) : UplinkAuxVariables gapDim1 :=
  { omega := fun _ _ ↦ Real.sqrt ε, omegaBar := fun _ _ ↦ Real.sqrt ε,
    omegaTilde := fun _ _ ↦ Real.sqrt ε, omegaHat := fun _ _ _ ↦ Real.sqrt ε,
    alphaTilde := fun _ _ ↦ 1, alphaHat := fun _ _ ↦ ε,
    etaBar := fun _ _ ↦ 2 * (1 - ε), etaHat := fun _ _ _ _ ↦ 2 * ε * (1 - ε) }

private def gap1PEps (ε : ℝ) : SEPenaltyPoint gapDim1 :=
  ⟨gap1XEps ε, fun _ ↦ (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 4),
    fun k ↦ dlSE gapDim1 gapChan1 (gap1XEps ε) k, gap1AuxEps ε⟩

private lemma gap1PBin_feas :
    IsFeasibleSEBinary gapDim1 gapChan1 (fun _ ↦ 0) (fun _ ↦ 0) gap1PBin := by
  obtain ⟨hnn0, haux0, hsurr0⟩ := canonical_aux_feas_of_nonneg (c := gapChan1) (x := gap1XBin)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
  obtain ⟨_, hgDL, _, _, _, _, _⟩ := gapChan1_eval
  refine (isFeasibleSEBinary_iff _ _ _ _ _).mpr ⟨(isFeasibleSERelax_iff _ _ _ _ _).mpr
    ⟨(isFeasibleRelaxedBase_iff _ _).mpr
      ⟨(isRelaxedMode_iff _).mpr fun _ ↦ ⟨⟨zero_le_one, le_rfl⟩, le_rfl, zero_le_one⟩,
        fun _ ↦ by simp [gap1PBin, gap1XBin], fun _ _ ↦ Real.sqrt_nonneg _,
        fun _ _ ↦ by simp [gap1PBin, gap1XBin, hgDL], fun _ ↦ by simp [gap1PBin, gap1XBin, hgDL],
        fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ by simp [gap1PBin, gap1XBin]⟩,
     hnn0, haux0,
     fun l ↦ by
       simp only [gap1PBin]; rw [hsurr0 l, ulSE_def, ulSINR_def, ulSignalNum_def]
       simp [gap1XBin],
     fun _ ↦ le_rfl, fun _ ↦ le_rfl,
     fun k ↦ by
       simp only [gap1PBin]; rw [dlSE_def, dlSINR_def]
       exact logb_two_one_add_nonneg (div_nonneg (sq_nonneg _)
         (dlInterferencePlusNoise_pos gapChan1 gap1XBin (fun _ ↦ le_rfl) k).le)⟩,
    by simp [modePenalty_def, gap1PBin, gap1XBin]⟩

private lemma gap1PEps_feas {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsFeasibleSERelax gapDim1 gapChan1 (fun _ ↦ 0) (fun _ ↦ 0) (gap1PEps ε) := by
  obtain ⟨hpre, hgDL, hgUL, _, _, _, _⟩ := gapChan1_eval
  have h1e : 0 ≤ 1 - ε := by linarith
  have h2e : 0 ≤ 2 * (1 - ε) := by linarith
  refine (isFeasibleSERelax_iff _ _ _ _ _).mpr ⟨(isFeasibleRelaxedBase_iff _ _).mpr
    ⟨(isRelaxedMode_iff _).mpr fun _ ↦ by
       simp only [gap1PEps, gap1XEps]; exact ⟨⟨h1e, by linarith⟩, hε0.le, hε1.le⟩,
      fun _ ↦ by simp [gap1PEps, gap1XEps],
      fun _ _ ↦ by dsimp only [gap1PEps, gap1XEps]; exact Real.sqrt_nonneg _,
      fun _ _ ↦ by
        simp only [gap1PEps, gap1XEps, Nat.cast_one, one_mul, hgDL, Real.sq_sqrt h2e]; linarith,
      fun _ ↦ by
        simp only [gap1PEps, gap1XEps, Fin.sum_univ_one, hgDL, Nat.cast_one, div_one,
          Real.sq_sqrt h2e]; linarith,
      fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ by simp [gap1PEps, gap1XEps]⟩,
   (isNonnegAux_iff _).mpr ⟨fun _ _ ↦ Real.sqrt_nonneg _, fun _ _ ↦ Real.sqrt_nonneg _,
    fun _ _ ↦ Real.sqrt_nonneg _, fun _ _ _ ↦ Real.sqrt_nonneg _, fun _ _ ↦ zero_le_one,
    fun _ _ ↦ hε0.le, fun _ _ ↦ by simp only [gap1PEps, gap1AuxEps]; linarith,
    fun _ _ _ _ ↦ by simp only [gap1PEps, gap1AuxEps]; exact mul_nonneg (by linarith) h1e⟩,
   (isUplinkAuxFeasible_iff _ _).mpr
    ⟨fun _ _ ↦ by simp [gap1PEps, gap1XEps, gap1AuxEps, Real.sq_sqrt hε0.le],
     fun _ _ ↦ by simp [gap1PEps, gap1XEps, gap1AuxEps, Real.sq_sqrt hε0.le],
     fun _ _ ↦ by simp [gap1PEps, gap1XEps, gap1AuxEps],
     fun _ _ _ ↦ by simp [gap1PEps, gap1XEps, gap1AuxEps],
     fun _ _ ↦ by simp [gap1PEps, gap1XEps, gap1AuxEps],
     fun _ _ ↦ by simp [gap1PEps, gap1XEps, gap1AuxEps],
     fun _ _ ↦ by dsimp only [gap1PEps, gap1XEps, gap1AuxEps]; rw [Real.sq_sqrt h2e],
     fun _ _ _ _ ↦ by simp only [gap1PEps, gap1AuxEps]; ring_nf; rfl⟩,
   fun _ ↦ by
     simp only [gap1PEps]; rw [ulSurrogateSE_def, hpre, ulSurrogateNum_def, ulSurrogateDenom_def]
     simp only [Fin.sum_univ_one, Nat.cast_one, hgUL, hgDL, gap1AuxEps]
     have hN : (Real.sqrt (1 * 1) * (Real.sqrt ε * (1 / 2))) ^ 2 = ε / 4 := by
       rw [mul_one, Real.sqrt_one, one_mul, mul_pow, Real.sq_sqrt hε0.le]; ring
     have hD : 1 * (Real.sqrt ε ^ 2 * 1 * (1 / 2)) +
         1 * 1 * (2 * ε * (1 - ε) * 0 * (1 / 2) * (1 / 2)) + ε * (1 / 2) = ε := by
       rw [Real.sq_sqrt hε0.le]; ring
     rw [hN, hD, show (ε / 4) / ε = 1 / 4 from by field_simp],
   fun _ ↦ by dsimp only [gap1PEps]; rw [← hpre]; exact logb_two_one_add_nonneg (by norm_num),
   fun _ ↦ le_rfl,
   fun k ↦ by
     simp only [gap1PEps]; rw [dlSE_def, dlSINR_def]
     exact logb_two_one_add_nonneg (div_nonneg (sq_nonneg _)
       (dlInterferencePlusNoise_pos gapChan1 (gap1XEps ε) (fun _ ↦ zero_le_one) k).le)⟩

/-- Concrete counterexample to the unregularized Proposition 1 (`\eqref{Strong:Dualitly:hold}`
without `\delta \le \Phi_\ell`): for all `\lambda \ge 0` (and `\sup_{\lambda \ge 0}`), there is
a strict duality gap because `\Phi_\ell \to 0` as `b_0 = \varepsilon \to 0^+` keeps
`\widetilde{\mathcal{S}}_{\ul,0}` positive and constant while `a_0 = 1 - \varepsilon \to 1`
achieves the full DL rate and `modePenalty = 2(\varepsilon - \varepsilon^2) \to 0`. -/
theorem exists_strong_duality_gap_se_unregularized :
    ∃ (d : CellFreeDimensions) (c : ChannelStatistics d)
      (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ),
      {p | IsFeasibleSEBinary d c sUL sDL p}.Nonempty ∧
      (∀ lam ≥ 0,
        sInf ((sePenaltyLagrangian d lam) '' {p | IsFeasibleSERelax d c sUL sDL p}) <
          sInf ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
            {p | IsFeasibleSEBinary d c sUL sDL p})) ∧
      sSup ((fun lam : ℝ ↦
          sInf ((sePenaltyLagrangian d lam) '' {p | IsFeasibleSERelax d c sUL sDL p})) ''
            Set.Ici 0) <
        sInf ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
          {p | IsFeasibleSEBinary d c sUL sDL p}) := by
  let sUL : Fin gapDim1.numULUsers → ℝ := fun _ ↦ 0
  let sDL : Fin gapDim1.numDLUsers → ℝ := fun _ ↦ 0
  let uBin : ℝ := (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 4)
  let uDL_lim : ℝ := (1 / 2 : ℝ) * Real.logb 2 (1 + 1 / 6)
  obtain ⟨hpre, hgDL, _, _, _, _, _⟩ := gapChan1_eval
  have hBinInf_ge : -uBin ≤ sInf ((fun p : SEPenaltyPoint gapDim1 ↦ -(∑ l, p.qUL l) -
      ∑ k, p.qDL k) '' {p | IsFeasibleSEBinary gapDim1 gapChan1 sUL sDL p}) := by
    refine le_csInf ⟨_, ⟨gap1PBin, gap1PBin_feas, rfl⟩⟩ ?_; rintro _ ⟨p, hp, rfl⟩
    have hq := gap1_unreg_binary_bound hp
    dsimp only [uBin]; rw [Fin.sum_univ_one, Fin.sum_univ_one]; linarith
  have huDL_lim_pos : 0 < uDL_lim :=
    mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by norm_num))
  have hLag_le : ∀ lam ≥ 0,
      sInf ((sePenaltyLagrangian gapDim1 lam) ''
        {p | IsFeasibleSERelax gapDim1 gapChan1 sUL sDL p}) ≤ -(uBin + uDL_lim / 2) := by
    intro lam hlam
    have hBdd := bddBelow_sePenaltyLagrangian_isFeasibleSERelax
      (d := gapDim1) (c := gapChan1) (sUL := sUL) (sDL := sDL) hlam
    have hTend_dl : Filter.Tendsto (fun ε : ℝ ↦ dlSE gapDim1 gapChan1 (gap1XEps ε) 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds uDL_lim) := by
      let fDL : ℝ → ℝ := fun ε ↦ (1 / 2 : ℝ) * Real.logb 2 (1 + (1 - ε) / (2 * (3 - ε)))
      have hc : ContinuousAt fDL 0 := continuousAt_const.mul <|
        ((Real.continuousAt_log (by norm_num)).div_const _).comp
          (continuousAt_const.add ((continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by simp)))
      refine ((show fDL 0 = uDL_lim by dsimp [fDL, uDL_lim]; congr 2; norm_num) ▸
        hc.continuousWithinAt.tendsto).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε ⟨_, hε1⟩
      rw [dlSE_def, hpre, dlSINR_def, dlSignalStrength_def, dlInterferencePlusNoise_def]
      simp only [Fin.sum_univ_one, Nat.cast_one, hgDL, gap1XEps, fDL, Real.sqrt_one, one_mul,
        mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (1 - ε))]
      congr 2; have hne : (3 - ε : ℝ) ≠ 0 := by linarith
      field_simp; ring
    have hTend_pen : Filter.Tendsto (fun ε : ℝ ↦ lam * modePenalty (gap1XEps ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [show (fun ε : ℝ ↦ lam * modePenalty (gap1XEps ε)) = fun ε ↦ lam * (2 * (ε - ε ^ 2)) by
        ext ε; simp only [modePenalty_def, gap1XEps, Fin.sum_univ_one]; ring]
      simpa using (by fun_prop : ContinuousAt (fun ε : ℝ ↦ lam * (2 * (ε - ε ^ 2)))
        0).continuousWithinAt.tendsto
    have hTend_lag :
        Filter.Tendsto (fun ε : ℝ ↦ sePenaltyLagrangian gapDim1 lam (gap1PEps ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(uBin + uDL_lim))) := by
      rw [show (fun ε : ℝ ↦ sePenaltyLagrangian gapDim1 lam (gap1PEps ε)) =
        fun ε ↦ -uBin - dlSE gapDim1 gapChan1 (gap1XEps ε) 0 +
          lam * modePenalty (gap1XEps ε) by
        ext ε; rw [sePenaltyLagrangian_def]; dsimp only [gap1PEps, uBin]
        rw [Fin.sum_univ_one, Fin.sum_univ_one]]
      simpa [sub_eq_add_neg, add_assoc, add_comm] using
        (((tendsto_const_nhds (x := -uBin)).sub hTend_dl).add hTend_pen)
    obtain ⟨ε, hε_lt, hε_mem⟩ := ((hTend_lag.eventually
      (gt_mem_nhds (by linarith : -(uBin + uDL_lim) < -(uBin + uDL_lim / 2)))).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
    exact (csInf_le hBdd ⟨gap1PEps ε, gap1PEps_feas hε_mem.1 hε_mem.2, rfl⟩).trans hε_lt.le
  refine ⟨gapDim1, gapChan1, sUL, sDL, ⟨gap1PBin, gap1PBin_feas⟩,
    fun lam hlam ↦ (hLag_le lam hlam).trans_lt (by linarith), ?_⟩
  have hSup_le : sSup ((fun lam : ℝ ↦
      sInf ((sePenaltyLagrangian gapDim1 lam) ''
        {p | IsFeasibleSERelax gapDim1 gapChan1 sUL sDL p})) '' Set.Ici 0) ≤
      -(uBin + uDL_lim / 2) :=
    csSup_le ⟨_, ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨lam, hlam, hy⟩ ↦ hy ▸ hLag_le lam hlam
  linarith

private abbrev gapDim2 : CellFreeDimensions :=
  ⟨2, 1, 1, 1, 4, 2, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by norm_num, by norm_num⟩

private abbrev gapChan2 : ChannelStatistics gapDim2 :=
  ⟨1 / 2, 10, 1, fun m _ ↦ if m.val = 0 then 1 else 0, fun _ _ ↦ 1, fun _ _ ↦ 0,
    fun _ _ ↦ 0, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ by split_ifs <;> norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ rfl⟩

private lemma gapDim2_sum_ap (f : Fin gapDim2.numAPs → ℝ) :
    (∑ m, f m) = f 0 + f 1 := Fin.sum_univ_two f
private lemma gapDim2_sum_dl (f : Fin gapDim2.numDLUsers → ℝ) :
    (∑ k, f k) = f 0 := Fin.sum_univ_one f
private lemma gapDim2_sum_ul (f : Fin gapDim2.numULUsers → ℝ) :
    (∑ l, f l) = f 0 := Fin.sum_univ_one f

private lemma gapChan2_eval :
    prelogFactor gapDim2 = 1 / 2 ∧
      gammaDL gapChan2 0 0 = 1 / 2 ∧ gammaDL gapChan2 1 0 = 0 ∧
      (∀ m l, gammaUL gapChan2 m l = 1 / 2) ∧ (∀ m l, gapChan2.betaUL m l = 1) ∧
      (∀ k l, gapChan2.betaDU k l = 0) ∧
      (∀ m k, gapChan2.betaDL m k = if m.val = 0 then 1 else 0) ∧
      (∀ m i, gapChan2.betaAP m i = 0) :=
  ⟨by rw [prelogFactor_def]; norm_num, by rw [gammaDL_def]; norm_num,
   by rw [gammaDL_def]; norm_num, fun _ _ ↦ by rw [gammaUL_def]; norm_num,
   fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private lemma gap2_binary_bound {p : SEPenaltyPoint gapDim2}
    (hp : IsFeasibleSEBinaryCompact gapDim2 gapChan2 (fun _ ↦ 0) (fun _ ↦ 0) 1 2 p) :
    p.qUL 0 + p.qDL 0 ≤
      (1 / 2 : ℝ) * Real.logb 2 (5 / 4) + (1 / 2 : ℝ) * Real.logb 2 (16 / 11) := by
  have hAnt : (gapDim2.numAntennas : ℝ) = 1 := by norm_num
  obtain ⟨hpre, hgDL0, hgDL1, hgUL, _, hbDU, hbDL, _⟩ := gapChan2_eval
  have hsum2 := gapDim2_sum_ap; have hsumDL := gapDim2_sum_dl; have hsumUL := gapDim2_sum_ul
  have hpB := (isFeasibleSEBinaryCompact_iff _ _ _ _ _ _ _).mp hp
  have hpC := (isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mp hpB.1
  have hpR := (isFeasibleSERelax_iff _ _ _ _ _).mp hpC.1
  obtain ⟨xPos, hxPos, _, _, hpen_eq, _, hdl_eq, hul_le⟩ :=
    exists_nonneg_alpha_lift_of_isFeasibleSERelax hpC.1
  have hxPos' := (isFeasibleRelaxedBase_iff _ _).mp hxPos
  have hbinPos := (modePenalty_nonpos_iff_isBinaryMode hxPos'.1).mp (hpen_eq.trans_le hpB.2)
  have hqU_le := (hpR.2.2.2.1 0).trans (hul_le 0)
  have hqD_le := (hpR.2.2.2.2.2.1 0).trans_eq (hdl_eq 0).symm
  rcases ((isBinaryMode_iff _).mp hbinPos 0).1 with ha0 | ha1
  · have hth0 : xPos.theta 0 0 = 0 := by
      have hle := hxPos'.2.2.2.1 0 0; rw [ha0, hAnt, hgDL0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hdl_zero : dlSE gapDim2 gapChan2 xPos 0 = 0 := by
      simp [dlSE_def, dlSINR_def, dlSignalStrength_def, hsum2, hth0, hgDL1]
    have hul_le_half : ulSE gapDim2 gapChan2 xPos 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (3 / 2) := by
      rw [ulSE_def, hpre]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]; refine logb_two_one_add_le ?_ ?_
      · rw [ulSINR_def, ulSignalNum_def]
        exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) gapChan2.ulMaxPower_pos.le)
          (sq_nonneg _)) (ulInterferencePlusNoise_nonneg_of gapChan2
          (fun m ↦ ((isRelaxedMode_iff _).mp hxPos'.1 m).2.1)
          (fun l ↦ (hxPos'.2.2.2.2.2.1 l).1) 0)
      · rw [ulSINR_def, ulSignalNum_def, ulInterferencePlusNoise_def]
        simp only [hsum2, hsumUL, hAnt, hgUL, mul_zero, zero_mul, add_zero]
        set A0 := xPos.b 0 * (xPos.alpha 0 0) ^ 2; set A1 := xPos.b 1 * (xPos.alpha 1 0) ^ 2
        have hm0 := ((isRelaxedMode_iff _).mp hxPos'.1 0).2
        have hm1 := ((isRelaxedMode_iff _).mp hxPos'.1 1).2
        have hv0 := hxPos'.2.2.2.2.2.1 0
        have hA0_nn : 0 ≤ A0 := mul_nonneg hm0.1 (sq_nonneg _)
        have hA1_nn : 0 ≤ A1 := mul_nonneg hm1.1 (sq_nonneg _)
        by_cases hA_zero : A0 + A1 = 0
        · have ht0 : Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 = 0 := by
            rcases mul_eq_zero.mp (by linarith : A0 = 0) with h | h <;>
              [simp [h]; simp [sq_eq_zero_iff.mp h]]
          have ht1 : Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0 = 0 := by
            rcases mul_eq_zero.mp (by linarith : A1 = 0) with h | h <;>
              [simp [h]; simp [sq_eq_zero_iff.mp h]]
          have hz0 : Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 * (1 / 2) +
              Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0 * (1 / 2) = 0 := by
            rw [ht0, ht1]; ring
          change (1 * 1 * (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 * (1 / 2) +
            Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0 * (1 / 2)) ^ 2) / _ ≤ 1 / 2
          rw [hz0, zero_pow two_ne_zero, mul_zero, zero_div]; norm_num
        · have hA_pos : 0 < A0 + A1 := lt_of_le_of_ne (add_nonneg hA0_nn hA1_nn) (Ne.symm hA_zero)
          have hden_eq : 1 * (xPos.b 0 * xPos.varsigma 0 * xPos.alpha 0 0 ^ 2 * 1 * (1 / 2) +
              xPos.b 1 * xPos.varsigma 0 * xPos.alpha 1 0 ^ 2 * 1 * (1 / 2)) +
              (xPos.b 0 * xPos.alpha 0 0 ^ 2 * (1 / 2) +
                xPos.b 1 * xPos.alpha 1 0 ^ 2 * (1 / 2)) =
              (A0 + A1) * (xPos.varsigma 0 + 1) / 2 := by dsimp [A0, A1]; ring
          have hcs : (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 * (1 / 2) +
              Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0 * (1 / 2)) ^ 2 ≤
              2 * ((Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 * (1 / 2)) ^ 2 +
              (Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0 * (1 / 2)) ^ 2) := by
            nlinarith [sq_nonneg (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 *
              (1 / 2) - Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0 * (1 / 2))]
          have hrw :
              (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 * (1 / 2)) ^ 2 +
              (Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0 * (1 / 2)) ^ 2 =
              xPos.varsigma 0 * (A0 + A1) / 4 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hm0.1 hv0.1),
              Real.sq_sqrt (mul_nonneg hm1.1 hv0.1)]; dsimp [A0, A1]; ring
          change (1 * 1 * (Real.sqrt (xPos.b 0 * xPos.varsigma 0) * xPos.alpha 0 0 * (1 / 2) +
            Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0 * (1 / 2)) ^ 2) / _ ≤ 1 / 2
          rw [hden_eq]
          refine div_le_of_le_mul₀ (div_nonneg (mul_nonneg hA_pos.le (by linarith [hv0.1]))
            zero_le_two) (by norm_num) ?_
          nlinarith [hv0.2, hA_pos]
    have hlog_cmp : Real.logb 2 (3 / 2) ≤ Real.logb 2 (5 / 4) + Real.logb 2 (16 / 11) := by
      rw [← Real.logb_mul (by norm_num) (by norm_num)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have hb0 : xPos.b 0 = 0 := by linarith [hxPos'.2.1 0]
    have hdl_le_uDL0 : dlSE gapDim2 gapChan2 xPos 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (16 / 11) := by
      rw [dlSE_def, hpre]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [show (16 / 11 : ℝ) = 1 + 5 / 11 by norm_num]; refine logb_two_one_add_le ?_ ?_
      · rw [dlSINR_def]; exact div_nonneg (sq_nonneg _)
          (dlInterferencePlusNoise_pos gapChan2 xPos (fun l ↦ (hxPos'.2.2.2.2.2.1 l).1) 0).le
      · have hdlP : gapChan2.dlMaxPower = 10 := rfl
        have hulP : gapChan2.ulMaxPower = 1 := rfl
        have hbd0 : gapChan2.betaDL 0 0 = 1 := rfl
        have hbd1 : gapChan2.betaDL 1 0 = 0 := rfl
        rw [dlSINR_def, dlSignalStrength_def, dlInterferencePlusNoise_def, hsumDL, hsum2, hsum2,
          hsumUL, hAnt, hdlP, hulP, hgDL0, hgDL1, hbDU, hbd0, hbd1]
        have hth_sq : (xPos.theta 0 0) ^ 2 ≤ 2 := by
          have hle := hxPos'.2.2.2.2.1 0; rw [hsumDL, hgDL0, hAnt] at hle; linarith
        have hden_pos : 0 < 10 * 1 * (xPos.theta 0 0 ^ 2 * 1 * (1 / 2) +
            xPos.theta 1 0 ^ 2 * 0 * 0) + 1 * (xPos.varsigma 0 * 0) + 1 := by
          linarith [sq_nonneg (xPos.theta 0 0)]
        rw [div_le_iff₀ hden_pos]
        have hsig : (1 * Real.sqrt 10 * (xPos.theta 0 0 * (1 / 2) + xPos.theta 1 0 * 0)) ^ 2 =
            5 / 2 * xPos.theta 0 0 ^ 2 := by
          rw [mul_zero, add_zero, one_mul, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
        linarith
    have hul_le_uUL0 : ulSE gapDim2 gapChan2 xPos 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (5 / 4) := by
      rw [ulSE_def, hpre]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num]; refine logb_two_one_add_le ?_ ?_
      · rw [ulSINR_def, ulSignalNum_def]
        exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) gapChan2.ulMaxPower_pos.le)
          (sq_nonneg _)) (ulInterferencePlusNoise_nonneg_of gapChan2
          (fun m ↦ ((isRelaxedMode_iff _).mp hxPos'.1 m).2.1)
          (fun l ↦ (hxPos'.2.2.2.2.2.1 l).1) 0)
      · rw [ulSINR_def, ulSignalNum_def, ulInterferencePlusNoise_def]
        simp only [hsum2, hsumUL, hAnt, hb0, hgUL, mul_zero, zero_mul, add_zero, zero_add]
        have hm1 := ((isRelaxedMode_iff _).mp hxPos'.1 1).2
        have hv0 := hxPos'.2.2.2.2.2.1 0
        by_cases hA1 : xPos.b 1 * xPos.alpha 1 0 ^ 2 = 0
        · have ht1 : Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0 = 0 := by
            rcases mul_eq_zero.mp hA1 with h | h <;> [simp [h]; simp [sq_eq_zero_iff.mp h]]
          rw [Real.sqrt_zero, zero_mul, zero_mul, zero_add, ht1, zero_mul,
            zero_pow two_ne_zero, mul_zero, zero_div]; norm_num
        · have hpos1 : 0 < xPos.b 1 * xPos.alpha 1 0 ^ 2 * (1 / 2) :=
            mul_pos (lt_of_le_of_ne (mul_nonneg hm1.1 (sq_nonneg _)) (Ne.symm hA1)) (by norm_num)
          have hnn1 : 0 ≤ xPos.b 1 * xPos.varsigma 0 * xPos.alpha 1 0 ^ 2 * (1 / 2) :=
            mul_nonneg (mul_nonneg (mul_nonneg hm1.1 hv0.1) (sq_nonneg _)) (by norm_num)
          rw [div_le_iff₀ (by linarith : 0 < 1 * (xPos.b 1 * xPos.varsigma 0 *
            xPos.alpha 1 0 ^ 2 * 1 * (1 / 2)) + xPos.b 1 * xPos.alpha 1 0 ^ 2 * (1 / 2))]
          have hrw : 1 * 1 * (Real.sqrt 0 * xPos.alpha 0 0 * (1 / 2) +
              Real.sqrt (xPos.b 1 * xPos.varsigma 0) * xPos.alpha 1 0 * (1 / 2)) ^ 2 =
              xPos.varsigma 0 * (xPos.b 1 * xPos.alpha 1 0 ^ 2) / 4 := by
            rw [Real.sqrt_zero, zero_mul, zero_mul, zero_add, mul_pow, mul_pow,
              Real.sq_sqrt (mul_nonneg hm1.1 hv0.1)]; ring
          nlinarith [hv0.2, mul_nonneg hm1.1 (sq_nonneg (xPos.alpha 1 0))]
    linarith

private def gap2XOpt : NAFDVariables gapDim2 :=
  { a := fun m ↦ if m.val = 0 then 1 else 0, b := fun m ↦ if m.val = 0 then 0 else 1,
    theta := fun m _ ↦ if m.val = 0 then Real.sqrt 2 else 0,
    varsigma := fun _ ↦ 1, alpha := fun m _ ↦ if m.val = 0 then 0 else 1 }

private def gap2POpt : SEPenaltyPoint gapDim2 :=
  ⟨gap2XOpt, fun l ↦ ulSE gapDim2 gapChan2 gap2XOpt l,
    fun k ↦ dlSE gapDim2 gapChan2 gap2XOpt k, canonicalUplinkAux gap2XOpt⟩

private def gap2XEps (ε : ℝ) : NAFDVariables gapDim2 :=
  { a := fun m ↦ if m.val = 0 then 1 - ε ^ 2 else 0,
    b := fun m ↦ if m.val = 0 then ε ^ 2 else 1,
    theta := fun m _ ↦ if m.val = 0 then Real.sqrt (2 * (1 - ε ^ 2)) else 0,
    varsigma := fun _ ↦ 1, alpha := fun _ _ ↦ 1 }

private def gap2AuxEps (ε : ℝ) : UplinkAuxVariables gapDim2 :=
  { omega := fun m _ ↦ if m.val = 0 then ε else 1,
    omegaBar := fun m _ ↦ if m.val = 0 then ε else 1,
    omegaTilde := fun m _ ↦ if m.val = 0 then ε else 1,
    omegaHat := fun m _ _ ↦ if m.val = 0 then ε else 1,
    alphaTilde := fun _ _ ↦ 1, alphaHat := fun m _ ↦ if m.val = 0 then ε ^ 2 else 1,
    etaBar := fun i _ ↦ if i.val = 0 then 2 * (1 - ε ^ 2) else 0,
    etaHat := fun m i _ _ ↦ (if m.val = 0 then ε ^ 2 else 1) *
      (if i.val = 0 then 2 * (1 - ε ^ 2) else 0) }

private def gap2PEps (ε : ℝ) : SEPenaltyPoint gapDim2 :=
  ⟨gap2XEps ε, fun l ↦ ulSurrogateSE gapDim2 gapChan2 (gap2AuxEps ε) l,
    fun k ↦ dlSE gapDim2 gapChan2 (gap2XEps ε) k, gap2AuxEps ε⟩

private lemma gap2POpt_feas :
    IsFeasibleSEBinaryCompact gapDim2 gapChan2 (fun _ ↦ 0) (fun _ ↦ 0) 1 2 gap2POpt := by
  obtain ⟨_, hgDL0, hgDL1, hgUL, _, _, _, _⟩ := gapChan2_eval
  obtain ⟨hnnO, hauxO, hsurrO⟩ := canonical_aux_feas_of_nonneg (c := gapChan2) (x := gap2XOpt)
    (fun m ↦ by simp only [gap2XOpt]; split_ifs <;> norm_num) (fun _ ↦ zero_le_one)
    (fun m _ ↦ by simp only [gap2XOpt]; split_ifs <;> norm_num)
  refine (isFeasibleSEBinaryCompact_iff _ _ _ _ _ _ _).mpr
    ⟨(isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mpr ⟨(isFeasibleSERelax_iff _ _ _ _ _).mpr
      ⟨(isFeasibleRelaxedBase_iff _ _).mpr
        ⟨(isRelaxedMode_iff _).mpr fun m ↦ by
           simp only [gap2POpt, gap2XOpt]; split_ifs <;> norm_num,
         fun m ↦ by simp only [gap2POpt, gap2XOpt]; split_ifs <;> norm_num,
         fun m _ ↦ by
           simp only [gap2POpt, gap2XOpt]; split_ifs <;> [exact Real.sqrt_nonneg 2; exact le_rfl],
         fun m k ↦ by
           rw [Fin.eq_zero k]
           fin_cases m <;> [simp [gap2POpt, gap2XOpt, hgDL0]; simp [gap2POpt, gap2XOpt, hgDL1]],
         fun m ↦ by
           rw [Fin.sum_univ_one]
           fin_cases m <;> [simp [gap2POpt, gap2XOpt, hgDL0]; simp [gap2POpt, gap2XOpt, hgDL1]],
         fun _ ↦ ⟨zero_le_one, le_rfl⟩,
         fun m _ ↦ by simp only [gap2POpt, gap2XOpt]; split_ifs <;> norm_num⟩,
       hnnO, hauxO, fun l ↦ (hsurrO l).ge,
       fun l ↦ by
         simp only [gap2POpt]; rw [ulSE_def, ulSINR_def, ulSignalNum_def]
         exact logb_two_one_add_nonneg (div_nonneg (by positivity)
           (ulInterferencePlusNoise_nonneg_of gapChan2
             (fun m ↦ by simp only [gap2XOpt]; split_ifs <;> norm_num) (fun _ ↦ zero_le_one) l)),
       fun _ ↦ le_rfl,
       fun k ↦ by
         simp only [gap2POpt]; rw [dlSE_def, dlSINR_def]
         exact logb_two_one_add_nonneg (div_nonneg (sq_nonneg _)
           (dlInterferencePlusNoise_pos gapChan2 gap2XOpt (fun _ ↦ zero_le_one) k).le)⟩,
     fun l ↦ by
       rw [Fin.eq_zero l]; simp only [gap2POpt]; rw [ulSurrogateDenom_def]
       simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgUL, hgDL0, hgDL1,
         gap2XOpt, canonicalUplinkAux_omegaHat, canonicalUplinkAux_etaHat,
         canonicalUplinkAux_alphaHat]; norm_num,
     (isCompactAuxBox_iff _ _).mpr
      ⟨fun m _ ↦ by
         simp only [gap2POpt, gap2XOpt]
         split_ifs <;> [exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; norm_num],
       fun m _ ↦ by simp [gap2POpt, gap2XOpt]; split_ifs <;> norm_num,
       fun m _ _ ↦ by simp [gap2POpt, gap2XOpt]; split_ifs <;> norm_num,
       fun m _ ↦ by simp [gap2POpt, gap2XOpt]; split_ifs <;> norm_num,
       fun m _ ↦ by simp [gap2POpt, gap2XOpt]; split_ifs <;> norm_num,
       fun i _ ↦ by simp [gap2POpt, gap2XOpt]; split_ifs <;> norm_num,
       fun m i _ _ ↦ by simp [gap2POpt, gap2XOpt]; split_ifs <;> norm_num⟩⟩,
    by simp [modePenalty_def, gap2POpt, gap2XOpt]⟩

private lemma gap2POpt_val :
    -(∑ l, gap2POpt.qUL l) - ∑ k, gap2POpt.qDL k =
      -((1 / 2 : ℝ) * Real.logb 2 (5 / 4) + (1 / 2 : ℝ) * Real.logb 2 (16 / 11)) := by
  obtain ⟨hpre, hgDL0, hgDL1, hgUL, _, _, _, _⟩ := gapChan2_eval
  rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp only [gap2POpt]
  have hD : dlSE gapDim2 gapChan2 gap2XOpt 0 = (1 / 2 : ℝ) * Real.logb 2 (16 / 11) := by
    rw [dlSE_def, hpre, dlSINR_def, dlSignalStrength_def, dlInterferencePlusNoise_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgDL0, hgDL1, Fin.val_zero,
      Fin.val_one, ↓reduceIte, one_ne_zero, gap2XOpt]
    congr 2; rw [mul_zero, add_zero, one_mul, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  have hU : ulSE gapDim2 gapChan2 gap2XOpt 0 = (1 / 2 : ℝ) * Real.logb 2 (5 / 4) := by
    rw [ulSE_def, hpre, ulSINR_def, ulSignalNum_def, ulInterferencePlusNoise_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgUL, hgDL0, hgDL1, Fin.val_zero,
      Fin.val_one, ↓reduceIte, one_ne_zero, gap2XOpt]
    congr 2; norm_num
  rw [hD, hU]; ring

private lemma gap2PEps_feas {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IsFeasibleSERelaxCompact gapDim2 gapChan2 (fun _ ↦ 0) (fun _ ↦ 0) 1 2 (gap2PEps ε) := by
  obtain ⟨_, hgDL0, hgDL1, hgUL, _, _, _, _⟩ := gapChan2_eval
  have hε_sq0 : 0 ≤ ε ^ 2 := sq_nonneg ε
  have hε_sq1 : ε ^ 2 < 1 / 4 := by nlinarith
  have h2e : 0 ≤ 2 * (1 - ε ^ 2) := by linarith
  have hNn_aux : IsNonnegAux (gap2AuxEps ε) := (isNonnegAux_iff _).mpr
    ⟨fun m _ ↦ by simp only [gap2AuxEps]; split_ifs <;> [exact hε0.le; exact zero_le_one],
     fun m _ ↦ by simp only [gap2AuxEps]; split_ifs <;> [exact hε0.le; exact zero_le_one],
     fun m _ ↦ by simp only [gap2AuxEps]; split_ifs <;> [exact hε0.le; exact zero_le_one],
     fun m _ _ ↦ by simp only [gap2AuxEps]; split_ifs <;> [exact hε0.le; exact zero_le_one],
     fun _ _ ↦ zero_le_one,
     fun m _ ↦ by simp only [gap2AuxEps]; split_ifs <;> [exact hε_sq0; exact zero_le_one],
     fun i _ ↦ by simp only [gap2AuxEps]; split_ifs <;> linarith,
     fun m i _ _ ↦ by
       simp only [gap2AuxEps]; refine mul_nonneg ?_ ?_ <;> split_ifs <;>
         first | exact hε_sq0 | exact zero_le_one | linarith⟩
  refine (isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mpr ⟨(isFeasibleSERelax_iff _ _ _ _ _).mpr
    ⟨(isFeasibleRelaxedBase_iff _ _).mpr
      ⟨(isRelaxedMode_iff _).mpr fun m ↦ by
         simp only [gap2PEps, gap2XEps]
         split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
       fun m ↦ by simp only [gap2PEps, gap2XEps]; split_ifs <;> ring,
       fun m _ ↦ by
         simp only [gap2PEps, gap2XEps]; split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl],
       fun m k ↦ by
         rw [Fin.eq_zero k]; revert m; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
         · simp only [gap2PEps, gap2XEps, Fin.val_zero, ↓reduceIte, Nat.cast_one, one_mul,
             hgDL0, Real.sq_sqrt h2e]
           linarith
         · simp [gap2PEps, gap2XEps, hgDL1],
       fun m ↦ by
         rw [Fin.sum_univ_one]; revert m; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
         · simp only [gap2PEps, gap2XEps, Fin.val_zero, ↓reduceIte, Nat.cast_one, div_one,
             hgDL0, Real.sq_sqrt h2e]
           linarith
         · simp [gap2PEps, gap2XEps, hgDL1],
       fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ by simp [gap2PEps, gap2XEps]⟩,
     hNn_aux,
     (isUplinkAuxFeasible_iff _ _).mpr
      ⟨fun m _ ↦ by simp only [gap2PEps, gap2XEps, gap2AuxEps]; split_ifs <;> simp,
       fun m _ ↦ by simp only [gap2PEps, gap2XEps, gap2AuxEps]; split_ifs <;> simp,
       fun m _ ↦ by simp only [gap2PEps, gap2XEps, gap2AuxEps]; split_ifs <;> rw [mul_one],
       fun m _ _ ↦ by simp only [gap2PEps, gap2XEps, gap2AuxEps]; split_ifs <;> rw [mul_one],
       fun _ _ ↦ by simp [gap2PEps, gap2XEps, gap2AuxEps],
       fun m _ ↦ by simp only [gap2PEps, gap2XEps, gap2AuxEps]; split_ifs <;> rw [mul_one],
       fun i k ↦ by
         rw [Fin.eq_zero k]; simp only [gap2PEps, gap2XEps, gap2AuxEps]
         split_ifs <;> [rw [Real.sq_sqrt h2e]; norm_num],
       fun _ _ _ _ ↦ le_rfl⟩,
     fun _ ↦ le_rfl,
     fun l ↦ by
       simp only [gap2PEps]; rw [ulSurrogateSE_def]
       exact logb_two_one_add_nonneg (div_nonneg (sq_nonneg _)
         (ulSurrogateDenom_nonneg_of gapChan2 hNn_aux l)),
     fun _ ↦ le_rfl,
     fun k ↦ by
       simp only [gap2PEps]; rw [dlSE_def, dlSINR_def]
       exact logb_two_one_add_nonneg (div_nonneg (sq_nonneg _)
         (dlInterferencePlusNoise_pos gapChan2 (gap2XEps ε) (fun _ ↦ zero_le_one) k).le)⟩,
   fun l ↦ by
     rw [Fin.eq_zero l]; simp only [gap2PEps]; rw [ulSurrogateDenom_def]
     simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgUL, hgDL0, hgDL1,
       gap2AuxEps, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]; linarith,
   (isCompactAuxBox_iff _ _).mpr
    ⟨fun m _ ↦ by
       simp only [gap2PEps, gap2XEps]
       split_ifs <;> [exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩; norm_num],
     fun m _ ↦ by simp only [gap2PEps, gap2AuxEps]; split_ifs <;> linarith,
     fun m _ _ ↦ by simp only [gap2PEps, gap2AuxEps]; split_ifs <;> linarith,
     fun _ _ ↦ by simp [gap2PEps, gap2AuxEps],
     fun m _ ↦ by simp only [gap2PEps, gap2AuxEps]; split_ifs <;> linarith,
     fun i _ ↦ by simp only [gap2PEps, gap2AuxEps]; split_ifs <;> linarith,
     fun m i _ _ ↦ by simp only [gap2PEps, gap2AuxEps]; split_ifs <;> nlinarith⟩⟩

private lemma gap2PEps_growth {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    modePenalty (gap2PEps ε).x ≤ 2 * ε ^ 2 ∧
      -(∑ l, (gap2PEps ε).qUL l) - ∑ k, (gap2PEps ε).qDL k ≤
        -((1 / 2 : ℝ) * Real.logb 2 (5 / 4) + (1 / 2 : ℝ) * Real.logb 2 (16 / 11)) -
          ((1 / 16 : ℝ) / Real.log 2) * ε := by
  obtain ⟨hpre, hgDL0, hgDL1, hgUL, _, _, _, _⟩ := gapChan2_eval
  have hε_sq1 : ε ^ 2 < 1 / 16 := by nlinarith
  have hC_le : modePenalty (gap2PEps ε).x ≤ 2 * ε ^ 2 := by
    rw [modePenalty_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [gap2PEps, gap2XEps, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    nlinarith [pow_nonneg hε0.le 4]
  let uUL0 : ℝ := (1 / 2 : ℝ) * Real.logb 2 (5 / 4)
  let uDL0 : ℝ := (1 / 2 : ℝ) * Real.logb 2 (16 / 11)
  have hUL_eval : (gap2PEps ε).qUL 0 - uUL0 = (1 / 2 : ℝ) *
      Real.logb 2 (((4 + 4 * ε ^ 2 + (1 + ε) ^ 2) / (4 * (1 + ε ^ 2))) / (5 / 4)) := by
    simp only [gap2PEps]; rw [ulSurrogateSE_def, hpre, ulSurrogateNum_def, ulSurrogateDenom_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgUL, gap2AuxEps, Fin.val_zero,
      Fin.val_one, ↓reduceIte, one_ne_zero, mul_zero, zero_mul, add_zero]
    dsimp [uUL0]
    rw [mul_one, Real.sqrt_one, one_mul, ← mul_sub,
      ← Real.logb_div (by positivity) (by positivity)]
    congr 2; field_simp; ring
  have hDL_eval : uDL0 - (gap2PEps ε).qDL 0 = (1 / 2 : ℝ) *
      Real.logb 2 ((16 / 11) / ((16 - 15 * ε ^ 2) / (11 - 10 * ε ^ 2))) := by
    simp only [gap2PEps]; rw [dlSE_def, hpre, dlSINR_def, dlSignalStrength_def,
      dlInterferencePlusNoise_def]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Nat.cast_one, hgDL0, hgDL1, gap2XEps,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    dsimp [uDL0]
    rw [mul_zero, add_zero, one_mul, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by nlinarith : 0 ≤ 2 * (1 - ε ^ 2))]
    have hden : (10 * 1 * (2 * (1 - ε ^ 2) * 1 * (1 / 2) + 0 ^ 2 * 0 * 0) +
        1 * (1 * 0) + 1 : ℝ) = 11 - 10 * ε ^ 2 := by ring
    have hne : (11 - 10 * ε ^ 2 : ℝ) ≠ 0 := by nlinarith
    have hrat : 1 + 10 * (2 * (1 - ε ^ 2) * (1 / 2) ^ 2) / (11 - 10 * ε ^ 2) =
        (16 - 15 * ε ^ 2) / (11 - 10 * ε ^ 2) := by field_simp; ring
    rw [hden, hrat, ← mul_sub, ← Real.logb_div (by norm_num)
      (div_pos (by nlinarith) (by nlinarith)).ne']
  have hUL_gain : (ε / 6 : ℝ) / Real.log 2 ≤ (gap2PEps ε).qUL 0 - uUL0 := by
    rw [hUL_eval, Real.logb]
    have hne : (1 + ε ^ 2 : ℝ) ≠ 0 := by positivity
    have hrat : ((4 + 4 * ε ^ 2 + (1 + ε) ^ 2) / (4 * (1 + ε ^ 2))) / (5 / 4) =
        1 + (2 * ε) / (5 * (1 + ε ^ 2)) := by field_simp; ring
    have hd : 1 + (2 * ε) / (5 * (1 + ε ^ 2)) =
        (5 + 2 * ε + 5 * ε ^ 2) / (5 * (1 + ε ^ 2)) := by field_simp; ring
    have hlog : Real.log (1 + (2 * ε) / (5 * (1 + ε ^ 2))) ≥ ε / 3 := by
      have h1 := Real.one_sub_inv_le_log_of_pos
        (by positivity : 0 < 1 + (2 * ε) / (5 * (1 + ε ^ 2)))
      have h2 : ε / 3 ≤ 1 - (1 + (2 * ε) / (5 * (1 + ε ^ 2)))⁻¹ := by
        rw [hd, inv_div, one_sub_div (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ε]
      linarith
    rw [hrat, mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith)
      (Real.log_pos (by norm_num)).le
  have hDL_loss : uDL0 - (gap2PEps ε).qDL 0 ≤ (ε ^ 2 / 4 : ℝ) / Real.log 2 := by
    rw [hDL_eval, Real.logb]
    have h1 : (11 - 10 * ε ^ 2 : ℝ) ≠ 0 := by nlinarith
    have h2 : (16 - 15 * ε ^ 2 : ℝ) ≠ 0 := by nlinarith
    have hrat : (16 / 11) / ((16 - 15 * ε ^ 2) / (11 - 10 * ε ^ 2)) =
        1 + (5 * ε ^ 2) / (11 * (16 - 15 * ε ^ 2)) := by field_simp; ring
    have hpos : 0 < 1 + (5 * ε ^ 2) / (11 * (16 - 15 * ε ^ 2)) := by
      have : 0 < 16 - 15 * ε ^ 2 := by nlinarith
      positivity
    have hlog : Real.log (1 + (5 * ε ^ 2) / (11 * (16 - 15 * ε ^ 2))) ≤ ε ^ 2 / 2 := by
      have := Real.log_le_sub_one_of_pos hpos
      have : (5 * ε ^ 2) / (11 * (16 - 15 * ε ^ 2)) ≤ ε ^ 2 / 2 := by
        rw [div_le_iff₀ (by nlinarith)]; nlinarith [sq_nonneg ε]
      linarith
    rw [hrat, mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith)
      (Real.log_pos (by norm_num)).le
  refine ⟨hC_le, ?_⟩
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := div_le_div_of_nonneg_right (by nlinarith : ε ^ 2 / 4 ≤ ε / 16) hln2.le
  have := div_le_div_of_nonneg_right (by linarith : ε / 8 ≤ ε / 6) hln2.le
  have : (ε / 8 : ℝ) / Real.log 2 - (ε / 16) / Real.log 2 =
      ((1 / 16 : ℝ) / Real.log 2) * ε := by ring
  dsimp [uUL0, uDL0] at hUL_gain hDL_loss; linarith

/-- Concrete counterexample showing that even on the compactified domain
`\mathcal{F}_{\delta, R}` (`IsFeasibleSERelaxCompact`), Proposition 1's finite-`\lambda` exact
penalty claim fails for EVERY finite `\lambda \ge 0`, because quadratic penalty growth
`C(\varepsilon) \le 2\varepsilon^2` coexists with linear UL surrogate gain `\Omega(\varepsilon)`.
-/
theorem exists_finite_lambda_gap_se_compact :
    ∃ (d : CellFreeDimensions) (c : ChannelStatistics d)
      (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (δ R : ℝ),
      0 < δ ∧ 0 ≤ R ∧
      {p | IsFeasibleSEBinaryCompact d c sUL sDL δ R p}.Nonempty ∧
      ∀ lam ≥ 0,
        sInf ((sePenaltyLagrangian d lam) ''
            {p | IsFeasibleSERelaxCompact d c sUL sDL δ R p}) <
          sInf ((fun p : SEPenaltyPoint d ↦ -(∑ l, p.qUL l) - (∑ k, p.qDL k)) ''
            {p | IsFeasibleSEBinaryCompact d c sUL sDL δ R p}) ∧
        ∀ p, IsFeasibleSEBinaryCompact d c sUL sDL δ R p →
          ¬ IsMinOn (sePenaltyLagrangian d lam)
              {p | IsFeasibleSERelaxCompact d c sUL sDL δ R p} p := by
  let sUL : Fin gapDim2.numULUsers → ℝ := fun _ ↦ 0
  let sDL : Fin gapDim2.numDLUsers → ℝ := fun _ ↦ 0
  let pStarVal : ℝ :=
    -((1 / 2 : ℝ) * Real.logb 2 (5 / 4) + (1 / 2 : ℝ) * Real.logb 2 (16 / 11))
  have hpStar_eq : sInf ((fun p : SEPenaltyPoint gapDim2 ↦ -(∑ l, p.qUL l) - ∑ k, p.qDL k) ''
      {p | IsFeasibleSEBinaryCompact gapDim2 gapChan2 sUL sDL 1 2 p}) = pStarVal := by
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨gap2POpt, gap2POpt_feas, rfl⟩⟩ fun _ ⟨p, hp, hy⟩ ↦ by
      have hq := gap2_binary_bound hp
      subst hy; dsimp only [pStarVal]; rw [Fin.sum_univ_one, Fin.sum_univ_one]; linarith)
    exact (csInf_le ((bddBelow_seBinary_obj gapChan2 sUL sDL).mono (Set.image_mono fun _ hp ↦
        let h := (isFeasibleSEBinaryCompact_iff _ _ _ _ _ _ _).mp hp
        (isFeasibleSEBinary_iff _ _ _ _ _).mpr
          ⟨((isFeasibleSERelaxCompact_iff _ _ _ _ _ _ _).mp h.1).1, h.2⟩))
      ⟨gap2POpt, gap2POpt_feas, rfl⟩).trans_eq gap2POpt_val
  let S : Set (ιSE gapDim2 → ℝ) :=
    {v | IsFeasibleSERelaxCompact gapDim2 gapChan2 sUL sDL 1 2 (fromSEVec v)}
  let f : (ιSE gapDim2 → ℝ) → ℝ := fun v ↦ -(∑ l, (fromSEVec v).qUL l) - ∑ k, (fromSEVec v).qDL k
  let C : (ιSE gapDim2 → ℝ) → ℝ := fun v ↦ modePenalty (fromSEVec v).x
  have hS : IsCompact S := isCompact_isFeasibleSERelaxCompact gapChan2 sUL sDL zero_lt_one
  have hf : ContinuousOn f S := continuous_seObj_fromSEVec.continuousOn
  have hC : ContinuousOn C S := continuous_modePenalty_fromSEVec.continuousOn
  have hC_nn : ∀ v ∈ S, 0 ≤ C v := fun _ hv ↦ by
    rw [Set.mem_ofPred_eq, isFeasibleSERelaxCompact_iff, isFeasibleSERelax_iff,
      isFeasibleRelaxedBase_iff] at hv
    exact modePenalty_nonneg_of_isRelaxedMode hv.1.1.1
  have hSetBin : {v ∈ S | C v ≤ 0} =
      {v | IsFeasibleSEBinaryCompact gapDim2 gapChan2 sUL sDL 1 2 (fromSEVec v)} := by
    ext v; simp [isFeasibleSEBinaryCompact_iff, S, C]
  have hImgBin : f '' {v ∈ S | C v ≤ 0} =
      (fun p : SEPenaltyPoint gapDim2 ↦ -(∑ l, p.qUL l) - ∑ k, p.qDL k) ''
        {p | IsFeasibleSEBinaryCompact gapDim2 gapChan2 sUL sDL 1 2 p} := by
    rw [hSetBin]; dsimp only [f]
    exact image_fromSEVec_eq (fun p ↦ -(∑ l, p.qUL l) - ∑ k, p.qDL k) _
  have hfBin_eq : sInf (f '' {v ∈ S | C v ≤ 0}) = pStarVal := by rw [hImgBin, hpStar_eq]
  have hGrowth : ∃ δ₀ > 0, ∃ c₁ > 0, ∃ c₂ ≥ 0, ∃ vEps : ℝ → (ιSE gapDim2 → ℝ),
      ∀ ε ∈ Set.Ioo 0 δ₀, vEps ε ∈ S ∧ C (vEps ε) ≤ c₂ * ε ^ 2 ∧
        f (vEps ε) ≤ sInf (f '' {v ∈ S | C v ≤ 0}) - c₁ * ε :=
    ⟨1 / 4, by norm_num, (1 / 16 : ℝ) / Real.log 2, by positivity, 2, by norm_num,
      fun ε ↦ toSEVec (gap2PEps ε), fun ε ⟨hε0, hε1⟩ ↦
        ⟨toSEVec_mem_fromSEVec (gap2PEps_feas hε0 (by linarith)),
          by simpa only [C, fromSEVec_toSEVec] using (gap2PEps_growth hε0 hε1).1,
          by simpa only [f, fromSEVec_toSEVec, hfBin_eq] using (gap2PEps_growth hε0 hε1).2⟩⟩
  have hGap := Optimization.strict_duality_gap_of_quadratic_penalty_growth hS hf hC hC_nn hGrowth
  have hImgRel : ∀ lam : ℝ, (fun v ↦ f v + lam * C v) '' S =
      (sePenaltyLagrangian gapDim2 lam) ''
        {p | IsFeasibleSERelaxCompact gapDim2 gapChan2 sUL sDL 1 2 p} := fun lam ↦ by
    rw [show (fun v ↦ f v + lam * C v) = fun v ↦ sePenaltyLagrangian gapDim2 lam (fromSEVec v) by
      ext; simp [f, C, sePenaltyLagrangian_def]]
    exact image_fromSEVec_eq (sePenaltyLagrangian gapDim2 lam) _
  refine ⟨gapDim2, gapChan2, sUL, sDL, 1, 2, zero_lt_one, by norm_num, ⟨gap2POpt, gap2POpt_feas⟩,
    fun lam hlam ↦ ?_⟩
  obtain ⟨hLt, hNotMin⟩ := hGap lam hlam
  rw [hImgRel lam, hImgBin] at hLt
  exact ⟨hLt, fun p hp hMin ↦
    let hp' := (isFeasibleSEBinaryCompact_iff _ _ _ _ _ _ _).mp hp
    hNotMin (toSEVec p) (toSEVec_mem_fromSEVec hp'.1)
      (by simpa only [C, fromSEVec_toSEVec] using hp'.2)
      (by simpa only [f, C, sePenaltyLagrangian_def] using isMinOn_toSEVec hMin)⟩

end GapCounterexamples

end

end Papers.arxiv_2304_07161
