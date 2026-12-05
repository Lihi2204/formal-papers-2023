module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhou, Bin Lyu, Youhong Feng, Dinh Thai
   Hoang, "Transmit Power Minimization for STAR-RIS Empowered Symbiotic Radio Communications",
   arXiv:2304.10095 (v1), https://arxiv.org/abs/2304.10095v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2304_10095.BroadcastAlgorithm
public import Papers.arxiv_2304_10095.UnicastRankK
public import Papers.arxiv_2304_10095.UnicastPassiveOptimization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Broadcast SDP Convexity, Unicasting `P6.3` Erratum, and End-to-End Unicasting Algorithm

Completes the broadcasting SDP convexity claim (`P2.1`, Section III.A) and the unicasting
BCD-PDD-SCA algorithm (Section IV & IV.B) of `arXiv:2304.10095v1` under standard Lean axioms:

* Convexity of the active-beamforming SDP relaxation `IsBroadcastSdpFeasible` (`P2.1`);
* Non-convexity of `IsUnicastP63Feasible` under the equality `C12` (`errata_p63_c12_not_convex`);
* Objective-reduction lemma for relaxed `P6.3`, single-step active SCA+KKT rank-$K$ extraction,
  end-to-end feasibility and monotone transmit-power convergence of the unicasting BCD-PDD-SCA
  algorithm, and joint non-vacuity of the algorithm hypotheses on a non-degenerate $N=K=M=2, Q=1$
  trajectory.

## Source correspondence

* Section III.A, `arxiv.tex` line 321 (`arXiv:2304.10095v1`):
  `convex_isBroadcastSdpFeasible`.
* Section IV & IV.B, `arxiv.tex` lines 675–688:
  `errata_p63_c12_not_convex`, `unicastP63Objective_step_le`, `unicast_active_sca_step`,
  `unicast_alg_feasibility_and_power_convergence`, and `unicast_alg_joint_nonvacuity`.

## Formalization Notes

* Section IV.B, lines 680–683 (`arXiv:2304.10095v1`): `errata_p63_c12_not_convex` proves `P6.3` is
  non-convex under `C12` (`IsUnitModulusSum`); `IsUnicastP63RelaxedFeasible` replaces `C12` with
  `IsUnitModulusLe` to restore convexity (`convex_unicastP63RelaxedFeasible`).
-/

public section

namespace Papers.arxiv_2304_10095

open scoped InnerProductSpace ComplexOrder Matrix
open Complex Matrix Filter

local notation:max "ES(" n ")" => EuclideanSpace ℂ (Fin n)
local notation:max "Mat(" m "," n ")" => Matrix (Fin m) (Fin n) ℂ
local notation:max "MatNK(" N "," K ")" => Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ

/-! ### Convexity of the Broadcasting SDP Relaxation `P2.1` -/

/-- Convexity of the active-beamforming SDP feasible set `IsBroadcastSdpFeasible` (`P2.1`) for
$\mu \ge 0$ and positive noise variances. -/
theorem convex_isBroadcastSdpFeasible {K Q M N : ℕ} {L : ℕ} {μ rMin γMin : ℝ} (hμ : 0 ≤ μ)
    {hPk : Fin K → ES(N)} {gPk : Fin K → ES(M)} {hSq : Fin Q → ES(N)} {gSq : Fin Q → ES(M)}
    {F : Mat(M,N)} {σPkSq : Fin K → ℝ} {σSqSq : Fin Q → ℝ} (hσP : ∀ k, 0 < σPkSq k)
    (hσS : ∀ q, 0 < σSqSq q) (vR vT : ES(M)) :
    Convex ℝ {W : Mat(N,N) |
      IsBroadcastSdpFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT W} := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isBroadcastSdpFeasible_iff] at hW₁ hW₂ ⊢
  have htr_comb (B : Mat(N,N)) :
      ((B * (a • W₁ + b • W₂)).trace).re =
        a * ((B * W₁).trace).re + b * ((B * W₂).trace).re := by
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Complex.add_re]
    change (a • (B * W₁).trace).re + (b • (B * W₂).trace).re = _
    rw [Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have hlog : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.logb 2) := by
    convert strictConcaveOn_log_Ioi.concaveOn.smul
      (inv_nonneg.mpr (Real.log_pos one_lt_two).le) using 1
    ext x; simp [Real.logb, div_eq_inv_mul]
  have hrate (u₁ u₂ : ES(N)) {σ : ℝ} (hσ : 0 < σ)
      (hr₁ : 2 * rMin ≤ Real.logb 2 (1 + ((vecOuter u₁.ofLp * W₁).trace).re / σ) +
        Real.logb 2 (1 + ((vecOuter u₂.ofLp * W₁).trace).re / σ))
      (hr₂ : 2 * rMin ≤ Real.logb 2 (1 + ((vecOuter u₁.ofLp * W₂).trace).re / σ) +
        Real.logb 2 (1 + ((vecOuter u₂.ofLp * W₂).trace).re / σ)) :
      2 * rMin ≤ Real.logb 2 (1 + ((vecOuter u₁.ofLp * (a • W₁ + b • W₂)).trace).re / σ) +
        Real.logb 2 (1 + ((vecOuter u₂.ofLp * (a • W₁ + b • W₂)).trace).re / σ) := by
    have hnn (u : ES(N)) {W : Mat(N,N)} (hW : W.PosSemidef) :
        0 < 1 + ((vecOuter u.ofLp * W).trace).re / σ :=
      add_pos_of_pos_of_nonneg one_pos (div_nonneg
        (re_trace_mul_nonneg_of_posSemidef (posSemidef_vecOuter u.ofLp) hW) hσ.le)
    have hc₁ := hlog.2 (hnn u₁ hW₁.1) (hnn u₁ hW₂.1) ha hb hab
    have hc₂ := hlog.2 (hnn u₂ hW₁.1) (hnn u₂ hW₂.1) ha hb hab
    simp only [smul_eq_mul] at hc₁ hc₂
    have hlin (u : ES(N)) :
        a * (1 + ((vecOuter u.ofLp * W₁).trace).re / σ) +
          b * (1 + ((vecOuter u.ofLp * W₂).trace).re / σ) =
          1 + ((vecOuter u.ofLp * (a • W₁ + b • W₂)).trace).re / σ := by
      have h1 : a * (1 + ((vecOuter u.ofLp * W₁).trace).re / σ) +
          b * (1 + ((vecOuter u.ofLp * W₂).trace).re / σ) =
          (a + b) + (a * ((vecOuter u.ofLp * W₁).trace).re +
            b * ((vecOuter u.ofLp * W₂).trace).re) / σ := by ring
      rw [h1, hab, htr_comb]
    rw [hlin u₁] at hc₁; rw [hlin u₂] at hc₂
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ hb)
    have hrm : a * (2 * rMin) + b * (2 * rMin) = 2 * rMin := by rw [← add_mul, hab, one_mul]
    linarith
  refine ⟨(hW₁.1.smul ha).add (hW₂.1.smul hb), fun k ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [broadcastAuxMat1_def, broadcastAuxMat2_def]
    exact hrate (broadcastAuxVec1 (hPk k) (gPk k) F vR) (broadcastAuxVec2 (hPk k) (gPk k) F vR)
      (hσP k) (by simpa only [broadcastAuxMat1_def, broadcastAuxMat2_def] using hW₁.2.1 k)
      (by simpa only [broadcastAuxMat1_def, broadcastAuxMat2_def] using hW₂.2.1 k)
  · rw [broadcastAuxMat1_def, broadcastAuxMat2_def]
    exact hrate (broadcastAuxVec1 (hSq q) (gSq q) F vT) (broadcastAuxVec2 (hSq q) (gSq q) F vT)
      (hσS q) (by simpa only [broadcastAuxMat1_def, broadcastAuxMat2_def] using hW₁.2.2.1 q)
      (by simpa only [broadcastAuxMat1_def, broadcastAuxMat2_def] using hW₂.2.2.1 q)
  · have hden {W : Mat(N,N)} (hW : W.PosSemidef) :
        0 < μ * ((broadcastDirectMat (hSq q) * W).trace).re + σSqSq q := by
      rw [broadcastDirectMat_def]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hμ
        (re_trace_mul_nonneg_of_posSemidef (posSemidef_vecOuter _) hW)) (hσS q)
    have hg₁ := (le_div_iff₀ (hden hW₁.1)).mp (hW₁.2.2.2 q)
    have hg₂ := (le_div_iff₀ (hden hW₂.1)).mp (hW₂.2.2.2 q)
    rw [le_div_iff₀ (hden ((hW₁.1.smul ha).add (hW₂.1.smul hb))), htr_comb, htr_comb]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hg₁ ha) (mul_le_mul_of_nonneg_left hg₂ hb)
    have hgam : a * (γMin * σSqSq q) + b * (γMin * σSqSq q) = γMin * σSqSq q := by
      rw [← add_mul, hab, one_mul]
    linarith

/-! ### Non-Convexity of Unrelaxed `P6.3` Under `C12` -/

/-- Counterexample demonstrating that retaining `C12` (`IsUnitModulusSum`) renders the `P6.3`
feasible set `IsUnicastP63Feasible` non-convex over $\mathbb{R}$ on a non-degenerate
STAR-RIS-feasible and QoS-feasible unicasting instance ($K = M = N = 2, Q = 1, L = 50$). -/
theorem errata_p63_c12_not_convex :
    ∃ (hPk gPk : Fin 2 → ES(2)) (hSq gSq : Fin 1 → ES(2)) (F : Mat(2,2))
      (βR βT θR θT : Fin 2 → ℝ) (w : Fin 2 → ES(2)),
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧
      (∀ k, w k ≠ 0) ∧ IsStarRisFeasible βR βT θR θT ∧
      IsUnicastQoSFeasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) w ∧
      ¬ Convex ℝ {p : ES(2) × ES(2) × (Fin (2 * (1 + 1) + 1) → ℝ) |
        IsUnicastP63Feasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
          (1 / 2) 1 w (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) p.1 p.2.1 p.2.2} := by
  let βR : Fin 2 → ℝ := fun _ ↦ 1 / 2; let βT : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θR : Fin 2 → ℝ := fun _ ↦ 0; let θT : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  let vR := starRisCoeffVec βR θR; let vT := starRisCoeffVec βT θT
  let e0 : ES(2) := WithLp.toLp 2 ![1, 0]; let e1 : ES(2) := WithLp.toLp 2 ![0, 1]
  let hPk : Fin 2 → ES(2) := ![(2 : ℂ) • e0, (2 : ℂ) • e1]
  let gPk : Fin 2 → ES(2) := ![(1 / 2 : ℂ) • e0, (1 / 2 : ℂ) • e1]
  let hSq : Fin 1 → ES(2) := ![WithLp.toLp 2 ![10, 10]]
  let gSq : Fin 1 → ES(2) := ![WithLp.toLp 2 ![10, 10]]
  let F : Mat(2,2) := ((Real.sqrt 2 : ℝ) : ℂ) • 1
  let w : Fin 2 → ES(2) := ![e0, e1]
  have hSR : IsStarRisFeasible βR βT θR θT := by
    rw [isStarRisFeasible_iff, isAmplitudeBounded_iff, isPhaseInPeriod_iff,
      isEnergySplitting_iff, isPhaseCorrelated_iff]; have := Real.pi_pos
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ ?_, fun _ ↦ by norm_num,
      fun _ ↦ by dsimp [θR, θT]; simp⟩
    dsimp [θR, θT]; exact ⟨le_rfl, by linarith, by positivity, by linarith⟩
  have hUM : IsUnitModulusSum vR vT := isUnitModulusSum_starRisCoeffVec θR θT
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    ((isEnergySplitting_iff _ _).mpr fun _ ↦ by norm_num)
  have hUMN : IsUnitModulusSum (-vR) vT := (isUnitModulusSum_iff _ _).mpr fun m ↦ by
    simpa only [PiLp.neg_apply, norm_neg] using (isUnitModulusSum_iff _ _).mp hUM m
  have hscR : starRisCoeff 2⁻¹ 0 * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    rw [starRisCoeff_def]; simp
  have hscT : starRisCoeff 2⁻¹ (Real.pi / 2) * ((Real.sqrt 2 : ℝ) : ℂ) = I := by
    rw [starRisCoeff_def, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul, mul_right_comm]; simp
  have hvR_F : passiveMatrix vR * F = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [vR, F, passiveMatrix_def, starRisCoeffVec_apply, βR, θR, hscR]
  have hvT_F : passiveMatrix vT * F = I • (1 : Mat(2,2)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [vT, F, passiveMatrix_def, starRisCoeffVec_apply, βT, θT, hscT]
  have hcasR (g : ES(2)) : cascadedVec g F vR = g := by
    ext i; rw [cascadedVec_def, hvR_F, conjTranspose_one]; simp
  have hcasRN (g : ES(2)) : cascadedVec g F (-vR) = -g := by
    have hvRN : passiveMatrix (-vR) * F = -1 := by
      rw [show passiveMatrix (-vR) = -passiveMatrix vR by
          ext i j; by_cases h : i = j <;> simp [passiveMatrix_def, h],
        neg_mul, hvR_F]
    ext i; rw [cascadedVec_def, hvRN, conjTranspose_neg, conjTranspose_one]; simp
  have hcasT (g : ES(2)) : cascadedVec g F vT = (-I) • g := by
    ext i; rw [cascadedVec_def, hvT_F, conjTranspose_smul, conjTranspose_one]; simp
  have he0n : ‖e0‖ = 1 := by
    nlinarith [norm_nonneg e0, show ‖e0‖ ^ 2 = 1 by simp [e0, PiLp.norm_sq_eq_of_L2]]
  have he1n : ‖e1‖ = 1 := by
    nlinarith [norm_nonneg e1, show ‖e1‖ ^ 2 = 1 by simp [e1, PiLp.norm_sq_eq_of_L2]]
  have hi01 : ⟪e0, e1⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e0, e1]
  have hi10 : ⟪e1, e0⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e0, e1]
  have hs0 : ⟪hSq 0, e0⟫_ℂ = 10 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [hSq, e0]
  have hs1 : ⟪hSq 0, e1⟫_ℂ = 10 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [hSq, e1]
  have hg0 : ⟪gSq 0, e0⟫_ℂ = 10 := hs0
  have hg1 : ⟪gSq 0, e1⟫_ℂ = 10 := hs1
  have h100sq : ‖(10 : ℂ)‖ ^ 2 = (100 : ℝ) := by norm_num
  have h200b : ‖(10 : ℂ) + I * 10‖ ^ 2 = 200 ∧ ‖(10 : ℂ) - I * 10‖ ^ 2 = 200 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hcstar : (starRingEnd ℂ) (-I) = I := by simp
  have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  have hl2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have hge1 {x : ℝ} (hx : 2 ≤ x) : (1 : ℝ) ≤ Real.logb 2 x := by
    rw [← hl2]; exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hx
  have hhalf_sq {x : ℝ} (hx : 2 ≤ x ^ 2) : (1 / 2 : ℝ) ≤ Real.logb 2 x := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 (x ^ 2) := hge1 hx
    rw [Real.logb_pow] at h1; push_cast at h1; linarith
  have hQoS : IsUnicastQoSFeasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F
      (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 1 vR vT w := by
    rw [isUnicastQoSFeasible_iff]
    refine ⟨fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_⟩
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      · rw [unicastPrimaryRate_eq, hcasR]
        simp only [one_div, Fin.isValue, Matrix.cons_val_zero, inner_smul_left, hc2,
          inner_self_eq_norm_sq_to_K, he0n, coe_algebraMap, ofReal_one, one_pow, mul_one,
          map_inv₀, Complex.norm_mul, norm_ofNat, Finset.mem_univ, Finset.sum_erase_eq_sub,
          Fin.sum_univ_two, norm_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, hi01,
          norm_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, sub_self, norm_inv, inv_pow, zero_add, div_one, hPk, w, gPk]
        have hn1 : ‖(2 : ℂ) + 2⁻¹‖ ^ 2 = (25 / 4 : ℝ) := by norm_num
        have hn2 : ‖(2 : ℂ) - 2⁻¹‖ ^ 2 = (9 / 4 : ℝ) := by norm_num
        rw [hn1, hn2]
        linarith [hge1 (by norm_num : (2 : ℝ) ≤ 1 + 25 / 4),
          hge1 (by norm_num : (2 : ℝ) ≤ 1 + 9 / 4)]
      · rw [unicastPrimaryRate_eq, hcasR]
        simp only [one_div, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          inner_smul_left, hc2, inner_self_eq_norm_sq_to_K, he1n, coe_algebraMap, ofReal_one,
          one_pow, mul_one, map_inv₀, Complex.norm_mul, norm_ofNat, Finset.mem_univ,
          Finset.sum_erase_eq_sub, Fin.sum_univ_two, Matrix.cons_val_zero, hi10, norm_zero,
          mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_one, zero_add,
          sub_self, norm_inv, inv_pow, add_zero, div_one, hPk, w, gPk]
        have hn1 : ‖(2 : ℂ) + 2⁻¹‖ ^ 2 = (25 / 4 : ℝ) := by norm_num
        have hn2 : ‖(2 : ℂ) - 2⁻¹‖ ^ 2 = (9 / 4 : ℝ) := by norm_num
        rw [hn1, hn2]
        linarith [hge1 (by norm_num : (2 : ℝ) ≤ 1 + 25 / 4),
          hge1 (by norm_num : (2 : ℝ) ≤ 1 + 9 / 4)]
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      · rw [unicastSecondaryDecodeRate_eq, hcasT]
        simp only [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton,
          sicOrderWeight_of_le _ (by decide : (0 : Fin 2) ≤ 1), one_mul, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, inner_smul_left, hs0, hs1, hg0, hg1, hcstar, norm_mul, norm_I,
          h100sq]
        rw [h200b.1, h200b.2]
        have h1 : (1 / 2 : ℝ) ≤ Real.logb 2 (1 + 200 / (100 + 100 + 1)) := hhalf_sq (by norm_num)
        linarith
      · rw [unicastSecondaryDecodeRate_eq, hcasT]
        simp only [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
          sicOrderWeight_of_lt _ (by decide : (0 : Fin 2) < 1), w, Matrix.cons_val_zero,
          Matrix.cons_val_one, inner_smul_left, hs0, hs1, hg0, hg1, hcstar, norm_mul, norm_I,
          one_mul, h100sq]
        rw [h200b.1, h200b.2]
        have h1 : (1 / 2 : ℝ) ≤ Real.logb 2 (1 + 200 / (1 / 100 * 100 + 100 + 1)) :=
          hhalf_sq (by norm_num)
        linarith
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      rw [unicastSecondarySinr_def]
      simp [w, hcasT, inner_smul_left, hs0, hs1, hg0, hg1]; norm_num
  refine ⟨hPk, gPk, hSq, gSq, F, βR, βT, θR, θT, w, ?_, ?_, ?_, ?_, hSR, hQoS, fun hconv ↦ ?_⟩
  · intro k; fin_cases k
    · exact ⟨fun h ↦ by simpa [hPk, e0] using congr_arg (fun v : ES(2) ↦ v 0) h,
        fun h ↦ by simpa [gPk, e0] using congr_arg (fun v : ES(2) ↦ v 0) h⟩
    · exact ⟨fun h ↦ by simpa [hPk, e1] using congr_arg (fun v : ES(2) ↦ v 1) h,
        fun h ↦ by simpa [gPk, e1] using congr_arg (fun v : ES(2) ↦ v 1) h⟩
  · intro q; obtain rfl : q = 0 := Subsingleton.elim q 0
    exact ⟨fun h ↦ by simpa [hSq] using congr_arg (fun v : ES(2) ↦ v 0) h,
      fun h ↦ by simpa [gSq] using congr_arg (fun v : ES(2) ↦ v 0) h⟩
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [F] at h0
  · intro k; fin_cases k
    · exact fun h ↦ by simpa [w, e0] using congr_arg (fun v : ES(2) ↦ v 0) h
    · exact fun h ↦ by simpa [w, e1] using congr_arg (fun v : ES(2) ↦ v 1) h
  · have hQ := hQoS; rw [isUnicastQoSFeasible_iff] at hQ
    have hF0 : IsUnicastP63Feasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F
        (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 1 w vR vT vR vT 0 := by
      rw [isUnicastP63Feasible_iff]
      refine ⟨fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_, hUM⟩
      · simpa [unicastRatePassiveSca_self _ _ _ _ one_pos k vR] using hQ.1 k
      · rw [Pi.zero_apply, add_zero, unicastSecDecodePassiveSca_self (fun _ ↦ by norm_num)
          (hSq q) (gSq q) F w one_pos k vT]
        exact hQ.2.1 q k
      · simpa [unicastSecondarySinrPassiveSca_self] using hQ.2.2 q
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_lb : Real.log 2 ≤ Real.log (29 / 4) - 45 / 29 + Real.log (13 / 4) + 3 / 13 := by
      have hgt := Real.log_two_gt_d9
      have hmul : 4 * Real.log 2 ≤ Real.log (29 / 4) + Real.log (13 / 4) := by
        rw [← Real.log_mul (by norm_num) (by norm_num),
          show (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 4) by rw [Real.log_pow]; ring]
        exact Real.log_le_log (by norm_num) (by norm_num)
      linarith
    have hFN : IsUnicastP63Feasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F
        (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 1 w vR vT (-vR) vT 0 := by
      rw [isUnicastP63Feasible_iff]
      refine ⟨fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_, hUMN⟩
      · have hb : unicastBHat (hPk k) (gPk k) F (-vR) w 1 k = 1 := by
          rw [unicastBHat_def, unicastHatC_eq, re_dotProduct_unicastHatRMat, hcasRN]
          fin_cases k
          · simp [hPk, gPk, w, inner_smul_left, hi01]
          · simp [hPk, gPk, w, inner_smul_left, hi10]
        have hb0 : unicastBHat (hPk k) (gPk k) F vR w 1 k = 1 := by
          rw [unicastBHat_def, unicastHatC_eq, re_dotProduct_unicastHatRMat, hcasR]
          fin_cases k
          · simp [hPk, gPk, w, inner_smul_left, hi01]
          · simp [hPk, gPk, w, inner_smul_left, hi10]
        have hd : unicastHatD (hPk k) (w k) = (2 : ℂ) := by
          rw [unicastHatD_def]; fin_cases k
          · simp [hPk, w, inner_smul_left, he0n, hc2]
          · simp [hPk, w, inner_smul_left, he1n, hc2]
        have hrR : ⟪unicastHatRVec (gPk k) F (w k), vR⟫_ℂ = (1 / 2 : ℂ) := by
          rw [unicastHatRVec_def, inner_diagChannelVec_eq, hcasR]; fin_cases k
          · simp [gPk, w, inner_smul_left, he0n, hc2]
          · simp [gPk, w, inner_smul_left, he1n, hc2]
        have hrN : ⟪unicastHatRVec (gPk k) F (w k), -vR⟫_ℂ = -(1 / 2 : ℂ) := by
          rw [inner_neg_right, hrR]
        rw [Pi.zero_apply, add_zero, unicastRatePassiveSca_def]
        simp_rw [unicastA1Hat_def, unicastA2Hat_def]
        rw [hb, hb0, hd, hrR, hrN, unicastQuadFracSca_def, unicastQuadFracSca_def]
        have hn1 : ‖(2 : ℂ) + 1 / 2‖ ^ 2 = (25 / 4 : ℝ) := by norm_num
        have hn2 : ‖(2 : ℂ) + -(1 / 2 : ℂ)‖ ^ 2 = (9 / 4 : ℝ) := by norm_num
        have hn3 : ‖(2 : ℂ) - 1 / 2‖ ^ 2 = (9 / 4 : ℝ) := by norm_num
        have hn4 : ‖(2 : ℂ) - -(1 / 2 : ℂ)‖ ^ 2 = (25 / 4 : ℝ) := by norm_num
        have hr1 : (star (2 + 1 / 2 : ℂ) * (2 + -(1 / 2 : ℂ))).re = (15 / 4 : ℝ) := by norm_num
        have hr2 : (star (2 - 1 / 2 : ℂ) * (2 - -(1 / 2 : ℂ))).re = (15 / 4 : ℝ) := by norm_num
        rw [hn1, hn2, hn3, hn4, hr1, hr2]
        have heq : 1 / (2 * Real.log 2) * (Real.log (1 + 25 / 4 / 1) - 25 / 4 / 1 +
              2 * (15 / 4) / 1 - 25 / 4 * (1 + 9 / 4) / (1 * (1 + 25 / 4))) +
            1 / (2 * Real.log 2) * (Real.log (1 + 9 / 4 / 1) - 9 / 4 / 1 +
              2 * (15 / 4) / 1 - 9 / 4 * (1 + 25 / 4) / (1 * (1 + 9 / 4))) =
            (Real.log (29 / 4) - 45 / 29 + Real.log (13 / 4) + 3 / 13) / (2 * Real.log 2) := by
          rw [show (1 + 25 / 4 / 1 : ℝ) = 29 / 4 by norm_num,
            show (1 + 9 / 4 / 1 : ℝ) = 13 / 4 by norm_num]
          ring
        rw [heq, le_div_iff₀ (by positivity)]
        linarith
      · rw [Pi.zero_apply, add_zero, unicastSecDecodePassiveSca_self (fun _ ↦ by norm_num)
          (hSq q) (gSq q) F w one_pos k vT]
        exact hQ.2.1 q k
      · simpa [unicastSecondarySinrPassiveSca_self] using hQ.2.2 q
    have hu := @hconv (vR, vT, 0) hF0 (-vR, vT, 0) hFN (1 / 2) (1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
    rw [Set.mem_ofPred_eq, isUnicastP63Feasible_iff] at hu
    have hu0 := (isUnitModulusSum_iff _ _).mp hu.2.2.2 0
    have hvr0 : ((1 / 2 : ℝ) • vR + (1 / 2 : ℝ) • -vR) 0 = 0 := by simp
    have hvt0 : ‖((1 / 2 : ℝ) • vT + (1 / 2 : ℝ) • vT) 0‖ ^ 2 = 1 / 2 := by
      rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
      simp [vT, βT, norm_sq_starRisCoeff]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hu0
    rw [hvr0, norm_zero, zero_pow two_ne_zero, zero_add, hvt0] at hu0; norm_num at hu0

/-! ### Unicasting `P6.3` Step Reduction, Active SCA+KKT Step, and Algorithm Convergence -/

/-- Any minimizer $(v_r, v_t, \tilde{\bm{\alpha}})$ of `unicastP63Objective` over
`IsUnicastP63RelaxedFeasible` attains objective at most the zero-residual value at any QoS-feasible,
unit-modulus-sum reference $(v_{\mathrm{ref},r}, v_{\mathrm{ref},t})$. -/
theorem unicastP63Objective_step_le {K Q M N : ℕ} {L : ℕ} {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {hPk : Fin K → ES(N)} {gPk : Fin K → ES(M)} {hSq : Fin Q → ES(N)} {gSq : Fin Q → ES(M)}
    {F : Mat(M,N)} {σPkSq : Fin K → ℝ} {σSqSq : Fin Q → ℝ} (hσP : ∀ k, 0 < σPkSq k)
    (hσS : ∀ q, 0 < σSqSq q) {rMin γMin ρ : ℝ} {w : Fin K → ES(N)}
    {lamR lamT vRT vTT vRefR vRefT vR vT : ES(M)} {α : Fin (K * (Q + 1) + Q) → ℝ}
    (hQoS : IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vRefR vRefT w)
    (hUnit : IsUnitModulusSum vRefR vRefT)
    (hMin : ∀ vR' vT' α',
      IsUnicastP63RelaxedFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin w
        vRefR vRefT vR' vT' α' →
      unicastP63Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vR vT α ≤
        unicastP63Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vR' vT' α') :
    unicastP63Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vR vT α ≤
        unicastP63Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vRefR vRefT 0 ∧
      unicastP63Objective (K := K) (Q := Q) ρ lamR lamT vRT vTT vR vT α ≤
        pddPenaltyTerm ρ lamR lamT vRT vTT vRefR vRefT := by
  have hle := hMin vRefR vRefT 0 (isUnicastP63RelaxedFeasible_zero_self hμ hσP hσS hQoS hUnit)
  refine ⟨hle, ?_⟩
  simpa only [unicastP63Objective_def, Pi.zero_apply, Finset.sum_const_zero, neg_zero,
    zero_add] using hle

/-- Single-step active beamforming extraction in unicasting: from a `P5.1`-optimal matrix $W$ around
`unicastLift wPrev` satisfying KKT stationarity and simple nullspaces $(I_N - \Pi_k)$, the pinched
solution factors as `unicastLift wNext` with $w_{\mathrm{next}}$ QoS-feasible and nonincreasing
total transmit power. -/
theorem unicast_active_sca_step {K M N Q L : ℕ} {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {hPk : Fin K → ES(N)} {gPk : Fin K → ES(M)} {hSq : Fin Q → ES(N)} {gSq : Fin Q → ES(M)}
    {F : Mat(M,N)} {σPkSq : Fin K → ℝ} {σSqSq : Fin Q → ℝ} (hσP : ∀ k, 0 < σPkSq k)
    (hσS : ∀ q, 0 < σSqSq q) {rMin γMin : ℝ} (hrMin : 0 < rMin) {vR vT : ES(M)}
    {wPrev : Fin K → ES(N)}
    (hPrev : IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT wPrev)
    {ε1 ε2 ε3 : Fin K → ℝ} {εBar1 εBar2 εBar3 : Fin Q → Fin K → ℝ} {εTilde : Fin Q → ℝ}
    {Ω W : MatNK(N,K)}
    (hOpt : IsUnicastP51Optimal L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT
      (unicastLift wPrev) W)
    (hKKT : IsUnicastP51KKT L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3 εBar1 εBar2 εBar3
      εTilde Ω W)
    (hSimple : ∀ k, ((1 : Mat(N,N)) - kktPiBlock L μ hPk gPk hSq gSq F γMin vR vT ε1 ε2 ε3
      εBar1 εBar2 εBar3 εTilde k).rank = N - 1) :
    ∃ wNext : Fin K → ES(N), pinchBlockDiag W = unicastLift wNext ∧
      IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT wNext ∧
      unicastTotalPower wNext ≤ unicastTotalPower wPrev := by
  rcases unicast_p51_rank_k_of_kkt hσP hrMin (posSemidef_unicastLift wPrev) hOpt hKKT hSimple with
    ⟨_, hOptPinch, _, wNext, hLift, hPow⟩
  rw [isUnicastP51Optimal_iff] at hOpt hOptPinch
  have hFeasPinch : IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT
      (unicastLift wPrev) (unicastLift wNext) := by rw [← hLift]; exact hOptPinch.1
  have hQoS := isUnicastQoSFeasible_of_isUnicastP51Feasible_unicastLift hμ hσP hσS
    (posSemidef_unicastLift wPrev) hFeasPinch
  have hP51Prev := isUnicastP51Feasible_unicastLift_self hμ hσP hσS hPrev
  have hle := hOpt.2 (unicastLift wPrev) hP51Prev
  rw [re_trace_unicastLift] at hle
  exact ⟨wNext, hLift, hQoS, by linarith⟩

/-- End-to-end feasibility and monotone total transmit-power convergence of the unicasting
BCD-PDD-SCA iteration under `P5.1` optimality and block-diagonal factor extraction, `P6.3` passive
SCA with nonnegative residuals, coupled alternating STAR-RIS updates, and exact PDD consensus. -/
theorem unicast_alg_feasibility_and_power_convergence {K Q M N L : ℕ} {μ : Fin K → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {hPk : Fin K → ES(N)} {gPk : Fin K → ES(M)} {hSq : Fin Q → ES(N)}
    {gSq : Fin Q → ES(M)} {F : Mat(M,N)} {σPkSq : Fin K → ℝ} {σSqSq : Fin Q → ℝ}
    (hσP : ∀ k, 0 < σPkSq k) (hσS : ∀ q, 0 < σSqSq q) {rMin γMin : ℝ}
    {w : ℕ → Fin K → ES(N)} {W : ℕ → MatNK(N,K)} {vR vT : ℕ → ES(M)}
    {α : ℕ → Fin (K * (Q + 1) + Q) → ℝ} {βR βT θR θT : ℕ → Fin M → ℝ}
    {lamR lamT : ℕ → ES(M)} {ρ η : ℕ → ℝ}
    (hInit : IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (vR 0) (vT 0) (w 0))
    (hInitEta : 0 ≤ η 0)
    (hP51Opt : ∀ t, IsUnicastP51Optimal L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (vR t) (vT t) (unicastLift (w t)) (W t))
    (hWFactor : ∀ t, pinchBlockDiag (W t) = unicastLift (w (t + 1)))
    (hP63Feas : ∀ t, IsUnicastP63RelaxedFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (w (t + 1)) (vR t) (vT t) (vR (t + 1)) (vT (t + 1)) (α t))
    (hAlphaNonneg : ∀ t i, 0 ≤ α t i)
    (hCoupled : ∀ t, (βR (t + 1), βT (t + 1), θR (t + 1), θT (t + 1)) =
      alternatingCoupledStep
        (pddShiftedDual (ρ t) (lamR t) (vR (t + 1)))
        (pddShiftedDual (ρ t) (lamT t) (vT (t + 1)))
        (βR t, βT t, θR t, θT t))
    (hOuter : ∀ t, (lamR (t + 1), lamT (t + 1), ρ (t + 1), η (t + 1)) =
      broadcastPddUpdateStep (vR (t + 1)) (vT (t + 1))
        (starRisCoeffVec (βR (t + 1)) (θR (t + 1)))
        (starRisCoeffVec (βT (t + 1)) (θT (t + 1)))
        (lamR t) (lamT t) (ρ t) (η t))
    (hZero : ∀ t, pddConstraintViolation (vR (t + 1)) (vT (t + 1))
      (starRisCoeffVec (βR (t + 1)) (θR (t + 1)))
      (starRisCoeffVec (βT (t + 1)) (θT (t + 1))) = 0) :
    (∀ t, IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
        (vR t) (vT t) (w (t + 1))) ∧
      (∀ t, IsUnicastFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
        (βR (t + 1)) (βT (t + 1)) (θR (t + 1)) (θT (t + 1)) (w (t + 1))) ∧
      (∀ t, lamR (t + 1) = lamR t ∧ lamT (t + 1) = lamT t ∧ ρ (t + 1) = ρ t ∧ η (t + 1) = 0) ∧
      Antitone (fun t ↦ unicastTotalPower (w t)) ∧
      ∃ pLim : ℝ, 0 ≤ pLim ∧
        Tendsto (fun t ↦ unicastTotalPower (w t)) atTop (nhds pLim) ∧
        ∀ t, pLim ≤ unicastTotalPower (w t) := by
  have hActiveQoS : ∀ t, IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (vR t) (vT t) (w (t + 1)) := fun t ↦ by
    have ht := (isUnicastP51Optimal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hP51Opt t)
    have hpinch : IsUnicastP51Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
        (vR t) (vT t) (unicastLift (w t)) (unicastLift (w (t + 1))) := by
      rw [← hWFactor t]; exact (isUnicastP51Feasible_pinchBlockDiag ht.1).1
    exact isUnicastQoSFeasible_of_isUnicastP51Feasible_unicastLift hμ hσP hσS
      (posSemidef_unicastLift (w t)) hpinch
  have hQoSSucc : ∀ t, IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (vR (t + 1)) (vT (t + 1)) (w (t + 1)) := fun t ↦
    isUnicastQoSFeasible_of_p63_nonneg_residual hμ hσP hσS (hAlphaNonneg t) (hP63Feas t)
  have hFeasSucc : ∀ t, IsUnicastFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (βR (t + 1)) (βT (t + 1)) (θR (t + 1)) (θT (t + 1)) (w (t + 1)) := by
    intro t
    have hSR := isStarRisFeasible_alternatingCoupledStep
      (pddShiftedDual (ρ t) (lamR t) (vR (t + 1)))
      (pddShiftedDual (ρ t) (lamT t) (vT (t + 1))) (βR t, βT t, θR t, θT t)
    rw [← hCoupled t] at hSR
    rcases (pddConstraintViolation_eq_zero_iff _ _ _ _).mp (hZero t) with ⟨hEqR, hEqT⟩
    rw [isUnicastFeasible_iff]
    exact ⟨by rw [hEqR, hEqT]; exact hQoSSucc t, hSR⟩
  have hEtaNN : ∀ t, 0 ≤ η t := fun t ↦ by
    induction t with
    | zero => exact hInitEta
    | succ t ih =>
      have hupd := hOuter t
      rw [broadcastPddUpdateStep_of_zero_violation _ _ _ _ _ _ _ ih (hZero t)] at hupd
      have h4 := congr_arg (fun q ↦ q.2.2.2) hupd; dsimp only at h4; linarith
  have hOuterId : ∀ t, lamR (t + 1) = lamR t ∧ lamT (t + 1) = lamT t ∧
      ρ (t + 1) = ρ t ∧ η (t + 1) = 0 := fun t ↦ by
    have hupd := hOuter t
    rw [broadcastPddUpdateStep_of_zero_violation _ _ _ _ _ _ _ (hEtaNN t) (hZero t)] at hupd
    exact ⟨congr_arg (fun q ↦ q.1) hupd, congr_arg (fun q ↦ q.2.1) hupd,
      congr_arg (fun q ↦ q.2.2.1) hupd, congr_arg (fun q ↦ q.2.2.2) hupd⟩
  have hStepPow : ∀ t, unicastTotalPower (w (t + 1)) ≤ unicastTotalPower (w t) := fun t ↦ by
    have hQt : IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
        (vR t) (vT t) (w t) := match t with | 0 => hInit | t + 1 => hQoSSucc t
    have hP51Prev := isUnicastP51Feasible_unicastLift_self hμ hσP hσS hQt
    have ht := (isUnicastP51Optimal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hP51Opt t)
    have hle := ht.2 (unicastLift (w t)) hP51Prev
    rw [← trace_pinchBlockDiag (W t), hWFactor t, re_trace_unicastLift,
      re_trace_unicastLift] at hle
    exact hle
  have hAnti : Antitone (fun t ↦ unicastTotalPower (w t)) := antitone_nat_of_succ_le hStepPow
  have hBdd : BddBelow (Set.range fun t ↦ unicastTotalPower (w t)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact unicastTotalPower_nonneg _⟩
  exact ⟨hActiveQoS, hFeasSucc, hOuterId, hAnti, ⨅ t, unicastTotalPower (w t),
    le_ciInf fun t ↦ unicastTotalPower_nonneg _, tendsto_atTop_ciInf hAnti hBdd,
    fun t ↦ ciInf_le hBdd t⟩

/-- Joint non-vacuity of all hypotheses of `unicast_alg_feasibility_and_power_convergence` on a
non-degenerate $N = K = M = 2$, $Q = 1$ system (`L = 50`, `μ = 1/100`, `rMin = 1/2`, `γMin = 1`). -/
theorem unicast_alg_joint_nonvacuity :
    ∃ (hPk gPk : Fin 2 → ES(2)) (hSq gSq : Fin 1 → ES(2)) (F : Mat(2,2))
      (w : ℕ → Fin 2 → ES(2)) (W : ℕ → MatNK(2,2)) (vR vT : ℕ → ES(2))
      (α : ℕ → Fin (2 * (1 + 1) + 1) → ℝ) (βR βT θR θT : ℕ → Fin 2 → ℝ)
      (lamR lamT : ℕ → ES(2)) (ρ η : ℕ → ℝ),
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧
      (∀ t k, w t k ≠ 0) ∧
      IsUnicastQoSFeasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 (vR 0) (vT 0) (w 0) ∧
      0 ≤ η 0 ∧
      (∀ t, IsUnicastP51Optimal 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 (vR t) (vT t) (unicastLift (w t)) (W t)) ∧
      (∀ t, pinchBlockDiag (W t) = unicastLift (w (t + 1))) ∧
      (∀ t, IsUnicastP63RelaxedFeasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F (fun _ ↦ 1)
        (fun _ ↦ 1) (1 / 2) 1 (w (t + 1)) (vR t) (vT t) (vR (t + 1)) (vT (t + 1)) (α t)) ∧
      (∀ t i, 0 ≤ α t i) ∧
      (∀ t, (βR (t + 1), βT (t + 1), θR (t + 1), θT (t + 1)) =
        alternatingCoupledStep
          (pddShiftedDual (ρ t) (lamR t) (vR (t + 1)))
          (pddShiftedDual (ρ t) (lamT t) (vT (t + 1)))
          (βR t, βT t, θR t, θT t)) ∧
      (∀ t, (lamR (t + 1), lamT (t + 1), ρ (t + 1), η (t + 1)) =
        broadcastPddUpdateStep (vR (t + 1)) (vT (t + 1))
          (starRisCoeffVec (βR (t + 1)) (θR (t + 1)))
          (starRisCoeffVec (βT (t + 1)) (θT (t + 1)))
          (lamR t) (lamT t) (ρ t) (η t)) ∧
      (∀ t, pddConstraintViolation (vR (t + 1)) (vT (t + 1))
        (starRisCoeffVec (βR (t + 1)) (θR (t + 1)))
        (starRisCoeffVec (βT (t + 1)) (θT (t + 1))) = 0) := by
  rcases unicast_kkt_half_pi_witness with
    ⟨hPk, gPk, hSq, gSq, F, wStar, _, _, _, _, _, _, _, _, hSR, hPkNe, hSqNe, hFNe, hwNe,
      hUniFeas, hOpt, _, _⟩
  let βR₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let βT₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θR₀ : Fin 2 → ℝ := fun _ ↦ 0
  let θT₀ : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  let vR₀ := starRisCoeffVec βR₀ θR₀
  let vT₀ := starRisCoeffVec βT₀ θT₀
  have hQoS : IsUnicastQoSFeasible 50 (fun _ ↦ (1 / 100 : ℝ)) hPk gPk hSq gSq F
      (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 1 vR₀ vT₀ wStar := by
    rw [isUnicastFeasible_iff] at hUniFeas; exact hUniFeas.1
  have hUM : IsUnitModulusSum vR₀ vT₀ :=
    isUnitModulusSum_starRisCoeffVec θR₀ θT₀
      (fun m ↦ ((isAmplitudeBounded_iff _ _).mp ((isStarRisFeasible_iff _ _ _ _).mp hSR).1 m).1)
      (fun m ↦ ((isAmplitudeBounded_iff _ _).mp ((isStarRisFeasible_iff _ _ _ _).mp hSR).1 m).2.2.1)
      ((isStarRisFeasible_iff _ _ _ _).mp hSR).2.2.1
  have hP63 := isUnicastP63RelaxedFeasible_zero_self (fun _ ↦ by norm_num) (fun _ ↦ one_pos)
    (fun _ ↦ one_pos) hQoS hUM
  refine ⟨hPk, gPk, hSq, gSq, F, fun _ ↦ wStar, fun _ ↦ unicastLift wStar,
    fun _ ↦ vR₀, fun _ ↦ vT₀, fun _ _ ↦ 0, fun _ ↦ βR₀, fun _ ↦ βT₀,
    fun _ ↦ θR₀, fun _ ↦ θT₀, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0,
    hPkNe, hSqNe, hFNe, fun _ k ↦ hwNe k, hQoS, le_rfl, fun _ ↦ hOpt,
    fun _ ↦ pinchBlockDiag_unicastLift wStar, fun _ ↦ hP63, fun _ _ ↦ le_rfl,
    fun _ ↦ half_pi_alternatingCoupledStep_fixed.symm, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact (broadcastPddUpdateStep_of_zero_violation vR₀ vT₀ vR₀ vT₀ 0 0 1 le_rfl
      (by rw [pddConstraintViolation_eq_zero_iff]; exact ⟨rfl, rfl⟩)).symm
  · rw [pddConstraintViolation_eq_zero_iff]; exact ⟨rfl, rfl⟩

end Papers.arxiv_2304_10095
