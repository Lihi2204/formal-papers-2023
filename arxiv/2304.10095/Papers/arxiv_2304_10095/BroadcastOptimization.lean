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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2304_10095.SystemModel
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Transmit Power Minimization for the Broadcasting Signal Model

Formalizes Section III (III.A, III.B.1, III.D) of `arXiv:2304.10095v1` under standard Lean axioms:
active beamforming SDR under rank at most one (`IsBroadcastSdpFeasible`,
`broadcast_p2_opt_of_p21_rank_le_one`), variable-splitting equivalence (`exists_tilde_p31_iff_p3`),
PDD penalty convexity (`convexOn_pddPenaltyTerm`), SCA rate/SINR lower bounds and concavity
(`broadcastRateSca`, `broadcastSecondarySinrSca`, `concaveOn_broadcastRateSca`,
`convex_broadcastP34RelaxedFeasible`), and BCD transmit-power convergence (`bcd_power_tendsto`).

## Source correspondence
* Section III, `arxiv.tex` lines 287–410, 498–502 (`arXiv:2304.10095v1`):
  `P1`, `P2`, `P2.1`, `P3`–`P3.4`, SCA
  bounds –, and Section III.D BCD power convergence.

## Formalization Notes
* Section III.A, line 332 (`arXiv:2304.10095v1`): `errata_p21_unique_opt_rank_two` gives a coupled
  STAR-RIS feasible instance whose unique optimal `P2.1` solution `(1 / 2) • 1` has rank `2`.
* Section III.B.1, lines 405–408 (`arXiv:2304.10095v1`): `errata_c12_not_convex` proves `C12`
  (`IsUnitModulusSum`) makes `P3.4` non-convex; `IsUnitModulusLe` restores convexity.
-/
public section
namespace Papers.arxiv_2304_10095
open scoped InnerProductSpace ComplexOrder Matrix
open Complex Matrix
section AuxMatrices
variable {M N : ℕ} (h : EuclideanSpace ℂ (Fin N)) (g : EuclideanSpace ℂ (Fin M))
  (F : Matrix (Fin M) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin M))
/-- Positive-branch combined channel vector $h + (\mathrm{diag}(v)\,F)^H g$. -/
noncomputable def broadcastAuxVec1 : EuclideanSpace ℂ (Fin N) := h + cascadedVec g F v
theorem broadcastAuxVec1_def : broadcastAuxVec1 h g F v = h + cascadedVec g F v := by rfl
/-- Negative-branch combined channel vector $h - (\mathrm{diag}(v)\,F)^H g$. -/
noncomputable def broadcastAuxVec2 : EuclideanSpace ℂ (Fin N) := h - cascadedVec g F v
theorem broadcastAuxVec2_def : broadcastAuxVec2 h g F v = h - cascadedVec g F v := by rfl
/-- Positive-branch rank-one channel covariance matrix $e_1 e_1^H$. -/
noncomputable def broadcastAuxMat1 : Matrix (Fin N) (Fin N) ℂ :=
  vecOuter (broadcastAuxVec1 h g F v).ofLp
theorem broadcastAuxMat1_def :
    broadcastAuxMat1 h g F v = vecOuter (broadcastAuxVec1 h g F v).ofLp := by rfl
/-- Negative-branch rank-one channel covariance matrix $e_2 e_2^H$. -/
noncomputable def broadcastAuxMat2 : Matrix (Fin N) (Fin N) ℂ :=
  vecOuter (broadcastAuxVec2 h g F v).ofLp
theorem broadcastAuxMat2_def :
    broadcastAuxMat2 h g F v = vecOuter (broadcastAuxVec2 h g F v).ofLp := by rfl
/-- Rank-one cascaded secondary reflection/transmission covariance matrix. -/
noncomputable def broadcastReflMat : Matrix (Fin N) (Fin N) ℂ := vecOuter (cascadedVec g F v).ofLp
theorem broadcastReflMat_def : broadcastReflMat g F v = vecOuter (cascadedVec g F v).ofLp := by rfl
/-- Rank-one direct BS-to-user channel covariance matrix $h h^H$. -/
def broadcastDirectMat : Matrix (Fin N) (Fin N) ℂ := vecOuter h.ofLp
theorem broadcastDirectMat_def : broadcastDirectMat h = vecOuter h.ofLp := by rfl
private theorem re_trace_vecOuter_mul_nonneg_of_posSemidef (u : Fin N → ℂ)
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) : 0 ≤ ((vecOuter u * W).trace).re := by
  have htr : (vecOuter u * W).trace = star u ⬝ᵥ (W *ᵥ u) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecOuter_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htr]; exact (Complex.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg u)).1
end AuxMatrices
private theorem cos_sub_eq_zero_of_starRisCoeff_eq {βR βT θR θT βRT βTT θRT θTT : ℝ}
    (hβR : 0 < βR) (hβT : 0 < βT) (hβRT : 0 ≤ βRT) (hβTT : 0 ≤ βTT)
    (hEqR : starRisCoeff βRT θRT = starRisCoeff βR θR)
    (hEqT : starRisCoeff βTT θTT = starRisCoeff βT θT) (hCos : Real.cos (θRT - θTT) = 0) :
    Real.cos (θR - θT) = 0 := by
  have heq {β' β θ' θ : ℝ} (h0 : 0 ≤ β') (hp : 0 < β) (he : starRisCoeff β' θ' = starRisCoeff β θ) :
      Complex.exp ((θ' : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
    have h := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) he
    rw [norm_sq_starRisCoeff h0, norm_sq_starRisCoeff hp.le] at h; subst h
    rw [starRisCoeff_def, starRisCoeff_def] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne') he
  rw [cos_sub_eq_zero_iff_exp_eq] at hCos ⊢
  simpa [heq hβRT hβR hEqR, heq hβTT hβT hEqT] using hCos
section BroadcastExplicit
variable {K Q M N : ℕ} (L : ℕ) (μ rMin γMin : ℝ)
  (hPk : Fin K → EuclideanSpace ℂ (Fin N)) (gPk : Fin K → EuclideanSpace ℂ (Fin M))
  (hSq : Fin Q → EuclideanSpace ℂ (Fin N)) (gSq : Fin Q → EuclideanSpace ℂ (Fin M))
  (F : Matrix (Fin M) (Fin N) ℂ) (σPkSq : Fin K → ℝ) (σSqSq : Fin Q → ℝ)
/-- QoS feasibility of active beamformer $w$ and passive vectors $(v_r, v_t)$ in broadcasting. -/
def IsBroadcastQoSFeasible (vR vT : EuclideanSpace ℂ (Fin M)) (w : EuclideanSpace ℂ (Fin N)) :
    Prop := (∀ k, rMin ≤ broadcastPrimaryRate (hPk k) (gPk k) F vR w (σPkSq k)) ∧
  (∀ q, rMin ≤ broadcastSecondaryDecodeRate (hSq q) (gSq q) F vT w (σSqSq q)) ∧
    (∀ q, γMin ≤ broadcastSecondarySinr L μ (hSq q) (gSq q) F vT w (σSqSq q))
@[simp, grind =] theorem isBroadcastQoSFeasible_iff (vR vT : EuclideanSpace ℂ (Fin M))
    (w : EuclideanSpace ℂ (Fin N)) :
    IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT w ↔
      (∀ k, rMin ≤ broadcastPrimaryRate (hPk k) (gPk k) F vR w (σPkSq k)) ∧
        (∀ q, rMin ≤ broadcastSecondaryDecodeRate (hSq q) (gSq q) F vT w (σSqSq q)) ∧
          (∀ q, γMin ≤ broadcastSecondarySinr L μ (hSq q) (gSq q) F vT w (σSqSq q)) := by rfl
/-- Joint feasibility of active beamformer $w$ and coupled STAR-RIS parameters. -/
def IsBroadcastFeasible (βR βT θR θT : Fin M → ℝ) (w : EuclideanSpace ℂ (Fin N)) : Prop :=
  IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) w ∧ IsStarRisFeasible βR βT θR θT
@[simp, grind =] theorem isBroadcastFeasible_iff (βR βT θR θT : Fin M → ℝ)
    (w : EuclideanSpace ℂ (Fin N)) :
    IsBroadcastFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq βR βT θR θT w ↔
      IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
          (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) w ∧
        IsStarRisFeasible βR βT θR θT := by rfl
/-- Feasibility of $W \succeq 0$ for the broadcasting active-beamforming SDP relaxation. -/
def IsBroadcastSdpFeasible (vR vT : EuclideanSpace ℂ (Fin M)) (W : Matrix (Fin N) (Fin N) ℂ) :
    Prop := W.PosSemidef ∧
  (∀ k, 2 * rMin ≤
    Real.logb 2 (1 + ((broadcastAuxMat1 (hPk k) (gPk k) F vR * W).trace).re / σPkSq k) +
      Real.logb 2 (1 + ((broadcastAuxMat2 (hPk k) (gPk k) F vR * W).trace).re / σPkSq k)) ∧
  (∀ q, 2 * rMin ≤
    Real.logb 2 (1 + ((broadcastAuxMat1 (hSq q) (gSq q) F vT * W).trace).re / σSqSq q) +
      Real.logb 2 (1 + ((broadcastAuxMat2 (hSq q) (gSq q) F vT * W).trace).re / σSqSq q)) ∧
  (∀ q, γMin ≤ (L : ℝ) * ((broadcastReflMat (gSq q) F vT * W).trace).re /
    (μ * ((broadcastDirectMat (hSq q) * W).trace).re + σSqSq q))
@[simp, grind =] theorem isBroadcastSdpFeasible_iff (vR vT : EuclideanSpace ℂ (Fin M))
    (W : Matrix (Fin N) (Fin N) ℂ) :
    IsBroadcastSdpFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT W ↔ W.PosSemidef ∧
      (∀ k, 2 * rMin ≤
        Real.logb 2 (1 + ((broadcastAuxMat1 (hPk k) (gPk k) F vR * W).trace).re / σPkSq k) +
          Real.logb 2 (1 + ((broadcastAuxMat2 (hPk k) (gPk k) F vR * W).trace).re / σPkSq k)) ∧
      (∀ q, 2 * rMin ≤
        Real.logb 2 (1 + ((broadcastAuxMat1 (hSq q) (gSq q) F vT * W).trace).re / σSqSq q) +
          Real.logb 2 (1 + ((broadcastAuxMat2 (hSq q) (gSq q) F vT * W).trace).re / σSqSq q)) ∧
      (∀ q, γMin ≤ (L : ℝ) * ((broadcastReflMat (gSq q) F vT * W).trace).re /
        (μ * ((broadcastDirectMat (hSq q) * W).trace).re + σSqSq q)) := by rfl
theorem isBroadcastSdpFeasible_vecOuter_iff (vR vT : EuclideanSpace ℂ (Fin M))
    (w : EuclideanSpace ℂ (Fin N)) :
    IsBroadcastSdpFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT (vecOuter w.ofLp) ↔
      IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT w := by
  rw [isBroadcastSdpFeasible_iff, isBroadcastQoSFeasible_iff]
  simp only [posSemidef_vecOuter, true_and, broadcastAuxMat1_def, broadcastAuxMat2_def,
    broadcastReflMat_def, broadcastDirectMat_def, broadcastAuxVec1_def, broadcastAuxVec2_def,
    re_trace_vecOuter_mul_vecOuter, inner_add_left, inner_sub_left, broadcastPrimaryRate_eq,
    broadcastSecondaryDecodeRate_eq, broadcastSecondarySinr_def]
  refine and_congr ⟨fun h k ↦ by have := h k; linarith, fun h k ↦ by have := h k; linarith⟩
    (and_congr ⟨fun h q ↦ by have := h q; linarith, fun h q ↦ by have := h q; linarith⟩ Iff.rfl)
/-- Feasibility of primary passive parameters and split consensus variables for coupled shifts. -/
def IsBroadcastP31Feasible (w : EuclideanSpace ℂ (Fin N))
    (βR βT θR θT βRT βTT θRT θTT : Fin M → ℝ) : Prop :=
  IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) w ∧
    IsAmplitudeBounded βR βT ∧ IsPhaseInPeriod θR θT ∧ IsEnergySplitting βR βT ∧
    IsAmplitudeBounded βRT βTT ∧ starRisCoeffVec βRT θRT = starRisCoeffVec βR θR ∧
    starRisCoeffVec βTT θTT = starRisCoeffVec βT θT ∧
    IsEnergySplitting βRT βTT ∧ IsPhaseCorrelated θRT θTT
@[simp, grind =] theorem isBroadcastP31Feasible_iff (w : EuclideanSpace ℂ (Fin N))
    (βR βT θR θT βRT βTT θRT θTT : Fin M → ℝ) :
    IsBroadcastP31Feasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq w βR βT θR θT βRT βTT θRT
        θTT ↔ IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
          (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) w ∧
        IsAmplitudeBounded βR βT ∧ IsPhaseInPeriod θR θT ∧ IsEnergySplitting βR βT ∧
        IsAmplitudeBounded βRT βTT ∧ starRisCoeffVec βRT θRT = starRisCoeffVec βR θR ∧
        starRisCoeffVec βTT θTT = starRisCoeffVec βT θT ∧
        IsEnergySplitting βRT βTT ∧ IsPhaseCorrelated θRT θTT := by rfl
/-- Equivalence of passive STAR-RIS vectors $(v_r, v_t)$ under variable splitting. -/
theorem exists_tilde_p31_iff_p3 (w : EuclideanSpace ℂ (Fin N)) (vR vT : EuclideanSpace ℂ (Fin M)) :
    (∃ βR βT θR θT βRT βTT θRT θTT : Fin M → ℝ, vR = starRisCoeffVec βR θR ∧
        vT = starRisCoeffVec βT θT ∧ IsBroadcastP31Feasible L μ rMin γMin hPk gPk hSq gSq F
          σPkSq σSqSq w βR βT θR θT βRT βTT θRT θTT) ↔
      ∃ βR βT θR θT : Fin M → ℝ, vR = starRisCoeffVec βR θR ∧ vT = starRisCoeffVec βT θT ∧
        IsBroadcastFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq βR βT θR θT w := by
  refine ⟨?_, ?_⟩
  · rintro ⟨βR, βT, θR, θT, βRT, βTT, θRT, θTT, rfl, rfl, hP31⟩
    rcases (isBroadcastP31Feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hP31 with
      ⟨hQoS, hAmp, hPer, hES, hAmpT, hEqR, hEqT, _, hPC⟩
    let sp (θ : ℝ) : ℝ := if θ < Real.pi then θ + Real.pi / 2 else θ - Real.pi / 2
    have hsp {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ < 2 * Real.pi) :
        (0 ≤ sp θ ∧ sp θ < 2 * Real.pi) ∧ Real.cos (sp θ - θ) = 0 := by
      have := Real.pi_pos; dsimp [sp]; split_ifs <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      · rw [show θ + Real.pi / 2 - θ = Real.pi / 2 by ring, Real.cos_pi_div_two]
      · rw [show θ - Real.pi / 2 - θ = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    let θR' (m : Fin M) : ℝ := if βR m = 0 then sp (θT m) else θR m
    let θT' (m : Fin M) : ℝ := if βT m = 0 then sp (θR m) else θT m
    have hvR : starRisCoeffVec βR θR = starRisCoeffVec βR θR' := by
      ext m; simp only [starRisCoeffVec_apply, θR']; split_ifs <;> simp [starRisCoeff_def, *]
    have hvT : starRisCoeffVec βT θT = starRisCoeffVec βT θT' := by
      ext m; simp only [starRisCoeffVec_apply, θT']; split_ifs <;> simp [starRisCoeff_def, *]
    refine ⟨βR, βT, θR', θT', hvR, hvT, (isBroadcastFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _).mpr ⟨by rwa [← hvR, ← hvT], (isStarRisFeasible_iff _ _ _ _).mpr ⟨hAmp,
        (isPhaseInPeriod_iff _ _).mpr fun m ↦ ?_, hES,
        (isPhaseCorrelated_iff _ _).mpr fun m ↦ ?_⟩⟩⟩
    · rcases (isPhaseInPeriod_iff _ _).mp hPer m with ⟨hR0, hR2, hT0, hT2⟩
      exact ⟨by dsimp [θR']; split_ifs; exacts [(hsp hT0 hT2).1.1, hR0],
        by dsimp [θR']; split_ifs; exacts [(hsp hT0 hT2).1.2, hR2],
        by dsimp [θT']; split_ifs; exacts [(hsp hR0 hR2).1.1, hT0],
        by dsimp [θT']; split_ifs; exacts [(hsp hR0 hR2).1.2, hT2]⟩
    · rcases (isPhaseInPeriod_iff _ _).mp hPer m with ⟨hR0, hR2, hT0, hT2⟩
      have hsum := (isEnergySplitting_iff _ _).mp hES m; by_cases hRz : βR m = 0
      · simp [θR', θT', hRz, show βT m ≠ 0 by linarith, (hsp hT0 hT2).2]
      · by_cases hTz : βT m = 0
        · simp only [θR', θT', hRz, hTz, ↓reduceIte]
          rw [← Real.cos_neg, neg_sub]; exact (hsp hR0 hR2).2
        · simp only [θR', θT', hRz, hTz, ↓reduceIte]
          have hAm := (isAmplitudeBounded_iff _ _).mp hAmp m
          have hATm := (isAmplitudeBounded_iff _ _).mp hAmpT m
          exact cos_sub_eq_zero_of_starRisCoeff_eq
            (lt_of_le_of_ne hAm.1 (Ne.symm hRz)) (lt_of_le_of_ne hAm.2.2.1 (Ne.symm hTz))
            hATm.1 hATm.2.2.1 (by simpa using congr_arg (· m) hEqR)
            (by simpa using congr_arg (· m) hEqT) ((isPhaseCorrelated_iff _ _).mp hPC m)
  · rintro ⟨βR, βT, θR, θT, rfl, rfl, hP3⟩
    rcases (isBroadcastFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hP3 with ⟨hQoS, hSR⟩
    rcases (isStarRisFeasible_iff _ _ _ _).mp hSR with ⟨hAmp, hPer, hES, hPC⟩
    exact ⟨βR, βT, θR, θT, βR, βT, θR, θT, rfl, rfl, (isBroadcastP31Feasible_iff _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hQoS, hAmp, hPer, hES, hAmp, rfl, rfl, hES, hPC⟩⟩
end BroadcastExplicit
private theorem two_le_logb_add_logb_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (2 : ℝ) ≤ Real.logb 2 x + Real.logb 2 y ↔ 4 ≤ x * y := by
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  calc (2 : ℝ) ≤ Real.logb 2 x + Real.logb 2 y
    _ ↔ Real.logb 2 4 ≤ Real.logb 2 (x * y) := by rw [h4, Real.logb_mul hx.ne' hy.ne']
    _ ↔ 4 ≤ x * y := Real.logb_le_logb (by norm_num) (by norm_num) (mul_pos hx hy)
private noncomputable def p21HPk : Fin 3 → EuclideanSpace ℂ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![((Real.sqrt 2 / 2 : ℝ) : ℂ), ((Real.sqrt 2 / 2 : ℝ) : ℂ)]]
private noncomputable def p21GPk : Fin 3 → EuclideanSpace ℂ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, I],
    WithLp.toLp 2 ![((Real.sqrt 2 / 2 : ℝ) : ℂ), -((Real.sqrt 2 / 2 : ℝ) : ℂ)]]
private noncomputable def p21F : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℝ) : ℂ) • 1
private noncomputable def p21VR : EuclideanSpace ℂ (Fin 2) :=
  starRisCoeffVec (fun _ ↦ 1 / 2) (fun _ ↦ 0)
private noncomputable def p21VT : EuclideanSpace ℂ (Fin 2) :=
  starRisCoeffVec (fun _ ↦ 1 / 2) (fun _ ↦ Real.pi / 2)
private noncomputable def p21WStar : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1
private theorem p21_cascaded (g : EuclideanSpace ℂ (Fin 2)) :
    cascadedVec g p21F p21VR = g ∧ cascadedVec g p21F p21VT = (-I) • g := by
  have hscR : starRisCoeff 2⁻¹ 0 * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by rw [starRisCoeff_def]; simp
  have hscT : starRisCoeff 2⁻¹ (Real.pi / 2) * ((Real.sqrt 2 : ℝ) : ℂ) = I := by
    rw [starRisCoeff_def, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul, mul_right_comm]; simp
  have hvR_F : passiveMatrix p21VR * p21F = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p21VR, p21F, passiveMatrix_def, starRisCoeffVec_apply, hscR]
  have hvT_F : passiveMatrix p21VT * p21F = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p21VT, p21F, passiveMatrix_def, starRisCoeffVec_apply, hscT]
  exact ⟨by ext i; rw [cascadedVec_def, hvR_F, conjTranspose_one]; simp,
    by ext i; rw [cascadedVec_def, hvT_F, conjTranspose_smul, conjTranspose_one]; simp⟩
private noncomputable def p21HSq : Fin 1 → EuclideanSpace ℂ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 1]]
private noncomputable def p21GSq : Fin 1 → EuclideanSpace ℂ (Fin 2) :=
  ![WithLp.toLp 2 ![10, 10]]
private theorem p21_feasible :
    IsBroadcastSdpFeasible 50 (1 / 100) 1 1 p21HPk p21GPk p21HSq p21GSq p21F
      (fun _ ↦ 1) (fun _ ↦ 1) p21VR p21VT p21WStar := by
  have hW_eq : p21WStar = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; simp [p21WStar, Complex.real_smul]
  have htr (u : Fin 2 → ℂ) :
      ((vecOuter u * p21WStar).trace).re = (1 / 2 : ℝ) * (‖u 0‖ ^ 2 + ‖u 1‖ ^ 2) := by
    rw [hW_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      trace_vecOuter_eq_norm_sq (WithLp.toLp 2 u), Complex.real_smul, ← Complex.ofReal_mul,
      Complex.ofReal_re, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  rw [isBroadcastSdpFeasible_iff]
  refine ⟨by rw [hW_eq]; exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    fun k ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · fin_cases k <;> rw [broadcastAuxMat1_def, broadcastAuxMat2_def, broadcastAuxVec1_def,
      broadcastAuxVec2_def, (p21_cascaded _).1, htr, htr] <;> simp [p21HPk, p21GPk] <;>
      norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  · fin_cases q; rw [broadcastAuxMat1_def, broadcastAuxMat2_def, broadcastAuxVec1_def,
      broadcastAuxVec2_def, (p21_cascaded _).2, htr, htr]
    have hns1 : ‖(1 : ℂ) + -(I * 10)‖ ^ 2 = 101 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have hns2 : ‖(1 : ℂ) + I * 10‖ ^ 2 = 101 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have h5 : (2 : ℝ) ≤ Real.logb 2 (1 + 2⁻¹ * (101 + 101)) +
        Real.logb 2 (1 + 2⁻¹ * (101 + 101)) := by
      rw [two_le_logb_add_logb_iff (by norm_num) (by norm_num)]; norm_num
    simpa [p21HSq, p21GSq, hns1, hns2] using h5
  · fin_cases q; rw [broadcastReflMat_def, broadcastDirectMat_def, (p21_cascaded _).2, htr, htr]
    simp [p21HSq, p21GSq]; norm_num
private theorem p21_unique {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : IsBroadcastSdpFeasible 50 (1 / 100) 1 1 p21HPk p21GPk p21HSq p21GSq p21F
      (fun _ ↦ 1) (fun _ ↦ 1) p21VR p21VT W) :
    1 ≤ (W.trace).re ∧ ((W.trace).re ≤ 1 → W = p21WStar) := by
  rcases (isBroadcastSdpFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hW with ⟨hpsd, hc1, _, _⟩
  have h10 : W 1 0 = star (W 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hpsd.1 1) 0).symm
  have him (i : Fin 2) : (W i i).im = 0 := by
    have h : -(W i i).im = (W i i).im := by
      simpa [Matrix.conjTranspose_apply, Complex.ext_iff] using congr_fun (congr_fun hpsd.1 i) i
    linarith
  let a := (W 0 0).re; let d := (W 1 1).re; let b := (W 0 1).re; let c := (W 0 1).im
  have hW00 : W 0 0 = (a : ℂ) := Complex.ext rfl (by simpa using him 0)
  have hW11 : W 1 1 = (d : ℂ) := Complex.ext rfl (by simpa using him 1)
  have hexp (u0 u1 : ℂ) : ((vecOuter ![u0, u1] * W).trace).re = (u0 * star u0).re * a +
      (u1 * star u1).re * d + (u0 * star u1 * star (W 0 1) + u1 * star u0 * W 0 1).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      vecOuter_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h10, hW00, hW11]
    simp [Complex.add_re, Complex.mul_re, a, d]; ring
  let e1 (k : Fin 3) := (p21HPk k + p21GPk k).ofLp; let e2 (k : Fin 3) := (p21HPk k - p21GPk k).ofLp
  have hprod (k : Fin 3) :
      4 ≤ (1 + ((vecOuter (e1 k) * W).trace).re) * (1 + ((vecOuter (e2 k) * W).trace).re) := by
    have hk := hc1 k; rw [broadcastAuxMat1_def, broadcastAuxMat2_def, broadcastAuxVec1_def,
      broadcastAuxVec2_def, (p21_cascaded _).1] at hk; simp only [div_one, mul_one] at hk
    exact (two_le_logb_add_logb_iff
      (by linarith [re_trace_vecOuter_mul_nonneg_of_posSemidef (e1 k) hpsd])
      (by linarith [re_trace_vecOuter_mul_nonneg_of_posSemidef (e2 k) hpsd])).mp hk
  have hk0 : 4 ≤ (1 + a + d + 2 * b) * (1 + a + d - 2 * b) := by
    have h := hprod 0; rw [show e1 0 = ![1, 1] by ext i; fin_cases i <;> simp [e1, p21HPk, p21GPk],
      show e2 0 = ![1, -1] by ext i; fin_cases i <;> simp [e2, p21HPk, p21GPk], hexp, hexp] at h
    convert h using 1; simp [b]; ring
  have hk1 : 4 ≤ (1 + a + d - 2 * c) * (1 + a + d + 2 * c) := by
    have h := hprod 1; rw [show e1 1 = ![1, I] by ext i; fin_cases i <;> simp [e1, p21HPk, p21GPk],
      show e2 1 = ![1, -I] by ext i; fin_cases i <;> simp [e2, p21HPk, p21GPk], hexp, hexp] at h
    convert h using 1; simp [c]; ring
  have hk2 : 4 ≤ (1 + 2 * a) * (1 + 2 * d) := by
    have h := hprod 2; let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    rw [show e1 2 = ![s2, 0] by ext i; fin_cases i <;> simp [e1, s2, p21HPk, p21GPk],
      show e2 2 = ![0, s2] by ext i; fin_cases i <;> simp [e2, s2, p21HPk, p21GPk],
      hexp, hexp] at h; convert h using 1; simp [s2]
  have ha_nn : 0 ≤ a := by
    simpa [hexp 1 0] using re_trace_vecOuter_mul_nonneg_of_posSemidef ![1, 0] hpsd
  have hd_nn : 0 ≤ d := by
    simpa [hexp 0 1] using re_trace_vecOuter_mul_nonneg_of_posSemidef ![0, 1] hpsd
  rw [show (W.trace).re = a + d by simp [Matrix.trace, Fin.sum_univ_two, a, d]]
  refine ⟨by nlinarith [sq_nonneg b], fun had_le ↦ ?_⟩
  have hb0 : b = 0 := by nlinarith [sq_nonneg b]
  have hc0 : c = 0 := by nlinarith [sq_nonneg c]
  have h01 : W 0 1 = 0 := Complex.ext hb0 hc0
  have had : a = 1 / 2 ∧ d = 1 / 2 :=
    ⟨by nlinarith [sq_nonneg (a - d)], by nlinarith [sq_nonneg (a - d)]⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [p21WStar, hW00, hW11, h10, h01, had.1, had.2]
/-- Counterexample showing $W^* = \frac{1}{2} I_2$ of rank $2$ uniquely minimizes SDP trace. -/
theorem errata_p21_unique_opt_rank_two :
    ∃ (hPk gPk : Fin 3 → EuclideanSpace ℂ (Fin 2)) (hSq gSq : Fin 1 → EuclideanSpace ℂ (Fin 2))
      (F : Matrix (Fin 2) (Fin 2) ℂ) (βR βT θR θT : Fin 2 → ℝ) (WStar : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧
      IsStarRisFeasible βR βT θR θT ∧
      IsBroadcastSdpFeasible 50 (1 / 100) 1 1 hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) WStar ∧ (WStar.trace).re = 1 ∧
      (∀ W, IsBroadcastSdpFeasible 50 (1 / 100) 1 1 hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) W →
        1 ≤ (W.trace).re ∧ ((W.trace).re ≤ 1 → W = WStar)) ∧ WStar.rank = 2 ∧ WStar.rank ≠ 1 := by
  have hSR : IsStarRisFeasible (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ 1 / 2)
      (fun _ ↦ 0) (fun _ ↦ Real.pi / 2) := by
    rw [isStarRisFeasible_iff, isAmplitudeBounded_iff, isPhaseInPeriod_iff,
      isEnergySplitting_iff, isPhaseCorrelated_iff]; have := Real.pi_pos
    exact ⟨fun _ ↦ by norm_num, fun _ ↦ ⟨by norm_num, by positivity, by positivity, by linarith⟩,
      fun _ ↦ by norm_num, fun _ ↦ by simp⟩
  have hRank : p21WStar.rank = 2 := by
    rw [p21WStar, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num)), Matrix.rank_one, Fintype.card_fin]
  refine ⟨p21HPk, p21GPk, p21HSq, p21GSq, p21F, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2,
    fun _ ↦ 0, fun _ ↦ Real.pi / 2, p21WStar, ?_, ?_, ?_, hSR, p21_feasible,
    by simp [p21WStar, Matrix.trace], fun _ ↦ p21_unique, hRank, by omega⟩
  · intro k; fin_cases k
    · exact ⟨fun h ↦ by simpa [p21HPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
        fun h ↦ by simpa [p21GPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h⟩
    · exact ⟨fun h ↦ by simpa [p21HPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
        fun h ↦ by simpa [p21GPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h⟩
    · exact ⟨fun h ↦ by simpa [p21HPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
        fun h ↦ by simpa [p21GPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h⟩
  · intro q; fin_cases q
    exact ⟨fun h ↦ by simpa [p21HSq] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
      fun h ↦ by simpa [p21GSq] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h⟩
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [p21F] at h0
/-- Augmented Lagrangian consensus penalty in the PDD framework. -/
noncomputable def pddPenaltyTerm {M : ℕ} (ρ : ℝ)
    (lamR lamT vRT vTT vR vT : EuclideanSpace ℂ (Fin M)) : ℝ :=
  (1 / (2 * ρ)) * (‖vRT - vR + ρ • lamR‖ ^ 2 + ‖vTT - vT + ρ • lamT‖ ^ 2)
theorem pddPenaltyTerm_def {M : ℕ} (ρ : ℝ) (lamR lamT vRT vTT vR vT : EuclideanSpace ℂ (Fin M)) :
    pddPenaltyTerm ρ lamR lamT vRT vTT vR vT =
      (1 / (2 * ρ)) * (‖vRT - vR + ρ • lamR‖ ^ 2 + ‖vTT - vT + ρ • lamT‖ ^ 2) := by rfl
theorem convexOn_pddPenaltyTerm {M : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (lamR lamT vRT vTT : EuclideanSpace ℂ (Fin M)) :
    ConvexOn ℝ Set.univ (fun p : EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) ↦
      pddPenaltyTerm ρ lamR lamT vRT vTT p.1 p.2) := by
  let E := EuclideanSpace ℂ (Fin M); have hn : ConvexOn ℝ Set.univ (fun u : E ↦ ‖u‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
  let affR : (E × E) →ᵃ[ℝ] E := AffineMap.mk' (fun p ↦ vRT - p.1 + ρ • lamR)
    (-LinearMap.fst ℝ E E) 0 fun p ↦ by simp; abel
  let affT : (E × E) →ᵃ[ℝ] E := AffineMap.mk' (fun p ↦ vTT - p.2 + ρ • lamT)
    (-LinearMap.snd ℝ E E) 0 fun p ↦ by simp; abel
  exact ((hn.comp_affineMap affR).add (hn.comp_affineMap affT)).smul (by positivity)
section ScaQuad
variable {M : ℕ} (d : ℂ) (r vRef v : EuclideanSpace ℂ (Fin M))
/-- First-order Taylor surrogate of $\lvert d + \langle r, v\rangle_{\mathbb{C}}\rvert^2$. -/
noncomputable def scaQuadBranchPlus : ℝ := ‖d‖ ^ 2 + 2 * (star d * ⟪r, v⟫_ℂ).re +
  ‖⟪r, vRef⟫_ℂ‖ ^ 2 + 2 * (star ⟪r, vRef⟫_ℂ * ⟪r, v - vRef⟫_ℂ).re
theorem scaQuadBranchPlus_def : scaQuadBranchPlus d r vRef v = ‖d‖ ^ 2 +
    2 * (star d * ⟪r, v⟫_ℂ).re + ‖⟪r, vRef⟫_ℂ‖ ^ 2 +
      2 * (star ⟪r, vRef⟫_ℂ * ⟪r, v - vRef⟫_ℂ).re := by rfl
/-- First-order Taylor surrogate of $\lvert d - \langle r, v\rangle_{\mathbb{C}}\rvert^2$. -/
noncomputable def scaQuadBranchMinus : ℝ := ‖d‖ ^ 2 - 2 * (star d * ⟪r, v⟫_ℂ).re +
  ‖⟪r, vRef⟫_ℂ‖ ^ 2 + 2 * (star ⟪r, vRef⟫_ℂ * ⟪r, v - vRef⟫_ℂ).re
theorem scaQuadBranchMinus_def : scaQuadBranchMinus d r vRef v = ‖d‖ ^ 2 -
    2 * (star d * ⟪r, v⟫_ℂ).re + ‖⟪r, vRef⟫_ℂ‖ ^ 2 +
      2 * (star ⟪r, vRef⟫_ℂ * ⟪r, v - vRef⟫_ℂ).re := by rfl
theorem inner_vecOuter_sub_eq_star_inner_mul :
    ⟪vRef, (vecOuter r.ofLp).toEuclideanLin (v - vRef)⟫_ℂ =
      star ⟪r, vRef⟫_ℂ * ⟪r, v - vRef⟫_ℂ := by
  have hlin : (vecOuter r.ofLp).toEuclideanLin (v - vRef) = ⟪r, v - vRef⟫_ℂ • r := by
    ext i; change (vecOuter r.ofLp *ᵥ (v - vRef).ofLp) i = ⟪r, v - vRef⟫_ℂ * r.ofLp i
    simp only [Matrix.mulVec, vecOuter_apply, dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      Pi.star_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, inner_smul_right, Complex.star_def, inner_conj_symm, mul_comm]
private theorem complex_norm_add_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (star a * b).re + ‖b‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
theorem norm_add_inner_sq_sub_scaQuadBranchPlus :
    ‖d + ⟪r, v⟫_ℂ‖ ^ 2 - scaQuadBranchPlus d r vRef v = ‖⟪r, v - vRef⟫_ℂ‖ ^ 2 := by
  have hsplit : ⟪r, v⟫_ℂ = ⟪r, vRef⟫_ℂ + ⟪r, v - vRef⟫_ℂ := by
    rw [← inner_add_right, add_sub_cancel]
  rw [scaQuadBranchPlus_def, complex_norm_add_sq d ⟪r, v⟫_ℂ]
  nth_rw 2 [hsplit]; rw [complex_norm_add_sq ⟪r, vRef⟫_ℂ ⟪r, v - vRef⟫_ℂ]; ring
theorem norm_sub_inner_sq_sub_scaQuadBranchMinus :
    ‖d - ⟪r, v⟫_ℂ‖ ^ 2 - scaQuadBranchMinus d r vRef v = ‖⟪r, v - vRef⟫_ℂ‖ ^ 2 := by
  have hneg : scaQuadBranchMinus d r vRef v = scaQuadBranchPlus (-d) r vRef v := by
    simp only [scaQuadBranchMinus_def, scaQuadBranchPlus_def, norm_neg, star_neg, neg_mul,
      Complex.neg_re]; ring
  rw [hneg, show ‖d - ⟪r, v⟫_ℂ‖ = ‖-d + ⟪r, v⟫_ℂ‖ by rw [← norm_neg]; congr 1; ring]
  exact norm_add_inner_sq_sub_scaQuadBranchPlus (-d) r vRef v
@[simp, grind =] theorem scaQuadBranchPlus_self :
    scaQuadBranchPlus d r vRef vRef = ‖d + ⟪r, vRef⟫_ℂ‖ ^ 2 := by
  have h := norm_add_inner_sq_sub_scaQuadBranchPlus d r vRef vRef; simp at h; linarith
@[simp, grind =] theorem scaQuadBranchMinus_self :
    scaQuadBranchMinus d r vRef vRef = ‖d - ⟪r, vRef⟫_ℂ‖ ^ 2 := by
  have h := norm_sub_inner_sq_sub_scaQuadBranchMinus d r vRef vRef; simp at h; linarith
theorem scaQuadBranchPlus_le : scaQuadBranchPlus d r vRef v ≤ ‖d + ⟪r, v⟫_ℂ‖ ^ 2 := by
  linarith [norm_add_inner_sq_sub_scaQuadBranchPlus d r vRef v, sq_nonneg ‖⟪r, v - vRef⟫_ℂ‖]
theorem scaQuadBranchMinus_le : scaQuadBranchMinus d r vRef v ≤ ‖d - ⟪r, v⟫_ℂ‖ ^ 2 := by
  linarith [norm_sub_inner_sq_sub_scaQuadBranchMinus d r vRef v, sq_nonneg ‖⟪r, v - vRef⟫_ℂ‖]
end ScaQuad
private noncomputable def reMulInnerLinear {M : ℕ} (c : ℂ) (r : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) →ₗ[ℝ] ℝ where
  toFun v := (star c * ⟪r, v⟫_ℂ).re
  map_add' x y := by rw [inner_add_right, mul_add, Complex.add_re]
  map_smul' t x := by
    change (star c * ⟪r, (t : ℂ) • x⟫_ℂ).re = t * (star c * ⟪r, x⟫_ℂ).re
    rw [inner_smul_right, mul_left_comm, Complex.re_ofReal_mul]
private def mkRealAffine {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] ℝ) (c : ℝ) :
    E →ᵃ[ℝ] ℝ := AffineMap.mk' (fun x ↦ L x + c) L 0 fun x ↦ by simp [add_comm]
private theorem concaveOn_logb_two_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) (c : ℝ) : ConcaveOn ℝ {x | 0 < L x + c} (fun x ↦ Real.logb 2 (L x + c)) := by
  have hlog : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (Real.logb 2) := by
    convert strictConcaveOn_log_Ioi.concaveOn.smul
      (inv_nonneg.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le) using 1
    ext x; simp [Real.logb, div_eq_inv_mul]
  exact hlog.comp_affineMap (mkRealAffine L c)
section RateSca
variable {M N : ℕ} (h : EuclideanSpace ℂ (Fin N)) (g : EuclideanSpace ℂ (Fin M))
  (F : Matrix (Fin M) (Fin N) ℂ) (w : EuclideanSpace ℂ (Fin N))
/-- Two-branch SCA concave rate lower-bound surrogate around $v_{\mathrm{ref}}$. -/
noncomputable def broadcastRateSca (σSq : ℝ) (vRef v : EuclideanSpace ℂ (Fin M)) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + scaQuadBranchPlus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef v / σSq) +
    (1 / 2 : ℝ) * Real.logb 2 (1 + scaQuadBranchMinus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef v / σSq)
theorem broadcastRateSca_def (σSq : ℝ) (vRef v : EuclideanSpace ℂ (Fin M)) :
    broadcastRateSca h g F w σSq vRef v = (1 / 2 : ℝ) *
        Real.logb 2 (1 + scaQuadBranchPlus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef v / σSq) +
      (1 / 2 : ℝ) * Real.logb 2
        (1 + scaQuadBranchMinus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef v / σSq) := by rfl
theorem broadcastRateSca_self_eq_primary (σSq : ℝ) (vR : EuclideanSpace ℂ (Fin M)) :
    broadcastRateSca h g F w σSq vR vR = broadcastPrimaryRate h g F vR w σSq := by
  rw [broadcastRateSca_def, scaQuadBranchPlus_self, scaQuadBranchMinus_self,
    inner_diagChannelVec_eq, broadcastPrimaryRate_eq]
theorem broadcastRateSca_self_eq_secondary (σSq : ℝ) (vT : EuclideanSpace ℂ (Fin M)) :
    broadcastRateSca h g F w σSq vT vT = broadcastSecondaryDecodeRate h g F vT w σSq := by
  rw [broadcastSecondaryDecodeRate_eq, ← broadcastPrimaryRate_eq, broadcastRateSca_self_eq_primary]
theorem broadcastRateSca_le_broadcastPrimaryRate {σSq : ℝ} (hσ : 0 < σSq)
    (vRef vR : EuclideanSpace ℂ (Fin M))
    (hPlus : 0 < 1 + scaQuadBranchPlus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef vR / σSq)
    (hMinus : 0 < 1 + scaQuadBranchMinus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef vR / σSq) :
    broadcastRateSca h g F w σSq vRef vR ≤ broadcastPrimaryRate h g F vR w σSq := by
  rw [broadcastRateSca_def, broadcastPrimaryRate_eq, ← inner_diagChannelVec_eq]
  have hleP : 1 + scaQuadBranchPlus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef vR / σSq ≤
      1 + ‖⟪h, w⟫_ℂ + ⟪diagChannelVec g F w, vR⟫_ℂ‖ ^ 2 / σSq := by
    have := scaQuadBranchPlus_le ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef vR; gcongr
  have hleM : 1 + scaQuadBranchMinus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef vR / σSq ≤
      1 + ‖⟪h, w⟫_ℂ - ⟪diagChannelVec g F w, vR⟫_ℂ‖ ^ 2 / σSq := by
    have := scaQuadBranchMinus_le ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef vR; gcongr
  linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) hPlus hleP,
    Real.logb_le_logb_of_le (b := 2) (by norm_num) hMinus hleM]
theorem broadcastRateSca_le_broadcastSecondaryDecodeRate {σSq : ℝ} (hσ : 0 < σSq)
    (vRef vT : EuclideanSpace ℂ (Fin M))
    (hPlus : 0 < 1 + scaQuadBranchPlus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef vT / σSq)
    (hMinus : 0 < 1 + scaQuadBranchMinus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef vT / σSq) :
    broadcastRateSca h g F w σSq vRef vT ≤ broadcastSecondaryDecodeRate h g F vT w σSq := by
  rw [broadcastSecondaryDecodeRate_eq, ← broadcastPrimaryRate_eq]
  exact broadcastRateSca_le_broadcastPrimaryRate h g F w hσ vRef vT hPlus hMinus
/-- `broadcastRateSca` is concave on the strict positivity domain of both linearized SNRs. -/
theorem concaveOn_broadcastRateSca (σSq : ℝ) (vRef : EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ {v : EuclideanSpace ℂ (Fin M) |
      0 < 1 + scaQuadBranchPlus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef v / σSq ∧
        0 < 1 + scaQuadBranchMinus ⟪h, w⟫_ℂ (diagChannelVec g F w) vRef v / σSq}
      (broadcastRateSca h g F w σSq vRef) := by
  let d := ⟪h, w⟫_ℂ; let r := diagChannelVec g F w
  let c0 := 1 + (‖d‖ ^ 2 + ‖⟪r, vRef⟫_ℂ‖ ^ 2 - 2 * (star ⟪r, vRef⟫_ℂ * ⟪r, vRef⟫_ℂ).re) / σSq
  let LP := (2 / σSq) • (reMulInnerLinear d r + reMulInnerLinear ⟪r, vRef⟫_ℂ r)
  let LM := (2 / σSq) • (-reMulInnerLinear d r + reMulInnerLinear ⟪r, vRef⟫_ℂ r)
  have hP (v) : 1 + scaQuadBranchPlus d r vRef v / σSq = LP v + c0 := by
    change _ = (2 / σSq) * ((star d * ⟪r, v⟫_ℂ).re + (star ⟪r, vRef⟫_ℂ * ⟪r, v⟫_ℂ).re) + c0
    rw [scaQuadBranchPlus_def, inner_sub_right, mul_sub, Complex.sub_re]; dsimp [c0]; ring
  have hM (v) : 1 + scaQuadBranchMinus d r vRef v / σSq = LM v + c0 := by
    change _ = (2 / σSq) * (-(star d * ⟪r, v⟫_ℂ).re + (star ⟪r, vRef⟫_ℂ * ⟪r, v⟫_ℂ).re) + c0
    rw [scaQuadBranchMinus_def, inner_sub_right, mul_sub, Complex.sub_re]; dsimp [c0]; ring
  have hcP := concaveOn_logb_two_pos LP c0; have hcM := concaveOn_logb_two_pos LM c0
  simp_rw [show ⟪h, w⟫_ℂ = d from rfl, show diagChannelVec g F w = r from rfl, hP, hM]
  convert ((hcP.subset Set.inter_subset_left (hcP.1.inter hcM.1)).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).add ((hcM.subset Set.inter_subset_right
      (hcP.1.inter hcM.1)).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)) using 1
  · rfl
  · funext v; simp [Pi.add_apply, smul_eq_mul, broadcastRateSca_def, hP, hM, d, r]
end RateSca
section SinrSca
variable {M N : ℕ} (L : ℕ) (μ : ℝ) (hSq : EuclideanSpace ℂ (Fin N))
  (gSq : EuclideanSpace ℂ (Fin M)) (F : Matrix (Fin M) (Fin N) ℂ) (w : EuclideanSpace ℂ (Fin N))
/-- Imperfect-SIC residual direct-link interference power $\chi_q$. -/
noncomputable def broadcastDirectInterference : ℝ :=
  μ * ((broadcastDirectMat hSq * vecOuter w.ofLp).trace).re
theorem broadcastDirectInterference_def : broadcastDirectInterference μ hSq w =
    μ * ((broadcastDirectMat hSq * vecOuter w.ofLp).trace).re := by rfl
@[simp, grind =] theorem broadcastDirectInterference_eq :
    broadcastDirectInterference μ hSq w = μ * ‖⟪hSq, w⟫_ℂ‖ ^ 2 := by
  rw [broadcastDirectInterference_def, broadcastDirectMat_def, re_trace_vecOuter_mul_vecOuter]
/-- First-order SCA affine lower-bound surrogate $\overline{\gamma}_{b,q}$ for secondary SINR. -/
noncomputable def broadcastSecondarySinrSca (σSq : ℝ) (vRef v : EuclideanSpace ℂ (Fin M)) : ℝ :=
  let r := diagChannelVec gSq F w; let χ := broadcastDirectInterference μ hSq w
  ((L : ℝ) / (χ + σSq)) * ‖⟪r, vRef⟫_ℂ‖ ^ 2 +
    2 * ((L : ℝ) / (χ + σSq)) * (star ⟪r, vRef⟫_ℂ * ⟪r, v - vRef⟫_ℂ).re
theorem broadcastSecondarySinrSca_def (σSq : ℝ) (vRef v : EuclideanSpace ℂ (Fin M)) :
    broadcastSecondarySinrSca L μ hSq gSq F w σSq vRef v =
      ((L : ℝ) / (broadcastDirectInterference μ hSq w + σSq)) *
          ‖⟪diagChannelVec gSq F w, vRef⟫_ℂ‖ ^ 2 +
        2 * ((L : ℝ) / (broadcastDirectInterference μ hSq w + σSq)) *
          (star ⟪diagChannelVec gSq F w, vRef⟫_ℂ *
            ⟪diagChannelVec gSq F w, v - vRef⟫_ℂ).re := by rfl
theorem broadcastSecondarySinrSca_self (σSq : ℝ) (vT : EuclideanSpace ℂ (Fin M)) :
    broadcastSecondarySinrSca L μ hSq gSq F w σSq vT vT =
      broadcastSecondarySinr L μ hSq gSq F vT w σSq := by
  rw [broadcastSecondarySinrSca_def, broadcastSecondarySinr_def, broadcastDirectInterference_eq,
    inner_diagChannelVec_eq]; simp [div_mul_eq_mul_div]
theorem broadcastSecondarySinr_sub_sca (σSq : ℝ) (vRef vT : EuclideanSpace ℂ (Fin M)) :
    broadcastSecondarySinr L μ hSq gSq F vT w σSq -
        broadcastSecondarySinrSca L μ hSq gSq F w σSq vRef vT =
      ((L : ℝ) / (broadcastDirectInterference μ hSq w + σSq)) *
        ‖⟪diagChannelVec gSq F w, vT - vRef⟫_ℂ‖ ^ 2 := by
  have hq := norm_add_inner_sq_sub_scaQuadBranchPlus 0 (diagChannelVec gSq F w) vRef vT
  simp only [scaQuadBranchPlus_def, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, star_zero, zero_mul, Complex.zero_re, mul_zero] at hq
  rw [broadcastSecondarySinr_def, broadcastSecondarySinrSca_def, broadcastDirectInterference_eq,
    ← inner_diagChannelVec_eq,
    show ((L : ℝ) * ‖⟪diagChannelVec gSq F w, vT⟫_ℂ‖ ^ 2) / (μ * ‖⟪hSq, w⟫_ℂ‖ ^ 2 + σSq) =
      ((L : ℝ) / (μ * ‖⟪hSq, w⟫_ℂ‖ ^ 2 + σSq)) * ‖⟪diagChannelVec gSq F w, vT⟫_ℂ‖ ^ 2 by ring,
    ← hq]; ring
theorem concaveOn_broadcastSecondarySinrSca (σSq : ℝ) (vRef : EuclideanSpace ℂ (Fin M)) :
    ConcaveOn ℝ Set.univ (broadcastSecondarySinrSca L μ hSq gSq F w σSq vRef) := by
  let r := diagChannelVec gSq F w; let c := (L : ℝ) / (broadcastDirectInterference μ hSq w + σSq)
  let aff := mkRealAffine ((2 * c) • reMulInnerLinear ⟪r, vRef⟫_ℂ r)
    (c * ‖⟪r, vRef⟫_ℂ‖ ^ 2 - 2 * c * (star ⟪r, vRef⟫_ℂ * ⟪r, vRef⟫_ℂ).re)
  convert (concaveOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).comp_affineMap aff using 1
  · rfl
  · funext v; change _ = (2 * c) * (star ⟪r, vRef⟫_ℂ * ⟪r, v⟫_ℂ).re + _
    rw [broadcastSecondarySinrSca_def, inner_sub_right, mul_sub, Complex.sub_re]
    dsimp [r, c]; ring
end SinrSca
theorem broadcastSecondarySinrSca_le_broadcastSecondarySinr {M N : ℕ} (L : ℕ) {μ : ℝ} (hμ : 0 ≤ μ)
    (hSq : EuclideanSpace ℂ (Fin N)) (gSq : EuclideanSpace ℂ (Fin M))
    (F : Matrix (Fin M) (Fin N) ℂ) (w : EuclideanSpace ℂ (Fin N)) {σSq : ℝ} (hσ : 0 < σSq)
    (vRef vT : EuclideanSpace ℂ (Fin M)) :
    broadcastSecondarySinrSca L μ hSq gSq F w σSq vRef vT ≤
      broadcastSecondarySinr L μ hSq gSq F vT w σSq := by
  have hdiff := broadcastSecondarySinr_sub_sca L μ hSq gSq F w σSq vRef vT
  rw [broadcastDirectInterference_eq] at hdiff
  linarith [show 0 ≤ ((L : ℝ) / (μ * ‖⟪hSq, w⟫_ℂ‖ ^ 2 + σSq)) *
    ‖⟪diagChannelVec gSq F w, vT - vRef⟫_ℂ‖ ^ 2 by positivity]
/-- Residual-augmented PDD objective $-\sum_i \alpha_i + \mathrm{pddPenaltyTerm}$. -/
noncomputable def broadcastP34Objective {K Q M : ℕ} (ρ : ℝ)
    (lamR lamT vRT vTT vR vT : EuclideanSpace ℂ (Fin M)) (α : Fin (K + Q + Q) → ℝ) : ℝ :=
  -(∑ i : Fin (K + Q + Q), α i) + pddPenaltyTerm ρ lamR lamT vRT vTT vR vT
theorem broadcastP34Objective_def {K Q M : ℕ} (ρ : ℝ)
    (lamR lamT vRT vTT vR vT : EuclideanSpace ℂ (Fin M)) (α : Fin (K + Q + Q) → ℝ) :
    broadcastP34Objective ρ lamR lamT vRT vTT vR vT α =
      -(∑ i : Fin (K + Q + Q), α i) + pddPenaltyTerm ρ lamR lamT vRT vTT vR vT := by rfl
theorem convexOn_broadcastP34Objective {K Q M : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (lamR lamT vRT vTT : EuclideanSpace ℂ (Fin M)) : ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) × (Fin (K + Q + Q) → ℝ) ↦
        broadcastP34Objective ρ lamR lamT vRT vTT p.1 p.2.1 p.2.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hp := (convexOn_pddPenaltyTerm hρ lamR lamT vRT vTT).2
    (Set.mem_univ (x.1, x.2.1)) (Set.mem_univ (y.1, y.2.1)) ha hb hab
  simp only [broadcastP34Objective_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
/-- Elementwise convex unit-ball relaxation $\lvert v_m^r\rvert^2 + \lvert v_m^t\rvert^2 \le 1$. -/
def IsUnitModulusLe {M : ℕ} (vR vT : EuclideanSpace ℂ (Fin M)) : Prop :=
  ∀ m : Fin M, ‖vR m‖ ^ 2 + ‖vT m‖ ^ 2 ≤ 1
@[simp, grind =] theorem isUnitModulusLe_iff {M : ℕ} (vR vT : EuclideanSpace ℂ (Fin M)) :
    IsUnitModulusLe vR vT ↔ ∀ m : Fin M, ‖vR m‖ ^ 2 + ‖vT m‖ ^ 2 ≤ 1 := by rfl
theorem convex_isUnitModulusLe {M : ℕ} : Convex ℝ
    {p : EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) | IsUnitModulusLe p.1 p.2} := by
  have hn := (convexOn_norm (E := ℂ) convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
  intro x hx y hy a b ha hb hab m
  have hR := hn.2 (Set.mem_univ (x.1 m)) (Set.mem_univ (y.1 m)) ha hb hab
  have hT := hn.2 (Set.mem_univ (x.2 m)) (Set.mem_univ (y.2 m)) ha hb hab
  simp only [Pi.pow_apply, smul_eq_mul] at hR hT; have h1 : a * 1 + b * 1 = 1 := by linarith
  change ‖a • x.1.ofLp m + b • y.1.ofLp m‖ ^ 2 + ‖a • x.2.ofLp m + b • y.2.ofLp m‖ ^ 2 ≤ 1
  linarith [mul_le_mul_of_nonneg_left (hx m) ha, mul_le_mul_of_nonneg_left (hy m) hb]
section P34System
variable {K Q M N : ℕ} (L : ℕ) (μ rMin γMin : ℝ)
  (hPk : Fin K → EuclideanSpace ℂ (Fin N)) (gPk : Fin K → EuclideanSpace ℂ (Fin M))
  (hSq : Fin Q → EuclideanSpace ℂ (Fin N)) (gSq : Fin Q → EuclideanSpace ℂ (Fin M))
  (F : Matrix (Fin M) (Fin N) ℂ) (w : EuclideanSpace ℂ (Fin N))
  (σPkSq : Fin K → ℝ) (σSqSq : Fin Q → ℝ) (vRefR vRefT : EuclideanSpace ℂ (Fin M))
/-- Feasibility of the passive SCA subproblem with residual vector $\alpha$ and unit-power sum on
the strict positivity domain of the linearized logarithms. -/
def IsBroadcastP34Feasible (vR vT : EuclideanSpace ℂ (Fin M)) (α : Fin (K + Q + Q) → ℝ) : Prop :=
  (∀ k : Fin K,
    0 < 1 + scaQuadBranchPlus ⟪hPk k, w⟫_ℂ (diagChannelVec (gPk k) F w) vRefR vR / σPkSq k ∧
    0 < 1 + scaQuadBranchMinus ⟪hPk k, w⟫_ℂ (diagChannelVec (gPk k) F w) vRefR vR / σPkSq k ∧
    rMin + α ⟨k.1, by omega⟩ ≤ broadcastRateSca (hPk k) (gPk k) F w (σPkSq k) vRefR vR) ∧
  (∀ q : Fin Q,
    0 < 1 + scaQuadBranchPlus ⟪hSq q, w⟫_ℂ (diagChannelVec (gSq q) F w) vRefT vT / σSqSq q ∧
    0 < 1 + scaQuadBranchMinus ⟪hSq q, w⟫_ℂ (diagChannelVec (gSq q) F w) vRefT vT / σSqSq q ∧
    rMin + α ⟨K + q.1, by omega⟩ ≤ broadcastRateSca (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧
  (∀ q : Fin Q, γMin + α ⟨K + Q + q.1, by omega⟩ ≤
    broadcastSecondarySinrSca L μ (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧ IsUnitModulusSum vR vT
@[simp, grind =] theorem isBroadcastP34Feasible_iff (vR vT : EuclideanSpace ℂ (Fin M))
    (α : Fin (K + Q + Q) → ℝ) :
    IsBroadcastP34Feasible L μ rMin γMin hPk gPk hSq gSq F w σPkSq σSqSq vRefR vRefT vR vT α ↔
      (∀ k : Fin K,
        0 < 1 + scaQuadBranchPlus ⟪hPk k, w⟫_ℂ (diagChannelVec (gPk k) F w) vRefR vR / σPkSq k ∧
        0 < 1 + scaQuadBranchMinus ⟪hPk k, w⟫_ℂ (diagChannelVec (gPk k) F w) vRefR vR / σPkSq k ∧
        rMin + α ⟨k.1, by omega⟩ ≤ broadcastRateSca (hPk k) (gPk k) F w (σPkSq k) vRefR vR) ∧
      (∀ q : Fin Q,
        0 < 1 + scaQuadBranchPlus ⟪hSq q, w⟫_ℂ (diagChannelVec (gSq q) F w) vRefT vT / σSqSq q ∧
        0 < 1 + scaQuadBranchMinus ⟪hSq q, w⟫_ℂ (diagChannelVec (gSq q) F w) vRefT vT / σSqSq q ∧
        rMin + α ⟨K + q.1, by omega⟩ ≤ broadcastRateSca (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧
      (∀ q : Fin Q, γMin + α ⟨K + Q + q.1, by omega⟩ ≤
        broadcastSecondarySinrSca L μ (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧
      IsUnitModulusSum vR vT := by rfl
/-- Convexified passive SCA feasibility replacing `IsUnitModulusSum` by `IsUnitModulusLe` on the
strict positivity domain of the linearized logarithms. -/
def IsBroadcastP34RelaxedFeasible (vR vT : EuclideanSpace ℂ (Fin M))
    (α : Fin (K + Q + Q) → ℝ) : Prop := (∀ k : Fin K,
    0 < 1 + scaQuadBranchPlus ⟪hPk k, w⟫_ℂ (diagChannelVec (gPk k) F w) vRefR vR / σPkSq k ∧
    0 < 1 + scaQuadBranchMinus ⟪hPk k, w⟫_ℂ (diagChannelVec (gPk k) F w) vRefR vR / σPkSq k ∧
    rMin + α ⟨k.1, by omega⟩ ≤ broadcastRateSca (hPk k) (gPk k) F w (σPkSq k) vRefR vR) ∧
  (∀ q : Fin Q,
    0 < 1 + scaQuadBranchPlus ⟪hSq q, w⟫_ℂ (diagChannelVec (gSq q) F w) vRefT vT / σSqSq q ∧
    0 < 1 + scaQuadBranchMinus ⟪hSq q, w⟫_ℂ (diagChannelVec (gSq q) F w) vRefT vT / σSqSq q ∧
    rMin + α ⟨K + q.1, by omega⟩ ≤ broadcastRateSca (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧
  (∀ q : Fin Q, γMin + α ⟨K + Q + q.1, by omega⟩ ≤
    broadcastSecondarySinrSca L μ (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧ IsUnitModulusLe vR vT
@[simp, grind =] theorem isBroadcastP34RelaxedFeasible_iff (vR vT : EuclideanSpace ℂ (Fin M))
    (α : Fin (K + Q + Q) → ℝ) :
    IsBroadcastP34RelaxedFeasible L μ rMin γMin hPk gPk hSq gSq F w σPkSq σSqSq vRefR vRefT vR
        vT α ↔ (∀ k : Fin K,
        0 < 1 + scaQuadBranchPlus ⟪hPk k, w⟫_ℂ (diagChannelVec (gPk k) F w) vRefR vR / σPkSq k ∧
        0 < 1 + scaQuadBranchMinus ⟪hPk k, w⟫_ℂ (diagChannelVec (gPk k) F w) vRefR vR / σPkSq k ∧
        rMin + α ⟨k.1, by omega⟩ ≤ broadcastRateSca (hPk k) (gPk k) F w (σPkSq k) vRefR vR) ∧
      (∀ q : Fin Q,
        0 < 1 + scaQuadBranchPlus ⟪hSq q, w⟫_ℂ (diagChannelVec (gSq q) F w) vRefT vT / σSqSq q ∧
        0 < 1 + scaQuadBranchMinus ⟪hSq q, w⟫_ℂ (diagChannelVec (gSq q) F w) vRefT vT / σSqSq q ∧
        rMin + α ⟨K + q.1, by omega⟩ ≤ broadcastRateSca (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧
      (∀ q : Fin Q, γMin + α ⟨K + Q + q.1, by omega⟩ ≤
        broadcastSecondarySinrSca L μ (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧
      IsUnitModulusLe vR vT := by rfl
/-- Joint convexity of `IsBroadcastP34RelaxedFeasible` over $(v_r, v_t, \alpha)$. -/
theorem convex_broadcastP34RelaxedFeasible : Convex ℝ
    {p : EuclideanSpace ℂ (Fin M) × EuclideanSpace ℂ (Fin M) × (Fin (K + Q + Q) → ℝ) |
      IsBroadcastP34RelaxedFeasible L μ rMin γMin hPk gPk hSq gSq F w σPkSq σSqSq
        vRefR vRefT p.1 p.2.1 p.2.2} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq, isBroadcastP34RelaxedFeasible_iff] at hx hy ⊢
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hc1 : a * rMin + b * rMin = rMin := by rw [← add_mul, hab, one_mul]
  have hc2 : a * γMin + b * γMin = γMin := by rw [← add_mul, hab, one_mul]
  have hRate {h' : EuclideanSpace ℂ (Fin N)} {g' vRef u1 u2 : EuclideanSpace ℂ (Fin M)} {σ : ℝ}
      {α1 α2 : ℝ} (hu : (0 < 1 + scaQuadBranchPlus ⟪h', w⟫_ℂ (diagChannelVec g' F w) vRef u1 / σ ∧
        0 < 1 + scaQuadBranchMinus ⟪h', w⟫_ℂ (diagChannelVec g' F w) vRef u1 / σ) ∧
        rMin + α1 ≤ broadcastRateSca h' g' F w σ vRef u1)
      (hv : (0 < 1 + scaQuadBranchPlus ⟪h', w⟫_ℂ (diagChannelVec g' F w) vRef u2 / σ ∧
        0 < 1 + scaQuadBranchMinus ⟪h', w⟫_ℂ (diagChannelVec g' F w) vRef u2 / σ) ∧
        rMin + α2 ≤ broadcastRateSca h' g' F w σ vRef u2) := by
    have hc := concaveOn_broadcastRateSca h' g' F w σ vRef
    have h1 := hc.1 hu.1 hv.1 ha hb hab; have h2 := hc.2 hu.1 hv.1 ha hb hab
    simp only [smul_eq_mul] at h2
    have h3 : rMin + (a * α1 + b * α2) ≤ broadcastRateSca h' g' F w σ vRef (a • u1 + b • u2) := by
      linarith [mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2 hb]
    exact And.intro h1.1 (And.intro h1.2 h3)
  refine ⟨fun k ↦ hRate (by simpa [and_assoc] using hx.1 k) (by simpa [and_assoc] using hy.1 k),
    fun q ↦ hRate (by simpa [and_assoc] using hx.2.1 q) (by simpa [and_assoc] using hy.2.1 q),
    fun q ↦ ?_,
    convex_isUnitModulusLe (x := (x.1, x.2.1)) hx.2.2.2 (y := (y.1, y.2.1)) hy.2.2.2 ha hb hab⟩
  have h2 := (concaveOn_broadcastSecondarySinrSca L μ (hSq q) (gSq q) F w (σSqSq q) vRefT).2
    (Set.mem_univ x.2.1) (Set.mem_univ y.2.1) ha hb hab
  simp only [smul_eq_mul] at h2; linarith [mul_le_mul_of_nonneg_left (hx.2.2.1 q) ha,
    mul_le_mul_of_nonneg_left (hy.2.2.1 q) hb]
end P34System
/-- Non-convexity of `IsUnitModulusSum` and `IsBroadcastP34Feasible` over $\mathbb{R}$ on a
non-degenerate coupled STAR-RIS feasible instance ($M = N = 2, K = Q = 1, L = 50$). -/
theorem errata_c12_not_convex : ¬ Convex ℝ
      {p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) | IsUnitModulusSum p.1 p.2} ∧
    ∃ (hPk gPk : Fin 1 → EuclideanSpace ℂ (Fin 2)) (hSq gSq : Fin 1 → EuclideanSpace ℂ (Fin 2))
      (F : Matrix (Fin 2) (Fin 2) ℂ) (βR βT θR θT : Fin 2 → ℝ) (w : EuclideanSpace ℂ (Fin 2)),
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧ w ≠ 0 ∧
      IsStarRisFeasible βR βT θR θT ∧
      IsBroadcastQoSFeasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) w ∧
      ¬ Convex ℝ {p : EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2) × (Fin (1 + 1 + 1) → ℝ) |
        IsBroadcastP34Feasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq F w (fun _ ↦ 1) (fun _ ↦ 1)
          (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) p.1 p.2.1 p.2.2} := by
  let βR : Fin 2 → ℝ := fun _ ↦ 1 / 2; let βT : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θR : Fin 2 → ℝ := fun _ ↦ 0; let θT : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  let hPk : Fin 1 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![2, 0]]
  let gPk : Fin 1 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![1 / 2, 0]]
  let hSq : Fin 1 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![10, 0]]
  let gSq : Fin 1 → EuclideanSpace ℂ (Fin 2) := ![WithLp.toLp 2 ![10, 0]]
  let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hSR : IsStarRisFeasible βR βT θR θT := by
    rw [isStarRisFeasible_iff, isAmplitudeBounded_iff, isPhaseInPeriod_iff,
      isEnergySplitting_iff, isPhaseCorrelated_iff]; have := Real.pi_pos
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ ?_, fun _ ↦ by norm_num, fun _ ↦ by dsimp [θR, θT]; simp⟩
    dsimp [θR, θT]; exact ⟨le_rfl, by linarith, by positivity, by linarith⟩
  have hUM : IsUnitModulusSum p21VR p21VT := isUnitModulusSum_starRisCoeffVec θR θT
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    ((isEnergySplitting_iff _ _).mpr fun _ ↦ by norm_num)
  have hUMN : IsUnitModulusSum (-p21VR) p21VT := (isUnitModulusSum_iff _ _).mpr fun m ↦ by
    simpa only [PiLp.neg_apply, norm_neg] using (isUnitModulusSum_iff _ _).mp hUM m
  have hl2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hp21_log (x : ℝ) (hx : 2 ≤ x) : (1 : ℝ) ≤ Real.logb 2 x := by
    rw [← hl2]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx
  have hinHP : ⟪hPk 0, w⟫_ℂ = (2 : ℂ) := by
    apply Complex.ext <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hPk, w]
  have hinGP : ⟪gPk 0, w⟫_ℂ = (1 / 2 : ℂ) := by
    apply Complex.ext <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, gPk, w]
  have hinHS : ⟪hSq 0, w⟫_ℂ = (10 : ℂ) := by
    apply Complex.ext <;>
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hSq, w]
  have hQoS : IsBroadcastQoSFeasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq p21F
      (fun _ ↦ 1) (fun _ ↦ 1) p21VR p21VT w := by
    rw [isBroadcastQoSFeasible_iff]
    refine ⟨fun k ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [broadcastPrimaryRate_eq, (p21_cascaded _).1, hinHP, hinGP]
      have hn1 : ‖(2 : ℂ) + 1 / 2‖ ^ 2 = (25 / 4 : ℝ) := by norm_num
      have hn2 : ‖(2 : ℂ) - 1 / 2‖ ^ 2 = (9 / 4 : ℝ) := by norm_num
      rw [hn1, hn2]; linarith [hp21_log (1 + (25 / 4 : ℝ) / 1) (by norm_num),
        hp21_log (1 + (9 / 4 : ℝ) / 1) (by norm_num)]
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      rw [broadcastSecondaryDecodeRate_eq, (p21_cascaded _).2, inner_smul_left, hinHS,
        map_neg, Complex.conj_I, neg_neg]
      have hn1 : ‖(10 : ℂ) + I * 10‖ ^ 2 = 200 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      have hn2 : ‖(10 : ℂ) - I * 10‖ ^ 2 = 200 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      rw [hn1, hn2]; linarith [hp21_log (1 + (200 : ℝ) / 1) (by norm_num)]
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      rw [broadcastSecondarySinr_def, (p21_cascaded _).2, inner_smul_left, hinHS,
        map_neg, Complex.conj_I, neg_neg, norm_mul, norm_I, one_mul]
      norm_num
  refine ⟨fun hconv ↦ ?_, hPk, gPk, hSq, gSq, p21F, βR, βT, θR, θT, w, ?_, ?_, ?_, ?_, hSR,
    hQoS, fun hconv ↦ ?_⟩
  · have h0 := (isUnitModulusSum_iff _ _).mp (@hconv (p21VR, p21VT) hUM (-p21VR, p21VT) hUMN
      (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)) 0
    have hvr0 : ((1 / 2 : ℝ) • p21VR + (1 / 2 : ℝ) • -p21VR) 0 = 0 := by simp
    have hvt0 : ‖((1 / 2 : ℝ) • p21VT + (1 / 2 : ℝ) • p21VT) 0‖ ^ 2 = 1 / 2 := by
      rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
      simp [p21VT, norm_sq_starRisCoeff]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at h0
    rw [hvr0, norm_zero, zero_pow two_ne_zero, zero_add, hvt0] at h0; norm_num at h0
  · intro k; obtain rfl : k = 0 := Subsingleton.elim k 0
    exact ⟨fun h ↦ by simpa [hPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
      fun h ↦ by simpa [gPk] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h⟩
  · intro q; obtain rfl : q = 0 := Subsingleton.elim q 0
    exact ⟨fun h ↦ by simpa [hSq] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h,
      fun h ↦ by simpa [gSq] using congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h⟩
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [p21F] at h0
  · intro h; have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h; simp [w] at h0
  · have hQ := hQoS; rw [isBroadcastQoSFeasible_iff] at hQ
    have hF0 : IsBroadcastP34Feasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq p21F w
        (fun _ ↦ 1) (fun _ ↦ 1) p21VR p21VT p21VR p21VT 0 := by
      rw [isBroadcastP34Feasible_iff]
      refine ⟨fun k ↦ ⟨?_, ?_, ?_⟩, fun q ↦ ⟨?_, ?_, ?_⟩, fun q ↦ ?_, hUM⟩
      · rw [scaQuadBranchPlus_self]; positivity
      · rw [scaQuadBranchMinus_self]; positivity
      · rw [Pi.zero_apply, add_zero, broadcastRateSca_self_eq_primary]; exact hQ.1 k
      · rw [scaQuadBranchPlus_self]; positivity
      · rw [scaQuadBranchMinus_self]; positivity
      · rw [Pi.zero_apply, add_zero, broadcastRateSca_self_eq_secondary]; exact hQ.2.1 q
      · rw [Pi.zero_apply, add_zero, broadcastSecondarySinrSca_self]; exact hQ.2.2 q
    have hir : ⟪diagChannelVec (gPk 0) p21F w, p21VR⟫_ℂ = (1 / 2 : ℂ) := by
      rw [inner_diagChannelVec_eq, (p21_cascaded _).1, hinGP]
    have hirN : ⟪diagChannelVec (gPk 0) p21F w, -p21VR⟫_ℂ = -(1 / 2 : ℂ) := by
      rw [inner_neg_right, hir]
    have hirS : ⟪diagChannelVec (gPk 0) p21F w, -p21VR - p21VR⟫_ℂ = (-1 : ℂ) := by
      rw [inner_sub_right, hirN, hir]; norm_num
    have hbp : scaQuadBranchPlus ⟪hPk 0, w⟫_ℂ (diagChannelVec (gPk 0) p21F w) p21VR (-p21VR) =
        (5 / 4 : ℝ) := by
      rw [scaQuadBranchPlus_def, hinHP, hir, hirN, hirS]
      norm_num [Complex.normSq_eq_norm_sq]
    have hbm : scaQuadBranchMinus ⟪hPk 0, w⟫_ℂ (diagChannelVec (gPk 0) p21F w) p21VR (-p21VR) =
        (21 / 4 : ℝ) := by
      rw [scaQuadBranchMinus_def, hinHP, hir, hirN, hirS]
      norm_num [Complex.normSq_eq_norm_sq]
    have hFN : IsBroadcastP34Feasible 50 (1 / 100) (1 / 2) 1 hPk gPk hSq gSq p21F w
        (fun _ ↦ 1) (fun _ ↦ 1) p21VR p21VT (-p21VR) p21VT 0 := by
      rw [isBroadcastP34Feasible_iff]
      refine ⟨fun k ↦ ?_, fun q ↦ ⟨?_, ?_, ?_⟩, fun q ↦ ?_, hUMN⟩
      · obtain rfl : k = 0 := Subsingleton.elim k 0
        refine ⟨by rw [hbp]; norm_num, by rw [hbm]; norm_num, ?_⟩
        rw [Pi.zero_apply, add_zero, broadcastRateSca_def, hbp, hbm]
        linarith [hp21_log (1 + (5 / 4 : ℝ) / 1) (by norm_num),
          hp21_log (1 + (21 / 4 : ℝ) / 1) (by norm_num)]
      · rw [scaQuadBranchPlus_self]; positivity
      · rw [scaQuadBranchMinus_self]; positivity
      · rw [Pi.zero_apply, add_zero, broadcastRateSca_self_eq_secondary]; exact hQ.2.1 q
      · rw [Pi.zero_apply, add_zero, broadcastSecondarySinrSca_self]; exact hQ.2.2 q
    have hu := @hconv (p21VR, p21VT, 0) hF0 (-p21VR, p21VT, 0) hFN (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [Set.mem_ofPred_eq, isBroadcastP34Feasible_iff] at hu
    have hu0 := (isUnitModulusSum_iff _ _).mp hu.2.2.2 0
    have hvr0 : ((1 / 2 : ℝ) • p21VR + (1 / 2 : ℝ) • -p21VR) 0 = 0 := by simp
    have hvt0 : ‖((1 / 2 : ℝ) • p21VT + (1 / 2 : ℝ) • p21VT) 0‖ ^ 2 = 1 / 2 := by
      rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
      simp [p21VT, norm_sq_starRisCoeff]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hu0
    rw [hvr0, norm_zero, zero_pow two_ne_zero, zero_add, hvt0] at hu0; norm_num at hu0
section ImplicitTheorems
variable {K Q M N L : ℕ} {μ rMin γMin : ℝ}
  {hPk : Fin K → EuclideanSpace ℂ (Fin N)} {gPk : Fin K → EuclideanSpace ℂ (Fin M)}
  {hSq : Fin Q → EuclideanSpace ℂ (Fin N)} {gSq : Fin Q → EuclideanSpace ℂ (Fin M)}
  {F : Matrix (Fin M) (Fin N) ℂ} {σPkSq : Fin K → ℝ} {σSqSq : Fin Q → ℝ}
theorem broadcast_p21_relaxation_le {vR vT : EuclideanSpace ℂ (Fin M)}
    {w : EuclideanSpace ℂ (Fin N)} (hw : IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F
      σPkSq σSqSq vR vT w) :
    IsBroadcastSdpFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT (vecOuter w.ofLp) ∧
      (vecOuter w.ofLp).rank ≤ 1 ∧ ((vecOuter w.ofLp).trace).re = ‖w‖ ^ 2 :=
  ⟨(isBroadcastSdpFeasible_vecOuter_iff L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT w).mpr
    hw, rank_vecOuter_le_one w.ofLp, re_trace_vecOuter w⟩
/-- Any trace-minimal SDP solution of rank at most $1$ yields a power-minimal beamformer $w^*$. -/
theorem broadcast_p2_opt_of_p21_rank_le_one {vR vT : EuclideanSpace ℂ (Fin M)}
    {WStar : Matrix (Fin N) (Fin N) ℂ}
    (hFeas : IsBroadcastSdpFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT WStar)
    (hMin : ∀ W, IsBroadcastSdpFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT W →
      (WStar.trace).re ≤ (W.trace).re) (hRank : WStar.rank ≤ 1) :
    ∃ wStar : EuclideanSpace ℂ (Fin N), WStar = vecOuter wStar.ofLp ∧
      IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT wStar ∧
      ∀ w, IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT w →
        ‖wStar‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rcases exists_vec_of_posSemidef_rank_le_one hFeas.1 hRank with ⟨wStar, rfl⟩
  refine ⟨wStar, rfl, (isBroadcastSdpFeasible_vecOuter_iff L μ rMin γMin hPk gPk hSq gSq F σPkSq
    σSqSq vR vT wStar).mp hFeas, fun w hw ↦ ?_⟩
  simpa only [re_trace_vecOuter] using hMin (vecOuter w.ofLp)
    ((isBroadcastSdpFeasible_vecOuter_iff L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT
      w).mpr hw)
theorem isBroadcastQoSFeasible_of_p34_nonneg_residual (hμ : 0 ≤ μ) {w : EuclideanSpace ℂ (Fin N)}
    (hσP : ∀ k, 0 < σPkSq k) (hσS : ∀ q, 0 < σSqSq q) {vRefR vRefT vR vT : EuclideanSpace ℂ (Fin M)}
    {α : Fin (K + Q + Q) → ℝ} (hα : ∀ i, 0 ≤ α i) (hFeas : IsBroadcastP34RelaxedFeasible L μ rMin
      γMin hPk gPk hSq gSq F w σPkSq σSqSq vRefR vRefT vR vT α) :
    IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq vR vT w := by
  rw [isBroadcastQoSFeasible_iff]; rcases hFeas with ⟨hc1, hc2, hc3, _⟩
  refine ⟨fun k ↦ ?_, fun q ↦ ?_, fun q ↦ ?_⟩
  · rcases hc1 k with ⟨hP, hM, hR⟩; exact (by linarith [hα ⟨k.1, by omega⟩] : rMin ≤ _).trans
      (broadcastRateSca_le_broadcastPrimaryRate (hPk k) (gPk k) F w (hσP k) vRefR vR hP hM)
  · rcases hc2 q with ⟨hP, hM, hR⟩; exact (by linarith [hα ⟨K + q.1, by omega⟩] : rMin ≤ _).trans
      (broadcastRateSca_le_broadcastSecondaryDecodeRate
        (hSq q) (gSq q) F w (hσS q) vRefT vT hP hM)
  · have := hc3 q; exact (by linarith [hα ⟨K + Q + q.1, by omega⟩] : γMin ≤ _).trans
      (broadcastSecondarySinrSca_le_broadcastSecondarySinr L hμ (hSq q) (gSq q) F w (hσS q)
        vRefT vT)
theorem bcd_power_antitone {w : ℕ → EuclideanSpace ℂ (Fin N)} {vR vT : ℕ → EuclideanSpace ℂ (Fin M)}
    (hPassive : ∀ t, IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR t) (vT t) (w t))
    (hActiveMin : ∀ t w', IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR t) (vT t) w' → ‖w (t + 1)‖ ^ 2 ≤ ‖w'‖ ^ 2) : Antitone (fun t ↦ ‖w t‖ ^ 2) :=
  antitone_nat_of_succ_le fun t ↦ hActiveMin t (w t) (hPassive t)
/-- Monotone convergence of the BCD transmit power sequence to a nonnegative limit. -/
theorem bcd_power_tendsto {w : ℕ → EuclideanSpace ℂ (Fin N)} {vR vT : ℕ → EuclideanSpace ℂ (Fin M)}
    (hPassive : ∀ t, IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR t) (vT t) (w t))
    (hActiveMin : ∀ t w', IsBroadcastQoSFeasible L μ rMin γMin hPk gPk hSq gSq F σPkSq σSqSq
      (vR t) (vT t) w' → ‖w (t + 1)‖ ^ 2 ≤ ‖w'‖ ^ 2) : ∃ pLim : ℝ, 0 ≤ pLim ∧
      Filter.Tendsto (fun t ↦ ‖w t‖ ^ 2) Filter.atTop (nhds pLim) ∧ ∀ t, pLim ≤ ‖w t‖ ^ 2 := by
  have hBdd : BddBelow (Set.range fun t : ℕ ↦ ‖w t‖ ^ 2) := ⟨0, by rintro _ ⟨t, rfl⟩; positivity⟩
  exact ⟨⨅ t : ℕ, ‖w t‖ ^ 2, le_ciInf fun t ↦ sq_nonneg ‖w t‖,
    tendsto_atTop_ciInf (bcd_power_antitone hPassive hActiveMin) hBdd, fun t ↦ ciInf_le hBdd t⟩
end ImplicitTheorems
end Papers.arxiv_2304_10095
