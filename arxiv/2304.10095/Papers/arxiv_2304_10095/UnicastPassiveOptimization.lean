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
public import Papers.arxiv_2304_10095.BroadcastOptimization
public import Papers.arxiv_2304_10095.UnicastActiveBeamforming
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Passive STAR-RIS Optimization and BCD Convergence for Unicasting

Formalizes Section IV.B (`\textbf{P6}`, `\textbf{P6.1}`, `\textbf{P6.2}`, `\textbf{P6.3}`) of
`arXiv:2304.10095v1` under standard Lean axioms: variable-splitting equivalence for coupled
STAR-RIS phase shifts, passive-variable reformulations of unicasting rates and secondary SINR,
global concave SCA lower bounds, convexity of the relaxed `\textbf{P6.3}` subproblem, monotone
BCD transmit-power convergence, and joint non-vacuity on a non-degenerate $N=K=M=2, Q=1$ system.

## Source correspondence

* Section IV.B, `arxiv.tex` lines 623–688 (`arXiv:2304.10095v1`):
  `\textbf{P6}`, `\textbf{P6.1}`, `\textbf{P6.2}`, Eqs. (34)–(39)
  (–), `\textbf{P6.3}`, and BCD power
  convergence.

## Formalization Notes

* Lines 680–683 (`arXiv:2304.10095v1`): `P6.3` retains the non-convex equality `C12`
  (`IsUnitModulusSum`) while claiming convexity (and line 683 prints `P6.1` for `P6.3`);
  `IsUnicastP63RelaxedFeasible` replaces `C12` with `IsUnitModulusLe` to restore convexity.
-/

public section

namespace Papers.arxiv_2304_10095

open scoped InnerProductSpace ComplexOrder Matrix
open Complex Matrix

local notation:max "ES(" n ")" => EuclideanSpace ℂ (Fin n)
local notation:max "Mat(" m "," n ")" => Matrix (Fin m) (Fin n) ℂ

/-! ### Variable Splitting Equivalence for `P6` and `P6.1` -/

private theorem cos_sub_eq_zero_of_coeff_eq {βR βT θR θT βRT βTT θRT θTT : ℝ}
    (hβR : 0 < βR) (hβT : 0 < βT) (hβRT : 0 ≤ βRT) (hβTT : 0 ≤ βTT)
    (hEqR : starRisCoeff βRT θRT = starRisCoeff βR θR)
    (hEqT : starRisCoeff βTT θTT = starRisCoeff βT θT) (hCos : Real.cos (θRT - θTT) = 0) :
    Real.cos (θR - θT) = 0 := by
  have heq {β' β θ' θ : ℝ} (h0 : 0 ≤ β') (hp : 0 < β)
      (he : starRisCoeff β' θ' = starRisCoeff β θ) :
      Complex.exp ((θ' : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
    have h := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) he
    rw [norm_sq_starRisCoeff h0, norm_sq_starRisCoeff hp.le] at h; subst h
    rw [starRisCoeff_def, starRisCoeff_def] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne') he
  rw [cos_sub_eq_zero_iff_exp_eq] at hCos ⊢
  simpa [heq hβRT hβR hEqR, heq hβTT hβT hEqT] using hCos

private theorem exists_starRis_split_iff {M : ℕ} (vR vT : ES(M)) :
    (∃ βR βT θR θT βRT βTT θRT θTT : Fin M → ℝ,
        vR = starRisCoeffVec βR θR ∧ vT = starRisCoeffVec βT θT ∧
        IsAmplitudeBounded βR βT ∧ IsPhaseInPeriod θR θT ∧ IsEnergySplitting βR βT ∧
        IsAmplitudeBounded βRT βTT ∧ starRisCoeffVec βRT θRT = starRisCoeffVec βR θR ∧
        starRisCoeffVec βTT θTT = starRisCoeffVec βT θT ∧
        IsEnergySplitting βRT βTT ∧ IsPhaseCorrelated θRT θTT) ↔
      ∃ βR βT θR θT : Fin M → ℝ, vR = starRisCoeffVec βR θR ∧ vT = starRisCoeffVec βT θT ∧
        IsStarRisFeasible βR βT θR θT := by
  refine ⟨?_, ?_⟩
  · rintro ⟨βR, βT, θR, θT, βRT, βTT, θRT, θTT, rfl, rfl,
      hAmp, hPer, hES, hAmpT, hEqR, hEqT, _, hPC⟩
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
    refine ⟨βR, βT, θR', θT', hvR, hvT, (isStarRisFeasible_iff _ _ _ _).mpr
      ⟨hAmp, (isPhaseInPeriod_iff _ _).mpr fun m ↦ ?_, hES,
        (isPhaseCorrelated_iff _ _).mpr fun m ↦ ?_⟩⟩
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
          exact cos_sub_eq_zero_of_coeff_eq
            (lt_of_le_of_ne hAm.1 (Ne.symm hRz)) (lt_of_le_of_ne hAm.2.2.1 (Ne.symm hTz))
            hATm.1 hATm.2.2.1 (by simpa using congr_arg (· m) hEqR)
            (by simpa using congr_arg (· m) hEqT) ((isPhaseCorrelated_iff _ _).mp hPC m)
  · rintro ⟨βR, βT, θR, θT, rfl, rfl, hSR⟩
    rcases (isStarRisFeasible_iff _ _ _ _).mp hSR with ⟨hAmp, hPer, hES, hPC⟩
    exact ⟨βR, βT, θR, θT, βR, βT, θR, θT, rfl, rfl, hAmp, hPer, hES, hAmp, rfl, rfl, hES, hPC⟩

section UnicastP61
variable {K Q M N : ℕ} (L : ℕ) (μ : Fin K → ℝ) (hPk : Fin K → ES(N))
  (gPk : Fin K → ES(M)) (hSq : Fin Q → ES(N)) (gSq : Fin Q → ES(M)) (F : Mat(M,N))
  (σPkSq : Fin K → ℝ) (σSqSq : Fin Q → ℝ) (rMin γMin : ℝ)

/-- Feasibility of passive parameters and split consensus variables for `P6.1` in unicasting. -/
def IsUnicastP61Feasible (w : Fin K → ES(N))
    (βR βT θR θT βRT βTT θRT θTT : Fin M → ℝ) : Prop :=
  IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) w ∧
    IsAmplitudeBounded βR βT ∧ IsPhaseInPeriod θR θT ∧ IsEnergySplitting βR βT ∧
    IsAmplitudeBounded βRT βTT ∧ starRisCoeffVec βRT θRT = starRisCoeffVec βR θR ∧
    starRisCoeffVec βTT θTT = starRisCoeffVec βT θT ∧
    IsEnergySplitting βRT βTT ∧ IsPhaseCorrelated θRT θTT
/-- Characterization of `IsUnicastP61Feasible` by QoS and split STAR-RIS constraints. -/
@[simp, grind =] theorem isUnicastP61Feasible_iff (w : Fin K → ES(N))
    (βR βT θR θT βRT βTT θRT θTT : Fin M → ℝ) :
    IsUnicastP61Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin w
        βR βT θR θT βRT βTT θRT θTT ↔
      IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
          (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) w ∧
        IsAmplitudeBounded βR βT ∧ IsPhaseInPeriod θR θT ∧ IsEnergySplitting βR βT ∧
        IsAmplitudeBounded βRT βTT ∧ starRisCoeffVec βRT θRT = starRisCoeffVec βR θR ∧
        starRisCoeffVec βTT θTT = starRisCoeffVec βT θT ∧
        IsEnergySplitting βRT βTT ∧ IsPhaseCorrelated θRT θTT := Iff.rfl

/-- Equivalence of passive STAR-RIS vectors $(v_r, v_t)$ between `P6.1` and `P6`. -/
theorem exists_tilde_p61_iff_p6 (w : Fin K → ES(N)) (vR vT : ES(M)) :
    (∃ βR βT θR θT βRT βTT θRT θTT : Fin M → ℝ, vR = starRisCoeffVec βR θR ∧
        vT = starRisCoeffVec βT θT ∧ IsUnicastP61Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq
          rMin γMin w βR βT θR θT βRT βTT θRT θTT) ↔
      ∃ βR βT θR θT : Fin M → ℝ, vR = starRisCoeffVec βR θR ∧ vT = starRisCoeffVec βT θT ∧
        IsUnicastFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin βR βT θR θT w := by
  have hsplit := exists_starRis_split_iff vR vT
  constructor
  · rintro ⟨βR, βT, θR, θT, βRT, βTT, θRT, θTT, hR, hT, hP61⟩
    rw [isUnicastP61Feasible_iff] at hP61
    have hQoS : IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT w := by
      simpa only [← hR, ← hT] using hP61.1
    rcases hsplit.mp ⟨βR, βT, θR, θT, βRT, βTT, θRT, θTT, hR, hT, hP61.2⟩ with
      ⟨βR', βT', θR', θT', hR', hT', hSR⟩
    exact ⟨βR', βT', θR', θT', hR', hT',
      (isUnicastFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨by rwa [← hR', ← hT'], hSR⟩⟩
  · rintro ⟨βR, βT, θR, θT, hR, hT, hP6⟩
    rw [isUnicastFeasible_iff] at hP6
    have hQoS : IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT w := by
      simpa only [← hR, ← hT] using hP6.1
    rcases hsplit.mpr ⟨βR, βT, θR, θT, hR, hT, hP6.2⟩ with
      ⟨βR', βT', θR', θT', βRT, βTT, θRT, θTT, hR', hT', hRest⟩
    exact ⟨βR', βT', θR', θT', βRT, βTT, θRT, θTT, hR', hT',
      (isUnicastP61Feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨by rwa [← hR', ← hT'], hRest⟩⟩
end UnicastP61

/-! ### Section IV.B Auxiliary Symbols and Equations (34)–(36) -/

section AuxSymbols
variable {K M N : ℕ}

/-- Direct channel scalar $\hat{d}_{k,i} = \langle h_{p,k}, w_i\rangle_{\mathbb{C}}$. -/
noncomputable def unicastHatD (hPk wi : ES(N)) : ℂ := ⟪hPk, wi⟫_ℂ
/-- Definitional identity for `unicastHatD`. -/
theorem unicastHatD_def (hPk wi : ES(N)) : unicastHatD hPk wi = ⟪hPk, wi⟫_ℂ := by rfl

/-- Cascaded passive channel vector $\hat{r}_{k,i} = \mathrm{diag}(F w_i)^H g_{p,k}$. -/
noncomputable def unicastHatRVec (gPk : ES(M)) (F : Mat(M,N)) (wi : ES(N)) : ES(M) :=
  diagChannelVec gPk F wi
/-- Definitional identity for `unicastHatRVec`. -/
theorem unicastHatRVec_def (gPk : ES(M)) (F : Mat(M,N)) (wi : ES(N)) :
    unicastHatRVec gPk F wi = diagChannelVec gPk F wi := by rfl

/-- Secondary direct channel scalar $\tilde{d}_{q,k} = \langle h_{s,q}, w_k\rangle_{\mathbb{C}}$.
-/
noncomputable def unicastTildeD (hSq wk : ES(N)) : ℂ := ⟪hSq, wk⟫_ℂ
/-- Definitional identity for `unicastTildeD`. -/
theorem unicastTildeD_def (hSq wk : ES(N)) : unicastTildeD hSq wk = ⟪hSq, wk⟫_ℂ := by rfl

/-- Secondary cascaded passive channel vector $\tilde{r}_{q,k} = \mathrm{diag}(F w_k)^H g_{s,q}$. -/
noncomputable def unicastTildeRVec (gSq : ES(M)) (F : Mat(M,N)) (wk : ES(N)) : ES(M) :=
  diagChannelVec gSq F wk
/-- Definitional identity for `unicastTildeRVec`. -/
theorem unicastTildeRVec_def (gSq : ES(M)) (F : Mat(M,N)) (wk : ES(N)) :
    unicastTildeRVec gSq F wk = diagChannelVec gSq F wk := by rfl

/-- Direct inter-user interference power $\hat{c}_k = \mathrm{Tr}(D_k W)$ at primary user $k$. -/
noncomputable def unicastHatC (hPk : ES(N)) (w : Fin K → ES(N)) (k : Fin K) : ℝ :=
  ((unicastD hPk k * unicastLift w).trace).re
/-- Definitional identity for `unicastHatC`. -/
theorem unicastHatC_def (hPk : ES(N)) (w : Fin K → ES(N)) (k : Fin K) :
    unicastHatC hPk w k = ((unicastD hPk k * unicastLift w).trace).re := by rfl
/-- Closed-form sum expansion of $\hat{c}_k$ over interfering beamformers $i \ne k$. -/
@[simp, grind =] theorem unicastHatC_eq (hPk : ES(N)) (w : Fin K → ES(N)) (k : Fin K) :
    unicastHatC hPk w k = ∑ i ∈ Finset.univ.erase k, ‖⟪hPk, w i⟫_ℂ‖ ^ 2 := by
  rw [unicastHatC_def, unicastD_def, dpVec_def, erase_blockDiagonal_vecOuter, unicastLift_def,
    trace_blockDiagonal_mul_eq_sum_blockDiag, Complex.re_sum,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  simp only [Matrix.blockDiag_blockDiagonal, ↓reduceIte, zero_mul, Matrix.trace_zero,
    Complex.zero_re, add_zero]
  exact Finset.sum_congr rfl fun i hi ↦ by
    simp [Finset.ne_of_mem_erase hi, re_trace_vecOuter_mul_vecOuter]
/-- Nonnegativity of $\hat{c}_k$. -/
theorem unicastHatC_nonneg (hPk : ES(N)) (w : Fin K → ES(N)) (k : Fin K) :
    0 ≤ unicastHatC hPk w k := by
  rw [unicastHatC_eq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- SIC-weighted secondary direct interference
$\tilde{c}_{q,k} = \mathrm{Tr}(\overline{D}_{q,k} W)$. -/
noncomputable def unicastTildeC (μ : Fin K → ℝ) (hSq : ES(N)) (w : Fin K → ES(N))
    (k : Fin K) : ℝ := ((unicastDBar μ hSq k * unicastLift w).trace).re
/-- Definitional identity for `unicastTildeC`. -/
theorem unicastTildeC_def (μ : Fin K → ℝ) (hSq : ES(N)) (w : Fin K → ES(N)) (k : Fin K) :
    unicastTildeC μ hSq w k = ((unicastDBar μ hSq k * unicastLift w).trace).re := by rfl
/-- Closed-form sum expansion of $\tilde{c}_{q,k}$ over interfering streams $i \ne k$. -/
@[simp, grind =] theorem unicastTildeC_eq (μ : Fin K → ℝ) (hSq : ES(N)) (w : Fin K → ES(N))
    (k : Fin K) :
    unicastTildeC μ hSq w k =
      ∑ i ∈ Finset.univ.erase k, sicOrderWeight μ k i * ‖⟪hSq, w i⟫_ℂ‖ ^ 2 := by
  rw [unicastTildeC_def, unicastDBar_def, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, dqBarVec_def,
    re_trace_vecOuter_blockEmbedVec_mul, blockDiag_unicastLift, re_trace_vecOuter_mul_vecOuter]
/-- Nonnegativity of $\tilde{c}_{q,k}$ when all SIC residual factors are nonnegative. -/
theorem unicastTildeC_nonneg {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N))
    (w : Fin K → ES(N)) (k : Fin K) : 0 ≤ unicastTildeC μ hSq w k := by
  rw [unicastTildeC_eq]; refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (sq_nonneg _)
  rw [sicOrderWeight_def]; split_ifs <;> [exact hμ i; norm_num]

private theorem isHermitian_sum_vecOuter (s : Finset (Fin K)) (u : Fin K → ES(M)) :
    (∑ i ∈ s, vecOuter (u i).ofLp).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (isHermitian_vecOuter (u i).ofLp).add ih

private theorem posSemidef_sum_vecOuter (s : Finset (Fin K)) (u : Fin K → ES(M)) :
    (∑ i ∈ s, vecOuter (u i).ofLp).PosSemidef :=
  Matrix.posSemidef_sum s fun i _ ↦ posSemidef_vecOuter (u i).ofLp

private theorem re_dotProduct_sum_vecOuter_diagChannel (s : Finset (Fin K)) (g : ES(M))
    (F : Mat(M,N)) (w : Fin K → ES(N)) (v : ES(M)) :
    (star v.ofLp ⬝ᵥ ((∑ i ∈ s, vecOuter (diagChannelVec g F (w i)).ofLp) *ᵥ v.ofLp)).re =
      ∑ i ∈ s, ‖⟪cascadedVec g F v, w i⟫_ℂ‖ ^ 2 := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htr : star v.ofLp ⬝ᵥ (vecOuter (diagChannelVec g F (w i)).ofLp *ᵥ v.ofLp) =
      (vecOuter (diagChannelVec g F (w i)).ofLp * vecOuter v.ofLp).trace := by
    rw [vecOuter_def v.ofLp, trace_mul_vecMulVec]
  rw [htr, re_trace_vecOuter_mul_vecOuter, inner_diagChannelVec_eq]

/-- Primary reflected inter-user interference covariance matrix $\hat{R}_k$. -/
noncomputable def unicastHatRMat (gPk : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N))
    (k : Fin K) : Mat(M,M) :=
  ∑ i ∈ Finset.univ.erase k, vecOuter (unicastHatRVec gPk F (w i)).ofLp
/-- Definitional identity for `unicastHatRMat`. -/
theorem unicastHatRMat_def (gPk : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) (k : Fin K) :
    unicastHatRMat gPk F w k =
      ∑ i ∈ Finset.univ.erase k, vecOuter (unicastHatRVec gPk F (w i)).ofLp := by rfl
/-- $\hat{R}_k$ is Hermitian. -/
theorem isHermitian_unicastHatRMat (gPk : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N))
    (k : Fin K) : (unicastHatRMat gPk F w k).IsHermitian := isHermitian_sum_vecOuter _ _
/-- $\hat{R}_k$ is positive semidefinite. -/
theorem posSemidef_unicastHatRMat (gPk : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N))
    (k : Fin K) : (unicastHatRMat gPk F w k).PosSemidef := posSemidef_sum_vecOuter _ _
/-- Quadratic form identity for $v^H \hat{R}_k v$. -/
@[simp, grind =] theorem re_dotProduct_unicastHatRMat (gPk : ES(M)) (F : Mat(M,N))
    (w : Fin K → ES(N)) (k : Fin K) (v : ES(M)) :
    (star v.ofLp ⬝ᵥ (unicastHatRMat gPk F w k *ᵥ v.ofLp)).re =
      ∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gPk F v, w i⟫_ℂ‖ ^ 2 := by
  rw [unicastHatRMat_def]; simp only [unicastHatRVec_def]
  exact re_dotProduct_sum_vecOuter_diagChannel _ gPk F w v

/-- Secondary transmitted inter-user interference covariance matrix $\tilde{R}_{q,k}$. -/
noncomputable def unicastTildeRMat (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N))
    (k : Fin K) : Mat(M,M) :=
  ∑ i ∈ Finset.univ.erase k, vecOuter (unicastTildeRVec gSq F (w i)).ofLp
/-- Definitional identity for `unicastTildeRMat`. -/
theorem unicastTildeRMat_def (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) (k : Fin K) :
    unicastTildeRMat gSq F w k =
      ∑ i ∈ Finset.univ.erase k, vecOuter (unicastTildeRVec gSq F (w i)).ofLp := by rfl
/-- $\tilde{R}_{q,k}$ is Hermitian. -/
theorem isHermitian_unicastTildeRMat (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N))
    (k : Fin K) : (unicastTildeRMat gSq F w k).IsHermitian := isHermitian_sum_vecOuter _ _
/-- $\tilde{R}_{q,k}$ is positive semidefinite. -/
theorem posSemidef_unicastTildeRMat (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N))
    (k : Fin K) : (unicastTildeRMat gSq F w k).PosSemidef := posSemidef_sum_vecOuter _ _
/-- Quadratic form identity for $v^H \tilde{R}_{q,k} v$. -/
@[simp, grind =] theorem re_dotProduct_unicastTildeRMat (gSq : ES(M)) (F : Mat(M,N))
    (w : Fin K → ES(N)) (k : Fin K) (v : ES(M)) :
    (star v.ofLp ⬝ᵥ (unicastTildeRMat gSq F w k *ᵥ v.ofLp)).re =
      ∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gSq F v, w i⟫_ℂ‖ ^ 2 := by
  rw [unicastTildeRMat_def]; simp only [unicastTildeRVec_def]
  exact re_dotProduct_sum_vecOuter_diagChannel _ gSq F w v

/-- Aggregate secondary transmitted channel covariance matrix $\tilde{R}_q$. -/
noncomputable def unicastTildeRAllMat (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) :
    Mat(M,M) := ∑ i : Fin K, vecOuter (unicastTildeRVec gSq F (w i)).ofLp
/-- Definitional identity for `unicastTildeRAllMat`. -/
theorem unicastTildeRAllMat_def (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) :
    unicastTildeRAllMat gSq F w = ∑ i : Fin K, vecOuter (unicastTildeRVec gSq F (w i)).ofLp := by
  rfl
/-- $\tilde{R}_q$ is Hermitian. -/
theorem isHermitian_unicastTildeRAllMat (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) :
    (unicastTildeRAllMat gSq F w).IsHermitian := isHermitian_sum_vecOuter _ _
/-- $\tilde{R}_q$ is positive semidefinite. -/
theorem posSemidef_unicastTildeRAllMat (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) :
    (unicastTildeRAllMat gSq F w).PosSemidef := posSemidef_sum_vecOuter _ _
/-- Quadratic form identity for $v^H \tilde{R}_q v$. -/
@[simp, grind =] theorem re_dotProduct_unicastTildeRAllMat (gSq : ES(M)) (F : Mat(M,N))
    (w : Fin K → ES(N)) (v : ES(M)) :
    (star v.ofLp ⬝ᵥ (unicastTildeRAllMat gSq F w *ᵥ v.ofLp)).re =
      ∑ i : Fin K, ‖⟪cascadedVec gSq F v, w i⟫_ℂ‖ ^ 2 := by
  rw [unicastTildeRAllMat_def]; simp only [unicastTildeRVec_def]
  exact re_dotProduct_sum_vecOuter_diagChannel _ gSq F w v

/-- Aggregate imperfect-SIC residual interference $\tilde{\chi}_q = \mathrm{Tr}(\overline{H}_q W)$.
-/
noncomputable def unicastTildeChi (μ : Fin K → ℝ) (hSq : ES(N)) (w : Fin K → ES(N)) : ℝ :=
  ((unicastHBarAll μ hSq * unicastLift w).trace).re
/-- Definitional identity for `unicastTildeChi`. -/
theorem unicastTildeChi_def (μ : Fin K → ℝ) (hSq : ES(N)) (w : Fin K → ES(N)) :
    unicastTildeChi μ hSq w = ((unicastHBarAll μ hSq * unicastLift w).trace).re := by rfl
/-- Closed-form sum expansion of $\tilde{\chi}_q$. -/
@[simp, grind =] theorem unicastTildeChi_eq (μ : Fin K → ℝ) (hSq : ES(N)) (w : Fin K → ES(N)) :
    unicastTildeChi μ hSq w = ∑ i : Fin K, μ i * ‖⟪hSq, w i⟫_ℂ‖ ^ 2 := by
  rw [unicastTildeChi_def, unicastHBarAll_def, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, dqBarVec_def,
    re_trace_vecOuter_blockEmbedVec_mul, blockDiag_unicastLift, re_trace_vecOuter_mul_vecOuter]
/-- Nonnegativity of $\tilde{\chi}_q$ when all SIC residual factors are nonnegative. -/
theorem unicastTildeChi_nonneg {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N))
    (w : Fin K → ES(N)) : 0 ≤ unicastTildeChi μ hSq w := by
  rw [unicastTildeChi_eq]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (sq_nonneg _)

/-- Positive-branch primary desired signal $\hat{a}_{1,k}$. -/
noncomputable def unicastA1Hat (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (wk : ES(N)) : ℂ := unicastHatD hPk wk + ⟪unicastHatRVec gPk F wk, vR⟫_ℂ
/-- Definitional identity for `unicastA1Hat`. -/
theorem unicastA1Hat_def (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M)) (wk : ES(N)) :
    unicastA1Hat hPk gPk F vR wk = unicastHatD hPk wk + ⟪unicastHatRVec gPk F wk, vR⟫_ℂ := by rfl

/-- Negative-branch primary desired signal $\hat{a}_{2,k}$. -/
noncomputable def unicastA2Hat (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (wk : ES(N)) : ℂ := unicastHatD hPk wk - ⟪unicastHatRVec gPk F wk, vR⟫_ℂ
/-- Definitional identity for `unicastA2Hat`. -/
theorem unicastA2Hat_def (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M)) (wk : ES(N)) :
    unicastA2Hat hPk gPk F vR wk = unicastHatD hPk wk - ⟪unicastHatRVec gPk F wk, vR⟫_ℂ := by rfl

/-- Primary interference-plus-noise power $\hat{b}_k$. -/
noncomputable def unicastBHat (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (w : Fin K → ES(N)) (σSq : ℝ) (k : Fin K) : ℝ :=
  unicastHatC hPk w k + (star vR.ofLp ⬝ᵥ (unicastHatRMat gPk F w k *ᵥ vR.ofLp)).re + σSq
/-- Definitional identity for `unicastBHat`. -/
theorem unicastBHat_def (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (w : Fin K → ES(N)) (σSq : ℝ) (k : Fin K) :
    unicastBHat hPk gPk F vR w σSq k =
      unicastHatC hPk w k + (star vR.ofLp ⬝ᵥ (unicastHatRMat gPk F w k *ᵥ vR.ofLp)).re + σSq := by
  rfl
/-- Strict positivity of $\hat{b}_k$ when noise variance is positive. -/
theorem unicastBHat_pos (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    0 < unicastBHat hPk gPk F vR w σSq k := by
  rw [unicastBHat_def, re_dotProduct_unicastHatRMat]
  have hc := unicastHatC_nonneg hPk w k
  have hr : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gPk F vR, w i⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Positive-branch secondary primary-decoding signal $\tilde{a}_{1,q,k}$. -/
noncomputable def unicastA1Tilde (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M))
    (wk : ES(N)) : ℂ := unicastTildeD hSq wk + ⟪unicastTildeRVec gSq F wk, vT⟫_ℂ
/-- Definitional identity for `unicastA1Tilde`. -/
theorem unicastA1Tilde_def (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M))
    (wk : ES(N)) :
    unicastA1Tilde hSq gSq F vT wk = unicastTildeD hSq wk + ⟪unicastTildeRVec gSq F wk, vT⟫_ℂ := by
  rfl

/-- Negative-branch secondary primary-decoding signal $\tilde{a}_{2,q,k}$. -/
noncomputable def unicastA2Tilde (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M))
    (wk : ES(N)) : ℂ := unicastTildeD hSq wk - ⟪unicastTildeRVec gSq F wk, vT⟫_ℂ
/-- Definitional identity for `unicastA2Tilde`. -/
theorem unicastA2Tilde_def (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N)) (vT : ES(M))
    (wk : ES(N)) :
    unicastA2Tilde hSq gSq F vT wk = unicastTildeD hSq wk - ⟪unicastTildeRVec gSq F wk, vT⟫_ℂ := by
  rfl

/-- Secondary decoding interference-plus-noise power $\tilde{b}_{q,k}$. -/
noncomputable def unicastBTilde (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N))
    (vT : ES(M)) (w : Fin K → ES(N)) (σSq : ℝ) (k : Fin K) : ℝ :=
  unicastTildeC μ hSq w k + (star vT.ofLp ⬝ᵥ (unicastTildeRMat gSq F w k *ᵥ vT.ofLp)).re + σSq
/-- Definitional identity for `unicastBTilde`. -/
theorem unicastBTilde_def (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N))
    (vT : ES(M)) (w : Fin K → ES(N)) (σSq : ℝ) (k : Fin K) :
    unicastBTilde μ hSq gSq F vT w σSq k =
      unicastTildeC μ hSq w k +
        (star vT.ofLp ⬝ᵥ (unicastTildeRMat gSq F w k *ᵥ vT.ofLp)).re + σSq := by rfl
/-- Strict positivity of $\tilde{b}_{q,k}$ under nonnegative SIC weights and positive noise. -/
theorem unicastBTilde_pos {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) :
    0 < unicastBTilde μ hSq gSq F vT w σSq k := by
  rw [unicastBTilde_def, re_dotProduct_unicastTildeRMat]
  have hc := unicastTildeC_nonneg hμ hSq w k
  have hr : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖⟪cascadedVec gSq F vT, w i⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Passive-variable reformulation of the primary unicasting rate $R_{u,k}^{(p)}$. -/
theorem unicastPrimaryRate_eq_hat (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (vR : ES(M))
    (w : Fin K → ES(N)) (σSq : ℝ) (k : Fin K) :
    unicastPrimaryRate hPk gPk F vR w σSq k =
      (1 / 2 : ℝ) * Real.logb 2 (1 + ‖unicastA1Hat hPk gPk F vR (w k)‖ ^ 2 /
          unicastBHat hPk gPk F vR w σSq k) +
        (1 / 2 : ℝ) * Real.logb 2 (1 + ‖unicastA2Hat hPk gPk F vR (w k)‖ ^ 2 /
          unicastBHat hPk gPk F vR w σSq k) := by
  rw [unicastPrimaryRate_eq, unicastA1Hat_def, unicastA2Hat_def, unicastBHat_def,
    unicastHatD_def, unicastHatRVec_def, unicastHatC_eq, re_dotProduct_unicastHatRMat,
    inner_diagChannelVec_eq]

/-- Passive-variable reformulation of the secondary decoding rate $R_{q,k}^{(s)}$. -/
theorem unicastSecondaryDecodeRate_eq_tilde (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (w : Fin K → ES(N)) (σSq : ℝ) (k : Fin K) :
    unicastSecondaryDecodeRate μ hSq gSq F vT w σSq k =
      (1 / 2 : ℝ) * Real.logb 2 (1 + ‖unicastA1Tilde hSq gSq F vT (w k)‖ ^ 2 /
          unicastBTilde μ hSq gSq F vT w σSq k) +
        (1 / 2 : ℝ) * Real.logb 2 (1 + ‖unicastA2Tilde hSq gSq F vT (w k)‖ ^ 2 /
          unicastBTilde μ hSq gSq F vT w σSq k) := by
  rw [unicastSecondaryDecodeRate_eq, unicastA1Tilde_def, unicastA2Tilde_def, unicastBTilde_def,
    unicastTildeD_def, unicastTildeRVec_def, unicastTildeC_eq, re_dotProduct_unicastTildeRMat,
    inner_diagChannelVec_eq]
  simp only [Finset.sum_add_distrib]

/-- Passive-variable reformulation of the secondary SINR $\gamma_{u,q}$. -/
theorem unicastSecondarySinr_eq_tilde (L : ℕ) (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (vT : ES(M)) (w : Fin K → ES(N)) (σSq : ℝ) :
    unicastSecondarySinr L μ hSq gSq F vT w σSq =
      (L : ℝ) * (star vT.ofLp ⬝ᵥ (unicastTildeRAllMat gSq F w *ᵥ vT.ofLp)).re /
        (unicastTildeChi μ hSq w + σSq) := by
  rw [unicastSecondarySinr_def, unicastTildeChi_eq, re_dotProduct_unicastTildeRAllMat]
end AuxSymbols

/-! ### SCA Minorization Inequality, Lower Bounds, and Global Concavity -/

/-- Core scalar minorization inequality for $\ln(1 + \lvert a\rvert^2 / b)$ around $(a_0, b_0)$. -/
theorem log_one_add_norm_sq_div_ge_sca (a a0 : ℂ) {b b0 : ℝ} (hb : 0 < b) (hb0 : 0 < b0) :
    Real.log (1 + ‖a0‖ ^ 2 / b0) - ‖a0‖ ^ 2 / b0 + 2 * (star a0 * a).re / b0 -
        ‖a0‖ ^ 2 * (b + ‖a‖ ^ 2) / (b0 * (b0 + ‖a0‖ ^ 2)) ≤
      Real.log (1 + ‖a‖ ^ 2 / b) := by
  let t : ℝ := b + ‖a‖ ^ 2; let t0 : ℝ := b0 + ‖a0‖ ^ 2
  have ht : 0 < t := by positivity
  have ht0 : 0 < t0 := by positivity
  have hlog : Real.log (b * t0 / (t * b0)) ≤ b * t0 / (t * b0) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (mul_pos hb ht0) (mul_pos ht hb0))
  have hlog_eq : Real.log (b * t0 / (t * b0)) =
      Real.log (1 + ‖a0‖ ^ 2 / b0) - Real.log (1 + ‖a‖ ^ 2 / b) := by
    rw [show 1 + ‖a0‖ ^ 2 / b0 = t0 / b0 by dsimp [t0]; field_simp,
      show 1 + ‖a‖ ^ 2 / b = t / b by dsimp [t]; field_simp,
      Real.log_div ht0.ne' hb0.ne', Real.log_div ht.ne' hb.ne',
      Real.log_div (mul_pos hb ht0).ne' (mul_pos ht hb0).ne',
      Real.log_mul hb.ne' ht0.ne', Real.log_mul ht.ne' hb0.ne']
    ring
  let x : ℝ := Real.sqrt (t0 / t); let y : ℝ := Real.sqrt (t / t0)
  have hxy : x * y = 1 := by
    rw [← Real.sqrt_mul (div_nonneg ht0.le ht.le),
      show (t0 / t) * (t / t0) = 1 by field_simp, Real.sqrt_one]
  have hsq : 0 ≤ (t0 / t) * ‖a‖ ^ 2 - 2 * (star a0 * a).re + (t / t0) * ‖a0‖ ^ 2 := by
    have hnn : 0 ≤ ‖(x : ℂ) * a - (y : ℂ) * a0‖ ^ 2 := sq_nonneg _
    have hnorm : ‖(x : ℂ) * a - (y : ℂ) * a0‖ ^ 2 =
        x ^ 2 * ‖a‖ ^ 2 - 2 * (x * y) * (star a0 * a).re + y ^ 2 * ‖a0‖ ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hnorm, hxy, Real.sq_sqrt (div_nonneg ht0.le ht.le),
      Real.sq_sqrt (div_nonneg ht.le ht0.le)] at hnn
    simpa [mul_one] using hnn
  have hdiv : 0 ≤ ((t0 / t) * ‖a‖ ^ 2 - 2 * (star a0 * a).re + (t / t0) * ‖a0‖ ^ 2) / b0 :=
    div_nonneg hsq hb0.le
  have hid : (b * t0 / (t * b0) - 1) +
      (2 * (star a0 * a).re / b0 - ‖a0‖ ^ 2 / b0 - ‖a0‖ ^ 2 * t / (b0 * t0)) =
      -(((t0 / t) * ‖a‖ ^ 2 - 2 * (star a0 * a).re + (t / t0) * ‖a0‖ ^ 2) / b0) := by
    field_simp; dsimp only [t, t0]; ring
  dsimp only [t, t0] at hlog hlog_eq hdiv hid ⊢; linarith

/-- Single-branch quadratic-over-linear SCA surrogate scaled by $1 / (2 \ln 2)$. -/
noncomputable def unicastQuadFracSca (a0 a : ℂ) (b0 b : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) *
    (Real.log (1 + ‖a0‖ ^ 2 / b0) - ‖a0‖ ^ 2 / b0 + 2 * (star a0 * a).re / b0 -
      ‖a0‖ ^ 2 * (b + ‖a‖ ^ 2) / (b0 * (b0 + ‖a0‖ ^ 2)))
/-- Definitional identity for `unicastQuadFracSca`. -/
theorem unicastQuadFracSca_def (a0 a : ℂ) (b0 b : ℝ) :
    unicastQuadFracSca a0 a b0 b = (1 / (2 * Real.log 2)) *
      (Real.log (1 + ‖a0‖ ^ 2 / b0) - ‖a0‖ ^ 2 / b0 + 2 * (star a0 * a).re / b0 -
        ‖a0‖ ^ 2 * (b + ‖a‖ ^ 2) / (b0 * (b0 + ‖a0‖ ^ 2))) := by rfl

/-- Tangency of `unicastQuadFracSca` at $(a_0, b_0)$ for $b_0 > 0$. -/
theorem unicastQuadFracSca_self (a0 : ℂ) {b0 : ℝ} (hb0 : 0 < b0) :
    unicastQuadFracSca a0 a0 b0 b0 = (1 / 2 : ℝ) * Real.logb 2 (1 + ‖a0‖ ^ 2 / b0) := by
  rw [unicastQuadFracSca_def, Real.logb]
  have hre : (star a0 * a0).re = ‖a0‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hden : b0 + ‖a0‖ ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hb0 (sq_nonneg _)).ne'
  rw [hre]; field_simp; ring

/-- Lower-bound property of `unicastQuadFracSca` when $b > 0$ and $b_0 > 0$. -/
theorem unicastQuadFracSca_le (a a0 : ℂ) {b b0 : ℝ} (hb : 0 < b) (hb0 : 0 < b0) :
    unicastQuadFracSca a0 a b0 b ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + ‖a‖ ^ 2 / b) := by
  rw [unicastQuadFracSca_def, Real.logb,
    show (1 / 2 : ℝ) * (Real.log (1 + ‖a‖ ^ 2 / b) / Real.log 2) =
      (1 / (2 * Real.log 2)) * Real.log (1 + ‖a‖ ^ 2 / b) by ring]
  exact mul_le_mul_of_nonneg_left (log_one_add_norm_sq_div_ge_sca a a0 hb hb0)
    (by positivity)

private noncomputable def affineComplexOfInner {M : ℕ} (d : ℂ) (s : ℝ) (r : ES(M)) :
    ES(M) →ᵃ[ℝ] ℂ :=
  AffineMap.mk' (fun v ↦ d + (s : ℂ) * ⟪r, v⟫_ℂ)
    { toFun := fun v ↦ (s : ℂ) * ⟪r, v⟫_ℂ
      map_add' := fun x y ↦ by rw [inner_add_right, mul_add]
      map_smul' := fun t x ↦ by
        change (s : ℂ) * ⟪r, (t : ℂ) • x⟫_ℂ = t • ((s : ℂ) * ⟪r, x⟫_ℂ)
        rw [inner_smul_right, Complex.real_smul]; ring }
    0 fun v ↦ by simp [add_comm]

private theorem concaveOn_unicastQuadFracSca {M : ℕ} (a0 : ℂ) {b0 : ℝ} (hb0 : 0 < b0)
    (affA : ES(M) →ᵃ[ℝ] ℂ) {b : ES(M) → ℝ} (hb : ConvexOn ℝ Set.univ b) :
    ConcaveOn ℝ Set.univ (fun v ↦ unicastQuadFracSca a0 (affA v) b0 (b v)) := by
  let c0 : ℝ := Real.log (1 + ‖a0‖ ^ 2 / b0) - ‖a0‖ ^ 2 / b0
  let k : ℝ := ‖a0‖ ^ 2 / (b0 * (b0 + ‖a0‖ ^ 2))
  let affLin : ES(M) →ᵃ[ℝ] ℝ := AffineMap.mk'
    (fun v ↦ c0 + (2 / b0) * (star a0 * affA v).re)
    { toFun := fun v ↦ (2 / b0) * (star a0 * affA.linear v).re
      map_add' := fun x y ↦ by simp only [map_add, mul_add, Complex.add_re]
      map_smul' := fun t x ↦ by
        simp only [LinearMap.map_smul, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
        rw [show star a0 * ((t : ℂ) * affA.linear x) =
            (t : ℂ) * (star a0 * affA.linear x) by ring, Complex.re_ofReal_mul]
        ring }
    0 fun v ↦ by
      have h0 : affA v = affA.linear v + affA 0 := by
        simpa only [vadd_eq_add, add_zero] using affA.map_vadd 0 v
      simp only [LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub, sub_zero, vadd_eq_add]
      rw [h0, mul_add, Complex.add_re]; ring
  have hAffConc : ConcaveOn ℝ Set.univ (fun v ↦ affLin v) :=
    (concaveOn_id convex_univ).comp_affineMap affLin
  have hNormSq : ConvexOn ℝ Set.univ (fun v : ES(M) ↦ ‖affA v‖ ^ 2) :=
    ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).comp_affineMap affA
  have hNeg : ConcaveOn ℝ Set.univ (fun v ↦ -(k * (b v + ‖affA v‖ ^ 2))) :=
    ((hb.add hNormSq).smul (by positivity : 0 ≤ k)).neg
  have hsum := (hAffConc.add hNeg).smul (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.log 2))
  convert hsum using 1
  funext v
  simp only [Pi.add_apply, smul_eq_mul, unicastQuadFracSca_def, affLin, c0, k, AffineMap.coe_mk']
  ring

private theorem concaveOn_twoBranchQuadSca {K M N : ℕ} (s : Finset (Fin K)) (d0 : ℂ) (g : ES(M))
    (F : Mat(M,N)) (w : Fin K → ES(N)) (r0 : ES(M)) (c b0 : ℝ) (hb0 : 0 < b0) (vRef : ES(M)) :
    let b := fun v : ES(M) ↦
      c + (star v.ofLp ⬝ᵥ ((∑ i ∈ s, vecOuter (diagChannelVec g F (w i)).ofLp) *ᵥ v.ofLp)).re
    ConcaveOn ℝ Set.univ (fun v : ES(M) ↦
      unicastQuadFracSca (d0 + ⟪r0, vRef⟫_ℂ) (d0 + ⟪r0, v⟫_ℂ) b0 (b v) +
        unicastQuadFracSca (d0 - ⟪r0, vRef⟫_ℂ) (d0 - ⟪r0, v⟫_ℂ) b0 (b v)) := by
  intro b
  have hsum : ConvexOn ℝ Set.univ (fun v : ES(M) ↦
      ∑ i ∈ s, ‖(affineComplexOfInner 0 1 (diagChannelVec g F (w i))) v‖ ^ 2) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (convexOn_const (0 : ℝ) convex_univ)
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).comp_affineMap
        _).add ih
  have hB : ConvexOn ℝ Set.univ b := by
    convert (convexOn_const c convex_univ).add hsum using 1
    funext v
    simp only [b, Pi.add_apply, affineComplexOfInner, AffineMap.coe_mk', Complex.ofReal_one,
      one_mul, zero_add, re_dotProduct_sum_vecOuter_diagChannel, inner_diagChannelVec_eq]
  have hc1 := concaveOn_unicastQuadFracSca (d0 + ⟪r0, vRef⟫_ℂ) hb0
    (affineComplexOfInner d0 1 r0) hB
  have hc2 := concaveOn_unicastQuadFracSca (d0 - ⟪r0, vRef⟫_ℂ) hb0
    (affineComplexOfInner d0 (-1) r0) hB
  convert hc1.add hc2 using 1
  funext v
  simp only [Pi.add_apply, affineComplexOfInner, AffineMap.coe_mk', Complex.ofReal_one, one_mul,
    Complex.ofReal_neg, neg_one_mul, sub_eq_add_neg]

section PassiveSca
variable {K M N : ℕ}

/-- Passive SCA concave lower bound $\widetilde{R}_{u,k}^{(p)}$ for primary unicasting rate. -/
noncomputable def unicastRatePassiveSca (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N))
    (w : Fin K → ES(N)) (σSq : ℝ) (k : Fin K) (vRef vR : ES(M)) : ℝ :=
  let b0 := unicastBHat hPk gPk F vRef w σSq k
  let b := unicastBHat hPk gPk F vR w σSq k
  unicastQuadFracSca (unicastA1Hat hPk gPk F vRef (w k)) (unicastA1Hat hPk gPk F vR (w k)) b0 b +
    unicastQuadFracSca (unicastA2Hat hPk gPk F vRef (w k)) (unicastA2Hat hPk gPk F vR (w k)) b0 b
/-- Definitional identity for `unicastRatePassiveSca`. -/
theorem unicastRatePassiveSca_def (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N))
    (w : Fin K → ES(N)) (σSq : ℝ) (k : Fin K) (vRef vR : ES(M)) :
    unicastRatePassiveSca hPk gPk F w σSq k vRef vR =
      unicastQuadFracSca (unicastA1Hat hPk gPk F vRef (w k)) (unicastA1Hat hPk gPk F vR (w k))
          (unicastBHat hPk gPk F vRef w σSq k) (unicastBHat hPk gPk F vR w σSq k) +
        unicastQuadFracSca (unicastA2Hat hPk gPk F vRef (w k)) (unicastA2Hat hPk gPk F vR (w k))
          (unicastBHat hPk gPk F vRef w σSq k) (unicastBHat hPk gPk F vR w σSq k) := by rfl

/-- Tangency of $\widetilde{R}_{u,k}^{(p)}$ at $v_r = v_{\mathrm{ref}}$. -/
theorem unicastRatePassiveSca_self (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N))
    (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (vR : ES(M)) :
    unicastRatePassiveSca hPk gPk F w σSq k vR vR = unicastPrimaryRate hPk gPk F vR w σSq k := by
  have hb := unicastBHat_pos hPk gPk F vR w hσ k
  rw [unicastRatePassiveSca_def, unicastQuadFracSca_self _ hb, unicastQuadFracSca_self _ hb,
    unicastPrimaryRate_eq_hat]

/-- Lower-bound property $\widetilde{R}_{u,k}^{(p)} \le R_{u,k}^{(p)}$. -/
theorem unicastRatePassiveSca_le (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N))
    {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (vRef vR : ES(M)) :
    unicastRatePassiveSca hPk gPk F w σSq k vRef vR ≤
      unicastPrimaryRate hPk gPk F vR w σSq k := by
  have hb := unicastBHat_pos hPk gPk F vR w hσ k
  have hb0 := unicastBHat_pos hPk gPk F vRef w hσ k
  rw [unicastRatePassiveSca_def, unicastPrimaryRate_eq_hat]
  exact add_le_add (unicastQuadFracSca_le _ _ hb hb0) (unicastQuadFracSca_le _ _ hb hb0)

/-- Global concavity of $v_r \mapsto \widetilde{R}_{u,k}^{(p)}(v_r)$ on $\mathbb{C}^M$. -/
theorem concaveOn_unicastRatePassiveSca (hPk : ES(N)) (gPk : ES(M)) (F : Mat(M,N))
    (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K) (vRef : ES(M)) :
    ConcaveOn ℝ Set.univ (unicastRatePassiveSca hPk gPk F w σSq k vRef) := by
  have hb0 := unicastBHat_pos hPk gPk F vRef w hσ k
  convert concaveOn_twoBranchQuadSca (Finset.univ.erase k) (unicastHatD hPk (w k)) gPk F w
    (unicastHatRVec gPk F (w k)) (unicastHatC hPk w k + σSq) _ hb0 vRef using 1
  funext vR
  simp only [unicastRatePassiveSca_def, unicastA1Hat_def, unicastA2Hat_def, unicastBHat_def,
    unicastHatRMat_def, unicastHatRVec_def]; ring_nf

/-- Passive SCA concave lower bound $\widetilde{R}_{q,k}^{(s)}$ for secondary decoding rate. -/
noncomputable def unicastSecDecodePassiveSca (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (w : Fin K → ES(N)) (σSq : ℝ) (k : Fin K) (vRef vT : ES(M)) : ℝ :=
  let b0 := unicastBTilde μ hSq gSq F vRef w σSq k
  let b := unicastBTilde μ hSq gSq F vT w σSq k
  unicastQuadFracSca (unicastA1Tilde hSq gSq F vRef (w k)) (unicastA1Tilde hSq gSq F vT (w k))
      b0 b +
    unicastQuadFracSca (unicastA2Tilde hSq gSq F vRef (w k)) (unicastA2Tilde hSq gSq F vT (w k))
      b0 b
/-- Definitional identity for `unicastSecDecodePassiveSca`. -/
theorem unicastSecDecodePassiveSca_def (μ : Fin K → ℝ) (hSq : ES(N)) (gSq : ES(M))
    (F : Mat(M,N)) (w : Fin K → ES(N)) (σSq : ℝ) (k : Fin K) (vRef vT : ES(M)) :
    unicastSecDecodePassiveSca μ hSq gSq F w σSq k vRef vT =
      unicastQuadFracSca (unicastA1Tilde hSq gSq F vRef (w k))
          (unicastA1Tilde hSq gSq F vT (w k))
          (unicastBTilde μ hSq gSq F vRef w σSq k) (unicastBTilde μ hSq gSq F vT w σSq k) +
        unicastQuadFracSca (unicastA2Tilde hSq gSq F vRef (w k))
          (unicastA2Tilde hSq gSq F vT (w k))
          (unicastBTilde μ hSq gSq F vRef w σSq k) (unicastBTilde μ hSq gSq F vT w σSq k) := by
  rfl

/-- Tangency of $\widetilde{R}_{q,k}^{(s)}$ at $v_t = v_{\mathrm{ref}}$. -/
theorem unicastSecDecodePassiveSca_self {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K)
    (vT : ES(M)) :
    unicastSecDecodePassiveSca μ hSq gSq F w σSq k vT vT =
      unicastSecondaryDecodeRate μ hSq gSq F vT w σSq k := by
  have hb := unicastBTilde_pos hμ hSq gSq F vT w hσ k
  rw [unicastSecDecodePassiveSca_def, unicastQuadFracSca_self _ hb,
    unicastQuadFracSca_self _ hb, unicastSecondaryDecodeRate_eq_tilde]

/-- Lower-bound property $\widetilde{R}_{q,k}^{(s)} \le R_{q,k}^{(s)}$. -/
theorem unicastSecDecodePassiveSca_le {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K)
    (vRef vT : ES(M)) :
    unicastSecDecodePassiveSca μ hSq gSq F w σSq k vRef vT ≤
      unicastSecondaryDecodeRate μ hSq gSq F vT w σSq k := by
  have hb := unicastBTilde_pos hμ hSq gSq F vT w hσ k
  have hb0 := unicastBTilde_pos hμ hSq gSq F vRef w hσ k
  rw [unicastSecDecodePassiveSca_def, unicastSecondaryDecodeRate_eq_tilde]
  exact add_le_add (unicastQuadFracSca_le _ _ hb hb0) (unicastQuadFracSca_le _ _ hb hb0)

/-- Global concavity of $v_t \mapsto \widetilde{R}_{q,k}^{(s)}(v_t)$ on $\mathbb{C}^M$. -/
theorem concaveOn_unicastSecDecodePassiveSca {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq) (k : Fin K)
    (vRef : ES(M)) :
    ConcaveOn ℝ Set.univ (unicastSecDecodePassiveSca μ hSq gSq F w σSq k vRef) := by
  have hb0 := unicastBTilde_pos hμ hSq gSq F vRef w hσ k
  convert concaveOn_twoBranchQuadSca (Finset.univ.erase k) (unicastTildeD hSq (w k)) gSq F w
    (unicastTildeRVec gSq F (w k)) (unicastTildeC μ hSq w k + σSq) _ hb0 vRef using 1
  funext vT
  simp only [unicastSecDecodePassiveSca_def, unicastA1Tilde_def, unicastA2Tilde_def,
    unicastBTilde_def, unicastTildeRMat_def, unicastTildeRVec_def]; ring_nf

/-- First-order SCA affine lower bound $\widetilde{\gamma}_{u,q}$ for the secondary SINR. -/
noncomputable def unicastSecondarySinrPassiveSca (L : ℕ) (μ : Fin K → ℝ) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) (σSq : ℝ) (vRef vT : ES(M)) : ℝ :=
  let R := unicastTildeRAllMat gSq F w
  ((L : ℝ) / (unicastTildeChi μ hSq w + σSq)) *
    ((star vRef.ofLp ⬝ᵥ (R *ᵥ vRef.ofLp)).re +
      (star vRef.ofLp ⬝ᵥ ((R + Rᴴ) *ᵥ (vT - vRef).ofLp)).re)
/-- Definitional identity for `unicastSecondarySinrPassiveSca`. -/
theorem unicastSecondarySinrPassiveSca_def (L : ℕ) (μ : Fin K → ℝ) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) (σSq : ℝ) (vRef vT : ES(M)) :
    unicastSecondarySinrPassiveSca L μ hSq gSq F w σSq vRef vT =
      ((L : ℝ) / (unicastTildeChi μ hSq w + σSq)) *
        ((star vRef.ofLp ⬝ᵥ (unicastTildeRAllMat gSq F w *ᵥ vRef.ofLp)).re +
          (star vRef.ofLp ⬝ᵥ
            ((unicastTildeRAllMat gSq F w + (unicastTildeRAllMat gSq F w)ᴴ) *ᵥ
              (vT - vRef).ofLp)).re) := by rfl

/-- Tangency of $\widetilde{\gamma}_{u,q}$ at $v_t = v_{\mathrm{ref}}$. -/
@[simp, grind =] theorem unicastSecondarySinrPassiveSca_self (L : ℕ) (μ : Fin K → ℝ)
    (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) (σSq : ℝ) (vT : ES(M)) :
    unicastSecondarySinrPassiveSca L μ hSq gSq F w σSq vT vT =
      unicastSecondarySinr L μ hSq gSq F vT w σSq := by
  rw [unicastSecondarySinrPassiveSca_def, unicastSecondarySinr_eq_tilde]
  simp [div_mul_eq_mul_div]

private theorem re_dotProduct_conjTranspose_eq {M : ℕ} (R : Mat(M,M)) (x y : Fin M → ℂ) :
    (star x ⬝ᵥ (R *ᵥ y)).re = (star y ⬝ᵥ (Rᴴ *ᵥ x)).re := by
  have h1 : star y ⬝ᵥ (Rᴴ *ᵥ x) = star (star x ⬝ᵥ (R *ᵥ y)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum,
      star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Complex.star_def, Complex.conj_re]

/-- Lower-bound property $\widetilde{\gamma}_{u,q} \le \gamma_{u,q}$. -/
theorem unicastSecondarySinrPassiveSca_le (L : ℕ) {μ : Fin K → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (hSq : ES(N)) (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) {σSq : ℝ} (hσ : 0 < σSq)
    (vRef vT : ES(M)) :
    unicastSecondarySinrPassiveSca L μ hSq gSq F w σSq vRef vT ≤
      unicastSecondarySinr L μ hSq gSq F vT w σSq := by
  let R := unicastTildeRAllMat gSq F w; let u := vT - vRef
  have hvT : vT.ofLp = vRef.ofLp + u.ofLp := by
    change vT.ofLp = vRef.ofLp + (vT.ofLp - vRef.ofLp); abel
  have hquad : (star vT.ofLp ⬝ᵥ (R *ᵥ vT.ofLp)).re =
      (star vRef.ofLp ⬝ᵥ (R *ᵥ vRef.ofLp)).re +
        (star vRef.ofLp ⬝ᵥ ((R + Rᴴ) *ᵥ u.ofLp)).re +
        (star u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)).re := by
    rw [hvT, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      Complex.add_re, Complex.add_re, Complex.add_re, Matrix.add_mulVec, dotProduct_add,
      Complex.add_re, re_dotProduct_conjTranspose_eq R u.ofLp vRef.ofLp]
    ring
  have hpsd : 0 ≤ (star u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)).re :=
    (Complex.nonneg_iff.mp ((posSemidef_unicastTildeRAllMat gSq F w).dotProduct_mulVec_nonneg
      u.ofLp)).1
  have hchi : 0 < unicastTildeChi μ hSq w + σSq :=
    add_pos_of_nonneg_of_pos (unicastTildeChi_nonneg hμ hSq w) hσ
  have hcoeff : 0 ≤ (L : ℝ) / (unicastTildeChi μ hSq w + σSq) := by positivity
  rw [unicastSecondarySinrPassiveSca_def, unicastSecondarySinr_eq_tilde,
    show (L : ℝ) * (star vT.ofLp ⬝ᵥ (R *ᵥ vT.ofLp)).re / (unicastTildeChi μ hSq w + σSq) =
      ((L : ℝ) / (unicastTildeChi μ hSq w + σSq)) *
        (star vT.ofLp ⬝ᵥ (R *ᵥ vT.ofLp)).re by ring]
  exact mul_le_mul_of_nonneg_left (by change _ ≤ (star vT.ofLp ⬝ᵥ (R *ᵥ vT.ofLp)).re; linarith)
    hcoeff

/-- Global concavity of $v_t \mapsto \widetilde{\gamma}_{u,q}(v_t)$ on $\mathbb{C}^M$. -/
theorem concaveOn_unicastSecondarySinrPassiveSca (L : ℕ) (μ : Fin K → ℝ) (hSq : ES(N))
    (gSq : ES(M)) (F : Mat(M,N)) (w : Fin K → ES(N)) (σSq : ℝ) (vRef : ES(M)) :
    ConcaveOn ℝ Set.univ (unicastSecondarySinrPassiveSca L μ hSq gSq F w σSq vRef) := by
  let R := unicastTildeRAllMat gSq F w
  let c : ℝ := (L : ℝ) / (unicastTildeChi μ hSq w + σSq)
  let Lmap : ES(M) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ c * (star vRef.ofLp ⬝ᵥ ((R + Rᴴ) *ᵥ v.ofLp)).re
      map_add' := fun x y ↦ by
        change c * (star vRef.ofLp ⬝ᵥ ((R + Rᴴ) *ᵥ (x.ofLp + y.ofLp))).re = _
        rw [Matrix.mulVec_add, dotProduct_add, Complex.add_re, mul_add]
      map_smul' := fun t x ↦ by
        change c * (star vRef.ofLp ⬝ᵥ ((R + Rᴴ) *ᵥ ((t : ℂ) • x.ofLp))).re = _
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        change c * (t * _) = t * (c * _)
        ring }
  let c0 : ℝ := c * (star vRef.ofLp ⬝ᵥ (R *ᵥ vRef.ofLp)).re - Lmap vRef
  let aff : ES(M) →ᵃ[ℝ] ℝ := AffineMap.mk' (fun v ↦ Lmap v + c0) Lmap 0 fun v ↦ by
    dsimp; rw [sub_zero, map_zero, zero_add]
  convert (concaveOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).comp_affineMap aff using 1
  · simp
  · funext v
    rw [unicastSecondarySinrPassiveSca_def]
    change c * ((star vRef.ofLp ⬝ᵥ (R *ᵥ vRef.ofLp)).re +
        (star vRef.ofLp ⬝ᵥ ((R + Rᴴ) *ᵥ (v.ofLp - vRef.ofLp))).re) = Lmap v + c0
    dsimp only [c0, Lmap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mulVec_sub, dotProduct_sub, Complex.sub_re]; ring
end PassiveSca

/-! ### Problems `P6.2` and `P6.3` -/

/-- Residual-augmented PDD objective $-\sum_{i=1}^{K(Q+1)+Q} \tilde{\alpha}_i +
\mathrm{pddPenaltyTerm}$. -/
noncomputable def unicastP63Objective {K Q M : ℕ} (ρ : ℝ)
    (lamR lamT vRT vTT vR vT : ES(M)) (α : Fin (K * (Q + 1) + Q) → ℝ) : ℝ :=
  -(∑ i : Fin (K * (Q + 1) + Q), α i) + pddPenaltyTerm ρ lamR lamT vRT vTT vR vT
/-- Definitional identity for `unicastP63Objective`. -/
theorem unicastP63Objective_def {K Q M : ℕ} (ρ : ℝ)
    (lamR lamT vRT vTT vR vT : ES(M)) (α : Fin (K * (Q + 1) + Q) → ℝ) :
    unicastP63Objective ρ lamR lamT vRT vTT vR vT α =
      -(∑ i : Fin (K * (Q + 1) + Q), α i) + pddPenaltyTerm ρ lamR lamT vRT vTT vR vT := by rfl

/-- Joint convexity of `unicastP63Objective` over $(v_r, v_t, \tilde{\bm{\alpha}})$ for
$\rho > 0$. -/
theorem convexOn_unicastP63Objective {K Q M : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (lamR lamT vRT vTT : ES(M)) :
    ConvexOn ℝ Set.univ
      (fun p : ES(M) × ES(M) × (Fin (K * (Q + 1) + Q) → ℝ) ↦
        unicastP63Objective ρ lamR lamT vRT vTT p.1 p.2.1 p.2.2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hp := (convexOn_pddPenaltyTerm hρ lamR lamT vRT vTT).2
    (Set.mem_univ (x.1, x.2.1)) (Set.mem_univ (y.1, y.2.1)) ha hb hab
  simp only [unicastP63Objective_def, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith

section P63System
variable {K Q M N : ℕ} (L : ℕ) (μ : Fin K → ℝ) (hPk : Fin K → ES(N))
  (gPk : Fin K → ES(M)) (hSq : Fin Q → ES(N)) (gSq : Fin Q → ES(M)) (F : Mat(M,N))
  (σPkSq : Fin K → ℝ) (σSqSq : Fin Q → ℝ) (rMin γMin : ℝ) (w : Fin K → ES(N)) (vRefR vRefT : ES(M))

/-- Feasibility of the unrelaxed passive SCA subproblem `P6.3` with unit-power equality `C12`. -/
def IsUnicastP63Feasible (vR vT : ES(M)) (α : Fin (K * (Q + 1) + Q) → ℝ) : Prop :=
  (∀ k : Fin K, rMin + α ⟨k.1, by nlinarith [k.isLt]⟩ ≤
      unicastRatePassiveSca (hPk k) (gPk k) F w (σPkSq k) k vRefR vR) ∧
  (∀ (q : Fin Q) (k : Fin K), rMin + α ⟨(q.1 + 1) * K + k.1, by nlinarith [q.isLt, k.isLt]⟩ ≤
      unicastSecDecodePassiveSca μ (hSq q) (gSq q) F w (σSqSq q) k vRefT vT) ∧
  (∀ q : Fin Q, γMin + α ⟨K * (Q + 1) + q.1, by omega⟩ ≤
      unicastSecondarySinrPassiveSca L μ (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧
  IsUnitModulusSum vR vT
/-- Characterization of `IsUnicastP63Feasible`. -/
@[simp, grind =] theorem isUnicastP63Feasible_iff (vR vT : ES(M))
    (α : Fin (K * (Q + 1) + Q) → ℝ) :
    IsUnicastP63Feasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin w vRefR vRefT vR vT α ↔
      (∀ k : Fin K, rMin + α ⟨k.1, by nlinarith [k.isLt]⟩ ≤
          unicastRatePassiveSca (hPk k) (gPk k) F w (σPkSq k) k vRefR vR) ∧
      (∀ (q : Fin Q) (k : Fin K),
          rMin + α ⟨(q.1 + 1) * K + k.1, by nlinarith [q.isLt, k.isLt]⟩ ≤
            unicastSecDecodePassiveSca μ (hSq q) (gSq q) F w (σSqSq q) k vRefT vT) ∧
      (∀ q : Fin Q, γMin + α ⟨K * (Q + 1) + q.1, by omega⟩ ≤
          unicastSecondarySinrPassiveSca L μ (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧
      IsUnitModulusSum vR vT := Iff.rfl

/-- Convexified passive SCA feasibility replacing `C12` (`IsUnitModulusSum`) by `IsUnitModulusLe`.
-/
def IsUnicastP63RelaxedFeasible (vR vT : ES(M)) (α : Fin (K * (Q + 1) + Q) → ℝ) : Prop :=
  (∀ k : Fin K, rMin + α ⟨k.1, by nlinarith [k.isLt]⟩ ≤
      unicastRatePassiveSca (hPk k) (gPk k) F w (σPkSq k) k vRefR vR) ∧
  (∀ (q : Fin Q) (k : Fin K), rMin + α ⟨(q.1 + 1) * K + k.1, by nlinarith [q.isLt, k.isLt]⟩ ≤
      unicastSecDecodePassiveSca μ (hSq q) (gSq q) F w (σSqSq q) k vRefT vT) ∧
  (∀ q : Fin Q, γMin + α ⟨K * (Q + 1) + q.1, by omega⟩ ≤
      unicastSecondarySinrPassiveSca L μ (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧
  IsUnitModulusLe vR vT
/-- Characterization of `IsUnicastP63RelaxedFeasible`. -/
@[simp, grind =] theorem isUnicastP63RelaxedFeasible_iff (vR vT : ES(M))
    (α : Fin (K * (Q + 1) + Q) → ℝ) :
    IsUnicastP63RelaxedFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin w vRefR vRefT
        vR vT α ↔
      (∀ k : Fin K, rMin + α ⟨k.1, by nlinarith [k.isLt]⟩ ≤
          unicastRatePassiveSca (hPk k) (gPk k) F w (σPkSq k) k vRefR vR) ∧
      (∀ (q : Fin Q) (k : Fin K),
          rMin + α ⟨(q.1 + 1) * K + k.1, by nlinarith [q.isLt, k.isLt]⟩ ≤
            unicastSecDecodePassiveSca μ (hSq q) (gSq q) F w (σSqSq q) k vRefT vT) ∧
      (∀ q : Fin Q, γMin + α ⟨K * (Q + 1) + q.1, by omega⟩ ≤
          unicastSecondarySinrPassiveSca L μ (hSq q) (gSq q) F w (σSqSq q) vRefT vT) ∧
      IsUnitModulusLe vR vT := Iff.rfl

/-- Joint convexity of the relaxed `P6.3` feasible set over $(v_r, v_t, \tilde{\bm{\alpha}})$. -/
theorem convex_unicastP63RelaxedFeasible (hμ : ∀ i, 0 ≤ μ i) (hσP : ∀ k, 0 < σPkSq k)
    (hσS : ∀ q, 0 < σSqSq q) :
    Convex ℝ
      {p : ES(M) × ES(M) × (Fin (K * (Q + 1) + Q) → ℝ) |
        IsUnicastP63RelaxedFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin w
          vRefR vRefT p.1 p.2.1 p.2.2} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq, isUnicastP63RelaxedFeasible_iff] at hx hy ⊢
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hc1 : a * rMin + b * rMin = rMin := by rw [← add_mul, hab, one_mul]
  have hc2 : a * γMin + b * γMin = γMin := by rw [← add_mul, hab, one_mul]
  refine ⟨fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_,
    convex_isUnitModulusLe (x := (x.1, x.2.1)) hx.2.2.2 (y := (y.1, y.2.1)) hy.2.2.2 ha hb hab⟩
  · have hc := (concaveOn_unicastRatePassiveSca (hPk k) (gPk k) F w (hσP k) k vRefR).2
      (Set.mem_univ x.1) (Set.mem_univ y.1) ha hb hab
    simp only [smul_eq_mul] at hc
    linarith [mul_le_mul_of_nonneg_left (hx.1 k) ha, mul_le_mul_of_nonneg_left (hy.1 k) hb]
  · have hc := (concaveOn_unicastSecDecodePassiveSca hμ (hSq q) (gSq q) F w (hσS q) k vRefT).2
      (Set.mem_univ x.2.1) (Set.mem_univ y.2.1) ha hb hab
    simp only [smul_eq_mul] at hc
    linarith [mul_le_mul_of_nonneg_left (hx.2.1 q k) ha,
      mul_le_mul_of_nonneg_left (hy.2.1 q k) hb]
  · have hc := (concaveOn_unicastSecondarySinrPassiveSca L μ (hSq q) (gSq q) F w (σSqSq q)
      vRefT).2 (Set.mem_univ x.2.1) (Set.mem_univ y.2.1) ha hb hab
    simp only [smul_eq_mul] at hc
    linarith [mul_le_mul_of_nonneg_left (hx.2.2.1 q) ha,
      mul_le_mul_of_nonneg_left (hy.2.2.1 q) hb]
end P63System

section P63Bridges
variable {K Q M N L : ℕ} {μ : Fin K → ℝ} {hPk : Fin K → ES(N)} {gPk : Fin K → ES(M)}
  {hSq : Fin Q → ES(N)} {gSq : Fin Q → ES(M)} {F : Mat(M,N)} {σPkSq : Fin K → ℝ}
  {σSqSq : Fin Q → ℝ} {rMin γMin : ℝ} {w : Fin K → ES(N)}

/-- Any feasible solution of relaxed `P6.3` with nonnegative residuals satisfies `C13`–`C15`. -/
theorem isUnicastQoSFeasible_of_p63_nonneg_residual (hμ : ∀ i, 0 ≤ μ i)
    (hσP : ∀ k, 0 < σPkSq k) (hσS : ∀ q, 0 < σSqSq q) {vRefR vRefT vR vT : ES(M)}
    {α : Fin (K * (Q + 1) + Q) → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hFeas : IsUnicastP63RelaxedFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin w
      vRefR vRefT vR vT α) :
    IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vR vT w := by
  rw [isUnicastQoSFeasible_iff]; rcases hFeas with ⟨hc1, hc2, hc3, _⟩
  refine ⟨fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_⟩
  · have h1 := hc1 k; have hαk := hα ⟨k.1, by nlinarith [k.isLt]⟩
    exact (by linarith : rMin ≤ _).trans
      (unicastRatePassiveSca_le (hPk k) (gPk k) F w (hσP k) k vRefR vR)
  · have h2 := hc2 q k; have hαqk := hα ⟨(q.1 + 1) * K + k.1, by nlinarith [q.isLt, k.isLt]⟩
    exact (by linarith : rMin ≤ _).trans
      (unicastSecDecodePassiveSca_le hμ (hSq q) (gSq q) F w (hσS q) k vRefT vT)
  · have h3 := hc3 q; have hαq := hα ⟨K * (Q + 1) + q.1, by omega⟩
    exact (by linarith : γMin ≤ _).trans
      (unicastSecondarySinrPassiveSca_le L hμ (hSq q) (gSq q) F w (hσS q) vRefT vT)

/-- Any unicasting-QoS feasible and unit-modulus-sum passive pair seeds `P6.3` relaxed feasibility
at zero residual $\tilde{\bm{\alpha}} = 0$. -/
theorem isUnicastP63RelaxedFeasible_zero_self (hμ : ∀ i, 0 ≤ μ i) (hσP : ∀ k, 0 < σPkSq k)
    (hσS : ∀ q, 0 < σSqSq q) {vRefR vRefT : ES(M)}
    (hQoS : IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin vRefR vRefT w)
    (hUM : IsUnitModulusSum vRefR vRefT) :
    IsUnicastP63RelaxedFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin w
      vRefR vRefT vRefR vRefT 0 := by
  rw [isUnicastQoSFeasible_iff] at hQoS; rw [isUnicastP63RelaxedFeasible_iff]
  refine ⟨fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_,
    (isUnitModulusLe_iff vRefR vRefT).mpr fun m ↦ le_of_eq ((isUnitModulusSum_iff _ _).mp hUM m)⟩
  · simpa [unicastRatePassiveSca_self _ _ _ _ (hσP k) k vRefR] using hQoS.1 k
  · simpa [unicastSecDecodePassiveSca_self hμ _ _ _ _ (hσS q) k vRefT] using hQoS.2.1 q k
  · simpa [unicastSecondarySinrPassiveSca_self] using hQoS.2.2 q
end P63Bridges

/-! ### Unicasting BCD Power Convergence and `P6.3` Joint Non-Vacuity -/

section Convergence
variable {K Q M N L : ℕ} {μ : Fin K → ℝ} {hPk : Fin K → ES(N)} {gPk : Fin K → ES(M)}
  {hSq : Fin Q → ES(N)} {gSq : Fin Q → ES(M)} {F : Mat(M,N)} {σPkSq : Fin K → ℝ}
  {σSqSq : Fin Q → ℝ} {rMin γMin : ℝ}

/-- Monotonicity of total BS transmit power across alternating BCD iterations in unicasting. -/
theorem unicast_bcd_power_antitone {w : ℕ → Fin K → ES(N)} {vR vT : ℕ → ES(M)}
    (hPassive : ∀ t, IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (vR t) (vT t) (w t))
    (hActiveMin : ∀ t w', IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (vR t) (vT t) w' → unicastTotalPower (w (t + 1)) ≤ unicastTotalPower w') :
    Antitone (fun t ↦ unicastTotalPower (w t)) :=
  antitone_nat_of_succ_le fun t ↦ hActiveMin t (w t) (hPassive t)

/-- Monotone convergence of the unicasting BCD transmit power sequence to a nonnegative limit. -/
theorem unicast_bcd_power_tendsto {w : ℕ → Fin K → ES(N)} {vR vT : ℕ → ES(M)}
    (hPassive : ∀ t, IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (vR t) (vT t) (w t))
    (hActiveMin : ∀ t w', IsUnicastQoSFeasible L μ hPk gPk hSq gSq F σPkSq σSqSq rMin γMin
      (vR t) (vT t) w' → unicastTotalPower (w (t + 1)) ≤ unicastTotalPower w') :
    ∃ pLim : ℝ, 0 ≤ pLim ∧
      Filter.Tendsto (fun t ↦ unicastTotalPower (w t)) Filter.atTop (nhds pLim) ∧
      ∀ t, pLim ≤ unicastTotalPower (w t) := by
  have hBdd : BddBelow (Set.range fun t : ℕ ↦ unicastTotalPower (w t)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact unicastTotalPower_nonneg _⟩
  exact ⟨⨅ t : ℕ, unicastTotalPower (w t), le_ciInf fun t ↦ unicastTotalPower_nonneg _,
    tendsto_atTop_ciInf (unicast_bcd_power_antitone hPassive hActiveMin) hBdd,
    fun t ↦ ciInf_le hBdd t⟩
end Convergence

private noncomputable def witVR : ES(2) := starRisCoeffVec (fun _ ↦ 1 / 2) (fun _ ↦ 0)
private noncomputable def witVT : ES(2) := starRisCoeffVec (fun _ ↦ 1 / 2) (fun _ ↦ Real.pi / 2)
private noncomputable def witF : Mat(2,2) := ((Real.sqrt 2 : ℝ) : ℂ) • 1

private theorem wit_cascaded (g : ES(2)) :
    cascadedVec g witF witVR = g ∧ cascadedVec g witF witVT = (-I) • g := by
  have hscR : starRisCoeff 2⁻¹ 0 * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    rw [starRisCoeff_def]; simp
  have hscT : starRisCoeff 2⁻¹ (Real.pi / 2) * ((Real.sqrt 2 : ℝ) : ℂ) = I := by
    rw [starRisCoeff_def, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul, mul_right_comm]; simp
  have hvR : passiveMatrix witVR * witF = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witVR, witF, passiveMatrix_def, starRisCoeffVec_apply, hscR]
  have hvT : passiveMatrix witVT * witF = I • (1 : Mat(2,2)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witVT, witF, passiveMatrix_def, starRisCoeffVec_apply, hscT]
  exact ⟨by ext i; rw [cascadedVec_def, hvR, conjTranspose_one]; simp,
    by ext i; rw [cascadedVec_def, hvT, conjTranspose_smul, conjTranspose_one]; simp⟩

private theorem half_le_logb_two_of_two_le_sq {x : ℝ} (hsq : 2 ≤ x ^ 2) :
    (1 / 2 : ℝ) ≤ Real.logb 2 x := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 (x ^ 2) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hsq
  rw [Real.logb_pow] at h1; push_cast at h1; linarith

/-- Joint non-vacuity of `IsStarRisFeasible`, `IsUnicastFeasible`, `IsUnicastP61Feasible`, and
`IsUnicastP63RelaxedFeasible` (at $\tilde{\bm{\alpha}} = 0$) on a non-degenerate $N = K = M = 2$,
$Q = 1$ instance with $r_{\min} = 1/2$, $\gamma_{\min} = 1$, $\mu = 1/100$, $L = 50$. -/
theorem unicast_p63_joint_nonvacuity :
    ∃ (hPk gPk : Fin 2 → ES(2)) (hSq gSq : Fin 1 → ES(2)) (F : Mat(2,2))
      (βR βT θR θT : Fin 2 → ℝ) (w : Fin 2 → ES(2)),
      (∀ k, hPk k ≠ 0 ∧ gPk k ≠ 0) ∧ (∀ q, hSq q ≠ 0 ∧ gSq q ≠ 0) ∧ F ≠ 0 ∧ (∀ k, w k ≠ 0) ∧
      IsStarRisFeasible βR βT θR θT ∧
      IsUnicastFeasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 βR βT θR θT w ∧
      IsUnicastP61Feasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 w βR βT θR θT βR βT θR θT ∧
      IsUnicastP63RelaxedFeasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq F (fun _ ↦ 1) (fun _ ↦ 1)
        (1 / 2) 1 w (starRisCoeffVec βR θR) (starRisCoeffVec βT θT)
        (starRisCoeffVec βR θR) (starRisCoeffVec βT θT) 0 := by
  let e0 : ES(2) := WithLp.toLp 2 ![1, 0]; let e1 : ES(2) := WithLp.toLp 2 ![0, 1]
  let hPk : Fin 2 → ES(2) := ![e0, e1]; let gPk : Fin 2 → ES(2) := ![e0, e1]
  let hSq : Fin 1 → ES(2) := ![WithLp.toLp 2 ![1, 1]]
  let gSq : Fin 1 → ES(2) := ![WithLp.toLp 2 ![2, 2]]
  let w : Fin 2 → ES(2) := ![e0, e1]
  let βR : Fin 2 → ℝ := fun _ ↦ 1 / 2; let βT : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let θR : Fin 2 → ℝ := fun _ ↦ 0; let θT : Fin 2 → ℝ := fun _ ↦ Real.pi / 2
  have hSR : IsStarRisFeasible βR βT θR θT := by
    rw [isStarRisFeasible_iff, isAmplitudeBounded_iff, isPhaseInPeriod_iff,
      isEnergySplitting_iff, isPhaseCorrelated_iff]
    have hpi := Real.pi_pos
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ ?_, fun _ ↦ by norm_num, fun _ ↦ by dsimp [θR, θT]; simp⟩
    dsimp [θR, θT]
    exact ⟨le_rfl, by linarith, by positivity, by linarith⟩
  have hQoS : IsUnicastQoSFeasible 50 (fun _ ↦ 1 / 100) hPk gPk hSq gSq witF
      (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) 1 witVR witVT w := by
    rw [isUnicastQoSFeasible_iff]
    have hi00 : ⟪e0, e0⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e0]
    have hi11 : ⟪e1, e1⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e1]
    have hi01 : ⟪e0, e1⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e0, e1]
    have hi10 : ⟪e1, e0⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [e0, e1]
    have hs0 : ⟪hSq 0, e0⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [hSq, e0]
    have hs1 : ⟪hSq 0, e1⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [hSq, e1]
    have hg0 : ⟪gSq 0, e0⟫_ℂ = 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [gSq, e0]
    have hg1 : ⟪gSq 0, e1⟫_ℂ = 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [gSq, e1]
    have hlog11 : (1 / 2 : ℝ) ≤ Real.logb 2 (11 / 6) :=
      half_le_logb_two_of_two_le_sq (by norm_num)
    have hl2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
    have hcR0 : cascadedVec e0 witF witVR = e0 := (wit_cascaded e0).1
    have hcR1 : cascadedVec e1 witF witVR = e1 := (wit_cascaded e1).1
    have hcT0 : cascadedVec (gSq 0) witF witVT = (-I) • gSq 0 := (wit_cascaded (gSq 0)).2
    have hsw10 : sicOrderWeight (fun _ : Fin 2 ↦ (1 / 100 : ℝ)) 0 1 = 1 :=
      sicOrderWeight_of_le _ (by decide)
    have hsw01 : sicOrderWeight (fun _ : Fin 2 ↦ (1 / 100 : ℝ)) 1 0 = 1 / 100 :=
      sicOrderWeight_of_lt _ (by decide)
    have h5b : ‖(1 : ℂ) + 2 * I‖ ^ 2 = 5 ∧ ‖(1 : ℂ) - 2 * I‖ ^ 2 = 5 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    have h2sq : ‖(2 : ℂ)‖ ^ 2 = (4 : ℝ) := by norm_num
    have h1sq : ‖(1 : ℂ)‖ ^ 2 = (1 : ℝ) := by norm_num
    have hcstar : (starRingEnd ℂ) (-I) = I := by simp
    refine ⟨fun k ↦ ?_, fun q k ↦ ?_, fun q ↦ ?_⟩
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      · rw [unicastPrimaryRate_eq]
        change (1 / 2 : ℝ) ≤
          (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪e0, e0⟫_ℂ + ⟪cascadedVec e0 witF witVR, e0⟫_ℂ‖ ^ 2 /
              ((∑ i ∈ Finset.univ.erase 0, ‖⟪e0, w i⟫_ℂ‖ ^ 2) +
                (∑ i ∈ Finset.univ.erase 0, ‖⟪cascadedVec e0 witF witVR, w i⟫_ℂ‖ ^ 2) + 1)) +
            (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪e0, e0⟫_ℂ - ⟪cascadedVec e0 witF witVR, e0⟫_ℂ‖ ^ 2 /
              ((∑ i ∈ Finset.univ.erase 0, ‖⟪e0, w i⟫_ℂ‖ ^ 2) +
                (∑ i ∈ Finset.univ.erase 0, ‖⟪cascadedVec e0 witF witVR, w i⟫_ℂ‖ ^ 2) + 1))
        rw [hcR0, he0, Finset.sum_singleton]
        change (1 / 2 : ℝ) ≤
          (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪e0, e0⟫_ℂ + ⟪e0, e0⟫_ℂ‖ ^ 2 /
              (‖⟪e0, e1⟫_ℂ‖ ^ 2 + ‖⟪e0, e1⟫_ℂ‖ ^ 2 + 1)) +
            (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪e0, e0⟫_ℂ - ⟪e0, e0⟫_ℂ‖ ^ 2 /
              (‖⟪e0, e1⟫_ℂ‖ ^ 2 + ‖⟪e0, e1⟫_ℂ‖ ^ 2 + 1))
        rw [hi00, hi01]; norm_num [h2sq, hl2]
        rw [← hl2]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      · rw [unicastPrimaryRate_eq]
        change (1 / 2 : ℝ) ≤
          (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪e1, e1⟫_ℂ + ⟪cascadedVec e1 witF witVR, e1⟫_ℂ‖ ^ 2 /
              ((∑ i ∈ Finset.univ.erase 1, ‖⟪e1, w i⟫_ℂ‖ ^ 2) +
                (∑ i ∈ Finset.univ.erase 1, ‖⟪cascadedVec e1 witF witVR, w i⟫_ℂ‖ ^ 2) + 1)) +
            (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪e1, e1⟫_ℂ - ⟪cascadedVec e1 witF witVR, e1⟫_ℂ‖ ^ 2 /
              ((∑ i ∈ Finset.univ.erase 1, ‖⟪e1, w i⟫_ℂ‖ ^ 2) +
                (∑ i ∈ Finset.univ.erase 1, ‖⟪cascadedVec e1 witF witVR, w i⟫_ℂ‖ ^ 2) + 1))
        rw [hcR1, he1, Finset.sum_singleton]
        change (1 / 2 : ℝ) ≤
          (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪e1, e1⟫_ℂ + ⟪e1, e1⟫_ℂ‖ ^ 2 /
              (‖⟪e1, e0⟫_ℂ‖ ^ 2 + ‖⟪e1, e0⟫_ℂ‖ ^ 2 + 1)) +
            (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪e1, e1⟫_ℂ - ⟪e1, e1⟫_ℂ‖ ^ 2 /
              (‖⟪e1, e0⟫_ℂ‖ ^ 2 + ‖⟪e1, e0⟫_ℂ‖ ^ 2 + 1))
        rw [hi11, hi10]; norm_num [h2sq, hl2]
        rw [← hl2]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      · rw [unicastSecondaryDecodeRate_eq, he0, Finset.sum_singleton, hcT0]
        change (1 / 2 : ℝ) ≤
          (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪hSq 0, e0⟫_ℂ + ⟪(-I) • gSq 0, e0⟫_ℂ‖ ^ 2 /
              (sicOrderWeight (fun _ : Fin 2 ↦ (1 / 100 : ℝ)) 0 1 * ‖⟪hSq 0, e1⟫_ℂ‖ ^ 2 +
                ‖⟪(-I) • gSq 0, e1⟫_ℂ‖ ^ 2 + 1)) +
            (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪hSq 0, e0⟫_ℂ - ⟪(-I) • gSq 0, e0⟫_ℂ‖ ^ 2 /
              (sicOrderWeight (fun _ : Fin 2 ↦ (1 / 100 : ℝ)) 0 1 * ‖⟪hSq 0, e1⟫_ℂ‖ ^ 2 +
                ‖⟪(-I) • gSq 0, e1⟫_ℂ‖ ^ 2 + 1))
        simp only [hsw10, inner_smul_left, hs0, hs1, hg0, hg1, hcstar, norm_mul, norm_I, one_mul,
          h1sq, h2sq]
        rw [show (1 : ℂ) + I * 2 = 1 + 2 * I by ring,
          show (1 : ℂ) - I * 2 = 1 - 2 * I by ring, h5b.1, h5b.2]
        norm_num; linarith
      · rw [unicastSecondaryDecodeRate_eq, he1, Finset.sum_singleton, hcT0]
        change (1 / 2 : ℝ) ≤
          (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪hSq 0, e1⟫_ℂ + ⟪(-I) • gSq 0, e1⟫_ℂ‖ ^ 2 /
              (sicOrderWeight (fun _ : Fin 2 ↦ (1 / 100 : ℝ)) 1 0 * ‖⟪hSq 0, e0⟫_ℂ‖ ^ 2 +
                ‖⟪(-I) • gSq 0, e0⟫_ℂ‖ ^ 2 + 1)) +
            (1 / 2 : ℝ) * Real.logb 2 (1 + ‖⟪hSq 0, e1⟫_ℂ - ⟪(-I) • gSq 0, e1⟫_ℂ‖ ^ 2 /
              (sicOrderWeight (fun _ : Fin 2 ↦ (1 / 100 : ℝ)) 1 0 * ‖⟪hSq 0, e0⟫_ℂ‖ ^ 2 +
                ‖⟪(-I) • gSq 0, e0⟫_ℂ‖ ^ 2 + 1))
        simp only [hsw01, inner_smul_left, hs0, hs1, hg0, hg1, hcstar, norm_mul, norm_I, one_mul,
          h1sq, h2sq]
        rw [show (1 : ℂ) + I * 2 = 1 + 2 * I by ring,
          show (1 : ℂ) - I * 2 = 1 - 2 * I by ring, h5b.1, h5b.2]
        have hmono := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
          (by norm_num : (11 / 6 : ℝ) ≤ 1 + 5 / ((1 / 100 : ℝ) * 1 + 4 + 1))
        linarith
    · obtain rfl : q = 0 := Subsingleton.elim q 0
      rw [unicastSecondarySinr_def]
      simp [w, (wit_cascaded _).2, inner_smul_left, hs0, hs1, hg0, hg1]; norm_num
  have hUM : IsUnitModulusSum witVR witVT :=
    isUnitModulusSum_starRisCoeffVec θR θT (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      ((isStarRisFeasible_iff _ _ _ _).mp hSR).2.2.1
  rcases (isStarRisFeasible_iff _ _ _ _).mp hSR with ⟨hAmp, hPer, hES, hPC⟩
  refine ⟨hPk, gPk, hSq, gSq, witF, βR, βT, θR, θT, w, ?_, ?_, ?_, ?_, hSR,
    (isUnicastFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hQoS, hSR⟩,
    (isUnicastP61Feasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨hQoS, hAmp, hPer, hES, hAmp, rfl, rfl, hES, hPC⟩,
    isUnicastP63RelaxedFeasible_zero_self (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) hQoS hUM⟩
  · intro k; fin_cases k
    · exact ⟨fun h ↦ by simpa [hPk, e0] using congr_arg (fun v : ES(2) ↦ v 0) h,
        fun h ↦ by simpa [gPk, e0] using congr_arg (fun v : ES(2) ↦ v 0) h⟩
    · exact ⟨fun h ↦ by simpa [hPk, e1] using congr_arg (fun v : ES(2) ↦ v 1) h,
        fun h ↦ by simpa [gPk, e1] using congr_arg (fun v : ES(2) ↦ v 1) h⟩
  · intro q; obtain rfl : q = 0 := Subsingleton.elim q 0
    exact ⟨fun h ↦ by simpa [hSq] using congr_arg (fun v : ES(2) ↦ v 0) h,
      fun h ↦ by simpa [gSq] using congr_arg (fun v : ES(2) ↦ v 0) h⟩
  · intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [witF] at h0
  · intro k; fin_cases k
    · exact fun h ↦ by simpa [w, e0] using congr_arg (fun v : ES(2) ↦ v 0) h
    · exact fun h ↦ by simpa [w, e1] using congr_arg (fun v : ES(2) ↦ v 1) h

end Papers.arxiv_2304_10095
