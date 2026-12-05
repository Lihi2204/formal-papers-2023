module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai, Xibi Chen,
   Changhao Liu, Fan Yang, Robert Schober, H. Vincent Poor, "Active RISs: Signal Modeling,
   Asymptotic Analysis, and Beamforming Design", arXiv:2301.00161 (v1),
   https://arxiv.org/abs/2301.00161v1, DOI: https://doi.org/10.1109/GLOBECOM48099.2022.10001687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00161/README.md.
-/

public import Papers.arxiv_2301_00161.Defs
public import PaperLib.Optimization.NonlinearProgramming.FractionalProgramming

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional Programming Reformulation and Closed-Form Auxiliary Updates

Formalization of Lemma 4 and the closed-form auxiliary variable updates $\bm{\rho}^{\mathrm{opt}}$
and $\bm{\varpi}^{\mathrm{opt}}$ from Section IV (`sec:Precoding`, `eqn:problem`, `eqn:problem_6`,
`eqn:rho_update`, `eqn:update_varpi`) of `arXiv:2301.00161v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_00161.fromMerged`, `Papers.arxiv_2301_00161.toMerged_fromMerged`:
  polar-coordinate factorization recovering $(\mathbf{w}, \mathbf{p}, \bm{\theta})$ from
  $(\mathbf{w}, \bm{\psi})$.
* `Papers.arxiv_2301_00161.optAuxRatio`, `Papers.arxiv_2301_00161.optAuxWeight`,
  `Papers.arxiv_2301_00161.surrogateSumRate_eq_dualLogSumSurrogate`: closed-form auxiliary SINR
  ratios and quadratic-transform weights, and exact identification of `surrogateSumRate` with
  `Optimization.dualLogSumSurrogate`.
* `Papers.arxiv_2301_00161.lemma4_surrogateSumRate_le`,
  `Papers.arxiv_2301_00161.lemma4_surrogateSumRate_opt`,
  `Papers.arxiv_2301_00161.lemma4_equiv_problem_opt_iff`,
  `Papers.arxiv_2301_00161.lemma4_fromMerged_opt_of_surrogate_opt`: global minorization, exact
  attainment, and bidirectional equivalence of global maximizers between $\mathcal{P}_o$ and
  $\mathcal{P}_1$.
* `Papers.arxiv_2301_00161.optRho`, `Papers.arxiv_2301_00161.optRho_gt_neg_one`,
  `Papers.arxiv_2301_00161.optRho_nonneg_of_nonneg`,
  `Papers.arxiv_2301_00161.surrogateSumRate_le_optRho`,
  `Papers.arxiv_2301_00161.surrogateSumRate_eq_optRho_iff`: closed-form dual auxiliary update
  $\bm{\rho}^{\mathrm{opt}}$ (`eqn:rho_update`), domain positivity, global optimality, and
  uniqueness.
* `Papers.arxiv_2301_00161.surrogateSumRate_le_optVarpi`,
  `Papers.arxiv_2301_00161.surrogateSumRate_eq_optVarpi_iff`,
  `Papers.arxiv_2301_00161.optRho_optAuxWeight_optAuxRatio`: global optimality and uniqueness of
  $\bm{\varpi}^{\mathrm{opt}}$ (`eqn:update_varpi`), and fixed-point consistency with `optAuxRatio`.

## Source correspondence

* Section IV (`sec:Precoding`, Eqs. (8)–(10), `eqn:problem`, `eqn:problem_6`): `fromMerged`,
  `toMerged_fromMerged`, `optAuxRatio`, `optAuxWeight`, `lemma4_surrogateSumRate_le`,
  `lemma4_surrogateSumRate_opt`, `lemma4_equiv_problem_opt_iff`,
  `lemma4_fromMerged_opt_of_surrogate_opt`.
* Section IV, Subsubsection 1 (Eq. (11), `eqn:rho_update`): `optRho`, `optRho_gt_neg_one`,
  `optRho_nonneg_of_nonneg`, `surrogateSumRate_le_optRho`, `surrogateSumRate_eq_optRho_iff`.
* Section IV, Subsubsection 2 (Eq. (12), `eqn:update_varpi`): `surrogateSumRate_le_optVarpi`,
  `surrogateSumRate_eq_optVarpi_iff`, `optRho_optAuxWeight_optAuxRatio`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_00161

/-! ### Lemma 4: Equivalent Problem for Sum-Rate Maximization -/

/-- Polar-coordinate factorization recovering $(\mathbf{w}, \mathbf{p}, \bm{\theta})$ from
$(\mathbf{w}, \bm{\psi})$. -/
def fromMerged {M K N : ℕ} (mb : MergedRISBeamforming M K N) : ActiveRISBeamforming M K N where
  w := mb.w
  p := fun n ↦ ‖star (mb.ψ n)‖
  θ := fun n ↦ Complex.arg (star (mb.ψ n))

/-- Definitional unfolding of `fromMerged`. -/
theorem fromMerged_def {M K N : ℕ} (mb : MergedRISBeamforming M K N) :
    fromMerged mb =
      ⟨mb.w, fun n ↦ ‖star (mb.ψ n)‖, fun n ↦ Complex.arg (star (mb.ψ n))⟩ := rfl

@[simp]
theorem toMerged_fromMerged {M K N : ℕ} (mb : MergedRISBeamforming M K N) :
    (fromMerged mb).toMerged = mb := by
  ext n
  · rfl
  · rw [ActiveRISBeamforming.toMerged_ψ]
    change star ((‖star (mb.ψ n)‖ : ℂ) *
      Complex.exp ((Complex.arg (star (mb.ψ n)) : ℂ) * Complex.I)) = mb.ψ n
    rw [Complex.norm_mul_exp_arg_mul_I, star_star]

/-- Optimal auxiliary SINR ratio vector $\rho_k^{\star} = \gamma_k(\mathbf{w}, \mathbf{\Psi})$. -/
def optAuxRatio {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) : Fin K → ℝ :=
  fun k ↦ userSINR net mb.w (risBeamformingMatrix mb.ψ) k

/-- Definitional unfolding of `optAuxRatio`. -/
theorem optAuxRatio_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) :
    optAuxRatio net mb = fun k ↦ userSINR net mb.w (risBeamformingMatrix mb.ψ) k := rfl

@[simp, grind =]
theorem optAuxRatio_apply {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (k : Fin K) :
    optAuxRatio net mb k = userSINR net mb.w (risBeamformingMatrix mb.ψ) k := rfl

/-- Nonnegativity of `optAuxRatio net mb k`. -/
theorem optAuxRatio_nonneg {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (k : Fin K) : 0 ≤ optAuxRatio net mb k :=
  userSINR_nonneg net mb.w (risBeamformingMatrix mb.ψ) k

/-- Strict domain bound `-1 < optAuxRatio net mb k`. -/
theorem optAuxRatio_gt_neg_one {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (k : Fin K) : -1 < optAuxRatio net mb k := by
  linarith [optAuxRatio_nonneg net mb k]

/-- Closed-form optimal quadratic-transform auxiliary weight vector $\bm{\varpi}^{\mathrm{opt}}$. -/
def optAuxWeight {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ρ : Fin K → ℝ) : Fin K → ℂ :=
  fun k ↦ Optimization.optQuadWeight
    (dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k))
    (userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) k) (ρ k)

/-- Definitional unfolding of `optAuxWeight`. -/
theorem optAuxWeight_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ρ : Fin K → ℝ) :
    optAuxWeight net mb ρ = fun k ↦ Optimization.optQuadWeight
      (dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k))
      (userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) k) (ρ k) := rfl

@[simp, grind =]
theorem optAuxWeight_apply {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ρ : Fin K → ℝ) (k : Fin K) :
    optAuxWeight net mb ρ k = Optimization.optQuadWeight
      (dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k))
      (userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) k) (ρ k) := rfl

/-- Identification of `surrogateSumRate` with `Optimization.dualLogSumSurrogate`. -/
theorem surrogateSumRate_eq_dualLogSumSurrogate {M K N : ℕ}
    (net : ActiveRISNetwork M K N) (mb : MergedRISBeamforming M K N)
    (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) :
    surrogateSumRate net mb ρ ϖ = Optimization.dualLogSumSurrogate
      (fun k ↦ dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k))
      (fun k ↦ userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) k)
      Finset.univ ρ ϖ := by
  rw [surrogateSumRate_def, Optimization.dualLogSumSurrogate_def]
  simp_rw [surrogateTerm_eq_interferencePlusNoise, Optimization.complexQuadTransformTerm_def,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

private lemma sumRateMerged_eq_sum_logb {M K N : ℕ}
    (net : ActiveRISNetwork M K N) (mb : MergedRISBeamforming M K N) :
    sumRateMerged net mb = ∑ k : Fin K, Real.logb 2
      (1 + ‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)‖ ^ 2 /
        userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) k) := by
  rw [sumRateMerged_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [userSINR_def]

/-- Global upper bound `surrogateSumRate net mb ρ ϖ ≤ Real.log 2 * sumRateMerged net mb`. -/
theorem lemma4_surrogateSumRate_le {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) {ρ : Fin K → ℝ} (hρ : ∀ k, -1 < ρ k) (ϖ : Fin K → ℂ) :
    surrogateSumRate net mb ρ ϖ ≤ Real.log 2 * sumRateMerged net mb := by
  rw [surrogateSumRate_eq_dualLogSumSurrogate, sumRateMerged_eq_sum_logb]
  exact Optimization.dualLogSumSurrogate_logb_two_le _ _ Finset.univ ρ ϖ
    (fun k _ ↦ userInterferencePlusNoise_pos net mb.w (risBeamformingMatrix mb.ψ) k)
    (fun k _ ↦ hρ k)

/-- Exact attainment `surrogateSumRate net mb (optAuxRatio net mb) (optAuxWeight net mb ...) =
Real.log 2 * sumRateMerged net mb`. -/
theorem lemma4_surrogateSumRate_opt {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) :
    surrogateSumRate net mb (optAuxRatio net mb) (optAuxWeight net mb (optAuxRatio net mb)) =
      Real.log 2 * sumRateMerged net mb := by
  rw [surrogateSumRate_eq_dualLogSumSurrogate, sumRateMerged_eq_sum_logb]
  have hopt := Optimization.dualLogSumSurrogate_logb_two_opt
    (fun k ↦ dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k))
    (fun k ↦ userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) k) Finset.univ
    (fun k _ ↦ userInterferencePlusNoise_pos net mb.w (risBeamformingMatrix mb.ψ) k)
  simpa only [optAuxRatio_def, userSINR_def, optAuxWeight_def] using hopt

/-- Equivalence of global maximizers between $\mathcal{P}_o$ and $\mathcal{P}_1$. -/
theorem lemma4_equiv_problem_opt_iff {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (bf : ActiveRISBeamforming M K N) :
    (IsFeasibleOriginal net bf ∧
        ∀ bf' : ActiveRISBeamforming M K N,
          IsFeasibleOriginal net bf' → sumRate net bf' ≤ sumRate net bf) ↔
      (IsFeasibleMerged net bf.toMerged ∧
        ∀ (mb' : MergedRISBeamforming M K N) (ρ' : Fin K → ℝ) (ϖ' : Fin K → ℂ),
          IsFeasibleMerged net mb' → (∀ k, -1 < ρ' k) →
          surrogateSumRate net mb' ρ' ϖ' ≤
            surrogateSumRate net bf.toMerged (optAuxRatio net bf.toMerged)
              (optAuxWeight net bf.toMerged (optAuxRatio net bf.toMerged))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨(isFeasibleOriginal_iff_isFeasibleMerged net bf).mp hfeas,
      fun mb' ρ' ϖ' hmb' hρ' ↦ ?_⟩
    have hrate : sumRateMerged net mb' ≤ sumRateMerged net bf.toMerged := by
      have h := hopt (fromMerged mb') (by
        rw [isFeasibleOriginal_iff_isFeasibleMerged, toMerged_fromMerged]; exact hmb')
      rwa [sumRate_eq_sumRateMerged, toMerged_fromMerged, sumRate_eq_sumRateMerged] at h
    calc surrogateSumRate net mb' ρ' ϖ'
        ≤ Real.log 2 * sumRateMerged net mb' := lemma4_surrogateSumRate_le net mb' hρ' ϖ'
      _ ≤ Real.log 2 * sumRateMerged net bf.toMerged := mul_le_mul_of_nonneg_left hrate hlog2.le
      _ = _ := (lemma4_surrogateSumRate_opt net bf.toMerged).symm
  · rintro ⟨hfeasM, hoptM⟩
    refine ⟨(isFeasibleOriginal_iff_isFeasibleMerged net bf).mpr hfeasM, fun bf' hbf' ↦ ?_⟩
    have hle := hoptM bf'.toMerged (optAuxRatio net bf'.toMerged)
      (optAuxWeight net bf'.toMerged (optAuxRatio net bf'.toMerged))
      ((isFeasibleOriginal_iff_isFeasibleMerged net bf').mp hbf')
      (optAuxRatio_gt_neg_one net bf'.toMerged)
    rw [lemma4_surrogateSumRate_opt, lemma4_surrogateSumRate_opt,
      ← sumRate_eq_sumRateMerged, ← sumRate_eq_sumRateMerged] at hle
    exact le_of_mul_le_mul_left hle hlog2

/-! ### Optimal Auxiliary Updates $\bm{\rho}^{\mathrm{opt}}$ and $\bm{\varpi}^{\mathrm{opt}}$ -/

/-- Closed-form optimal auxiliary variable update $\bm{\rho}^{\mathrm{opt}}$. -/
def optRho {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ϖ : Fin K → ℂ) : Fin K → ℝ :=
  fun k ↦ Optimization.optDualAuxVar
    (star (ϖ k) * dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)).re

/-- Definitional unfolding of `optRho`. -/
theorem optRho_def {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ϖ : Fin K → ℂ) :
    optRho net mb ϖ = fun k ↦ Optimization.optDualAuxVar
      (star (ϖ k) * dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)).re :=
  rfl

@[simp, grind =]
theorem optRho_apply {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ϖ : Fin K → ℂ) (k : Fin K) :
    optRho net mb ϖ k = Optimization.optDualAuxVar
      (star (ϖ k) * dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)).re :=
  rfl

/-- Strict lower bound `-1 < optRho net mb ϖ k` for all `k`. -/
theorem optRho_gt_neg_one {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ϖ : Fin K → ℂ) : ∀ k, -1 < optRho net mb ϖ k :=
  fun _ ↦ Optimization.optDualAuxVar_gt_neg_one _

/-- Nonnegativity `0 ≤ optRho net mb ϖ k` when `0 ≤ Re(ϖ_k^* \bar{h}_k^H w_k)`. -/
theorem optRho_nonneg_of_nonneg {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ϖ : Fin K → ℂ)
    (h : ∀ k, 0 ≤ (star (ϖ k) *
      dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)).re) :
    ∀ k, 0 ≤ optRho net mb ϖ k :=
  fun k ↦ Optimization.optDualAuxVar_nonneg_of_nonneg (h k)

private def rhoSliceTerm {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ϖ : Fin K → ℂ) (k : Fin K) (r : ℝ) : ℝ :=
  Real.log (1 + r) - r + 2 * Real.sqrt (1 + r) *
    (star (ϖ k) * dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)).re

private lemma surrogateSumRate_eq_rhoSlice {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ρ : Fin K → ℝ) (ϖ : Fin K → ℂ) :
    surrogateSumRate net mb ρ ϖ = (∑ k : Fin K, rhoSliceTerm net mb ϖ k (ρ k)) -
      ∑ k : Fin K, ‖ϖ k‖ ^ 2 * ((∑ j : Fin K,
        ‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w j)‖ ^ 2) +
        risNoiseGainSq net (risBeamformingMatrix mb.ψ) k * net.σvSq + net.σSq) := by
  rw [surrogateSumRate_def]
  simp_rw [surrogateTerm_def, rhoSliceTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Global optimality of `optRho net mb ϖ` for maximizing `surrogateSumRate net mb ρ ϖ`. -/
theorem surrogateSumRate_le_optRho {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) {ρ : Fin K → ℝ} (hρ : ∀ k, -1 < ρ k) (ϖ : Fin K → ℂ) :
    surrogateSumRate net mb ρ ϖ ≤ surrogateSumRate net mb (optRho net mb ϖ) ϖ := by
  rw [surrogateSumRate_eq_rhoSlice, surrogateSumRate_eq_rhoSlice]
  exact sub_le_sub_right
    (Finset.sum_le_sum fun k _ ↦ Optimization.log_sub_add_two_sqrt_le _ (hρ k)) _

/-- Uniqueness of `optRho net mb ϖ` as the maximizer of `surrogateSumRate net mb ρ ϖ`. -/
theorem surrogateSumRate_eq_optRho_iff {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) {ρ : Fin K → ℝ} (hρ : ∀ k, -1 < ρ k) (ϖ : Fin K → ℂ) :
    surrogateSumRate net mb ρ ϖ = surrogateSumRate net mb (optRho net mb ϖ) ϖ ↔
      ρ = optRho net mb ϖ := by
  rw [surrogateSumRate_eq_rhoSlice, surrogateSumRate_eq_rhoSlice, sub_left_inj]
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      rhoSliceTerm net mb ϖ k (ρ k) ≤ rhoSliceTerm net mb ϖ k (optRho net mb ϖ k) :=
    fun k _ ↦ Optimization.log_sub_add_two_sqrt_le _ (hρ k)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  exact ⟨fun h ↦ funext fun k ↦
    (Optimization.log_sub_add_two_sqrt_eq_iff _ (hρ k)).mp (h k (Finset.mem_univ k)),
    by rintro rfl _ _; rfl⟩

private lemma surrogateTerm_eq_quadTransform {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) (ρk : ℝ) (ϖk : ℂ) (k : Fin K) :
    surrogateTerm net mb ρk ϖk k = Optimization.complexQuadTransformTerm
      (dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k))
      (userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) k) ρk ϖk := by
  rw [surrogateTerm_eq_interferencePlusNoise, Optimization.complexQuadTransformTerm_def]

/-- Global optimality of `optAuxWeight net mb ρ` for maximizing `surrogateSumRate net mb ρ ϖ`. -/
theorem surrogateSumRate_le_optVarpi {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) {ρ : Fin K → ℝ} (hρ : ∀ k, -1 < ρ k) (ϖ : Fin K → ℂ) :
    surrogateSumRate net mb ρ ϖ ≤ surrogateSumRate net mb ρ (optAuxWeight net mb ρ) := by
  rw [surrogateSumRate_def, surrogateSumRate_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [surrogateTerm_eq_quadTransform, surrogateTerm_eq_quadTransform, optAuxWeight_apply]
  exact Optimization.complexQuadTransformTerm_le
    (userInterferencePlusNoise_pos net mb.w (risBeamformingMatrix mb.ψ) k) (hρ k)

/-- Uniqueness of `optAuxWeight net mb ρ` as the maximizer of `surrogateSumRate net mb ρ ϖ`. -/
theorem surrogateSumRate_eq_optVarpi_iff {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) {ρ : Fin K → ℝ} (hρ : ∀ k, -1 < ρ k) (ϖ : Fin K → ℂ) :
    surrogateSumRate net mb ρ ϖ = surrogateSumRate net mb ρ (optAuxWeight net mb ρ) ↔
      ϖ = optAuxWeight net mb ρ := by
  rw [surrogateSumRate_def, surrogateSumRate_def, add_right_inj]
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      surrogateTerm net mb (ρ k) (ϖ k) k ≤
        surrogateTerm net mb (ρ k) (optAuxWeight net mb ρ k) k := fun k _ ↦ by
    rw [surrogateTerm_eq_quadTransform, surrogateTerm_eq_quadTransform, optAuxWeight_apply]
    exact Optimization.complexQuadTransformTerm_le
      (userInterferencePlusNoise_pos net mb.w (risBeamformingMatrix mb.ψ) k) (hρ k)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun h ↦ funext fun k ↦ ?_, by rintro rfl _ _; rfl⟩
  have hk := h k (Finset.mem_univ k)
  rw [surrogateTerm_eq_quadTransform, surrogateTerm_eq_quadTransform, optAuxWeight_apply] at hk
  exact (Optimization.complexQuadTransformTerm_eq_opt_iff
    (userInterferencePlusNoise_pos net mb.w (risBeamformingMatrix mb.ψ) k) (hρ k)).mp hk

/-- Fixed-point consistency: `(optAuxRatio net mb, optAuxWeight net mb (optAuxRatio net mb))`
satisfies the closed-form `optRho` optimality equation. -/
theorem optRho_optAuxWeight_optAuxRatio {M K N : ℕ} (net : ActiveRISNetwork M K N)
    (mb : MergedRISBeamforming M K N) :
    optRho net mb (optAuxWeight net mb (optAuxRatio net mb)) = optAuxRatio net mb := by
  set ρStar := optAuxRatio net mb
  set ϖStar := optAuxWeight net mb ρStar
  have hle1 := surrogateSumRate_le_optRho net mb (optAuxRatio_gt_neg_one net mb) ϖStar
  have hle2 : surrogateSumRate net mb (optRho net mb ϖStar) ϖStar ≤
      surrogateSumRate net mb ρStar ϖStar := by
    rw [lemma4_surrogateSumRate_opt]
    exact lemma4_surrogateSumRate_le net mb (optRho_gt_neg_one net mb ϖStar) ϖStar
  exact ((surrogateSumRate_eq_optRho_iff net mb (optAuxRatio_gt_neg_one net mb) ϖStar).mp
    (le_antisymm hle1 hle2)).symm

/-- Converse projection of global maximizers from $\mathcal{P}_1$ to $\mathcal{P}_o$: if
`(mb, ρ, ϖ)` globally maximizes `surrogateSumRate` over all feasible `(mb', ρ', ϖ')` with
`ρ' > -1`, then `ρ = optAuxRatio net mb`, `ϖ = optAuxWeight net mb ρ`, and `fromMerged mb`
globally maximizes `sumRate` for $\mathcal{P}_o$. -/
theorem lemma4_fromMerged_opt_of_surrogate_opt {M K N : ℕ} (net : ActiveRISNetwork M K N)
    {mb : MergedRISBeamforming M K N} {ρ : Fin K → ℝ} {ϖ : Fin K → ℂ}
    (hfeas : IsFeasibleMerged net mb) (hρ : ∀ k, -1 < ρ k)
    (hopt : ∀ (mb' : MergedRISBeamforming M K N) (ρ' : Fin K → ℝ) (ϖ' : Fin K → ℂ),
      IsFeasibleMerged net mb' → (∀ k, -1 < ρ' k) →
      surrogateSumRate net mb' ρ' ϖ' ≤ surrogateSumRate net mb ρ ϖ) :
    ρ = optAuxRatio net mb ∧
      ϖ = optAuxWeight net mb ρ ∧
      surrogateSumRate net mb ρ ϖ = Real.log 2 * sumRate net (fromMerged mb) ∧
      IsFeasibleOriginal net (fromMerged mb) ∧
      ∀ bf' : ActiveRISBeamforming M K N,
        IsFeasibleOriginal net bf' → sumRate net bf' ≤ sumRate net (fromMerged mb) := by
  have hle_top := lemma4_surrogateSumRate_le net mb hρ ϖ
  have hge_top : Real.log 2 * sumRateMerged net mb ≤ surrogateSumRate net mb ρ ϖ := by
    rw [← lemma4_surrogateSumRate_opt net mb]
    exact hopt mb (optAuxRatio net mb) (optAuxWeight net mb (optAuxRatio net mb)) hfeas
      (optAuxRatio_gt_neg_one net mb)
  have heq_top : surrogateSumRate net mb ρ ϖ = Real.log 2 * sumRateMerged net mb :=
    le_antisymm hle_top hge_top
  have hϖ_eq : ϖ = optAuxWeight net mb ρ := by
    refine (surrogateSumRate_eq_optVarpi_iff net mb hρ ϖ).mp (le_antisymm ?_ ?_)
    · exact surrogateSumRate_le_optVarpi net mb hρ ϖ
    · rw [heq_top]
      exact lemma4_surrogateSumRate_le net mb hρ (optAuxWeight net mb ρ)
  have hρ_eq : ρ = optAuxRatio net mb := by
    ext k
    set ak := ‖dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) k) (mb.w k)‖ ^ 2
    set bk := userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) k
    have hval : surrogateTerm net mb (ρ k) (ϖ k) k =
        (1 + ρ k) * ak / (ak + bk) := by
      rw [surrogateTerm_eq_quadTransform, hϖ_eq, optAuxWeight_apply]
      exact Optimization.complexQuadTransformTerm_optQuadWeight
        (userInterferencePlusNoise_pos net mb.w (risBeamformingMatrix mb.ψ) k) (hρ k)
    have hbk : 0 < bk := userInterferencePlusNoise_pos net mb.w (risBeamformingMatrix mb.ψ) k
    have h1ρk : 0 < 1 + ρ k := by linarith [hρ k]
    have hdenk : 0 < ak + bk := by positivity
    have huk : 0 < (1 + ρ k) * bk / (ak + bk) := by positivity
    have hterm_le : ∀ j : Fin K,
        Real.log (1 + ρ j) - ρ j + surrogateTerm net mb (ρ j) (ϖ j) j ≤
          Real.log (1 + optAuxRatio net mb j) := fun j ↦ by
      rw [optAuxRatio_apply, userSINR_def]
      have h1 := Optimization.dualLogSumSurrogate_le
        (fun i ↦ dotProduct (equivChannelConj net (risBeamformingMatrix mb.ψ) i) (mb.w i))
        (fun i ↦ userInterferencePlusNoise net mb.w (risBeamformingMatrix mb.ψ) i)
        {j} ρ ϖ (fun i _ ↦ userInterferencePlusNoise_pos net mb.w (risBeamformingMatrix mb.ψ) i)
        (fun i _ ↦ hρ i)
      simpa only [Optimization.dualLogSumSurrogate_def, Finset.sum_singleton,
        surrogateTerm_eq_quadTransform] using h1
    have hsum_eq :
        (∑ j : Fin K, (Real.log (1 + ρ j) - ρ j + surrogateTerm net mb (ρ j) (ϖ j) j)) =
          ∑ j : Fin K, Real.log (1 + optAuxRatio net mb j) := by
      have hlhs :
          (∑ j : Fin K, (Real.log (1 + ρ j) - ρ j + surrogateTerm net mb (ρ j) (ϖ j) j)) =
            surrogateSumRate net mb ρ ϖ := by
        rw [surrogateSumRate_def]; simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hrhs :
          (∑ j : Fin K, Real.log (1 + optAuxRatio net mb j)) =
            Real.log 2 * sumRateMerged net mb := by
        rw [sumRateMerged_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [optAuxRatio_apply, Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
      rw [hlhs, hrhs, heq_top]
    have hk_eq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j).mp hsum_eq k
      (Finset.mem_univ k)
    rw [hval, optAuxRatio_apply, userSINR_def] at hk_eq
    change Real.log (1 + ρ k) - ρ k + (1 + ρ k) * ak / (ak + bk) =
      Real.log (1 + ak / bk) at hk_eq
    have hargk : 0 < 1 + ak / bk := by positivity
    have hdiv_eq : (1 + ρ k) / (1 + ak / bk) = (1 + ρ k) * bk / (ak + bk) := by
      rw [div_eq_div_iff hargk.ne' hdenk.ne']
      symm
      rw [mul_add, mul_one, mul_assoc, mul_div_cancel₀ _ hbk.ne']
      ring
    have halg : (1 + ρ k) * bk / (ak + bk) - 1 = ρ k - (1 + ρ k) * ak / (ak + bk) := by
      rw [div_sub_one hdenk.ne', eq_sub_iff_add_eq, ← add_div, div_eq_iff hdenk.ne']
      ring
    have hlog_eq : Real.log ((1 + ρ k) * bk / (ak + bk)) =
        (1 + ρ k) * bk / (ak + bk) - 1 := by
      rw [← hdiv_eq, Real.log_div h1ρk.ne' hargk.ne']
      linarith
    have hu_one : (1 + ρ k) * bk / (ak + bk) = 1 := by
      by_contra hne
      exact (Real.log_lt_sub_one_of_pos huk hne).ne hlog_eq
    have hmul_eq : (1 + ρ k) * bk = ak + bk := (div_eq_one_iff_eq hdenk.ne').mp hu_one
    have hρk_mul : ρ k * bk = ak := by linarith
    rw [optAuxRatio_apply, userSINR_def]
    exact (eq_div_iff hbk.ne').mpr hρk_mul
  have hbf_opt : IsFeasibleOriginal net (fromMerged mb) ∧
      ∀ bf' : ActiveRISBeamforming M K N,
        IsFeasibleOriginal net bf' → sumRate net bf' ≤ sumRate net (fromMerged mb) := by
    refine (lemma4_equiv_problem_opt_iff net (fromMerged mb)).mpr ?_
    rw [toMerged_fromMerged]
    refine ⟨hfeas, fun mb' ρ' ϖ' hmb' hρ' ↦ ?_⟩
    have h := hopt mb' ρ' ϖ' hmb' hρ'
    rwa [hϖ_eq, hρ_eq] at h
  refine ⟨hρ_eq, hϖ_eq, ?_, hbf_opt.1, hbf_opt.2⟩
  rw [sumRate_eq_sumRateMerged, toMerged_fromMerged, heq_top]

end Papers.arxiv_2301_00161
