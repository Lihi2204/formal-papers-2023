module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Mengyu Li, Xin Liu, Cheng Meng,
   "Sampling-based methods for multi-block optimization problems over transport polytopes",
   arXiv:2306.16763, https://arxiv.org/abs/2306.16763, DOI: https://doi.org/10.1090/mcom/3989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16763.SeralmConvergence
public import Papers.arxiv_2306_16763.SeralmCoulombModel

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Adapted S-ERALM Trajectory Disproof of Unclamped Even-Horizon Step Probability

Genuine adapted S-ERALM trajectory counterexample verified under standard Lean axioms showing that
on an instance satisfying every hypothesis of `seralm_average_residual_prob_bound` (`N = 1`,
`K = 2 ^ 20`, `tMax = 2`, positive unit-mass marginals, `HasBlockLipschitzGrad`, optimal step size
`eralmOptimalStepSize`, `HasSeralmKernelSampling` on `Feas`, `152 < m 0 + n 0`, and
`exp(√c₃) < m 0 + n 0`), raising the unclamped single-step expression to `tMax = 2` strictly
exceeds the probability that the S-ERALM average stationarity residual satisfies `0 ≤ avgRes ≤ ub`
(on the joint event `{ω ∈ Feas | ...}`, on the implication event `{ω | ω ∈ Feas → ...}`, and
unconditionally on `{ω | 0 ≤ avgRes ω ∧ avgRes ω ≤ ub}`).

## Main declarations

* `seralm_even_horizon_trajectory_counterexample`: full adapted S-ERALM trajectory disproof of the
  unclamped single-step probability base at even horizon `tMax = 2`.

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):
* Section 4, Assumption 3 and Theorem 2, & Appendix B (line 1602):
  `seralm_even_horizon_trajectory_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` Item 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace

namespace Papers.arxiv_2306_16763

private lemma exp_log_bounds_traj :
    (2 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 4 ∧ 1 / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 ∧
      Real.exp (-2) ≤ 1 / 4 ∧ Real.exp (-4) ≤ 1 / 16 ∧ Real.exp (-28) ≤ 1 / (4 : ℝ) ^ 14 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hhalf : Real.exp (1 / 2) ≤ 2 := by
    have h1 := (by norm_num : (1 / 2 : ℝ) ≤ -(1 / 2) + 1).trans (Real.add_one_le_exp (-(1 / 2)))
    have hp : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have he4 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog_lo : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_log (Real.exp_pos 1) (he4.trans_eq (by norm_num : (4 : ℝ) = 2 ^ 2))
    rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h; linarith
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hpow := pow_le_pow_left₀ zero_le_two he2 2
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one, show (2 : ℝ) ^ 2 = 4 by norm_num] at hpow
  have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hpow := pow_le_pow_left₀ zero_le_two he2 4
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one, show (2 : ℝ) ^ 4 = 16 by norm_num] at hpow
  have hexp28 : (4 : ℝ) ^ 14 ≤ Real.exp 28 := by
    have hpow := pow_le_pow_left₀ zero_le_two he2 28
    rwa [← Real.exp_nat_mul, show (28 : ℕ) * (1 : ℝ) = 28 by norm_num,
      show (2 : ℝ) ^ 28 = (4 : ℝ) ^ 14 by norm_num] at hpow
  exact ⟨he2, he4, hlog_lo, Real.log_exp 1 ▸ Real.log_le_log zero_lt_two he2,
    by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp2,
    by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp4,
    by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hexp28⟩

private lemma unclamped_step_sq_gt {K : ℕ} (hK : 1 ≤ K)
    (hlog : 0 ≤ Real.log ((K + K : ℕ) : ℝ) ∧ Real.log ((K + K : ℕ) : ℝ) ≤ 21) :
    let zeta : ℝ := Real.exp (-2 * ((K : ℝ) * (K : ℝ)) - 14)
    let p_lo : ℝ := Real.exp (-4 * ((K : ℝ) * (K : ℝ)))
    1 - p_lo <
      ((1 - 2 * Real.exp (-16 * zeta ^ 2 * (Real.log ((K + K : ℕ) : ℝ)) ^ 4 / (1 : ℝ) ^ 4)) *
        (1 - Real.exp (-2 * (2 : ℝ) ^ 2 * ((K : ℝ) * (K : ℝ))))) ^ 2 := by
  intro zeta p_lo
  obtain ⟨_, _, _, _, _, hexp_neg4, hexp_neg28⟩ := exp_log_bounds_traj
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hp_pos : 0 < p_lo := Real.exp_pos _
  have hp_le : p_lo ≤ 1 / 16 :=
    (Real.exp_le_exp.2 (by nlinarith : -4 * ((K : ℝ) * (K : ℝ)) ≤ -4)).trans hexp_neg4
  let a₁ : ℝ := 16 * zeta ^ 2 * (Real.log ((K + K : ℕ) : ℝ)) ^ 4 / (1 : ℝ) ^ 4
  let b₁ : ℝ := Real.exp (-2 * (2 : ℝ) ^ 2 * ((K : ℝ) * (K : ℝ)))
  have ha₁_le : a₁ ≤ p_lo / 16 := by
    have hzeta_sq : zeta ^ 2 = p_lo * Real.exp (-28) := by
      dsimp only [zeta, p_lo]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have he28 : zeta ^ 2 ≤ p_lo / (4 : ℝ) ^ 14 := by
      rw [hzeta_sq, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hexp_neg28 hp_pos.le
    have hlog4 : (Real.log ((K + K : ℕ) : ℝ)) ^ 4 ≤ (21 : ℝ) ^ 4 :=
      pow_le_pow_left₀ hlog.1 hlog.2 4
    have hmul : 16 * zeta ^ 2 * (Real.log ((K + K : ℕ) : ℝ)) ^ 4 ≤
        16 * (p_lo / (4 : ℝ) ^ 14) * (21 : ℝ) ^ 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left he28 (by norm_num)) hlog4
        (pow_nonneg hlog.1 4) (by positivity)
    have hdiv1 : a₁ = 16 * zeta ^ 2 * (Real.log ((K + K : ℕ) : ℝ)) ^ 4 := by
      dsimp only [a₁]; ring
    have hnum : 16 * (p_lo / (4 : ℝ) ^ 14) * (21 : ℝ) ^ 4 ≤ p_lo / 16 := by
      have hconst : (16 * (21 : ℝ) ^ 4) / (4 : ℝ) ^ 14 ≤ 1 / 16 := by norm_num
      calc 16 * (p_lo / (4 : ℝ) ^ 14) * (21 : ℝ) ^ 4
          = p_lo * ((16 * (21 : ℝ) ^ 4) / (4 : ℝ) ^ 14) := by ring
        _ ≤ p_lo * (1 / 16) := mul_le_mul_of_nonneg_left hconst hp_pos.le
        _ = p_lo / 16 := by ring
    exact hdiv1 ▸ hmul.trans hnum
  have hexp_a₁ : 1 - a₁ ≤ Real.exp (-a₁) := by linarith [Real.add_one_le_exp (-a₁)]
  have hb₁_le : b₁ ≤ p_lo / 4 := by
    have hb₁_eq : b₁ = p_lo * p_lo := by
      dsimp only [b₁, p_lo]; rw [← Real.exp_add]; congr 1; ring
    rw [hb₁_eq]; nlinarith
  have hneg_prod : 1 - (3 / 8) * p_lo < -((1 - 2 * Real.exp (-a₁)) * (1 - b₁)) := by
    have hf1 : 1 - p_lo / 8 ≤ -(1 - 2 * Real.exp (-a₁)) := by linarith
    have hf2 : 1 - p_lo / 4 ≤ 1 - b₁ := by linarith
    have hprod := mul_le_mul hf1 hf2 (by linarith) (by linarith)
    nlinarith [sq_pos_of_pos hp_pos]
  have hsq := pow_lt_pow_left₀ hneg_prod (by linarith) (by norm_num : 2 ≠ 0)
  rw [neg_sq] at hsq
  have hneg_arg : -16 * zeta ^ 2 * (Real.log ((K + K : ℕ) : ℝ)) ^ 4 / (1 : ℝ) ^ 4 = -a₁ := by
    dsimp only [a₁]; ring
  rw [hneg_arg]
  nlinarith [sq_nonneg p_lo]

private lemma diag_support_opt_and_dual {K : ℕ} (hK : 1 ≤ K) {lamHat : ℝ} (hlam : 0 < lamHat) :
    let ρ : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    let pConst : Fin K → Fin K → ℝ := fun _ _ ↦ 3 / 4
    let C_mat : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun _ ↦ (12 : ℝ)
    let I_diag : Finset (Fin K × Fin K) := Finset.univ.image fun j : Fin K ↦ (j, j)
    let Ψhat := sampledKernel (gibbsKernel C_mat lamHat) pConst I_diag
    Matrix.HasStrictSupportFeasible I_diag ρ ρ ∧
      (∀ T ∈ Matrix.sparseTransportPolytope I_diag ρ ρ, T = Matrix.diagonal ρ) ∧
      ∃ uStar vStar,
        IsMinOn (Function.uncurry (dualObj ρ ρ lamHat Ψhat)) Set.univ (uStar, vStar) ∧
        dualScalingFactor lamHat Ψhat uStar vStar ≤ 4 := by
  intro ρ pConst C_mat I_diag Ψhat
  let Chat := effectiveCost C_mat lamHat pConst I_diag
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hmem_I : ∀ j k : Fin K, (j, k) ∈ I_diag ↔ j = k := fun j k ↦ by
    simp only [I_diag, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    exact ⟨fun ⟨x, hx1, hx2⟩ ↦ hx1.symm.trans hx2, fun h ↦ ⟨j, rfl, h⟩⟩
  let D_ρ : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal ρ
  have hD_mem : D_ρ ∈ Matrix.sparseTransportPolytope I_diag ρ ρ := by
    refine Matrix.mem_sparseTransportPolytope_iff.2 ⟨fun j k ↦ ?_,
      (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun k ↦ ?_⟩, fun j k hjk ↦ ?_⟩
    · dsimp only [D_ρ, Matrix.diagonal_apply, ρ]; split_ifs <;> positivity
    · simp [D_ρ, Matrix.diagonal_apply]
    · simp [D_ρ, Matrix.diagonal_apply]
    · rw [hmem_I] at hjk; simp [D_ρ, hjk]
  have hstrict : Matrix.HasStrictSupportFeasible I_diag ρ ρ :=
    Matrix.hasStrictSupportFeasible_iff.2 ⟨D_ρ, hD_mem, fun ⟨j, k⟩ hq ↦ by
      rw [hmem_I] at hq; subst hq; simp [D_ρ, ρ, hK_pos]⟩
  have huniq : ∀ T ∈ Matrix.sparseTransportPolytope I_diag ρ ρ, T = D_ρ := fun T hT ↦ by
    obtain ⟨_, hmarg, hsupp⟩ := Matrix.mem_sparseTransportPolytope_iff.1 hT
    obtain ⟨hrow, _⟩ := (Matrix.hasMarginals_def T ρ ρ).1 hmarg
    have hoff : ∀ j k, j ≠ k → T j k = 0 := fun j k hne ↦ hsupp j k ((hmem_I j k).not.2 hne)
    ext j k
    by_cases hjk : j = k
    · subst hjk
      have hr := hrow j
      rw [Finset.sum_eq_single j (fun k' _ hk' ↦ hoff j k' hk'.symm)
        (fun h ↦ absurd (Finset.mem_univ j) h)] at hr
      simp [D_ρ, hr]
    · simp [D_ρ, hjk, hoff j k hjk]
  let s : ℝ := Real.exp (-12 / lamHat) / (3 / 4)
  have hs_pos : 0 < s := div_pos (Real.exp_pos _) (by norm_num)
  have hΨhat_diag : Ψhat = Matrix.diagonal (fun _ : Fin K ↦ s) := by
    ext j k; dsimp only [Ψhat, sampledKernel_def, Matrix.of_apply, pConst, C_mat, s]
    rw [if_congr (hmem_I j k) rfl rfl]
    by_cases hjk : j = k
    · subst hjk; simp [gibbsKernel_apply]
    · simp [hjk]
  have hΨhat_eq : Ψhat = Matrix.sparseGibbsKernel I_diag lamHat Chat :=
    sampledKernel_eq_sparseGibbsKernel_effectiveCost C_mat hlam.ne' pConst I_diag
      fun _ _ _ ↦ by norm_num [pConst]
  let uStar : Fin K → ℝ := fun _ ↦ lamHat * Real.log (1 / ((K : ℝ) * s))
  let vStar : Fin K → ℝ := fun _ ↦ 0
  have hexp_u : ∀ j : Fin K, Real.exp (uStar j / lamHat) = 1 / ((K : ℝ) * s) := fun _ ↦ by
    dsimp only [uStar]; rw [mul_div_cancel_left₀ _ hlam.ne', Real.exp_log (by positivity)]
  have hscale_D : D_ρ = primalScaling lamHat (Matrix.sparseGibbsKernel I_diag lamHat Chat)
      uStar vStar := by
    rw [← hΨhat_eq, hΨhat_diag]; ext j k
    simp only [D_ρ, primalScaling_apply, Matrix.diagonal_apply, vStar, zero_div, hexp_u]
    by_cases hjk : j = k
    · subst hjk; simp [ρ]; field_simp [hK_pos.ne', hs_pos.ne']
    · simp [hjk]
  have hgap := (primal_add_dualObj_eq_zero_iff hlam Chat uStar vStar hD_mem).2 hscale_D
  have hmin : IsMinOn (Function.uncurry (dualObj ρ ρ lamHat Ψhat)) Set.univ (uStar, vStar) :=
    isMinOn_iff.2 fun ⟨u, v⟩ _ ↦ by
      simp only [Function.uncurry_apply_pair, hΨhat_eq]
      linarith [neg_dualObj_le_primal hlam Chat u v hD_mem]
  have hΨhat_norm : ‖Ψhat‖ ≤ s := by
    rw [hΨhat_diag, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hs_pos.le).2 fun _ ↦ by simp [abs_of_pos hs_pos]
  have hsc_le : dualScalingFactor lamHat Ψhat uStar vStar ≤ 4 := by
    rw [dualScalingFactor_def]
    have hsu : ∑ j : Fin K, (Real.exp (uStar j / lamHat)) ^ 2 = (1 / ((K : ℝ) * s)) ^ 2 * K := by
      simp [hexp_u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hsv : ∑ k : Fin K, (Real.exp (vStar k / lamHat)) ^ 2 = (K : ℝ) := by
      simp [vStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hsu, hsv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hprod : 1 / ((K : ℝ) * s) * Real.sqrt K * Real.sqrt K * ‖Ψhat‖ = ‖Ψhat‖ / s := by
      rw [mul_assoc (1 / ((K : ℝ) * s)), Real.mul_self_sqrt hK_pos.le]
      field_simp [hK_pos.ne', hs_pos.ne']
    rw [hprod]
    linarith [(div_le_one hs_pos).2 hΨhat_norm]
  exact ⟨hstrict, huniq, uStar, vStar, hmin, hsc_le⟩

private lemma seralm_even_horizon_trajectory_counterexample_aux (K n_s_val : ℕ)
    (hK_eq : K = 2 ^ 20) (hns_eq : n_s_val = 3 * 2 ^ 38) :
    let m : Fin 1 → ℕ := fun _ ↦ K
    let n : Fin 1 → ℕ := fun _ ↦ K
    let ρ : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    let a : ∀ i, Fin (m i) → ℝ := fun _ ↦ ρ
    let b : ∀ i, Fin (n i) → ℝ := fun _ ↦ ρ
    let C_mat : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun _ ↦ (12 : ℝ)
    let f : BlockMatrix m n → ℝ := fun Y ↦ matInner C_mat (Y 0)
    let grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ := fun _ _ ↦ C_mat
    let L : ℝ := 1
    let fLow : ℝ := 0
    let X₀ : BlockMatrix m n := fun _ ↦ outerProd ρ ρ
    let tMax : ℕ := 2
    let lamHat : ℝ := 1 / 4096
    let gamma : ℝ := 0
    let nu : ℝ := 1
    let c1 : ℝ := 4
    let c2_hat : ℝ := 4
    let eps : ℝ := 1
    let iota : ℝ := 2
    let zeta : ℝ := Real.exp (-2 * ((K : ℝ) * (K : ℝ)) - 14)
    let n_s : Fin 1 → ℕ := fun _ ↦ n_s_val
    let c3 : ℝ := seralmSpectralConst c1 eps zeta
    let ub : ℝ := seralmUpperBound a b L (f X₀) fLow tMax lamHat gamma iota c2_hat c3 n_s
    let unclampedStepProb : Fin 1 → ℝ := fun i ↦
      (1 - 2 * Real.exp (-16 * zeta ^ 2 * (Real.log ((m i + n i : ℕ) : ℝ)) ^ 4 / eps ^ 4)) *
        (1 - Real.exp (-2 * iota ^ 2 * ((m i : ℝ) * (n i : ℝ))))
    ∃ (X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n)
      (Feas : Set (SeralmSampleSpace m n tMax)),
      0 < (1 : ℕ) ∧ (∀ i j, 0 < a i j) ∧ (∀ i k, 0 < b i k) ∧
      (∀ i, ∑ j, a i j = 1) ∧ (∀ i, ∑ k, b i k = 1) ∧
      0 < L ∧ HasBlockLipschitzGrad a b L f grad ∧
      (∀ Y ∈ multiTransportPolytope a b, fLow ≤ f Y) ∧
      0 < lamHat ∧ 0 < tMax ∧ 0 < zeta ∧ 0 < iota ∧
      IsAdaptedSeralmTrajectory a b (eralmOptimalStepSize a b L (f X₀) fLow tMax)
        tMax X₀ X Xtilde ∧
      MeasurableSet Feas ∧ 0 < (seralmMeasure m n tMax).real Feas ∧
      HasSeralmKernelSampling a b grad lamHat gamma nu c1 c2_hat eps n_s tMax X Xtilde Feas ∧
      (∀ i, 152 < m i + n i ∧
        Real.exp (Real.sqrt c3) < ((m i + n i : ℕ) : ℝ)) ∧
      (∀ ω (t : Fin tMax) i j k,
        inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)) j k = 3 / 4 ∧
        (3 / 4 : ℝ) < 1) ∧
      let avgRes : SeralmSampleSpace m n tMax → ℝ :=
        fun ω ↦ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X ω t)
      (seralmMeasure m n tMax).real {ω ∈ Feas |
        (∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat)
          (fun _ ↦ eralmOptimalStepSize a b L (f X₀) fLow tMax)
          (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
          (fun i ↦ unifSampledSupport
            (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
          (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
        0 ≤ avgRes ω ∧ avgRes ω ≤ ub} < ∏ i : Fin 1, (unclampedStepProb i) ^ tMax ∧
      (seralmMeasure m n tMax).real {ω | ω ∈ Feas →
        (∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat)
          (fun _ ↦ eralmOptimalStepSize a b L (f X₀) fLow tMax)
          (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
          (fun i ↦ unifSampledSupport
            (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
          (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
        0 ≤ avgRes ω ∧ avgRes ω ≤ ub} < ∏ i : Fin 1, (unclampedStepProb i) ^ tMax ∧
      (seralmMeasure m n tMax).real {ω | 0 ≤ avgRes ω ∧ avgRes ω ≤ ub} <
        ∏ i : Fin 1, (unclampedStepProb i) ^ tMax := by
  classical
  intro m n ρ a b C_mat f grad L fLow X₀ tMax lamHat gamma nu c1 c2_hat eps iota zeta n_s c3 ub
    unclampedStepProb
  obtain ⟨_, he4, hlog2_lo, hlog2_hi, hexp_neg2, _, _⟩ := exp_log_bounds_traj
  have hK_ge2 : 2 ≤ K := hK_eq ▸ (by norm_num : 2 ≤ 2 ^ 20)
  have hK_even : K % 2 = 0 := by rw [hK_eq]; norm_num
  have hK_r : (K : ℝ) = (2 : ℝ) ^ 20 := by rw [hK_eq, Nat.cast_pow, Nat.cast_ofNat]
  have hns_r : (n_s_val : ℝ) = 3 * (2 : ℝ) ^ 38 := by
    rw [hns_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by rw [hK_r]; positivity
  obtain ⟨hρ_nn, hρ_sum, hw_eq, hsamp_eq, hdiam_eq⟩ :=
    equimass_margin_and_sampling (K := K) (by omega)
  have hρ_pos : ∀ j : Fin K, 0 < ρ j := fun _ ↦ div_pos one_pos hK_pos
  have hC_nn : ∀ r c : Fin K, 0 ≤ C_mat r c := fun r c ↦ by
    dsimp only [C_mat, Matrix.diagonal_apply]; split_ifs <;> norm_num
  have hLip : HasBlockLipschitzGrad a b L f grad := by
    refine ⟨zero_le_one, fun Y _ ↦ ?_, fun i Y _ Y' _ ↦ ?_⟩
    · let G : BlockMatrix m n := fun _ ↦ C_mat
      have hfun : f ∘ (blockEquivEuclidean (m := m) (n := n)).symm =
          ⇑(innerSL ℝ (blockEquivEuclidean G)) := by
        ext z
        simp only [Function.comp_apply, innerSL_apply_apply]
        have h := inner_blockEquivEuclidean G ((blockEquivEuclidean (m := m) (n := n)).symm z)
        rw [LinearEquiv.apply_symm_apply] at h
        rw [h, blockInner_def, Fin.sum_univ_one]
      rw [hfun]; exact (innerSL ℝ (blockEquivEuclidean G)).hasFDerivAt
    · dsimp only [grad, L]; rw [sub_self, matNorm_zero, one_mul]; exact blockNorm_nonneg _
  have hfLow : ∀ Y ∈ multiTransportPolytope a b, fLow ≤ f Y := fun Y hY ↦
    Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦
      mul_nonneg (hC_nn r c) ((mem_transportPolytope_iff.1 (hY 0)).1 r c)
  have hsqrt_K : Real.sqrt (K : ℝ) = (2 : ℝ) ^ 10 := by
    rw [hK_r, show ((2 : ℝ) ^ 20) = ((2 : ℝ) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hdBar : maxDiamBound a b = 1 / (2 : ℝ) ^ 10 := by
    have hle : maxDiamBound a b ≤ diamBound ρ ρ :=
      (maxDiamBound_le_iff (diamBound_nonneg ρ ρ)).2 fun _ ↦ le_rfl
    have hge : diamBound ρ ρ ≤ maxDiamBound a b := diamBound_le_maxDiamBound a b 0
    rw [le_antisymm hle hge, hdiam_eq, hsqrt_K]
  have hfX₀ : f X₀ = 12 / (2 : ℝ) ^ 20 := by
    have hrow : ∀ j : Fin K, ∑ k : Fin K, C_mat j k * outerProd ρ ρ j k =
        12 * ((1 / (K : ℝ)) * (1 / (K : ℝ))) := fun j ↦ by
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [C_mat, hk.symm])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [C_mat, outerProd_apply, ρ]
    change ∑ j : Fin K, ∑ k : Fin K, C_mat j k * outerProd ρ ρ j k = _
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK_r]
    ring
  have halpha_eq : eralmOptimalStepSize a b L (f X₀) fLow tMax = 1 := by
    rw [eralmOptimalStepSize_def, hdBar, hfX₀]
    dsimp only [L, fLow, tMax]
    rw [Nat.cast_one, Real.sqrt_one, Nat.cast_ofNat,
      show (12 / (2 : ℝ) ^ 20 - 0) / (2 * 1 * 1 * (2 * 1 + 1) * 2) =
        (1 / (2 : ℝ) ^ 10) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    norm_num
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) hlog2_lo
  have h2K_r : ((K + K : ℕ) : ℝ) = (2 : ℝ) ^ 21 := by rw [Nat.cast_add, hK_r]; norm_num
  have hlog2K_eq : Real.log ((K + K : ℕ) : ℝ) = 21 * Real.log 2 := by
    rw [h2K_r, Real.log_pow, Nat.cast_ofNat]
  have hns_lb : 8 * ((K + K : ℕ) : ℝ) ^ (1 - 2 * nu) *
      (Real.log ((K + K : ℕ) : ℝ)) ^ 4 /
      ((1 - gamma) * minMarginWeight ρ ρ * (Real.log (1 + eps)) ^ 4) ≤ (n_s_val : ℝ) := by
    rw [hw_eq, hlog2K_eq, h2K_r]; dsimp only [nu, gamma, eps]
    rw [show (1 + 1 : ℝ) = 2 by norm_num, show (1 - 2 * (1 : ℝ)) = -1 by norm_num,
      Real.rpow_neg_one, hK_r, hns_r]
    field_simp [hlog2_pos.ne']; norm_num
  let pConst : Fin K → Fin K → ℝ := fun _ _ ↦ 3 / 4
  have hp_eq : ∀ M : Matrix (Fin K) (Fin K) ℝ,
      inclusionProb n_s_val (samplingProb gamma ρ ρ M) = pConst := fun M ↦ by
    ext j k; dsimp only [gamma, pConst]
    rw [inclusionProb_def, hsamp_eq, hns_r, hK_r]; norm_num
  have hlam_pos : 0 < lamHat := by norm_num [lamHat]
  have hΨ_op : ((K + K : ℕ) : ℝ) ^ nu / c1 ≤ ‖gibbsKernel C_mat lamHat‖ := by
    let Ψ := gibbsKernel C_mat lamHat
    let u : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let z : EuclideanSpace ℝ (Fin K) := (EuclideanSpace.equiv (Fin K) ℝ).symm (Ψ *ᵥ u.ofLp)
    have hu_sq : ‖u‖ ^ 2 = (K : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hz_le : ‖z‖ ^ 2 ≤ ‖Ψ‖ ^ 2 * (K : ℝ) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg z) (Matrix.l2_opNorm_mulVec Ψ u) 2
      rwa [mul_pow, hu_sq] at h1
    have hz_row : ∀ r : Fin K, (K : ℝ) / 2 ≤ z.ofLp r := fun r ↦ by
      simp only [z, PiLp.coe_symm_continuousLinearEquiv, Matrix.mulVec, dotProduct, u, mul_one]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have herr : ∑ c ∈ Finset.univ.erase r, Ψ r c = (K : ℝ) - 1 := by
        have h1 : ∀ c ∈ Finset.univ.erase r, Ψ r c = 1 := fun c hc ↦ by
          have hne : r ≠ c := (Finset.ne_of_mem_erase hc).symm
          simp [Ψ, gibbsKernel_apply, C_mat, hne]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      have hdiag_pos : 0 < Ψ r r := by simp [Ψ, gibbsKernel_apply, Real.exp_pos]
      rw [herr]; linarith [show (2 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK_ge2]
    have hz_ge : (K : ℝ) * ((K : ℝ) / 2) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine (le_of_eq ?_).trans (Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin K ↦ ((K : ℝ) / 2) ^ 2) fun r _ ↦ ?_)
      · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · simpa [sq] using pow_le_pow_left₀ (by positivity) (hz_row r) 2
    have hΨ_ge : (K : ℝ) / 2 ≤ ‖Ψ‖ := le_of_sq_le_sq (by nlinarith) (norm_nonneg Ψ)
    dsimp only [nu, c1]; rw [Nat.cast_add, Real.rpow_one]
    exact (by ring : ((K : ℝ) + (K : ℝ)) / 4 = (K : ℝ) / 2).le.trans hΨ_ge
  let solveBlock (S : Finset (Fin K × Fin K)) : Matrix (Fin K) (Fin K) ℝ :=
    if (Matrix.sparseTransportPolytope S ρ ρ).Nonempty then
      Matrix.sparseEntropicOpt S lamHat ρ ρ (effectiveCost C_mat lamHat pConst S)
    else outerProd ρ ρ
  have hsolve_mem : ∀ S, solveBlock S ∈ transportPolytope ρ ρ := fun S ↦ by
    dsimp only [solveBlock]; split_ifs with hne
    · exact sparseTransportPolytope_subset_transportPolytope S ρ ρ
        (Matrix.sparseEntropicOpt_mem hlam_pos hne _)
    · exact outerProd_mem_transportPolytope hρ_nn hρ_nn hρ_sum hρ_sum
  let Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n :=
    fun ω s _ ↦ if hs : s < tMax then solveBlock (unifSampledSupport pConst (ω ⟨s, hs⟩ 0))
      else outerProd ρ ρ
  let X : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n :=
    fun ω ↦ Nat.rec X₀ fun s prev ↦
      if s < tMax then fun i ↦ (1 - (1 : ℝ)) • prev i + (1 : ℝ) • Xtilde ω s i else prev
  have hX₀_mem : X₀ ∈ multiTransportPolytope a b :=
    fun _ ↦ outerProd_mem_transportPolytope hρ_nn hρ_nn hρ_sum hρ_sum
  have htraj1 : IsAdaptedSeralmTrajectory a b 1 tMax X₀ X Xtilde := by
    refine ⟨zero_lt_one, le_rfl, hX₀_mem, fun _ ↦ rfl, fun ω t _ ↦ ?_, fun ω t i ↦ ?_,
      fun t i j k ↦ ?_, fun t i ω₁ ω₂ hω ↦ ?_⟩
    · dsimp only [Xtilde]; simp only [t.isLt, ↓reduceDIte]; exact hsolve_mem _
    · change (if t.val < tMax then fun l ↦ (1 - (1 : ℝ)) • X ω t.val l + (1 : ℝ) • Xtilde ω t.val l
        else X ω t.val) i = _; simp [t.isLt]
    · intro U _
      let g : Finset (Fin K × Fin K) → ℝ := fun S ↦ solveBlock S j k
      let _ : DecidablePred fun S : Finset (Fin K × Fin K) ↦ g S ∈ U := Classical.decPred _
      have hpre : (fun ω : SeralmSampleSpace m n tMax ↦ Xtilde ω t.val i j k) ⁻¹' U =
          ⋃ S ∈ (Finset.univ : Finset (Finset (Fin K × Fin K))).filter (fun S ↦ g S ∈ U),
            {ω | unifSampledSupport pConst (ω t 0) = S} := by
        ext ω; dsimp only [Xtilde, g]
        simp only [t.isLt, ↓reduceDIte, Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, exists_prop]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hU, hS⟩ ↦ hS ▸ hU⟩
      rw [hpre]
      exact Finset.measurableSet_biUnion _ fun S _ ↦
        (measurableSet_unifSampledSupport_pred pConst (· = S)).preimage
          ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply t))
    · have h0 : ω₁ t 0 = ω₂ t 0 := hω t 0 (Or.inr ⟨rfl, Fin.zero_le i⟩)
      dsimp only [Xtilde]; simp [t.isLt, h0]
  have htraj : IsAdaptedSeralmTrajectory a b (eralmOptimalStepSize a b L (f X₀) fLow tMax)
      tMax X₀ X Xtilde := halpha_eq.symm ▸ htraj1
  let E_f (t : Fin tMax) (ω : SeralmSampleSpace m n tMax) : Prop :=
    let I := unifSampledSupport pConst (ω t 0)
    let Ψhat := sampledKernel (gibbsKernel C_mat lamHat) pConst I
    Matrix.HasStrictSupportFeasible I ρ ρ ∧ ∃ uStar vStar,
      IsMinOn (Function.uncurry (dualObj ρ ρ lamHat Ψhat)) Set.univ (uStar, vStar) ∧
      dualScalingFactor lamHat Ψhat uStar vStar ≤ c2_hat
  let Feas : Set (SeralmSampleSpace m n tMax) := {ω | ∀ t : Fin tMax, E_f t ω}
  have hFeas_meas : MeasurableSet Feas := by
    rw [show Feas = ⋂ t : Fin tMax, {ω | E_f t ω} by ext ω; simp [Feas]]
    refine MeasurableSet.iInter fun t ↦ ?_
    let P_pred : Finset (Fin K × Fin K) → Prop := fun I ↦
      let Ψhat := sampledKernel (gibbsKernel C_mat lamHat) pConst I
      Matrix.HasStrictSupportFeasible I ρ ρ ∧ ∃ uStar vStar,
        IsMinOn (Function.uncurry (dualObj ρ ρ lamHat Ψhat)) Set.univ (uStar, vStar) ∧
        dualScalingFactor lamHat Ψhat uStar vStar ≤ c2_hat
    exact (measurableSet_unifSampledSupport_pred pConst P_pred).preimage
      ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply t))
  have hsamp : HasSeralmKernelSampling a b grad lamHat gamma nu c1 c2_hat eps n_s
      tMax X Xtilde Feas := by
    refine ⟨⟨by norm_num [nu], le_rfl⟩, by norm_num [c1], by norm_num [c2_hat],
      ⟨le_rfl, by norm_num [gamma]⟩, by norm_num [eps],
      fun _ ↦ by rw [hw_eq]; positivity, fun ω t i ↦ ?_, fun _ ↦ hns_lb, fun ω hF t i ↦ ?_⟩
    · refine ⟨hC_nn, hΨ_op, fun j k ↦ ?_⟩
      dsimp only [gamma, a, b, n_s]; rw [hsamp_eq, hns_r, hK_r]; norm_num
    · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
      obtain ⟨hstrict, uStar, vStar, hmin, hsc⟩ := hF t
      obtain ⟨Q_feas, hQ_mem, _⟩ := Matrix.hasStrictSupportFeasible_iff.1 hstrict
      have hne : (Matrix.sparseTransportPolytope
          (unifSampledSupport pConst (ω t 0)) ρ ρ).Nonempty := ⟨Q_feas, hQ_mem⟩
      have hXt_eq : Xtilde ω t.val 0 = Matrix.sparseEntropicOpt
          (unifSampledSupport pConst (ω t 0)) lamHat ρ ρ
          (effectiveCost C_mat lamHat pConst (unifSampledSupport pConst (ω t 0))) := by
        dsimp only [Xtilde, solveBlock]; simp [t.isLt, hne]
      have hopt_mem := Matrix.sparseEntropicOpt_mem hlam_pos hne
        (effectiveCost C_mat lamHat pConst (unifSampledSupport pConst (ω t 0)))
      have hopt_min := (eq_sparseEntropicOpt_iff_isMinOn_negEntropy hlam_pos hne _ hopt_mem).1 rfl
      dsimp only [grad, a, b, n_s]; rw [hp_eq, hXt_eq]
      exact ⟨hopt_mem, hopt_min, uStar, vStar, hmin, hsc⟩
  have hzeta_pos : 0 < zeta := Real.exp_pos _
  have hzeta_le1 : zeta ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hK_pos.le hK_pos.le])
  have hc3_le12 : c3 ≤ 12 := by
    have hlog2_sq : (Real.log 2) ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ hlog2_pos.le hlog2_hi 2).trans_eq (one_pow 2)
    dsimp only [c3]; rw [seralmSpectralConst_def]; dsimp only [c1, eps]
    rw [show (1 + 1 : ℝ) = 2 by norm_num]
    calc 4 * (2 + zeta) * (Real.log 2) ^ 2 ≤ 12 * 1 :=
          mul_le_mul (by linarith) hlog2_sq (sq_nonneg _) (by norm_num)
      _ = 12 := mul_one 12
  have hc3_nn : 0 ≤ c3 :=
    (seralmSpectralConst_pos (by norm_num [c1]) (by norm_num [eps]) hzeta_pos.le).le
  have hdim : ∀ i : Fin 1, 152 < m i + n i ∧
      Real.exp (Real.sqrt c3) < ((m i + n i : ℕ) : ℝ) := fun _ ↦ by
    refine ⟨by dsimp only [m, n]; omega, ?_⟩
    have hsqrt_le4 : Real.sqrt c3 ≤ 4 :=
      (Real.sqrt_le_sqrt (hc3_le12.trans (by norm_num : (12 : ℝ) ≤ 4 ^ 2))).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hexp4_le : Real.exp 4 ≤ 256 := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos 1).le he4 4
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one, show (4 : ℝ) ^ 4 = 256 by norm_num] at hpow
    dsimp only [m, n]; rw [h2K_r]
    exact (Real.exp_le_exp.2 hsqrt_le4).trans_lt (hexp4_le.trans_lt (by norm_num))
  have hub_lt2 : ub < 2 := by
    dsimp only [ub]; rw [seralmUpperBound_def]
    have ht1 : 2 * maxDiamBound a b * (2 * ((1 : ℕ) : ℝ) + 1) *
        Real.sqrt (L * (f X₀ - fLow) / (tMax : ℝ)) < 1 := by
      rw [hdBar, hfX₀]; dsimp only [L, fLow, tMax]
      have hsq : Real.sqrt (1 * (12 / (2 : ℝ) ^ 20 - 0) / (2 : ℕ)) ≤ 3 / (2 : ℝ) ^ 10 :=
        (Real.sqrt_le_sqrt (by norm_num)).trans_eq
          ((by ring : (3 / (2 : ℝ) ^ 10) ^ 2 = 9 / (2 : ℝ) ^ 20) ▸ Real.sqrt_sq (by positivity))
      linarith
    have hhBar_le : maxNegEntropyOuterProd a b ≤ 41 := by
      have hcell : ∀ j k : Fin K, outerProd ρ ρ j k = 1 / (2 : ℝ) ^ 40 := fun _ _ ↦ by
        simp [outerProd_apply, ρ, hK_r]; ring
      have hlog_inv : Real.log (1 / (2 : ℝ) ^ 40) = -40 * Real.log 2 := by
        rw [one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat]; ring
      have hent : -negEntropy (outerProd ρ ρ) = 1 + 40 * Real.log 2 := by
        rw [negEntropy_def]; simp only [hcell, hlog_inv, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, hK_r]; ring
      simp only [maxNegEntropyOuterProd_def, Nat.zero_lt_one, ↓reduceDIte]
      have hfold : Finset.univ.fold max (-negEntropy (outerProd (a 0) (b 0)))
          (fun i : Fin 1 ↦ -negEntropy (outerProd (a i) (b i))) ≤ 1 + 40 * Real.log 2 := by
        rw [Finset.fold_max_le]; exact ⟨hent.le, fun _ _ ↦ hent.le⟩
      linarith
    have ht3 : maxDiamBound a b *
        (∑ i : Fin 1, Real.sqrt ((n_s i : ℝ) + iota * ((m i : ℝ) * (n i : ℝ))) *
          Real.log (1 / ((1 - gamma) * minMarginWeight (a i) (b i) * (n_s i : ℝ)))) ≤ 2048 := by
      rw [Fin.sum_univ_one, hdBar]; dsimp only [n_s, iota, m, n, gamma, a, b]
      rw [hw_eq, hns_r, hK_r]
      have hlog43 : Real.log (1 / ((1 - 0) * (1 / ((2 : ℝ) ^ 20 * (2 : ℝ) ^ 20)) *
          (3 * (2 : ℝ) ^ 38))) ≤ 1 := by
        rw [show (1 / ((1 - 0) * (1 / ((2 : ℝ) ^ 20 * (2 : ℝ) ^ 20)) *
          (3 * (2 : ℝ) ^ 38)) : ℝ) = 4 / 3 by norm_num]
        exact (Real.log_le_log (by norm_num) (by norm_num : (4 / 3 : ℝ) ≤ 2)).trans hlog2_hi
      have hlog43_nn : 0 ≤ Real.log (1 / ((1 - 0) * (1 / ((2 : ℝ) ^ 20 * (2 : ℝ) ^ 20)) *
          (3 * (2 : ℝ) ^ 38))) :=
        Real.log_nonneg (by norm_num)
      have hsq_ns : Real.sqrt (3 * (2 : ℝ) ^ 38 + 2 * ((2 : ℝ) ^ 20 * (2 : ℝ) ^ 20)) ≤
          (2 : ℝ) ^ 21 :=
        (Real.sqrt_le_sqrt (by norm_num : 3 * (2 : ℝ) ^ 38 + 2 * ((2 : ℝ) ^ 20 * (2 : ℝ) ^ 20) ≤
          ((2 : ℝ) ^ 21) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
      have hmul := mul_le_mul hsq_ns hlog43 hlog43_nn (by positivity)
      linarith
    have ht4 : ∑ i : Fin 1, (c2_hat * c3) / ((Real.log ((m i + n i : ℕ) : ℝ)) ^ 2 - c3) ≤ 48 := by
      rw [Fin.sum_univ_one]; dsimp only [m, n, c2_hat]; rw [hlog2K_eq]
      have h21_ge : (10 : ℝ) ≤ 21 * Real.log 2 := by linarith
      have hden : 1 ≤ (21 * Real.log 2) ^ 2 - c3 := by nlinarith
      exact (div_le_iff₀ (by linarith)).2 (by linarith)
    dsimp only [lamHat]
    linarith
  let I_diag : Finset (Fin K × Fin K) := Finset.univ.image fun j : Fin K ↦ (j, j)
  obtain ⟨hstrict_diag, huniq_diag, uStar_d, vStar_d, hmin_d, hsc_d⟩ :=
    diag_support_opt_and_dual (K := K) (by omega) hlam_pos
  let cellSet (q : Fin K × Fin K) : Set ℝ :=
    if q.1 = q.2 then Set.Iio (3 / 4 : ℝ) else Set.Ici (3 / 4 : ℝ)
  let Bad : Set (SeralmSampleSpace m n tMax) :=
    Set.univ.pi fun _ : Fin tMax ↦ Set.univ.pi fun _ : Fin 1 ↦ Set.univ.pi fun q ↦ cellSet q
  have hcell_meas : ∀ q : Fin K × Fin K, MeasurableSet (cellSet q) := fun q ↦ by
    dsimp only [cellSet]; split_ifs; exacts [measurableSet_Iio, measurableSet_Ici]
  have hBad_meas : MeasurableSet Bad :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦
      MeasurableSet.univ_pi fun q ↦ hcell_meas q
  have hBad_supp : ∀ ω ∈ Bad, ∀ t : Fin tMax,
      unifSampledSupport pConst (ω t 0) = I_diag := fun ω hω t ↦ by
    ext ⟨j, k⟩
    have hq : ω t 0 (j, k) ∈ cellSet (j, k) := hω t trivial 0 trivial (j, k) trivial
    simp only [mem_unifSampledSupport_iff, pConst, I_diag, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    dsimp only [cellSet] at hq
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Set.mem_Iio] at hq
      exact ⟨fun _ ↦ ⟨j, rfl, rfl⟩, fun _ ↦ hq⟩
    · simp only [hjk, ↓reduceIte, Set.mem_Ici] at hq
      exact ⟨fun hlt ↦ absurd hlt (not_lt.2 hq),
        fun ⟨x, hx1, hx2⟩ ↦ absurd (hx1.symm.trans hx2) hjk⟩
  have hBad_sub_Feas : Bad ⊆ Feas := fun ω hω t ↦ by
    dsimp only [E_f, c2_hat]; rw [hBad_supp ω hω t]
    exact ⟨hstrict_diag, uStar_d, vStar_d, hmin_d, hsc_d⟩
  let flipIdx (j : Fin K) : Fin K :=
    ⟨if j.val % 2 = 0 then j.val + 1 else j.val - 1, by split_ifs <;> omega⟩
  have hflip_inv : ∀ j : Fin K, flipIdx (flipIdx j) = j := fun j ↦ by
    ext; dsimp only [flipIdx]; split_ifs <;> omega
  have hflip_ne : ∀ j : Fin K, flipIdx j ≠ j := fun j h ↦ by
    have hv := congrArg Fin.val h; dsimp only [flipIdx] at hv; split_ifs at hv <;> omega
  let T_off : Matrix (Fin K) (Fin K) ℝ :=
    Matrix.of fun j k ↦ if k = flipIdx j then (1 : ℝ) / K else 0
  have hToff_mem : T_off ∈ transportPolytope ρ ρ := by
    refine Matrix.mem_transportPolytope.2 ⟨fun j k ↦ ?_,
      (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun k ↦ ?_⟩⟩
    · dsimp only [T_off, Matrix.of_apply]; split_ifs <;> positivity
    · simp [T_off, ρ]
    · have hiff : ∀ j : Fin K, (k = flipIdx j ↔ j = flipIdx k) := fun j ↦
        ⟨fun h ↦ by rw [h, hflip_inv], fun h ↦ by rw [h, hflip_inv]⟩
      simp_rw [T_off, Matrix.of_apply, hiff]; simp [ρ]
  have hToff_cost : matInner C_mat T_off = 0 := by
    rw [matInner_def]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp [T_off, (hflip_ne j).symm]
    · simp [C_mat, hjk]
  have hBad_avg : ∀ ω ∈ Bad,
      6 ≤ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X ω t) :=
    fun ω hω ↦ by
      have hXt0 : Xtilde ω 0 0 = Matrix.diagonal ρ := by
        have hs0 := hBad_supp ω hω ⟨0, Nat.zero_lt_two⟩
        obtain ⟨Q_f, hQ_f, _⟩ := Matrix.hasStrictSupportFeasible_iff.1 hstrict_diag
        have hne_d : (Matrix.sparseTransportPolytope I_diag ρ ρ).Nonempty := ⟨Q_f, hQ_f⟩
        have hdef : Xtilde ω 0 0 =
            solveBlock (unifSampledSupport pConst (ω ⟨0, Nat.zero_lt_two⟩ 0)) := by
          dsimp only [Xtilde]; simp [tMax]
        rw [hdef, hs0]; dsimp only [solveBlock]; simp only [hne_d, ↓reduceIte]
        exact huniq_diag _ (Matrix.sparseEntropicOpt_mem hlam_pos hne_d _)
      have hX1 : X ω 1 0 = Matrix.diagonal ρ := by
        have hstep := htraj1.2.2.2.2.2.1 ω ⟨0, Nat.zero_lt_two⟩ 0
        simpa [hXt0] using hstep
      have hD_cost : matInner C_mat (Matrix.diagonal ρ) = 12 := by
        rw [matInner_def]
        have hr : ∀ j : Fin K, ∑ k : Fin K, C_mat j k * Matrix.diagonal ρ j k = 12 / (K : ℝ) :=
          fun j ↦ by
            rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [C_mat, hk.symm])
              (fun h ↦ absurd (Finset.mem_univ j) h)]
            simp [C_mat, ρ]; ring
        simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hK_pos.ne']
      have hres1 : 12 ≤ totalResidual a b grad (X ω 1) := by
        rw [totalResidual_def, Fin.sum_univ_one]
        have hle :=
          le_blockResidual (a := a) (b := b) (grad := grad) (i := 0) (X := X ω 1) hToff_mem
        dsimp only [grad] at hle
        rw [hX1, matInner_sub_right, hD_cost, hToff_cost, sub_zero] at hle
        exact hle
      have hres0 : 0 ≤ totalResidual a b grad (X ω 0) :=
        totalResidual_nonneg grad (htraj.mem_polytope ω 0 (Nat.zero_le _))
      dsimp only [tMax]; rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num; linarith
  let p_lo : ℝ := Real.exp (-4 * ((K : ℝ) * (K : ℝ)))
  have hp_lo_pos : 0 < p_lo := Real.exp_pos _
  have hcell_ge : ∀ q : Fin K × Fin K, ENNReal.ofReal (1 / 4) ≤ unif01Measure (cellSet q) :=
    fun q ↦ by
      dsimp only [cellSet]; split_ifs
      · rw [unif01Measure_def, Measure.restrict_apply measurableSet_Iio,
          show Set.Iio (3 / 4 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (3 / 4) from Set.ext fun u ↦
            ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans (by norm_num)⟩⟩,
          Real.volume_Ico, sub_zero]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [unif01Measure_def, Measure.restrict_apply measurableSet_Ici,
          show Set.Ici (3 / 4 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (3 / 4) 1 from Set.ext fun u ↦
            ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩,
          Real.volume_Icc]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hBad_ge : p_lo ≤ (seralmMeasure m n tMax).real Bad := by
    have hmeas_ge : ENNReal.ofReal ((1 / 4 : ℝ) ^ (2 * K ^ 2)) ≤ seralmMeasure m n tMax Bad := by
      dsimp only [Bad, m, n, tMax]
      simp only [seralmMeasure_def, unifStepMeasure_def, Measure.pi_pi]
      have hstep : ∀ _ : Fin 2, ∀ _ : Fin 1,
          (ENNReal.ofReal (1 / 4)) ^ (K * K) ≤
            ∏ q : Fin K × Fin K, unif01Measure (cellSet q) := fun _ _ ↦ by
        have h1 := Finset.prod_le_prod (s := Finset.univ) (fun q _ ↦ hcell_ge q)
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin] using h1
      have hprod : (ENNReal.ofReal (1 / 4)) ^ (2 * K ^ 2) ≤
          ∏ _ : Fin 2, ∏ _ : Fin 1, ∏ q : Fin K × Fin K, unif01Measure (cellSet q) := by
        rw [Fin.prod_univ_two, Fin.prod_univ_one,
          show 2 * K ^ 2 = K * K + K * K by ring, pow_add]
        exact mul_le_mul' (hstep 0 0) (hstep 1 0)
      rwa [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hprod
    have hp_pow : p_lo ≤ (1 / 4 : ℝ) ^ (2 * K ^ 2) := by
      have heq : p_lo = (Real.exp (-2)) ^ (2 * K ^ 2) := by
        dsimp only [p_lo]; rw [← Real.exp_nat_mul]
        congr 1; push_cast; ring
      rw [heq]; exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg2 (2 * K ^ 2)
    rw [Measure.real]
    exact hp_pow.trans ((ENNReal.toReal_ofReal (by positivity)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top _ _) hmeas_ge))
  have hFeas_pos : 0 < (seralmMeasure m n tMax).real Feas :=
    hp_lo_pos.trans_le (hBad_ge.trans (measureReal_mono hBad_sub_Feas))
  have hstep_sq_gt : 1 - p_lo < ∏ i : Fin 1, (unclampedStepProb i) ^ tMax := by
    rw [Fin.prod_univ_one]; dsimp only [unclampedStepProb, m, n, eps, iota, tMax]
    exact unclamped_step_sq_gt (K := K) (by omega)
      ⟨by rw [hlog2K_eq]; positivity, by rw [hlog2K_eq]; linarith⟩
  let avgRes : SeralmSampleSpace m n tMax → ℝ :=
    fun ω ↦ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X ω t)
  have hBad_compl : (seralmMeasure m n tMax).real Badᶜ ≤ 1 - p_lo := by
    rw [measureReal_compl hBad_meas, probReal_univ]; exact sub_le_sub_left hBad_ge 1
  have hsub_uncond : {ω | 0 ≤ avgRes ω ∧ avgRes ω ≤ ub} ⊆ Badᶜ := fun ω ⟨_, hub_ω⟩ hω_bad ↦
    not_lt.2 ((by norm_num : (2 : ℝ) ≤ 6).trans (hBad_avg ω hω_bad)) (hub_ω.trans_lt hub_lt2)
  have hsub_imp : {ω | ω ∈ Feas →
      (∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat)
        (fun _ ↦ eralmOptimalStepSize a b L (f X₀) fLow tMax)
        (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
        (fun i ↦ unifSampledSupport
          (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
        (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
      0 ≤ avgRes ω ∧ avgRes ω ≤ ub} ⊆ Badᶜ := fun ω himp hω_bad ↦
    hsub_uncond ⟨(himp (hBad_sub_Feas hω_bad)).2.1, (himp (hBad_sub_Feas hω_bad)).2.2⟩ hω_bad
  have hsub_joint : {ω ∈ Feas |
      (∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat)
        (fun _ ↦ eralmOptimalStepSize a b L (f X₀) fLow tMax)
        (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
        (fun i ↦ unifSampledSupport
          (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
        (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
      0 ≤ avgRes ω ∧ avgRes ω ≤ ub} ⊆ Badᶜ := fun ω ⟨_, hP⟩ ↦ hsub_imp (fun _ ↦ hP)
  refine ⟨X, Xtilde, Feas, Nat.zero_lt_one, fun _ ↦ hρ_pos, fun _ ↦ hρ_pos,
    fun _ ↦ hρ_sum, fun _ ↦ hρ_sum, zero_lt_one, hLip, hfLow, hlam_pos, Nat.zero_lt_two,
    hzeta_pos, by norm_num [iota], htraj, hFeas_meas, hFeas_pos, hsamp, hdim,
    fun ω t i j k ↦ ⟨congrFun (congrFun (hp_eq (X ω t.val i)) j) k, by norm_num⟩,
    ((measureReal_mono hsub_joint).trans hBad_compl).trans_lt hstep_sq_gt,
    ((measureReal_mono hsub_imp).trans hBad_compl).trans_lt hstep_sq_gt,
    ((measureReal_mono hsub_uncond).trans hBad_compl).trans_lt hstep_sq_gt⟩

/-- **Adapted S-ERALM trajectory counterexample to the unclamped even-horizon step probability**:
on the `N = 1`, `K = 2 ^ 20`, `tMax = 2` S-ERALM problem with positive unit-mass marginals
`a = b = fun _ _ ↦ 1 / K`, smooth objective `f Y = matInner C_mat (Y 0)` (`C_mat = 12 • 1`),
optimal step size `eralmOptimalStepSize`, strict subsampling `n_s = 3 * 2 ^ 38` (`p* = 3 / 4 < 1`),
`lamHat = 1 / 4096`, `c1 = c2_hat = 4`, `eps = 1`, `iota = 2`, and
`zeta = exp(-2 * K ^ 2 - 14)`, every hypothesis of `seralm_average_residual_prob_bound`
holds jointly (`HasBlockLipschitzGrad`, `IsAdaptedSeralmTrajectory`, `HasSeralmKernelSampling` on
`Feas` with `0 < P.real Feas`, `152 < m 0 + n 0`, and `exp(√c₃) < m 0 + n 0`), yet the unclamped
two-step expression `∏ i, ((1 - 2 exp(...)) * (1 - exp(...))) ^ tMax` strictly exceeds the
probability that `0 ≤ avgRes ω ≤ ub` (on `{ω ∈ Feas | ...}`, on `{ω | ω ∈ Feas → ...}`, and
unconditionally on `{ω | 0 ≤ avgRes ω ∧ avgRes ω ≤ ub}`). -/
theorem seralm_even_horizon_trajectory_counterexample :
    let K : ℕ := 2 ^ 20
    let n_s_val : ℕ := 3 * 2 ^ 38
    let m : Fin 1 → ℕ := fun _ ↦ K
    let n : Fin 1 → ℕ := fun _ ↦ K
    let ρ : Fin K → ℝ := fun _ ↦ (1 : ℝ) / K
    let a : ∀ i, Fin (m i) → ℝ := fun _ ↦ ρ
    let b : ∀ i, Fin (n i) → ℝ := fun _ ↦ ρ
    let C_mat : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun _ ↦ (12 : ℝ)
    let f : BlockMatrix m n → ℝ := fun Y ↦ matInner C_mat (Y 0)
    let grad : ∀ i, BlockMatrix m n → Matrix (Fin (m i)) (Fin (n i)) ℝ := fun _ _ ↦ C_mat
    let L : ℝ := 1
    let fLow : ℝ := 0
    let X₀ : BlockMatrix m n := fun _ ↦ outerProd ρ ρ
    let tMax : ℕ := 2
    let lamHat : ℝ := 1 / 4096
    let gamma : ℝ := 0
    let nu : ℝ := 1
    let c1 : ℝ := 4
    let c2_hat : ℝ := 4
    let eps : ℝ := 1
    let iota : ℝ := 2
    let zeta : ℝ := Real.exp (-2 * ((K : ℝ) * (K : ℝ)) - 14)
    let n_s : Fin 1 → ℕ := fun _ ↦ n_s_val
    let c3 : ℝ := seralmSpectralConst c1 eps zeta
    let ub : ℝ := seralmUpperBound a b L (f X₀) fLow tMax lamHat gamma iota c2_hat c3 n_s
    let unclampedStepProb : Fin 1 → ℝ := fun i ↦
      (1 - 2 * Real.exp (-16 * zeta ^ 2 * (Real.log ((m i + n i : ℕ) : ℝ)) ^ 4 / eps ^ 4)) *
        (1 - Real.exp (-2 * iota ^ 2 * ((m i : ℝ) * (n i : ℝ))))
    ∃ (X Xtilde : SeralmSampleSpace m n tMax → ℕ → BlockMatrix m n)
      (Feas : Set (SeralmSampleSpace m n tMax)),
      0 < (1 : ℕ) ∧ (∀ i j, 0 < a i j) ∧ (∀ i k, 0 < b i k) ∧
      (∀ i, ∑ j, a i j = 1) ∧ (∀ i, ∑ k, b i k = 1) ∧
      0 < L ∧ HasBlockLipschitzGrad a b L f grad ∧
      (∀ Y ∈ multiTransportPolytope a b, fLow ≤ f Y) ∧
      0 < lamHat ∧ 0 < tMax ∧ 0 < zeta ∧ 0 < iota ∧
      IsAdaptedSeralmTrajectory a b (eralmOptimalStepSize a b L (f X₀) fLow tMax)
        tMax X₀ X Xtilde ∧
      MeasurableSet Feas ∧ 0 < (seralmMeasure m n tMax).real Feas ∧
      HasSeralmKernelSampling a b grad lamHat gamma nu c1 c2_hat eps n_s tMax X Xtilde Feas ∧
      (∀ i, 152 < m i + n i ∧
        Real.exp (Real.sqrt c3) < ((m i + n i : ℕ) : ℝ)) ∧
      (∀ ω (t : Fin tMax) i j k,
        inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)) j k = 3 / 4 ∧
        (3 / 4 : ℝ) < 1) ∧
      let avgRes : SeralmSampleSpace m n tMax → ℝ :=
        fun ω ↦ (1 / (tMax : ℝ)) * ∑ t ∈ Finset.range tMax, totalResidual a b grad (X ω t)
      (seralmMeasure m n tMax).real {ω ∈ Feas |
        (∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat)
          (fun _ ↦ eralmOptimalStepSize a b L (f X₀) fLow tMax)
          (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
          (fun i ↦ unifSampledSupport
            (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
          (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
        0 ≤ avgRes ω ∧ avgRes ω ≤ ub} < ∏ i : Fin 1, (unclampedStepProb i) ^ tMax ∧
      (seralmMeasure m n tMax).real {ω | ω ∈ Feas →
        (∀ t : Fin tMax, IsSeralmStep a b grad (fun _ ↦ lamHat)
          (fun _ ↦ eralmOptimalStepSize a b L (f X₀) fLow tMax)
          (fun i ↦ inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i)))
          (fun i ↦ unifSampledSupport
            (inclusionProb (n_s i) (samplingProb gamma (a i) (b i) (X ω t.val i))) (ω t i))
          (X ω t.val) (Xtilde ω t.val) (X ω (t.val + 1))) ∧
        0 ≤ avgRes ω ∧ avgRes ω ≤ ub} < ∏ i : Fin 1, (unclampedStepProb i) ^ tMax ∧
      (seralmMeasure m n tMax).real {ω | 0 ≤ avgRes ω ∧ avgRes ω ≤ ub} <
        ∏ i : Fin 1, (unclampedStepProb i) ^ tMax :=
  seralm_even_horizon_trajectory_counterexample_aux (2 ^ 20) (3 * 2 ^ 38) rfl rfl

end Papers.arxiv_2306_16763
