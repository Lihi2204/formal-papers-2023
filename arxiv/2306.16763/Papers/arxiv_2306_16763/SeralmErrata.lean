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

public import Papers.arxiv_2306_16763.SeralmPerturbation

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# S-ERALM Statement Discrepancy Counterexamples

Self-contained counterexamples verified under standard Lean axioms for statement discrepancies in
Section 4 and Appendix B of `arXiv:2306.16763` (`MBOTP-Sampling.tex`), stated on canonical
transport-polytope, Gibbs-kernel, and Poisson-sampling carriers satisfying all paper assumptions.

## Main declarations

* `dualObj_perturbation_sign_counterexample` & `seralm_I1_condition_number_counterexample`: sign
  reversal and spectral condition number vs. `dualScalingFactor` in the dual perturbation bound.
* `gibbsKernel_variance_counterexample_negative_cost`: failure of normalized Gibbs-kernel variance
  and interval-width bounds under negative costs.
* `boole_intersection_prob_counterexample` & `even_horizon_negative_base_counterexample`:
  non-independent intersection and unclamped even-horizon step probability on single-block sampling
  product spaces (see `SeralmTrajectoryErrata` for the full adapted S-ERALM trajectory disproof).

## Source correspondence

From `MBOTP-Sampling.tex` (`arXiv:2306.16763`):
* Section 4, Assumption 3 and Theorem 2, & Appendix B (`\label{eqn:sampling error 2}`, lines
  1576–1602): `dualObj_perturbation_sign_counterexample`,
  `seralm_I1_condition_number_counterexample`, `gibbsKernel_variance_counterexample_negative_cost`,
  `boole_intersection_prob_counterexample`, `even_horizon_negative_base_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` Items 2–4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2306_16763

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)

private lemma eight_div_three_lt_exp_one : (8 / 3 : ℝ) < Real.exp 1 := by
  have h1 : (31 / 30 : ℝ) < Real.exp (1 / 30) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 30 : ℝ) ≠ 0)]
  have h3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 30 ≠ 0)
  rw [← Real.exp_nat_mul, show (30 : ℕ) * (1 / 30 : ℝ) = 1 by norm_num] at h3
  exact (show (8 / 3 : ℝ) < (31 / 30 : ℝ) ^ 30 by norm_num).trans h3

private lemma log_two_hundred_lt_six : Real.log 200 < 6 := by
  have hpow := pow_lt_pow_left₀ eight_div_three_lt_exp_one (by norm_num) (by norm_num : 6 ≠ 0)
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
  exact Real.log_exp 6 ▸
    Real.log_lt_log (by norm_num) ((show (200 : ℝ) < (8 / 3 : ℝ) ^ 6 by norm_num).trans hpow)

private lemma four_lt_log_two_hundred : 4 < Real.log 200 := by
  have hm : (3 / 4 : ℝ) < Real.exp (-(1 / 4)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 4) : ℝ) ≠ 0)]
  have hp_pos := Real.exp_pos (1 / 4)
  have hp : Real.exp (1 / 4) < 4 / 3 := by
    rw [Real.exp_neg] at hm; have hmul := mul_lt_mul_of_pos_right hm hp_pos
    rw [inv_mul_cancel₀ hp_pos.ne'] at hmul; linarith
  have hpow := pow_lt_pow_left₀ hp hp_pos.le (by norm_num : 16 ≠ 0)
  rw [← Real.exp_nat_mul, show (16 : ℕ) * (1 / 4 : ℝ) = 4 by norm_num] at hpow
  exact Real.log_exp 4 ▸ Real.log_lt_log (Real.exp_pos 4) (hpow.trans (by norm_num))

private lemma two_thousand_lt_exp_ten : (2000 : ℝ) < Real.exp 10 := by
  have hpow := pow_lt_pow_left₀ eight_div_three_lt_exp_one (by norm_num) (by norm_num : 10 ≠ 0)
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
  exact (show (2000 : ℝ) < (8 / 3 : ℝ) ^ 10 by norm_num).trans hpow

private lemma exp_neg_lt_inv_thousand {x : ℝ} (hx : 10 ≤ x) : Real.exp (-x) < 1 / 1000 := by
  have hpow := pow_lt_pow_left₀ two_lt_exp_one (by norm_num) (by norm_num : 10 ≠ 0)
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
  have hx_gt : (1000 : ℝ) < Real.exp x :=
    ((by norm_num : (1000 : ℝ) < 2 ^ 10).trans hpow).trans_le (Real.exp_le_exp.2 hx)
  simpa only [Real.exp_neg, one_div] using (inv_lt_inv₀ (Real.exp_pos x) (by norm_num)).2 hx_gt

open scoped Matrix.Norms.L2Operator in
private lemma isUnit_det_and_cond_le_of_norm_sub_diagonal {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    {s r : ℝ} (hr0 : 0 ≤ r) (hrs : r < s)
    (hE : ‖A - Matrix.diagonal (fun _ : Fin k ↦ s)‖ ≤ r) :
    IsUnit A.det ∧ ‖A‖ ≤ s + r ∧ ‖A⁻¹‖ ≤ (s - r)⁻¹ ∧ ‖A‖ * ‖A⁻¹‖ ≤ (s + r) / (s - r) := by
  have hs0 : 0 < s := lt_of_le_of_lt hr0 hrs; have hgap : 0 < s - r := sub_pos.2 hrs
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun _ ↦ s; let E := A - D
  have hAE : A = D + E := by simp [D, E]
  have hD_norm : ‖D‖ ≤ s := by
    rw [show D = Matrix.diagonal (fun _ : Fin k ↦ s) from rfl, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hs0.le).2 fun _ ↦ by simp [abs_of_pos hs0]
  have hA_norm : ‖A‖ ≤ s + r := hAE ▸ (norm_add_le D E).trans (add_le_add hD_norm hE)
  let TA := Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A
  let TE := Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) E
  have hTD (x : EuclideanSpace ℝ (Fin k)) :
      Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) D x = s • x := by
    ext j; simp [Matrix.ofLp_toEuclideanCLM, D, Matrix.mulVec_diagonal]
  have hTA_lower (x : EuclideanSpace ℝ (Fin k)) : (s - r) * ‖x‖ ≤ ‖TA x‖ := by
    have h1 : TA x = s • x + TE x := by dsimp only [TA, TE]; rw [hAE, map_add, add_apply, hTD x]
    have hTE_x : ‖TE x‖ ≤ r * ‖x‖ := (TE.le_opNorm x).trans
      (Matrix.l2_opNorm_toEuclideanCLM E ▸ mul_le_mul_of_nonneg_right hE (norm_nonneg x))
    have hsx : s * ‖x‖ = ‖s • x‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
    linarith [(eq_sub_of_add_eq h1.symm) ▸ norm_sub_le (TA x) (TE x)]
  have hinj : Function.Injective A.mulVec := fun u v huv ↦ by
    let x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (u - v)
    have hlow := hTA_lower x
    rw [show TA x = 0 by ext j; simp [TA, x, Matrix.toEuclideanCLM_toLp, huv], norm_zero] at hlow
    have hx0 := norm_eq_zero.1
      (le_antisymm (nonpos_of_mul_nonpos_right hlow hgap) (norm_nonneg x))
    exact sub_eq_zero.1
      (funext fun j ↦ congrArg (fun z : EuclideanSpace ℝ (Fin k) ↦ z.ofLp j) hx0)
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  let Tinv := Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A⁻¹
  have hTinv_norm : ‖A⁻¹‖ ≤ (s - r)⁻¹ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound Tinv (inv_nonneg.2 hgap.le) fun y ↦ ?_
    have hcomp : TA.comp Tinv = 1 := by
      dsimp only [TA, Tinv]
      rw [← ContinuousLinearMap.mul_def, ← map_mul, Matrix.mul_nonsing_inv A hdet, map_one]
    have hlow := hTA_lower (Tinv y)
    rw [show TA (Tinv y) = y from DFunLike.congr_fun hcomp y] at hlow
    exact (le_inv_mul_iff₀ hgap).2 (by linarith)
  exact ⟨hdet, hA_norm, hTinv_norm,
    div_eq_mul_inv (s + r) (s - r) ▸ mul_le_mul hA_norm hTinv_norm (norm_nonneg _) (by linarith)⟩

private lemma bernoulli01Measure_Iic_half (p : ℝ) :
    bernoulli01Measure p (Set.Iic (1 / 2)) = ENNReal.ofReal (1 - p) := by
  rw [bernoulli01Measure_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply,
    Measure.dirac_apply, Set.indicator_of_mem (by norm_num : (0 : ℝ) ∈ Set.Iic (1 / 2)),
    Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ Set.Iic (1 / 2))]; simp

private lemma bernoulli01Measure_Ioi_half (p : ℝ) :
    bernoulli01Measure p (Set.Ioi (1 / 2)) = ENNReal.ofReal p := by
  rw [bernoulli01Measure_def, add_apply, smul_apply, smul_apply, Measure.dirac_apply,
    Measure.dirac_apply, Set.indicator_of_notMem (by norm_num : (0 : ℝ) ∉ Set.Ioi (1 / 2)),
    Set.indicator_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ioi (1 / 2))]; simp

/-! ### 1. Dual perturbation sign and condition-number vs. `dualScalingFactor` counterexamples -/

/-- **Counterexample to the negated dual perturbation difference**: on `Fin 2 × Fin 2` with positive
marginals `a = b = ![1/2, 1/2]`, `lam = 1`, `C = 0`, `pStar = 3 / 4 ∈ (0, 1)`, strictly feasible
`I = {(0, 0), (1, 1)}`, and dual minimizer `(uStar, vStar)` of `dualObj a b lam Ψhat`, the primal
objective gap is strictly positive while
`dualObj a b lam Ψhat uStar vStar - dualObj a b lam Ψ uStar vStar < 0`. -/
theorem dualObj_perturbation_sign_counterexample :
    let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let lam : ℝ := 1; let C : Matrix (Fin 2) (Fin 2) ℝ := 0
    let pStar : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 3 / 4
    let I : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let Ψ := gibbsKernel C lam; let Ψhat := sampledKernel Ψ pStar I
    let Chat := effectiveCost C lam pStar I
    let Xtilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦ if j = k then 1 / 2 else 0
    let Xbreve : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 4
    let uStar : Fin 2 → ℝ := fun _ ↦ Real.log (3 / 8); let vStar : Fin 2 → ℝ := fun _ ↦ 0
    (∀ j, 0 < a j) ∧ (∀ k, 0 < b k) ∧ ∑ j, a j = 1 ∧ ∑ k, b k = 1 ∧
      0 < lam ∧ (∀ j k, 0 ≤ C j k) ∧ (∀ j k, 0 < pStar j k ∧ pStar j k < 1) ∧
      Matrix.HasStrictSupportFeasible I a b ∧ Xtilde ∈ Matrix.sparseTransportPolytope I a b ∧
      IsMinOn (fun T ↦ matInner Chat T + lam * negEntropy T)
        (Matrix.sparseTransportPolytope I a b) Xtilde ∧ Xbreve ∈ transportPolytope a b ∧
      IsMinOn (fun T ↦ matInner C T + lam * negEntropy T) (transportPolytope a b) Xbreve ∧
      IsMinOn (Function.uncurry (dualObj a b lam Ψhat)) Set.univ (uStar, vStar) ∧
      dualObj a b lam Ψhat uStar vStar - dualObj a b lam Ψ uStar vStar < 0 ∧
      0 < (matInner Chat Xtilde + lam * negEntropy Xtilde) -
        (matInner C Xbreve + lam * negEntropy Xbreve) := by
  intro a b lam C pStar I Ψ Ψhat Chat Xtilde Xbreve uStar vStar
  have hlam : 0 < lam := by norm_num [lam]
  have hXtilde_mem : Xtilde ∈ Matrix.sparseTransportPolytope I a b := by
    refine Matrix.mem_sparseTransportPolytope_iff.2 ⟨fun j k ↦ ?_,
      (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun k ↦ ?_⟩, fun j k hjk ↦ ?_⟩
    · fin_cases j <;> fin_cases k <;> norm_num [Xtilde]
    · fin_cases j <;> simp [Xtilde, a]
    · fin_cases k <;> simp [Xtilde, b]
    · fin_cases j <;> fin_cases k <;> simp [Xtilde, I] at hjk ⊢
  have hstrict : Matrix.HasStrictSupportFeasible I a b :=
    Matrix.hasStrictSupportFeasible_iff.2 ⟨Xtilde, hXtilde_mem, fun ⟨j, k⟩ hq ↦ by
      fin_cases j <;> fin_cases k <;> simp [Xtilde, I] at hq ⊢⟩
  have hΨhat_eq : Ψhat = Matrix.sparseGibbsKernel I lam Chat :=
    sampledKernel_eq_sparseGibbsKernel_effectiveCost C hlam.ne' pStar I
      fun _ _ _ ↦ by norm_num [pStar]
  have hscale_hat :
      Xtilde = primalScaling lam (Matrix.sparseGibbsKernel I lam Chat) uStar vStar := by
    rw [← hΨhat_eq]; ext j k; fin_cases j <;> fin_cases k <;>
      simp [Xtilde, primalScaling_apply, uStar, vStar, lam, Ψhat, Ψ, pStar, C, I,
        Real.exp_log (by norm_num : (0 : ℝ) < 3 / 8)] <;> norm_num
  have hgap_hat := (primal_add_dualObj_eq_zero_iff hlam Chat uStar vStar hXtilde_mem).2 hscale_hat
  have hXtilde_min : IsMinOn (fun T ↦ matInner Chat T + lam * negEntropy T)
      (Matrix.sparseTransportPolytope I a b) Xtilde :=
    isMinOn_iff.2 fun T hT ↦ by linarith [neg_dualObj_le_primal hlam Chat uStar vStar hT]
  have hdual_min : IsMinOn (Function.uncurry (dualObj a b lam Ψhat)) Set.univ (uStar, vStar) :=
    isMinOn_iff.2 fun ⟨u, v⟩ _ ↦ by
      simp only [Function.uncurry_apply_pair, hΨhat_eq]
      linarith [neg_dualObj_le_primal hlam Chat u v hXtilde_mem]
  have hXbreve_mem : Xbreve ∈ transportPolytope a b := by
    refine Matrix.mem_transportPolytope.2 ⟨fun _ _ ↦ by norm_num [Xbreve],
      (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun k ↦ ?_⟩⟩
    · fin_cases j <;> simp [Xbreve, a] <;> norm_num
    · fin_cases k <;> simp [Xbreve, b] <;> norm_num
  let uB : Fin 2 → ℝ := fun _ ↦ -Real.log 4; let vB : Fin 2 → ℝ := fun _ ↦ 0
  have hscale_full : Xbreve =
      primalScaling lam (Matrix.sparseGibbsKernel Finset.univ lam C) uB vB := by
    rw [← gibbsKernel_eq_sparseGibbsKernel C lam]; ext j k
    simp [Xbreve, primalScaling_apply, uB, vB, lam, C, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have hgap_full := (primal_add_dualObj_eq_zero_iff hlam C uB vB
    (mem_transportPolytope_iff_mem_sparse.1 hXbreve_mem)).2 hscale_full
  have hXbreve_min : IsMinOn (fun T ↦ matInner C T + lam * negEntropy T)
      (transportPolytope a b) Xbreve :=
    isMinOn_iff.2 fun T hT ↦ by
      linarith [neg_dualObj_le_primal hlam C uB vB (mem_transportPolytope_iff_mem_sparse.1 hT)]
  have hdual_diff :
      dualObj a b lam Ψhat uStar vStar - dualObj a b lam Ψ uStar vStar = -1 / 2 := by
    simp only [dualObj_def, Fin.sum_univ_two, lam, uStar, vStar, div_one, Real.exp_zero, mul_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 3 / 8), Ψhat, Ψ, pStar, C, I, gibbsKernel_apply,
      Matrix.zero_apply, neg_zero, sampledKernel_def, Matrix.of_apply]; norm_num
  have hprimal_diff : (matInner Chat Xtilde + lam * negEntropy Xtilde) -
      (matInner C Xbreve + lam * negEntropy Xbreve) = Real.log (3 / 2) := by
    have h1 : matInner Chat Xtilde + lam * negEntropy Xtilde =
        Real.log (3 / 4) + (Real.log (1 / 2) - 1) := by
      simp only [matInner_def, negEntropy_def, Fin.sum_univ_two, Chat, effectiveCost_def,
        Xtilde, Matrix.of_apply, C, Matrix.zero_apply, lam, pStar, I]; norm_num; ring
    have h2 : matInner C Xbreve + lam * negEntropy Xbreve = Real.log (1 / 4) - 1 := by
      simp only [matInner_def, negEntropy_def, Fin.sum_univ_two, C, Matrix.zero_apply,
        Xbreve, Matrix.of_apply, lam]; norm_num; ring
    have hlog14 : Real.log (1 / 4) = 2 * Real.log (1 / 2) := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    have hlog34 : Real.log (3 / 4) - Real.log (1 / 2) = Real.log (3 / 2) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [h1, h2, hlog14]; linarith
  exact ⟨fun j ↦ by fin_cases j <;> norm_num [a], fun k ↦ by fin_cases k <;> norm_num [b],
    by simp [a]; norm_num, by simp [b]; norm_num, hlam, fun _ _ ↦ by norm_num [C],
    fun _ _ ↦ by norm_num [pStar], hstrict, hXtilde_mem, hXtilde_min, hXbreve_mem, hXbreve_min,
    hdual_min, by linarith, hprimal_diff ▸ Real.log_pos (by norm_num)⟩

open scoped Matrix.Norms.L2Operator in
/-- **Counterexample to the spectral-condition-number subproblem perturbation bound**:
on `Fin 3 × Fin 3` with positive unit-mass marginals `a = ![2/5, 2/5, 1/5]` and
`b = ![1/5, 2/5, 2/5]`, `lam = 1`, `pStar = 9 / 10`, connected support `I`, and nonnegative `C`,
both `Ψ` and `Ψhat` are invertible with `ℓ²` condition numbers `≤ 4` (`‖Ψhat - Ψ‖ < ‖Ψ‖`) and dual
attainment, yet every linear minimizer `Xbar` (`matInner C Xbar ≤ 1`) strictly violates the
spectral-condition-number `I₁` bound. -/
theorem seralm_I1_condition_number_counterexample :
    let a : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]; let b : Fin 3 → ℝ := ![1 / 5, 2 / 5, 2 / 5]
    let lam : ℝ := 1; let pStar : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 9 / 10
    let I : Finset (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)}
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k ↦
      if j = k then 0 else if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 2) then 40
      else if j = 0 ∧ k = 2 then Real.log 10 else 60
    let Xtilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k ↦ if (j, k) ∈ I then 1 / 5 else 0
    let Ψ := gibbsKernel C lam; let Ψhat := sampledKernel Ψ pStar I
    let Chat := effectiveCost C lam pStar I
    (∀ j, 0 < a j) ∧ (∀ k, 0 < b k) ∧ ∑ j, a j = 1 ∧ ∑ k, b k = 1 ∧
      0 < lam ∧ (∀ j k, 0 ≤ C j k) ∧ (∀ j k, 0 < pStar j k ∧ pStar j k < 1) ∧
      Matrix.HasStrictSupportFeasible I a b ∧ Xtilde ∈ Matrix.sparseTransportPolytope I a b ∧
      IsMinOn (fun T ↦ matInner Chat T + lam * negEntropy T)
        (Matrix.sparseTransportPolytope I a b) Xtilde ∧
      (∃ uStar vStar, IsMinOn (Function.uncurry (dualObj a b lam Ψhat)) Set.univ (uStar, vStar)) ∧
      (∃ Xbar ∈ transportPolytope a b,
        IsMinOn (matInner C) (transportPolytope a b) Xbar ∧ matInner C Xbar ≤ 1) ∧
      IsUnit Ψ.det ∧ IsUnit Ψhat.det ∧
      ‖Ψ‖ * ‖Ψ⁻¹‖ ≤ 4 ∧ ‖Ψhat‖ * ‖Ψhat⁻¹‖ ≤ 4 ∧ ‖Ψhat - Ψ‖ < ‖Ψ‖ ∧
      (∀ Xbar ∈ transportPolytope a b, IsMinOn (matInner C) (transportPolytope a b) Xbar →
        (‖Ψhat‖ * ‖Ψhat⁻¹‖) * lam * (‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖)) -
            2 * lam * negEntropy (outerProd a b) <
          matInner Chat Xtilde - matInner C Xbar) := by
  intro a b lam pStar I C Xtilde Ψ Ψhat Chat
  have ha_pos : ∀ j, 0 < a j := fun j ↦ by fin_cases j <;> norm_num [a]
  have hb_pos : ∀ k, 0 < b k := fun k ↦ by fin_cases k <;> norm_num [b]
  have ha1 : ∑ j, a j = 1 := by simp [a, Fin.sum_univ_three]; norm_num
  have hb1 : ∑ k, b k = 1 := by simp [b, Fin.sum_univ_three]; norm_num
  have hlam : 0 < lam := by norm_num [lam]
  have hC_nn : ∀ j k, 0 ≤ C j k := fun j k ↦ by
    fin_cases j <;> fin_cases k <;> simp [C, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)]
  have hXtilde_mem : Xtilde ∈ Matrix.sparseTransportPolytope I a b := by
    refine Matrix.mem_sparseTransportPolytope_iff.2 ⟨fun j k ↦ ?_,
      (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun k ↦ ?_⟩,
      fun j k hjk ↦ by simp [Xtilde, hjk]⟩
    · dsimp only [Xtilde, Matrix.of_apply]; split_ifs <;> norm_num
    · fin_cases j <;> simp [Xtilde, I, a, Fin.sum_univ_three] <;> norm_num
    · fin_cases k <;> simp [Xtilde, I, b, Fin.sum_univ_three] <;> norm_num
  have hstrict : Matrix.HasStrictSupportFeasible I a b :=
    Matrix.hasStrictSupportFeasible_iff.2 ⟨Xtilde, hXtilde_mem, fun q hq ↦ by simp [Xtilde, hq]⟩
  have huniq : ∀ T ∈ Matrix.sparseTransportPolytope I a b, T = Xtilde := fun T hT ↦ by
    obtain ⟨_, hmarg, hsupp⟩ := Matrix.mem_sparseTransportPolytope_iff.1 hT
    obtain ⟨hrow, hcol⟩ := (Matrix.hasMarginals_def T a b).1 hmarg
    have h02 : T 0 2 = 0 := hsupp 0 2 (by decide); have h10 : T 1 0 = 0 := hsupp 1 0 (by decide)
    have h20 : T 2 0 = 0 := hsupp 2 0 (by decide); have h21 : T 2 1 = 0 := hsupp 2 1 (by decide)
    have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2
    have hc0 := hcol 0; have hc2 := hcol 2
    simp only [Fin.sum_univ_three, a, b] at hr0 hr1 hr2 hc0 hc2; norm_num at hr0 hr1 hr2 hc0 hc2
    ext j k; fin_cases j <;> fin_cases k <;> simp [Xtilde, I] <;> linarith
  have hXtilde_min : IsMinOn (fun T ↦ matInner Chat T + lam * negEntropy T)
      (Matrix.sparseTransportPolytope I a b) Xtilde :=
    isMinOn_iff.2 fun T hT ↦ by rw [huniq T hT]
  have hdual_exists : ∃ uStar vStar,
      IsMinOn (Function.uncurry (dualObj a b lam Ψhat)) Set.univ (uStar, vStar) := by
    have hΨhat_eq : Ψhat = Matrix.sparseGibbsKernel I lam Chat :=
      sampledKernel_eq_sparseGibbsKernel_effectiveCost C hlam.ne' pStar I
        fun _ _ _ ↦ by norm_num [pStar]
    have hI_ne : I.Nonempty := ⟨(0, 0), by decide⟩
    obtain ⟨u₀, v₀, hmin₀⟩ :=
      (Matrix.exists_isMinOn_sparseEntropicDual_iff hI_ne hlam ha1 Chat).2 hstrict
    have hP_mem := Matrix.sparseGibbsCoupling_mem_of_isMinOn hI_ne hlam.ne' Chat hmin₀
    have hgap₀ := (Matrix.sparseEntropicObj_add_sparseEntropicDual_eq_zero_iff
      hlam ha1 Chat u₀ v₀ hP_mem).2 rfl
    let c : ℝ := lam * Real.log (∑ p ∈ I, Real.exp ((-Chat p.1 p.2 + u₀ p.1 + v₀ p.2) / lam))
    refine ⟨fun j ↦ u₀ j - c, v₀, isMinOn_iff.2 fun ⟨u', v'⟩ _ ↦ ?_⟩
    simp only [Function.uncurry_apply_pair]
    rw [hΨhat_eq, dualObj_shift_eq_sparseEntropicDual hI_ne b ha1 hlam Chat u₀ v₀]
    linarith [neg_dualObj_le_primal hlam Chat u' v' hP_mem,
      matInner_add_mul_negEntropy_eq_sparseEntropicObj ha1 hP_mem Chat lam]
  let T_alt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k ↦
    if (j = 0 ∧ k = 0) ∨ (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 2) then 1 / 5
    else if j = 1 ∧ k = 1 then 2 / 5 else 0
  have hT_alt_mem : T_alt ∈ transportPolytope a b := by
    refine Matrix.mem_transportPolytope.2 ⟨fun j k ↦ ?_,
      (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun k ↦ ?_⟩⟩
    · fin_cases j <;> fin_cases k <;> norm_num [T_alt]
    · fin_cases j <;> simp [T_alt, a, Fin.sum_univ_three]; norm_num
    · fin_cases k <;> simp [T_alt, b, Fin.sum_univ_three]; norm_num
  have hT_alt_cost : matInner C T_alt < 1 / 2 := by
    have h2 : (8 / 3 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ eight_div_three_lt_exp_one (by norm_num) (by norm_num)
    have hpow : (10 : ℝ) ^ 2 < (Real.exp (5 / 2)) ^ 2 :=
      (show (10 : ℝ) ^ 2 < (8 / 3 : ℝ) ^ 5 by norm_num).trans
        (h2.trans_eq (by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num))
    have hlog10 : Real.log 10 < 5 / 2 := Real.log_exp (5 / 2) ▸
      Real.log_lt_log (by norm_num) (lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hpow)
    have hval : matInner C T_alt = (1 / 5 : ℝ) * Real.log 10 := by
      simp only [matInner_def, Fin.sum_univ_three, C, T_alt, Matrix.of_apply]; norm_num; ring
    linarith
  obtain ⟨Xbar₀, hXbar₀_mem, hXbar₀_min⟩ :=
    exists_isMinOn_linear_transportPolytope ⟨T_alt, hT_alt_mem⟩ C
  have hXbar_exists : ∃ Xbar ∈ transportPolytope a b,
      IsMinOn (matInner C) (transportPolytope a b) Xbar ∧ matInner C Xbar ≤ 1 :=
    ⟨Xbar₀, hXbar₀_mem, hXbar₀_min,
      (isMinOn_iff.1 hXbar₀_min T_alt hT_alt_mem).trans (by linarith)⟩
  have he40_sq : (Real.exp (-40)) ^ 2 < (1 / 1000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (exp_neg_lt_inv_thousand (by norm_num)) (Real.exp_pos _).le (by norm_num)
  have he60_sq : (Real.exp (-60)) ^ 2 < (1 / 1000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (exp_neg_lt_inv_thousand (by norm_num)) (Real.exp_pos _).le (by norm_num)
  have hΨ02 : Ψ 0 2 = 1 / 10 := by
    simp only [Ψ, gibbsKernel_apply, C, Matrix.of_apply, lam, div_one]; norm_num
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10)]; norm_num
  have hE_Ψ : ‖Ψ - Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ))‖ ≤ 1 / 8 := by
    refine (l2_opNorm_le_matNorm _).trans (le_of_sq_le_sq ?_ (by norm_num)); rw [matNorm_sq]
    have hexp_sum : ∑ j : Fin 3, ∑ k : Fin 3,
        ((Ψ - Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ))) j k) ^ 2 =
        2 * (Real.exp (-40)) ^ 2 + (Ψ 0 2) ^ 2 + 3 * (Real.exp (-60)) ^ 2 := by
      simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.diagonal_apply,
        show Ψ 0 0 = 1 by simp [Ψ, C, lam], show Ψ 1 1 = 1 by simp [Ψ, C, lam],
        show Ψ 2 2 = 1 by simp [Ψ, C, lam], show Ψ 0 1 = Real.exp (-40) by simp [Ψ, C, lam],
        show Ψ 1 2 = Real.exp (-40) by simp [Ψ, C, lam],
        show Ψ 1 0 = Real.exp (-60) by simp [Ψ, C, lam],
        show Ψ 2 0 = Real.exp (-60) by simp [Ψ, C, lam],
        show Ψ 2 1 = Real.exp (-60) by simp [Ψ, C, lam]]; norm_num; ring
    rw [hexp_sum, hΨ02]; linarith
  obtain ⟨hΨ_det, _, _, hΨ_cond⟩ :=
    isUnit_det_and_cond_le_of_norm_sub_diagonal Ψ (by norm_num) (by norm_num) hE_Ψ
  have hE_Ψhat : ‖Ψhat - Matrix.diagonal (fun _ : Fin 3 ↦ (10 / 9 : ℝ))‖ ≤ 5 / 36 := by
    refine (l2_opNorm_le_matNorm _).trans (le_of_sq_le_sq ?_ (by norm_num)); rw [matNorm_sq]
    have hexp_sum : ∑ j : Fin 3, ∑ k : Fin 3,
        ((Ψhat - Matrix.diagonal (fun _ : Fin 3 ↦ (10 / 9 : ℝ))) j k) ^ 2 =
        2 * ((10 / 9 : ℝ) * Real.exp (-40)) ^ 2 := by
      simp only [Fin.sum_univ_three, Matrix.sub_apply, Ψhat, sampledKernel_def, Matrix.of_apply,
        I, pStar, Ψ, gibbsKernel_apply, C, lam, Matrix.diagonal_apply]; norm_num; ring
    rw [hexp_sum]; nlinarith
  obtain ⟨hΨhat_det, _, _, hΨhat_cond⟩ :=
    isUnit_det_and_cond_le_of_norm_sub_diagonal Ψhat (by norm_num) (by norm_num) hE_Ψhat
  have hΨhat_cond4 : ‖Ψhat‖ * ‖Ψhat⁻¹‖ ≤ 4 := hΨhat_cond.trans (by norm_num)
  have hΨ_ge1 : 1 ≤ ‖Ψ‖ := by
    simpa [show Ψ 0 0 = 1 by simp [Ψ, C, lam]] using Matrix.norm_apply_le_l2_opNorm Ψ 0 0
  have hdiff_le : ‖Ψhat - Ψ‖ ≤ 1 / 4 := by
    refine (l2_opNorm_le_matNorm _).trans (le_of_sq_le_sq ?_ (by norm_num)); rw [matNorm_sq]
    have h01 : (Ψhat - Ψ) 0 1 = (1 / 9 : ℝ) * Real.exp (-40) := by
      simp [Ψhat, Ψ, pStar, I, C, lam]; ring
    have h12 : (Ψhat - Ψ) 1 2 = (1 / 9 : ℝ) * Real.exp (-40) := by
      simp [Ψhat, Ψ, pStar, I, C, lam]; ring
    have hsum : ∑ j : Fin 3, ∑ k : Fin 3, ((Ψhat - Ψ) j k) ^ 2 =
        3 * (1 / 9 : ℝ) ^ 2 + 2 * ((1 / 9 : ℝ) * Real.exp (-40)) ^ 2 +
          (-Ψ 0 2) ^ 2 + 3 * (-Real.exp (-60)) ^ 2 := by
      simp only [Fin.sum_univ_three, h01, h12,
        show (Ψhat - Ψ) 0 0 = 1 / 9 by simp [Ψhat, Ψ, pStar, I, C, lam]; norm_num,
        show (Ψhat - Ψ) 1 1 = 1 / 9 by simp [Ψhat, Ψ, pStar, I, C, lam]; norm_num,
        show (Ψhat - Ψ) 2 2 = 1 / 9 by simp [Ψhat, Ψ, pStar, I, C, lam]; norm_num,
        show (Ψhat - Ψ) 0 2 = -Ψ 0 2 by simp [Ψhat, I],
        show (Ψhat - Ψ) 1 0 = -Real.exp (-60) by simp [Ψhat, Ψ, I, C, lam],
        show (Ψhat - Ψ) 2 0 = -Real.exp (-60) by simp [Ψhat, Ψ, I, C, lam],
        show (Ψhat - Ψ) 2 1 = -Real.exp (-60) by simp [Ψhat, Ψ, I, C, lam]]; ring
    rw [hsum, hΨ02]; nlinarith
  have herr_lt : ‖Ψhat - Ψ‖ < ‖Ψ‖ := by linarith
  have hratio_le : ‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hent_bound : -2 * lam * negEntropy (outerProd a b) < 12 := by
    have hpow := pow_lt_pow_left₀ two_lt_exp_one (by norm_num) (by norm_num : 5 ≠ 0)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    have hlog25 : Real.log 25 < 5 := Real.log_exp 5 ▸
      Real.log_lt_log (by norm_num) (by linarith [show (25 : ℝ) < (2 : ℝ) ^ 5 by norm_num])
    have hcell : ∀ j k, (1 / 25 : ℝ) ≤ outerProd a b j k := fun j k ↦ by
      fin_cases j <;> fin_cases k <;> norm_num [outerProd_apply, a, b]
    have hsum1 : ∑ j : Fin 3, ∑ k : Fin 3, outerProd a b j k = 1 := by
      simp [outerProd_apply, Fin.sum_univ_three, a, b]; norm_num
    have hneg_ge : -(1 + Real.log 25) ≤ negEntropy (outerProd a b) := by
      rw [show -(1 + Real.log 25) =
          ∑ j : Fin 3, ∑ k : Fin 3, outerProd a b j k * (Real.log (1 / 25) - 1) by
        simp_rw [← Finset.sum_mul, hsum1, one_mul, one_div, Real.log_inv]; ring, negEntropy_def]
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.log_le_log (by norm_num) (hcell j k)) 1)
        (lt_of_lt_of_le (by norm_num) (hcell j k)).le
    dsimp only [lam]; linarith
  have hChat_Xtilde : (15 : ℝ) < matInner Chat Xtilde := by
    have hval : matInner Chat Xtilde = 16 + Real.log (9 / 10) := by
      simp only [matInner_def, Fin.sum_univ_three, Chat, effectiveCost_def, Xtilde,
        Matrix.of_apply, I, C, lam, pStar]; norm_num; ring
    have hlt : Real.log (10 / 9) < 1 := Real.log_exp 1 ▸
      Real.log_lt_log (by norm_num) (by linarith [two_lt_exp_one])
    rw [show (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv] at hval; linarith
  refine ⟨ha_pos, hb_pos, ha1, hb1, hlam, hC_nn, fun _ _ ↦ by norm_num [pStar], hstrict,
    hXtilde_mem, hXtilde_min, hdual_exists, hXbar_exists, hΨ_det, hΨhat_det,
    hΨ_cond.trans (by norm_num), hΨhat_cond4, herr_lt, fun Xbar _ hXbar_min ↦ ?_⟩
  have hXbar_lt := (isMinOn_iff.1 hXbar_min T_alt hT_alt_mem).trans_lt hT_alt_cost
  have hterm1 : (‖Ψhat‖ * ‖Ψhat⁻¹‖) * lam * (‖Ψhat - Ψ‖ / (‖Ψ‖ - ‖Ψhat - Ψ‖)) ≤ 4 / 3 := by
    dsimp only [lam]; rw [mul_one]
    exact (mul_le_mul hΨhat_cond4 hratio_le (div_nonneg (norm_nonneg _) (by linarith))
      (by norm_num)).trans_eq (by norm_num)
  linarith

/-! ### 2. Negative-cost Gibbs kernel variance and interval-width counterexample -/

open scoped Matrix.Norms.L2Operator in
/-- **Counterexample to the normalized Gibbs kernel variance and interval-width bounds under
negative costs**: on `Fin 100 × Fin 100` (`152 < 100 + 100`) with uniform unit-mass marginals
`a = b = fun _ ↦ 1 / 100`, `lam = 1`, `gamma = 0`, `nu = 1`, `c1 = 1 / 10`,
`eps = Real.exp 4 - 1`, `n_s = 5000`, and shifted constant cost `C = -10`, the spectral-norm and
sample-size bounds hold (`200 ^ nu / c1 ≤ ‖Ψ‖`, `n_s * samplingProb ≤ 1`, and sample-size lower
bound `≤ n_s` with `pStar = 1 / 2`), yet both the normalized entry variance bound and
interval-width bound fail strictly since `Ψ 0 0 > 1`. -/
theorem gibbsKernel_variance_counterexample_negative_cost :
    let a : Fin 100 → ℝ := fun _ ↦ (1 : ℝ) / 100; let b : Fin 100 → ℝ := fun _ ↦ (1 : ℝ) / 100
    let lam : ℝ := 1; let gamma : ℝ := 0; let nu : ℝ := 1; let c1 : ℝ := 1 / 10
    let eps : ℝ := Real.exp 4 - 1; let n_s : ℕ := 5000
    let C : Matrix (Fin 100) (Fin 100) ℝ := Matrix.of fun _ _ ↦ -10; let X0 := outerProd a b
    let pStar := inclusionProb n_s (samplingProb gamma a b X0)
    let Ψ := gibbsKernel C lam; let M : ℝ := (100 : ℝ) + (100 : ℝ)
    152 < 100 + 100 ∧ (∀ j, 0 < a j) ∧ (∀ k, 0 < b k) ∧ ∑ j, a j = 1 ∧ ∑ k, b k = 1 ∧
      0 < lam ∧ 0 ≤ gamma ∧ gamma < 1 ∧ nu ∈ Set.Ioc (1 / 2) 1 ∧ 0 < c1 ∧ 0 < eps ∧
      X0 ∈ transportPolytope a b ∧ (∀ j k, (n_s : ℝ) * samplingProb gamma a b X0 j k ≤ 1) ∧
      8 * M ^ (1 - 2 * nu) * (Real.log M) ^ 4 /
          ((1 - gamma) * minMarginWeight a b * (Real.log (1 + eps)) ^ 4) ≤ (n_s : ℝ) ∧
      (∀ j k, pStar j k = 1 / 2) ∧ M ^ nu / c1 ≤ ‖Ψ‖ ∧
      c1 ^ 2 * (Real.log (1 + eps)) ^ 4 / (8 * M * (Real.log M) ^ 4) <
        ∫ x, (poissonKernelCenteredEntry Ψ pStar (0, 0) x / ‖Ψ‖) ^ 2
          ∂(bernoulli01Measure (pStar 0 0)) ∧
      c1 * (Real.log (1 + eps)) ^ 4 / (8 * M ^ (1 - nu) * (Real.log M) ^ 4) <
        (Ψ 0 0 / pStar 0 0) / ‖Ψ‖ := by
  intro a b lam gamma nu c1 eps n_s C X0 pStar Ψ M
  have ha_pos : ∀ j, 0 < a j := fun _ ↦ by norm_num [a]
  have hb_pos : ∀ k, 0 < b k := fun _ ↦ by norm_num [b]
  have ha1 : ∑ j, a j = 1 := by simp [a]
  have hb1 : ∑ k, b k = 1 := by simp [b]
  have hX0_mem :=
    outerProd_mem_transportPolytope (fun j ↦ (ha_pos j).le) (fun k ↦ (hb_pos k).le) ha1 hb1
  have hw : minMarginWeight a b = 1 / 10000 := by
    have hle := minMarginWeight_le_inv_card ⟨0, ha_pos 0⟩ ⟨0, hb_pos 0⟩
    have hge := minMarginWeight_ge_of_quasiUniform (by norm_num) (by norm_num) ha_pos hb_pos
      (q := 1) (fun _ _ ↦ by norm_num [a]) (fun _ _ ↦ by norm_num [b])
    norm_num at hle hge; exact le_antisymm hle hge
  have hsamp : ∀ j k, samplingProb gamma a b X0 j k = 1 / 10000 := fun j k ↦ by
    simp [samplingProb_def, gamma, a, b]; norm_num
  have hpStar : ∀ j k, pStar j k = 1 / 2 := fun j k ↦ by
    dsimp only [pStar]; rw [inclusionProb_def, hsamp j k]; norm_num [n_s]
  have heps_pos : 0 < eps := by
    dsimp only [eps]; linarith [two_lt_exp_one, Real.exp_lt_exp.2 (show (1 : ℝ) < 4 by norm_num)]
  have hlog1eps : Real.log (1 + eps) = 4 := by dsimp only [eps]; rw [add_sub_cancel, Real.log_exp]
  have hM_eq : M = 200 := by norm_num [M]
  have hns_lb : 8 * M ^ (1 - 2 * nu) * (Real.log M) ^ 4 /
      ((1 - gamma) * minMarginWeight a b * (Real.log (1 + eps)) ^ 4) ≤ (n_s : ℝ) := by
    rw [hM_eq, hw, hlog1eps]; dsimp only [nu, gamma, n_s]
    rw [show (1 - 2 * (1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    have hlog4_lt := pow_lt_pow_left₀ log_two_hundred_lt_six
      (Real.log_pos (by norm_num)).le (by norm_num : 4 ≠ 0)
    norm_num; linarith
  have hΨ_entry : ∀ j k, Ψ j k = Real.exp 10 := fun j k ↦ by simp [Ψ, gibbsKernel_apply, C, lam]
  have hΨ_lower : M ^ nu / c1 ≤ ‖Ψ‖ := by
    have h00 := Matrix.norm_apply_le_l2_opNorm Ψ 0 0
    rw [hΨ_entry 0 0, Real.norm_of_nonneg (Real.exp_pos 10).le] at h00
    rw [hM_eq]; dsimp only [nu, c1]; rw [Real.rpow_one]; linarith [two_thousand_lt_exp_ten]
  have hΨ_norm_pos : 0 < ‖Ψ‖ := lt_of_lt_of_le (by norm_num [M, nu, c1]) hΨ_lower
  have hΨ_upper : ‖Ψ‖ ≤ 100 * Real.exp 10 := by
    refine (l2_opNorm_le_matNorm Ψ).trans (le_of_sq_le_sq ?_ (by positivity)); rw [matNorm_sq]
    exact (by simp_rw [hΨ_entry]; simp; ring :
      ∑ j : Fin 100, ∑ k : Fin 100, (Ψ j k) ^ 2 = (100 * Real.exp 10) ^ 2).le
  have hlog200_gt4 : (4 : ℝ) ^ 4 < (Real.log 200) ^ 4 :=
    pow_lt_pow_left₀ four_lt_log_two_hundred (by norm_num) (by norm_num)
  have hvar_gt : c1 ^ 2 * (Real.log (1 + eps)) ^ 4 / (8 * M * (Real.log M) ^ 4) <
      ∫ x, (poissonKernelCenteredEntry Ψ pStar (0, 0) x / ‖Ψ‖) ^ 2
        ∂(bernoulli01Measure (pStar 0 0)) := by
    have hpull : (fun x ↦ (poissonKernelCenteredEntry Ψ pStar (0, 0) x / ‖Ψ‖) ^ 2) =
        fun x ↦ (1 / ‖Ψ‖ ^ 2) * (poissonKernelCenteredEntry Ψ pStar (0, 0) x) ^ 2 := by
      ext x; ring
    have hp_mem : pStar 0 0 ∈ Set.Ioc 0 1 := by rw [hpStar 0 0]; constructor <;> norm_num
    rw [hpull, integral_const_mul,
      integral_poissonKernelEntry_sub_sq Ψ (q := (0, 0)) hp_mem, hpStar 0 0, hΨ_entry 0 0]
    have hlhs_ge : (1 / 10000 : ℝ) ≤
        (1 / ‖Ψ‖ ^ 2) * ((Real.exp 10) ^ 2 * (1 - 1 / 2) / (1 / 2)) := by
      rw [show (1 / ‖Ψ‖ ^ 2) * ((Real.exp 10) ^ 2 * (1 - 1 / 2) / (1 / 2)) =
        (Real.exp 10) ^ 2 / ‖Ψ‖ ^ 2 by ring, le_div_iff₀ (sq_pos_of_pos hΨ_norm_pos)]
      nlinarith [pow_le_pow_left₀ hΨ_norm_pos.le hΨ_upper 2]
    rw [hlog1eps, hM_eq]; dsimp only [c1]
    exact ((div_lt_iff₀ (by positivity)).2 (by linarith)).trans_le hlhs_ge
  have hwidth_gt : c1 * (Real.log (1 + eps)) ^ 4 / (8 * M ^ (1 - nu) * (Real.log M) ^ 4) <
      (Ψ 0 0 / pStar 0 0) / ‖Ψ‖ := by
    rw [hΨ_entry 0 0, hpStar 0 0, hlog1eps, hM_eq]; dsimp only [c1, nu]
    rw [sub_self, Real.rpow_zero]
    have hlhs_ge : (1 / 50 : ℝ) ≤ (Real.exp 10 / (1 / 2)) / ‖Ψ‖ :=
      (le_div_iff₀ hΨ_norm_pos).2 (by linarith [Real.exp_pos 10])
    exact ((div_lt_iff₀ (by positivity)).2 (by linarith)).trans_le hlhs_ge
  exact ⟨by norm_num, ha_pos, hb_pos, ha1, hb1, by norm_num [lam], by norm_num [gamma],
    by norm_num [gamma], by constructor <;> norm_num [nu], by norm_num [c1], heps_pos, hX0_mem,
    fun j k ↦ by rw [hsamp j k]; norm_num [n_s], hns_lb, hpStar, hΨ_lower, hvar_gt, hwidth_gt⟩

/-! ### 3. Non-independent event intersection and unclamped step-probability counterexamples -/

/-- **Counterexample to multiplying non-independent event probabilities**:
on the `Fin 100 × Fin 100` Poisson-sampling product space `Measure.pi μ` (`152 < 100 + 100`,
`μ _ = bernoulli01Measure (1 / 2)`), there exist measurable events `E₁, E₂` whose complements are
disjoint of positive probabilities `δ₁ = δ₂ = 1 / 4`, so
`(Measure.pi μ).real (E₁ ∩ E₂) = 1 - δ₁ - δ₂ < (1 - δ₁) * (1 - δ₂)`. -/
theorem boole_intersection_prob_counterexample :
    let μ : Fin 100 × Fin 100 → Measure ℝ := fun _ ↦ bernoulli01Measure (1 / 2)
    152 < 100 + 100 ∧
      ∃ (E₁ E₂ : Set (Fin 100 × Fin 100 → ℝ)) (δ₁ δ₂ : ℝ),
        MeasurableSet E₁ ∧ MeasurableSet E₂ ∧ Disjoint E₁ᶜ E₂ᶜ ∧ 0 < δ₁ ∧ 0 < δ₂ ∧
        (Measure.pi μ).real E₁ᶜ = δ₁ ∧ (Measure.pi μ).real E₂ᶜ = δ₂ ∧
        (Measure.pi μ).real E₁ = 1 - δ₁ ∧ (Measure.pi μ).real E₂ = 1 - δ₂ ∧
        (Measure.pi μ).real (E₁ ∩ E₂) = 1 - δ₁ - δ₂ ∧
        (Measure.pi μ).real (E₁ ∩ E₂) < (1 - δ₁) * (1 - δ₂) := by
  intro μ; let q₀ : Fin 100 × Fin 100 := (0, 0); let q₁ : Fin 100 × Fin 100 := (0, 1)
  have hprob_half : IsProbabilityMeasure (bernoulli01Measure (1 / 2)) :=
    isProbabilityMeasure_bernoulli01Measure ⟨by norm_num, by norm_num⟩
  have hpi_fin := @Measure.pi_pi_finset _ _ _ _ μ (fun _ ↦ hprob_half)
  have _hprob_pi : IsProbabilityMeasure (Measure.pi μ) :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ μ (fun _ ↦ hprob_half)
  let S_pair : Finset (Fin 100 × Fin 100) := {q₀, q₁}
  let A : Set (Fin 100 × Fin 100 → ℝ) := (S_pair : Set _).pi fun _ ↦ Set.Iic (1 / 2)
  let B : Set (Fin 100 × Fin 100 → ℝ) := (S_pair : Set _).pi fun _ ↦ Set.Ioi (1 / 2)
  have hA_meas : MeasurableSet A :=
    MeasurableSet.pi S_pair.countable_toSet fun _ _ ↦ measurableSet_Iic
  have hB_meas : MeasurableSet B :=
    MeasurableSet.pi S_pair.countable_toSet fun _ _ ↦ measurableSet_Ioi
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun x hxA hxB ↦ by
    linarith [show x q₀ ≤ 1 / 2 from hxA q₀ (by simp [S_pair]),
      show (1 / 2 : ℝ) < x q₀ from hxB q₀ (by simp [S_pair])]
  have hA_real : (Measure.pi μ).real A = 1 / 4 := by
    rw [measureReal_def, hpi_fin, Finset.prod_pair (by decide : q₀ ≠ q₁)]; dsimp only [μ]
    rw [bernoulli01Measure_Iic_half, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hB_real : (Measure.pi μ).real B = 1 / 4 := by
    rw [measureReal_def, hpi_fin, Finset.prod_pair (by decide : q₀ ≠ q₁)]; dsimp only [μ]
    rw [bernoulli01Measure_Ioi_half, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hinter_val : (Measure.pi μ).real (Aᶜ ∩ Bᶜ) = 1 - 1 / 4 - 1 / 4 := by
    rw [(compl_union A B).symm, measureReal_compl (hA_meas.union hB_meas), probReal_univ,
      measureReal_union hdisj hB_meas, hA_real, hB_real]; ring
  refine ⟨by norm_num, Aᶜ, Bᶜ, 1 / 4, 1 / 4, hA_meas.compl, hB_meas.compl,
    by simpa only [compl_compl] using hdisj, by norm_num, by norm_num,
    by simpa only [compl_compl] using hA_real, by simpa only [compl_compl] using hB_real,
    by rw [measureReal_compl hA_meas, probReal_univ, hA_real],
    by rw [measureReal_compl hB_meas, probReal_univ, hB_real],
    hinter_val, by rw [hinter_val]; norm_num⟩

/-- **Counterexample to unclamped step-probability exponentiation on product events**:
on `Fin 100 × Fin 100` S-ERALM carriers (`N = 1`, `tMax = 2`, `m 0 = n 0 = 100`, `c1 = eps = 1`,
`iota = 10`, `zeta = 1 / 1000`), `152 < m 0 + n 0` and `Real.exp (Real.sqrt c3) < M` hold, yet
`stepProb < -1 / 2` while `stepProb ^ tMax > 1 / 4`, strictly exceeding
`P_two.real (univ.pi fun _ ↦ G) = 1 / 4` despite `stepProb ≤ P_step.real G`. -/
theorem even_horizon_negative_base_counterexample :
    let m : Fin 1 → ℕ := fun _ ↦ 100; let n : Fin 1 → ℕ := fun _ ↦ 100
    let a : ∀ i, Fin (m i) → ℝ := fun _ _ ↦ (1 : ℝ) / 100
    let b : ∀ i, Fin (n i) → ℝ := fun _ _ ↦ (1 : ℝ) / 100
    let tMax : ℕ := 2; let c1 : ℝ := 1; let eps : ℝ := 1; let iota : ℝ := 10
    let zeta : ℝ := 1 / 1000; let c3 : ℝ := c1 * (1 + eps + zeta) * (Real.log (1 + eps)) ^ 2
    let M : ℝ := (m 0 : ℝ) + (n 0 : ℝ)
    let stepProb : ℝ :=
      (1 - 2 * Real.exp (-16 * zeta ^ 2 * (Real.log M) ^ 4 / eps ^ 4)) *
        (1 - Real.exp (-2 * iota ^ 2 * ((m 0 : ℝ) * (n 0 : ℝ))))
    let pStar := inclusionProb 5000 (samplingProb 0 (a 0) (b 0) (outerProd (a 0) (b 0)))
    let P_step : Measure (Fin (m 0) × Fin (n 0) → ℝ) :=
      Measure.pi fun q ↦ bernoulli01Measure (pStar q.1 q.2)
    let P_two : Measure (Fin tMax → (Fin (m 0) × Fin (n 0) → ℝ)) := Measure.pi fun _ ↦ P_step
    let G : Set (Fin (m 0) × Fin (n 0) → ℝ) :=
      {x | ((0 : Fin (m 0)), (0 : Fin (n 0))) ∈ sampledSupport x}
    (∀ i j, 0 < a i j) ∧ (∀ i k, 0 < b i k) ∧
      (∀ i, ∑ j, a i j = 1) ∧ (∀ i, ∑ k, b i k = 1) ∧
      0 < c1 ∧ 0 < eps ∧ 0 < iota ∧ 0 < zeta ∧
      152 < m 0 + n 0 ∧ Real.exp (Real.sqrt c3) < M ∧
      stepProb < -1 / 2 ∧ 1 / 4 < stepProb ^ tMax ∧ stepProb ≤ P_step.real G ∧
      P_two.real (Set.pi Set.univ fun _ : Fin tMax ↦ G) = 1 / 4 ∧
      P_two.real (Set.pi Set.univ fun _ : Fin tMax ↦ G) < stepProb ^ tMax := by
  intro m n a b tMax c1 eps iota zeta c3 M stepProb pStar P_step P_two G
  have hM_eq : M = 200 := by norm_num [M, m, n]
  have hc3_lt : Real.exp (Real.sqrt c3) < M := by
    have hlog2_lt1 : Real.log 2 < 1 :=
      Real.log_exp 1 ▸ Real.log_lt_log (by norm_num) two_lt_exp_one
    have hc3_lt4 : c3 < 2 ^ 2 := by
      dsimp only [c3, c1, eps, zeta]; rw [show (1 + 1 : ℝ) = 2 by norm_num]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hsqrt_lt2 := (Real.sqrt_lt_sqrt (by positivity) hc3_lt4).trans_eq
      (Real.sqrt_sq (by norm_num))
    have hexp4_lt := (Real.log_lt_log_iff (Real.exp_pos 4) (by norm_num)).1
      (Real.log_exp 4 ▸ four_lt_log_two_hundred)
    rw [hM_eq]; exact (Real.exp_lt_exp.2 (by linarith)).trans hexp4_lt
  have hstep_lt : stepProb < -1 / 2 := by
    have hlog4_lt : (Real.log 200) ^ 4 < 6 ^ 4 :=
      pow_lt_pow_left₀ log_two_hundred_lt_six (Real.log_pos (by norm_num)).le (by norm_num)
    have harg1 : (-1 / 40 : ℝ) < -16 * zeta ^ 2 * (Real.log M) ^ 4 / eps ^ 4 := by
      rw [hM_eq]; dsimp only [zeta, eps]; linarith
    have hexp1_gt : (39 / 40 : ℝ) < Real.exp (-16 * zeta ^ 2 * (Real.log M) ^ 4 / eps ^ 4) :=
      (by linarith [Real.add_one_lt_exp (by norm_num : (-1 / 40 : ℝ) ≠ 0)] :
        (39 / 40 : ℝ) < Real.exp (-1 / 40)).trans (Real.exp_lt_exp.2 harg1)
    have hexp2_lt : Real.exp (-2 * iota ^ 2 * ((m 0 : ℝ) * (n 0 : ℝ))) < 1 / 1000 := by
      dsimp only [iota, m, n]
      simpa using exp_neg_lt_inv_thousand (x := 2 * 10 ^ 2 * (100 * 100)) (by norm_num)
    dsimp only [stepProb]; nlinarith
  have hsq_gt : (1 / 4 : ℝ) < stepProb ^ tMax := by dsimp only [tMax]; nlinarith
  have hpStar_half : ∀ j k, pStar j k = 1 / 2 := fun j k ↦ by
    dsimp only [pStar]; rw [inclusionProb_def]; simp [samplingProb_def, a, b, m, n]; norm_num
  have _h1 : ∀ q : Fin (m 0) × Fin (n 0),
      IsProbabilityMeasure (bernoulli01Measure (pStar q.1 q.2)) := fun q ↦
    isProbabilityMeasure_bernoulli01Measure (by rw [hpStar_half]; constructor <;> norm_num)
  have _h2 : IsProbabilityMeasure P_step := inferInstance
  have hG_eq : G = (({((0 : Fin (m 0)), (0 : Fin (n 0)))} : Finset _) : Set _).pi
      fun _ ↦ Set.Ioi (1 / 2) := by ext x; simp [G, mem_sampledSupport_iff]
  have hG_prob : P_step G = ENNReal.ofReal (1 / 2) := by
    rw [hG_eq, Measure.pi_pi_finset, Finset.prod_singleton,
      bernoulli01Measure_Ioi_half, hpStar_half]
  have hG_real : P_step.real G = 1 / 2 := by
    rw [measureReal_def, hG_prob, ENNReal.toReal_ofReal (by norm_num)]
  have htwo_real : P_two.real (Set.pi Set.univ fun _ : Fin tMax ↦ G) = 1 / 4 := by
    have htwo_prob : P_two (Set.pi Set.univ fun _ : Fin tMax ↦ G) = ENNReal.ofReal (1 / 4) := by
      dsimp only [P_two]; rw [Measure.pi_pi]; simp only [tMax, Fin.prod_univ_two, hG_prob,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [measureReal_def, htwo_prob, ENNReal.toReal_ofReal (by norm_num)]
  exact ⟨fun _ _ ↦ by norm_num [a], fun _ _ ↦ by norm_num [b],
    fun i ↦ by fin_cases i; simp [a, m], fun i ↦ by fin_cases i; simp [b, n],
    by norm_num [c1], by norm_num [eps], by norm_num [iota], by norm_num [zeta],
    by norm_num [m, n], hc3_lt, hstep_lt, hsq_gt, by rw [hG_real]; linarith, htwo_real,
    by rw [htwo_real]; exact hsq_gt⟩

end Papers.arxiv_2306_16763
