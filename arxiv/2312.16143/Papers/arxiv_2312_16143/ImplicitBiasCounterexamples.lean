module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierfrancesco Beneventano, "On the
   Trajectories of SGD Without Replacement", arXiv:2312.16143 (v1),
   https://arxiv.org/abs/2312.16143. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules
public import Papers.arxiv_2312_16143.Discretization
public import Papers.arxiv_2312_16143.WithoutReplacement
public import Papers.arxiv_2312_16143.CovarianceExpansion
public import Papers.arxiv_2312_16143.ImplicitBiasOps

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Counterexamples for `theo:SGD_bias_eta`

This module formalizes five compiling 1D quadratic counterexamples refuting unadjusted claims in
Theorem `theo:SGD_bias_eta` of Pierfrancesco Beneventano,
*"On the Trajectories of SGD Without Replacement"* (`arXiv:2312.16143v1`):

1. `theo_SGD_bias_eta_b_one_counterexample`: `-(η / (b - 1))` divides by zero at `b = 1`
   (yielding `0` under Lean totalization vs true deviation `+1/4`),
2. `theo_SGD_bias_eta_prefactor_counterexample`: even for `b = 2` (`n = 4, k = 2`),
   `-(η / (b - 1))` yields `1/8 = η²/2` instead of the true `1/12 = η²/3`,
3. `theo_SGD_bias_eta_index_counterexample`: at `k = 3`, reversing `A_i` to `∏_{j > i} (-η ∇²L)`
   gives `-1/640` instead of the true `-1/40`,
4. `theo_SGD_bias_eta_missing_norm_sq_counterexample`: omitting the square on `‖∇L(z) - ∇L‖_{S_i}`
   yields `1/4` instead of `1/8`,
5. `theo_SGD_bias_eta_hess_cov_counterexample`: away from stationary points (`∇L = 1, ∇²L = 0`),
   any `∇(∇Lᵀ 𝒮 ∇L)` vanishes while `hessPairBiasTerm = +2/15`.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator fderiv_gradient)

/-! ### Compiling counterexamples for `theo:SGD_bias_eta` -/

section Counterexamples

private def quad1D (h g : ℕ → ℝ) (z : ℕ) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * h z * θ ^ 2 + g z * θ

private theorem quad1D_contDiff (h g : ℕ → ℝ) (z : ℕ) : ContDiff ℝ 2 (quad1D h g z) := by
  unfold quad1D
  exact (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)

private theorem quad1D_gradient (h g : ℕ → ℝ) (z : ℕ) (θ : ℝ) :
    gradient (quad1D h g z) θ = h z * θ + g z := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
  have hd : HasDerivAt (quad1D h g z) (h z * θ + g z) θ := by
    convert ((hsq.const_mul ((1 / 2 : ℝ) * h z)).add
      ((hasDerivAt_id θ).const_mul (g z))) using 1 <;>
      first | (ext y; simp [quad1D]) | ring
  rw [gradient_eq_deriv', hd.deriv]

private theorem quad1D_hessian (h g : ℕ → ℝ) (z : ℕ) (θ : ℝ) :
    hessianOperator (quad1D h g z) θ = h z • (1 : ℝ →L[ℝ] ℝ) := by
  have heq : gradient (quad1D h g z) = fun y => h z * y + g z := funext (quad1D_gradient h g z)
  have hd : HasDerivAt (fun y : ℝ => h z * y + g z) (h z) θ := by
    convert (((hasDerivAt_id θ).const_mul (h z)).add (hasDerivAt_const θ (g z))) using 1 <;>
      first | (ext y; simp) | ring
  ext
  rw [← fderiv_gradient, heq, hd.hasFDerivAt.fderiv]
  simp [smul_eq_mul]

private theorem quad1D_hessian_const (h g : ℕ → ℝ) (z : ℕ) (θ : ℝ) :
    ContDiff ℝ 2 (quad1D h g z) ∧
      ∀ x, hessianOperator (quad1D h g z) x = hessianOperator (quad1D h g z) θ :=
  ⟨quad1D_contDiff h g z, fun _ => by rw [quad1D_hessian, quad1D_hessian]⟩

private theorem wrExpectation_sgdEpoch_sub_gdEpoch_k2 (h g : ℕ → ℝ) (η : ℝ) (D : Finset ℕ)
    (hD2 : 2 ≤ D.card) {b : ℕ} (hb : 1 ≤ b) (hkb : 2 * b ≤ D.card) (θ : ℝ) :
    wrExpectation D 2 b (fun B => sgdEpoch (quad1D h g) η B θ) -
        gdEpoch (quad1D h g) η D 2 θ =
      -((D.card : ℝ) - 1)⁻¹ * η ^ 2 * empCov D h (fun z => h z * θ + g z) := by
  have hQ : ∀ z ∈ D, ContDiff ℝ 2 (quad1D h g z) ∧
      ∀ x, hessianOperator (quad1D h g z) x = hessianOperator (quad1D h g z) θ := fun z _ =>
    quad1D_hessian_const h g z θ
  have hlin : wrExpectation D 2 b (fun B => sgdEpoch (quad1D h g) η B θ) -
      gdEpoch (quad1D h g) η D 2 θ =
      wrExpectation D 2 b (fun B => sgdSubGdLinApprox (quad1D h g) η D B θ) := by
    rw [← wrExpectation_const hkb (gdEpoch (quad1D h g) η D 2 θ), ← wrExpectation_sub,
      wrExpectation_def, empAvg_def, Finset.sum_congr rfl fun B hB =>
        sgdEpoch_sub_gdEpoch_eq_of_quadratic (quad1D h g) η D B θ
          (fun i z hz => hQ z (((mem_withoutReplacementSchedules.mp hB).1 i).1 hz)) hQ,
      ← empAvg_def, ← wrExpectation_def]
  have hB_exp : ∀ B : Fin 2 → Finset ℕ, (∀ i, B i ⊆ D) →
      sgdLinApprox (quad1D h g) η B θ =
        -η * (empAvg (B 0) (fun z => h z * θ + g z) +
            empAvg (B 1) (fun z => h z * θ + g z)) +
          η ^ 2 * (empAvg (B 1) h * empAvg (B 0) (fun z => h z * θ + g z)) := fun B _ => by
    have hI0 : (Finset.Iio (0 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
    have hI1 : (Finset.Iio (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
    simp only [sgdLinApprox_def, Fin.sum_univ_two, hI0, hI1, Finset.sum_empty,
      Finset.sum_singleton, zero_add, show (0 : Fin 2).1 + 1 = 1 from rfl,
      show (1 : Fin 2).1 = 1 from rfl, hessProd_self, one_apply_eq_self, smul_eq_mul]
    have hg0 : gradient (batchLoss (quad1D h g) (B 0)) θ =
        empAvg (B 0) (fun z => h z * θ + g z) := by
      rw [gradient_batchLoss _ _ _ fun z _ =>
        (quad1D_contDiff h g z).differentiable (by norm_num) θ]
      exact congrArg (empAvg (B 0)) (funext fun z => quad1D_gradient h g z θ)
    have hg1 : gradient (batchLoss (quad1D h g) (B 1)) θ =
        empAvg (B 1) (fun z => h z * θ + g z) := by
      rw [gradient_batchLoss _ _ _ fun z _ =>
        (quad1D_contDiff h g z).differentiable (by norm_num) θ]
      exact congrArg (empAvg (B 1)) (funext fun z => quad1D_gradient h g z θ)
    have hh1 : hessianOperator (batchLoss (quad1D h g) (B 1)) θ =
        empAvg (B 1) h • (1 : ℝ →L[ℝ] ℝ) := by
      rw [hessian_batchLoss _ _ _ fun z _ => (quad1D_contDiff h g z).contDiffAt]
      simp_rw [quad1D_hessian h g _ θ, empAvg_def, Finset.smul_sum, smul_smul, ← Finset.sum_smul]
      rfl
    rw [hg0, hg1, hh1, smul_apply, one_apply_eq_self, smul_eq_mul]
  rw [hlin]
  have hcongr_sub : ∀ B ∈ withoutReplacementSchedules D 2 b,
      sgdSubGdLinApprox (quad1D h g) η D B θ =
        -η • (empAvg (B 0) (fun z => h z * θ + g z) - empAvg D (fun z => h z * θ + g z)) -
        η • (empAvg (B 1) (fun z => h z * θ + g z) - empAvg D (fun z => h z * θ + g z)) +
        η ^ 2 • (empAvg (B 1) h * empAvg (B 0) (fun z => h z * θ + g z) -
          empAvg D h * empAvg D (fun z => h z * θ + g z)) := fun B hB => by
    rw [sgdSubGdLinApprox_def, hB_exp B (fun i => ((mem_withoutReplacementSchedules.mp hB).1 i).1),
      hB_exp (fun _ => D) (fun _ => Subset.rfl)]
    simp only [smul_eq_mul]
    ring
  rw [wrExpectation_def, empAvg_def, Finset.sum_congr rfl hcongr_sub, ← empAvg_def,
    ← wrExpectation_def]
  have he0 := wrExpectation_empAvg_batch hb hkb (0 : Fin 2) (fun z => h z * θ + g z)
  have he1 := wrExpectation_empAvg_batch hb hkb (1 : Fin 2) (fun z => h z * θ + g z)
  have hcov := wrExpectation_two_batches_inner (E := ℝ) hD2 hb hkb (by decide : (0 : Fin 2) ≠ 1)
    (1 : ℝ →L[ℝ] ℝ) h (fun z => h z * θ + g z)
  simp only [one_apply_eq_self, RCLike.inner_apply, conj_trivial, empCovWeighted_def] at hcov
  have hcov' : wrExpectation D 2 b (fun B =>
        empAvg (B 1) h * empAvg (B 0) (fun z => h z * θ + g z) -
          empAvg D h * empAvg D (fun z => h z * θ + g z)) =
      -((D.card : ℝ) - 1)⁻¹ * empCov D h (fun z => h z * θ + g z) := by
    have hcov_swap : (fun z => (h z * θ + g z - empAvg D (fun w => h w * θ + g w)) *
          (h z - empAvg D h)) =
        fun z => (h z - empAvg D h) * (h z * θ + g z - empAvg D (fun w => h w * θ + g w)) :=
      funext fun z => mul_comm _ _
    rw [hcov_swap, ← empCov_def] at hcov
    rw [wrExpectation_sub, wrExpectation_const hkb]
    simp_rw [mul_comm (empAvg _ h) (empAvg _ (fun z => h z * θ + g z))]
    exact hcov
  rw [wrExpectation_add, wrExpectation_sub, wrExpectation_smul, wrExpectation_smul,
    wrExpectation_sub, wrExpectation_sub, wrExpectation_const hkb, he0, he1, sub_self, smul_zero,
    wrExpectation_smul, hcov']
  simp only [smul_eq_mul]
  ring

/-- Counterexample 1 to `theo:SGD_bias_eta`: for batch size `b = 1` (`D = {0, 1}`, `k = 2`,
`η = 1/2`), single-example SGD without replacement has valid parameters `1 ≤ b` and `k * b ≤ |D|`,
yet the paper's `-(η / (b - 1))` prefactor has zero denominator `(b : ℝ) - 1 = 0`, whereas the
true trajectory deviation `E[θ_k^{SGD}] - θ_k^{GD}` and repaired `biasMainSum` both equal
`+1/4 ≠ 0`. -/
theorem theo_SGD_bias_eta_b_one_counterexample :
    let h : ℕ → ℝ := fun z => if z = 0 then 1 else 3
    let g : ℕ → ℝ := fun z => if z = 0 then 1 else -1
    let L : ℕ → ℝ → ℝ := fun z θ => (1 / 2 : ℝ) * h z * θ ^ 2 + g z * θ
    let D : Finset ℕ := {0, 1}
    let η : ℝ := 1 / 2
    let b : ℕ := 1
    (b : ℝ) - 1 = 0 ∧
      wrExpectation D 2 b (fun B => sgdEpoch L η B 0) - gdEpoch L η D 2 0 = 1 / 4 ∧
      biasMainSum L η D 2 0 = 1 / 4 := by
  intro h g L D η b
  have hL_eq : L = quad1D h g := rfl
  have hD_card : D.card = 2 := by decide
  have hcov : empCov D h (fun z => h z * 0 + g z) = -1 := by
    simp only [empCov_def, empAvg_def, hD_card]
    dsimp only [D]
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp [h, g]; norm_num
  have htrue : wrExpectation D 2 b (fun B => sgdEpoch L η B 0) - gdEpoch L η D 2 0 = 1 / 4 := by
    rw [hL_eq, wrExpectation_sgdEpoch_sub_gdEpoch_k2 h g η D (by decide) le_rfl (by decide) 0, hcov]
    simp [D, η]; norm_num
  have hgrad_emp : empGradHessCov D (1 : ℝ →L[ℝ] ℝ) L 0 = -1 := by
    rw [empGradHessCov_def, hL_eq]
    have hD2 : ∀ z ∈ D, ContDiffAt ℝ 2 (quad1D h g z) 0 := fun z _ =>
      (quad1D_contDiff h g z).contDiffAt
    have hD1 : ∀ z ∈ D, DifferentiableAt ℝ (quad1D h g z) 0 := fun z hz =>
      (hD2 z hz).differentiableAt (by norm_num)
    simp_rw [hessian_batchLoss (quad1D h g) D 0 hD2, gradient_batchLoss (quad1D h g) D 0 hD1,
      quad1D_hessian h g _ 0, quad1D_gradient h g _ 0, mul_zero, zero_add]
    have hsub_op : ∀ z, (h z • (1 : ℝ →L[ℝ] ℝ) - empAvg D (fun w => h w • (1 : ℝ →L[ℝ] ℝ))) =
        (h z - empAvg D h) • (1 : ℝ →L[ℝ] ℝ) := fun z => by
      ext
      simp only [sub_apply, smul_apply, empAvg_def, FunLike.coe_sum, Finset.sum_apply,
        one_apply_eq_self, smul_eq_mul, mul_one]
    simp_rw [hsub_op, smul_apply, one_apply_eq_self, smul_eq_mul]
    rw [← empCov_def]
    simpa [mul_zero, zero_add] using hcov
  have hbias : biasMainSum L η D 2 0 = 1 / 4 := by
    have hS0 : hessWeightSum (-η • hessianOperator (batchLoss L D) 0) 2 0 = 1 := by
      rw [hessWeightSum_def, show Finset.Icc (0 + 2) 2 = {2} from by ext m; simp,
        Finset.sum_singleton]
      simp
    rw [biasMainSum_def, show 2 - 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton, pow_zero,
      one_apply_eq_self, hS0, hgrad_emp, hD_card]
    norm_num [η]
  exact ⟨by norm_num [b], htrue, hbias⟩

/-- Counterexample 2 to `theo:SGD_bias_eta`: even when `b = 2` (`b - 1 = 1 ≠ 0`, `k = 2`, `n = 4`),
the paper's `-(η / (b - 1))` prefactor gives `1/8 = η²/2`, whereas both the true trajectory
deviation `E[θ_k^{SGD}] - θ_k^{GD}` and `biasMainSum` equal `1/12 = η²/3`. -/
theorem theo_SGD_bias_eta_prefactor_counterexample :
    let h : ℕ → ℝ := fun z => if z < 2 then 1 else 3
    let g : ℕ → ℝ := fun z => if z < 2 then 1 else -1
    let L : ℕ → ℝ → ℝ := fun z θ => (1 / 2 : ℝ) * h z * θ ^ 2 + g z * θ
    let D : Finset ℕ := {0, 1, 2, 3}
    let η : ℝ := 1 / 2
    let b : ℕ := 2
    let S₀ := biasWeightOp (hessianOperator (batchLoss L D) 0) η 2 0
    wrExpectation D 2 b (fun B => sgdEpoch L η B 0) - gdEpoch L η D 2 0 = 1 / 12 ∧
      biasMainSum L η D 2 0 = 1 / 12 ∧
      -(η / ((b : ℝ) - 1)) * (gradient (fun x => empGradCovWeightedNormSq D S₀ L x) 0) = 1 / 8 ∧
      wrExpectation D 2 b (fun B => sgdEpoch L η B 0) - gdEpoch L η D 2 0 ≠
        -(η / ((b : ℝ) - 1)) * (gradient (fun x => empGradCovWeightedNormSq D S₀ L x) 0) := by
  intro h g L D η b S₀
  have hL_eq : L = quad1D h g := rfl
  have hD_card : D.card = 4 := by decide
  have hcov : empCov D h (fun z => h z * 0 + g z) = -1 := by
    simp only [empCov_def, empAvg_def, hD_card]
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    simp only [Finset.sum_singleton, mul_zero, zero_add]
    simp [h, g]; norm_num
  have htrue : wrExpectation D 2 b (fun B => sgdEpoch L η B 0) - gdEpoch L η D 2 0 = 1 / 12 := by
    rw [hL_eq, wrExpectation_sgdEpoch_sub_gdEpoch_k2 h g η D (by decide) (by decide) (by decide) 0,
      hcov, hD_card]
    norm_num [η]
  have hgrad_emp : empGradHessCov D (1 : ℝ →L[ℝ] ℝ) L 0 = -1 := by
    rw [empGradHessCov_def, hL_eq]
    have hD2 : ∀ z ∈ D, ContDiffAt ℝ 2 (quad1D h g z) 0 := fun z _ =>
      (quad1D_contDiff h g z).contDiffAt
    have hD1 : ∀ z ∈ D, DifferentiableAt ℝ (quad1D h g z) 0 := fun z hz =>
      (hD2 z hz).differentiableAt (by norm_num)
    simp_rw [hessian_batchLoss (quad1D h g) D 0 hD2, gradient_batchLoss (quad1D h g) D 0 hD1,
      quad1D_hessian h g _ 0, quad1D_gradient h g _ 0, mul_zero, zero_add]
    have hsub_op : ∀ z, (h z • (1 : ℝ →L[ℝ] ℝ) - empAvg D (fun w => h w • (1 : ℝ →L[ℝ] ℝ))) =
        (h z - empAvg D h) • (1 : ℝ →L[ℝ] ℝ) := fun z => by
      ext
      simp only [sub_apply, smul_apply, empAvg_def, FunLike.coe_sum, Finset.sum_apply,
        one_apply_eq_self, smul_eq_mul, mul_one]
    simp_rw [hsub_op, smul_apply, one_apply_eq_self, smul_eq_mul]
    rw [← empCov_def]
    simpa [mul_zero, zero_add] using hcov
  have hbias : biasMainSum L η D 2 0 = 1 / 12 := by
    have hS0 : hessWeightSum (-η • hessianOperator (batchLoss L D) 0) 2 0 = 1 := by
      rw [hessWeightSum_def, show Finset.Icc (0 + 2) 2 = {2} from by ext m; simp,
        Finset.sum_singleton]
      simp
    rw [biasMainSum_def, show 2 - 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton, pow_zero,
      one_apply_eq_self, hS0, hgrad_emp, hD_card]
    norm_num [η]
  have hpaper :
      -(η / ((b : ℝ) - 1)) * (gradient (fun x => empGradCovWeightedNormSq D S₀ L x) 0) = 1 / 8 := by
    have hL2 : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) 0 := fun z _ =>
      hL_eq ▸ (quad1D_contDiff h g z).contDiffAt
    have hsym := hessian_isSymmetric (contDiffAt_batchLoss L D 0 hL2)
    have hS₀_sym : S₀.toLinearMap.IsSymmetric := biasWeightOp_isSymmetric hsym η 2 0
    have hgrad_raw := hasGradientAt_half_empGradCovWeightedNormSq D S₀ hS₀_sym L 0 hL2
    have hgrad_mul : HasGradientAt (fun x => empGradCovWeightedNormSq D S₀ L x)
        ((2 : ℝ) • empGradHessCov D S₀ L 0) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hgrad_raw.hasFDerivAt.const_mul (2 : ℝ) using 1
      · ext x; ring
      · ext
        simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul,
          RCLike.inner_apply, conj_trivial]
        ring
    have hS0_val : S₀ = (1 / 8 : ℝ) • (1 : ℝ →L[ℝ] ℝ) := by
      dsimp only [S₀]
      rw [biasWeightOp_def, hessWeightSum_def,
        show Finset.Icc (0 + 2) 2 = {2} from by ext m; simp, Finset.sum_singleton]
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_smul]
      ext
      simp [η]; norm_num
    rw [hgrad_mul.gradient, hS0_val, empGradHessCov_smul, hgrad_emp]
    norm_num [η, b]
  refine ⟨htrue, hbias, hpaper, ?_⟩
  rw [htrue, hpaper]; norm_num

/-- Counterexample 3 to `theo:SGD_bias_eta`: at `k = 3`, reversing `A_i` to `∏_{j > i} (-η ∇²L)`
(i.e. `(-η ∇²L)^{k - 1 - i}`) gives `-1/640`, whereas both the true deviation
`E[θ_k^{SGD}] - θ_k^{GD}` and `biasMainSum` (with `(-η ∇²L)^i`) equal `-1/40`. -/
theorem theo_SGD_bias_eta_index_counterexample :
    let h : ℕ → ℝ := fun z => if z < 3 then 3 else 1
    let g : ℕ → ℝ := fun z => if z < 3 then 1 else -1
    let L : ℕ → ℝ → ℝ := fun z θ => (1 / 2 : ℝ) * h z * θ ^ 2 + g z * θ
    let D : Finset ℕ := {0, 1, 2, 3, 4, 5}
    let η : ℝ := 1 / 4
    let revMainSum : ℝ := -((D.card : ℝ) - 1)⁻¹ • η ^ 2 •
      ∑ i ∈ Finset.range (3 - 1),
        ((-η • hessianOperator (batchLoss L D) 0) ^ (3 - 1 - i))
          (empGradHessCov D (hessWeightSum (-η • hessianOperator (batchLoss L D) 0) 3 i) L 0)
    wrExpectation D 3 2 (fun B => sgdEpoch L η B 0) - gdEpoch L η D 3 0 = -(1 / 40) ∧
      biasMainSum L η D 3 0 = -(1 / 40) ∧
      revMainSum = -(1 / 640) ∧
      wrExpectation D 3 2 (fun B => sgdEpoch L η B 0) - gdEpoch L η D 3 0 ≠ revMainSum := by
  intro h g L D η revMainSum
  have hL_eq : L = quad1D h g := rfl
  have hD_card : D.card = 6 := by decide
  have hL2 : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) 0 := fun z _ =>
    hL_eq ▸ (quad1D_contDiff h g z).contDiffAt
  have hD1 : ∀ z ∈ D, DifferentiableAt ℝ (L z) 0 := fun z hz =>
    (hL2 z hz).differentiableAt (by norm_num)
  have hHbar : hessianOperator (batchLoss L D) 0 = (2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) := by
    rw [hessian_batchLoss L D 0 hL2, hL_eq]
    ext
    simp only [empAvg_def, hD_card, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      Finset.smul_sum, smul_eq_mul, one_apply_eq_self]
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp [quad1D_hessian, h]
    norm_num
  have hgbar : gradient (batchLoss L D) 0 = 0 := by
    rw [gradient_batchLoss L D 0 hD1, hL_eq]
    simp only [empAvg_def, hD_card, smul_eq_mul]
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp [quad1D_gradient, h, g]
  have hcov_op : ∀ S : ℝ →L[ℝ] ℝ, empGradHessCov D S L 0 = S 1 := fun S => by
    rw [empGradHessCov_def, hHbar, hgbar, hL_eq]
    simp only [empAvg_def, hD_card, sub_zero, smul_eq_mul]
    have hterm : ∀ z ∈ D,
        (hessianOperator (quad1D h g z) 0 - (2 : ℝ) • (1 : ℝ →L[ℝ] ℝ))
          (S (gradient (quad1D h g z) 0)) = S 1 := fun z hz => by
      rw [quad1D_hessian, quad1D_gradient, mul_zero, zero_add]
      dsimp only [D] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [h, g]; ring
      · simp [h, g]; ring
      · simp [h, g]; ring
      · simp only [h, g, show (3 : ℕ) < 3 ↔ False by decide, ↓reduceIte, sub_apply, smul_apply,
          one_apply_eq_self, smul_eq_mul, map_neg]
        ring
      · simp only [h, g, show (4 : ℕ) < 3 ↔ False by decide, ↓reduceIte, sub_apply, smul_apply,
          one_apply_eq_self, smul_eq_mul, map_neg]
        ring
      · simp only [h, g, show (5 : ℕ) < 3 ↔ False by decide, ↓reduceIte, sub_apply, smul_apply,
          one_apply_eq_self, smul_eq_mul, map_neg]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hD_card, nsmul_eq_mul]
    ring
  have hS0 : hessWeightSum (-η • hessianOperator (batchLoss L D) 0) 3 0 =
      (5 / 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) := by
    rw [hessWeightSum_def, hHbar, show Finset.Icc (0 + 2) 3 = {2, 3} from by ext m; simp; omega,
      Finset.sum_pair (by decide)]
    ext; simp [η]; norm_num
  have hS1 : hessWeightSum (-η • hessianOperator (batchLoss L D) 0) 3 1 = (1 : ℝ →L[ℝ] ℝ) := by
    rw [hessWeightSum_def, show Finset.Icc (1 + 2) 3 = {3} from by ext m; simp,
      Finset.sum_singleton]
    simp
  have hbias : biasMainSum L η D 3 0 = -(1 / 40) := by
    rw [biasMainSum_def, show 3 - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
      hS0, hS1, hcov_op, hcov_op, hHbar, hD_card]
    simp only [pow_zero, one_apply_eq_self, pow_one, smul_apply, smul_eq_mul]
    norm_num [η]
  have hrev : revMainSum = -(1 / 640) := by
    dsimp only [revMainSum]
    rw [show 3 - 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one,
      hS0, hS1, hcov_op, hcov_op, hHbar, hD_card]
    simp only [show 2 - 0 = 2 by rfl, show 2 - 1 = 1 by rfl, smul_pow, one_pow, pow_one,
      smul_apply, one_apply_eq_self, smul_eq_mul]
    norm_num [η]
  have htrue : wrExpectation D 3 2 (fun B => sgdEpoch L η B 0) - gdEpoch L η D 3 0 = -(1 / 40) := by
    have hQ : ∀ z ∈ D, ContDiff ℝ 2 (L z) ∧
        ∀ x, hessianOperator (L z) x = hessianOperator (L z) 0 := fun z _ =>
      hL_eq ▸ quad1D_hessian_const h g z 0
    have hgd0 : gdEpoch L η D 3 0 = 0 := by
      have hstep0 : sgdStep L η D 0 = 0 := by simp [sgdStep_def, hgbar]
      simp [gdEpoch_def, hstep0]
    have hlin : wrExpectation D 3 2 (fun B => sgdEpoch L η B 0) - gdEpoch L η D 3 0 =
        wrExpectation D 3 2 (fun B => sgdLinApprox L η B 0) := by
      rw [← wrExpectation_const (by decide : 3 * 2 ≤ D.card) (gdEpoch L η D 3 0),
        ← wrExpectation_sub, wrExpectation_def, empAvg_def, Finset.sum_congr rfl fun B hB =>
          sgdEpoch_sub_gdEpoch_eq_of_quadratic L η D B 0
            (fun i z hz => hQ z (((mem_withoutReplacementSchedules.mp hB).1 i).1 hz)) hQ,
        ← empAvg_def, ← wrExpectation_def]
      simp [sgdSubGdLinApprox_def, sgdLinApprox_def, hgbar]
    have hstep_eval : ∀ B ∈ withoutReplacementSchedules D 3 2,
        sgdLinApprox L η B 0 =
          -η * (empAvg (B 0) g + empAvg (B 1) g + empAvg (B 2) g) +
          η ^ 2 * (empAvg (B 1) h * empAvg (B 0) g + empAvg (B 2) h * empAvg (B 0) g +
            empAvg (B 2) h * empAvg (B 1) g) -
          η ^ 3 * (empAvg (B 2) h * empAvg (B 1) h * empAvg (B 0) g) := fun B hB => by
      have hB_grad : ∀ i : Fin 3, gradient (batchLoss L (B i)) 0 = empAvg (B i) g := fun i => by
        rw [gradient_batchLoss L _ 0 fun z hz =>
          hD1 z (((mem_withoutReplacementSchedules.mp hB).1 i).1 hz), hL_eq]
        exact congrArg (empAvg (B i)) (funext fun z => by rw [quad1D_gradient, mul_zero, zero_add])
      have hB_hess : ∀ i : Fin 3, hessianOperator (batchLoss L (B i)) 0 =
          empAvg (B i) h • (1 : ℝ →L[ℝ] ℝ) := fun i => by
        rw [hessian_batchLoss L _ 0 fun z hz =>
          hL2 z (((mem_withoutReplacementSchedules.mp hB).1 i).1 hz), hL_eq]
        simp_rw [quad1D_hessian h g _ 0, empAvg_def, Finset.smul_sum, smul_smul, ← Finset.sum_smul]
        rfl
      have hI0 : (Finset.Iio (0 : Fin 3)) = ∅ := by ext i; fin_cases i <;> simp
      have hI1 : (Finset.Iio (1 : Fin 3)) = {0} := by ext i; fin_cases i <;> simp
      have hI2 : (Finset.Iio (2 : Fin 3)) = {0, 1} := by ext i; fin_cases i <;> simp
      have hP11 : hessProd L η B 0 1 1 = 1 := hessProd_self L η B 0 1
      have hP22 : hessProd L η B 0 2 2 = 1 := hessProd_self L η B 0 2
      have hP12 : hessProd L η B 0 1 2 = (1 - empAvg (B 1) h * η) • (1 : ℝ →L[ℝ] ℝ) := by
        rw [hessProd_succ L η B 0 (a := 1) (b := 1) le_rfl (by decide), hessProd_self]
        ext; simp [hB_hess 1]; ring
      rw [sgdLinApprox_def, Fin.sum_univ_three, Fin.sum_univ_three,
        hI0, hI1, hI2, Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide),
        zero_add, hB_grad 0, hB_grad 1, hB_grad 2, hB_hess 1, hB_hess 2]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [hP11, hP22, hP12]
      simp only [one_apply_eq_self, smul_apply, smul_eq_mul]
      ring
    have heg : ∀ i : Fin 3, wrExpectation D 3 2 (fun B => empAvg (B i) g) = 0 := fun i => by
      rw [wrExpectation_empAvg_batch (by decide) (by decide) i g]
      simp [empAvg_def, hD_card, D, g]
    have hcov_hg : empCov D h g = 1 := by
      simp only [empCov_def, empAvg_def, hD_card]
      dsimp only [D]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      simp [h, g]; norm_num
    have h2 : ∀ {i j : Fin 3}, i ≠ j →
        wrExpectation D 3 2 (fun B => empAvg (B j) h * empAvg (B i) g) = -(1 / 5) :=
      fun {i j} hij => by
        have hpair := wrExpectation_two_batches_inner (E := ℝ) (D := D) (k := 3) (b := 2)
          (by decide) (by decide) (by decide) hij (1 : ℝ →L[ℝ] ℝ) h g
        have eh : empAvg D h = 2 := by
          simp only [empAvg_def, hD_card]
          dsimp only [D]
          repeat rw [Finset.sum_insert (by decide)]
          rw [Finset.sum_singleton]; simp [h]; norm_num
        have eg : empAvg D g = 0 := by
          simp only [empAvg_def, hD_card]
          dsimp only [D]
          repeat rw [Finset.sum_insert (by decide)]
          rw [Finset.sum_singleton]; simp [g]
        simp only [one_apply_eq_self, RCLike.inner_apply, conj_trivial, empCovWeighted_def]
          at hpair
        have hswap_cov : (fun z => (g z - empAvg D g) * (h z - empAvg D h)) =
            fun z => (h z - empAvg D h) * (g z - empAvg D g) := funext fun z => mul_comm _ _
        rw [hswap_cov, ← empCov_def, eh, eg, zero_mul, sub_zero] at hpair
        simp_rw [mul_comm (empAvg _ h) (empAvg _ g)]
        rw [hpair, hcov_hg, hD_card]; norm_num
    have h3 : wrExpectation D 3 2 (fun B =>
        empAvg (B 2) h * empAvg (B 1) h * empAvg (B 0) g) = -(4 / 5) := by
      let dh : ℕ → ℝ := fun z => h z - 2
      have hsplit : ∀ B : Fin 3 → Finset ℕ, (∀ i, B i ⊆ D) → (∀ i, (B i).card = 2) →
          empAvg (B 2) h * empAvg (B 1) h * empAvg (B 0) g =
            4 * empAvg (B 0) g + 2 * (empAvg (B 1) dh * empAvg (B 0) g) +
              2 * (empAvg (B 2) dh * empAvg (B 0) g) +
              empAvg (B 2) dh * empAvg (B 1) dh * empAvg (B 0) g := fun B _ hBc => by
        have hbh : ∀ i : Fin 3, empAvg (B i) h = empAvg (B i) dh + 2 := fun i => by
          have hc : (B i).Nonempty := Finset.card_pos.mp (by rw [hBc i]; decide)
          have heq : (fun z => h z) = fun z => dh z + 2 := funext fun z => by simp [dh]
          calc empAvg (B i) h = empAvg (B i) (fun z => dh z + 2) := congrArg (empAvg (B i)) heq
            _ = empAvg (B i) dh + empAvg (B i) (fun _ => 2) := empAvg_add (B i) dh _
            _ = empAvg (B i) dh + 2 := by rw [empAvg_const _ hc]
        rw [hbh 2, hbh 1]; ring
      have hdh_cov : ∀ {i j : Fin 3}, i ≠ j →
          wrExpectation D 3 2 (fun B => empAvg (B j) dh * empAvg (B i) g) = -(1 / 5) :=
        fun {i j} hij => by
          have hsub : ∀ B ∈ withoutReplacementSchedules D 3 2,
              empAvg (B j) dh * empAvg (B i) g =
                empAvg (B j) h * empAvg (B i) g - 2 * empAvg (B i) g := fun B hB => by
            rw [mem_withoutReplacementSchedules] at hB
            have hc : (B j).Nonempty := Finset.card_pos.mp (by rw [(hB.1 j).2]; decide)
            have heq : dh = fun z => h z - 2 := rfl
            rw [heq, empAvg_sub, empAvg_const _ hc]; ring
          rw [wrExpectation_def, empAvg_def, Finset.sum_congr rfl hsub, ← empAvg_def,
            ← wrExpectation_def, wrExpectation_sub]
          simp_rw [← smul_eq_mul, wrExpectation_smul, smul_eq_mul]
          rw [heg i, mul_zero, sub_zero, h2 hij]
      have h3_odd : wrExpectation D 3 2
          (fun B => empAvg (B 2) dh * empAvg (B 1) dh * empAvg (B 0) g) = 0 := by
        have hrew : (fun B : Fin 3 → Finset ℕ =>
            empAvg (B 2) dh * empAvg (B 1) dh * empAvg (B 0) g) =
            fun B => ∏ i : Fin 3, empAvg (B i) (![g, dh, dh] i) := by
          ext B; rw [Fin.prod_univ_three]; simp; ring
        rw [hrew, wrExpectation_prod_empAvg (by decide) (by decide)]
        let τ : Equiv.Perm ℕ :=
          (Equiv.swap 0 3).trans ((Equiv.swap 1 4).trans (Equiv.swap 2 5))
        have hτ0 : τ 0 = 3 := by simp [τ, Equiv.swap_apply_def]
        have hτ1 : τ 1 = 4 := by simp [τ, Equiv.swap_apply_def]
        have hτ2 : τ 2 = 5 := by simp [τ, Equiv.swap_apply_def]
        have hτ3 : τ 3 = 0 := by simp [τ, Equiv.swap_apply_def]
        have hτ4 : τ 4 = 1 := by simp [τ, Equiv.swap_apply_def]
        have hτ5 : τ 5 = 2 := by simp [τ, Equiv.swap_apply_def]
        have hτD : ∀ x, τ x ∈ D ↔ x ∈ D := fun x => by
          by_cases hx : x ∈ D
          · dsimp only [D] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hτ0, hτ1, hτ2, hτ3, hτ4, hτ5, D]
          · have hx_ge : ¬ x = 0 ∧ ¬ x = 1 ∧ ¬ x = 2 ∧ ¬ x = 3 ∧ ¬ x = 4 ∧ ¬ x = 5 := by
              simpa [D] using hx
            have hτx : τ x = x := by
              dsimp only [τ]
              rw [Equiv.trans_apply, Equiv.trans_apply,
                Equiv.swap_apply_of_ne_of_ne hx_ge.1 hx_ge.2.2.2.1,
                Equiv.swap_apply_of_ne_of_ne hx_ge.2.1 hx_ge.2.2.2.2.1,
                Equiv.swap_apply_of_ne_of_ne hx_ge.2.2.1 hx_ge.2.2.2.2.2]
            rw [hτx]
        have hτ_val : ∀ x ∈ D, dh (τ x) = -dh x ∧ g (τ x) = -g x := fun x hx => by
          dsimp only [D] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hτ0, hτ1, hτ2, hτ3, hτ4, hτ5, dh, h, g] <;> norm_num
        have h1v : (![g, dh, dh] : Fin 3 → ℕ → ℝ) 1 = dh := rfl
        have h2v : (![g, dh, dh] : Fin 3 → ℕ → ℝ) 2 = dh := rfl
        have hsum_neg : (∑ z ∈ withoutReplacementTuples D 3,
              ∏ i : Fin 3, ![g, dh, dh] i (z i)) =
            - ∑ z ∈ withoutReplacementTuples D 3, ∏ i : Fin 3, ![g, dh, dh] i (z i) := by
          conv_lhs =>
            rw [← Finset.sum_bij (fun z _ => τ ∘ z)
              (fun z hz => by
                rw [mem_withoutReplacementTuples] at hz ⊢
                exact ⟨fun i => (hτD (z i)).mpr (hz.1 i), fun i j hij => hz.2 (τ.injective hij)⟩)
              (fun _ _ _ _ hij => funext fun i => τ.injective (congrFun hij i))
              (fun z hz => by
                rw [mem_withoutReplacementTuples] at hz
                refine ⟨τ.symm ∘ z, mem_withoutReplacementTuples.mpr
                  ⟨fun i => by
                    rw [Function.comp_apply, ← hτD (τ.symm (z i)), Equiv.apply_symm_apply]
                    exact hz.1 i,
                  fun i j hij => hz.2 (τ.symm.injective hij)⟩, by ext i; simp⟩)
              (fun _ _ => rfl)]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [mem_withoutReplacementTuples] at hz
          rw [Fin.prod_univ_three, Fin.prod_univ_three]
          dsimp only [Function.comp_apply]
          rw [Matrix.cons_val_zero, h1v, h2v,
            (hτ_val (z 0) (hz.1 0)).2, (hτ_val (z 1) (hz.1 1)).1, (hτ_val (z 2) (hz.1 2)).1]
          ring
        have hsum0 : (∑ z ∈ withoutReplacementTuples D 3,
            ∏ i : Fin 3, ![g, dh, dh] i (z i)) = 0 := by linarith
        rw [wrTupleExpectation_def, empAvg_def, hsum0, smul_zero]
      rw [wrExpectation_def, empAvg_def, Finset.sum_congr rfl fun B hB =>
          hsplit B (fun i => ((mem_withoutReplacementSchedules.mp hB).1 i).1)
            (fun i => ((mem_withoutReplacementSchedules.mp hB).1 i).2),
        ← empAvg_def, ← wrExpectation_def, wrExpectation_add, wrExpectation_add,
        wrExpectation_add]
      simp_rw [← smul_eq_mul, wrExpectation_smul, smul_eq_mul]
      rw [heg 0, hdh_cov (by decide : (0 : Fin 3) ≠ 1), hdh_cov (by decide : (0 : Fin 3) ≠ 2),
        h3_odd]
      norm_num
    rw [hlin, wrExpectation_def, empAvg_def, Finset.sum_congr rfl hstep_eval, ← empAvg_def,
      ← wrExpectation_def, wrExpectation_sub, wrExpectation_add]
    simp_rw [← smul_eq_mul, wrExpectation_smul, smul_eq_mul]
    rw [wrExpectation_add, wrExpectation_add, wrExpectation_add, wrExpectation_add,
      heg 0, heg 1, heg 2, h2 (by decide : (0 : Fin 3) ≠ 1),
      h2 (by decide : (0 : Fin 3) ≠ 2), h2 (by decide : (1 : Fin 3) ≠ 2), h3]
    norm_num [η]
  refine ⟨htrue, hbias, hrev, ?_⟩
  rw [htrue, hrev]; norm_num

/-- Counterexample 4 to `theo:SGD_bias_eta`: omitting the square on `‖∇L(z) - ∇L‖_{S_i}` alters
the gradient scaling from `S_i` to `√(S_i)`. For `D = {0, 1}`, `L₀(θ) = (3/2)θ² + θ`,
`L₁(θ) = (1/2)θ² - θ`, `η = 1/4`, `k = 2`, the true `S₀ = (1/16) • 1` has
`gradient (empGradCovWeightedNormSq D S₀ L) 0 = 1/8` whereas the unsquared weighted norm
`empAvg D (fun z => √⟪S₀ (∇L(z) - ∇L), ∇L(z) - ∇L⟫)` has derivative `1/4 ≠ 1/8`. -/
theorem theo_SGD_bias_eta_missing_norm_sq_counterexample :
    let h : ℕ → ℝ := fun z => if z = 0 then 3 else 1
    let g : ℕ → ℝ := fun z => if z = 0 then 1 else -1
    let L : ℕ → ℝ → ℝ := fun z θ => (1 / 2 : ℝ) * h z * θ ^ 2 + g z * θ
    let D : Finset ℕ := {0, 1}
    let η : ℝ := 1 / 4
    let S₀ := biasWeightOp (hessianOperator (batchLoss L D) 0) η 2 0
    gradient (fun x => empGradCovWeightedNormSq D S₀ L x) 0 = 1 / 8 ∧
      deriv (fun x => empAvg D fun z =>
        Real.sqrt ⟪S₀ (gradient (L z) x - gradient (batchLoss L D) x),
          gradient (L z) x - gradient (batchLoss L D) x⟫) 0 = 1 / 4 ∧
      gradient (fun x => empGradCovWeightedNormSq D S₀ L x) 0 ≠
        deriv (fun x => empAvg D fun z =>
          Real.sqrt ⟪S₀ (gradient (L z) x - gradient (batchLoss L D) x),
            gradient (L z) x - gradient (batchLoss L D) x⟫) 0 := by
  intro h g L D η S₀
  have hL_eq : L = quad1D h g := rfl
  have hD_card : D.card = 2 := by decide
  have hS0 : S₀ = (1 / 16 : ℝ) • (1 : ℝ →L[ℝ] ℝ) := by
    dsimp only [S₀]
    rw [biasWeightOp_def, hessWeightSum_def,
      show Finset.Icc (0 + 2) 2 = {2} from by ext m; simp, Finset.sum_singleton]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_smul]
    ext
    simp [η]; norm_num
  have hgrad_x : ∀ x, gradient (batchLoss L D) x = 2 * x := fun x => by
    rw [gradient_batchLoss L D x fun z _ =>
      hL_eq ▸ (quad1D_contDiff h g z).differentiable (by norm_num) x, hL_eq]
    simp only [empAvg_def, hD_card, smul_eq_mul]
    dsimp only [D]
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp [quad1D_gradient, h, g]; ring
  have hgrad_diff : ∀ x z, z ∈ D →
      (gradient (L z) x - gradient (batchLoss L D) x) ^ 2 = (x + 1) ^ 2 := fun x z hz => by
    rw [hgrad_x x, hL_eq, quad1D_gradient]
    dsimp only [D] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> [simp [h, g]; simp [h, g]] <;> ring
  have hsq_deriv : gradient (fun x => empGradCovWeightedNormSq D S₀ L x) 0 = 1 / 8 := by
    have heq : (fun x => empGradCovWeightedNormSq D S₀ L x) =
        fun x => (1 / 16 : ℝ) * (x + 1) ^ 2 := by
      ext x
      rw [empGradCovWeightedNormSq_def, empCovWeighted_def, hS0]
      simp only [smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [← gradient_batchLoss L D x fun z _ =>
        hL_eq ▸ (quad1D_contDiff h g z).differentiable (by norm_num) x]
      have hsub : ∀ z ∈ D, (gradient (L z) x - gradient (batchLoss L D) x) *
          (1 / 16 * (gradient (L z) x - gradient (batchLoss L D) x)) =
          1 / 16 * (x + 1) ^ 2 := fun z hz => by
        rw [show (gradient (L z) x - gradient (batchLoss L D) x) *
            (1 / 16 * (gradient (L z) x - gradient (batchLoss L D) x)) =
            (1 / 16 : ℝ) * (gradient (L z) x - gradient (batchLoss L D) x) ^ 2 by ring,
          hgrad_diff x z hz]
      rw [empAvg_def, hD_card, smul_eq_mul, Finset.sum_congr rfl hsub, Finset.sum_const,
        hD_card, nsmul_eq_mul]
      ring
    have hd : HasDerivAt (fun x : ℝ => (1 / 16 : ℝ) * (x + 1) ^ 2) (1 / 8 : ℝ) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => x + 1) 1 0 := (hasDerivAt_id 0).add_const 1
      convert (h1.pow 2).const_mul (1 / 16 : ℝ) using 1; norm_num
    rw [heq, gradient_eq_deriv', hd.deriv]
  have huns_deriv : deriv (fun x => empAvg D fun z =>
      Real.sqrt ⟪S₀ (gradient (L z) x - gradient (batchLoss L D) x),
        gradient (L z) x - gradient (batchLoss L D) x⟫) 0 = 1 / 4 := by
    have hev : (fun x => empAvg D fun z =>
        Real.sqrt ⟪S₀ (gradient (L z) x - gradient (batchLoss L D) x),
          gradient (L z) x - gradient (batchLoss L D) x⟫) =ᶠ[𝓝 0]
        fun x => (1 / 4 : ℝ) * (x + 1) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi (by norm_num : (0 : ℝ) ∈ Set.Ioi (-1 : ℝ))]
        with x hx
      have hx_pos : 0 ≤ (1 / 4 : ℝ) * (x + 1) := by linarith [Set.mem_Ioi.mp hx]
      simp only [hS0, smul_apply, one_apply_eq_self, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      have hin : ∀ z ∈ D,
          Real.sqrt ((gradient (L z) x - gradient (batchLoss L D) x) *
            ((1 / 16 : ℝ) * (gradient (L z) x - gradient (batchLoss L D) x))) =
            (1 / 4 : ℝ) * (x + 1) :=
        fun z hz => by
          rw [show (gradient (L z) x - gradient (batchLoss L D) x) *
              ((1 / 16 : ℝ) * (gradient (L z) x - gradient (batchLoss L D) x)) =
              ((1 / 4 : ℝ) * (x + 1)) ^ 2 by
                rw [show (gradient (L z) x - gradient (batchLoss L D) x) *
                    ((1 / 16 : ℝ) * (gradient (L z) x - gradient (batchLoss L D) x)) =
                    (1 / 16 : ℝ) * (gradient (L z) x - gradient (batchLoss L D) x) ^ 2 by ring,
                  hgrad_diff x z hz]
                ring,
            Real.sqrt_sq hx_pos]
      rw [empAvg_def, Finset.sum_congr rfl hin, Finset.sum_const, hD_card, nsmul_eq_mul,
        smul_eq_mul]
      ring
    have hd : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * (x + 1)) (1 / 4 : ℝ) 0 := by
      simpa using ((hasDerivAt_id 0).add_const 1).const_mul (1 / 4 : ℝ)
    rw [hev.deriv_eq, hd.deriv]
  refine ⟨hsq_deriv, huns_deriv, ?_⟩
  rw [hsq_deriv, huns_deriv]; norm_num

/-- Counterexample 5 to `theo:SGD_bias_eta`: away from stationary points (`∇L = 1`, `∇²L = 0`),
any quadratic regularizer `∇(∇Lᵀ 𝒮_i ∇L)` vanishes identically (since `∇²L = 0`), yet for
`D = {0, 1, 2, 3, 4, 5}`, `k = 3`, `b = 2`, `η = 1`, `h = (1, 1, 0, 0, -1, -1)`, `g = 1`, the
true trajectory deviation equals `hessPairBiasTerm = +2/15 ≠ 0`. -/
theorem theo_SGD_bias_eta_hess_cov_counterexample :
    let h : ℕ → ℝ := fun z => if z < 2 then 1 else if z < 4 then 0 else -1
    let g : ℕ → ℝ := fun _ => 1
    let L : ℕ → ℝ → ℝ := fun z θ => (1 / 2 : ℝ) * h z * θ ^ 2 + g z * θ
    let D : Finset ℕ := {0, 1, 2, 3, 4, 5}
    let η : ℝ := 1
    ∀ 𝒮 : ℝ →L[ℝ] ℝ, 𝒮.toLinearMap.IsSymmetric →
      wrExpectation D 3 2 (fun B => sgdEpoch L η B 0) - gdEpoch L η D 3 0 = 2 / 15 ∧
        hessPairBiasTerm L η D 3 0 = 2 / 15 ∧
        gradient (fun x => ⟪gradient (batchLoss L D) x, 𝒮 (gradient (batchLoss L D) x)⟫) 0 = 0 ∧
        wrExpectation D 3 2 (fun B => sgdEpoch L η B 0) - gdEpoch L η D 3 0 ≠
          gradient (fun x => ⟪gradient (batchLoss L D) x, 𝒮 (gradient (batchLoss L D) x)⟫) 0 := by
  intro h g L D η 𝒮 h𝒮
  have hL_eq : L = quad1D h g := rfl
  have hD_card : D.card = 6 := by decide
  have hL2 : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) 0 := fun z _ =>
    hL_eq ▸ (quad1D_contDiff h g z).contDiffAt
  have hD1 : ∀ z ∈ D, DifferentiableAt ℝ (L z) 0 := fun z hz =>
    (hL2 z hz).differentiableAt (by norm_num)
  have hHbar : hessianOperator (batchLoss L D) 0 = 0 := by
    rw [hessian_batchLoss L D 0 hL2, hL_eq]
    ext
    simp only [empAvg_def, hD_card, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      Finset.smul_sum, smul_eq_mul, zero_apply]
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [quad1D_hessian, h]
  have hgbar : gradient (batchLoss L D) 0 = 1 := by
    rw [gradient_batchLoss L D 0 hD1, hL_eq]
    simp only [empAvg_def, hD_card, smul_eq_mul]
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [quad1D_gradient, h, g]; norm_num
  have hcov_hh : empCov D h h = 2 / 3 := by
    have heh : empAvg D h = 0 := by
      simp only [empAvg_def, hD_card, smul_eq_mul]
      dsimp only [D]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp [h]
    simp only [empCov_def, heh, sub_zero, empAvg_def, hD_card, smul_eq_mul]
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; simp [h]; norm_num
  have hpair_term : hessPairBiasTerm L η D 3 0 = 2 / 15 := by
    have hIcc3 : Finset.Icc 2 3 = {2, 3} := by ext m; simp; omega
    have hf0 : ∀ i : Fin 1, Finset.univ.filter (fun j : Fin 1 => i < j) = ∅ := fun i => by
      ext j; simp
    have hf2_0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by
      ext j; fin_cases j <;> simp
    have hf2_1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by
      ext j; fin_cases j <;> simp
    rw [hessPairBiasTerm_def, hIcc3, Finset.sum_pair (by decide), hD_card, Fin.sum_univ_one,
      Fin.sum_univ_two, hf0, hf2_0, hf2_1]
    simp only [Nat.sub_self, Finset.sum_empty, smul_zero, zero_add, Finset.sum_singleton,
      add_zero, Nat.choose_self, Nat.cast_one, one_smul, hHbar, hgbar, smul_zero, sub_zero,
      Fin.val_zero, Fin.val_one, Nat.zero_sub, pow_zero, one_apply_eq_self]
    have havg : (empAvg D fun z => (hessianOperator (L z) 0) ((hessianOperator (L z) 0) 1)) =
        2 / 3 := by
      rw [hL_eq]
      simp only [empAvg_def, hD_card, smul_eq_mul]
      dsimp only [D]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp [quad1D_hessian, h]; norm_num
    rw [havg]; norm_num [η]
  have hS_grad :
      gradient (fun x => ⟪gradient (batchLoss L D) x, 𝒮 (gradient (batchLoss L D) x)⟫) 0 = 0 := by
    have hfull := contDiffAt_batchLoss L D 0 hL2
    have hg := hasGradientAt_inner_clm_gradient 𝒮 h𝒮 hfull hfull
    have hcomm : (fun x => ⟪gradient (batchLoss L D) x, 𝒮 (gradient (batchLoss L D) x)⟫) =
        fun x => ⟪𝒮 (gradient (batchLoss L D) x), gradient (batchLoss L D) x⟫ :=
      funext fun x => real_inner_comm _ _
    rw [hcomm, hg.gradient, hHbar]
    simp
  have htrue : wrExpectation D 3 2 (fun B => sgdEpoch L η B 0) - gdEpoch L η D 3 0 = 2 / 15 := by
    have hQ : ∀ z ∈ D, ContDiff ℝ 2 (L z) ∧
        ∀ x, hessianOperator (L z) x = hessianOperator (L z) 0 := fun z _ =>
      hL_eq ▸ quad1D_hessian_const h g z 0
    have hstep_eval : ∀ B ∈ withoutReplacementSchedules D 3 2,
        sgdEpoch L η B 0 - gdEpoch L η D 3 0 =
          η ^ 2 * (empAvg (B 1) h + 2 * empAvg (B 2) h) -
            η ^ 3 * (empAvg (B 2) h * empAvg (B 1) h) := fun B hB => by
      rw [sgdEpoch_sub_gdEpoch_eq_of_quadratic L η D B 0
        (fun i z hz => hQ z (((mem_withoutReplacementSchedules.mp hB).1 i).1 hz)) hQ,
        sgdSubGdLinApprox_def]
      have hB_grad : ∀ i : Fin 3, gradient (batchLoss L (B i)) 0 = 1 := fun i => by
        rw [gradient_batchLoss L _ 0 fun z hz =>
          hD1 z (((mem_withoutReplacementSchedules.mp hB).1 i).1 hz), hL_eq]
        have hBc : (B i).card = 2 := ((mem_withoutReplacementSchedules.mp hB).1 i).2
        have hne : (B i).Nonempty := Finset.card_pos.mp (by rw [hBc]; exact Nat.zero_lt_succ 1)
        simpa [g, quad1D_gradient] using empAvg_const (B i) hne (1 : ℝ)
      have hB_hess : ∀ i : Fin 3, hessianOperator (batchLoss L (B i)) 0 =
          empAvg (B i) h • (1 : ℝ →L[ℝ] ℝ) := fun i => by
        rw [hessian_batchLoss L _ 0 fun z hz =>
          hL2 z (((mem_withoutReplacementSchedules.mp hB).1 i).1 hz), hL_eq]
        simp_rw [quad1D_hessian h g _ 0, empAvg_def, Finset.smul_sum, smul_smul, ← Finset.sum_smul]
        rfl
      have hI0 : (Finset.Iio (0 : Fin 3)) = ∅ := by ext i; fin_cases i <;> simp
      have hI1 : (Finset.Iio (1 : Fin 3)) = {0} := by ext i; fin_cases i <;> simp
      have hI2 : (Finset.Iio (2 : Fin 3)) = {0, 1} := by ext i; fin_cases i <;> simp
      have hP11 : hessProd L η B 0 1 1 = 1 := hessProd_self L η B 0 1
      have hP22 : hessProd L η B 0 2 2 = 1 := hessProd_self L η B 0 2
      have hP12 : hessProd L η B 0 1 2 = (1 - empAvg (B 1) h * η) • (1 : ℝ →L[ℝ] ℝ) := by
        rw [hessProd_succ L η B 0 (a := 1) (b := 1) le_rfl (by decide), hessProd_self]
        ext; simp [hB_hess 1]; ring
      rw [sgdLinApprox_def, sgdLinApprox_def, Fin.sum_univ_three, Fin.sum_univ_three,
        Fin.sum_univ_three, Fin.sum_univ_three, hI0, hI1, hI2,
        Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide), zero_add]
      rw [hB_grad 0, hB_grad 1, hB_grad 2, hB_hess 1, hB_hess 2, hgbar, hHbar]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_apply, Finset.sum_const_zero,
        add_zero]
      rw [hP11, hP22, hP12]
      simp only [one_apply_eq_self, smul_apply, smul_eq_mul]
      ring
    have heh : empAvg D h = 0 := by
      simp only [empAvg_def, hD_card, smul_eq_mul]
      dsimp only [D]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp [h]
    have heb : ∀ i : Fin 3, wrExpectation D 3 2 (fun B => empAvg (B i) h) = 0 := fun i => by
      rw [wrExpectation_empAvg_batch (by decide) (by decide) i h, heh]
    have hcov := wrExpectation_two_batches_inner (E := ℝ) (D := D) (k := 3) (b := 2)
      (by decide) (by decide) (by decide) (by decide : (1 : Fin 3) ≠ 2) (1 : ℝ →L[ℝ] ℝ) h h
    simp only [one_apply_eq_self, RCLike.inner_apply, conj_trivial, empCovWeighted_def] at hcov
    rw [← empCov_def, hcov_hh, hD_card] at hcov
    rw [heh, mul_zero, sub_zero] at hcov
    rw [← wrExpectation_const (by decide : 3 * 2 ≤ D.card) (gdEpoch L η D 3 0),
      ← wrExpectation_sub, wrExpectation_def, empAvg_def, Finset.sum_congr rfl hstep_eval,
      ← empAvg_def, ← wrExpectation_def, wrExpectation_sub]
    simp_rw [← smul_eq_mul, wrExpectation_smul, smul_eq_mul]
    rw [wrExpectation_add]
    simp_rw [← smul_eq_mul, wrExpectation_smul, smul_eq_mul]
    rw [heb 1, heb 2, show (fun B : Fin 3 → Finset ℕ => empAvg (B 2) h * empAvg (B 1) h) =
        fun B : Fin 3 → Finset ℕ => empAvg (B 1) h * empAvg (B 2) h from
        funext fun B => mul_comm _ _, hcov]
    norm_num [η]
  refine ⟨htrue, hpair_term, hS_grad, ?_⟩
  rw [htrue, hS_grad]; norm_num

end Counterexamples

end Papers.arxiv_2312_16143
