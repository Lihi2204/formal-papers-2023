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
public import Papers.arxiv_2312_16143.SpectralBias
public import Papers.arxiv_2312_16143.PropSAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Counterexamples for `theo:SGD_bias` and `prop:S`

This module formalizes five compiling counterexamples to formulas stated in `theo:SGD_bias` and
`prop:S` of Pierfrancesco Beneventano, *"On the Trajectories of SGD Without Replacement"*
(`arXiv:2312.16143v1`):

1. `theo_SGD_bias_missing_eta_sq_counterexample`: the component display following `theo:SGD_bias`
   with `-(η / (b - 1))` and `(S_i)_{j,j}` omitting `η²` evaluates to `1/2` (or `1/3` even with
   `-(n - 1)⁻¹`) rather than the true deviation `1/12`,
2. `prop_S_truncation_index_counterexample`: the truncation identity in `prop:S` sums `j` only up
   to `i - 1`, giving `-2` (`1/24`) instead of `-8` (`1/6`) at `k = 3, i = 1, η = 1, λ = 2`,
3. `prop_S_erf_formula_counterexample`: the `erf` formula in `prop:S` / `section:bias_small` fails
   to match the true `H⁻¹` kernel `propSPhi0`, evaluating above `130/119 > 1.09` at `H = 1, λ = 0`
   while `propSPhi0 1 ≤ 109/120`,
4. `prop_S_large_H_decay_counterexample`: for `λ = 0` and large `H`, `propSPhi0` decays
   algebraically (`~ √(π / H)`) rather than as `2 H^{-2} exp(-H)` (so `propSPhi0 4 > 49/100`
   while `2 * 4^{-2} * exp(-4) < 1/100`, and their ratio tends to `+∞`),
5. `prop_S_cS_i_missing_eta_sq_counterexample`: the small-`H` expansion for `c S_i` omits `η²`
   (giving `1/2` instead of `1/200` at `k = 2, i = 0, η = 1/10, λ = 0`).

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function Filter
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator fderiv_gradient)

/-! ### Compiling counterexamples for `theo:SGD_bias` and `prop:S` -/

section SpectralAndPropSCounterexamples

private def quad1DSpec (h g : ℕ → ℝ) (z : ℕ) (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * h z * θ ^ 2 + g z * θ

private theorem quad1DSpec_contDiff (h g : ℕ → ℝ) (z : ℕ) : ContDiff ℝ 2 (quad1DSpec h g z) := by
  unfold quad1DSpec
  exact (contDiff_const.mul (contDiff_id.pow 2)).add (contDiff_const.mul contDiff_id)

private theorem quad1DSpec_gradient (h g : ℕ → ℝ) (z : ℕ) (θ : ℝ) :
    gradient (quad1DSpec h g z) θ = h z * θ + g z := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
  have hd : HasDerivAt (quad1DSpec h g z) (h z * θ + g z) θ := by
    convert ((hsq.const_mul ((1 / 2 : ℝ) * h z)).add
      ((hasDerivAt_id θ).const_mul (g z))) using 1 <;>
      first | (ext y; simp [quad1DSpec]) | ring
  rw [gradient_eq_deriv', hd.deriv]

private theorem quad1DSpec_hessian (h g : ℕ → ℝ) (z : ℕ) (θ : ℝ) :
    hessianOperator (quad1DSpec h g z) θ = h z • (1 : ℝ →L[ℝ] ℝ) := by
  have heq : gradient (quad1DSpec h g z) = fun y => h z * y + g z :=
    funext (quad1DSpec_gradient h g z)
  have hd : HasDerivAt (fun y : ℝ => h z * y + g z) (h z) θ := by
    convert (((hasDerivAt_id θ).const_mul (h z)).add (hasDerivAt_const θ (g z))) using 1 <;>
      first | (ext y; simp) | ring
  ext
  rw [← fderiv_gradient, heq, hd.hasFDerivAt.fderiv]
  simp [smul_eq_mul]

private theorem wrExpectation_quad1DSpec_k2 (h g : ℕ → ℝ) (η : ℝ) (D : Finset ℕ)
    (hD2 : 2 ≤ D.card) {b : ℕ} (hb : 1 ≤ b) (hkb : 2 * b ≤ D.card) (θ : ℝ) :
    wrExpectation D 2 b (fun B => sgdEpoch (quad1DSpec h g) η B θ) -
        gdEpoch (quad1DSpec h g) η D 2 θ =
      -((D.card : ℝ) - 1)⁻¹ * η ^ 2 * empCov D h (fun z => h z * θ + g z) := by
  have hQ : ∀ z ∈ D, ContDiff ℝ 2 (quad1DSpec h g z) ∧
      ∀ x, hessianOperator (quad1DSpec h g z) x = hessianOperator (quad1DSpec h g z) θ :=
    fun z _ =>
      ⟨quad1DSpec_contDiff h g z, fun _ => by rw [quad1DSpec_hessian, quad1DSpec_hessian]⟩
  have hlin : wrExpectation D 2 b (fun B => sgdEpoch (quad1DSpec h g) η B θ) -
      gdEpoch (quad1DSpec h g) η D 2 θ =
      wrExpectation D 2 b (fun B => sgdSubGdLinApprox (quad1DSpec h g) η D B θ) := by
    rw [← wrExpectation_const hkb (gdEpoch (quad1DSpec h g) η D 2 θ), ← wrExpectation_sub,
      wrExpectation_def, empAvg_def, Finset.sum_congr rfl fun B hB =>
        sgdEpoch_sub_gdEpoch_eq_of_quadratic (quad1DSpec h g) η D B θ
          (fun i z hz => hQ z (((mem_withoutReplacementSchedules.mp hB).1 i).1 hz)) hQ,
      ← empAvg_def, ← wrExpectation_def]
  have hB_exp : ∀ B : Fin 2 → Finset ℕ, (∀ i, B i ⊆ D) →
      sgdLinApprox (quad1DSpec h g) η B θ =
        -η * (empAvg (B 0) (fun z => h z * θ + g z) +
            empAvg (B 1) (fun z => h z * θ + g z)) +
          η ^ 2 * (empAvg (B 1) h * empAvg (B 0) (fun z => h z * θ + g z)) := fun B _ => by
    have hI0 : (Finset.Iio (0 : Fin 2)) = ∅ := by ext i; fin_cases i <;> simp
    have hI1 : (Finset.Iio (1 : Fin 2)) = {0} := by ext i; fin_cases i <;> simp
    simp only [sgdLinApprox_def, Fin.sum_univ_two, hI0, hI1, Finset.sum_empty,
      Finset.sum_singleton, zero_add, show (0 : Fin 2).1 + 1 = 1 from rfl,
      show (1 : Fin 2).1 = 1 from rfl, hessProd_self, one_apply_eq_self, smul_eq_mul]
    have hg0 : gradient (batchLoss (quad1DSpec h g) (B 0)) θ =
        empAvg (B 0) (fun z => h z * θ + g z) := by
      rw [gradient_batchLoss _ _ _ fun z _ =>
        (quad1DSpec_contDiff h g z).differentiable (by norm_num) θ]
      exact congrArg (empAvg (B 0)) (funext fun z => quad1DSpec_gradient h g z θ)
    have hg1 : gradient (batchLoss (quad1DSpec h g) (B 1)) θ =
        empAvg (B 1) (fun z => h z * θ + g z) := by
      rw [gradient_batchLoss _ _ _ fun z _ =>
        (quad1DSpec_contDiff h g z).differentiable (by norm_num) θ]
      exact congrArg (empAvg (B 1)) (funext fun z => quad1DSpec_gradient h g z θ)
    have hh1 : hessianOperator (batchLoss (quad1DSpec h g) (B 1)) θ =
        empAvg (B 1) h • (1 : ℝ →L[ℝ] ℝ) := by
      rw [hessian_batchLoss _ _ _ fun z _ => (quad1DSpec_contDiff h g z).contDiffAt]
      simp_rw [quad1DSpec_hessian h g _ θ, empAvg_def, Finset.smul_sum, smul_smul,
        ← Finset.sum_smul]
      rfl
    rw [hg0, hg1, hh1, smul_apply, one_apply_eq_self, smul_eq_mul]
  rw [hlin]
  have hcongr_sub : ∀ B ∈ withoutReplacementSchedules D 2 b,
      sgdSubGdLinApprox (quad1DSpec h g) η D B θ =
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

/-- Counterexample to the component display following `theo:SGD_bias`: for `D = {0, 1, 2, 3}`,
`k = 2`, `b = 2`, `η = 1/2`, the true trajectory deviation `E[θ_k^{SGD}] - θ_k^{GD}`, `biasMainSum`,
and the repaired spectral sum with `-(n - 1)⁻¹` and `spectralWeightSum` all equal `1/12`,
whereas the paper's formula with `-(η / (b - 1))` and `(S_i)_{j,j}` omitting `η²` gives `1/2`
(and omitting `η²` alone with `-(n - 1)⁻¹` gives `1/3 ≠ 1/12`). -/
theorem theo_SGD_bias_missing_eta_sq_counterexample :
    let h : ℕ → ℝ := fun z => if z < 2 then 1 else -1
    let g : ℕ → ℝ := fun z => if z < 2 then -1 else 1
    let L : ℕ → ℝ → ℝ := fun z θ => (1 / 2 : ℝ) * h z * θ ^ 2 + g z * θ
    let D : Finset ℕ := {0, 1, 2, 3}
    let η : ℝ := 1 / 2
    let k : ℕ := 2
    let b : ℕ := 2
    let covGrad := gradient (fun x => empAvg D fun z =>
      (gradient (L z) x - gradient (batchLoss L D) x) ^ 2) 0
    let paperS : ℝ := (1 / 2 : ℝ) * ∑ m ∈ Finset.range (k + 3), (-η * 0) ^ m *
      ∑ l ∈ Finset.Icc (m + 2) k, (Nat.choose k l : ℝ) * (-η * 0) ^ (l - m - 2)
    wrExpectation D k b (fun B => sgdEpoch L η B 0) - gdEpoch L η D k 0 = 1 / 12 ∧
      biasMainSum L η D k 0 = 1 / 12 ∧
      -((D.card : ℝ) - 1)⁻¹ * spectralWeightSum k η 0 0 * covGrad = 1 / 12 ∧
      -(η / ((b : ℝ) - 1)) * paperS * covGrad = 1 / 2 ∧
      -((D.card : ℝ) - 1)⁻¹ * paperS * covGrad = 1 / 3 ∧
      wrExpectation D k b (fun B => sgdEpoch L η B 0) - gdEpoch L η D k 0 ≠
        -(η / ((b : ℝ) - 1)) * paperS * covGrad := by
  intro h g L D η k b covGrad paperS
  have hL_eq : L = quad1DSpec h g := rfl
  have hD_card : D.card = 4 := by decide
  have hcov : empCov D h (fun z => h z * 0 + g z) = -1 := by
    simp only [empCov_def, empAvg_def, hD_card]
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp [h, g]; norm_num
  have htrue : wrExpectation D k b (fun B => sgdEpoch L η B 0) - gdEpoch L η D k 0 = 1 / 12 := by
    rw [hL_eq, wrExpectation_quad1DSpec_k2 h g η D (by decide) (by decide) (by decide) 0,
      hcov, hD_card]
    norm_num [η]
  have hD2 : ∀ z ∈ D, ContDiffAt ℝ 2 (L z) 0 := fun z _ =>
    hL_eq ▸ (quad1DSpec_contDiff h g z).contDiffAt
  have hD1 : ∀ z ∈ D, DifferentiableAt ℝ (L z) 0 := fun z hz =>
    (hD2 z hz).differentiableAt (by norm_num)
  have hHbar0 : hessianOperator (batchLoss L D) 0 = 0 := by
    rw [hessian_batchLoss L D 0 hD2, hL_eq]
    ext
    simp only [empAvg_def, hD_card, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply]
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp [quad1DSpec_hessian, h]
  have hgbar0 : gradient (batchLoss L D) 0 = 0 := by
    rw [gradient_batchLoss L D 0 hD1, hL_eq]
    simp only [empAvg_def, hD_card, smul_eq_mul]
    dsimp only [D]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp [quad1DSpec_gradient, h, g]
  have hgrad_emp : empGradHessCov D (1 : ℝ →L[ℝ] ℝ) L 0 = -1 := by
    rw [empGradHessCov_def, hHbar0, hgbar0, hL_eq]
    simp_rw [quad1DSpec_hessian h g _ 0, quad1DSpec_gradient h g _ 0, sub_zero, mul_zero, zero_add,
      one_apply_eq_self, smul_apply, one_apply_eq_self, smul_eq_mul]
    have heh : empAvg D h = 0 := by
      simp only [empAvg_def, hD_card, smul_eq_mul]
      dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp [h]
    have heg : empAvg D g = 0 := by
      simp only [empAvg_def, hD_card, smul_eq_mul]
      dsimp only [D]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp [g]
    have hc := hcov
    simp only [mul_zero, zero_add] at hc
    rw [empCov_def, heh, heg] at hc
    simpa [sub_zero] using hc
  have hbias : biasMainSum L η D k 0 = 1 / 12 := by
    have hS0 : hessWeightSum (-η • hessianOperator (batchLoss L D) 0) 2 0 = 1 := by
      rw [hessWeightSum_def, show Finset.Icc (0 + 2) 2 = {2} from by ext m; simp,
        Finset.sum_singleton]
      simp
    rw [biasMainSum_def, show (k : ℕ) - 1 = 1 by rfl, Finset.range_one, Finset.sum_singleton,
      pow_zero, one_apply_eq_self, hS0, hgrad_emp, hD_card]
    norm_num [η]
  have hcovGrad : covGrad = -2 := by
    have hgrad_raw := hasGradientAt_half_empGradCovWeightedNormSq D (1 : ℝ →L[ℝ] ℝ)
      (fun x y => by simp) L 0 hD2
    have hgrad_mul : HasGradientAt
        (fun x => empAvg D fun z => (gradient (L z) x - gradient (batchLoss L D) x) ^ 2)
        ((2 : ℝ) • empGradHessCov D (1 : ℝ →L[ℝ] ℝ) L 0) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hgrad_raw.hasFDerivAt.const_mul (2 : ℝ) using 1
      · ext x
        rw [gradient_batchLoss L D x (fun z _ =>
          hL_eq ▸ (quad1DSpec_contDiff h g z).differentiable (by norm_num) x)]
        simp only [empGradCovWeightedNormSq_def, empCovWeighted_def, one_apply_eq_self,
          RCLike.inner_apply, conj_trivial, empAvg_def, smul_eq_mul, ← sq]
        ring
      · ext
        simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul,
          RCLike.inner_apply, conj_trivial]
        ring
    rw [show covGrad = gradient (fun x => empAvg D fun z =>
        (gradient (L z) x - gradient (batchLoss L D) x) ^ 2) 0 from rfl, hgrad_mul.gradient,
      hgrad_emp]
    norm_num
  have hsw : spectralWeightSum k η 0 0 = 1 / 8 := by
    rw [spectralWeightSum_zero_both]
    norm_num [k, η]
  have hpaperS : paperS = 1 / 2 := by
    dsimp only [paperS]
    rw [show k + 3 = 0 + 1 + 1 + 1 + 1 + 1 by rfl]
    repeat rw [Finset.sum_range_succ]
    simp [k]
  refine ⟨htrue, hbias, ?_, ?_, ?_, ?_⟩
  · rw [hsw, hcovGrad, hD_card]; norm_num
  · rw [hpaperS, hcovGrad]; norm_num [η, b]
  · rw [hpaperS, hcovGrad, hD_card]; norm_num
  · rw [htrue, hpaperS, hcovGrad]; norm_num [η, b]

/-- Counterexample to the truncation formula in `prop:S`: for `k = 3, i = 1, η = 1, μ = 2`, the
paper's upper limit `i - 1` (`Finset.range i`) omits `j = 1, 2` and evaluates to `-2` (`1/24` for
`sWeight`), whereas both the direct sum and repaired `sWeight_eq_closed` (`Finset.range (i + 2)`)
evaluate to `-8` (`1/6` for `sWeight`). -/
theorem prop_S_truncation_index_counterexample :
    let k : ℕ := 3
    let i : ℕ := 1
    let η : ℝ := 1
    let μ : ℝ := 2
    (-η * μ) ^ (i + 2) *
        ∑ j ∈ Finset.Icc (i + 2) k, (Nat.choose k j : ℝ) * (-η * μ) ^ (j - i - 2) = -8 ∧
      (1 - η * μ) ^ k - ∑ j ∈ Finset.range (i + 2), (Nat.choose k j : ℝ) * (-η * μ) ^ j = -8 ∧
      sWeight η k i μ = 1 / 6 ∧
      (1 - η * μ) ^ k - ∑ j ∈ Finset.range i, (Nat.choose k j : ℝ) * (-η * μ) ^ j = -2 ∧
      (η ^ 2 / (2 * (η * k))) * ((-η * μ) ^ (-(i : ℤ) - 2) *
        ((1 - η * μ) ^ k - ∑ j ∈ Finset.range i, (Nat.choose k j : ℝ) * (-η * μ) ^ j)) =
        1 / 24 ∧
      (1 - η * μ) ^ k - ∑ j ∈ Finset.range i, (Nat.choose k j : ℝ) * (-η * μ) ^ j ≠
        (-η * μ) ^ (i + 2) *
          ∑ j ∈ Finset.Icc (i + 2) k, (Nat.choose k j : ℝ) * (-η * μ) ^ (j - i - 2) := by
  intro k i η μ
  have h1 : (-η * μ) ^ (i + 2) *
      ∑ j ∈ Finset.Icc (i + 2) k, (Nat.choose k j : ℝ) * (-η * μ) ^ (j - i - 2) = -8 := by
    simp [k, i, η, μ]; norm_num
  have h2 := sWeight_eq_closed (k := k) (i := i) (by decide) η μ
  rw [h1] at h2
  have h3 : sWeight η k i μ = 1 / 6 := by
    rw [sWeight_def]
    simp [k, i, η, μ]; norm_num
  have h4 : (1 - η * μ) ^ k -
      ∑ j ∈ Finset.range i, (Nat.choose k j : ℝ) * (-η * μ) ^ j = -2 := by
    simp [k, i, η, μ]; norm_num
  have h5 : (η ^ 2 / (2 * (η * k))) * ((-η * μ) ^ (-(i : ℤ) - 2) *
      ((1 - η * μ) ^ k - ∑ j ∈ Finset.range i, (Nat.choose k j : ℝ) * (-η * μ) ^ j)) =
      1 / 24 := by
    rw [h4]
    norm_num [k, i, η, μ]
  exact ⟨h1, h2.symm, h3, h4, h5, by rw [h4, h1]; norm_num⟩

/-- Counterexample to the `erf` formula in `prop:S` and `section:bias_small`: at `c = 4, H = 1,
λ = 0`, the paper's `H^{-1/2} √π erf(√H) (2 + 2 H^{-1/2}(e^{-H} - 1) - c λ)` exceeds `130/119 >
1.09`, while the true normalized `H⁻¹` factor `propSPhi0 1` is at most `109/120 < 0.91`. -/
theorem prop_S_erf_formula_counterexample :
    let H : ℝ := 1
    let paperErfFactor := H ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi *
      TauCeti.Real.erf (Real.sqrt H) * (2 + 2 * H ^ (-(1 / 2 : ℝ)) * (Real.exp (-H) - 1))
    propSPhi0 H ≤ 109 / 120 ∧
      130 / 119 < paperErfFactor ∧
      propSPhi0 H < paperErfFactor := by
  intro H paperErfFactor
  have hphi0 : propSPhi0 H ≤ 109 / 120 := by
    have hb := (propSPhi0_taylor_bounds (H := H) (by norm_num [H])).2
    norm_num [H] at hb
    exact hb
  have hphi1 : 26 / 35 ≤ propSPhi1 H := by
    have hb := (propSPhi1_taylor_bounds (H := H) (by norm_num [H])).1
    norm_num [H] at hb
    exact hb
  have hsqrt_erf : 52 / 35 ≤ Real.sqrt Real.pi * TauCeti.Real.erf (Real.sqrt H) := by
    have heq : Real.sqrt Real.pi * TauCeti.Real.erf (Real.sqrt H) = 2 * propSPhi1 H := by
      rw [propSPhi1_def]
      simp [H]
      ring
    rw [heq]
    linarith
  have hexp1 : Real.exp 1 < 68 / 25 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_neg : 25 / 68 < Real.exp (-H) := by
    have hinv : (68 / 25 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
      inv_strictAnti₀ (Real.exp_pos 1) hexp1
    rw [← Real.exp_neg] at hinv
    norm_num [H] at hinv ⊢
    exact hinv
  have hpaper_eq : paperErfFactor =
      2 * (Real.sqrt Real.pi * TauCeti.Real.erf (Real.sqrt H)) * Real.exp (-H) := by
    dsimp only [paperErfFactor]
    simp only [H, Real.one_rpow, Real.sqrt_one]
    ring
  have hpaper_gt : 130 / 119 < paperErfFactor := by
    rw [hpaper_eq]
    have hmul : 2 * (52 / 35 : ℝ) * (25 / 68) <
        2 * (Real.sqrt Real.pi * TauCeti.Real.erf (Real.sqrt H)) * Real.exp (-H) := by
      have hpos1 : (0 : ℝ) < Real.sqrt Real.pi * TauCeti.Real.erf (Real.sqrt H) := by linarith
      nlinarith
    linarith
  exact ⟨hphi0, hpaper_gt, lt_of_le_of_lt hphi0
    ((by norm_num : (109 / 120 : ℝ) < 130 / 119).trans hpaper_gt)⟩

/-- Counterexample to the large-`H` exponential decay claim in `prop:S`: for `λ = 0`,
`propSPhi0 4 > 49/100` whereas `2 * 4^{-2} * exp(-4) < 1/100`, and `propSPhi0 H /
(2 H^{-2} exp(-H)) → +∞` as `H → ∞`. -/
theorem prop_S_large_H_decay_counterexample :
    let H : ℝ := 4
    let paperLargeH (x : ℝ) : ℝ := 2 * x ^ (-2 : ℤ) * Real.exp (-x)
    49 / 100 < propSPhi0 H ∧
      paperLargeH H < 1 / 100 ∧
      paperLargeH H < propSPhi0 H ∧
      Tendsto (fun x => propSPhi0 x / paperLargeH x) atTop atTop := by
  intro H paperLargeH
  have hphi1_at1 : 26 / 35 ≤ propSPhi1 1 := by
    have hb := (propSPhi1_taylor_bounds (H := 1) one_pos).1
    norm_num at hb
    exact hb
  have hsqrt_erf1 : 52 / 35 ≤ Real.sqrt Real.pi * TauCeti.Real.erf 1 := by
    have heq : Real.sqrt Real.pi * TauCeti.Real.erf 1 = 2 * propSPhi1 1 := by
      rw [propSPhi1_def]
      simp
      ring
    rw [heq]
    linarith
  have hsqrt_erf2 : 52 / 35 ≤ Real.sqrt Real.pi * TauCeti.Real.erf 2 := by
    have hm : TauCeti.Real.erf 1 ≤ TauCeti.Real.erf 2 :=
      TauCeti.Real.strictMono_erf.monotone (by norm_num)
    exact hsqrt_erf1.trans (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _))
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hphi0_4 : 49 / 100 < propSPhi0 H := by
    have h4eq : Real.sqrt (Real.pi * H) * TauCeti.Real.erf (Real.sqrt H) =
        2 * (Real.sqrt Real.pi * TauCeti.Real.erf 2) := by
      rw [show H = 4 by rfl, hsqrt4, Real.sqrt_mul Real.pi_pos.le, hsqrt4]
      ring
    rw [propSPhi0_def, h4eq]
    have hexp_pos : 0 < Real.exp (-H) := Real.exp_pos _
    norm_num [H] at hexp_pos ⊢
    linarith
  have hexp1_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexp4_ge16 : (16 : ℝ) ≤ Real.exp 4 := by
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1_ge2 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  have hpaper_4 : paperLargeH H < 1 / 100 := by
    have hexp_neg4 : Real.exp (-4) ≤ 1 / 16 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp4_ge16
    dsimp only [paperLargeH]
    norm_num [H] at hexp_neg4 ⊢
    linarith
  have htend : Tendsto (fun x => propSPhi0 x / paperLargeH x) atTop atTop := by
    have heq : ∀ᶠ x in atTop,
        (Real.sqrt (x / Real.pi) * propSPhi0 x) *
          ((Real.sqrt Real.pi / 2) * x * Real.sqrt x * Real.exp x) =
          propSPhi0 x / paperLargeH x := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [paperLargeH]
      rw [Real.sqrt_div hx.le, Real.exp_neg, zpow_neg, zpow_two]
      have hx0 : x ≠ 0 := hx.ne'
      have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hx0, hsx, hspi, (Real.exp_pos x).ne']
      rw [Real.sq_sqrt hx.le]
      ring
    have h1 : Tendsto (fun x => Real.sqrt (x / Real.pi) * propSPhi0 x) atTop (𝓝 1) :=
      tendsto_sqrt_mul_propSPhi0_atTop
    have h2 : Tendsto (fun x => (Real.sqrt Real.pi / 2) * x * Real.sqrt x * Real.exp x)
        atTop atTop := by
      have hc : 0 < Real.sqrt Real.pi / 2 := div_pos (Real.sqrt_pos.mpr Real.pi_pos) two_pos
      have hxsq : Tendsto (fun x : ℝ => x * Real.sqrt x) atTop atTop :=
        tendsto_id.atTop_mul_atTop₀ Real.tendsto_sqrt_atTop
      have hprod : Tendsto (fun x : ℝ => (x * Real.sqrt x) * Real.exp x) atTop atTop :=
        hxsq.atTop_mul_atTop₀ Real.tendsto_exp_atTop
      simpa [mul_assoc] using hprod.const_mul_atTop hc
    exact Tendsto.congr' heq (h1.pos_mul_atTop one_pos h2)
  exact ⟨hphi0_4, hpaper_4,
    hpaper_4.trans ((by norm_num : (1 / 100 : ℝ) < 49 / 100).trans hphi0_4), htend⟩

/-- Counterexample to the small-`H` formula for `c S_i` in `prop:S`: for `k = 2, i = 0, η = 1/10,
μ = 0`, `(η * k) * sWeight η k i μ = 1/200` whereas `(1/2) (C(k, i+2) - C(k, i+3) η μ) = 1/2`,
missing the factor `η²`. -/
theorem prop_S_cS_i_missing_eta_sq_counterexample :
    let k : ℕ := 2
    let i : ℕ := 0
    let η : ℝ := 1 / 10
    let μ : ℝ := 0
    let c : ℝ := η * k
    let paperSmall := (1 / 2 : ℝ) *
      ((Nat.choose k (i + 2) : ℝ) - (Nat.choose k (i + 3) : ℝ) * η * μ)
    c * sWeight η k i μ = 1 / 200 ∧
      paperSmall = 1 / 2 ∧
      c * sWeight η k i μ ≠ paperSmall := by
  intro k i η μ c paperSmall
  have h1 : c * sWeight η k i μ = 1 / 200 := by
    rw [sWeight_def]
    simp [c, k, i, η, μ]
    norm_num
  have h2 : paperSmall = 1 / 2 := by
    simp [paperSmall, k, i, η, μ]
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

end SpectralAndPropSCounterexamples

end Papers.arxiv_2312_16143
