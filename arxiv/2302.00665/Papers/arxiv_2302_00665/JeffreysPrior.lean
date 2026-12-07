module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalin Rao, Vivekananda Roy, "Necessary and
   sufficient conditions for posterior propriety for generalized linear mixed models",
   arXiv:2302.00665 (v2), https://arxiv.org/abs/2302.00665v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Approximate Jeffreys' Prior and Tail Comparison for GLMMs

This module formalizes Section 4 and the Appendix tail-comparison calculus
of Yalin Rao and Vivekananda Roy, *"Necessary and sufficient conditions for posterior propriety
for generalized linear mixed models"* (`arXiv:2302.00665v2`):

1. **Complete log-likelihood precision derivatives (Section 4)**: defines the complete-data
   likelihood block `completeLikelihoodBlock`, proves its logarithmic decomposition, and
   establishes the first and second `τ_j`-derivatives of `completeLogLikTerm`.
2. **Approximate independence Jeffreys' prior and power-prior domination (Section 4.1)**: defines
   `approxJeffreysComponent` and `approxJeffreysPrior`, proves the sum-of-differences identity,
   positivity under nontrivial random-effect design columns for canonical logistic and Poisson
   links, and the power-prior upper bound with exponent `a_i = -1 / 4` (`-(1 / 4) - 1 = -5 / 4`).
3. **One-way random intercept tail comparison (Section 4.2 and Appendix)**: compares
   `piJOneWay` against the Natarajan--Kass reference prior `piNKOneWay` for binary logistic
   and Poisson one-way random intercept models, proving strict antitonicity of the log-ratio
   `logRatioOneWay` in `τ`, strict monotonicity in `κ`, exact expanded derivative formulas,
   boundary limits at `0⁺` and `+∞`, existence and uniqueness of the crossing point `τ₀ > 0`,
   the three tail-dominance regimes, symmetry of `τ₀(β̂)` under `β̂ ↦ -β̂` in the binary model,
   strict monotonicity of `τ₀(β̂)` in `β̂` for the Poisson model, and the numerical crossing
   brackets for `n = 30`, `β̂ = 0` (`410 < τ₀ < 411` for binary and `26955 < τ₀ < 26956` for
   Poisson).

## Main declarations

- `Papers.arxiv_2302_00665.completeLogLikTerm`,
  `Papers.arxiv_2302_00665.hasDerivAt_completeLogLikTerm`,
  `Papers.arxiv_2302_00665.hasDerivAt_deriv_completeLogLikTerm`,
  `Papers.arxiv_2302_00665.completeLikelihoodBlock`,
  `Papers.arxiv_2302_00665.log_completeLikelihoodBlock`.
- `Papers.arxiv_2302_00665.approxJeffreysComponent`,
  `Papers.arxiv_2302_00665.approxJeffreysPrior`,
  `Papers.arxiv_2302_00665.approxJeffreysComponent_eq_sum`,
  `Papers.arxiv_2302_00665.jeffreys_diff_eq`,
  `Papers.arxiv_2302_00665.jeffreys_diff_le`,
  `Papers.arxiv_2302_00665.approxJeffreysComponent_nonneg`,
  `Papers.arxiv_2302_00665.approxJeffreysComponent_pos`,
  `Papers.arxiv_2302_00665.approxJeffreysComponent_le`,
  `Papers.arxiv_2302_00665.approxJeffreysPrior_le`,
  `Papers.arxiv_2302_00665.glmJeffreysCoeff`,
  `Papers.arxiv_2302_00665.binomialLogisticJeffreysCoeff`,
  `Papers.arxiv_2302_00665.binomialLogisticJeffreysCoeff_nonneg`,
  `Papers.arxiv_2302_00665.binomialLogisticJeffreysCoeff_pos`,
  `Papers.arxiv_2302_00665.binomialLogisticJeffreysCoeff_eq_glmJeffreysCoeff_of_binary`.
- `Papers.arxiv_2302_00665.piNKOneWay`,
  `Papers.arxiv_2302_00665.piJOneWay`,
  `Papers.arxiv_2302_00665.binaryKappa`,
  `Papers.arxiv_2302_00665.binaryKappa_neg`,
  `Papers.arxiv_2302_00665.poissonKappa`,
  `Papers.arxiv_2302_00665.logRatioOneWay`,
  `Papers.arxiv_2302_00665.piJOneWay_eq_approxJeffreysComponent`,
  `Papers.arxiv_2302_00665.hasDerivAt_logRatioOneWay`,
  `Papers.arxiv_2302_00665.deriv_logRatioOneWay_neg`,
  `Papers.arxiv_2302_00665.strictAntiOn_logRatioOneWay`,
  `Papers.arxiv_2302_00665.strictMonoOn_logRatioOneWay_kappa`,
  `Papers.arxiv_2302_00665.logRatioOneWay_binary_deriv_eq`,
  `Papers.arxiv_2302_00665.logRatioOneWay_poisson_deriv_eq`,
  `Papers.arxiv_2302_00665.tendsto_logRatioOneWay_zero`,
  `Papers.arxiv_2302_00665.tendsto_logRatioOneWay_atTop`,
  `Papers.arxiv_2302_00665.existsUnique_crossing_oneWay`,
  `Papers.arxiv_2302_00665.crossing_lt_of_kappa_lt`,
  `Papers.arxiv_2302_00665.poisson_crossing_lt_of_betaHat_lt`,
  `Papers.arxiv_2302_00665.binary_crossing_bracket_n30_zero`,
  `Papers.arxiv_2302_00665.poisson_crossing_bracket_n30_zero`.

## Source correspondence

Anchored to `glmmpropriety_final.tex` (`arXiv:2302.00665v2`):
- Section 4 (, lines 604–694): complete likelihood `completeLikelihoodBlock`,
  logarithm decomposition `log_completeLikelihoodBlock`, and precision derivatives
  `hasDerivAt_completeLogLikTerm`, `hasDerivAt_deriv_completeLogLikTerm`.
- Section 4.1 (lines 696–741): `approxJeffreysComponent`, `approxJeffreysPrior`,
  `approxJeffreysComponent_eq_sum`, `jeffreys_diff_eq`, `jeffreys_diff_le`,
  `approxJeffreysComponent_le`, `approxJeffreysPrior_le`, and canonical GLM mean derivatives
  (`glmJeffreysCoeff`, `binomialLogisticJeffreysCoeff`).
- Section 4.2 (, lines 742–781) and Appendix (lines 1322–1369):
  `piNKOneWay`, `piJOneWay`, `binaryKappa`, `binaryKappa_neg`, `poissonKappa`, `logRatioOneWay`,
  `hasDerivAt_logRatioOneWay`, `strictAntiOn_logRatioOneWay`, `strictMonoOn_logRatioOneWay_kappa`,
  `logRatioOneWay_binary_deriv_eq`, `logRatioOneWay_poisson_deriv_eq`,
  `tendsto_logRatioOneWay_zero`, `tendsto_logRatioOneWay_atTop`,
  `existsUnique_crossing_oneWay`, `crossing_lt_of_kappa_lt`,
  `poisson_crossing_lt_of_betaHat_lt`, and Table 1 crossing brackets.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00665

open Filter Topology

/-! ### Section 4: Complete Log-Likelihood Precision Derivatives -/

section CompleteLogLikelihood

/-- The `τ_j`-dependent summand `c_rest + (q_j / 2) * log τ_j - τ_j * uSq / 2` of the complete-data
log-likelihood `log L(β, τ | y, u)`, where `q_j` is the dimension of the `j`-th random-effect
block, `uSq = u_jᵀ u_j`, and `c_rest` collects all terms independent of `τ_j`. -/
noncomputable def completeLogLikTerm (q_j : ℕ) (uSq c_rest τ_j : ℝ) : ℝ :=
  c_rest + (q_j : ℝ) / 2 * Real.log τ_j - τ_j * uSq / 2

/-- Definitional unfolding of `completeLogLikTerm`. -/
theorem completeLogLikTerm_def (q_j : ℕ) (uSq c_rest τ_j : ℝ) :
    completeLogLikTerm q_j uSq c_rest τ_j =
      c_rest + (q_j : ℝ) / 2 * Real.log τ_j - τ_j * uSq / 2 :=
  rfl

/-- Evaluation of `completeLogLikTerm` at a precision parameter `τ_j`. -/
@[simp, grind =]
theorem completeLogLikTerm_apply (q_j : ℕ) (uSq c_rest τ_j : ℝ) :
    completeLogLikTerm q_j uSq c_rest τ_j =
      c_rest + (q_j : ℝ) / 2 * Real.log τ_j - τ_j * uSq / 2 :=
  rfl

/-- First derivative of the complete log-likelihood with respect to precision `τ_j > 0`:
`d/dτ_j log L(β, τ | y, u) = q_j * τ_j⁻¹ / 2 - u_jᵀ u_j / 2`. -/
theorem hasDerivAt_completeLogLikTerm (q_j : ℕ) (uSq c_rest : ℝ) {τ_j : ℝ} (hτ : 0 < τ_j) :
    HasDerivAt (completeLogLikTerm q_j uSq c_rest)
      ((q_j : ℝ) * τ_j⁻¹ / 2 - uSq / 2) τ_j := by
  have h1 : HasDerivAt (fun _ : ℝ ↦ c_rest) 0 τ_j := hasDerivAt_const τ_j c_rest
  have h2 : HasDerivAt (fun t : ℝ ↦ (q_j : ℝ) / 2 * Real.log t)
      ((q_j : ℝ) / 2 * τ_j⁻¹) τ_j :=
    (Real.hasDerivAt_log hτ.ne').const_mul ((q_j : ℝ) / 2)
  have h3 : HasDerivAt (fun t : ℝ ↦ t * uSq / 2) ((1 * uSq) / 2) τ_j :=
    ((hasDerivAt_id τ_j).mul_const uSq).div_const 2
  rw [show completeLogLikTerm q_j uSq c_rest =
      fun t : ℝ ↦ c_rest + (q_j : ℝ) / 2 * Real.log t - t * uSq / 2 from rfl]
  convert (h1.add h2).sub h3 using 1
  ring

/-- Second derivative of the complete log-likelihood with respect to precision `τ_j > 0`:
`d²/dτ_j² log L(β, τ | y, u) = -q_j * τ_j ^ (-2) / 2`. -/
theorem hasDerivAt_deriv_completeLogLikTerm (q_j : ℕ) (uSq : ℝ) {τ_j : ℝ} (hτ : 0 < τ_j) :
    HasDerivAt (fun t : ℝ ↦ (q_j : ℝ) * t⁻¹ / 2 - uSq / 2)
      (-(q_j : ℝ) * τ_j ^ (-2 : ℤ) / 2) τ_j := by
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(τ_j ^ 2)⁻¹) τ_j := hasDerivAt_inv hτ.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ (q_j : ℝ) * t⁻¹ / 2)
      ((q_j : ℝ) * (-(τ_j ^ 2)⁻¹) / 2) τ_j :=
    (hinv.const_mul (q_j : ℝ)).div_const 2
  have h2 : HasDerivAt (fun _ : ℝ ↦ uSq / 2) 0 τ_j := hasDerivAt_const τ_j (uSq / 2)
  convert h1.sub h2 using 1
  rw [zpow_neg]
  field_simp
  ring

/-- The complete-data likelihood `L(β, τ | y, u)` for `r` independent normal random-effect blocks
with block dimensions `q_j`, squared norms `uSq_j = u_jᵀ u_j`, conditional observation likelihood
product `pObs = ∏_{i=1}^n p(y_i | β, u)`, and block precisions `τ_j`. -/
noncomputable def completeLikelihoodBlock {r : ℕ} (q : Fin r → ℕ) (uSq : Fin r → ℝ)
    (pObs : ℝ) (τ : Fin r → ℝ) : ℝ :=
  pObs * (2 * Real.pi) ^ (-(∑ j : Fin r, q j : ℝ) / 2) *
    ∏ j : Fin r, τ j ^ ((q j : ℝ) / 2) * Real.exp (-τ j * uSq j / 2)

/-- Definitional unfolding of `completeLikelihoodBlock`. -/
theorem completeLikelihoodBlock_def {r : ℕ} (q : Fin r → ℕ) (uSq : Fin r → ℝ)
    (pObs : ℝ) (τ : Fin r → ℝ) :
    completeLikelihoodBlock q uSq pObs τ =
      pObs * (2 * Real.pi) ^ (-(∑ j : Fin r, q j : ℝ) / 2) *
        ∏ j : Fin r, τ j ^ ((q j : ℝ) / 2) * Real.exp (-τ j * uSq j / 2) :=
  rfl

/-- Evaluation of `completeLikelihoodBlock` at a precision vector `τ`. -/
@[simp, grind =]
theorem completeLikelihoodBlock_apply {r : ℕ} (q : Fin r → ℕ) (uSq : Fin r → ℝ)
    (pObs : ℝ) (τ : Fin r → ℝ) :
    completeLikelihoodBlock q uSq pObs τ =
      pObs * (2 * Real.pi) ^ (-(∑ j : Fin r, q j : ℝ) / 2) *
        ∏ j : Fin r, τ j ^ ((q j : ℝ) / 2) * Real.exp (-τ j * uSq j / 2) :=
  rfl

/-- When `pObs > 0` and `τ_j > 0` for all `j`, the logarithm of `completeLikelihoodBlock`
decomposes into
`log pObs - (∑_j q_j) / 2 * log (2π) + ∑_j ((q_j / 2) * log τ_j - τ_j * uSq_j / 2)`. -/
theorem log_completeLikelihoodBlock {r : ℕ} (q : Fin r → ℕ) (uSq : Fin r → ℝ)
    {pObs : ℝ} (hpObs : 0 < pObs) {τ : Fin r → ℝ} (hτ : ∀ j : Fin r, 0 < τ j) :
    Real.log (completeLikelihoodBlock q uSq pObs τ) =
      Real.log pObs - (∑ j : Fin r, (q j : ℝ)) / 2 * Real.log (2 * Real.pi) +
        ∑ j : Fin r, ((q j : ℝ) / 2 * Real.log (τ j) - τ j * uSq j / 2) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpow : 0 < (2 * Real.pi) ^ (-(∑ j : Fin r, q j : ℝ) / 2) :=
    Real.rpow_pos_of_pos h2pi _
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin r)),
      0 < τ j ^ ((q j : ℝ) / 2) * Real.exp (-τ j * uSq j / 2) :=
    fun j _ ↦ mul_pos (Real.rpow_pos_of_pos (hτ j) _) (Real.exp_pos _)
  have hprod : 0 < ∏ j : Fin r, τ j ^ ((q j : ℝ) / 2) * Real.exp (-τ j * uSq j / 2) :=
    Finset.prod_pos hterm
  rw [completeLikelihoodBlock_def, Real.log_mul (mul_pos hpObs hpow).ne' hprod.ne',
    Real.log_mul hpObs.ne' hpow.ne', Real.log_rpow h2pi,
    Real.log_prod fun j hj ↦ (hterm j hj).ne']
  have hsum :
      ∑ j : Fin r, Real.log (τ j ^ ((q j : ℝ) / 2) * Real.exp (-τ j * uSq j / 2)) =
        ∑ j : Fin r, ((q j : ℝ) / 2 * Real.log (τ j) - τ j * uSq j / 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_mul (Real.rpow_pos_of_pos (hτ j) _).ne' (Real.exp_pos _).ne',
      Real.log_rpow (hτ j), Real.log_exp]
    ring
  rw [hsum]
  ring

/-- Isolating the `k`-th precision parameter `τ_k` in
`Real.log (completeLikelihoodBlock q uSq pObs τ)` recovers
`completeLogLikTerm (q k) (uSq k) c_rest (τ k)`. -/
theorem log_completeLikelihoodBlock_eq_completeLogLikTerm {r : ℕ} (q : Fin r → ℕ)
    (uSq : Fin r → ℝ) {pObs : ℝ} (hpObs : 0 < pObs) {τ : Fin r → ℝ}
    (hτ : ∀ j : Fin r, 0 < τ j) (k : Fin r) :
    Real.log (completeLikelihoodBlock q uSq pObs τ) =
      completeLogLikTerm (q k) (uSq k)
        (Real.log pObs - (∑ j : Fin r, (q j : ℝ)) / 2 * Real.log (2 * Real.pi) +
          ∑ j ∈ Finset.univ.erase k, ((q j : ℝ) / 2 * Real.log (τ j) - τ j * uSq j / 2))
        (τ k) := by
  rw [log_completeLikelihoodBlock q uSq hpObs hτ, completeLogLikTerm_def,
    ← Finset.add_sum_erase _ (fun j ↦ (q j : ℝ) / 2 * Real.log (τ j) - τ j * uSq j / 2)
      (Finset.mem_univ k)]
  ring

end CompleteLogLikelihood

/-! ### Section 4.1: Approximate Jeffreys' Prior and Power-Prior Domination -/

section ApproxJeffreysPrior

/-- The `i`-th marginal factor `π_J(τ_i)` of the approximate Jeffreys' prior for a random-effect
block of dimension `q_i` with precision-shift vector `c : Fin q_i → ℝ`. -/
noncomputable def approxJeffreysComponent (q_i : ℕ) (c : Fin q_i → ℝ) (τ_i : ℝ) : ℝ :=
  Real.sqrt ((q_i : ℝ) * τ_i ^ (-2 : ℤ) / 2 - ∑ m : Fin q_i, (τ_i + c m) ^ (-2 : ℤ) / 2)

/-- Definitional unfolding of `approxJeffreysComponent`. -/
theorem approxJeffreysComponent_def (q_i : ℕ) (c : Fin q_i → ℝ) (τ_i : ℝ) :
    approxJeffreysComponent q_i c τ_i =
      Real.sqrt ((q_i : ℝ) * τ_i ^ (-2 : ℤ) / 2 - ∑ m : Fin q_i, (τ_i + c m) ^ (-2 : ℤ) / 2) :=
  rfl

/-- At `c = 0`, `approxJeffreysComponent q_i 0 τ_i` vanishes identically. -/
@[simp, grind =]
theorem approxJeffreysComponent_zero (q_i : ℕ) (τ_i : ℝ) :
    approxJeffreysComponent q_i 0 τ_i = 0 := by
  have hzero :
      (q_i : ℝ) * τ_i ^ (-2 : ℤ) / 2 - ∑ m : Fin q_i, (τ_i + (0 : Fin q_i → ℝ) m) ^ (-2 : ℤ) / 2 =
        0 := by
    simp
    ring
  rw [approxJeffreysComponent_def, hzero, Real.sqrt_zero]

/-- The approximate independence Jeffreys' prior `π_J(β, τ) = ∏_{i=1}^r π_J(τ_i)` across `r`
random-effect variance components. -/
noncomputable def approxJeffreysPrior {r : ℕ} (q : Fin r → ℕ)
    (c : (i : Fin r) → Fin (q i) → ℝ) (τ : Fin r → ℝ) : ℝ :=
  ∏ i : Fin r, approxJeffreysComponent (q i) (c i) (τ i)

/-- Definitional unfolding of `approxJeffreysPrior`. -/
theorem approxJeffreysPrior_def {r : ℕ} (q : Fin r → ℕ)
    (c : (i : Fin r) → Fin (q i) → ℝ) (τ : Fin r → ℝ) :
    approxJeffreysPrior q c τ =
      ∏ i : Fin r, approxJeffreysComponent (q i) (c i) (τ i) :=
  rfl

/-- Evaluation of `approxJeffreysPrior` at a precision vector `τ`. -/
@[simp, grind =]
theorem approxJeffreysPrior_apply {r : ℕ} (q : Fin r → ℕ)
    (c : (i : Fin r) → Fin (q i) → ℝ) (τ : Fin r → ℝ) :
    approxJeffreysPrior q c τ =
      ∏ i : Fin r, approxJeffreysComponent (q i) (c i) (τ i) :=
  rfl

/-- At `c = 0` with `0 < r`, `approxJeffreysPrior q 0 τ` vanishes identically. -/
theorem approxJeffreysPrior_zero {r : ℕ} [NeZero r] (q : Fin r → ℕ) (τ : Fin r → ℝ) :
    approxJeffreysPrior q 0 τ = 0 := by
  rw [approxJeffreysPrior_def]
  exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin r)) (approxJeffreysComponent_zero (q 0) (τ 0))

/-- Rewriting `approxJeffreysComponent` as the square root of the sum of inverse-square differences
`1 / (2 * τ_i ^ 2) - 1 / (2 * (τ_i + c m) ^ 2)`. -/
theorem approxJeffreysComponent_eq_sum (q_i : ℕ) (c : Fin q_i → ℝ) (τ_i : ℝ) :
    approxJeffreysComponent q_i c τ_i =
      Real.sqrt (∑ m : Fin q_i, (1 / (2 * τ_i ^ 2) - 1 / (2 * (τ_i + c m) ^ 2))) := by
  have hinv : ∀ x : ℝ, x ^ (-2 : ℤ) / 2 = 1 / (2 * x ^ 2) := fun x ↦ by
    rw [zpow_neg]
    norm_cast
    rw [div_eq_mul_inv, one_div, mul_inv, mul_comm]
  rw [approxJeffreysComponent_def]
  congr 1
  have hconst : (q_i : ℝ) * (1 / (2 * τ_i ^ 2)) = ∑ _m : Fin q_i, (1 / (2 * τ_i ^ 2)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_assoc, hinv τ_i, hconst, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hinv (τ_i + c m)]

/-- Algebraic decomposition of the inverse-square difference for `0 < τ_i` and `0 ≤ c_im`:
`1 / (2 * τ_i ^ 2) - 1 / (2 * (τ_i + c_im) ^ 2)` equals
`c_im / (2 * τ_i ^ 2 * (τ_i + c_im)) + c_im / (2 * τ_i * (τ_i + c_im) ^ 2)`. -/
theorem jeffreys_diff_eq {τ_i c_im : ℝ} (hτ : 0 < τ_i) (hc : 0 ≤ c_im) :
    1 / (2 * τ_i ^ 2) - 1 / (2 * (τ_i + c_im) ^ 2) =
      c_im / (2 * τ_i ^ 2 * (τ_i + c_im)) + c_im / (2 * τ_i * (τ_i + c_im) ^ 2) := by
  have hτc : 0 < τ_i + c_im := by positivity
  field_simp
  ring

/-- AM--GM upper bound on each summand of `approxJeffreysComponent` for `0 < τ_i` and `0 ≤ c_im`:
`1 / (2 * τ_i ^ 2) - 1 / (2 * (τ_i + c_im) ^ 2) ≤ Real.sqrt c_im / (2 * τ_i ^ (5 / 2))`. -/
theorem jeffreys_diff_le {τ_i c_im : ℝ} (hτ : 0 < τ_i) (hc : 0 ≤ c_im) :
    1 / (2 * τ_i ^ 2) - 1 / (2 * (τ_i + c_im) ^ 2) ≤
      Real.sqrt c_im / (2 * τ_i ^ ((5 : ℝ) / 2)) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · have hτc : 0 < τ_i + c_im := by positivity
    have hsqrt_τ : 0 < Real.sqrt τ_i := Real.sqrt_pos.mpr hτ
    have hsqrt_c : 0 < Real.sqrt c_im := Real.sqrt_pos.mpr hc_pos
    have hamgm : 2 * Real.sqrt τ_i * Real.sqrt c_im ≤ τ_i + c_im := by
      have hsq : 0 ≤ (Real.sqrt τ_i - Real.sqrt c_im) ^ 2 := sq_nonneg _
      nlinarith [Real.sq_sqrt hτ.le, Real.sq_sqrt hc_pos.le]
    have hrpow52 : τ_i ^ ((5 : ℝ) / 2) = τ_i ^ 2 * Real.sqrt τ_i := by
      rw [show (5 : ℝ) / 2 = (2 : ℕ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add hτ,
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hterm1 :
        c_im / (2 * τ_i ^ 2 * (τ_i + c_im)) ≤ Real.sqrt c_im / (4 * τ_i ^ ((5 : ℝ) / 2)) := by
      have hden : 2 * τ_i ^ 2 * (2 * Real.sqrt τ_i * Real.sqrt c_im) ≤
          2 * τ_i ^ 2 * (τ_i + c_im) := by gcongr
      calc
        c_im / (2 * τ_i ^ 2 * (τ_i + c_im))
            ≤ c_im / (2 * τ_i ^ 2 * (2 * Real.sqrt τ_i * Real.sqrt c_im)) :=
          div_le_div_of_nonneg_left hc_pos.le (by positivity) hden
        _ = (Real.sqrt c_im * Real.sqrt c_im) /
              (2 * τ_i ^ 2 * (2 * Real.sqrt τ_i * Real.sqrt c_im)) := by
          rw [Real.mul_self_sqrt hc_pos.le]
        _ = Real.sqrt c_im / (4 * τ_i ^ ((5 : ℝ) / 2)) := by
          rw [hrpow52]
          field_simp
          ring
    have hterm2 :
        c_im / (2 * τ_i * (τ_i + c_im) ^ 2) ≤ Real.sqrt c_im / (4 * τ_i ^ ((5 : ℝ) / 2)) := by
      have hden_sq : τ_i * (2 * Real.sqrt τ_i * Real.sqrt c_im) ≤ (τ_i + c_im) ^ 2 := by
        nlinarith
      have hden : 2 * τ_i * (τ_i * (2 * Real.sqrt τ_i * Real.sqrt c_im)) ≤
          2 * τ_i * (τ_i + c_im) ^ 2 := by gcongr
      calc
        c_im / (2 * τ_i * (τ_i + c_im) ^ 2)
            ≤ c_im / (2 * τ_i * (τ_i * (2 * Real.sqrt τ_i * Real.sqrt c_im))) :=
          div_le_div_of_nonneg_left hc_pos.le (by positivity) hden
        _ = (Real.sqrt c_im * Real.sqrt c_im) /
              (2 * τ_i * (τ_i * (2 * Real.sqrt τ_i * Real.sqrt c_im))) := by
          rw [Real.mul_self_sqrt hc_pos.le]
        _ = Real.sqrt c_im / (4 * τ_i ^ ((5 : ℝ) / 2)) := by
          rw [hrpow52]
          field_simp
          ring
    rw [jeffreys_diff_eq hτ hc_pos.le]
    calc
      c_im / (2 * τ_i ^ 2 * (τ_i + c_im)) + c_im / (2 * τ_i * (τ_i + c_im) ^ 2)
          ≤ Real.sqrt c_im / (4 * τ_i ^ ((5 : ℝ) / 2)) +
              Real.sqrt c_im / (4 * τ_i ^ ((5 : ℝ) / 2)) := add_le_add hterm1 hterm2
      _ = Real.sqrt c_im / (2 * τ_i ^ ((5 : ℝ) / 2)) := by ring

/-- `approxJeffreysComponent` is unconditionally nonnegative. -/
theorem approxJeffreysComponent_nonneg (q_i : ℕ) (c : Fin q_i → ℝ) (τ_i : ℝ) :
    0 ≤ approxJeffreysComponent q_i c τ_i :=
  Real.sqrt_nonneg _

/-- `approxJeffreysPrior` is unconditionally nonnegative. -/
theorem approxJeffreysPrior_nonneg {r : ℕ} (q : Fin r → ℕ)
    (c : (i : Fin r) → Fin (q i) → ℝ) (τ : Fin r → ℝ) :
    0 ≤ approxJeffreysPrior q c τ :=
  Finset.prod_nonneg fun i _ ↦ approxJeffreysComponent_nonneg (q i) (c i) (τ i)

/-- Whenever `0 < τ_i`, `0 ≤ c m` for all `m`, and `0 < c m` for at least one `m`,
`approxJeffreysComponent q_i c τ_i` is strictly positive. -/
theorem approxJeffreysComponent_pos (q_i : ℕ) {c : Fin q_i → ℝ}
    (hc : ∀ m : Fin q_i, 0 ≤ c m) (hpos : ∃ m : Fin q_i, 0 < c m)
    {τ_i : ℝ} (hτ : 0 < τ_i) :
    0 < approxJeffreysComponent q_i c τ_i := by
  rw [approxJeffreysComponent_eq_sum, Real.sqrt_pos]
  refine Finset.sum_pos' (fun m _ ↦ ?_) ?_
  · have hτc : 0 < τ_i + c m := by linarith [hc m]
    have hsq : 2 * τ_i ^ 2 ≤ 2 * (τ_i + c m) ^ 2 := by nlinarith [hc m]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) hsq)
  · obtain ⟨m₀, hm₀⟩ := hpos
    refine ⟨m₀, Finset.mem_univ m₀, ?_⟩
    have hτc : 0 < τ_i + c m₀ := by linarith
    have hsq : 2 * τ_i ^ 2 < 2 * (τ_i + c m₀) ^ 2 := by nlinarith
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) hsq)

/-- Power-prior upper bound on `approxJeffreysComponent`: for `0 < τ_i` and `0 ≤ c m` for all `m`,
`π_J(τ_i) ≤ (∑_{m=1}^{q_i} √c_m / 2)^{1/2} * τ_i^{-5/4}`. -/
theorem approxJeffreysComponent_le (q_i : ℕ) {c : Fin q_i → ℝ}
    (hc : ∀ m : Fin q_i, 0 ≤ c m) {τ_i : ℝ} (hτ : 0 < τ_i) :
    approxJeffreysComponent q_i c τ_i ≤
      (∑ m : Fin q_i, Real.sqrt (c m) / 2) ^ ((1 : ℝ) / 2) * τ_i ^ (-(5 : ℝ) / 4) := by
  rw [approxJeffreysComponent_eq_sum]
  have hsum :
      ∑ m : Fin q_i, (1 / (2 * τ_i ^ 2) - 1 / (2 * (τ_i + c m) ^ 2)) ≤
        (∑ m : Fin q_i, Real.sqrt (c m) / 2) * τ_i ^ (-(5 : ℝ) / 2) := by
    calc
      ∑ m : Fin q_i, (1 / (2 * τ_i ^ 2) - 1 / (2 * (τ_i + c m) ^ 2))
          ≤ ∑ m : Fin q_i, Real.sqrt (c m) / (2 * τ_i ^ ((5 : ℝ) / 2)) :=
        Finset.sum_le_sum fun m _ ↦ jeffreys_diff_le hτ (hc m)
      _ = ∑ m : Fin q_i, (Real.sqrt (c m) / 2) * τ_i ^ (-(5 : ℝ) / 2) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg hτ.le]
        ring
      _ = (∑ m : Fin q_i, Real.sqrt (c m) / 2) * τ_i ^ (-(5 : ℝ) / 2) :=
        (Finset.sum_mul _ _ _).symm
  have hS : 0 ≤ ∑ m : Fin q_i, Real.sqrt (c m) / 2 :=
    Finset.sum_nonneg fun m _ ↦ by positivity
  calc
    Real.sqrt (∑ m : Fin q_i, (1 / (2 * τ_i ^ 2) - 1 / (2 * (τ_i + c m) ^ 2)))
        ≤ Real.sqrt ((∑ m : Fin q_i, Real.sqrt (c m) / 2) * τ_i ^ (-(5 : ℝ) / 2)) :=
      Real.sqrt_le_sqrt hsum
    _ = ((∑ m : Fin q_i, Real.sqrt (c m) / 2) * τ_i ^ (-(5 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
      Real.sqrt_eq_rpow _
    _ = (∑ m : Fin q_i, Real.sqrt (c m) / 2) ^ ((1 : ℝ) / 2) *
          (τ_i ^ (-(5 : ℝ) / 2)) ^ ((1 : ℝ) / 2) :=
      Real.mul_rpow hS (Real.rpow_nonneg hτ.le _)
    _ = (∑ m : Fin q_i, Real.sqrt (c m) / 2) ^ ((1 : ℝ) / 2) * τ_i ^ (-(5 : ℝ) / 4) := by
      rw [← Real.rpow_mul hτ.le]
      norm_num

/-- Product power-prior domination for the approximate independence Jeffreys' prior `π_J(β, τ)`
with power-prior hyperparameters `a_i = -1 / 4` (`-(1 / 4) - 1 = -5 / 4`) and `b_i = 0`. -/
theorem approxJeffreysPrior_le {r : ℕ} (q : Fin r → ℕ)
    {c : (i : Fin r) → Fin (q i) → ℝ} (hc : ∀ (i : Fin r) (m : Fin (q i)), 0 ≤ c i m)
    {τ : Fin r → ℝ} (hτ : ∀ i : Fin r, 0 < τ i) :
    approxJeffreysPrior q c τ ≤
      (∏ i : Fin r, (∑ m : Fin (q i), Real.sqrt (c i m) / 2) ^ ((1 : ℝ) / 2)) *
        ∏ i : Fin r, τ i ^ (-(1 : ℝ) / 4 - 1) := by
  rw [approxJeffreysPrior_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ approxJeffreysComponent_nonneg (q i) (c i) (τ i))
    fun i _ ↦ ?_
  simpa only [show -(5 : ℝ) / 4 = -(1 : ℝ) / 4 - 1 by norm_num] using
    approxJeffreysComponent_le (q i) (hc i) (hτ i)

/-- Positive-exponent form `exp η / (1 + exp η) ^ 2` of the canonical logistic mean derivative. -/
theorem deriv_logisticMean_eq_exp (η : ℝ) :
    deriv Real.sigmoid η = Real.exp η / (1 + Real.exp η) ^ 2 := by
  rw [(Real.hasDerivAt_sigmoid η).deriv, Real.sigmoid_mul_one_sub_sigmoid, Real.exp_neg]
  have hexp : 0 < Real.exp η := Real.exp_pos η
  field_simp
  ring

/-- Strict positivity of the canonical logistic mean derivative `t'(η) > 0`. -/
theorem deriv_logisticMean_pos (η : ℝ) : 0 < deriv Real.sigmoid η := by
  rw [(Real.hasDerivAt_sigmoid η).deriv]
  exact mul_pos (Real.sigmoid_pos η) (sub_pos.mpr (Real.sigmoid_lt_one η))

/-- Derivative of the scaled binomial logistic mean function `η ↦ m * Real.sigmoid η`. -/
theorem hasDerivAt_binomialLogisticMean (m : ℕ) (η : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (m : ℝ) * Real.sigmoid x)
      ((m : ℝ) * (Real.sigmoid η * (1 - Real.sigmoid η))) η :=
  (Real.hasDerivAt_sigmoid η).const_mul (m : ℝ)

/-- Strict positivity of the binomial logistic mean derivative when `0 < m`. -/
theorem deriv_binomialLogisticMean_pos {m : ℕ} (hm : 0 < m) (η : ℝ) :
    0 < deriv (fun x : ℝ ↦ (m : ℝ) * Real.sigmoid x) η := by
  rw [(hasDerivAt_binomialLogisticMean m η).deriv]
  exact mul_pos (Nat.cast_pos.mpr hm)
    (mul_pos (Real.sigmoid_pos η) (sub_pos.mpr (Real.sigmoid_lt_one η)))

/-- Strict positivity of the canonical Poisson mean derivative `t'(η) = exp η > 0`. -/
theorem deriv_poissonMean_pos (η : ℝ) : 0 < deriv Real.exp η := by
  rw [(Real.hasDerivAt_exp η).deriv]
  exact Real.exp_pos η

/-- The GLM precision-shift coefficient `c_{im} = ∑_{k=1}^n (Z_{block, k, m})² * t'(η_k)` for a
random-effect design block `Z_block : Fin n → Fin q_i → ℝ`, mean derivative `tDeriv : ℝ → ℝ`,
and linear predictor `η : Fin n → ℝ`. -/
def glmJeffreysCoeff {n q_i : ℕ} (Z_block : Fin n → Fin q_i → ℝ)
    (tDeriv : ℝ → ℝ) (η : Fin n → ℝ) (m : Fin q_i) : ℝ :=
  ∑ k : Fin n, (Z_block k m) ^ 2 * tDeriv (η k)

/-- Definitional unfolding of `glmJeffreysCoeff`. -/
theorem glmJeffreysCoeff_def {n q_i : ℕ} (Z_block : Fin n → Fin q_i → ℝ)
    (tDeriv : ℝ → ℝ) (η : Fin n → ℝ) (m : Fin q_i) :
    glmJeffreysCoeff Z_block tDeriv η m =
      ∑ k : Fin n, (Z_block k m) ^ 2 * tDeriv (η k) :=
  rfl

/-- Evaluation of `glmJeffreysCoeff` at column `m`. -/
@[simp, grind =]
theorem glmJeffreysCoeff_apply {n q_i : ℕ} (Z_block : Fin n → Fin q_i → ℝ)
    (tDeriv : ℝ → ℝ) (η : Fin n → ℝ) (m : Fin q_i) :
    glmJeffreysCoeff Z_block tDeriv η m =
      ∑ k : Fin n, (Z_block k m) ^ 2 * tDeriv (η k) :=
  rfl

/-- At `Z_block = 0`, `glmJeffreysCoeff` vanishes identically. -/
theorem glmJeffreysCoeff_zero_matrix {n q_i : ℕ} (tDeriv : ℝ → ℝ) (η : Fin n → ℝ) (m : Fin q_i) :
    glmJeffreysCoeff (0 : Fin n → Fin q_i → ℝ) tDeriv η m = 0 := by
  simp

/-- Nonnegativity `c_{im} ≥ 0` whenever `t'(η_k) ≥ 0` for all `k`. -/
theorem glmJeffreysCoeff_nonneg {n q_i : ℕ} (Z_block : Fin n → Fin q_i → ℝ)
    {tDeriv : ℝ → ℝ} {η : Fin n → ℝ} (ht : ∀ k : Fin n, 0 ≤ tDeriv (η k)) (m : Fin q_i) :
    0 ≤ glmJeffreysCoeff Z_block tDeriv η m := by
  rw [glmJeffreysCoeff_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (ht k)

/-- Strict positivity `c_{im} > 0` whenever `t'(η_k) > 0` for all `k` and column `m` of `Z_block`
has at least one nonzero entry. -/
theorem glmJeffreysCoeff_pos {n q_i : ℕ} {Z_block : Fin n → Fin q_i → ℝ}
    {tDeriv : ℝ → ℝ} {η : Fin n → ℝ} (ht : ∀ k : Fin n, 0 < tDeriv (η k))
    {m : Fin q_i} (hcol : ∃ k : Fin n, Z_block k m ≠ 0) :
    0 < glmJeffreysCoeff Z_block tDeriv η m := by
  rw [glmJeffreysCoeff_def]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (sq_nonneg _) (ht k).le) ?_
  obtain ⟨k₀, hk₀⟩ := hcol
  exact ⟨k₀, Finset.mem_univ k₀, mul_pos (sq_pos_iff.mpr hk₀) (ht k₀)⟩

/-- Strict positivity `c_{im} > 0` phrased directly via nonvanishing of the `m`-th column vector
`fun k ↦ Z_block k m`. -/
theorem glmJeffreysCoeff_pos_of_col_ne_zero {n q_i : ℕ} {Z_block : Fin n → Fin q_i → ℝ}
    {tDeriv : ℝ → ℝ} {η : Fin n → ℝ} (ht : ∀ k : Fin n, 0 < tDeriv (η k))
    {m : Fin q_i} (hcol : (fun k : Fin n ↦ Z_block k m) ≠ 0) :
    0 < glmJeffreysCoeff Z_block tDeriv η m :=
  glmJeffreysCoeff_pos ht (Function.ne_iff.mp hcol)

/-- Nonnegativity of `glmJeffreysCoeff` for the canonical logistic link
(`tDeriv = deriv Real.sigmoid`). -/
theorem glmJeffreysCoeff_logistic_nonneg {n q_i : ℕ} (Z_block : Fin n → Fin q_i → ℝ)
    (η : Fin n → ℝ) (m : Fin q_i) :
    0 ≤ glmJeffreysCoeff Z_block (deriv Real.sigmoid) η m :=
  glmJeffreysCoeff_nonneg Z_block (fun k ↦ (deriv_logisticMean_pos (η k)).le) m

/-- Strict positivity of `glmJeffreysCoeff` for the canonical logistic link when column `m` of
`Z_block` is nonzero. -/
theorem glmJeffreysCoeff_logistic_pos {n q_i : ℕ} {Z_block : Fin n → Fin q_i → ℝ}
    (η : Fin n → ℝ) {m : Fin q_i} (hcol : ∃ k : Fin n, Z_block k m ≠ 0) :
    0 < glmJeffreysCoeff Z_block (deriv Real.sigmoid) η m :=
  glmJeffreysCoeff_pos (fun k ↦ deriv_logisticMean_pos (η k)) hcol

/-- Nonnegativity of `glmJeffreysCoeff` for the canonical Poisson log link
(`tDeriv = deriv Real.exp`). -/
theorem glmJeffreysCoeff_poisson_nonneg {n q_i : ℕ} (Z_block : Fin n → Fin q_i → ℝ)
    (η : Fin n → ℝ) (m : Fin q_i) :
    0 ≤ glmJeffreysCoeff Z_block (deriv Real.exp) η m :=
  glmJeffreysCoeff_nonneg Z_block (fun k ↦ (deriv_poissonMean_pos (η k)).le) m

/-- Strict positivity of `glmJeffreysCoeff` for the canonical Poisson log link when column `m` of
`Z_block` is nonzero. -/
theorem glmJeffreysCoeff_poisson_pos {n q_i : ℕ} {Z_block : Fin n → Fin q_i → ℝ}
    (η : Fin n → ℝ) {m : Fin q_i} (hcol : ∃ k : Fin n, Z_block k m ≠ 0) :
    0 < glmJeffreysCoeff Z_block (deriv Real.exp) η m :=
  glmJeffreysCoeff_pos (fun k ↦ deriv_poissonMean_pos (η k)) hcol

/-- The binomial-logistic precision-shift coefficient
`c_{i,col} = ∑_{k=1}^n (Z_{block, k, col})² * (m_k * deriv Real.sigmoid η_k)` accounting for
per-observation binomial trial counts `m : Fin n → ℕ`. -/
noncomputable def binomialLogisticJeffreysCoeff {n q_i : ℕ} (Z_block : Fin n → Fin q_i → ℝ)
    (m : Fin n → ℕ) (η : Fin n → ℝ) (col : Fin q_i) : ℝ :=
  ∑ k : Fin n, (Z_block k col) ^ 2 * ((m k : ℝ) * deriv Real.sigmoid (η k))

/-- Definitional unfolding of `binomialLogisticJeffreysCoeff`. -/
theorem binomialLogisticJeffreysCoeff_def {n q_i : ℕ} (Z_block : Fin n → Fin q_i → ℝ)
    (m : Fin n → ℕ) (η : Fin n → ℝ) (col : Fin q_i) :
    binomialLogisticJeffreysCoeff Z_block m η col =
      ∑ k : Fin n, (Z_block k col) ^ 2 * ((m k : ℝ) * deriv Real.sigmoid (η k)) :=
  rfl

/-- Evaluation of `binomialLogisticJeffreysCoeff` at column `col`. -/
@[simp, grind =]
theorem binomialLogisticJeffreysCoeff_apply {n q_i : ℕ} (Z_block : Fin n → Fin q_i → ℝ)
    (m : Fin n → ℕ) (η : Fin n → ℝ) (col : Fin q_i) :
    binomialLogisticJeffreysCoeff Z_block m η col =
      ∑ k : Fin n, (Z_block k col) ^ 2 * ((m k : ℝ) * deriv Real.sigmoid (η k)) :=
  rfl

/-- Nonnegativity `c_{i,col} ≥ 0` for the binomial-logistic precision-shift coefficient. -/
theorem binomialLogisticJeffreysCoeff_nonneg {n q_i : ℕ} (Z_block : Fin n → Fin q_i → ℝ)
    (m : Fin n → ℕ) (η : Fin n → ℝ) (col : Fin q_i) :
    0 ≤ binomialLogisticJeffreysCoeff Z_block m η col := by
  rw [binomialLogisticJeffreysCoeff_def]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (deriv_logisticMean_pos (η k)).le)

/-- Strict positivity `c_{i,col} > 0` for the binomial-logistic precision-shift coefficient when
all trial counts satisfy `0 < m k` and column `col` of `Z_block` has at least one nonzero entry. -/
theorem binomialLogisticJeffreysCoeff_pos {n q_i : ℕ} {Z_block : Fin n → Fin q_i → ℝ}
    {m : Fin n → ℕ} (hm : ∀ k, 0 < m k) (η : Fin n → ℝ) {col : Fin q_i}
    (hcol : ∃ k : Fin n, Z_block k col ≠ 0) :
    0 < binomialLogisticJeffreysCoeff Z_block m η col := by
  rw [binomialLogisticJeffreysCoeff_def]
  refine Finset.sum_pos' (fun k _ ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (deriv_logisticMean_pos (η k)).le)) ?_
  obtain ⟨k₀, hk₀⟩ := hcol
  exact ⟨k₀, Finset.mem_univ k₀,
    mul_pos (sq_pos_iff.mpr hk₀)
      (mul_pos (Nat.cast_pos.mpr (hm k₀)) (deriv_logisticMean_pos (η k₀)))⟩

/-- Specialization of `binomialLogisticJeffreysCoeff` to unit trial counts `m k = 1` recovers
`glmJeffreysCoeff Z_block (deriv Real.sigmoid) η col`. -/
theorem binomialLogisticJeffreysCoeff_eq_glmJeffreysCoeff_of_binary {n q_i : ℕ}
    (Z_block : Fin n → Fin q_i → ℝ) {m : Fin n → ℕ} (hm : ∀ k, m k = 1)
    (η : Fin n → ℝ) (col : Fin q_i) :
    binomialLogisticJeffreysCoeff Z_block m η col =
      glmJeffreysCoeff Z_block (deriv Real.sigmoid) η col := by
  rw [binomialLogisticJeffreysCoeff_def, glmJeffreysCoeff_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hm k, Nat.cast_one, one_mul]

end ApproxJeffreysPrior

/-! ### Section 4.2 and Appendix: One-Way Random Intercept Tail Comparison -/

section OneWayComparison

/-- Natarajan--Kass approximate Jeffreys' prior kernel `π_{NK}(τ) = (1 + κ * τ)⁻¹` for a
one-way random intercept GLMM (`p = q = q_1 = r = 1`). -/
noncomputable def piNKOneWay (κ τ : ℝ) : ℝ :=
  (1 + κ * τ)⁻¹

/-- Definitional unfolding of `piNKOneWay`. -/
theorem piNKOneWay_def (κ τ : ℝ) : piNKOneWay κ τ = (1 + κ * τ)⁻¹ := rfl

/-- Evaluation of `piNKOneWay` at `(κ, τ)`. -/
@[simp, grind =]
theorem piNKOneWay_apply (κ τ : ℝ) : piNKOneWay κ τ = (1 + κ * τ)⁻¹ := rfl

/-- At `κ = 0`, `piNKOneWay 0 τ = 1`. -/
theorem piNKOneWay_zero_left (τ : ℝ) : piNKOneWay 0 τ = 1 := by
  simp

/-- At `τ = 0`, `piNKOneWay κ 0 = 1`. -/
theorem piNKOneWay_zero_right (κ : ℝ) : piNKOneWay κ 0 = 1 := by
  simp

/-- Proposed approximate Jeffreys' prior kernel `π_J(τ) = (τ^{-2} / 2 - (τ + κ)^{-2} / 2)^{1/2}`
for a one-way random intercept GLMM (`p = q = q_1 = r = 1`). -/
noncomputable def piJOneWay (κ τ : ℝ) : ℝ :=
  (τ ^ (-2 : ℤ) / 2 - (τ + κ) ^ (-2 : ℤ) / 2) ^ ((1 : ℝ) / 2)

/-- Definitional unfolding of `piJOneWay`. -/
theorem piJOneWay_def (κ τ : ℝ) :
    piJOneWay κ τ = (τ ^ (-2 : ℤ) / 2 - (τ + κ) ^ (-2 : ℤ) / 2) ^ ((1 : ℝ) / 2) :=
  rfl

/-- At `κ = 0`, `piJOneWay 0 τ = 0`. -/
@[simp, grind =]
theorem piJOneWay_zero_left (τ : ℝ) : piJOneWay 0 τ = 0 := by
  simp [piJOneWay_def]

/-- Information scale `κ = n * exp β̂ / (1 + exp β̂) ^ 2` for the one-way binary logistic
random intercept GLMM with `n` observations and fixed-effect MLE `β̂`. -/
noncomputable def binaryKappa (n : ℕ) (betaHat : ℝ) : ℝ :=
  (n : ℝ) * Real.exp betaHat / (1 + Real.exp betaHat) ^ 2

/-- Definitional unfolding of `binaryKappa`. -/
theorem binaryKappa_def (n : ℕ) (betaHat : ℝ) :
    binaryKappa n betaHat = (n : ℝ) * Real.exp betaHat / (1 + Real.exp betaHat) ^ 2 :=
  rfl

/-- Evaluation of `binaryKappa` at `(n, betaHat)`. -/
@[simp, grind =]
theorem binaryKappa_apply (n : ℕ) (betaHat : ℝ) :
    binaryKappa n betaHat = (n : ℝ) * Real.exp betaHat / (1 + Real.exp betaHat) ^ 2 :=
  rfl

/-- At `n = 0`, `binaryKappa 0 betaHat = 0`. -/
theorem binaryKappa_zero (betaHat : ℝ) : binaryKappa 0 betaHat = 0 := by
  simp

/-- Information scale `κ = n * exp β̂` for the one-way Poisson log-link random intercept GLMM
with `n` observations and fixed-effect MLE `β̂`. -/
noncomputable def poissonKappa (n : ℕ) (betaHat : ℝ) : ℝ :=
  (n : ℝ) * Real.exp betaHat

/-- Definitional unfolding of `poissonKappa`. -/
theorem poissonKappa_def (n : ℕ) (betaHat : ℝ) :
    poissonKappa n betaHat = (n : ℝ) * Real.exp betaHat :=
  rfl

/-- Evaluation of `poissonKappa` at `(n, betaHat)`. -/
@[simp, grind =]
theorem poissonKappa_apply (n : ℕ) (betaHat : ℝ) :
    poissonKappa n betaHat = (n : ℝ) * Real.exp betaHat :=
  rfl

/-- At `n = 0`, `poissonKappa 0 betaHat = 0`. -/
theorem poissonKappa_zero (betaHat : ℝ) : poissonKappa 0 betaHat = 0 := by
  simp

/-- Log-ratio `f(τ) = log π_J(τ) - log π_{NK}(τ)` comparing the tails of `π_J` and `π_{NK}`
in the one-way random intercept GLMM. -/
noncomputable def logRatioOneWay (κ τ : ℝ) : ℝ :=
  Real.log (piJOneWay κ τ) - Real.log (piNKOneWay κ τ)

/-- Definitional unfolding of `logRatioOneWay`. -/
theorem logRatioOneWay_def (κ τ : ℝ) :
    logRatioOneWay κ τ = Real.log (piJOneWay κ τ) - Real.log (piNKOneWay κ τ) :=
  rfl

/-- At `κ = 0`, `logRatioOneWay 0 τ = 0`. -/
@[simp, grind =]
theorem logRatioOneWay_zero_left (τ : ℝ) : logRatioOneWay 0 τ = 0 := by
  simp [logRatioOneWay_def]

/-- Strict positivity of `binaryKappa n betaHat` when `0 < n`. -/
theorem binaryKappa_pos {n : ℕ} (hn : 0 < n) (betaHat : ℝ) : 0 < binaryKappa n betaHat := by
  rw [binaryKappa_def]
  positivity

/-- Symmetry of the one-way binary logistic information scale under sign flip of `β̂`:
`binaryKappa n (-betaHat) = binaryKappa n betaHat`. -/
theorem binaryKappa_neg (n : ℕ) (betaHat : ℝ) :
    binaryKappa n (-betaHat) = binaryKappa n betaHat := by
  rw [binaryKappa_def, binaryKappa_def, Real.exp_neg]
  have hexp : 0 < Real.exp betaHat := Real.exp_pos betaHat
  field_simp
  ring

/-- Strict positivity of `poissonKappa n betaHat` when `0 < n`. -/
theorem poissonKappa_pos {n : ℕ} (hn : 0 < n) (betaHat : ℝ) : 0 < poissonKappa n betaHat := by
  rw [poissonKappa_def]
  positivity

/-- Specialization of `glmJeffreysCoeff` for the one-way binary logistic model (`Z = 1_{n × 1}`,
`η_k = β̂`) yields `binaryKappa n betaHat`. -/
theorem glmJeffreysCoeff_oneWay_logistic (n : ℕ) (betaHat : ℝ) :
    glmJeffreysCoeff (fun _ : Fin n ↦ fun _ : Fin 1 ↦ (1 : ℝ))
      (deriv Real.sigmoid) (fun _ ↦ betaHat) 0 =
      binaryKappa n betaHat := by
  rw [glmJeffreysCoeff_def, binaryKappa_def]
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    deriv_logisticMean_eq_exp]
  ring

/-- Specialization of `glmJeffreysCoeff` for the one-way Poisson log-link model (`Z = 1_{n × 1}`,
`η_k = β̂`) yields `poissonKappa n betaHat`. -/
theorem glmJeffreysCoeff_oneWay_poisson (n : ℕ) (betaHat : ℝ) :
    glmJeffreysCoeff (fun _ : Fin n ↦ fun _ : Fin 1 ↦ (1 : ℝ))
      (deriv Real.exp) (fun _ ↦ betaHat) 0 =
      poissonKappa n betaHat := by
  rw [glmJeffreysCoeff_def, poissonKappa_def]
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    (Real.hasDerivAt_exp betaHat).deriv]

private lemma diffOneWay_eq {κ τ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) :
    τ ^ (-2 : ℤ) / 2 - (τ + κ) ^ (-2 : ℤ) / 2 =
      κ * (2 * τ + κ) / (2 * τ ^ 2 * (τ + κ) ^ 2) := by
  have hτκ : 0 < τ + κ := add_pos hτ hκ
  rw [zpow_neg, zpow_neg]
  norm_cast
  field_simp
  ring

private lemma diffOneWay_pos {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    0 < τ ^ (-2 : ℤ) / 2 - (τ + κ) ^ (-2 : ℤ) / 2 := by
  rw [diffOneWay_eq hτ hκ]
  have hτκ : 0 < τ + κ := add_pos hτ hκ
  positivity

/-- Strict positivity of `piNKOneWay κ τ` for `0 < κ` and `0 < τ`. -/
theorem piNKOneWay_pos {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) : 0 < piNKOneWay κ τ := by
  rw [piNKOneWay_def]
  positivity

/-- Strict positivity of `piJOneWay κ τ` for `0 < κ` and `0 < τ`. -/
theorem piJOneWay_pos {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) : 0 < piJOneWay κ τ := by
  rw [piJOneWay_def]
  exact Real.rpow_pos_of_pos (diffOneWay_pos hκ hτ) _

/-- Agreement between the one-way formula `piJOneWay κ τ` and the general component formula
`approxJeffreysComponent 1 (fun _ ↦ κ) τ` for `0 < τ` and `0 < κ`. -/
theorem piJOneWay_eq_approxJeffreysComponent {κ τ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) :
    piJOneWay κ τ = approxJeffreysComponent 1 (fun _ ↦ κ) τ := by
  have hpos : 0 < τ ^ (-2 : ℤ) / 2 - (τ + κ) ^ (-2 : ℤ) / 2 := diffOneWay_pos hκ hτ
  rw [piJOneWay_def, approxJeffreysComponent_def, Fin.sum_univ_one]
  simp only [Nat.cast_one, one_mul]
  refine (mul_self_inj_of_nonneg (Real.rpow_nonneg hpos.le _) (Real.sqrt_nonneg _)).mp ?_
  rw [← sq, ← sq, ← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hpos.le,
    Real.sq_sqrt hpos.le]
  norm_num

private lemma logRatioOneWay_eq_of_pos {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    logRatioOneWay κ τ =
      1 / 2 * (Real.log κ + Real.log (2 * τ + κ) - Real.log 2) -
        Real.log τ - Real.log (τ + κ) + Real.log (1 + κ * τ) := by
  have hτκ : 0 < τ + κ := add_pos hτ hκ
  have h2τκ : 0 < 2 * τ + κ := by linarith
  have h1κτ : 0 < 1 + κ * τ := by positivity
  have hdiff : 0 < τ ^ (-2 : ℤ) / 2 - (τ + κ) ^ (-2 : ℤ) / 2 := diffOneWay_pos hκ hτ
  rw [logRatioOneWay_def, piJOneWay_def, piNKOneWay_def, Real.log_rpow hdiff,
    diffOneWay_eq hτ hκ, Real.log_inv,
    Real.log_div (mul_pos hκ h2τκ).ne' (by positivity),
    Real.log_mul hκ.ne' h2τκ.ne',
    Real.log_mul (by positivity) (sq_pos_of_pos hτκ).ne',
    Real.log_mul two_ne_zero (sq_pos_of_pos hτ).ne',
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Derivative of the one-way log-ratio `logRatioOneWay κ` at any `τ > 0` for `κ > 0`:
`f'(τ) = -(κ * τ ^ 3 + 3 * τ ^ 2 + 3 * τ * κ + κ ^ 2) /`
`(τ * (τ + κ) * (2 * τ + κ) * (1 + κ * τ))`. -/
theorem hasDerivAt_logRatioOneWay {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    HasDerivAt (logRatioOneWay κ)
      (-(κ * τ ^ 3 + 3 * τ ^ 2 + 3 * τ * κ + κ ^ 2) /
        (τ * (τ + κ) * (2 * τ + κ) * (1 + κ * τ))) τ := by
  let g : ℝ → ℝ := fun t ↦
    1 / 2 * (Real.log κ + Real.log (2 * t + κ) - Real.log 2) -
      Real.log t - Real.log (t + κ) + Real.log (1 + κ * t)
  have heq : logRatioOneWay κ =ᶠ[𝓝 τ] g :=
    Filter.eventually_of_mem (Ioi_mem_nhds hτ) fun t ht ↦ logRatioOneWay_eq_of_pos hκ ht
  have h2τκ : 0 < 2 * τ + κ := by linarith
  have hτκ : 0 < τ + κ := add_pos hτ hκ
  have h1κτ : 0 < 1 + κ * τ := by positivity
  have d1 : HasDerivAt (fun t : ℝ ↦ 2 * t + κ) 2 τ := by
    simpa using ((hasDerivAt_id τ).const_mul 2).add_const κ
  have d_log1 : HasDerivAt (fun t : ℝ ↦ Real.log (2 * t + κ)) (2 / (2 * τ + κ)) τ :=
    d1.log h2τκ.ne'
  have d_part1 :
      HasDerivAt (fun t : ℝ ↦ 1 / 2 * (Real.log κ + Real.log (2 * t + κ) - Real.log 2))
        (1 / 2 * (0 + 2 / (2 * τ + κ) - 0)) τ :=
    (((hasDerivAt_const τ (Real.log κ)).add d_log1).sub
      (hasDerivAt_const τ (Real.log 2))).const_mul (1 / 2)
  have d_part2 : HasDerivAt Real.log τ⁻¹ τ := Real.hasDerivAt_log hτ.ne'
  have d_part3 : HasDerivAt (fun t : ℝ ↦ Real.log (t + κ)) (1 / (τ + κ)) τ := by
    simpa using ((hasDerivAt_id τ).add_const κ).log hτκ.ne'
  have d_part4 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + κ * t)) (κ / (1 + κ * τ)) τ := by
    simpa using ((hasDerivAt_const τ (1 : ℝ)).add ((hasDerivAt_id τ).const_mul κ)).log h1κτ.ne'
  have hg : HasDerivAt g
      (1 / 2 * (0 + 2 / (2 * τ + κ) - 0) - τ⁻¹ - 1 / (τ + κ) + κ / (1 + κ * τ)) τ :=
    ((d_part1.sub d_part2).sub d_part3).add d_part4
  refine (hg.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp
  ring

/-- Strict negativity of the derivative `deriv (logRatioOneWay κ) τ < 0` for `0 < κ` and `0 < τ`. -/
theorem deriv_logRatioOneWay_neg {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    deriv (logRatioOneWay κ) τ < 0 := by
  rw [(hasDerivAt_logRatioOneWay hκ hτ).deriv]
  have hnum : 0 < κ * τ ^ 3 + 3 * τ ^ 2 + 3 * τ * κ + κ ^ 2 := by positivity
  have hden : 0 < τ * (τ + κ) * (2 * τ + κ) * (1 + κ * τ) := by positivity
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-- Strict antitonicity of `logRatioOneWay κ` on `Set.Ioi 0` for `0 < κ`. -/
theorem strictAntiOn_logRatioOneWay {κ : ℝ} (hκ : 0 < κ) :
    StrictAntiOn (logRatioOneWay κ) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht ↦ (hasDerivAt_logRatioOneWay hκ ht).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]
  exact fun t ht ↦ deriv_logRatioOneWay_neg hκ ht

/-- Strict monotonicity of `κ ↦ logRatioOneWay κ τ` on `Set.Ioi 0` for any fixed `τ > 0`. -/
theorem strictMonoOn_logRatioOneWay_kappa {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (fun κ ↦ logRatioOneWay κ τ) (Set.Ioi 0) := by
  intro κ₁ hκ₁ κ₂ hκ₂ hκ
  have hκ₁_pos : 0 < κ₁ := hκ₁
  have hκ₂_pos : 0 < κ₂ := hκ₂
  have hpiJ : piJOneWay κ₁ τ < piJOneWay κ₂ τ := by
    rw [piJOneWay_def, piJOneWay_def]
    refine Real.rpow_lt_rpow (diffOneWay_pos hκ₁_pos hτ).le ?_ (by norm_num)
    have hτκ₁ : 0 < τ + κ₁ := add_pos hτ hκ₁_pos
    have hτκ₂ : 0 < τ + κ₂ := add_pos hτ hκ₂_pos
    have hinv_lt : (τ + κ₂) ^ (-2 : ℤ) < (τ + κ₁) ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg]
      norm_cast
      exact inv_strictAnti₀ (sq_pos_of_pos hτκ₁)
        ((sq_lt_sq₀ hτκ₁.le hτκ₂.le).mpr (by linarith))
    linarith
  have hpiNK : piNKOneWay κ₂ τ < piNKOneWay κ₁ τ := by
    rw [piNKOneWay_def, piNKOneWay_def]
    have h1κ₁ : 0 < 1 + κ₁ * τ := by positivity
    exact inv_strictAnti₀ h1κ₁ (by nlinarith)
  dsimp only
  rw [logRatioOneWay_def, logRatioOneWay_def]
  exact sub_lt_sub
    ((Real.log_lt_log_iff (piJOneWay_pos hκ₁_pos hτ) (piJOneWay_pos hκ₂_pos hτ)).mpr hpiJ)
    ((Real.log_lt_log_iff (piNKOneWay_pos hκ₂_pos hτ) (piNKOneWay_pos hκ₁_pos hτ)).mpr hpiNK)

/-- Expanded binary logistic derivative identity for `f'(τ)` matching the Appendix formula. -/
theorem logRatioOneWay_binary_deriv_eq {n : ℕ} (hn : 0 < n) (betaHat : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    deriv (logRatioOneWay (binaryKappa n betaHat)) τ =
      (-(3 * τ ^ 2 * (n : ℝ) * Real.exp betaHat) / (1 + Real.exp betaHat) ^ 2 -
        (3 * τ * (n : ℝ) ^ 2 * Real.exp (2 * betaHat)) / (1 + Real.exp betaHat) ^ 4 -
        ((n : ℝ) ^ 3 * Real.exp (3 * betaHat)) / (1 + Real.exp betaHat) ^ 6 -
        ((n : ℝ) ^ 3 * Real.exp (5 * betaHat)) / (1 + Real.exp betaHat) ^ 6 -
        (3 * τ ^ 2 * (n : ℝ) * Real.exp (3 * betaHat)) / (1 + Real.exp betaHat) ^ 2 -
        (3 * τ * (n : ℝ) ^ 2 * Real.exp (4 * betaHat)) / (1 + Real.exp betaHat) ^ 4 -
        (2 * (n : ℝ) ^ 3 * Real.exp (4 * betaHat)) / (1 + Real.exp betaHat) ^ 6 -
        (6 * τ ^ 2 * (n : ℝ) * Real.exp (2 * betaHat)) / (1 + Real.exp betaHat) ^ 2 -
        (6 * τ * (n : ℝ) ^ 2 * Real.exp (3 * betaHat)) / (1 + Real.exp betaHat) ^ 4 -
        (τ ^ 3 * (n : ℝ) ^ 2 * Real.exp (2 * betaHat)) / (1 + Real.exp betaHat) ^ 2) /
      (τ * (τ + (n : ℝ) * Real.exp betaHat / (1 + Real.exp betaHat) ^ 2) *
        (2 * τ + (n : ℝ) * Real.exp betaHat / (1 + Real.exp betaHat) ^ 2) *
        ((n : ℝ) * Real.exp betaHat / (1 + Real.exp betaHat) ^ 2) *
        ((1 + Real.exp betaHat) ^ 2 + (n : ℝ) * Real.exp betaHat * τ)) := by
  have hκ : 0 < binaryKappa n betaHat := binaryKappa_pos hn betaHat
  rw [(hasDerivAt_logRatioOneWay hκ hτ).deriv, binaryKappa_def]
  have he2 : Real.exp (2 * betaHat) = Real.exp betaHat ^ 2 := by
    rw [show 2 * betaHat = (2 : ℕ) * betaHat by norm_num, Real.exp_nat_mul]
  have he3 : Real.exp (3 * betaHat) = Real.exp betaHat ^ 3 := by
    rw [show 3 * betaHat = (3 : ℕ) * betaHat by norm_num, Real.exp_nat_mul]
  have he4 : Real.exp (4 * betaHat) = Real.exp betaHat ^ 4 := by
    rw [show 4 * betaHat = (4 : ℕ) * betaHat by norm_num, Real.exp_nat_mul]
  have he5 : Real.exp (5 * betaHat) = Real.exp betaHat ^ 5 := by
    rw [show 5 * betaHat = (5 : ℕ) * betaHat by norm_num, Real.exp_nat_mul]
  rw [he2, he3, he4, he5]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp_pos : 0 < Real.exp betaHat := Real.exp_pos betaHat
  have h1e_pos : 0 < 1 + Real.exp betaHat := by positivity
  have hden1 : 0 < τ + (n : ℝ) * Real.exp betaHat / (1 + Real.exp betaHat) ^ 2 := by positivity
  have hden2 : 0 < 2 * τ + (n : ℝ) * Real.exp betaHat / (1 + Real.exp betaHat) ^ 2 := by
    positivity
  have hden3 : 0 < (1 + Real.exp betaHat) ^ 2 + (n : ℝ) * Real.exp betaHat * τ := by positivity
  field_simp
  ring

/-- Expanded Poisson log-link derivative identity for `f'(τ)` matching the Appendix formula. -/
theorem logRatioOneWay_poisson_deriv_eq {n : ℕ} (hn : 0 < n) (betaHat : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    deriv (logRatioOneWay (poissonKappa n betaHat)) τ =
      (-3 * τ ^ 2 * (n : ℝ) * Real.exp betaHat -
        3 * τ * (n : ℝ) ^ 2 * Real.exp (2 * betaHat) -
        (n : ℝ) ^ 3 * Real.exp (3 * betaHat) -
        (n : ℝ) ^ 2 * Real.exp (2 * betaHat) * τ ^ 3) /
      ((τ ^ (-2 : ℤ) - (τ + (n : ℝ) * Real.exp betaHat) ^ (-2 : ℤ)) *
        (1 + (n : ℝ) * Real.exp betaHat * τ) *
        (τ + (n : ℝ) * Real.exp betaHat) ^ 3 * τ ^ 3) := by
  have hκ : 0 < poissonKappa n betaHat := poissonKappa_pos hn betaHat
  rw [(hasDerivAt_logRatioOneWay hκ hτ).deriv, poissonKappa_def]
  have he2 : Real.exp (2 * betaHat) = Real.exp betaHat ^ 2 := by
    rw [show 2 * betaHat = (2 : ℕ) * betaHat by norm_num, Real.exp_nat_mul]
  have he3 : Real.exp (3 * betaHat) = Real.exp betaHat ^ 3 := by
    rw [show 3 * betaHat = (3 : ℕ) * betaHat by norm_num, Real.exp_nat_mul]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp_pos : 0 < Real.exp betaHat := Real.exp_pos betaHat
  have hne_pos : 0 < (n : ℝ) * Real.exp betaHat := mul_pos hn_pos hexp_pos
  have hdiff_eq :
      τ ^ (-2 : ℤ) - (τ + (n : ℝ) * Real.exp betaHat) ^ (-2 : ℤ) =
        2 * (τ ^ (-2 : ℤ) / 2 - (τ + (n : ℝ) * Real.exp betaHat) ^ (-2 : ℤ) / 2) := by
    ring
  rw [he2, he3, hdiff_eq, diffOneWay_eq hτ hne_pos]
  have hτκ : 0 < τ + (n : ℝ) * Real.exp betaHat := by positivity
  have h1κτ : 0 < 1 + (n : ℝ) * Real.exp betaHat * τ := by positivity
  have h2τκ : 0 < 2 * τ + (n : ℝ) * Real.exp betaHat := by positivity
  field_simp
  ring

/-- Boundary limit `logRatioOneWay κ τ → +∞` as `τ → 0⁺` for `0 < κ`. -/
theorem tendsto_logRatioOneWay_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (logRatioOneWay κ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  let g₀ : ℝ → ℝ := fun t ↦
    1 / 2 * (Real.log κ + Real.log (2 * t + κ) - Real.log 2) -
      Real.log (t + κ) + Real.log (1 + κ * t)
  have hg₀_cont : ContinuousAt g₀ 0 := by
    have c1 : ContinuousAt (fun t : ℝ ↦ Real.log (2 * t + κ)) 0 :=
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ 2 * t + κ) 0).log (by linarith)
    have c2 : ContinuousAt (fun t : ℝ ↦ Real.log (t + κ)) 0 :=
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ t + κ) 0).log (by linarith)
    have c3 : ContinuousAt (fun t : ℝ ↦ Real.log (1 + κ * t)) 0 :=
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 + κ * t) 0).log (by norm_num)
    exact (((continuousAt_const.add c1).sub continuousAt_const).const_mul (1 / 2)
      |>.sub c2).add c3
  have hg₀_tend : Tendsto g₀ (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g₀ 0)) :=
    hg₀_cont.continuousWithinAt
  have heq : (fun t : ℝ ↦ g₀ t + (-Real.log t)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      logRatioOneWay κ := by
    refine eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
    rw [logRatioOneWay_eq_of_pos hκ ht]
    dsimp [g₀]
    ring
  refine Tendsto.congr' heq (Filter.tendsto_atTop.mpr fun B ↦ ?_)
  have h1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), g₀ 0 - 1 < g₀ t :=
    hg₀_tend.eventually (Ioi_mem_nhds (sub_one_lt (g₀ 0)))
  have h2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), Real.log t ≤ -(B - (g₀ 0 - 1)) :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-(B - (g₀ 0 - 1))))
  refine (h1.and h2).mono fun t ⟨ht1, ht2⟩ ↦ ?_
  linarith

/-- Boundary limit `logRatioOneWay κ τ → -∞` as `τ → +∞` for `0 < κ`. -/
theorem tendsto_logRatioOneWay_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (logRatioOneWay κ) atTop atBot := by
  let gInf : ℝ → ℝ := fun t ↦
    1 / 2 * (Real.log κ + Real.log (2 + κ * t⁻¹) - Real.log 2) -
      Real.log (1 + κ * t⁻¹) + Real.log (t⁻¹ + κ)
  let cInf : ℝ :=
    1 / 2 * (Real.log κ + Real.log (2 + κ * 0) - Real.log 2) -
      Real.log (1 + κ * 0) + Real.log (0 + κ)
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hgInf_tend : Tendsto gInf atTop (𝓝 cInf) := by
    have t1 : Tendsto (fun t : ℝ ↦ Real.log (2 + κ * t⁻¹)) atTop (𝓝 (Real.log (2 + κ * 0))) :=
      (tendsto_const_nhds.add (hinv.const_mul κ)).log (by norm_num)
    have t2 : Tendsto (fun t : ℝ ↦ Real.log (1 + κ * t⁻¹)) atTop (𝓝 (Real.log (1 + κ * 0))) :=
      (tendsto_const_nhds.add (hinv.const_mul κ)).log (by norm_num)
    have t3 : Tendsto (fun t : ℝ ↦ Real.log (t⁻¹ + κ)) atTop (𝓝 (Real.log (0 + κ))) :=
      (hinv.add tendsto_const_nhds).log (by linarith)
    exact (((tendsto_const_nhds.add t1).sub tendsto_const_nhds).const_mul (1 / 2)
      |>.sub t2).add t3
  have heq : (fun t : ℝ ↦ gInf t + (-(1 / 2) * Real.log t)) =ᶠ[atTop] logRatioOneWay κ := by
    refine eventuallyEq_of_mem (Ioi_mem_atTop 0) fun t (ht : 0 < t) ↦ ?_
    have h2tκ : 2 * t + κ = t * (2 + κ * t⁻¹) := by field_simp
    have htκ : t + κ = t * (1 + κ * t⁻¹) := by field_simp
    have h1κt : 1 + κ * t = t * (t⁻¹ + κ) := by field_simp
    have hpos1 : 0 < 2 + κ * t⁻¹ := by positivity
    have hpos2 : 0 < 1 + κ * t⁻¹ := by positivity
    have hpos3 : 0 < t⁻¹ + κ := by positivity
    rw [logRatioOneWay_eq_of_pos hκ ht, h2tκ, htκ, h1κt,
      Real.log_mul ht.ne' hpos1.ne', Real.log_mul ht.ne' hpos2.ne',
      Real.log_mul ht.ne' hpos3.ne']
    dsimp [gInf]
    ring
  refine Tendsto.congr' heq (Filter.tendsto_atBot.mpr fun B ↦ ?_)
  have h1 : ∀ᶠ t : ℝ in atTop, gInf t < cInf + 1 :=
    hgInf_tend.eventually (Iio_mem_nhds (lt_add_one cInf))
  have h2 : ∀ᶠ t : ℝ in atTop, -2 * (B - (cInf + 1)) ≤ Real.log t :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (-2 * (B - (cInf + 1))))
  refine (h1.and h2).mono fun t ⟨ht1, ht2⟩ ↦ ?_
  linarith

/-- Existence and uniqueness of the positive crossing threshold `τ₀ > 0` where
`logRatioOneWay κ τ₀ = 0` for any `κ > 0`. -/
theorem existsUnique_crossing_oneWay {κ : ℝ} (hκ : 0 < κ) :
    ∃! τ₀ : ℝ, 0 < τ₀ ∧ logRatioOneWay κ τ₀ = 0 := by
  have hanti : StrictAntiOn (logRatioOneWay κ) (Set.Ioi 0) :=
    strictAntiOn_logRatioOneWay hκ
  have hex_pos : ∃ a : ℝ, 0 < a ∧ 0 < logRatioOneWay κ a := by
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < logRatioOneWay κ t :=
      (tendsto_logRatioOneWay_zero hκ).eventually (eventually_gt_atTop 0)
    obtain ⟨a, ha_pos, ha_val⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨a, ha_val, ha_pos⟩
  obtain ⟨a, ha_pos, ha_val⟩ := hex_pos
  have hex_neg : ∃ b : ℝ, a < b ∧ logRatioOneWay κ b < 0 := by
    have hev : ∀ᶠ t : ℝ in atTop, logRatioOneWay κ t ≤ -1 :=
      Filter.tendsto_atBot.mp (tendsto_logRatioOneWay_atTop hκ) (-1)
    obtain ⟨b, hb_val, hb_gt⟩ := (hev.and (eventually_gt_atTop a)).exists
    exact ⟨b, hb_gt, by linarith⟩
  obtain ⟨b, hab, hb_val⟩ := hex_neg
  have hcont : ContinuousOn (logRatioOneWay κ) (Set.Icc a b) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    exact (hasDerivAt_logRatioOneWay hκ ht_pos).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (logRatioOneWay κ b) (logRatioOneWay κ a) :=
    ⟨hb_val.le, ha_val.le⟩
  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := intermediate_value_Icc' hab.le hcont h0_mem
  refine ⟨τ₀, ⟨lt_of_lt_of_le ha_pos hτ₀_mem.1, hτ₀_eq⟩, ?_⟩
  rintro τ₁ ⟨hτ₁_pos, hτ₁_eq⟩
  rcases lt_trichotomy τ₁ τ₀ with hlt | rfl | hgt
  · linarith [hanti hτ₁_pos (lt_of_lt_of_le ha_pos hτ₀_mem.1) hlt]
  · rfl
  · linarith [hanti (lt_of_lt_of_le ha_pos hτ₀_mem.1) hτ₁_pos hgt]

/-- Below the crossing point `τ₀` (`0 < τ < τ₀`), the approximate Jeffreys' prior dominates the
Natarajan--Kass prior: `π_{NK}(τ) < π_J(τ)`. -/
theorem piNKOneWay_lt_piJOneWay_of_lt {κ τ₀ τ : ℝ} (hκ : 0 < κ)
    (hcross : logRatioOneWay κ τ₀ = 0) (hτ : 0 < τ) (hlt : τ < τ₀) :
    piNKOneWay κ τ < piJOneWay κ τ := by
  have hτ₀ : 0 < τ₀ := hτ.trans hlt
  have hlog : 0 < logRatioOneWay κ τ := by
    linarith [strictAntiOn_logRatioOneWay hκ hτ hτ₀ hlt]
  rw [logRatioOneWay_def, sub_pos,
    Real.log_lt_log_iff (piNKOneWay_pos hκ hτ) (piJOneWay_pos hκ hτ)] at hlog
  exact hlog

/-- At the crossing point `τ = τ₀`, the two priors coincide: `π_J(τ) = π_{NK}(τ)`. -/
theorem piJOneWay_eq_piNKOneWay_of_eq {κ τ₀ τ : ℝ} (hκ : 0 < κ)
    (hcross : logRatioOneWay κ τ₀ = 0) (hτ : 0 < τ) (heq : τ = τ₀) :
    piJOneWay κ τ = piNKOneWay κ τ := by
  subst heq
  rw [logRatioOneWay_def, sub_eq_zero] at hcross
  exact Real.log_injOn_pos (piJOneWay_pos hκ hτ) (piNKOneWay_pos hκ hτ) hcross

/-- Above the crossing point `τ₀` (`τ₀ < τ`), the Natarajan--Kass prior dominates the approximate
Jeffreys' prior (`π_J(τ) < π_{NK}(τ)`), so `π_J` has a lighter upper tail. -/
theorem piJOneWay_lt_piNKOneWay_of_gt {κ τ₀ τ : ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ₀)
    (hcross : logRatioOneWay κ τ₀ = 0) (hgt : τ₀ < τ) :
    piJOneWay κ τ < piNKOneWay κ τ := by
  have hτ : 0 < τ := hτ₀.trans hgt
  have hlog : logRatioOneWay κ τ < 0 := by
    linarith [strictAntiOn_logRatioOneWay hκ hτ₀ hτ hgt]
  rw [logRatioOneWay_def, sub_neg,
    Real.log_lt_log_iff (piJOneWay_pos hκ hτ) (piNKOneWay_pos hκ hτ)] at hlog
  exact hlog

/-- If `0 < κ₁ < κ₂` and `τ₁, τ₂ > 0` are the respective crossing points where
`logRatioOneWay κ₁ τ₁ = 0` and `logRatioOneWay κ₂ τ₂ = 0`, then `τ₁ < τ₂`. -/
theorem crossing_lt_of_kappa_lt {κ₁ κ₂ τ₁ τ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ < κ₂)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (h1 : logRatioOneWay κ₁ τ₁ = 0) (h2 : logRatioOneWay κ₂ τ₂ = 0) :
    τ₁ < τ₂ := by
  have hκ₂ : 0 < κ₂ := hκ₁.trans hκ
  have hlog : logRatioOneWay κ₂ τ₂ < logRatioOneWay κ₂ τ₁ := by
    have hmono : logRatioOneWay κ₁ τ₁ < logRatioOneWay κ₂ τ₁ :=
      strictMonoOn_logRatioOneWay_kappa hτ₁ hκ₁ hκ₂ hκ
    linarith
  by_contra! hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · linarith [strictAntiOn_logRatioOneWay hκ₂ hτ₂ hτ₁ hlt]
  · exact lt_irrefl _ hlog

/-- For the one-way Poisson log-link GLMM (`0 < n`), the crossing point `τ₀(β̂)` strictly
increases with the fixed-effect MLE `β̂`: if `β₁ < β₂` and `τ₁, τ₂ > 0` solve
`logRatioOneWay (poissonKappa n βᵢ) τᵢ = 0`, then `τ₁ < τ₂`. -/
theorem poisson_crossing_lt_of_betaHat_lt {n : ℕ} (hn : 0 < n) {β₁ β₂ τ₁ τ₂ : ℝ}
    (hβ : β₁ < β₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (h1 : logRatioOneWay (poissonKappa n β₁) τ₁ = 0)
    (h2 : logRatioOneWay (poissonKappa n β₂) τ₂ = 0) :
    τ₁ < τ₂ := by
  have hκ₁ : 0 < poissonKappa n β₁ := poissonKappa_pos hn β₁
  have hκ : poissonKappa n β₁ < poissonKappa n β₂ := by
    rw [poissonKappa_def, poissonKappa_def]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hβ) (Nat.cast_pos.mpr hn)
  exact crossing_lt_of_kappa_lt hκ₁ hκ hτ₁ hτ₂ h1 h2

private lemma logRatioOneWay_pos_iff {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    0 < logRatioOneWay κ τ ↔
      2 * τ ^ 2 * (τ + κ) ^ 2 < κ * (2 * τ + κ) * (1 + κ * τ) ^ 2 := by
  have hτκ : 0 < τ + κ := add_pos hτ hκ
  have h1κτ : 0 < 1 + κ * τ := by positivity
  have hdiff : 0 < τ ^ (-2 : ℤ) / 2 - (τ + κ) ^ (-2 : ℤ) / 2 := diffOneWay_pos hκ hτ
  have hpJ : 0 < piJOneWay κ τ := piJOneWay_pos hκ hτ
  have hpNK : 0 < piNKOneWay κ τ := piNKOneWay_pos hκ hτ
  have hsqJ : (piJOneWay κ τ) ^ 2 = κ * (2 * τ + κ) / (2 * τ ^ 2 * (τ + κ) ^ 2) := by
    rw [piJOneWay_def, ← Real.rpow_natCast, ← Real.rpow_mul hdiff.le,
      show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, diffOneWay_eq hτ hκ]
  have hsqNK : (piNKOneWay κ τ) ^ 2 = 1 / (1 + κ * τ) ^ 2 := by
    rw [piNKOneWay_def, inv_pow, one_div]
  rw [logRatioOneWay_def, sub_pos, Real.log_lt_log_iff hpNK hpJ,
    ← sq_lt_sq₀ hpNK.le hpJ.le, hsqNK, hsqJ,
    div_lt_div_iff₀ (sq_pos_of_pos h1κτ) (by positivity), one_mul]

private lemma logRatioOneWay_neg_iff {κ τ : ℝ} (hκ : 0 < κ) (hτ : 0 < τ) :
    logRatioOneWay κ τ < 0 ↔
      κ * (2 * τ + κ) * (1 + κ * τ) ^ 2 < 2 * τ ^ 2 * (τ + κ) ^ 2 := by
  have hτκ : 0 < τ + κ := add_pos hτ hκ
  have h1κτ : 0 < 1 + κ * τ := by positivity
  have hdiff : 0 < τ ^ (-2 : ℤ) / 2 - (τ + κ) ^ (-2 : ℤ) / 2 := diffOneWay_pos hκ hτ
  have hpJ : 0 < piJOneWay κ τ := piJOneWay_pos hκ hτ
  have hpNK : 0 < piNKOneWay κ τ := piNKOneWay_pos hκ hτ
  have hsqJ : (piJOneWay κ τ) ^ 2 = κ * (2 * τ + κ) / (2 * τ ^ 2 * (τ + κ) ^ 2) := by
    rw [piJOneWay_def, ← Real.rpow_natCast, ← Real.rpow_mul hdiff.le,
      show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, diffOneWay_eq hτ hκ]
  have hsqNK : (piNKOneWay κ τ) ^ 2 = 1 / (1 + κ * τ) ^ 2 := by
    rw [piNKOneWay_def, inv_pow, one_div]
  rw [logRatioOneWay_def, sub_neg, Real.log_lt_log_iff hpJ hpNK,
    ← sq_lt_sq₀ hpJ.le hpNK.le, hsqJ, hsqNK,
    div_lt_div_iff₀ (by positivity) (sq_pos_of_pos h1κτ), one_mul]

/-- Numerical crossing bracket for the one-way binary logistic GLMM with `n = 30` and `β̂ = 0`:
the unique positive zero `τ₀` of `logRatioOneWay (binaryKappa 30 0)` satisfies `410 < τ₀ < 411`. -/
theorem binary_crossing_bracket_n30_zero {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀ ∧ logRatioOneWay (binaryKappa 30 0) τ₀ = 0) :
    410 < τ₀ ∧ τ₀ < 411 := by
  have hκ_eq : binaryKappa 30 0 = 15 / 2 := by
    rw [binaryKappa_def, Real.exp_zero]
    norm_num
  have hκ : 0 < binaryKappa 30 0 := by rw [hκ_eq]; norm_num
  have h410 : 0 < logRatioOneWay (binaryKappa 30 0) 410 := by
    rw [logRatioOneWay_pos_iff hκ (by norm_num), hκ_eq]
    norm_num
  have h411 : logRatioOneWay (binaryKappa 30 0) 411 < 0 := by
    rw [logRatioOneWay_neg_iff hκ (by norm_num), hκ_eq]
    norm_num
  have hanti : StrictAntiOn (logRatioOneWay (binaryKappa 30 0)) (Set.Ioi 0) :=
    strictAntiOn_logRatioOneWay hκ
  constructor
  · by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · linarith [hanti hτ₀.1 (by norm_num : (0 : ℝ) < 410) hlt, hτ₀.2]
    · linarith [hτ₀.2]
  · by_contra! hge
    rcases lt_or_eq_of_le hge with hgt | rfl
    · linarith [hanti (by norm_num : (0 : ℝ) < 411) hτ₀.1 hgt, hτ₀.2]
    · linarith [hτ₀.2]

/-- Numerical crossing bracket for the one-way Poisson log-link GLMM with `n = 30` and `β̂ = 0`:
the unique positive zero `τ₀` of `logRatioOneWay (poissonKappa 30 0)` satisfies
`26955 < τ₀ < 26956`. -/
theorem poisson_crossing_bracket_n30_zero {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀ ∧ logRatioOneWay (poissonKappa 30 0) τ₀ = 0) :
    26955 < τ₀ ∧ τ₀ < 26956 := by
  have hκ_eq : poissonKappa 30 0 = 30 := by
    rw [poissonKappa_def, Real.exp_zero]
    norm_num
  have hκ : 0 < poissonKappa 30 0 := by rw [hκ_eq]; norm_num
  have hlo : 0 < logRatioOneWay (poissonKappa 30 0) 26955 := by
    rw [logRatioOneWay_pos_iff hκ (by norm_num), hκ_eq]
    norm_num
  have hhi : logRatioOneWay (poissonKappa 30 0) 26956 < 0 := by
    rw [logRatioOneWay_neg_iff hκ (by norm_num), hκ_eq]
    norm_num
  have hanti : StrictAntiOn (logRatioOneWay (poissonKappa 30 0)) (Set.Ioi 0) :=
    strictAntiOn_logRatioOneWay hκ
  constructor
  · by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · linarith [hanti hτ₀.1 (by norm_num : (0 : ℝ) < 26955) hlt, hτ₀.2]
    · linarith [hτ₀.2]
  · by_contra! hge
    rcases lt_or_eq_of_le hge with hgt | rfl
    · linarith [hanti (by norm_num : (0 : ℝ) < 26956) hτ₀.1 hgt, hτ₀.2]
    · linarith [hτ₀.2]

end OneWayComparison

end Papers.arxiv_2302_00665
