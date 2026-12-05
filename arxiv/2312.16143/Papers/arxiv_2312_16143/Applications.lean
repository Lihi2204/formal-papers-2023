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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2312_16143.Defs
public import Papers.arxiv_2312_16143.Schedules
public import Papers.arxiv_2312_16143.ImplicitBiasOps
public import Papers.arxiv_2312_16143.ImplicitBias
public import Papers.arxiv_2312_16143.SpectralBias

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hessian Regularization, Residual-Gradient Identities, and Edge of Stability

This module formalizes Sections 5 and 7 of Pierfrancesco Beneventano,
*"On the Trajectories of SGD Without Replacement"* (`arXiv:2312.16143v1`):

- **Bartlett's identity (`theo:reg_Hessian`)**: `expectedFisherOp_eq_expectedHessianOp` proves the
  exact model-distribution Fisher = Hessian identity on any real Hilbert space `E`, while
  `theo_reg_Hessian_logistic_counterexample` and `theo_reg_Hessian_localMin_counterexample` refute
  the paper's empirical-training-data equality and coincidence of local minima even when every
  training label is strictly correctly classified (`p(1|θ) > 1/2`),
- **Residual-gradient factorization (§5.4 / `eq:hessian`)**: `gradient_comp_scalar`,
  `norm_sq_gradient_comp_scalar`, and `hessian_comp_scalar` on any real Hilbert space `E`,
- **Edge of Stability (`prop:breaking_eos`)**: `prop_breaking_eos_counterexample` refutes the
  `1/η` threshold on a 2D `n = 40` quadratic satisfying all hypotheses of `theo:SGD_bias_eta` and
  `prop:breaking_eos`, `prop_breaking_eos_abs_ln_counterexample` refutes monotonicity of `α_EoS` in
  `η / b`, and `prop_breaking_eos_repaired` proves exponential blowup `(η λ - 1)^k → ∞` when
  `λ > 2 / η`.

All declarations live strictly in `namespace Papers.arxiv_2312_16143`.
-/

@[expose] public section

noncomputable section

open Finset Function Filter
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2312_16143

open TauCeti (hessianOperator fderiv_gradient)

/-! ### Bartlett's identity and `theo:reg_Hessian` counterexamples -/

section Bartlett

variable {m : ℕ} {E : Type*}

/-- Negative log-likelihood loss `-log p(y | θ)` for a parameterized probability model `p`. -/
def nllLoss (p : Fin m → E → ℝ) (y : Fin m) (θ : E) : ℝ :=
  -Real.log (p y θ)

/-- Defining formula for `nllLoss`. -/
theorem nllLoss_def (p : Fin m → E → ℝ) (y : Fin m) (θ : E) :
    nllLoss p y θ = -Real.log (p y θ) := rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Model-expectation Fisher information operator
`∑_y p(y | θ) • (∇ nllLoss y θ)(∇ nllLoss y θ)ᵀ` on a real Hilbert space `E`. -/
def expectedFisherOp (p : Fin m → E → ℝ) (θ : E) : E →L[ℝ] E :=
  ∑ y : Fin m,
    p y θ • (innerSL ℝ (gradient (nllLoss p y) θ)).smulRight (gradient (nllLoss p y) θ)

/-- Defining formula for `expectedFisherOp`. -/
theorem expectedFisherOp_def (p : Fin m → E → ℝ) (θ : E) :
    expectedFisherOp p θ =
      ∑ y : Fin m,
        p y θ • (innerSL ℝ (gradient (nllLoss p y) θ)).smulRight (gradient (nllLoss p y) θ) :=
  rfl

/-- Model-expectation Hessian operator `∑_y p(y | θ) • ∇² nllLoss y θ` on `E`. -/
def expectedHessianOp (p : Fin m → E → ℝ) (θ : E) : E →L[ℝ] E :=
  ∑ y : Fin m, p y θ • hessianOperator (nllLoss p y) θ

/-- Defining formula for `expectedHessianOp`. -/
theorem expectedHessianOp_def (p : Fin m → E → ℝ) (θ : E) :
    expectedHessianOp p θ = ∑ y : Fin m, p y θ • hessianOperator (nllLoss p y) θ := rfl

/-- Bartlett's second identity (repaired `theo:reg_Hessian`): under the **model** distribution
`y ~ p(· | θ)` on a real Hilbert space `E`, the expected Fisher operator equals the expected
Hessian of the negative log-likelihood. -/
theorem expectedFisherOp_eq_expectedHessianOp (p : Fin m → E → ℝ) (θ : E)
    (hp_sum : ∀ x, ∑ y : Fin m, p y x = 1)
    (hp_pos : ∀ y, 0 < p y θ)
    (hp_diff : ∀ y, ContDiffAt ℝ 2 (p y) θ) :
    expectedFisherOp p θ = expectedHessianOp p θ := by
  have hnhds : ∀ y : Fin m, ∀ᶠ x in 𝓝 θ, 0 < p y x ∧ ContDiffAt ℝ 2 (p y) x := fun y =>
    (continuousAt_const.eventually_lt (hp_diff y).continuousAt (hp_pos y)).and
      ((hp_diff y).eventually (by simp))
  have hgrad_pt : ∀ (y : Fin m) (x : E), 0 < p y x → ContDiffAt ℝ 2 (p y) x →
      gradient (nllLoss p y) x = -(p y x)⁻¹ • gradient (p y) x := fun y x hpx hdpx => by
    have hdf : HasFDerivAt (p y) (fderiv ℝ (p y) x) x :=
      (hdpx.differentiableAt (by norm_num)).hasFDerivAt
    have hlog : HasFDerivAt (fun z => Real.log (p y z)) ((p y x)⁻¹ • fderiv ℝ (p y) x) x := by
      convert (Real.hasStrictDerivAt_log hpx.ne').hasDerivAt.comp_hasFDerivAt x hdf using 1
      ext v
      simp
    have hnll : HasGradientAt (nllLoss p y) (-(p y x)⁻¹ • gradient (p y) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, show nllLoss p y = fun z => -Real.log (p y z) from rfl]
      convert hlog.neg using 1
      rw [map_smul, toDual_gradient, neg_smul]
    exact hnll.gradient
  have hterm : ∀ y : Fin m,
      p y θ • hessianOperator (nllLoss p y) θ =
        -hessianOperator (p y) θ +
          p y θ • (innerSL ℝ (gradient (nllLoss p y) θ)).smulRight (gradient (nllLoss p y) θ) := by
    intro y
    have hgrad_nhds : gradient (nllLoss p y) =ᶠ[𝓝 θ] fun x => -(p y x)⁻¹ • gradient (p y) x :=
      (hnhds y).mono fun x ⟨hx1, hx2⟩ => hgrad_pt y x hx1 hx2
    have hdf_inv : HasFDerivAt (fun x => -(p y x)⁻¹)
        (((p y θ) ^ 2)⁻¹ • fderiv ℝ (p y) θ) θ := by
      have hdf : HasFDerivAt (p y) (fderiv ℝ (p y) θ) θ :=
        ((hp_diff y).differentiableAt (by norm_num)).hasFDerivAt
      have hinv := ((hasDerivAt_inv (hp_pos y).ne').comp_hasFDerivAt θ hdf).neg
      rw [neg_smul, neg_neg] at hinv
      exact hinv
    have hdgrad : HasFDerivAt (gradient (p y)) (hessianOperator (p y) θ) θ :=
      (hp_diff y).hasFDerivAt_gradient
    have hprod : HasFDerivAt (fun x => -(p y x)⁻¹ • gradient (p y) x)
        ((-(p y θ)⁻¹) • hessianOperator (p y) θ +
          ((((p y θ) ^ 2)⁻¹ • fderiv ℝ (p y) θ)).smulRight (gradient (p y) θ)) θ := by
      simpa using hdf_inv.fun_smul hdgrad
    have hhess : hessianOperator (nllLoss p y) θ =
        (-(p y θ)⁻¹) • hessianOperator (p y) θ +
          ((((p y θ) ^ 2)⁻¹ • fderiv ℝ (p y) θ)).smulRight (gradient (p y) θ) := by
      rw [← fderiv_gradient, hgrad_nhds.fderiv_eq, hprod.fderiv]
    rw [hhess, smul_add, smul_smul, mul_neg, mul_inv_cancel₀ (hp_pos y).ne', neg_one_smul]
    congr 1
    ext v
    have hg0 : gradient (nllLoss p y) θ = -(p y θ)⁻¹ • gradient (p y) θ :=
      hgrad_pt y θ (hp_pos y) (hp_diff y)
    have hfdv : fderiv ℝ (p y) θ v = ⟪gradient (p y) θ, v⟫ := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hg0, hfdv,
      inner_neg_left, real_inner_smul_left, smul_neg, neg_smul, smul_eq_mul, smul_smul]
    rw [← neg_smul]
    congr 1
    field_simp [(hp_pos y).ne']
  have hsum_hess : ∑ y : Fin m, hessianOperator (p y) θ = 0 := by
    have hsum_grad_ev : (fun x => ∑ y : Fin m, gradient (p y) x) =ᶠ[𝓝 θ] fun _ => (0 : E) := by
      have hall : ∀ᶠ x in 𝓝 θ, ∀ y : Fin m, DifferentiableAt ℝ (p y) x :=
        Filter.eventually_all.mpr fun y =>
          ((hp_diff y).eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
      refine hall.mono fun x hx => ?_
      have hhas :
          HasGradientAt (fun z => ∑ y : Fin m, p y z) (∑ y : Fin m, gradient (p y) x) x := by
        rw [hasGradientAt_iff_hasFDerivAt, map_sum]
        convert HasFDerivAt.fun_sum fun y _ => (hx y).hasFDerivAt using 1
        ext v; simp [toDual_gradient]
      have hconst : (fun z => ∑ y : Fin m, p y z) = fun _ => (1 : ℝ) := funext hp_sum
      dsimp only
      rw [← hhas.gradient, hconst]
      exact (hasGradientAt_const x (1 : ℝ)).gradient
    have hsum_fderiv : HasFDerivAt (fun x => ∑ y : Fin m, gradient (p y) x)
        (∑ y : Fin m, hessianOperator (p y) θ) θ :=
      HasFDerivAt.fun_sum fun y _ => (hp_diff y).hasFDerivAt_gradient
    have h0 : fderiv ℝ (fun x => ∑ y : Fin m, gradient (p y) x) θ = 0 := by
      rw [hsum_grad_ev.fderiv_eq]
      exact (hasFDerivAt_const (0 : E) θ).fderiv
    rw [← hsum_fderiv.fderiv, h0]
  rw [expectedHessianOp_def, Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, hsum_hess, neg_zero, zero_add, expectedFisherOp_def]

/-- Counterexample 1 to `theo:reg_Hessian`: for 1D binary logistic regression at `x = 1, y = 1,
θ = 1`, the training label is strictly correctly classified (`p(1) > 1/2`), yet the empirical
Fisher `(L'(1))^2 = (1 + e)⁻²` differs from the empirical Hessian `L''(1) = e (1 + e)⁻²`. -/
theorem theo_reg_Hessian_logistic_counterexample :
    let p : ℝ → ℝ := fun θ => (1 + Real.exp (-θ))⁻¹
    let L : ℝ → ℝ := fun θ => -Real.log (p θ)
    1 / 2 < p 1 ∧
      (gradient L 1) ^ 2 = (1 + Real.exp 1)⁻¹ ^ 2 ∧
      hessianOperator L 1 1 = Real.exp 1 * (1 + Real.exp 1)⁻¹ ^ 2 ∧
      (gradient L 1) ^ 2 ≠ hessianOperator L 1 1 := by
  intro p L
  have hexp_lt1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp1 : 1 / 2 < p 1 := by
    dsimp only [p]
    rw [one_div, inv_lt_inv₀ (by positivity) (by positivity)]
    linarith
  have hL_eq : L = fun θ => Real.log (1 + Real.exp (-θ)) := funext fun θ => by
    dsimp only [L, p]
    rw [Real.log_inv, neg_neg]
  have hderiv_L : ∀ θ : ℝ, HasDerivAt L (-(1 + Real.exp θ)⁻¹) θ := fun θ => by
    rw [hL_eq]
    have h1 : HasDerivAt (fun x => 1 + Real.exp (-x)) (-Real.exp (-θ)) θ := by
      convert (hasDerivAt_const θ (1 : ℝ)).fun_add (hasDerivAt_neg θ).exp using 1
      ring
    have hpos : 0 < 1 + Real.exp (-θ) := by positivity
    have h2 := h1.log hpos.ne'
    convert h2 using 1
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos θ).ne']
    ring
  have hg1 : gradient L 1 = -(1 + Real.exp 1)⁻¹ := by
    rw [gradient_eq_deriv', (hderiv_L 1).deriv]
  have hhess1 : hessianOperator L 1 1 = Real.exp 1 * (1 + Real.exp 1)⁻¹ ^ 2 := by
    have hgf : gradient L = fun θ => -(1 + Real.exp θ)⁻¹ := funext fun θ => by
      rw [gradient_eq_deriv', (hderiv_L θ).deriv]
    have hd2 : HasDerivAt (fun θ => -(1 + Real.exp θ)⁻¹)
        (Real.exp 1 * (1 + Real.exp 1)⁻¹ ^ 2) 1 := by
      have h1 : HasDerivAt (fun θ => 1 + Real.exp θ) (Real.exp 1) 1 := by
        convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_add (Real.hasDerivAt_exp 1) using 1
        ring
      have hpos : 1 + Real.exp 1 ≠ 0 := by positivity
      have h2 := (h1.inv hpos).neg
      convert h2 using 1
      field_simp
    rw [← fderiv_gradient, hgf, hd2.hasFDerivAt.fderiv]
    simp [smul_eq_mul]
  refine ⟨hp1, ?_, hhess1, ?_⟩
  · rw [hg1]; ring
  · rw [hg1]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpos : 0 < (1 + Real.exp 1)⁻¹ ^ 2 := by positivity
    nlinarith

/-- Counterexample 2 to `theo:reg_Hessian`: for the smooth binary model `p(1|θ) = exp(-g(θ))`
with `g(θ) = 1/4 + (1/8) θ² / (1 + θ²)`, every point `θ ∈ ℝ` satisfies `p(1|θ) > 1/2` (strictly
correct classification), yet `θ = 0` is a strict global minimum of empirical Fisher
`F(θ) = (g'(θ))²` and simultaneously a strict global maximum of empirical Hessian
`H(θ) = g''(θ)`. -/
theorem theo_reg_Hessian_localMin_counterexample :
    let g : ℝ → ℝ := fun θ => 1 / 4 + (1 / 8 : ℝ) * θ ^ 2 / (1 + θ ^ 2)
    let p : Fin 2 → ℝ → ℝ := fun y θ => if y = 1 then Real.exp (-g θ) else 1 - Real.exp (-g θ)
    let L : ℝ → ℝ := nllLoss p 1
    (∀ θ, ∑ y : Fin 2, p y θ = 1 ∧ 0 < p 0 θ ∧ 1 / 2 < p 1 θ) ∧
      (∀ θ, L θ = g θ) ∧
      ((gradient L 0) ^ 2 = 0 ∧ ∀ θ ≠ 0, (gradient L 0) ^ 2 < (gradient L θ) ^ 2) ∧
      (hessianOperator L 0 1 = 1 / 4 ∧ ∀ θ ≠ 0, hessianOperator L θ 1 < hessianOperator L 0 1) := by
  intro g p L
  have hg_lt : ∀ θ : ℝ, g θ < 1 / 2 := fun θ => by
    dsimp only [g]
    have h1 : θ ^ 2 < 1 + θ ^ 2 := by linarith
    have h2 : θ ^ 2 / (1 + θ ^ 2) < 1 := (div_lt_one (by positivity)).mpr h1
    have h3 : (1 / 8 : ℝ) * θ ^ 2 / (1 + θ ^ 2) = (1 / 8 : ℝ) * (θ ^ 2 / (1 + θ ^ 2)) := by ring
    linarith
  have hg_pos : ∀ θ : ℝ, 0 < g θ := fun θ => by
    dsimp only [g]
    have : 0 ≤ (1 / 8 : ℝ) * θ ^ 2 / (1 + θ ^ 2) := by positivity
    linarith
  have hexp_half : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have hlt4 : Real.exp (1 : ℝ) < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith
    rw [show -(1 / 2 : ℝ) = -(1 / 2) by rfl, Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt hpos hlt2 |>.trans_eq (by norm_num)
  have hp_props : ∀ θ, ∑ y : Fin 2, p y θ = 1 ∧ 0 < p 0 θ ∧ 1 / 2 < p 1 θ := fun θ => by
    have h1 : 1 / 2 < p 1 θ := by
      dsimp only [p]
      simp only [Fin.isValue, ↓reduceIte]
      exact hexp_half.trans (Real.exp_lt_exp.mpr (neg_lt_neg (hg_lt θ)))
    have hlt1 : Real.exp (-g θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hg_pos θ))
    have h0 : 0 < p 0 θ := by
      dsimp only [p]
      simp only [Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
      linarith
    refine ⟨?_, h0, h1⟩
    rw [Fin.sum_univ_two]
    dsimp only [p]
    simp only [Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
    ring
  have hL_eq : ∀ θ, L θ = g θ := fun θ => by
    simp [L, nllLoss_def, p, Real.log_exp]
  have hderiv_g : ∀ θ : ℝ, HasDerivAt g ((1 / 4 : ℝ) * θ / (1 + θ ^ 2) ^ 2) θ := fun θ => by
    have hg' : g = fun x => 3 / 8 - (1 / 8 : ℝ) * (1 + x ^ 2)⁻¹ := funext fun x => by
      dsimp only [g]
      have hx : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [hg']
    have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * θ) θ := by
      convert (hasDerivAt_const θ (1 : ℝ)).fun_add (hasDerivAt_pow 2 θ) using 1
      ring
    have hpos : 1 + θ ^ 2 ≠ 0 := by positivity
    have hinv := (hden.inv hpos).const_mul (1 / 8 : ℝ)
    have hsub := (hasDerivAt_const θ (3 / 8 : ℝ)).fun_sub hinv
    convert hsub using 1
    field_simp
    ring
  have hgrad_eq : ∀ θ : ℝ, gradient L θ = (1 / 4 : ℝ) * θ / (1 + θ ^ 2) ^ 2 := fun θ => by
    rw [show L = g from funext hL_eq, gradient_eq_deriv', (hderiv_g θ).deriv]
  have hderiv2_g : ∀ θ : ℝ,
      HasDerivAt (fun x => (1 / 4 : ℝ) * x / (1 + x ^ 2) ^ 2)
        ((1 / 4 : ℝ) * (1 - 3 * θ ^ 2) / (1 + θ ^ 2) ^ 3) θ := fun θ => by
    have hnum : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * x) (1 / 4 : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (1 / 4 : ℝ)
    have hden : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2)
        (2 * (1 + θ ^ 2) * (2 * θ)) θ := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * θ) θ := by
        convert (hasDerivAt_const θ (1 : ℝ)).fun_add (hasDerivAt_pow 2 θ) using 1
        ring
      convert h1.pow 2 using 1
      ring
    have hpos : (1 + θ ^ 2) ^ 2 ≠ 0 := by positivity
    have hq := hnum.fun_div hden hpos
    convert hq using 1
    have h1p : 1 + θ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hhess_eq : ∀ θ : ℝ,
      hessianOperator L θ 1 = (1 / 4 : ℝ) * (1 - 3 * θ ^ 2) / (1 + θ ^ 2) ^ 3 := fun θ => by
    rw [← fderiv_gradient, show gradient L = fun x => (1 / 4 : ℝ) * x / (1 + x ^ 2) ^ 2 from
      funext hgrad_eq, (hderiv2_g θ).hasFDerivAt.fderiv]
    simp [smul_eq_mul]
  refine ⟨hp_props, hL_eq, ⟨?_, fun θ hθ => ?_⟩, ⟨?_, fun θ hθ => ?_⟩⟩
  · simp [hgrad_eq 0]
  · rw [hgrad_eq 0, hgrad_eq θ]
    simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hsq : 0 < θ ^ 2 := sq_pos_iff.mpr hθ
    positivity
  · simp [hhess_eq 0]
  · rw [hhess_eq 0, hhess_eq θ]
    have hsub : (1 / 4 : ℝ) * (1 - 3 * 0 ^ 2) / (1 + 0 ^ 2) ^ 3 -
        (1 / 4 : ℝ) * (1 - 3 * θ ^ 2) / (1 + θ ^ 2) ^ 3 =
        (1 / 4 : ℝ) * (6 * θ ^ 2 + 3 * θ ^ 4 + θ ^ 6) / (1 + θ ^ 2) ^ 3 := by
      have hpos : (1 + θ ^ 2) ^ 3 ≠ 0 := by positivity
      field_simp
      ring
    have hsq : 0 < θ ^ 2 := sq_pos_iff.mpr hθ
    have hpos_diff : 0 < (1 / 4 : ℝ) * (6 * θ ^ 2 + 3 * θ ^ 4 + θ ^ 6) / (1 + θ ^ 2) ^ 3 := by
      positivity
    linarith

end Bartlett

/-! ### Residual-gradient factorization (§5.4 / `eq:hessian`) -/

section ResidualGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient chain rule for scalar-output loss `L = ℓ ∘ f`:
`∇(ℓ ∘ f)(θ) = ℓ'(f(θ)) • ∇f(θ)`. -/
theorem gradient_comp_scalar {f : E → ℝ} {ℓ : ℝ → ℝ} {θ : E}
    (hf : DifferentiableAt ℝ f θ) (hℓ : DifferentiableAt ℝ ℓ (f θ)) :
    gradient (fun x => ℓ (f x)) θ = deriv ℓ (f θ) • gradient f θ := by
  have hcomp : HasGradientAt (fun x => ℓ (f x)) (deriv ℓ (f θ) • gradient f θ) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
    exact hℓ.hasDerivAt.comp_hasFDerivAt θ hf.hasFDerivAt
  exact hcomp.gradient

/-- Squared gradient norm factorization for scalar-output loss `L = ℓ ∘ f`:
`‖∇(ℓ ∘ f)(θ)‖² = (ℓ'(f(θ)))² * ‖∇f(θ)‖²`. -/
theorem norm_sq_gradient_comp_scalar {f : E → ℝ} {ℓ : ℝ → ℝ} {θ : E}
    (hf : DifferentiableAt ℝ f θ) (hℓ : DifferentiableAt ℝ ℓ (f θ)) :
    ‖gradient (fun x => ℓ (f x)) θ‖ ^ 2 = (deriv ℓ (f θ)) ^ 2 * ‖gradient f θ‖ ^ 2 := by
  rw [gradient_comp_scalar hf hℓ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Exact Hessian factorization (`eq:hessian`) for scalar-output loss `L = ℓ ∘ f` on any real
Hilbert space `E`: `∇²(ℓ ∘ f)(θ) v = (ℓ''(f(θ)) ⟪∇f(θ), v⟫) • ∇f(θ) + ℓ'(f(θ)) • ∇²f(θ) v`. -/
theorem hessian_comp_scalar {f : E → ℝ} {ℓ : ℝ → ℝ} {θ : E}
    (hf : ContDiffAt ℝ 2 f θ) (hℓ : ContDiffAt ℝ 2 ℓ (f θ)) (v : E) :
    hessianOperator (fun x => ℓ (f x)) θ v =
      (deriv (deriv ℓ) (f θ) * ⟪gradient f θ, v⟫) • gradient f θ +
        deriv ℓ (f θ) • hessianOperator f θ v := by
  have hf_nhds : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hℓ_nhds : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ ℓ (f x) := by
    have hcont : ContinuousAt f θ := (hf.differentiableAt (by norm_num)).continuousAt
    exact hcont.eventually ((hℓ.eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by norm_num))
  have hgrad_nhds : gradient (fun x => ℓ (f x)) =ᶠ[𝓝 θ] fun x => deriv ℓ (f x) • gradient f x :=
    (hf_nhds.and hℓ_nhds).mono fun x ⟨hfx, hℓx⟩ => gradient_comp_scalar hfx hℓx
  have hdf : HasFDerivAt f (fderiv ℝ f θ) θ :=
    (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hd_deriv_ℓ : HasDerivAt (deriv ℓ) (deriv (deriv ℓ) (f θ)) (f θ) := by
    have hcomp : deriv ℓ = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ ℓ :=
      funext fun _ => rfl
    have hd1 : DifferentiableAt ℝ (deriv ℓ) (f θ) := by
      rw [hcomp]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (f θ)
        (((hℓ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)))
    exact hd1.hasDerivAt
  have hd_ℓf : HasFDerivAt (fun x => deriv ℓ (f x))
      (deriv (deriv ℓ) (f θ) • fderiv ℝ f θ) θ :=
    hd_deriv_ℓ.comp_hasFDerivAt θ hdf
  have hd_grad : HasFDerivAt (gradient f) (hessianOperator f θ) θ := hf.hasFDerivAt_gradient
  have hprod : HasFDerivAt (fun x => deriv ℓ (f x) • gradient f x)
      (deriv ℓ (f θ) • hessianOperator f θ +
        (deriv (deriv ℓ) (f θ) • fderiv ℝ f θ).smulRight (gradient f θ)) θ := by
    simpa using hd_ℓf.fun_smul hd_grad
  rw [← fderiv_gradient, hgrad_nhds.fderiv_eq, hprod.fderiv]
  have hfdv : fderiv ℝ f θ v = ⟪gradient f θ, v⟫ := by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hfdv, smul_eq_mul]
  abel

end ResidualGradient

/-! ### Edge of Stability (`prop:breaking_eos`) -/

section EdgeOfStability

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def p20 : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
private noncomputable def p21 : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

private noncomputable def eosHop (s : ℝ) : E2 →L[ℝ] E2 :=
  p20.smulRight !₂[(3 / 2 : ℝ), s] + p21.smulRight !₂[s, (5 / 4 : ℝ)]

private noncomputable def eosLoss (s : ℕ → ℝ) (z : ℕ) (θ : E2) : ℝ :=
  (3 / 4 : ℝ) * (p20 θ) ^ 2 + (5 / 8 : ℝ) * (p21 θ) ^ 2 + s z * p20 θ * p21 θ +
    2 * p20 θ + 5 * s z * p21 θ

private theorem eosLoss_contDiff (s : ℕ → ℝ) (z : ℕ) : ContDiff ℝ 3 (eosLoss s z) := by
  unfold eosLoss
  have hp0 : ContDiff ℝ 3 p20 := p20.contDiff
  have hp1 : ContDiff ℝ 3 p21 := p21.contDiff
  exact (((((contDiff_const.mul (hp0.pow 2)).add (contDiff_const.mul (hp1.pow 2))).add
    ((contDiff_const.mul hp0).mul hp1)).add (contDiff_const.mul hp0)).add
    (contDiff_const.mul hp1))

private theorem eosLoss_gradient (s : ℕ → ℝ) (z : ℕ) (θ : E2) :
    gradient (eosLoss s z) θ = eosHop (s z) θ + !₂[2, 5 * s z] := by
  have hd0 := p20.hasFDerivAt (x := θ)
  have hd1 := p21.hasFDerivAt (x := θ)
  have hf : HasFDerivAt (eosLoss s z)
      (((3 / 2 : ℝ) * p20 θ + s z * p21 θ + 2) • p20 +
        ((5 / 4 : ℝ) * p21 θ + s z * p20 θ + 5 * s z) • p21) θ := by
    have h0sq :
        HasFDerivAt (fun y => (3 / 4 : ℝ) * p20 y ^ 2) (((3 / 2 : ℝ) * p20 θ) • p20) θ := by
      have h := (hd0.fun_mul hd0).const_mul (3 / 4 : ℝ)
      convert h using 1
      · ext y; ring
      · ext v; simp only [smul_apply, add_apply, smul_eq_mul]; ring
    have h1sq :
        HasFDerivAt (fun y => (5 / 8 : ℝ) * p21 y ^ 2) (((5 / 4 : ℝ) * p21 θ) • p21) θ := by
      have h := (hd1.fun_mul hd1).const_mul (5 / 8 : ℝ)
      convert h using 1
      · ext y; ring
      · ext v; simp only [smul_apply, add_apply, smul_eq_mul]; ring
    have h01 := (hd0.const_mul (s z)).fun_mul hd1
    have hlin0 := hd0.const_mul 2
    have hlin1 := hd1.const_mul (5 * s z)
    unfold eosLoss
    have hf_raw := (((h0sq.fun_add h1sq).fun_add h01).fun_add hlin0).fun_add hlin1
    convert hf_raw using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hgr : HasGradientAt (eosLoss s z) (eosHop (s z) θ + !₂[2, 5 * s z]) θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hf using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      PiLp.add_apply, eosHop, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, p20, p21, PiLp.proj_apply, RCLike.inner_apply,
      conj_trivial, smul_eq_mul]
    norm_num [Fin.isValue]
    ring
  exact hgr.gradient

private theorem eosLoss_hessian (s : ℕ → ℝ) (z : ℕ) (θ : E2) :
    hessianOperator (eosLoss s z) θ = eosHop (s z) := by
  rw [← fderiv_gradient,
    show gradient (eosLoss s z) = fun x => eosHop (s z) x + !₂[2, 5 * s z] from
      funext (eosLoss_gradient s z),
    ((eosHop (s z)).hasFDerivAt (x := θ) |>.add_const (!₂[2, 5 * s z] : E2)).fderiv]

private theorem eosLoss_iteratedFDeriv_two_eq_zero (s : ℕ → ℝ) (z : ℕ) (x : E2) :
    iteratedFDeriv ℝ 2 (gradient (eosLoss s z)) x = 0 := by
  ext m
  have hf : fderiv ℝ (gradient (eosLoss s z)) = fun _ => eosHop (s z) :=
    funext fun y => (fderiv_gradient (eosLoss s z) y).trans (eosLoss_hessian s z y)
  rw [iteratedFDeriv_two_apply, hf, (hasFDerivAt_const (eosHop (s z)) x).fderiv]
  simp

private theorem norm_p20_le_one : ‖p20‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    have h0 : |v 0| ≤ ‖v‖ := by
      simpa using (PiLp.norm_apply_le (p := 2) v 0 : ‖v 0‖ ≤ ‖v‖)
    simpa [p20, PiLp.proj_apply, Real.norm_eq_abs] using h0

private theorem norm_p21_le_one : ‖p21‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    have h1 : |v 1| ≤ ‖v‖ := by
      simpa using (PiLp.norm_apply_le (p := 2) v 1 : ‖v 1‖ ≤ ‖v‖)
    simpa [p21, PiLp.proj_apply, Real.norm_eq_abs] using h1

private theorem norm_vec2_le (a b : ℝ) : ‖(!₂[a, b] : E2)‖ ≤ |a| + |b| := by
  rw [EuclideanSpace.norm_eq]
  have hsq : √(a ^ 2 + b ^ 2) ≤ |a| + |b| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← sq_abs a, ← sq_abs b]
    nlinarith [abs_nonneg a, abs_nonneg b]
  simpa [Fin.sum_univ_two, Real.norm_eq_abs] using hsq

/-- Counterexample to `prop:breaking_eos`: on `EuclideanSpace ℝ (Fin 2)` with `n = 40`,
`k = 2`, `b = 2`, `η = 1`, all hypotheses of `theo:SGD_bias_eta` (`M₃ = 0, ρ = 5`) and
`prop:breaking_eos` hold (`lam₁ = 3/2 > 1/η`, `lam₂ = 5/4 > 1/η`, `u = 10 > 0`, `lam₁ ≥ η⁻¹ + α_EoS`
with `(1/c)|ln(c² lam₁ lam₂ ‖∇L‖ / u)| > (1/c)|ln(c² ‖∇L‖ / (η² u))|`), yet both the bias vector
`‖biasMainSum‖ = 5/39 < 1` and the actual trajectory deviation `‖E[θ_k^{SGD}] - θ_k^{GD}‖ < 1 =
‖θ_k^{GD} - θ‖` are strictly smaller than `k` steps of GD. -/
theorem prop_breaking_eos_counterexample :
    let D : Finset ℕ := Finset.range 40
    let s : ℕ → ℝ := fun z => if z < 20 then 1 else -1
    let L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun z θ =>
      (3 / 4 : ℝ) * (θ 0) ^ 2 + (5 / 8 : ℝ) * (θ 1) ^ 2 + s z * θ 0 * θ 1 +
        2 * θ 0 + 5 * s z * θ 1
    let η : ℝ := 1
    let k : ℕ := 2
    let b_sz : ℕ := 2
    let c : ℝ := η * k
    let θ : EuclideanSpace ℝ (Fin 2) := 0
    let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let lam₁ : ℝ := 3 / 2
    let lam₂ : ℝ := 5 / 4
    let u : ℝ := ⟪gradient (fun x => empAvg D fun z =>
      ⟪e1, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2) θ, e0⟫
    let α_EoS : ℝ := (1 / c) * |Real.log (c ^ 2 * lam₁ * lam₂ * ‖gradient (batchLoss L D) θ‖ / u)|
    (1 ≤ b_sz ∧ k < D.card ∧ k * b_sz ≤ D.card) ∧
      (hessianOperator (batchLoss L D) θ e0 = lam₁ • e0 ∧
        hessianOperator (batchLoss L D) θ e1 = lam₂ • e1) ∧
      (η⁻¹ < lam₁ ∧ η⁻¹ < lam₂ ∧ u = 10 ∧ 0 < u ∧
        (1 / c) * |Real.log (c ^ 2 * ‖gradient (batchLoss L D) θ‖ / (η ^ 2 * u))| < α_EoS ∧
        η⁻¹ + α_EoS ≤ lam₁) ∧
      (‖biasMainSum L η D k θ‖ < ‖gdEpoch L η D k θ - θ‖ ∧
        ‖wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) - gdEpoch L η D k θ‖ <
          ‖gdEpoch L η D k θ - θ‖) := by
  intro D s L η k b_sz c θ e0 e1 lam₁ lam₂ u α_EoS
  have hL_def : L = eosLoss s := rfl
  have hD_card : D.card = 40 := Finset.card_range 40
  have hs_sq : ∀ z, s z ^ 2 = 1 := fun z => by
    dsimp only [s]; split_ifs <;> norm_num
  have hs_sum : ∑ z ∈ D, s z = 0 := by
    have hsplit : D = Finset.range 20 ∪ Finset.Ico 20 40 := by
      ext z; simp only [D, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 20) (Finset.Ico 20 40) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 => by
        rw [Finset.mem_range] at hz1; rw [Finset.mem_Ico] at hz2; omega
    have hs1 : ∑ z ∈ Finset.range 20, s z = 20 := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun z hz => by
        simp [s, Finset.mem_range.mp hz]]
      simp
    have hs2 : ∑ z ∈ Finset.Ico 20 40, s z = -20 := by
      rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℝ)) fun z hz => by
        have := (Finset.mem_Ico.mp hz).1
        simp [s, show ¬ z < 20 by omega]]
      simp
    rw [hsplit, Finset.sum_union hdisj, hs1, hs2]
    norm_num
  have hs_avg : empAvg D s = 0 := by
    rw [empAvg_def, hs_sum, smul_zero]
  have hL_cont : ∀ z ∈ D, ContDiff ℝ 2 (L z) :=
    fun z _ => (eosLoss_contDiff s z).of_le (by norm_num)
  let eosDiff : E2 →L[ℝ] E2 := p20.smulRight !₂[(0 : ℝ), 1] + p21.smulRight !₂[1, 0]
  have heosHop_split : ∀ z : ℕ, eosHop (s z) = eosHop 0 + s z • eosDiff := by
    intro z
    ext v i
    fin_cases i <;> simp [eosHop, eosDiff, p20, p21, PiLp.proj_apply] <;> ring
  have hgbar_eq : ∀ x : E2, gradient (batchLoss L D) x =
      p20 x • !₂[(3 / 2 : ℝ), 0] + p21 x • !₂[0, (5 / 4 : ℝ)] + !₂[2, 0] := fun x => by
    rw [gradient_batchLoss L D x fun z _ => (eosLoss_contDiff s z).differentiable (by norm_num) x,
      hL_def]
    simp_rw [eosLoss_gradient s _ x, heosHop_split]
    have hsplit : ∀ z : ℕ,
        (eosHop 0 + s z • eosDiff) x + !₂[2, 5 * s z] =
        (eosHop 0 x + !₂[2, 0]) + s z • (eosDiff x + !₂[0, 5]) := by
      intro z
      ext i
      fin_cases i <;> simp <;> ring
    simp_rw [hsplit]
    rw [empAvg_def, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_smul, hs_sum,
      zero_smul, add_zero, hD_card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by norm_num), one_smul]
    ext i
    fin_cases i <;> simp [eosHop, p20, p21, PiLp.proj_apply]
  have hgbar0 : gradient (batchLoss L D) θ = !₂[2, 0] := by
    rw [hgbar_eq θ]
    ext i; fin_cases i <;> simp [θ, p20, p21, PiLp.proj_apply]
  have hnorm_gbar : ‖gradient (batchLoss L D) θ‖ = 2 := by
    rw [hgbar0, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hHbar0 : hessianOperator (batchLoss L D) θ = eosHop 0 := by
    rw [hessian_batchLoss L D θ fun z hz => (hL_cont z hz).contDiffAt]
    simp_rw [hL_def, eosLoss_hessian s _ θ, heosHop_split]
    rw [empAvg_def, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_smul, hs_sum,
      zero_smul, add_zero, hD_card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by norm_num), one_smul]
  have heig0 : hessianOperator (batchLoss L D) θ e0 = lam₁ • e0 := by
    rw [hHbar0]
    ext i; fin_cases i <;> simp [eosHop, e0, lam₁, p20, p21, PiLp.proj_apply]
  have heig1 : hessianOperator (batchLoss L D) θ e1 = lam₂ • e1 := by
    rw [hHbar0]
    ext i; fin_cases i <;> simp [eosHop, e1, lam₂, p20, p21, PiLp.proj_apply]
  have hu_eq : u = 10 := by
    have hfun : (fun x : E2 => empAvg D fun z =>
        ⟪e1, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2) =
        fun x => (p20 x + 5) ^ 2 := by
      ext x
      have hterm : ∀ z ∈ D,
          ⟪e1, gradient (L z) x - gradient (batchLoss L D) x⟫ ^ 2 = (p20 x + 5) ^ 2 := fun z _ => by
        rw [hL_def, eosLoss_gradient, ← hL_def, hgbar_eq]
        have hin : ⟪e1, (eosHop (s z) x + !₂[2, 5 * s z]) -
            (p20 x • !₂[(3 / 2 : ℝ), 0] + p21 x • !₂[0, (5 / 4 : ℝ)] + !₂[2, 0])⟫ =
            s z * (p20 x + 5) := by
          simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, PiLp.add_apply,
            PiLp.smul_apply, eosHop, add_apply,
            ContinuousLinearMap.smulRight_apply, p20, p21, PiLp.proj_apply, e1,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            RCLike.inner_apply, conj_trivial, smul_eq_mul]
          ring
        rw [hin, mul_pow, hs_sq z, one_mul]
      rw [empAvg_def, Finset.sum_congr rfl hterm, Finset.sum_const, hD_card, nsmul_eq_mul]
      ring
    have hgr_u : HasGradientAt (fun x : E2 => (p20 x + 5) ^ 2) ((10 : ℝ) • e0) θ := by
      have hfd : HasFDerivAt (fun x : E2 => (p20 x + 5) ^ 2) ((10 : ℝ) • p20) θ := by
        have h1 : HasFDerivAt (fun x : E2 => p20 x + 5) p20 θ := by
          simpa only [add_zero] using p20.hasFDerivAt.fun_add (hasFDerivAt_const (5 : ℝ) θ)
        have h2 := (hasDerivAt_pow 2 (p20 θ + 5)).comp_hasFDerivAt θ h1
        have hp0 : p20 θ = 0 := by simp [θ, p20, PiLp.proj_apply]
        rw [hp0] at h2
        rw [show ((2 : ℕ) : ℝ) * (0 + 5) ^ (2 - 1) = 10 by norm_num] at h2
        exact h2
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      ext v
      simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
        PiLp.smul_apply, e0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        RCLike.inner_apply, conj_trivial, smul_eq_mul, smul_apply, p20,
        PiLp.proj_apply]
      ring
    dsimp only [u]
    rw [hfun, hgr_u.gradient, PiLp.inner_apply]
    simp [e0, Fin.sum_univ_two]
  have hlog_ineq : (1 / c) * |Real.log (c ^ 2 * ‖gradient (batchLoss L D) θ‖ / (η ^ 2 * u))| <
        α_EoS ∧ η⁻¹ + α_EoS ≤ lam₁ := by
    have hnum1 : c ^ 2 * lam₁ * lam₂ * ‖gradient (batchLoss L D) θ‖ / u = 3 / 2 := by
      rw [hnorm_gbar, hu_eq]; norm_num [c, η, k, lam₁, lam₂]
    have hnum2 : c ^ 2 * ‖gradient (batchLoss L D) θ‖ / (η ^ 2 * u) = 4 / 5 := by
      rw [hnorm_gbar, hu_eq]; norm_num [c, η, k]
    have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hlog32_lt1 : Real.log (3 / 2) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog45 : |Real.log (4 / 5)| = Real.log (5 / 4) := by
      have hl : Real.log (4 / 5 : ℝ) = -Real.log (5 / 4) := by
        rw [← Real.log_inv]; norm_num
      rw [hl, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
    have h54_lt_32 : Real.log (5 / 4) < Real.log (3 / 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    dsimp only [α_EoS]
    rw [hnum1, hnum2, abs_of_pos hlog32_pos, hlog45]
    refine ⟨?_, ?_⟩
    · norm_num [c, η, k]
      linarith
    · norm_num [c, η, k, lam₁]
      linarith
  have hbias_vec : biasMainSum L η D k θ = !₂[-(5 / 39 : ℝ), 0] := by
    have hS0 : hessWeightSum (-η • hessianOperator (batchLoss L D) θ) 2 0 = 1 := by
      rw [hessWeightSum_def, show Finset.Icc (0 + 2) 2 = {2} from by ext m; simp,
        Finset.sum_singleton]
      simp
    have hcov_vec : empGradHessCov D (1 : E2 →L[ℝ] E2) L θ = !₂[5, 0] := by
      rw [empGradHessCov_def]
      have hterm : ∀ z ∈ D,
          (hessianOperator (L z) θ - hessianOperator (batchLoss L D) θ)
            ((1 : E2 →L[ℝ] E2) (gradient (L z) θ - gradient (batchLoss L D) θ)) =
            !₂[5, 0] := fun z _ => by
        rw [hL_def, eosLoss_hessian s z θ, eosLoss_gradient s z θ, ← hL_def, hHbar0, hgbar0]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, sub_apply, eosHop,
            add_apply, ContinuousLinearMap.smulRight_apply, p20, p21,
            PiLp.proj_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, one_apply_eq_self, θ,
            PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, smul_eq_mul]
          linarith [hs_sq z]
        · simp [eosHop, p20, p21, PiLp.proj_apply, θ]
      rw [empAvg_def, Finset.sum_congr rfl hterm, Finset.sum_const, hD_card]
      ext i; fin_cases i <;> simp
    rw [biasMainSum_def, show k = 2 by rfl, show 2 - 1 = 1 by rfl, Finset.range_one,
      Finset.sum_singleton, pow_zero, one_apply_eq_self, hS0, hcov_vec, hD_card]
    ext i; fin_cases i <;> simp [η]; norm_num
  have hgd_vec : gdEpoch L η D k θ = !₂[-1, 0] := by
    have hstep1 : sgdStep L η D θ = !₂[-2, 0] := by
      rw [sgdStep_def, hgbar0]
      ext i; fin_cases i <;> simp [θ, η]
    have hgrad2 : gradient (batchLoss L D) !₂[-2, 0] = !₂[-1, 0] := by
      rw [hgbar_eq]
      ext i; fin_cases i <;> simp [p20, p21, PiLp.proj_apply]; norm_num
    rw [show k = 2 by rfl, gdEpoch_succ, gdEpoch_succ, gdEpoch_zero, hstep1, sgdStep_def, hgrad2]
    ext i; fin_cases i <;> simp [η]; norm_num
  have hnorm_gd : ‖gdEpoch L η D k θ - θ‖ = 1 := by
    rw [hgd_vec, show θ = 0 from rfl, sub_zero, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hnorm_bias : ‖biasMainSum L η D k θ‖ = 5 / 39 := by
    rw [hbias_vec, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    rw [show ‖(!₂[-(5 / 39 : ℝ), 0] : E2) 0‖ ^ 2 + ‖(!₂[-(5 / 39 : ℝ), 0] : E2) 1‖ ^ 2 =
        (5 / 39 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpair0 : hessPairBiasTerm L η D k θ = 0 := by
    rw [hessPairBiasTerm_def, show k = 2 by rfl, Finset.Icc_self, Finset.sum_singleton]
    have hempty : ∀ i : Fin 1, Finset.univ.filter (fun j : Fin 1 => i < j) = ∅ := fun i => by
      ext j; fin_cases i; fin_cases j; simp
    simp [hempty]
  have hwr_bd : ‖wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) - gdEpoch L η D k θ‖ < 1 := by
    have hM2 : ∀ z ∈ D, ‖hessianOperator (L z) θ‖ ≤ (3 : ℝ) := fun z _ => by
      rw [hL_def, eosLoss_hessian s z θ]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have hsq_le : ‖(eosHop (s z) v) 0‖ ^ 2 + ‖(eosHop (s z) v) 1‖ ^ 2 ≤
          9 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
        simp only [eosHop, add_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
          PiLp.smul_apply, p20, p21, PiLp.proj_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
        have h1 :
            ((3 / 2 : ℝ) * v 0 + s z * v 1) ^ 2 ≤
              2 * ((9 / 4 : ℝ) * v 0 ^ 2 + (s z * v 1) ^ 2) := by
          nlinarith [sq_nonneg ((3 / 2 : ℝ) * v 0 - s z * v 1)]
        have h2 :
            (s z * v 0 + (5 / 4 : ℝ) * v 1) ^ 2 ≤
              2 * ((s z * v 0) ^ 2 + (25 / 16 : ℝ) * v 1 ^ 2) := by
          nlinarith [sq_nonneg (s z * v 0 - (5 / 4 : ℝ) * v 1)]
        have hsz0 : (s z * v 0) ^ 2 = v 0 ^ 2 := by rw [mul_pow, hs_sq z, one_mul]
        have hsz1 : (s z * v 1) ^ 2 = v 1 ^ 2 := by rw [mul_pow, hs_sq z, one_mul]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      calc √(‖(eosHop (s z) v) 0‖ ^ 2 + ‖(eosHop (s z) v) 1‖ ^ 2)
          ≤ √(9 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) := Real.sqrt_le_sqrt hsq_le
        _ = 3 * √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
          rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hG6 : ∀ z ∈ D, ‖gradient (L z) θ‖ ≤ (6 : ℝ) := fun z _ => by
      rw [hL_def, eosLoss_gradient]
      have h0 : eosHop (s z) θ = 0 := by simp [θ, eosHop, p20, p21, PiLp.proj_apply]
      rw [h0, zero_add, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      rw [mul_pow, hs_sq z, mul_one]
      have h29 : (2 : ℝ) ^ 2 + 5 ^ 2 ≤ 6 ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt h29).trans_eq (Real.sqrt_sq (by norm_num))
    have hQ : ∀ z ∈ D, ContDiff ℝ 2 (L z) ∧
        ∀ x, hessianOperator (L z) x = hessianOperator (L z) θ :=
      fun z hz => ⟨hL_cont z hz, fun x => by rw [hL_def, eosLoss_hessian, eosLoss_hessian]⟩
    have htheo := (theo_SGD_bias_eta_quadratic L η D (k := k) (b := b_sz)
      (by decide) (by decide) (by decide) θ
      hQ (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 6) hM2 hG6).1
    rw [hpair0, add_zero] at htheo
    have htri : ‖wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) - gdEpoch L η D k θ‖ ≤
        ‖biasMainSum L η D k θ‖ +
          ‖wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) -
            (gdEpoch L η D k θ + biasMainSum L η D k θ)‖ := by
      have hsub : wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) - gdEpoch L η D k θ =
          biasMainSum L η D k θ +
            (wrExpectation D k b_sz (fun B => sgdEpoch L η B θ) -
              (gdEpoch L η D k θ + biasMainSum L η D k θ)) := by abel
      exact hsub ▸ norm_add_le _ _
    have hnum_err : ((D.card : ℝ) / ((D.card : ℝ) - k)) ^ k *
          ((k.factorial : ℝ) * (k : ℝ) * (3 / 2 : ℝ) * |η| * (6 : ℝ) *
            ((1 + 3 * |η| * (3 : ℝ)) ^ (k - 1) - 1)) / ((D.card : ℝ) - k) ^ 2 < 1 / 2 := by
      rw [hD_card]
      norm_num [k, η]
    linarith [htri, htheo, hnorm_bias]
  refine ⟨by decide, ⟨heig0, heig1⟩, ⟨by norm_num [η, lam₁], by norm_num [η, lam₂],
    hu_eq, by linarith, hlog_ineq.1, hlog_ineq.2⟩, ?_, ?_⟩
  · rw [hnorm_bias, hnorm_gd]; norm_num
  · rw [hnorm_gd]; exact hwr_bd

/-- Counterexample showing non-monotonicity of `α_EoS` in `η / b` (`prop:breaking_eos` remark):
because of `|ln(...)|`, increasing `η` (hence `η / b`) can *increase* `α_EoS` rather than
decrease it once the argument inside `ln` exceeds `1`. -/
theorem prop_breaking_eos_abs_ln_counterexample :
    let k : ℕ := 2
    let b : ℕ := 2
    let lam₁ : ℝ := 2
    let lam₂ : ℝ := 2
    let gnorm : ℝ := 1
    let u : ℝ := 4
    let alphaEoS (η : ℝ) : ℝ :=
      (1 / (η * k)) * |Real.log ((η * k) ^ 2 * lam₁ * lam₂ * gnorm / u)|
    (1 / 2 : ℝ) / b < (1 : ℝ) / b ∧ alphaEoS (1 / 2) < alphaEoS 1 := by
  intro k b lam₁ lam₂ gnorm u alphaEoS
  have ha0 : alphaEoS (1 / 2) = 0 := by
    have heq : ((1 / 2 : ℝ) * k) ^ 2 * lam₁ * lam₂ * gnorm / u = 1 := by
      norm_num [k, lam₁, lam₂, gnorm, u]
    dsimp only [alphaEoS]
    rw [heq, Real.log_one, abs_zero, mul_zero]
  have ha1 : alphaEoS 1 = (1 / 2 : ℝ) * Real.log 4 := by
    have heq : ((1 : ℝ) * k) ^ 2 * lam₁ * lam₂ * gnorm / u = 4 := by
      norm_num [k, lam₁, lam₂, gnorm, u]
    dsimp only [alphaEoS]
    rw [heq, abs_of_pos (Real.log_pos (by norm_num))]
    norm_num [k]
  refine ⟨by norm_num [b], ?_⟩
  rw [ha0, ha1]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- Repaired Edge of Stability threshold (`prop:breaking_eos`): when `η μ > 2` (past the true
`2 / η` instability boundary rather than `1 / η`), the diagonal spectral weight grows
exponentially at rate `(η μ - 1)^k`, giving `(η μ - 1)^k / (2 μ²) ≤ |spectralWeightSum k η μ μ|`
for all `k ≥ 2` and `Tendsto (fun k => |spectralWeightSum k η μ μ|) atTop atTop` (in sharp
contrast to the uniform `O(1)` stability bound `abs_spectralWeightSum_le_of_lt_two` for
`0 < η μ < 2`). -/
theorem prop_breaking_eos_repaired {η μ : ℝ} (hη : 0 < η) (hgt : 2 < η * μ) :
    (∀ k : ℕ, 2 ≤ k → (η * μ - 1) ^ k / (2 * μ ^ 2) ≤ |spectralWeightSum k η μ μ|) ∧
      Tendsto (fun k : ℕ => |spectralWeightSum k η μ μ|) atTop atTop := by
  have hμ : 0 < μ := pos_of_mul_pos_right (by linarith) hη.le
  set r : ℝ := η * μ - 1
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hbd : ∀ k : ℕ, 2 ≤ k → r ^ k / (2 * μ ^ 2) ≤ |spectralWeightSum k η μ μ| := fun k hk => by
    have hk1 : 1 ≤ k := by omega
    rw [spectralWeightSum_diag_eq hk1 hμ.ne']
    have hpow1 : (1 - η * μ) ^ (k - 1) = (-1 : ℝ) ^ (k - 1) * r ^ (k - 1) := by
      rw [show 1 - η * μ = (-1 : ℝ) * r by dsimp [r]; ring, mul_pow]
    have hpow2 : (1 - η * μ) ^ k = (-1 : ℝ) ^ k * r ^ k := by
      rw [show 1 - η * μ = (-1 : ℝ) * r by dsimp [r]; ring, mul_pow]
    have hnum_eq : -(k : ℝ) * η * μ * (1 - η * μ) ^ (k - 1) - (1 - η * μ) ^ k =
        (-1 : ℝ) ^ k * ((k : ℝ) * η * μ * r ^ (k - 1) - r ^ k) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hneg : -((-1 : ℝ) ^ (k - 1)) = (-1 : ℝ) ^ k := by
        conv_rhs => rw [hk_eq, pow_succ]
        ring
      rw [hpow1, hpow2]
      calc -(k : ℝ) * η * μ * ((-1 : ℝ) ^ (k - 1) * r ^ (k - 1)) - (-1 : ℝ) ^ k * r ^ k
          = (-((-1 : ℝ) ^ (k - 1))) * ((k : ℝ) * η * μ * r ^ (k - 1)) - (-1 : ℝ) ^ k * r ^ k := by
              ring
        _ = (-1 : ℝ) ^ k * ((k : ℝ) * η * μ * r ^ (k - 1) - r ^ k) := by rw [hneg]; ring
    have hfac : (k : ℝ) * η * μ * r ^ (k - 1) - r ^ k =
        ((k : ℝ) * η * μ - r) * r ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rhs; rw [hk_eq, pow_succ']
      ring
    have hcoeff : r + 1 ≤ (k : ℝ) * η * μ - r := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hημ : η * μ = r + 1 := by dsimp [r]; ring
      nlinarith
    have hrk_pos : 0 < r ^ (k - 1) := pow_pos (by linarith) _
    have hlower_prod : r ^ k + 1 ≤ |(-1 : ℝ) ^ k * ((k : ℝ) * η * μ * r ^ (k - 1) - r ^ k)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hfac, abs_of_pos
        (mul_pos (by linarith) hrk_pos)]
      have hrk_eq : r * r ^ (k - 1) = r ^ k := by
        rw [← pow_succ', show (k - 1) + 1 = k by omega]
      have hr_ge : 1 ≤ r ^ (k - 1) := one_le_pow₀ hr1.le
      nlinarith
    have htri : r ^ k ≤
        |(-(k : ℝ) * η * μ * (1 - η * μ) ^ (k - 1) - (1 - η * μ) ^ k) + 1| := by
      have h := abs_sub_abs_le_abs_sub
        ((-1 : ℝ) ^ k * ((k : ℝ) * η * μ * r ^ (k - 1) - r ^ k)) (-1)
      simp only [sub_neg_eq_add, abs_neg, abs_one] at h
      rw [hnum_eq]
      linarith
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * μ ^ 2)]
    exact div_le_div_of_nonneg_right htri (by positivity)
  refine ⟨hbd, ?_⟩
  have hr_tend : Tendsto (fun k : ℕ => r ^ k / (2 * μ ^ 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr1).atTop_div_const (by positivity)
  exact tendsto_atTop_mono' atTop (Filter.eventually_ge_atTop 2 |>.mono fun k hk => hbd k hk)
    hr_tend

end EdgeOfStability

end Papers.arxiv_2312_16143
