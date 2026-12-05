module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Tiansheng Huang, Liang
   Ding, Dacheng Tao, "FedSpeed: Larger Local Interval, Less Communication Round, and Higher
   Generalization Accuracy", arXiv:2302.10429 (v1), https://arxiv.org/abs/2302.10429v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradient Perturbation Analysis for FedSpeed

Deterministic gradient-perturbation analysis on `EuclideanSpace ℝ (Fin d)` from Appendix A
(`text/appendix.tex:5-48`) of `arXiv:2302.10429v1`. Merging an ascent gradient at
`x + ρ • ∇ ℒ_p(x)` with `∇ ℒ_p(x)` via weight `α` approximates the exact gradient
`∇ ℒ_p(x) + β • ∇² ℒ_p(x) ∇ ℒ_p(x)` of `ℒ(x) = ℒ_p(x) + (β / 2) ‖∇ ℒ_p(x)‖ ^ 2` under `β = α * ρ`
up to a sharp `O(ρ ^ 2)` Lipschitz-Hessian Taylor remainder.

## Main declarations

* Penalized objective & quasi-gradient: `gradPenalizedLoss`, `detAscentPoint`, `detQuasiGrad`,
  `detQuasiGrad_eq_zero_of_gradient_eq_zero`,
  `gradient_gradPenalizedLoss_eq_zero_of_gradient_eq_zero`, `stationary_point_consistency`.
* Chain-rule gradient identity: `hasGradientAt_gradPenalizedLoss`, `gradient_gradPenalizedLoss`,
  `gradient_gradPenalizedLoss_of_hasLipschitzHessian`.
* Finite-difference Hessian & Taylor bounds: `hessianGradApprox`,
  `gradient_add_smul_hessianGradApprox`, `gradient_add_mul_smul_hessianGradApprox`,
  `abs_taylor_remainder_le`, `norm_gradient_taylor_remainder_le`, `norm_hessianGradApprox_sub_le`,
  `norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_le`,
  `norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_div_le`,
  `tendsto_gradient_gradPenalizedLoss_sub_detQuasiGrad`.
* Exactness & sharpness witnesses: `gradient_gradPenalizedLoss_eq_detQuasiGrad_of_zero`,
  `hasLipschitzHessian_zero_quad`, `gradient_gradPenalizedLoss_quad_eq_detQuasiGrad`,
  `rankOneCubicLoss`, `hasLipschitzHessian_rankOneCubicLoss`,
  `norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_rankOneCubicLoss`,
  `gradient_gradPenalizedLoss_ne_detQuasiGrad_rankOneCubicLoss`,
  `exists_lipschitzHessian_perturbation_gap`.

## Source correspondence

From `text/appendix.tex` (`arXiv:2302.10429v1`, lines 5–48):
* `\label{perturbation}` (`text/appendix.tex:5-9`): `gradPenalizedLoss`, `detAscentPoint`,
  `detQuasiGrad`, `stationary_point_consistency`.
* `\label{gradient_form}` (`text/appendix.tex:10-13`, Eq. 6): `hasGradientAt_gradPenalizedLoss`,
  `gradient_gradPenalizedLoss`.
* `\label{hessiang}` (`text/appendix.tex:15-27`, Eq. 7): `abs_taylor_remainder_le`,
  `norm_gradient_taylor_remainder_le`, `hessianGradApprox`, `norm_hessianGradApprox_sub_le`.
* `\label{quasi_g}` (`text/appendix.tex:29-47`, Eq. 8): `gradient_add_smul_hessianGradApprox`,
  `gradient_add_mul_smul_hessianGradApprox`, `norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_le`,
  `norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_div_le`,
  `tendsto_gradient_gradPenalizedLoss_sub_detQuasiGrad`,
  `gradient_gradPenalizedLoss_quad_eq_detQuasiGrad`, `exists_lipschitzHessian_perturbation_gap`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10429

open Filter InnerProductSpace Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Penalized gradient-norm objective, ascent point, and deterministic quasi-gradient -/

/-- Gradient-penalized objective `ℒ(x) = ℒ_p(x) + (β / 2) * ‖∇ ℒ_p(x)‖ ^ 2`. -/
noncomputable def gradPenalizedLoss (β : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Lp x + (β / 2) * ‖gradient Lp x‖ ^ 2
/-- Defining formula for `gradPenalizedLoss`. -/
theorem gradPenalizedLoss_def (β : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradPenalizedLoss β Lp x = Lp x + (β / 2) * ‖gradient Lp x‖ ^ 2 := rfl
@[simp, grind =] theorem gradPenalizedLoss_zero_beta (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : gradPenalizedLoss 0 Lp x = Lp x := by
  simp [gradPenalizedLoss_def]

/-- Deterministic gradient-ascent perturbation point `x + ρ • ∇ ℒ_p(x)`. -/
noncomputable def detAscentPoint (ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x + ρ • gradient Lp x
/-- Defining formula for `detAscentPoint`. -/
theorem detAscentPoint_def (ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : detAscentPoint ρ Lp x = x + ρ • gradient Lp x := rfl
@[simp, grind =] theorem detAscentPoint_zero_rho (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : detAscentPoint 0 Lp x = x := by simp [detAscentPoint_def]
/-- Displacement from `x` to `detAscentPoint ρ Lp x` equals `ρ • ∇ ℒ_p(x)`. -/
theorem detAscentPoint_sub_self (ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : detAscentPoint ρ Lp x - x = ρ • gradient Lp x := by
  rw [detAscentPoint_def, add_sub_cancel_left]

/-- Deterministic weighted quasi-gradient `(1 - α) • ∇ ℒ_p(x) + α • ∇ ℒ_p(x + ρ • ∇ ℒ_p(x))`. -/
noncomputable def detQuasiGrad (α ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 - α) • gradient Lp x + α • gradient Lp (detAscentPoint ρ Lp x)
/-- Defining formula for `detQuasiGrad`. -/
theorem detQuasiGrad_def (α ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : detQuasiGrad α ρ Lp x =
      (1 - α) • gradient Lp x + α • gradient Lp (detAscentPoint ρ Lp x) := rfl
@[simp, grind =] theorem detQuasiGrad_zero_alpha (ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : detQuasiGrad 0 ρ Lp x = gradient Lp x := by
  simp [detQuasiGrad_def]
@[simp, grind =] theorem detQuasiGrad_zero_rho (α : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : detQuasiGrad α 0 Lp x = gradient Lp x := by
  rw [detQuasiGrad_def, detAscentPoint_zero_rho, ← add_smul, sub_add_cancel, one_smul]
@[simp, grind =] theorem detQuasiGrad_one_alpha (ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    detQuasiGrad 1 ρ Lp x = gradient Lp (detAscentPoint ρ Lp x) := by simp [detQuasiGrad_def]

/-- Every stationary point `∇ ℒ_p(x) = 0` has vanishing deterministic quasi-gradient. -/
theorem detQuasiGrad_eq_zero_of_gradient_eq_zero (α ρ : ℝ) {Lp : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : gradient Lp x = 0) :
    detQuasiGrad α ρ Lp x = 0 := by simp [detQuasiGrad_def, detAscentPoint_def, hg]

/-- If `Lp` and `gradient Lp` are differentiable at `x` with `∇ ℒ_p(x) = 0`, then `x` is also a
stationary point of `gradPenalizedLoss β Lp`. -/
theorem gradient_gradPenalizedLoss_eq_zero_of_gradient_eq_zero (β : ℝ)
    {Lp : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ Lp x) (hg : DifferentiableAt ℝ (gradient Lp) x)
    (hx0 : gradient Lp x = 0) : gradient (gradPenalizedLoss β Lp) x = 0 := by
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  have hf' := hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt
  refine (hf'.add (hg.hasFDerivAt.norm_sq.const_mul (β / 2))).congr_fderiv ?_
  ext v; simp [hx0]

/-- Stationary-point consistency: if `Lp` and `gradient Lp` are differentiable at `x` and
`gradient Lp x = 0`, both `gradient (gradPenalizedLoss β Lp) x` and `detQuasiGrad α ρ Lp x`
vanish. -/
theorem stationary_point_consistency (β α ρ : ℝ) {Lp : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ Lp x)
    (hg : DifferentiableAt ℝ (gradient Lp) x) (hx0 : gradient Lp x = 0) :
    gradient (gradPenalizedLoss β Lp) x = 0 ∧ detQuasiGrad α ρ Lp x = 0 :=
  ⟨gradient_gradPenalizedLoss_eq_zero_of_gradient_eq_zero β hf hg hx0,
    detQuasiGrad_eq_zero_of_gradient_eq_zero α ρ hx0⟩

/-! ### Exact chain-rule gradient of the gradient-penalized objective -/

private lemma hasGradientAt_norm_gradient_sq {Lp : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Lp y)
    (hg : DifferentiableAt ℝ (gradient Lp) x) :
    HasGradientAt (fun y ↦ ‖gradient Lp y‖ ^ 2)
      ((2 : ℝ) • TauCeti.hessianOperator Lp x (gradient Lp x)) x := by
  have hsym := PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt hf hg
  have hsym_eq : ∀ v, ⟪TauCeti.hessianOperator Lp x (gradient Lp x), v⟫_ℝ =
      ⟪gradient Lp x, TauCeti.hessianOperator Lp x v⟫_ℝ := fun v ↦ hsym (gradient Lp x) v
  have hg' : HasFDerivAt (gradient Lp) (TauCeti.hessianOperator Lp x) x :=
    TauCeti.fderiv_gradient Lp x ▸ hg.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hg'.norm_sq.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, toDual_apply_apply, real_inner_smul_left, hsym_eq v]

/-- Exact `HasGradientAt` chain-rule identity for `gradPenalizedLoss β Lp` at `x`. -/
theorem hasGradientAt_gradPenalizedLoss (β : ℝ) {Lp : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Lp y)
    (hg : DifferentiableAt ℝ (gradient Lp) x) :
    HasGradientAt (gradPenalizedLoss β Lp)
      (gradient Lp x + β • TauCeti.hessianOperator Lp x (gradient Lp x)) x := by
  have hf_at := hasGradientAt_iff_hasFDerivAt.1 hf.self_of_nhds.hasGradientAt
  have hnorm_at := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_norm_gradient_sq hf hg)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hf_at.add (hnorm_at.const_mul (β / 2))).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, toDual_apply_apply, inner_add_left, real_inner_smul_left,
    smul_eq_mul]; ring

/-- Exact gradient formula `∇ ℒ(x) = ∇ ℒ_p(x) + β • ∇² ℒ_p(x) ∇ ℒ_p(x)` for
`gradPenalizedLoss β Lp`. -/
theorem gradient_gradPenalizedLoss (β : ℝ) {Lp : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Lp y)
    (hg : DifferentiableAt ℝ (gradient Lp) x) :
    gradient (gradPenalizedLoss β Lp) x =
      gradient Lp x + β • TauCeti.hessianOperator Lp x (gradient Lp x) :=
  (hasGradientAt_gradPenalizedLoss β hf hg).gradient

/-- Exact gradient formula for `gradPenalizedLoss β Lp` under `HasLipschitzHessian M Lp`. -/
theorem gradient_gradPenalizedLoss_of_hasLipschitzHessian (β : ℝ) {M : ℝ}
    {Lp : EuclideanSpace ℝ (Fin d) → ℝ} (hM : PaperLib.Optimization.HasLipschitzHessian M Lp)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gradPenalizedLoss β Lp) x =
      gradient Lp x + β • TauCeti.hessianOperator Lp x (gradient Lp x) :=
  gradient_gradPenalizedLoss β (Eventually.of_forall fun y ↦ hM.differentiable y)
    (hM.differentiable_gradient x)

/-! ### Finite-difference Hessian approximation and Lipschitz-Hessian Taylor remainder bounds -/

/-- Finite-difference approximation `ρ⁻¹ • (∇ ℒ_p(x + ρ • ∇ ℒ_p(x)) - ∇ ℒ_p(x))` to
`∇² ℒ_p(x) ∇ ℒ_p(x)`. -/
noncomputable def hessianGradApprox (ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ρ⁻¹ • (gradient Lp (detAscentPoint ρ Lp x) - gradient Lp x)
/-- Defining formula for `hessianGradApprox`. -/
theorem hessianGradApprox_def (ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianGradApprox ρ Lp x = ρ⁻¹ • (gradient Lp (detAscentPoint ρ Lp x) - gradient Lp x) := rfl
@[simp, grind =] theorem hessianGradApprox_zero_rho (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hessianGradApprox 0 Lp x = 0 := by simp [hessianGradApprox_def]

/-- Exact algebraic identity `∇ ℒ_p(x) + β • hessianGradApprox ρ Lp x = detQuasiGrad (β / ρ) ρ`. -/
theorem gradient_add_smul_hessianGradApprox (β ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient Lp x + β • hessianGradApprox ρ Lp x = detQuasiGrad (β / ρ) ρ Lp x := by
  rw [hessianGradApprox_def, detQuasiGrad_def, smul_smul, ← div_eq_mul_inv, smul_sub, sub_smul,
    one_smul]; abel

/-- Exact algebraic identity `∇ ℒ_p(x) + (α * ρ) • hessianGradApprox ρ Lp x = detQuasiGrad α ρ`
under `β = α * ρ`, valid for all real `α` and `ρ`. -/
theorem gradient_add_mul_smul_hessianGradApprox (α ρ : ℝ) (Lp : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient Lp x + (α * ρ) • hessianGradApprox ρ Lp x = detQuasiGrad α ρ Lp x := by
  by_cases hρ : ρ = 0
  · subst hρ; simp
  · rw [hessianGradApprox_def, detQuasiGrad_def, smul_smul, mul_assoc, mul_inv_cancel₀ hρ, mul_one,
      smul_sub, sub_smul, one_smul]; abel

/-- Second-order scalar Taylor bound along `Δ` under `HasLipschitzHessian M Lp`. -/
theorem abs_taylor_remainder_le {M : ℝ} {Lp : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : PaperLib.Optimization.HasLipschitzHessian M Lp) (x Δ : EuclideanSpace ℝ (Fin d)) :
    |Lp (x + Δ) - (Lp x + ⟪gradient Lp x, Δ⟫_ℝ +
        (1 / 2) * ⟪TauCeti.hessianOperator Lp x Δ, Δ⟫_ℝ)| ≤ M / 6 * ‖Δ‖ ^ 3 := by
  have h := hM.abs_sub_sub_inner_sub_half_hessian_le x (x + Δ)
  rw [add_sub_cancel_left] at h; convert h using 2; ring

/-- First-order gradient Taylor bound along `Δ` under `HasLipschitzHessian M Lp`. -/
theorem norm_gradient_taylor_remainder_le {M : ℝ} {Lp : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : PaperLib.Optimization.HasLipschitzHessian M Lp) (x Δ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient Lp (x + Δ) - (gradient Lp x + TauCeti.hessianOperator Lp x Δ)‖ ≤ M / 2 * ‖Δ‖ ^ 2 := by
  have h := hM.norm_gradient_sub_sub_hessian_le x (x + Δ)
  rwa [add_sub_cancel_left, sub_sub] at h

/-- Finite-difference Hessian-gradient error bound for `ρ ≠ 0` under
`HasLipschitzHessian M Lp`. -/
theorem norm_hessianGradApprox_sub_le {M ρ : ℝ} {Lp : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM : PaperLib.Optimization.HasLipschitzHessian M Lp) (hρ : ρ ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖hessianGradApprox ρ Lp x - TauCeti.hessianOperator Lp x (gradient Lp x)‖ ≤
      M * |ρ| / 2 * ‖gradient Lp x‖ ^ 2 := by
  have htay := hM.norm_gradient_sub_sub_hessian_le x (detAscentPoint ρ Lp x)
  rw [detAscentPoint_sub_self, map_smul, norm_smul, Real.norm_eq_abs, mul_pow] at htay
  have hdiff : hessianGradApprox ρ Lp x - TauCeti.hessianOperator Lp x (gradient Lp x) =
      ρ⁻¹ • (gradient Lp (detAscentPoint ρ Lp x) - gradient Lp x -
        ρ • TauCeti.hessianOperator Lp x (gradient Lp x)) := by
    symm; rw [smul_sub, ← hessianGradApprox_def, smul_smul, inv_mul_cancel₀ hρ, one_smul]
  have habs : |ρ| ≠ 0 := abs_ne_zero.2 hρ
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv]
  exact (mul_le_mul_of_nonneg_left htay (inv_nonneg.2 (abs_nonneg ρ))).trans_eq
    (by field_simp [habs])

/-- Quantitative quasi-gradient approximation bound under `β = α * ρ` and
`HasLipschitzHessian M Lp`. -/
theorem norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_le {M : ℝ} (α ρ : ℝ)
    {Lp : EuclideanSpace ℝ (Fin d) → ℝ} (hM : PaperLib.Optimization.HasLipschitzHessian M Lp)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (gradPenalizedLoss (α * ρ) Lp) x - detQuasiGrad α ρ Lp x‖ ≤
      |α| * M * ρ ^ 2 / 2 * ‖gradient Lp x‖ ^ 2 := by
  have htay := hM.norm_gradient_sub_sub_hessian_le x (detAscentPoint ρ Lp x)
  rw [detAscentPoint_sub_self, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at htay
  have hdiff : gradient (gradPenalizedLoss (α * ρ) Lp) x - detQuasiGrad α ρ Lp x =
      -(α • (gradient Lp (detAscentPoint ρ Lp x) - gradient Lp x -
        ρ • TauCeti.hessianOperator Lp x (gradient Lp x))) := by
    rw [gradient_gradPenalizedLoss_of_hasLipschitzHessian (α * ρ) hM x, detQuasiGrad_def,
      mul_smul, sub_smul, one_smul, smul_sub, smul_sub]; abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left htay (abs_nonneg α)).trans_eq (by ring)

/-- Quantitative quasi-gradient approximation bound for penalty weight `β` and `ρ ≠ 0` under
`α = β / ρ`. -/
theorem norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_div_le {M β ρ : ℝ}
    {Lp : EuclideanSpace ℝ (Fin d) → ℝ} (hM : PaperLib.Optimization.HasLipschitzHessian M Lp)
    (hρ : ρ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (gradPenalizedLoss β Lp) x - detQuasiGrad (β / ρ) ρ Lp x‖ ≤
      |β| * M * |ρ| / 2 * ‖gradient Lp x‖ ^ 2 := by
  have h := norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_le (β / ρ) ρ hM x
  rw [div_mul_cancel₀ β hρ] at h
  have habs : |ρ| ≠ 0 := abs_ne_zero.2 hρ
  exact h.trans_eq (by rw [abs_div, ← sq_abs]; field_simp [habs])

/-- As `ρ → 0`, `∇ (gradPenalizedLoss (α * ρ) Lp)(x) - detQuasiGrad α ρ Lp x` converges to `0`. -/
theorem tendsto_gradient_gradPenalizedLoss_sub_detQuasiGrad {M : ℝ} (α : ℝ)
    {Lp : EuclideanSpace ℝ (Fin d) → ℝ} (hM : PaperLib.Optimization.HasLipschitzHessian M Lp)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun ρ : ℝ ↦ gradient (gradPenalizedLoss (α * ρ) Lp) x - detQuasiGrad α ρ Lp x)
      (𝓝 0) (𝓝 0) := by
  refine squeeze_zero_norm
    (fun ρ ↦ norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_le α ρ hM x) ?_
  have hcont : Continuous (fun ρ : ℝ ↦ |α| * M * ρ ^ 2 / 2 * ‖gradient Lp x‖ ^ 2) := by fun_prop
  simpa using hcont.tendsto 0

/-! ### Quadratic zero-error exactness and smooth cubic sharpness witness -/

/-- For any `Lp` with `0`-Lipschitz Hessian, `detQuasiGrad α ρ Lp x` equals
`∇ (gradPenalizedLoss (α * ρ) Lp)(x)` with zero error for all `α`, `ρ`, and `x`. -/
theorem gradient_gradPenalizedLoss_eq_detQuasiGrad_of_zero (α ρ : ℝ)
    {Lp : EuclideanSpace ℝ (Fin d) → ℝ} (h0 : PaperLib.Optimization.HasLipschitzHessian 0 Lp)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gradPenalizedLoss (α * ρ) Lp) x = detQuasiGrad α ρ Lp x := by
  have hle := norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_le α ρ h0 x
  rwa [mul_zero, zero_mul, zero_div, zero_mul, norm_le_zero_iff, sub_eq_zero] at hle

/-- Every isotropic quadratic `x ↦ (c / 2) * ‖x‖ ^ 2` has `0`-Lipschitz Hessian. -/
theorem hasLipschitzHessian_zero_quad (c : ℝ) :
    PaperLib.Optimization.HasLipschitzHessian 0
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖x‖ ^ 2) := by
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖y‖ ^ 2) =
      fun y ↦ c • y := by
    ext y i
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖z‖ ^ 2) =
        fun z ↦ c / 2 * ‖z‖ ^ 2 + 0 := funext fun _ ↦ (add_zero _).symm
    rw [hfun, TauCeti.gradient_mul_norm_sq_add c 0 y]
  have hhess : ∀ x : EuclideanSpace ℝ (Fin d),
      TauCeti.hessianOperator (fun y : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖y‖ ^ 2) x =
        c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, hgrad]; exact ((hasFDerivAt_id x).const_smul c).fderiv
  rw [PaperLib.Optimization.hasLipschitzHessian_iff]
  refine ⟨le_rfl, fun x ↦ ((hasFDerivAt_id x).norm_sq.const_mul (c / 2)).differentiableAt, ?_,
    fun x y ↦ by simp [hhess]⟩
  rw [hgrad]; exact differentiable_id.const_smul c

/-- Exact zero-error equality between the penalized-loss gradient and `detQuasiGrad` on quadratics
`x ↦ (c / 2) * ‖x‖ ^ 2` for all `c`, `α`, `ρ`, and `x`. -/
theorem gradient_gradPenalizedLoss_quad_eq_detQuasiGrad (c α ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (gradPenalizedLoss (α * ρ) (fun y : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖y‖ ^ 2)) x =
      detQuasiGrad α ρ (fun y : EuclideanSpace ℝ (Fin d) ↦ (c / 2) * ‖y‖ ^ 2) x :=
  gradient_gradPenalizedLoss_eq_detQuasiGrad_of_zero α ρ (hasLipschitzHessian_zero_quad c) x

/-- Smooth rank-one cubic objective `x ↦ ⟪u, x⟫_ℝ ^ 3 / 6` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rankOneCubicLoss (u x : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪u, x⟫_ℝ ^ 3 / 6
/-- Defining formula for `rankOneCubicLoss`. -/
theorem rankOneCubicLoss_def (u x : EuclideanSpace ℝ (Fin d)) :
    rankOneCubicLoss u x = ⟪u, x⟫_ℝ ^ 3 / 6 := rfl
@[simp, grind =] theorem rankOneCubicLoss_zero_left (x : EuclideanSpace ℝ (Fin d)) :
    rankOneCubicLoss 0 x = 0 := by simp [rankOneCubicLoss_def]
@[simp, grind =] theorem rankOneCubicLoss_zero_right (u : EuclideanSpace ℝ (Fin d)) :
    rankOneCubicLoss u 0 = 0 := by simp [rankOneCubicLoss_def]

private lemma hasGradientAt_rankOneCubicLoss (u x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (rankOneCubicLoss u) ((⟪u, x⟫_ℝ ^ 2 / 2) • u) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (⟪u, x⟫_ℝ ^ 2 / 2) ⟪u, x⟫_ℝ := by
    convert (hasDerivAt_pow 3 ⟪u, x⟫_ℝ).div_const 6 using 1; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hpow.hasFDerivAt.comp x (innerSL ℝ u).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, toDual_apply_apply,
    real_inner_smul_left]; ring
private lemma gradient_rankOneCubicLoss (u x : EuclideanSpace ℝ (Fin d)) :
    gradient (rankOneCubicLoss u) x = (⟪u, x⟫_ℝ ^ 2 / 2) • u :=
  (hasGradientAt_rankOneCubicLoss u x).gradient
private lemma hasFDerivAt_gradient_rankOneCubicLoss (u x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (gradient (rankOneCubicLoss u)) (⟪u, x⟫_ℝ • (innerSL ℝ u).smulRight u) x := by
  rw [show gradient (rankOneCubicLoss u) = fun y ↦ (⟪u, y⟫_ℝ ^ 2 / 2) • u from
    funext (gradient_rankOneCubicLoss u)]
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ⟪u, x⟫_ℝ ⟪u, x⟫_ℝ := by
    convert (hasDerivAt_pow 2 ⟪u, x⟫_ℝ).div_const 2 using 1; ring
  refine ((hpow.hasFDerivAt.comp x (innerSL ℝ u).hasFDerivAt).smul_const u).congr_fderiv ?_
  ext v i
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_apply,
    PiLp.smul_apply]; ring
private lemma hessianOperator_rankOneCubicLoss (u x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.hessianOperator (rankOneCubicLoss u) x = ⟪u, x⟫_ℝ • (innerSL ℝ u).smulRight u := by
  rw [← TauCeti.fderiv_gradient, (hasFDerivAt_gradient_rankOneCubicLoss u x).fderiv]

/-- For every `‖u‖ ≤ 1`, `rankOneCubicLoss u` has `1`-Lipschitz Hessian. -/
theorem hasLipschitzHessian_rankOneCubicLoss {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ 1) :
    PaperLib.Optimization.HasLipschitzHessian 1 (rankOneCubicLoss u) := by
  rw [PaperLib.Optimization.hasLipschitzHessian_iff]
  refine ⟨zero_le_one, fun x ↦ (hasGradientAt_rankOneCubicLoss u x).differentiableAt,
    fun x ↦ (hasFDerivAt_gradient_rankOneCubicLoss u x).differentiableAt, fun x y ↦ ?_⟩
  rw [hessianOperator_rankOneCubicLoss, hessianOperator_rankOneCubicLoss, ← sub_smul,
    ← inner_sub_right]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul,
    norm_smul, Real.norm_eq_abs, one_mul, abs_mul]
  have hu3 : ‖u‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
  have hprod := mul_le_mul (abs_real_inner_le_norm u (x - y)) (abs_real_inner_le_norm u v)
    (abs_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg _))
  calc |⟪u, x - y⟫_ℝ| * |⟪u, v⟫_ℝ| * ‖u‖
      ≤ (‖u‖ * ‖x - y‖) * (‖u‖ * ‖v‖) * ‖u‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg u)
    _ ≤ ‖x - y‖ * ‖v‖ := by nlinarith [mul_nonneg (norm_nonneg (x - y)) (norm_nonneg v)]

private lemma gradient_gradPenalizedLoss_sub_detQuasiGrad_rankOneCubicLoss (α ρ : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    gradient (gradPenalizedLoss (α * ρ) (rankOneCubicLoss u)) u -
        detQuasiGrad α ρ (rankOneCubicLoss u) u = (-(α * ρ ^ 2 / 8)) • u := by
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hlip := hasLipschitzHessian_rankOneCubicLoss (u := u) hu.le
  rw [gradient_gradPenalizedLoss_of_hasLipschitzHessian (α * ρ) hlip u, detQuasiGrad_def,
    detAscentPoint_def, gradient_rankOneCubicLoss, hessianOperator_rankOneCubicLoss, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, gradient_rankOneCubicLoss]
  have hinner : ⟪u, u + ρ • ((⟪u, u⟫_ℝ ^ 2 / 2) • u)⟫_ℝ = 1 + ρ / 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, huu]; ring
  rw [hinner, real_inner_smul_right, huu]
  simp only [one_pow, smul_smul, ← add_smul, ← sub_smul]; congr 1; ring

/-- Sharpness of the `O(ρ ^ 2)` bound: at any unit vector `‖u‖ = 1`, `rankOneCubicLoss u` attains
`|α| * 1 * ρ ^ 2 / 2 * ‖gradient (rankOneCubicLoss u) u‖ ^ 2 = |α| * ρ ^ 2 / 8` with equality. -/
theorem norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_rankOneCubicLoss (α ρ : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ‖gradient (gradPenalizedLoss (α * ρ) (rankOneCubicLoss u)) u -
        detQuasiGrad α ρ (rankOneCubicLoss u) u‖ = |α| * ρ ^ 2 / 8 := by
  rw [gradient_gradPenalizedLoss_sub_detQuasiGrad_rankOneCubicLoss α ρ hu, norm_smul,
    Real.norm_eq_abs, abs_neg, hu, mul_one, abs_div, abs_mul, abs_pow, sq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 8)]

/-- For any unit vector `‖u‖ = 1` and nonzero `α ≠ 0`, `ρ ≠ 0`, the penalized-loss gradient and
`detQuasiGrad` of `rankOneCubicLoss u` at `u` are strictly distinct. -/
theorem gradient_gradPenalizedLoss_ne_detQuasiGrad_rankOneCubicLoss {α ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hα : α ≠ 0) (hρ : ρ ≠ 0) :
    gradient (gradPenalizedLoss (α * ρ) (rankOneCubicLoss u)) u ≠
      detQuasiGrad α ρ (rankOneCubicLoss u) u := by
  intro heq
  have hnorm := norm_gradient_gradPenalizedLoss_sub_detQuasiGrad_rankOneCubicLoss α ρ hu
  rw [heq, sub_self, norm_zero] at hnorm
  have hpos : 0 < |α| * ρ ^ 2 / 8 := div_pos (mul_pos (abs_pos.2 hα) (sq_pos_of_ne_zero hρ))
    (by positivity)
  linarith

/-- Non-vacuity and sharpness witness on `EuclideanSpace ℝ (Fin (n + 1))` for every `n : ℕ`: for
`α ≠ 0` and `ρ ≠ 0`, there exist a smooth `1`-Lipschitz-Hessian objective `Lp` and a point `x` at
which the `O(ρ ^ 2)` quasi-gradient error is strictly nonzero and vanishes as `r → 0`. -/
theorem exists_lipschitzHessian_perturbation_gap (n : ℕ) {α ρ : ℝ} (hα : α ≠ 0) (hρ : ρ ≠ 0) :
    ∃ (Lp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))),
      PaperLib.Optimization.HasLipschitzHessian 1 Lp ∧
      gradient (gradPenalizedLoss (α * ρ) Lp) x ≠ detQuasiGrad α ρ Lp x ∧
      Tendsto (fun r : ℝ ↦ gradient (gradPenalizedLoss (α * r) Lp) x - detQuasiGrad α r Lp x)
        (𝓝 0) (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).norm_eq_one 0
  have hlip : PaperLib.Optimization.HasLipschitzHessian 1 (rankOneCubicLoss e₀) :=
    hasLipschitzHessian_rankOneCubicLoss he₀.le
  exact ⟨rankOneCubicLoss e₀, e₀, hlip,
    gradient_gradPenalizedLoss_ne_detQuasiGrad_rankOneCubicLoss he₀ hα hρ,
    tendsto_gradient_gradPenalizedLoss_sub_detQuasiGrad α hlip e₀⟩

end Papers.arxiv_2302_10429
