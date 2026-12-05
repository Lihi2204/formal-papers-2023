module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Congwen Liu, Heng Xu, "Lipschitz continuity
   of the solutions to the Dirichlet problems for the invariant Laplacians", arXiv:2304.07760 (v1),
   https://arxiv.org/abs/2304.07760v1, DOI: https://doi.org/10.1016/j.jmaa.2024.128447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2304_07760.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.HarmonicAnalysis.SphereRieszPotential
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Invariant Poisson Kernel, Poisson Integral, and Hypergeometric Identities

This module formalizes the invariant Poisson kernel `P_ϑ(x, ζ)`, the invariant Poisson integral
`𝒫_ϑ[φ]`, its boundary extension to the closed unit ball, `Δ_ϑ`-harmonicity in `𝔹ⁿ`, the
first-order partial derivative formula, and the hypergeometric evaluation and uniform gradient
integrability bounds from Section 2 of Liu and Xu (`arXiv:2304.07760v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2304_07760.poissonConst`, `Papers.arxiv_2304_07760.poissonConst_pos`:
  the normalizing constant `c_{n,ϑ} = Γ(n/2 + ϑ) Γ(1 + ϑ) / (Γ(n/2) Γ(1 + 2ϑ))`.
* `Papers.arxiv_2304_07760.invPoissonKernel`, `Papers.arxiv_2304_07760.invPoissonKernel_pos`,
  `Papers.arxiv_2304_07760.invPoissonKernel_comp_linearIsometryEquiv`,
  `Papers.arxiv_2304_07760.invLaplacian_invPoissonKernel_eq_zero`: positivity, orthogonal
  invariance, and `Δ_ϑ`-harmonicity of the invariant Poisson kernel `P_ϑ(x, ζ)`.
* `Papers.arxiv_2304_07760.invPoissonIntegral`, `Papers.arxiv_2304_07760.invPoissonExtension`,
  `Papers.arxiv_2304_07760.contDiffOn_invPoissonIntegral`,
  `Papers.arxiv_2304_07760.fderiv_invPoissonIntegral_apply`,
  `Papers.arxiv_2304_07760.invLaplacian_invPoissonIntegral_eq_zero`: smoothness, differentiation
  under the integral sign, and `Δ_ϑ`-harmonicity of `𝒫_ϑ[φ]` on `𝔹ⁿ`.
* `Papers.arxiv_2304_07760.fderiv_invPoissonKernel_single`: coordinate derivative formula for
  `∂_{x_k} P_ϑ(x, ζ)`.
* `Papers.arxiv_2304_07760.integral_invPoissonKernel`,
  `Papers.arxiv_2304_07760.poissonDerivConst`,
  `Papers.arxiv_2304_07760.integral_fderiv_invPoissonKernel_single`,
  `Papers.arxiv_2304_07760.exists_norm_integral_fderiv_invPoissonKernel_single_le`:
  hypergeometric evaluations of `∫_{𝕊ⁿ⁻¹} P_ϑ(x, ζ) dσ(ζ)` and
  `∫_{𝕊ⁿ⁻¹} ∂_{x_k} P_ϑ(x, ζ) dσ(ζ)` and uniform boundedness on `𝔹ⁿ` for `ϑ > 0`.

## Source correspondence

`main.tex` (Section 2, lines 254–390):
* Lines 254–265: `poissonConst`, `invPoissonKernel`, `invPoissonIntegral`, `invPoissonExtension`.
* `\eqref{eqn:diffPoissonknl}` (lines 293–299): `fderiv_invPoissonKernel_single`.
* `\eqref{eqn:intknl}` and `\eqref{eqn:intpartialknl}` (lines 333–359):
  `integral_invPoissonKernel`, `poissonDerivConst`, `integral_fderiv_invPoissonKernel_single`.
*  (lines 365–389):
  `exists_norm_integral_fderiv_invPoissonKernel_single_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07760

open Filter Finset InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Normalizing constant and invariant Poisson kernel -/

/-- Normalizing constant `c_{n,ϑ} = Γ(n/2 + ϑ) Γ(1 + ϑ) / (Γ(n/2) Γ(1 + 2ϑ))` for the
invariant Poisson kernel. -/
noncomputable def poissonConst (n : ℕ) (ϑ : ℝ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + ϑ) * Real.Gamma (1 + ϑ) /
    (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (1 + 2 * ϑ))

theorem poissonConst_def (n : ℕ) (ϑ : ℝ) :
    poissonConst n ϑ =
      Real.Gamma ((n : ℝ) / 2 + ϑ) * Real.Gamma (1 + ϑ) /
        (Real.Gamma ((n : ℝ) / 2) * Real.Gamma (1 + 2 * ϑ)) := by
  rfl

/-- For `2 ≤ n` and `ϑ > -1/2`, the normalizing constant `poissonConst n ϑ` is positive. -/
theorem poissonConst_pos {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ} (hϑ : -(1 / 2 : ℝ) < ϑ) :
    0 < poissonConst n ϑ := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) / 2 + ϑ := by linarith
  have h2 : 0 < 1 + ϑ := by linarith
  have h3 : 0 < (n : ℝ) / 2 := by linarith
  have h4 : 0 < 1 + 2 * ϑ := by linarith
  rw [poissonConst_def]
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2))
    (mul_pos (Real.Gamma_pos_of_pos h3) (Real.Gamma_pos_of_pos h4))

/-- The invariant Poisson kernel `P_ϑ(x, ζ) = c_{n,ϑ} (1 - ‖x‖²)^{1 + 2ϑ} / ‖x - ζ‖^{n + 2ϑ}`
associated to `Δ_ϑ` on `𝔹ⁿ × 𝕊ⁿ⁻¹`. -/
noncomputable def invPoissonKernel {n : ℕ} (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  poissonConst n ϑ *
    ((1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ) /
      ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ))

theorem invPoissonKernel_def {n : ℕ} (ϑ : ℝ) :
    invPoissonKernel (n := n) ϑ =
      fun x (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ↦
        poissonConst n ϑ *
          ((1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ) /
            ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ)) := by
  rfl

@[simp]
theorem invPoissonKernel_apply {n : ℕ} (ϑ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    invPoissonKernel ϑ x ζ =
      poissonConst n ϑ *
        ((1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ) /
          ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ)) := by
  rfl

private lemma one_sub_norm_sq_pos {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) : 0 < 1 - ‖x‖ ^ 2 := by
  have hnorm : ‖x‖ < 1 := by simpa using hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  linarith

private lemma norm_sub_sphere_pos {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ := by
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hζ1 : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hle : 1 - ‖x‖ ≤ ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ := by
    calc 1 - ‖x‖ = ‖(ζ : EuclideanSpace ℝ (Fin n))‖ - ‖x‖ := by rw [hζ1]
      _ ≤ ‖(ζ : EuclideanSpace ℝ (Fin n)) - x‖ := norm_sub_norm_le _ _
      _ = ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ := norm_sub_rev _ _
  linarith

private lemma norm_sub_sphere_sq_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
      1 + ‖x‖ ^ 2 - 2 * ⟪x, (ζ : EuclideanSpace ℝ (Fin n))⟫ := by
  have hζ1 : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  rw [norm_sub_sq_real, hζ1, one_pow]
  ring

/-- For `2 ≤ n`, `ϑ > -1/2`, and `x ∈ Metric.ball 0 1`, `invPoissonKernel ϑ x ζ` is strictly
positive for every `ζ : Metric.sphere 0 1`. -/
theorem invPoissonKernel_pos {n : ℕ} (hn : 2 ≤ n) {ϑ : ℝ} (hϑ : -(1 / 2 : ℝ) < ϑ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < invPoissonKernel ϑ x ζ := by
  rw [invPoissonKernel_apply]
  exact mul_pos (poissonConst_pos hn hϑ)
    (div_pos
      (Real.rpow_pos_of_pos (one_sub_norm_sq_pos hx) _)
      (Real.rpow_pos_of_pos (norm_sub_sphere_pos hx ζ) _))

/-- Orthogonal invariance of the invariant Poisson kernel `P_ϑ(T x, T ζ) = P_ϑ(x, ζ)`. -/
theorem invPoissonKernel_comp_linearIsometryEquiv {n : ℕ} (ϑ : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    invPoissonKernel ϑ (T x) (Subtype.map T (fun y hy ↦ by simpa using hy) ζ) =
      invPoissonKernel ϑ x ζ := by
  simp only [invPoissonKernel_apply, T.norm_map, Subtype.map_coe, ← map_sub]

/-! ### Calculus and `Δ_ϑ`-harmonicity of the invariant Poisson kernel -/

private lemma hasFDerivAt_one_sub_norm_sq_rpow {n : ℕ} (p : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y‖ ^ 2) ^ p)
      ((p * (1 - ‖x‖ ^ 2) ^ (p - 1)) • (-((2 : ℕ) • innerSL ℝ x))) x := by
  have hA : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos hx
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2)
      (-((2 : ℕ) • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (1 : ℝ)
  exact h1.rpow_const (Or.inl hA.ne')

private lemma hasFDerivAt_norm_sub_sq_rpow {n : ℕ} (q : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        (‖y - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ q)
      ((q * (‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ (q - 1)) •
        ((2 : ℕ) • innerSL ℝ (x - (ζ : EuclideanSpace ℝ (Fin n))))) x := by
  have hB : 0 < ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_sphere_pos hx ζ)
  have hshift : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      y - (ζ : EuclideanSpace ℝ (Fin n))) (ContinuousLinearMap.id ℝ _) x := by
    simpa [sub_eq_add_neg] using
      (hasFDerivAt_id x).add_const (-(ζ : EuclideanSpace ℝ (Fin n)))
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (x - (ζ : EuclideanSpace ℝ (Fin n)))) x := by
    have hc := (hasStrictFDerivAt_norm_sq (x - (ζ : EuclideanSpace ℝ (Fin n)))).hasFDerivAt.comp
      x hshift
    simpa [Function.comp_def] using hc
  exact h1.rpow_const (Or.inl hB.ne')

private lemma invPoissonKernel_eq_mul_sq_rpow {n : ℕ} (ϑ : ℝ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (y : EuclideanSpace ℝ (Fin n)) :
    invPoissonKernel ϑ y ζ =
      poissonConst n ϑ *
        ((1 - ‖y‖ ^ 2) ^ (1 + 2 * ϑ) *
          (‖y - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ (-((n : ℝ) / 2 + ϑ))) := by
  rw [invPoissonKernel_apply, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _),
    ← Real.rpow_natCast ‖y - (ζ : EuclideanSpace ℝ (Fin n))‖ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 3
  push_cast
  ring

private lemma contDiffAt_one_sub_norm_sq_rpow {n : ℕ} (p : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y‖ ^ 2) ^ p) x := by
  have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2) :=
    contDiff_const.sub ((contDiff_id (𝕜 := ℝ)).norm_sq ℝ)
  exact (Real.contDiffAt_rpow_const (Or.inl (one_sub_norm_sq_pos hx).ne')).comp x h1.contDiffAt

private lemma contDiffAt_norm_sub_sq_rpow {n : ℕ} (q : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦
      (‖y - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ q) x := by
  have hB : 0 < ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_sphere_pos hx ζ)
  have h1 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦
      ‖y - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2) :=
    ((contDiff_id (𝕜 := ℝ)).sub contDiff_const).norm_sq ℝ
  exact (Real.contDiffAt_rpow_const (Or.inl hB.ne')).comp x h1.contDiffAt

/-- Coordinate partial derivative of the invariant Poisson kernel `P_ϑ(x, ζ)` for
`x ∈ Metric.ball 0 1`. -/
theorem fderiv_invPoissonKernel_single {n : ℕ} (ϑ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (k : Fin n) :
    fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) x (EuclideanSpace.single k 1) =
      -2 * (1 + 2 * ϑ) * poissonConst n ϑ *
          ((1 - ‖x‖ ^ 2) ^ (2 * ϑ) * x k *
            ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ 2 /
            ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ + 2)) -
        ((n : ℝ) + 2 * ϑ) * poissonConst n ϑ *
          ((1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ) *
            (x k - (ζ : EuclideanSpace ℝ (Fin n)) k) /
            ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + 2 * ϑ + 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  set A : ℝ := 1 - ‖x‖ ^ 2
  set d : ℝ := ‖x - (ζ : E)‖
  set B : ℝ := d ^ 2
  set p : ℝ := 1 + 2 * ϑ
  set q : ℝ := -((n : ℝ) / 2 + ϑ)
  have hd_pos : 0 < d := norm_sub_sphere_pos hx ζ
  have hd1 := hasFDerivAt_one_sub_norm_sq_rpow p hx
  have hd2 := hasFDerivAt_norm_sub_sq_rpow q hx ζ
  have hprod : HasFDerivAt (fun y : E ↦ invPoissonKernel ϑ y ζ)
      (poissonConst n ϑ •
        ((1 - ‖x‖ ^ 2) ^ p •
            ((q * (‖x - (ζ : E)‖ ^ 2) ^ (q - 1)) • ((2 : ℕ) • innerSL ℝ (x - (ζ : E)))) +
          (‖x - (ζ : E)‖ ^ 2) ^ q •
            ((p * (1 - ‖x‖ ^ 2) ^ (p - 1)) • (-((2 : ℕ) • innerSL ℝ x))))) x := by
    convert (hd1.mul hd2).const_mul (poissonConst n ϑ) using 1
    ext y
    exact invPoissonKernel_eq_mul_sq_rpow ϑ ζ y
  rw [hprod.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, neg_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, WithLp.ofLp_sub, Pi.sub_apply, starRingEnd_apply,
    star_trivial, smul_eq_mul]
  have hp1 : p - 1 = 2 * ϑ := by dsimp only [p]; ring
  have hBq : B ^ q = d ^ 2 / d ^ ((n : ℝ) + 2 * ϑ + 2) := by
    have hpow : d ^ ((n : ℝ) + 2 * ϑ + 2) = d ^ 2 * d ^ ((n : ℝ) + 2 * ϑ) := by
      rw [← Real.rpow_natCast d 2, ← Real.rpow_add hd_pos]
      congr 1
      push_cast
      ring
    dsimp only [B, q]
    rw [hpow]
    conv_lhs => rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd_pos.le]
    rw [show ((2 : ℕ) : ℝ) * -((n : ℝ) / 2 + ϑ) = -((n : ℝ) + 2 * ϑ) by push_cast; ring,
      Real.rpow_neg hd_pos.le, inv_eq_one_div]
    field_simp [(sq_pos_of_pos hd_pos).ne', (Real.rpow_pos_of_pos hd_pos _).ne']
  have hBq1 : B ^ (q - 1) = 1 / d ^ ((n : ℝ) + 2 * ϑ + 2) := by
    dsimp only [B, q]
    rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd_pos.le,
      show ((2 : ℕ) : ℝ) * (-((n : ℝ) / 2 + ϑ) - 1) = -((n : ℝ) + 2 * ϑ + 2) by push_cast; ring,
      Real.rpow_neg hd_pos.le, inv_eq_one_div]
  rw [hp1, hBq, hBq1]
  have hq_eq : q = -((n : ℝ) + 2 * ϑ) / 2 := by dsimp only [q]; ring
  have hA_def : 1 - ‖x‖ ^ 2 = A := rfl
  have hB_def : d ^ 2 = B := rfl
  rw [hq_eq, hA_def, hB_def]
  ring

/-- For every `ζ : Metric.sphere 0 1`, the invariant Poisson kernel `y ↦ invPoissonKernel ϑ y ζ`
is `Δ_ϑ`-harmonic on `Metric.ball 0 1`. -/
theorem invLaplacian_invPoissonKernel_eq_zero {n : ℕ} (ϑ : ℝ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ (fun y ↦ invPoissonKernel ϑ y ζ) x = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  set A : ℝ := 1 - ‖x‖ ^ 2
  set B : ℝ := ‖x - (ζ : E)‖ ^ 2
  set p : ℝ := 1 + 2 * ϑ
  set q : ℝ := -((n : ℝ) / 2 + ϑ)
  have hA_pos : 0 < A := one_sub_norm_sq_pos hx
  have hB_pos : 0 < B := sq_pos_of_pos (norm_sub_sphere_pos hx ζ)
  let f : E → ℝ := fun y ↦ (1 - ‖y‖ ^ 2) ^ p
  let g : E → ℝ := fun y ↦ (‖y - (ζ : E)‖ ^ 2) ^ q
  have hfn : (fun y : E ↦ invPoissonKernel ϑ y ζ) = poissonConst n ϑ • fun y : E ↦ f y * g y := by
    ext y
    exact invPoissonKernel_eq_mul_sq_rpow ϑ ζ y
  have hf_cd : ContDiffAt ℝ 2 f x := contDiffAt_one_sub_norm_sq_rpow p hx
  have hg_cd : ContDiffAt ℝ 2 g x := contDiffAt_norm_sub_sq_rpow q hx ζ
  rw [hfn, invLaplacian_const_smul ϑ (poissonConst n ϑ) (hf_cd.mul hg_cd) hx, mul_eq_zero]
  right
  change invLaplacian ϑ (f * g) x = 0
  rw [invLaplacian_eq_laplacian ϑ (f * g) hx]
  have hfg_mul : (f * g) = fun y : E ↦ f y * g y := rfl
  have hfdf : fderiv ℝ f x = (p * A ^ (p - 1)) • (-(2 • innerSL ℝ x)) :=
    (hasFDerivAt_one_sub_norm_sq_rpow p hx).fderiv
  have hfdg : fderiv ℝ g x = (q * B ^ (q - 1)) • (2 • innerSL ℝ (x - (ζ : E))) :=
    (hasFDerivAt_norm_sub_sq_rpow q hx ζ).fderiv
  have hgrad_f : ∇ f x = (-2 * p * A ^ (p - 1)) • x := by
    apply (InnerProductSpace.toDual ℝ E).injective
    ext v
    rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hfdf]
    simp
    ring
  have hgrad_g : ∇ g x = (2 * q * B ^ (q - 1)) • (x - (ζ : E)) := by
    apply (InnerProductSpace.toDual ℝ E).injective
    ext v
    rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hfdg]
    simp
    ring
  have hinner_x : ⟪x, x - (ζ : E)⟫ = (B - A) / 2 := by
    have hB_eq := norm_sub_sphere_sq_eq x ζ
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    dsimp only [A, B]
    linarith [hB_eq]
  have hlap_f :
      Δ f x = 4 * p * (p - 1) * (1 - A) * A ^ (p - 2) - 2 * (n : ℝ) * p * A ^ (p - 1) := by
    have hq₁ : ContDiffAt ℝ 2 (fun y : E ↦ 1 - ‖y‖ ^ 2) x :=
      (contDiff_const.sub ((contDiff_id (𝕜 := ℝ)).norm_sq ℝ)).contDiffAt
    have hF₁ : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ p) A :=
      Real.contDiffAt_rpow_const (Or.inl hA_pos.ne')
    have hcomp := ContDiffAt.laplacian_comp (q := fun y : E ↦ 1 - ‖y‖ ^ 2) hF₁ hq₁
    have hgrad_q1 : ‖∇ (fun y : E ↦ 1 - ‖y‖ ^ 2) x‖ ^ 2 = 4 * (1 - A) := by
      have hgq1 : ∇ (fun y : E ↦ 1 - ‖y‖ ^ 2) x = (-2 : ℝ) • x := by
        apply (InnerProductSpace.toDual ℝ E).injective
        ext v
        rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left,
          ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub (1 : ℝ)).fderiv]
        simp
      rw [hgq1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos, mul_pow,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
      dsimp only [A]
      ring
    have hlap_q1 : Δ (fun y : E ↦ (1 : ℝ) - ‖y‖ ^ 2) x = -2 * (n : ℝ) := by
      have hsub_comp := ContDiffAt.laplacian_comp (q := fun y : E ↦ ‖y‖ ^ 2) (x := x)
        ((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contDiffAt
        (((contDiff_id (𝕜 := ℝ)).norm_sq ℝ).contDiffAt)
      have hd1 : deriv (fun t : ℝ ↦ 1 - t) = fun _ ↦ (-1 : ℝ) := by
        ext t
        simp
      have hd2 : deriv (deriv (fun t : ℝ ↦ 1 - t)) (‖x‖ ^ 2) = 0 := by
        rw [hd1, deriv_const]
      change Δ ((fun t : ℝ ↦ 1 - t) ∘ fun y : E ↦ ‖y‖ ^ 2) x = _ at hsub_comp
      change Δ ((fun t : ℝ ↦ 1 - t) ∘ fun y : E ↦ ‖y‖ ^ 2) x = _
      rw [hsub_comp]
      dsimp only [id_eq]
      rw [hd2, hd1, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
      ring
    have hd1_F1 : deriv (fun t : ℝ ↦ t ^ p) =ᶠ[𝓝 A] fun t : ℝ ↦ p * t ^ (p - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hA_pos] with t ht using
        (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')).deriv
    have hd2_F1 : deriv (deriv (fun t : ℝ ↦ t ^ p)) A = p * (p - 1) * A ^ (p - 2) := by
      rw [hd1_F1.deriv_eq,
        (((Real.hasDerivAt_rpow_const (Or.inl hA_pos.ne')).const_mul p)).deriv,
        show p - 1 - 1 = p - 2 by ring]
      ring
    change Δ ((fun t : ℝ ↦ t ^ p) ∘ fun y : E ↦ 1 - ‖y‖ ^ 2) x = _
    rw [hcomp, hd2_F1, hd1_F1.self_of_nhds, hgrad_q1, hlap_q1]
    ring
  have hlap_g : Δ g x = 4 * q * (q - 1) * B ^ (q - 1) + 2 * (n : ℝ) * q * B ^ (q - 1) := by
    have hq₂ : ContDiffAt ℝ 2 (fun y : E ↦ ‖y - (ζ : E)‖ ^ 2) x :=
      (((contDiff_id (𝕜 := ℝ)).sub contDiff_const).norm_sq ℝ).contDiffAt
    have hF₂ : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ q) B :=
      Real.contDiffAt_rpow_const (Or.inl hB_pos.ne')
    have hcomp := ContDiffAt.laplacian_comp (q := fun y : E ↦ ‖y - (ζ : E)‖ ^ 2) hF₂ hq₂
    have hgrad_q2 : ‖∇ (fun y : E ↦ ‖y - (ζ : E)‖ ^ 2) x‖ ^ 2 = 4 * B := by
      have hgq2 : ∇ (fun y : E ↦ ‖y - (ζ : E)‖ ^ 2) x = (2 : ℝ) • (x - (ζ : E)) := by
        apply (InnerProductSpace.toDual ℝ E).injective
        ext v
        have hshift : HasFDerivAt (fun y : E ↦ y - (ζ : E)) (ContinuousLinearMap.id ℝ E) x := by
          simpa [sub_eq_add_neg] using (hasFDerivAt_id x).add_const (-(ζ : E))
        have hcomp_q2 := (hasStrictFDerivAt_norm_sq (x - (ζ : E))).hasFDerivAt.comp x hshift
        change HasFDerivAt (fun y : E ↦ ‖y - (ζ : E)‖ ^ 2) _ x at hcomp_q2
        rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hcomp_q2.fderiv]
        simp
      rw [hgq2, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, mul_pow,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hlap_q2 : Δ (fun y : E ↦ ‖y - (ζ : E)‖ ^ 2) x = 2 * (n : ℝ) := by
      have htr : (fun y : E ↦ ‖y - (ζ : E)‖ ^ 2) =
          fun y : E ↦ (fun z : E ↦ ‖z‖ ^ 2) (y + (-(ζ : E))) := by
        ext y
        rw [← sub_eq_add_neg]
      rw [htr, congrFun (TauCeti.laplacian_comp_add_right (fun z : E ↦ ‖z‖ ^ 2) (-(ζ : E))) x,
        TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    have hd1_F2 : deriv (fun t : ℝ ↦ t ^ q) =ᶠ[𝓝 B] fun t : ℝ ↦ q * t ^ (q - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hB_pos] with t ht using
        (Real.hasDerivAt_rpow_const (Or.inl (Set.mem_Ioi.mp ht).ne')).deriv
    have hd2_F2 : deriv (deriv (fun t : ℝ ↦ t ^ q)) B = q * (q - 1) * B ^ (q - 2) := by
      rw [hd1_F2.deriv_eq,
        (((Real.hasDerivAt_rpow_const (Or.inl hB_pos.ne')).const_mul q)).deriv,
        show q - 1 - 1 = q - 2 by ring]
      ring
    have hB_pow : B ^ (q - 2) * B = B ^ (q - 1) := by
      rw [← Real.rpow_add_one hB_pos.ne']
      congr 1
      ring
    change Δ ((fun t : ℝ ↦ t ^ q) ∘ fun y : E ↦ ‖y - (ζ : E)‖ ^ 2) x = _
    rw [hcomp, hd2_F2, hd1_F2.self_of_nhds, hgrad_q2, hlap_q2]
    linear_combination 4 * q * (q - 1) * hB_pow
  have hlap_fg : Δ (f * g) x = f x * Δ g x + 2 * ⟪∇ f x, ∇ g x⟫ + g x * Δ f x := by
    rw [hfg_mul, hf_cd.laplacian_fun_mul hg_cd]
  have hfd_fg : fderiv ℝ (f * g) x x =
      -2 * p * (1 - A) * A ^ (p - 1) * B ^ q + q * (B - A) * A ^ p * B ^ (q - 1) := by
    rw [hfg_mul, fderiv_fun_mul (hf_cd.differentiableAt two_ne_zero)
      (hg_cd.differentiableAt two_ne_zero)]
    simp only [add_apply, smul_apply, neg_apply, hfdf, hfdg, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, real_inner_self_eq_norm_sq, smul_eq_mul]
    rw [real_inner_comm, hinner_x]
    have hfx : f x = A ^ p := rfl
    have hgx : g x = B ^ q := rfl
    have hnormx : ‖x‖ ^ 2 = 1 - A := by dsimp only [A]; ring
    rw [hfx, hgx, hnormx]
    ring
  rw [hlap_fg, hfd_fg, hgrad_f, hgrad_g, real_inner_smul_left, real_inner_smul_right, hinner_x,
    hlap_f, hlap_g]
  change (1 - ‖x‖ ^ 2) *
    (((1 - ‖x‖ ^ 2) / 4) *
      (A ^ p * (4 * q * (q - 1) * B ^ (q - 1) + 2 * (n : ℝ) * q * B ^ (q - 1)) +
        2 * (-2 * p * A ^ (p - 1) * (2 * q * B ^ (q - 1) * ((B - A) / 2))) +
        B ^ q * (4 * p * (p - 1) * (1 - A) * A ^ (p - 2) - 2 * (n : ℝ) * p * A ^ (p - 1))) +
      ϑ * (-2 * p * (1 - A) * A ^ (p - 1) * B ^ q + q * (B - A) * A ^ p * B ^ (q - 1)) +
      ϑ * ((n : ℝ) / 2 - 1 - ϑ) * (A ^ p * B ^ q)) = 0
  have h1x : 1 - ‖x‖ ^ 2 = A := rfl
  have hAp2 : A * A ^ (p - 2) = A ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hA_pos.ne']
    congr 1
    ring
  have hAp1 : A * A ^ (p - 1) = A ^ p := by
    rw [mul_comm, ← Real.rpow_add_one hA_pos.ne']
    congr 1
    ring
  have hBq1 : B * B ^ (q - 1) = B ^ q := by
    rw [mul_comm, ← Real.rpow_add_one hB_pos.ne']
    congr 1
    ring
  rw [h1x]
  suffices hinner_zero :
      (A / 4) *
        (A ^ p * (4 * q * (q - 1) * B ^ (q - 1) + 2 * (n : ℝ) * q * B ^ (q - 1)) +
          2 * (-2 * p * A ^ (p - 1) * (2 * q * B ^ (q - 1) * ((B - A) / 2))) +
          B ^ q * (4 * p * (p - 1) * (1 - A) * A ^ (p - 2) - 2 * (n : ℝ) * p * A ^ (p - 1))) +
        ϑ * (-2 * p * (1 - A) * A ^ (p - 1) * B ^ q + q * (B - A) * A ^ p * B ^ (q - 1)) +
        ϑ * ((n : ℝ) / 2 - 1 - ϑ) * (A ^ p * B ^ q) = 0 by
    rw [hinner_zero, mul_zero]
  have hp_eq : p = 1 + 2 * ϑ := rfl
  have hq_eq : q = -((n : ℝ) / 2 + ϑ) := rfl
  linear_combination
    (p * (p - 1) * (1 - A) * B ^ q) * hAp2 +
    ((-p * q * (B - A) * B ^ (q - 1)) - (n : ℝ) / 2 * p * B ^ q) * hAp1 +
    ((-p * q + ϑ * q) * A ^ p) * hBq1 +
    ((p * (1 - A) * A ^ (p - 1) - (q + (n : ℝ) / 2) * A ^ p) * B ^ q) * hp_eq +
    ((q * A * B ^ (q - 1) - (1 + ϑ) * B ^ q) * A ^ p) * hq_eq

/-! ### Invariant Poisson integral and extension to the closed ball -/

/-- The invariant Poisson integral `𝒫_ϑ[φ](x) = ∫_{𝕊ⁿ⁻¹} P_ϑ(x, ζ) φ(ζ) dσ(ζ)`. -/
noncomputable def invPoissonIntegral {n : ℕ} (ϑ : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    invPoissonKernel ϑ x ζ * φ ζ
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

theorem invPoissonIntegral_def {n : ℕ} (ϑ : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    invPoissonIntegral ϑ φ = fun x ↦
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        invPoissonKernel ϑ x ζ * φ ζ
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rfl

@[simp]
theorem invPoissonIntegral_apply {n : ℕ} (ϑ : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invPoissonIntegral ϑ φ x =
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        invPoissonKernel ϑ x ζ * φ ζ
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rfl

/-- Extension of `invPoissonIntegral ϑ φ` to the closed unit ball taking boundary values `φ` on
the unit sphere `Metric.sphere 0 1`. -/
noncomputable def invPoissonExtension {n : ℕ} (ϑ : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if hx : ‖x‖ = 1 then φ ⟨x, Metric.mem_sphere.mpr (by simpa using hx)⟩
    else invPoissonIntegral ϑ φ x

/-- On the open unit ball `Metric.ball 0 1`, `invPoissonExtension ϑ φ` agrees with
`invPoissonIntegral ϑ φ`. -/
theorem invPoissonExtension_eq_of_mem_ball {n : ℕ} (ϑ : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    invPoissonExtension ϑ φ x = invPoissonIntegral ϑ φ x := by
  have hx1 : ‖x‖ ≠ 1 := ne_of_lt (by simpa using hx)
  classical
  simp [invPoissonExtension, hx1]

/-- On the unit sphere `Metric.sphere 0 1`, `invPoissonExtension ϑ φ` agrees with `φ`. -/
@[simp]
theorem invPoissonExtension_eq_on_sphere {n : ℕ} (ϑ : ℝ)
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    invPoissonExtension ϑ φ ζ = φ ζ := by
  have hζ : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  classical
  simp [invPoissonExtension, hζ]

/-- Orthogonal invariance of the invariant Poisson integral `𝒫_ϑ[φ](T x) = 𝒫_ϑ[φ ∘ T](x)`. -/
theorem invPoissonIntegral_comp_linearIsometryEquiv {n : ℕ} (ϑ : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invPoissonIntegral ϑ φ (T x) =
      invPoissonIntegral ϑ (φ ∘ Subtype.map T (fun y hy ↦ by simpa using hy)) x := by
  let E := EuclideanSpace ℝ (Fin n)
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map T (fun y hy ↦ by simpa using hy)
  let gInv : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map T.symm (fun y hy ↦ by simpa using hy)
  let e : Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : E) 1 :=
    { toFun := g
      invFun := gInv
      left_inv := fun ζ ↦ by ext; simp [g, gInv]
      right_inv := fun ζ ↦ by ext; simp [g, gInv]
      measurable_toFun := T.continuous.measurable.subtype_map (fun y hy ↦ by simpa using hy)
      measurable_invFun :=
        T.symm.continuous.measurable.subtype_map (fun y hy ↦ by simpa using hy) }
  have hmp : MeasurePreserving e
      (TauCeti.Probability.uniformSphereMeasure E)
      (TauCeti.Probability.uniformSphereMeasure E) :=
    ⟨e.measurable, T.map_uniformSphereMeasure⟩
  rw [invPoissonIntegral_apply, ← hmp.integral_comp']
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  simp only [Function.comp_apply]
  rw [← invPoissonKernel_comp_linearIsometryEquiv ϑ T x ζ]
  rfl

private def poissonProdDomain (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | ‖p.1‖ < 1 ∧ p.1 ≠ p.2}

private noncomputable def poissonProdKernel {n : ℕ} (ϑ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  poissonConst n ϑ *
    ((1 - ‖p.1‖ ^ 2) ^ (1 + 2 * ϑ) / ‖p.1 - p.2‖ ^ ((n : ℝ) + 2 * ϑ))

private lemma isOpen_poissonProdDomain (n : ℕ) : IsOpen (poissonProdDomain n) :=
  (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_ne_fun continuous_fst continuous_snd)

private lemma mem_poissonProdDomain {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (x, (ζ : EuclideanSpace ℝ (Fin n))) ∈ poissonProdDomain n := by
  refine ⟨by simpa using hx, fun h ↦ ?_⟩
  dsimp at h
  have hx1 : ‖x‖ < 1 := by simpa using hx
  have hζ1 : ‖(ζ : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  rw [h, hζ1] at hx1
  linarith

private lemma contDiffOn_poissonProdKernel_nat {n : ℕ} (ϑ : ℝ) (k : ℕ) :
    ContDiffOn ℝ k (poissonProdKernel (n := n) ϑ) (poissonProdDomain n) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hA_cd : ContDiff ℝ k (fun p : E × E ↦ 1 - ‖p.1‖ ^ 2) :=
    contDiff_const.sub ((contDiff_fst (𝕜 := ℝ)).norm_sq ℝ)
  have hB_cd : ContDiff ℝ k (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) :=
    ((contDiff_fst (𝕜 := ℝ)).sub contDiff_snd).norm_sq ℝ
  have h1 : ContDiffOn ℝ k (fun p : E × E ↦ (1 - ‖p.1‖ ^ 2) ^ (1 + 2 * ϑ))
      (poissonProdDomain n) := by
    intro p hp
    have hp1 : ‖p.1‖ < 1 := hp.1
    have hsq : ‖p.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg p.1]
    have hne : 1 - ‖p.1‖ ^ 2 ≠ 0 := by linarith
    exact ((Real.contDiffAt_rpow_const (Or.inl hne)).comp p hA_cd.contDiffAt).contDiffWithinAt
  have h2 : ContDiffOn ℝ k (fun p : E × E ↦ (‖p.1 - p.2‖ ^ 2) ^ (-((n : ℝ) / 2 + ϑ)))
      (poissonProdDomain n) := by
    intro p hp
    have hne : ‖p.1 - p.2‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_sub_pos_iff.mpr hp.2)).ne'
    exact ((Real.contDiffAt_rpow_const (Or.inl hne)).comp p hB_cd.contDiffAt).contDiffWithinAt
  refine ((contDiffOn_const (c := poissonConst n ϑ)).mul (h1.mul h2)).congr fun p _ ↦ ?_
  dsimp only [poissonProdKernel]
  rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_natCast ‖p.1 - p.2‖ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  congr 3
  push_cast
  ring

private lemma contDiffOn_poissonProdKernel {n : ℕ} (ϑ : ℝ) {m : ℕ∞} :
    ContDiffOn ℝ m (poissonProdKernel (n := n) ϑ) (poissonProdDomain n) := by
  cases m with
  | top => exact contDiffOn_infty.mpr (contDiffOn_poissonProdKernel_nat ϑ)
  | coe k => exact contDiffOn_poissonProdKernel_nat ϑ k

/-- **Smoothness of the invariant Poisson integral**: for continuous boundary data `φ`,
`invPoissonIntegral ϑ φ` is `C^m` on `Metric.ball 0 1` for every smoothness order `m : ℕ∞`. -/
theorem contDiffOn_invPoissonIntegral {n : ℕ} (ϑ : ℝ)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Continuous φ)
    {m : ℕ∞} :
    ContDiffOn ℝ m (invPoissonIntegral ϑ φ) (Metric.ball 0 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hφ_int : Integrable φ μ :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := m) hφ_int
    continuous_subtype_val (isOpen_poissonProdDomain n)
    (contDiffOn_poissonProdKernel (n := n) (m := m) ϑ)
    (fun x hx ζ ↦ mem_poissonProdDomain hx ζ)
  exact hcd.congr fun x _ ↦ by
    simp only [invPoissonIntegral_apply, smul_eq_mul, mul_comm, poissonProdKernel,
      invPoissonKernel_apply]
    rfl

/-- Differentiation under the integral sign for `invPoissonIntegral ϑ φ` on `Metric.ball 0 1`. -/
theorem fderiv_invPoissonIntegral_apply {n : ℕ} (ϑ : ℝ)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Continuous φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (invPoissonIntegral ϑ φ) x v =
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) x v * φ ζ
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  have hφ_int : Integrable φ μ :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK1 : ContDiffOn ℝ 1 (poissonProdKernel (n := n) ϑ) (poissonProdDomain n) :=
    contDiffOn_poissonProdKernel (n := n) (m := 1) ϑ
  have hd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hφ_int continuous_subtype_val
    (isOpen_poissonProdDomain n) hK1 (mem_poissonProdDomain hx)
  have hfun : invPoissonIntegral ϑ φ =
      fun y : E ↦ ∫ ζ : Metric.sphere (0 : E) 1, φ ζ • poissonProdKernel ϑ (y, (ζ : E)) ∂μ := by
    ext y
    simp only [invPoissonIntegral_apply, smul_eq_mul, mul_comm, poissonProdKernel,
      invPoissonKernel_apply]
    rfl
  have hint : Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦
      φ ζ • fderiv ℝ (fun y ↦ poissonProdKernel ϑ (y, (ζ : E))) x) μ :=
    TauCeti.integrable_smul_of_continuousOn hφ_int continuous_subtype_val
      (hK1.fderiv_partial_of_isOpen (m := 0) (isOpen_poissonProdDomain n)).continuousOn
      (mem_poissonProdDomain hx)
  rw [hfun, hd.fderiv, ContinuousLinearMap.integral_apply hint v]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
    poissonProdKernel, invPoissonKernel_apply]
  rfl

/-- For continuous boundary data `φ`, the invariant Poisson integral `invPoissonIntegral ϑ φ`
is `Δ_ϑ`-harmonic on `Metric.ball 0 1`. -/
theorem invLaplacian_invPoissonIntegral_eq_zero {n : ℕ} (ϑ : ℝ)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hφ : Continuous φ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    invLaplacian ϑ (invPoissonIntegral ϑ φ) x = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hφ_int : Integrable φ μ :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW : IsOpen (poissonProdDomain n) := isOpen_poissonProdDomain n
  have hK2 : ContDiffOn ℝ 2 (poissonProdKernel (n := n) ϑ) (poissonProdDomain n) :=
    contDiffOn_poissonProdKernel (n := n) (m := 2) ϑ
  have hK1 : ContDiffOn ℝ 1 (poissonProdKernel (n := n) ϑ) (poissonProdDomain n) :=
    contDiffOn_poissonProdKernel (n := n) (m := 1) ϑ
  have hD1_partial : ContDiffOn ℝ 1
      (fun p : E × E ↦ fderiv ℝ (fun y ↦ poissonProdKernel ϑ (y, p.2)) p.1)
      (poissonProdDomain n) :=
    hK2.fderiv_partial_of_isOpen (m := 1) hW
  have hint_coord : ∀ i : Fin n, Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b i)) x (b i) * φ ζ) μ := by
    intro i
    let F_i : E × E → ℝ := fun p ↦ fderiv ℝ (fun y ↦ poissonProdKernel ϑ (y, p.2)) p.1 (b i)
    have hFi_cd : ContDiffOn ℝ 1 F_i (poissonProdDomain n) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp_contDiffOn hD1_partial
    have hint_i := TauCeti.integrable_smul_of_continuousOn hφ_int continuous_subtype_val
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp_continuousOn
        (hFi_cd.fderiv_partial_of_isOpen (m := 0) hW).continuousOn)
      (mem_poissonProdDomain hx)
    refine hint_i.congr (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp only [F_i, Function.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, mul_comm,
      poissonProdKernel, invPoissonKernel_apply]
    rfl
  have hlap_int : Δ (invPoissonIntegral ϑ φ) x =
      ∫ ζ : Metric.sphere (0 : E) 1,
        Δ (fun z ↦ invPoissonKernel ϑ z ζ) x * φ ζ ∂μ := by
    have hcd_all : ContDiffOn ℝ 2 (invPoissonIntegral ϑ φ) (Metric.ball 0 1) :=
      contDiffOn_invPoissonIntegral ϑ hφ
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (invPoissonIntegral ϑ φ)) x :=
      ((hcd_all.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_diff]
    have hterm : ∀ i : Fin n,
        fderiv ℝ (fun y ↦ fderiv ℝ (invPoissonIntegral ϑ φ) y (b i)) x (b i) =
          ∫ ζ : Metric.sphere (0 : E) 1,
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b i)) x (b i) *
              φ ζ ∂μ := by
      intro i
      let F_i : E × E → ℝ := fun p ↦ fderiv ℝ (fun y ↦ poissonProdKernel ϑ (y, p.2)) p.1 (b i)
      have hFi_cd : ContDiffOn ℝ 1 F_i (poissonProdDomain n) :=
        (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp_contDiffOn hD1_partial
      have hd2 := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hφ_int continuous_subtype_val
        hW hFi_cd (mem_poissonProdDomain hx)
      have hev : (fun y ↦ fderiv ℝ (invPoissonIntegral ϑ φ) y (b i)) =ᶠ[𝓝 x]
          fun y ↦ ∫ ζ : Metric.sphere (0 : E) 1, φ ζ • F_i (y, (ζ : E)) ∂μ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        rw [fderiv_invPoissonIntegral_apply ϑ hφ hy (b i)]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
        simp only [F_i, smul_eq_mul, mul_comm, poissonProdKernel, invPoissonKernel_apply]
      have hint2 : Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦
          φ ζ • fderiv ℝ (fun y ↦ F_i (y, (ζ : E))) x) μ :=
        TauCeti.integrable_smul_of_continuousOn hφ_int continuous_subtype_val
          (hFi_cd.fderiv_partial_of_isOpen (m := 0) hW).continuousOn (mem_poissonProdDomain hx)
      rw [hev.fderiv_eq, hd2.fderiv, ContinuousLinearMap.integral_apply hint2 (b i)]
      simp only [F_i, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
        poissonProdKernel, invPoissonKernel_apply]
      rfl
    simp_rw [hterm]
    have hsum_int_eq : ∀ s : Finset (Fin n),
        ∑ i ∈ s, ∫ ζ : Metric.sphere (0 : E) 1,
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b i)) x (b i) * φ ζ ∂μ =
        ∫ ζ : Metric.sphere (0 : E) 1,
          ∑ i ∈ s,
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b i)) x (b i) *
              φ ζ ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hint_s : Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦
            ∑ i ∈ s,
              fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b i)) x (b i) *
                φ ζ) μ := by
          clear ha ih
          induction s using Finset.induction_on with
          | empty => simp
          | @insert c s' hc ihs =>
            have heq_ins : (fun ζ : Metric.sphere (0 : E) 1 ↦
                ∑ i ∈ insert c s',
                  fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b i)) x (b i) *
                    φ ζ) =
                fun ζ : Metric.sphere (0 : E) 1 ↦
                  fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b c)) x (b c) *
                    φ ζ +
                    ∑ i ∈ s',
                      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b i)) x (b i) *
                        φ ζ := by
              ext ζ
              exact Finset.sum_insert hc
            rw [heq_ins]
            exact (hint_coord c).add ihs
        rw [Finset.sum_insert ha, ih,
          ← MeasureTheory.integral_add (hint_coord a) hint_s]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
        dsimp only
        rw [Finset.sum_insert ha]
    rw [hsum_int_eq Finset.univ]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    dsimp only
    have hfd_ζ : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ)) x := by
      have hcd_ζ : ContDiffOn ℝ 2 (fun z ↦ invPoissonKernel ϑ z ζ) (Metric.ball 0 1) :=
        (hK2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          fun z hz ↦ mem_poissonProdDomain hz ζ).congr fun _ _ ↦ rfl
      exact ((hcd_ζ.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_ζ, Finset.sum_mul]
  have hint_0 : Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦ invPoissonKernel ϑ x ζ * φ ζ) μ := by
    refine (TauCeti.integrable_smul_of_continuousOn hφ_int continuous_subtype_val
      hK1.continuousOn (mem_poissonProdDomain hx)).congr (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp only [smul_eq_mul, mul_comm, poissonProdKernel, invPoissonKernel_apply]
  have hint_1 : Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦
      fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) x x * φ ζ) μ := by
    refine (TauCeti.integrable_smul_of_continuousOn hφ_int continuous_subtype_val
      ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp_continuousOn
        (hK1.fderiv_partial_of_isOpen (m := 0) hW).continuousOn)
      (mem_poissonProdDomain hx)).congr (Filter.Eventually.of_forall fun ζ ↦ ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, mul_comm,
      poissonProdKernel, invPoissonKernel_apply]
  have hint_2 : Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦
      Δ (fun z ↦ invPoissonKernel ϑ z ζ) x * φ ζ) μ := by
    have hsum_int : ∀ s : Finset (Fin n), Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦
        (∑ i ∈ s, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b i)) x (b i)) *
          φ ζ) μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hstep_eq : (fun ζ : Metric.sphere (0 : E) 1 ↦
            (∑ i ∈ insert a s,
              fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b i)) x (b i)) *
              φ ζ) =
            fun ζ : Metric.sphere (0 : E) 1 ↦
              fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b a)) x (b a) * φ ζ +
                (∑ i ∈ s,
                  fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ) y (b i)) x (b i)) *
                  φ ζ := by
          ext ζ
          rw [Finset.sum_insert ha, add_mul]
        rw [hstep_eq]
        exact (hint_coord a).add ih
    refine (hsum_int Finset.univ).congr (Filter.Eventually.of_forall fun ζ ↦ ?_)
    have hfd_ζ : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ invPoissonKernel ϑ z ζ)) x := by
      have hcd_ζ : ContDiffOn ℝ 2 (fun z ↦ invPoissonKernel ϑ z ζ) (Metric.ball 0 1) :=
        (hK2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          fun z hz ↦ mem_poissonProdDomain hz ζ).congr fun _ _ ↦ rfl
      exact ((hcd_ζ.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hx)
    dsimp only
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_ζ]
  have hint_12 : Integrable (fun ζ : Metric.sphere (0 : E) 1 ↦
      ((1 - ‖x‖ ^ 2) / 4) * (Δ (fun z ↦ invPoissonKernel ϑ z ζ) x * φ ζ) +
        ϑ * (fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) x x * φ ζ)) μ :=
    (hint_2.const_mul _).add (hint_1.const_mul _)
  rw [invLaplacian_eq_laplacian ϑ (invPoissonIntegral ϑ φ) hx, hlap_int,
    fderiv_invPoissonIntegral_apply ϑ hφ hx x, invPoissonIntegral_apply]
  change (1 - ‖x‖ ^ 2) *
    (((1 - ‖x‖ ^ 2) / 4) *
        (∫ ζ : Metric.sphere (0 : E) 1, Δ (fun z ↦ invPoissonKernel ϑ z ζ) x * φ ζ ∂μ) +
      ϑ * (∫ ζ : Metric.sphere (0 : E) 1, fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) x x * φ ζ ∂μ) +
      ϑ * ((n : ℝ) / 2 - 1 - ϑ) *
        (∫ ζ : Metric.sphere (0 : E) 1, invPoissonKernel ϑ x ζ * φ ζ ∂μ)) = 0
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (hint_2.const_mul _) (hint_1.const_mul _),
    ← MeasureTheory.integral_add hint_12 (hint_0.const_mul _),
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  have h0 := invLaplacian_invPoissonKernel_eq_zero ϑ ζ hx
  rw [invLaplacian_eq_laplacian ϑ (fun z ↦ invPoissonKernel ϑ z ζ) hx] at h0
  calc (1 - ‖x‖ ^ 2) *
        (((1 - ‖x‖ ^ 2) / 4) * (Δ (fun z ↦ invPoissonKernel ϑ z ζ) x * φ ζ) +
          ϑ * (fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) x x * φ ζ) +
          ϑ * ((n : ℝ) / 2 - 1 - ϑ) * (invPoissonKernel ϑ x ζ * φ ζ))
      = ((1 - ‖x‖ ^ 2) *
          (((1 - ‖x‖ ^ 2) / 4) * Δ (fun z ↦ invPoissonKernel ϑ z ζ) x +
            ϑ * fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) x x +
            ϑ * ((n : ℝ) / 2 - 1 - ϑ) * invPoissonKernel ϑ x ζ)) * φ ζ := by ring
    _ = 0 * φ ζ := by rw [h0]
    _ = 0 := zero_mul _

/-! ### Hypergeometric kernel integrals and uniform derivative bounds -/

/-- Spherical integral identity for the invariant Poisson kernel: for `2 ≤ n` and
`x ∈ Metric.ball 0 1`, `∫_{𝕊ⁿ⁻¹} P_ϑ(x, ζ) dσ(ζ) = c_{n,ϑ} ₂F₁(-ϑ, n/2 - 1 - ϑ; n/2; ‖x‖²)`. -/
theorem integral_invPoissonKernel {n : ℕ} (hn : 2 ≤ n) (ϑ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, invPoissonKernel ϑ x ζ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      poissonConst n ϑ *
        ordinaryHypergeometric (-ϑ) ((n : ℝ) / 2 - 1 - ϑ) ((n : ℝ) / 2) (‖x‖ ^ 2) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hA : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos hx
  have hnorm_sq_lt : |‖x‖ ^ 2| < 1 := by
    rw [abs_of_nonneg (sq_nonneg ‖x‖)]
    have hnorm : ‖x‖ < 1 := by simpa using hx
    nlinarith [norm_nonneg x]
  have hc_ne : ∀ m : ℕ, (n : ℝ) / 2 + m ≠ 0 := fun m ↦ by positivity
  have hrewrite : (fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      invPoissonKernel ϑ x ζ) =
      fun ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (poissonConst n ϑ * (1 - ‖x‖ ^ 2) ^ (1 + 2 * ϑ)) *
          ‖x - (ζ : EuclideanSpace ℝ (Fin n))‖ ^ (-2 * ((n : ℝ) / 2 + ϑ)) := by
    ext ζ
    rw [invPoissonKernel_apply, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), mul_assoc]
    congr 3
    ring
  rw [hrewrite, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_uniformSphereMeasure_rpow_norm_sub hn ((n : ℝ) / 2 + ϑ) hx,
    Real.ordinaryHypergeometric_euler_transform ((n : ℝ) / 2 + ϑ)
      ((n : ℝ) / 2 + ϑ - (n : ℝ) / 2 + 1) hc_ne hnorm_sq_lt]
  have hp1 : (n : ℝ) / 2 - ((n : ℝ) / 2 + ϑ) - ((n : ℝ) / 2 + ϑ - (n : ℝ) / 2 + 1) =
      -(1 + 2 * ϑ) := by ring
  have hp2 : (n : ℝ) / 2 - ((n : ℝ) / 2 + ϑ) = -ϑ := by ring
  have hp3 : (n : ℝ) / 2 - ((n : ℝ) / 2 + ϑ - (n : ℝ) / 2 + 1) = (n : ℝ) / 2 - 1 - ϑ := by ring
  rw [hp1, hp2, hp3, ← mul_assoc, mul_assoc (poissonConst n ϑ), ← Real.rpow_add hA,
    add_neg_cancel, Real.rpow_zero, mul_one]

/-- Coefficient `C(n, ϑ) = (-2 ϑ (n - 2 - 2ϑ) / n) c_{n,ϑ}` appearing in the spherical integral of
`∂_{x_k} P_ϑ(x, ζ)`. -/
noncomputable def poissonDerivConst (n : ℕ) (ϑ : ℝ) : ℝ :=
  (-2 * ϑ * ((n : ℝ) - 2 - 2 * ϑ) / (n : ℝ)) * poissonConst n ϑ

theorem poissonDerivConst_def (n : ℕ) (ϑ : ℝ) :
    poissonDerivConst n ϑ =
      (-2 * ϑ * ((n : ℝ) - 2 - 2 * ϑ) / (n : ℝ)) * poissonConst n ϑ := by
  rfl

/-- Spherical integral identity for coordinate partial derivatives of `P_ϑ(x, ζ)`: for `2 ≤ n`,
`x ∈ Metric.ball 0 1`, and `k : Fin n`,
`∫_{𝕊ⁿ⁻¹} ∂_{x_k} P_ϑ(x, ζ) dσ(ζ) = C(n, ϑ) ₂F₁(1 - ϑ, n/2 - ϑ; n/2 + 1; ‖x‖²) x_k`. -/
theorem integral_fderiv_invPoissonKernel_single {n : ℕ} (hn : 2 ≤ n) (ϑ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) (k : Fin n) :
    ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) x (EuclideanSpace.single k 1)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) =
      poissonDerivConst n ϑ *
        ordinaryHypergeometric (1 - ϑ) ((n : ℝ) / 2 - ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2) * x k := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have h1 : fderiv ℝ (invPoissonIntegral ϑ (fun _ ↦ 1)) x (EuclideanSpace.single k 1) =
      ∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) x (EuclideanSpace.single k 1)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    simpa only [mul_one] using
      fderiv_invPoissonIntegral_apply ϑ (continuous_const (y := (1 : ℝ))) hx
        (EuclideanSpace.single k 1)
  have hev : invPoissonIntegral ϑ (fun _ ↦ 1) =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin n) ↦
        poissonConst n ϑ *
          ordinaryHypergeometric (-ϑ) ((n : ℝ) / 2 - 1 - ϑ) ((n : ℝ) / 2) (‖y‖ ^ 2) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    simpa [invPoissonIntegral_apply] using integral_invPoissonKernel hn ϑ hy
  have hc_ne : ∀ m : ℕ, (n : ℝ) / 2 + m ≠ 0 := fun m ↦ by positivity
  have hnorm_sq_lt : ‖‖x‖ ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]
    have hnorm : ‖x‖ < 1 := by simpa using hx
    nlinarith [norm_nonneg x]
  have hhg_deriv := hasDerivAt_ordinaryHypergeometric (-ϑ) ((n : ℝ) / 2 - 1 - ϑ) hc_ne hnorm_sq_lt
  have hcomp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        poissonConst n ϑ *
          ordinaryHypergeometric (-ϑ) ((n : ℝ) / 2 - 1 - ϑ) ((n : ℝ) / 2) (‖y‖ ^ 2))
      (poissonConst n ϑ •
        ((-ϑ * ((n : ℝ) / 2 - 1 - ϑ) / ((n : ℝ) / 2) *
            ordinaryHypergeometric (-ϑ + 1) ((n : ℝ) / 2 - 1 - ϑ + 1) ((n : ℝ) / 2 + 1)
              (‖x‖ ^ 2)) •
          ((2 : ℝ) • innerSL ℝ x))) x := by
    convert (hhg_deriv.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul
      (poissonConst n ϑ) using 1
    · rfl
    · congr 2
      rw [← Nat.cast_smul_eq_nsmul ℝ 2]
      norm_num
  rw [← h1, hev.fderiv_eq, hcomp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, smul_eq_mul]
  rw [show -ϑ + 1 = 1 - ϑ by ring, show (n : ℝ) / 2 - 1 - ϑ + 1 = (n : ℝ) / 2 - ϑ by ring,
    poissonDerivConst_def]
  field_simp [hn_ne]

private lemma ascPochhammer_eval_pos_of_pos {x : ℝ} (hx : 0 < x) (j : ℕ) :
    0 < (ascPochhammer ℝ j).eval x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma exists_ordinaryHypergeometric_le_one_sub_rpow_neg {n : ℕ} (hn : 2 ≤ n)
    {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t < 1 →
      0 ≤ ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) t ∧
      ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) t ≤
        C * (1 - t) ^ (-(2 * ϑ)) := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set a₁ : ℝ := (n : ℝ) / 2 + ϑ
  set b₁ : ℝ := 1 + ϑ
  set c : ℝ := (n : ℝ) / 2 + 1
  set d : ℝ := 2 * ϑ
  have ha₁ : 0 < a₁ := by dsimp only [a₁]; linarith
  have hb₁ : 0 < b₁ := by dsimp only [b₁]; linarith
  have hc : 0 < c := by dsimp only [c]; linarith
  have hd : 0 < d := by dsimp only [d]; linarith
  let r : ℕ → ℝ := fun j ↦
    ((ascPochhammer ℝ j).eval a₁ * (ascPochhammer ℝ j).eval b₁) /
      ((ascPochhammer ℝ j).eval c * (ascPochhammer ℝ j).eval d)
  have hr_pos : ∀ j : ℕ, 0 < r j := fun j ↦
    div_pos
      (mul_pos (ascPochhammer_eval_pos_of_pos ha₁ j) (ascPochhammer_eval_pos_of_pos hb₁ j))
      (mul_pos (ascPochhammer_eval_pos_of_pos hc j) (ascPochhammer_eval_pos_of_pos hd j))
  set δ : ℝ := min (min c d) 1
  have hδ : 0 < δ := lt_min (lt_min hc hd) zero_lt_one
  set K : ℝ := max (a₁ * b₁ - c * d) 0 / δ ^ 2
  have hK : 0 ≤ K := div_nonneg (le_max_right _ _) (sq_nonneg _)
  have hstep : ∀ i : ℕ, r (i + 1) ≤ r i * Real.exp (K * ((i + 1 : ℝ) ^ 2)⁻¹) := by
    intro i
    have hri : 0 < r i := hr_pos i
    have hci : c + (i : ℝ) ≠ 0 := by positivity
    have hdi : d + (i : ℝ) ≠ 0 := by positivity
    have hrec : r (i + 1) = r i * (((a₁ + i) * (b₁ + i)) / ((c + i) * (d + i))) := by
      dsimp only [r]
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval]
      field_simp [hci, hdi, (ascPochhammer_eval_pos_of_pos hc i).ne',
        (ascPochhammer_eval_pos_of_pos hd i).ne']
    have hab_cd : a₁ + b₁ = c + d := by dsimp only [a₁, b₁, c, d]; ring
    have hdiff : (a₁ + (i : ℝ)) * (b₁ + (i : ℝ)) - (c + (i : ℝ)) * (d + (i : ℝ)) =
        a₁ * b₁ - c * d := by
      linear_combination (i : ℝ) * hab_cd
    have hci_lo : δ * ((i : ℝ) + 1) ≤ c + (i : ℝ) := by
      have hδc : δ ≤ c := (min_le_left _ _).trans (min_le_left _ _)
      have hδ1 : δ ≤ 1 := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have hdi_lo : δ * ((i : ℝ) + 1) ≤ d + (i : ℝ) := by
      have hδd : δ ≤ d := (min_le_left _ _).trans (min_le_right _ _)
      have hδ1 : δ ≤ 1 := min_le_right _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    have hden_lo : δ ^ 2 * ((i : ℝ) + 1) ^ 2 ≤ (c + (i : ℝ)) * (d + (i : ℝ)) := by
      calc δ ^ 2 * ((i : ℝ) + 1) ^ 2 = (δ * ((i : ℝ) + 1)) * (δ * ((i : ℝ) + 1)) := by ring
        _ ≤ (c + (i : ℝ)) * (d + (i : ℝ)) :=
          mul_le_mul hci_lo hdi_lo (by positivity) (by positivity)
    have hratio_le : ((a₁ + (i : ℝ)) * (b₁ + (i : ℝ))) / ((c + (i : ℝ)) * (d + (i : ℝ))) ≤
        1 + K * ((i + 1 : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc (a₁ + (i : ℝ)) * (b₁ + (i : ℝ))
          = (c + (i : ℝ)) * (d + (i : ℝ)) + (a₁ * b₁ - c * d) := by linarith [hdiff]
        _ ≤ (c + (i : ℝ)) * (d + (i : ℝ)) + max (a₁ * b₁ - c * d) 0 := by
          gcongr
          exact le_max_left _ _
        _ = (c + (i : ℝ)) * (d + (i : ℝ)) +
            (K * ((i + 1 : ℝ) ^ 2)⁻¹) * (δ ^ 2 * ((i : ℝ) + 1) ^ 2) := by
          dsimp only [K]
          field_simp [hδ.ne', (show (i : ℝ) + 1 ≠ 0 by positivity)]
        _ ≤ (c + (i : ℝ)) * (d + (i : ℝ)) +
            (K * ((i + 1 : ℝ) ^ 2)⁻¹) * ((c + (i : ℝ)) * (d + (i : ℝ))) := by
          gcongr
        _ = (1 + K * ((i + 1 : ℝ) ^ 2)⁻¹) * ((c + (i : ℝ)) * (d + (i : ℝ))) := by ring
    rw [hrec]
    refine mul_le_mul_of_nonneg_left (hratio_le.trans ?_) hri.le
    linarith [Real.add_one_le_exp (K * ((i + 1 : ℝ) ^ 2)⁻¹)]
  have hsum_inv_sq : Summable (fun i : ℕ ↦ ((i + 1 : ℝ) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_rpow_inv (p := 2)).mpr one_lt_two
    rw [← summable_nat_add_iff 1] at h
    refine h.congr fun i ↦ ?_
    simp [Nat.cast_add]
  set C : ℝ := Real.exp (K * ∑' i : ℕ, ((i + 1 : ℝ) ^ 2)⁻¹)
  have hr_le : ∀ j : ℕ, r j ≤ C := by
    have hprod_le : ∀ j : ℕ, r j ≤ Real.exp (K * ∑ i ∈ range j, ((i + 1 : ℝ) ^ 2)⁻¹) := by
      intro j
      induction j with
      | zero => simp [r]
      | succ j ih =>
        calc r (j + 1) ≤ r j * Real.exp (K * ((j + 1 : ℝ) ^ 2)⁻¹) := hstep j
          _ ≤ Real.exp (K * ∑ i ∈ range j, ((i + 1 : ℝ) ^ 2)⁻¹) *
                Real.exp (K * ((j + 1 : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right ih (Real.exp_nonneg _)
          _ = Real.exp (K * ∑ i ∈ range (j + 1), ((i + 1 : ℝ) ^ 2)⁻¹) := by
            rw [← Real.exp_add, Finset.sum_range_succ, mul_add]
    intro j
    refine (hprod_le j).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left
      (hsum_inv_sq.sum_le_tsum (range j) (fun _ _ ↦ by positivity)) hK
  refine ⟨C, Real.exp_pos _, fun t ht0 ht1 ↦ ?_⟩
  have ht_norm : ‖t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ht1
  have ht_abs : |t| < 1 := by rwa [Real.norm_eq_abs] at ht_norm
  have hsum_lhs := hasSum_ordinaryHypergeometric a₁ b₁ c ht_norm
  have hsum_rhs : HasSum (fun j : ℕ ↦ C * ((ascPochhammer ℝ j).eval d / (j.factorial : ℝ) * t ^ j))
      (C * (1 - t) ^ (-d)) := by
    have hrad :=
      TauCeti.one_le_radius_ordinaryHypergeometricSeries (𝕂 := ℝ) (𝔸 := ℝ) d (1 : ℝ) (1 : ℝ)
    have hmem : t ∈ Metric.eball (0 : ℝ)
        (ordinaryHypergeometricSeries ℝ d (1 : ℝ) (1 : ℝ)).radius :=
      Metric.eball_subset_eball hrad (by
        rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
        exact ENNReal.ofReal_lt_one.mpr ht1)
    have h1 := ((ordinaryHypergeometricSeries ℝ d (1 : ℝ) (1 : ℝ)).hasSum hmem).mul_left C
    have heq_val : ordinaryHypergeometric d (1 : ℝ) (1 : ℝ) t = (1 - t) ^ (-d) := by
      have heul := Real.ordinaryHypergeometric_euler_transform (c := (1 : ℝ)) d (1 : ℝ)
        (fun m ↦ by positivity) ht_abs
      have h0 : ordinaryHypergeometric ((1 : ℝ) - d) (0 : ℝ) (1 : ℝ) t = 1 := by
        have hs := hasSum_ordinaryHypergeometric ((1 : ℝ) - d) (0 : ℝ) (1 : ℝ) ht_norm
        refine hs.unique ?_
        have hsingle : HasSum (fun j : ℕ ↦ if j = 0 then (1 : ℝ) else 0) 1 := by
          simpa using hasSum_single (0 : ℕ) (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
        refine hsingle.congr_fun fun j ↦ ?_
        cases j with
        | zero => simp [ordinaryHypergeometricCoefficient]
        | succ j =>
          simp [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval]
          omega
      rw [heul, sub_self, h0, mul_one]
      congr 1
      ring
    change HasSum _ (C * ordinaryHypergeometric d (1 : ℝ) (1 : ℝ) t) at h1
    rw [heq_val] at h1
    have hterm_eq : ∀ j : ℕ,
        C * ((ascPochhammer ℝ j).eval d / (j.factorial : ℝ) * t ^ j) =
          C * ((ordinaryHypergeometricSeries ℝ d (1 : ℝ) (1 : ℝ) j) fun _ ↦ t) := by
      intro j
      have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      rw [ordinaryHypergeometricSeries_apply_eq]
      simp only [ascPochhammer_eval_one, smul_eq_mul]
      field_simp [hj_ne]
    exact h1.congr_fun hterm_eq
  refine ⟨?_, ?_⟩
  · rw [← hsum_lhs.tsum_eq]
    refine tsum_nonneg fun j ↦ ?_
    simp only [ordinaryHypergeometricCoefficient]
    have h1 := (ascPochhammer_eval_pos_of_pos ha₁ j).le
    have h2 := (ascPochhammer_eval_pos_of_pos hb₁ j).le
    have h3 := (ascPochhammer_eval_pos_of_pos hc j).le
    positivity
  · rw [← hsum_lhs.tsum_eq, ← hsum_rhs.tsum_eq]
    refine hsum_lhs.summable.tsum_le_tsum (fun j ↦ ?_) hsum_rhs.summable
    have hcj_ne : (ascPochhammer ℝ j).eval c ≠ 0 := (ascPochhammer_eval_pos_of_pos hc j).ne'
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hrj := hr_le j
    dsimp only [r] at hrj
    rw [div_le_iff₀ (mul_pos (ascPochhammer_eval_pos_of_pos hc j)
      (ascPochhammer_eval_pos_of_pos hd j))] at hrj
    have hpos_den : 0 < (j.factorial : ℝ) * (ascPochhammer ℝ j).eval c :=
      mul_pos (Nat.cast_pos.mpr j.factorial_pos) (ascPochhammer_eval_pos_of_pos hc j)
    have hcoeff_le : ordinaryHypergeometricCoefficient a₁ b₁ c j ≤
        C * ((ascPochhammer ℝ j).eval d / (j.factorial : ℝ)) := by
      rw [← mul_le_mul_iff_of_pos_right hpos_den]
      calc ordinaryHypergeometricCoefficient a₁ b₁ c j *
            ((j.factorial : ℝ) * (ascPochhammer ℝ j).eval c)
          = (ascPochhammer ℝ j).eval a₁ * (ascPochhammer ℝ j).eval b₁ := by
            simp only [ordinaryHypergeometricCoefficient]
            field_simp [hcj_ne, hj_ne]
        _ ≤ C * ((ascPochhammer ℝ j).eval c * (ascPochhammer ℝ j).eval d) := hrj
        _ = C * ((ascPochhammer ℝ j).eval d / (j.factorial : ℝ)) *
              ((j.factorial : ℝ) * (ascPochhammer ℝ j).eval c) := by
            field_simp [hj_ne]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg ht0 j)

/-- Uniform boundedness of the spherical integrals of `∂_{x_k} P_ϑ(x, ζ)` (`k : Fin n`) across
`x ∈ Metric.ball 0 1` when `2 ≤ n` and `ϑ > 0`. -/
theorem exists_norm_integral_fderiv_invPoissonKernel_single_le {n : ℕ} (hn : 2 ≤ n)
    {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (k : Fin n) {x : EuclideanSpace ℝ (Fin n)}, x ∈ Metric.ball 0 1 →
      |∫ ζ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          fderiv ℝ (fun y ↦ invPoissonKernel ϑ y ζ) x (EuclideanSpace.single k 1)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))| ≤ M := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨C, hC_pos, hC⟩ := exists_ordinaryHypergeometric_le_one_sub_rpow_neg hn hϑ
  refine ⟨|poissonDerivConst n ϑ| * C + 1, by positivity, fun k x hx ↦ ?_⟩
  rw [integral_fderiv_invPoissonKernel_single hn ϑ hx k, abs_mul, abs_mul]
  have hx_norm : ‖x‖ < 1 := by simpa using hx
  have ht0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  have ht1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  have ht_abs : |‖x‖ ^ 2| < 1 := by rwa [abs_of_nonneg ht0]
  have heul := Real.ordinaryHypergeometric_euler_transform (c := (n : ℝ) / 2 + 1)
    (1 - ϑ) ((n : ℝ) / 2 - ϑ) (fun m ↦ by positivity) ht_abs
  have hp1 : (n : ℝ) / 2 + 1 - (1 - ϑ) - ((n : ℝ) / 2 - ϑ) = 2 * ϑ := by ring
  have hp2 : (n : ℝ) / 2 + 1 - (1 - ϑ) = (n : ℝ) / 2 + ϑ := by ring
  have hp3 : (n : ℝ) / 2 + 1 - ((n : ℝ) / 2 - ϑ) = 1 + ϑ := by ring
  rw [hp1, hp2, hp3] at heul
  have h1t_pos : 0 < 1 - ‖x‖ ^ 2 := sub_pos.mpr ht1
  obtain ⟨hhg_nonneg, hhg_le⟩ := hC (‖x‖ ^ 2) ht0 ht1
  have hhg_abs : |ordinaryHypergeometric (1 - ϑ) ((n : ℝ) / 2 - ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2)| ≤
      C := by
    rw [heul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1t_pos _), abs_of_nonneg hhg_nonneg]
    calc (1 - ‖x‖ ^ 2) ^ (2 * ϑ) *
          ordinaryHypergeometric ((n : ℝ) / 2 + ϑ) (1 + ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2)
        ≤ (1 - ‖x‖ ^ 2) ^ (2 * ϑ) * (C * (1 - ‖x‖ ^ 2) ^ (-(2 * ϑ))) :=
          mul_le_mul_of_nonneg_left hhg_le (Real.rpow_nonneg h1t_pos.le _)
      _ = C * ((1 - ‖x‖ ^ 2) ^ (2 * ϑ) * (1 - ‖x‖ ^ 2) ^ (-(2 * ϑ))) := by ring
      _ = C := by rw [← Real.rpow_add h1t_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hxk : |x k| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x k).trans hx_norm.le
  calc |poissonDerivConst n ϑ| *
        |ordinaryHypergeometric (1 - ϑ) ((n : ℝ) / 2 - ϑ) ((n : ℝ) / 2 + 1) (‖x‖ ^ 2)| * |x k|
      ≤ |poissonDerivConst n ϑ| * C * 1 := by
        gcongr
    _ ≤ |poissonDerivConst n ϑ| * C + 1 := by linarith

end Papers.arxiv_2304_07760
