module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05095.BesselKernelProps
public import Papers.arxiv_2311_05095.HelmholtzLaplacian

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Bessel Potential Operator $\mathcal{B}_{\alpha,n,z}$ on $L^p(\mathbb{R}^n)$

This module formalizes Theorem 3.6 (equations `(3.23)`–`(3.26)`) of Christoph
Fischbacher, Fritz Gesztesy, and Roger Nichols, *"A Bessel Analog of the Riesz Composition
Formula"* (`arXiv:2311.05095v1`, `main.tex`, lines 1061–1104)
under standard Lean axioms.

In `main.tex`, $\mathbb{N} = \{1, 2, \dots\}$ (`[NeZero n]`); for completeness, the convolution
operator `besselPotentialOp` and Young bounds `(3.23)`–`(3.25)` are defined for all `n : ℕ`,
while the $L^2$ Fourier-multiplier identification with $(H_0 - zI)^{-\alpha}$, the exact
$L^1$/$L^p$-norm formulas, and the `(3.26)` repair require `n ≥ 1` (`[NeZero n]`). (At `n = 0`,
`EuclideanSpace ℝ (Fin 0) = {0}` and `besselPotentialKernel 0 α z = 0`.)

## Main declarations

* `besselPotentialIntegral`, `besselPotentialOp`: the pointwise convolution integral `(3.23)`
  and the bounded Bessel potential operator $\mathcal{B}_{\alpha,n,z} : L^p(\mathbb{R}^n) \to
  L^p(\mathbb{R}^n)$ for `1 ≤ p ≤ ∞`, `0 < α.re`, and `z ∉ [0, ∞)`.
* `ae_integrable_besselPotentialOp`, `besselPotentialOp_apply_ae`,
  `besselPotentialKernel_eq_inv_besselEta_mul`,
  `besselPotentialIntegral_eq_inv_besselEta_mul_integral`,
  `besselPotentialOp_apply_ae_besselK`: almost-everywhere convergence and explicit Macdonald
  representation `(3.23)`.
* `norm_besselPotentialOp_apply_le`, `norm_besselPotentialOp_le`,
  `besselPotentialOp_two_eq_helmholtzNegPow`: Young's $L^p$ bound `(3.24)`, operator-norm
  bound `(3.25)`, and $L^2$ equality with `(H₀ - zI)^(-α)`.
* `integral_besselPotentialKernel`, `integral_besselPotentialKernel_neg_ofReal`,
  `integral_norm_besselPotentialKernel_neg_ofReal`, `norm_besselPotentialOp_neg_ofReal`:
  exact kernel integral `(-z)^(-α)`, exact $L^1$ norm `λ^(-α)`, and exact $L^p$ operator norm
  `‖besselPotentialOp n p α (-λ)‖ = λ^(-α)` for all `1 ≤ p ≤ ∞` and `n ≥ 1`.
* `integral_norm_besselPotentialKernel_one_dim_one_neg_one`,
  `integral_norm_besselPotentialKernel_ne_printed_325_smul`,
  `integral_norm_besselPotentialKernel_ne_printed_325_pow`,
  `integral_norm_besselPotentialKernel_ne_neg_pow`: direct `n = 1` verification and refutations
  of both printed expressions in `(3.26)`.

## Source correspondence

* Section 3, Theorem 3.6 (eqs. `(3.23)`–`(3.26)`, `main.tex:1061–1104`).

## Formalization notes

* Section 3, Theorem 3.6, eq. `(3.26)` (`arXiv:2311.05095v1`,
  `main.tex`, line 1087): prints
  `‖g_{α,n}^∨(-λ, ·)‖_{L^1} = (2π)^{-n/2} g_{α,n}(-λ, 0) = (2π)^{-n/2} (-λ)^{-α}`, which
  contains two discrepancies: (1) a spurious `(2π)^{-n/2}` prefactor (since
  `bochnerFourier g_{α,n}^∨(z, ·) = (2π)^{-n/2} g_{α,n}(z, ·)`), and (2) `(-λ)^{-α}` in place
  of `(-(-λ))^{-α} = λ^{-α}`. The repaired identity is
  `integral_norm_besselPotentialKernel_neg_ofReal`, and both printed forms are refuted by
  `integral_norm_besselPotentialKernel_ne_printed_325_smul`,
  `integral_norm_besselPotentialKernel_ne_printed_325_pow`, and
  `integral_norm_besselPotentialKernel_ne_neg_pow`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal FourierTransform InnerProductSpace Real

namespace Papers.arxiv_2311_05095

/-! ### 1. Definition, a.e. Convergence, Macdonald Formula, and $L^p$ Bounds `(3.23)`–`(3.25)` -/

section BesselPotentialOperator

/-- Pointwise Bessel potential integral `(B_{α,n,z} f)(x) = ∫ y, g_{α,n}^∨(z; x - y) f(y)`. -/
def besselPotentialIntegral (n : ℕ) (α z : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin n), besselPotentialKernel n α z (x - y) * f y

/-- Definitional unfolding of `besselPotentialIntegral`. -/
theorem besselPotentialIntegral_def (n : ℕ) (α z : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    besselPotentialIntegral n α z f =
      fun x ↦ ∫ y : EuclideanSpace ℝ (Fin n), besselPotentialKernel n α z (x - y) * f y := by
  ext x; rw [besselPotentialIntegral]

/-- Evaluation formula for `besselPotentialIntegral`. -/
@[simp, grind =]
theorem besselPotentialIntegral_apply (n : ℕ) (α z : ℂ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    besselPotentialIntegral n α z f x =
      ∫ y : EuclideanSpace ℝ (Fin n), besselPotentialKernel n α z (x - y) * f y := by
  rw [besselPotentialIntegral]

/-- The bounded **Bessel potential operator** `B_{α,n,z}` on `Lᵖ(ℝⁿ)` for `1 ≤ p ≤ ∞`,
`0 < α.re`, and `z ∈ ℂ \ [0, ∞)`. -/
def besselPotentialOp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  convOpLp n p (besselPotentialKernel n α z) (helmholtzNegPow_integrable_kernel n hα hz)

/-- Definitional unfolding of `besselPotentialOp`. -/
theorem besselPotentialOp_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    besselPotentialOp n p α z hα hz =
      convOpLp n p (besselPotentialKernel n α z) (helmholtzNegPow_integrable_kernel n hα hz) := by
  rw [besselPotentialOp]

/-- Application formula for `besselPotentialOp`. -/
@[simp, grind =]
theorem besselPotentialOp_apply (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    besselPotentialOp n p α z hα hz f =
      convOpLp n p (besselPotentialKernel n α z)
        (helmholtzNegPow_integrable_kernel n hα hz) f := by
  rw [besselPotentialOp]

/-- **Almost-everywhere convergence `(3.23)`**: for `f ∈ Lᵖ(ℝⁿ)` (`1 ≤ p ≤ ∞`), the convolution
integrand `y ↦ g_{α,n}^∨(z; x - y) f(y)` is integrable for Lebesgue-a.e. `x ∈ ℝⁿ`. -/
theorem ae_integrable_besselPotentialOp (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α z : ℂ)
    (hα : 0 < α.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        besselPotentialKernel n α z (x - y) * f y) volume :=
  ae_integrable_convOpLp n p (besselPotentialKernel n α z)
    (helmholtzNegPow_integrable_kernel n hα hz) f

/-- **Almost-everywhere action `(3.23)`**: for `f ∈ Lᵖ(ℝⁿ)` (`1 ≤ p ≤ ∞`),
`(B_{α,n,z} f)(x) = ∫ y, g_{α,n}^∨(z; x - y) f(y)` for Lebesgue-a.e. `x ∈ ℝⁿ`. -/
theorem besselPotentialOp_apply_ae (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (besselPotentialOp n p α z hα hz f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      besselPotentialIntegral n α z f :=
  convOpLp_apply_ae_swap n p (besselPotentialKernel n α z)
    (helmholtzNegPow_integrable_kernel n hα hz) f

/-- Explicit Macdonald-kernel factorization `(3.23)` of `besselPotentialKernel` in terms of
`besselEta α n`. -/
theorem besselPotentialKernel_eq_inv_besselEta_mul (n : ℕ) (α z : ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    besselPotentialKernel n α z x =
      (besselEta α n)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4) *
        (‖x‖ : ℂ) ^ (α - (n : ℂ) / 2) *
        macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)) := by
  rw [besselPotentialKernel_def, besselEta_apply]
  have h2pi : (((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
      ((2 * Real.pi : ℂ) ^ ((n : ℂ) / 2))⁻¹ := by
    rw [Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, show -(n : ℂ) / 2 = -((n : ℂ) / 2) by ring, Complex.cpow_neg]
  have h2 : (2 : ℂ) ^ (1 - α) = ((2 : ℂ) ^ (α - 1))⁻¹ := by
    rw [show (1 : ℂ) - α = -(α - 1) by ring, Complex.cpow_neg]
  rw [h2pi, h2, mul_inv, mul_inv]

/-- Explicit Macdonald expression `(3.23)` for `besselPotentialIntegral`. -/
theorem besselPotentialIntegral_eq_inv_besselEta_mul_integral (n : ℕ) (α z : ℂ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    besselPotentialIntegral n α z f x =
      (besselEta α n)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          (‖x - y‖ : ℂ) ^ (α - (n : ℂ) / 2) *
            macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x - y‖ : ℂ)) * f y := by
  rw [besselPotentialIntegral_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [besselPotentialKernel_eq_inv_besselEta_mul]
  ring

/-- Almost-everywhere Macdonald representation `(3.23)` of `besselPotentialOp`. -/
theorem besselPotentialOp_apply_ae_besselK (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α z : ℂ)
    (hα : 0 < α.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (besselPotentialOp n p α z hα hz f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fun x ↦ (besselEta α n)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          (‖x - y‖ : ℂ) ^ (α - (n : ℂ) / 2) *
            macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x - y‖ : ℂ)) * f y :=
  (besselPotentialOp_apply_ae n p α z hα hz f).trans
    (.of_forall (besselPotentialIntegral_eq_inv_besselEta_mul_integral n α z f))

/-- **Young's $L^p$ estimate `(3.24)`**: `‖B_{α,n,z} f‖_{L^p} ≤ ‖g_{α,n}^∨(z, ·)‖_{L^1} ‖f‖_{L^p}`
for all `1 ≤ p ≤ ∞`. -/
theorem norm_besselPotentialOp_apply_le (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α z : ℂ)
    (hα : 0 < α.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ))
    (f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖besselPotentialOp n p α z hα hz f‖ ≤
      (∫ x : EuclideanSpace ℝ (Fin n), ‖besselPotentialKernel n α z x‖) * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans <|
    mul_le_mul_of_nonneg_right
      (norm_convOpLp_le n p (besselPotentialKernel n α z)
        (helmholtzNegPow_integrable_kernel n hα hz))
      (norm_nonneg f)

/-- **Operator-norm bound `(3.25)`**: `‖B_{α,n,z}‖_{B(L^p)} ≤ ‖g_{α,n}^∨(z, ·)‖_{L^1}` for all
`1 ≤ p ≤ ∞`. -/
theorem norm_besselPotentialOp_le (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    ‖besselPotentialOp n p α z hα hz‖ ≤
      ∫ x : EuclideanSpace ℝ (Fin n), ‖besselPotentialKernel n α z x‖ :=
  norm_convOpLp_le n p (besselPotentialKernel n α z) (helmholtzNegPow_integrable_kernel n hα hz)

/-- **$L^2$ identification**: for `n ≥ 1`, `besselPotentialOp n 2 α z` coincides with
`helmholtzNegPow n α z = (H₀ - zI)^(-α)`. -/
theorem besselPotentialOp_two_eq_helmholtzNegPow (n : ℕ) [NeZero n] (α z : ℂ) (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    besselPotentialOp n 2 α z hα hz = helmholtzNegPow n α z hα hz :=
  (helmholtzNegPow_eq_convOpLp n hα hz).symm

/-- Note that in dimension `n = 0` (`EuclideanSpace ℝ (Fin 0) = {0}`), `besselPotentialKernel`
vanishes identically for `0 < α.re`, explaining why the paper's $\mathbb{N} = \{1, 2, \dots\}$
(`[NeZero n]`) is required for the Fourier-multiplier and exact-norm identities below. -/
theorem besselPotentialKernel_dim_zero {α z : ℂ} (hα : 0 < α.re)
    (x : EuclideanSpace ℝ (Fin 0)) : besselPotentialKernel 0 α z x = 0 := by
  have hx : x = 0 := Subsingleton.elim x 0
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα
  simp [besselPotentialKernel_def, hx, hα_ne]

end BesselPotentialOperator

/-! ### 2. Exact $L^1$ Norm, Operator Norm for $z = -\lambda$, and `(3.26)` Discrepancy -/

section NegativeRealNorm

/-- **Total integral of the Bessel potential kernel**: for `n ≥ 1`, `0 < α.re`, and
`z ∈ ℂ \ [0, ∞)`, `∫ x, g_{α,n}^∨(z; x) dx = (-z)^(-α)`. -/
theorem integral_besselPotentialKernel (n : ℕ) [NeZero n] {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin n), besselPotentialKernel n α z x = (-z) ^ (-α) := by
  have hF0 := bochnerFourier_besselPotentialKernel_eq_smul n hα hz 0
  rw [MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin] at hF0
  have hint_eq : ∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp (-(⟪x, (0 : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℂ) * Complex.I) •
        besselPotentialKernel n α z x =
      ∫ x : EuclideanSpace ℝ (Fin n), besselPotentialKernel n α z x := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp
  rw [hint_eq] at hF0
  have hcancel := smul_right_injective ℂ
    (by positivity : ((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) ≠ 0) hF0
  simpa [helmholtzSymbol_apply] using hcancel

/-- **Total integral for negative real `z = -λ` and real `α > 0`**:
`∫ x, besselPotentialKernel n α (-λ) x = λ^(-α)`. -/
theorem integral_besselPotentialKernel_neg_ofReal (n : ℕ) [NeZero n] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    ∫ x : EuclideanSpace ℝ (Fin n), besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x =
      ((lam ^ (-α) : ℝ) : ℂ) := by
  rw [integral_besselPotentialKernel n (by simpa using hα) (neg_ofReal_notMem_Ici hlam), neg_neg,
    ← Complex.ofReal_neg, Complex.ofReal_cpow hlam.le]

/-- Almost-everywhere strict positivity and reality of `besselPotentialKernel n α (-λ)` for
`n ≥ 1`, `α > 0`, and `λ > 0`. -/
theorem ae_pos_besselPotentialKernel_neg_ofReal (n : ℕ) [NeZero n] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      0 < (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).re ∧
        (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).im = 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, Nat.pos_of_neZero n⟩ 1, 0, fun h ↦ by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, Nat.pos_of_neZero n⟩) h⟩⟩
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp
  exact hae.mono fun _ hx ↦
    ⟨besselPotentialKernel_ofReal_re_pos hα hlam hx,
      besselPotentialKernel_ofReal_im_eq_zero α hlam hx⟩

/-- **Exact $L^1$ norm of the Bessel potential kernel (repaired `(3.26)`)**: for `n ≥ 1`, `α > 0`,
and `λ > 0`, `‖g_{α,n}^∨(-λ, ·)‖_{L^1} = λ^(-α)`. -/
theorem integral_norm_besselPotentialKernel_neg_ofReal (n : ℕ) [NeZero n] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x‖ =
      lam ^ (-α) := by
  have hae_nn : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      0 ≤ (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).re ∧
        (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).im = 0 :=
    (ae_pos_besselPotentialKernel_neg_ofReal n hα hlam).mono fun _ hx ↦ ⟨hx.1.le, hx.2⟩
  have hint : Integrable (besselPotentialKernel n (α : ℂ) (-(lam : ℂ))) volume :=
    helmholtzNegPow_integrable_kernel n (by simpa using hα) (neg_ofReal_notMem_Ici hlam)
  rw [integral_norm_eq_integral_re_of_ae_nonneg hae_nn]
  simp_rw [← Complex.reCLM_apply]
  rw [Complex.reCLM.integral_comp_comm hint,
    integral_besselPotentialKernel_neg_ofReal n hα hlam, Complex.reCLM_apply, Complex.ofReal_re]

/-- **Exact $L^p$ operator norm of `B_{α,n,-λ}` (`Theorem 3.6`, repaired `(3.26)`)**: for all
`n ≥ 1`, `1 ≤ p ≤ ∞`, `α > 0`, and `λ > 0`,
`‖besselPotentialOp n p α (-λ)‖ = ‖g_{α,n}^∨(-λ, ·)‖_{L^1} = λ^(-α)`. -/
theorem norm_besselPotentialOp_neg_ofReal (n : ℕ) [NeZero n] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ‖besselPotentialOp n p (α : ℂ) (-(lam : ℂ)) (by simpa using hα)
        (neg_ofReal_notMem_Ici hlam)‖ = lam ^ (-α) := by
  have hae_nn : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
      0 ≤ (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).re ∧
        (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).im = 0 :=
    (ae_pos_besselPotentialKernel_neg_ofReal n hα hlam).mono fun _ hx ↦ ⟨hx.1.le, hx.2⟩
  rw [besselPotentialOp_def,
    norm_convOpLp_eq_of_ae_nonneg n p (helmholtzNegPow_integrable_kernel n (by simpa using hα)
      (neg_ofReal_notMem_Ici hlam)) hae_nn,
    integral_norm_besselPotentialKernel_neg_ofReal n hα hlam]

/-- Compatibility at `p = 2` with `norm_helmholtzNegPow_neg_ofReal` (`= λ^(-α)`). -/
theorem norm_besselPotentialOp_two_eq_norm_helmholtzNegPow_neg_ofReal (n : ℕ) [NeZero n]
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ‖besselPotentialOp n 2 (α : ℂ) (-(lam : ℂ)) (by simpa using hα)
        (neg_ofReal_notMem_Ici hlam)‖ =
      ‖helmholtzNegPow n (α : ℂ) (-(lam : ℂ)) (by simpa using hα)
        (neg_ofReal_notMem_Ici hlam)‖ := by
  rw [norm_besselPotentialOp_neg_ofReal n 2 hα hlam, norm_helmholtzNegPow_neg_ofReal n hα hlam]

/-- **Direct `n = 1` check of the `L¹` norm**: at `n = 1, α = 1, λ = 1`, evaluating
`besselPotentialKernel 1 1 (-1) x = (1 / 2) exp (-‖x‖)` via `besselPotentialKernel_one_dim_one`
gives `∫ x, ‖besselPotentialKernel 1 1 (-1) x‖ = 1` directly. -/
theorem integral_norm_besselPotentialKernel_one_dim_one_neg_one :
    ∫ x : EuclideanSpace ℝ (Fin 1), ‖besselPotentialKernel 1 1 (-1 : ℂ) x‖ = 1 := by
  have hz : (-1 : ℂ) ∉ Complex.ofReal '' Set.Ici (0 : ℝ) := by
    simpa using neg_ofReal_notMem_Ici one_pos
  have hae : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ‖besselPotentialKernel 1 1 (-1 : ℂ) x‖) =ᵐ[volume]
      fun x ↦ (2 : ℝ)⁻¹ * Real.exp (-|x 0|) := by
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
      ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h⟩⟩
    have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin 1) ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    refine hne.mono fun x hx ↦ ?_
    dsimp only
    rw [besselPotentialKernel_one_dim_one hz hx, neg_neg, Complex.one_cpow, mul_one, norm_mul,
      norm_inv, Complex.norm_two, Complex.norm_exp]
    have hnorm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    simp [hnorm]
  rw [integral_congr_ae hae]
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  let g : ℝ → ℝ := fun t ↦ (2 : ℝ)⁻¹ * Real.exp (-|t|)
  change ∫ x : EuclideanSpace ℝ (Fin 1), g (e x) = 1
  rw [he.integral_comp']
  dsimp only [g]
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) volume := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  have hint_pos : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
    simpa using integral_exp_neg_Ioi_zero
  have hint_abs : Integrable (fun t : ℝ ↦ Real.exp (-|t|)) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    have hIoi' : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Ioi 0) volume :=
      hint_Ioi.congr_fun (fun t (ht : 0 < t) ↦ by simp [abs_of_pos ht]) measurableSet_Ioi
    have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Iic 0) volume := by
      have hIci : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Ici 0) volume :=
        hIoi'.congr_set_ae Ioi_ae_eq_Ici.symm
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg,
        (Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
      have hpre : (Homeomorph.neg ℝ) ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext x; simp
      rw [hpre]
      simpa [Function.comp_def, abs_neg] using hIci
    exact hIic.union hIoi'
  rw [integral_const_mul]
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint_abs
  have hIic_eq : ∫ t in Iic (0 : ℝ), Real.exp (-|t|) = 1 := by
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ ↦ Real.exp (-|t|))
    rw [neg_zero] at hneg
    rw [← hneg]
    simpa using (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      simp [abs_of_pos ht]).trans hint_pos
  have hIoi_eq : ∫ t in Ioi (0 : ℝ), Real.exp (-|t|) = 1 :=
    (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      simp [abs_of_pos ht]).trans hint_pos
  rw [compl_Ioi, hIic_eq, hIoi_eq] at hsplit
  rw [← hsplit]; norm_num

/-- **Discrepancy counterexample 1 for `(3.26)` (`main.tex:1087`)**: the printed identity
`‖g_{α,n}^∨(-λ, ·)‖_{L^1} = (2π)^{-n/2} g_{α,n}(-λ, 0)` fails at `n = 1, α = 1, λ = 1`
because of the spurious `(2π)^{-n/2}` factor (`1 ≠ (2π)^{-1/2}`). -/
theorem integral_norm_besselPotentialKernel_ne_printed_325_smul :
    ((∫ x : EuclideanSpace ℝ (Fin 1), ‖besselPotentialKernel 1 1 (-1 : ℂ) x‖ : ℝ) : ℂ) ≠
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • helmholtzSymbol 1 1 (-1 : ℂ) 0 := by
  rw [integral_norm_besselPotentialKernel_one_dim_one_neg_one, Complex.ofReal_one,
    Complex.real_smul]
  have hsym : helmholtzSymbol 1 1 (-1 : ℂ) 0 = 1 := by simp [helmholtzSymbol_apply]
  rw [hsym, mul_one]
  intro h
  have h1 : (2 * Real.pi : ℝ) ^ (-(1 : ℝ) / 2) = 1 :=
    Complex.ofReal_injective h.symm
  have hlt : (2 * Real.pi : ℝ) ^ (-(1 : ℝ) / 2) < 1 := by
    rw [show (-(1 : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith [Real.two_le_pi]) (by norm_num))
  linarith

/-- **Discrepancy counterexample 2 for `(3.26)` (`main.tex:1087`)**: the printed RHS
`(2π)^{-n/2} (-λ)^{-α}` fails at `n = 1, α = 1/2, λ = 1` both because of `(2π)^{-1/2}` and
because `(-1)^{-1/2} = -i` has nonzero imaginary part (`1 ≠ -(2π)^{-1/2} i`). -/
theorem integral_norm_besselPotentialKernel_ne_printed_325_pow :
    ((∫ x : EuclideanSpace ℝ (Fin 1), ‖besselPotentialKernel 1 (1 / 2 : ℂ) (-1 : ℂ) x‖ : ℝ) : ℂ) ≠
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) • (-1 : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have hint := integral_norm_besselPotentialKernel_neg_ofReal 1 (α := 1 / 2) (lam := 1)
    (by norm_num) one_pos
  have hreal : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  have h1 : (-((1 : ℝ) : ℂ)) = (-1 : ℂ) := by simp
  rw [hreal, h1, Real.one_rpow] at hint
  rw [hint, Complex.ofReal_one, Complex.real_smul]
  have hcpow : (-1 : ℂ) ^ (-(1 / 2 : ℂ)) = -Complex.I := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
      show (Real.pi * Complex.I) * -(1 / 2 : ℂ) = (-(Real.pi / 2) : ℝ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I]
    simp
  rw [hcpow]
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_im, Complex.I_re, Complex.I_im, mul_neg, mul_one, zero_mul, add_zero]
    at him
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by positivity
  linarith

/-- Even after removing the spurious `(2π)^{-n/2}` factor, `(-λ)^{-α}` in `(3.26)` is still
wrong in place of `λ^{-α}`: at `n = 1, α = 1/2, λ = 1`, `‖g_{1/2,1}^∨(-1, ·)‖_{L^1} = 1`
whereas `(-1)^{-1/2} = -i ≠ 1`. -/
theorem integral_norm_besselPotentialKernel_ne_neg_pow :
    ((∫ x : EuclideanSpace ℝ (Fin 1), ‖besselPotentialKernel 1 (1 / 2 : ℂ) (-1 : ℂ) x‖ : ℝ) : ℂ) ≠
      (-1 : ℂ) ^ (-(1 / 2 : ℂ)) := by
  have hint := integral_norm_besselPotentialKernel_neg_ofReal 1 (α := 1 / 2) (lam := 1)
    (by norm_num) one_pos
  have hreal : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  have h1 : (-((1 : ℝ) : ℂ)) = (-1 : ℂ) := by simp
  rw [hreal, h1, Real.one_rpow] at hint
  rw [hint, Complex.ofReal_one]
  have hcpow : (-1 : ℂ) ^ (-(1 / 2 : ℂ)) = -Complex.I := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
      show (Real.pi * Complex.I) * -(1 / 2 : ℂ) = (-(Real.pi / 2) : ℝ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I]
    simp
  rw [hcpow]
  intro h
  have him := congrArg Complex.im h
  simp at him

end NegativeRealNorm

end Papers.arxiv_2311_05095

end
