module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David B. Reinhardt, Dean Lee, Wolfgang P.
   Schleich, Matthias Meister, "Conformal duality of the nonlinear Schr\"odinger equation:
   Theory and applications to parameter estimation", arXiv:2306.17720 (v1),
   https://arxiv.org/abs/2306.17720. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17720.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Conformal Duality and Reductions of the Nonlinear Schrödinger Equation

Formalization of the M\"obius (linear fractional) duality, derivative transformations, polynomial
ODE reductions, cross-ratio invariance, and elliptic modulus identities from:
David B. Reinhardt, Dean Lee, Wolfgang P. Schleich, and Matthias Meister,
*"Conformal duality of the nonlinear Schr\"odinger equation: Theory and applications to
parameter estimation"*, `arXiv:2306.17720v1` (2023).

## Main results

- `Papers.arxiv_2306_17720.moebiusTransform_invMoebiusTransform` and
  `Papers.arxiv_2306_17720.invMoebiusTransform_moebiusTransform`: Two-sided inversion of the
  M\"obius density transformation (Eqs. (5) and (S10)).
- `Papers.arxiv_2306_17720.deriv_moebiusTransform_comp_conformalCoord`: Nonlinear fractional
  transformation law for the spatial density derivative $d\sigma / dx$ under simultaneous
  M\"obius density map and affine coordinate rescaling $x = x_0 + (AD - BC)\tilde{x}$ (Eq. (S4)).
- `Papers.arxiv_2306_17720.hyperelliptic_curve_moebius_transform`: Rational transformation of
  general degree-$N$ polynomials $P(X)$ under M\"obius substitutions (Eqs. (S1)--(S2)).
- `Papers.arxiv_2306_17720.phaseGradient_moebiusTransform`: M\"obius transformation of the
  phase gradient $d\phi / dx$ with the same coefficients $A, B, C, D$ (Eqs. (6) and (S6)).
- `Papers.arxiv_2306_17720.conformal_quartic_ode_transform`,
  `Papers.arxiv_2306_17720.conformal_quartic_to_cubic_ode`,
  `Papers.arxiv_2306_17720.conformal_quartic_to_quadratic_ode`,
  `Papers.arxiv_2306_17720.conformal_quartic_to_linear_ode`, and
  `Papers.arxiv_2306_17720.conformal_quartic_to_constant_ode`: Form invariance of the quartic
  density ODE when $A/C \neq \sigma_j$ and degree reductions to cubic, quadratic, linear, and
  constant ODEs when $A/C$ coincides with a root of multiplicity $1, 2, 3, 4$ (Eqs. (S7)--(S14)).
- `Papers.arxiv_2306_17720.crossRatio4_moebius_invariant`,
  `Papers.arxiv_2306_17720.ellipticModulusSq_eq_crossRatio_sub_one_div`,
  `Papers.arxiv_2306_17720.complementaryModulusSq_eq_inv_crossRatio`, and
  `Papers.arxiv_2306_17720.conformal_class_change_fig1`: M\"obius invariance of the four-point
  cross-ratio $\Lambda$, elliptic modulus identities $k^2 = (\Lambda - 1)/\Lambda$ and
  $k'^2 = 1/\Lambda$ (Eqs. (S15)--(S17)), degenerate limits, and the explicit complex M\"obius
  map connecting $\Delta > 0$ to $\Delta < 0$ (Fig. 1).
-/

public section

namespace Papers.arxiv_2306_17720

/-! ### M\"obius Inversion and Derivative Transformation -/

/-- Right-inversion of `moebiusTransform` by `invMoebiusTransform` (Eqs. (5) and (S10)) over any
field `𝕜` when `A * D - B * C ≠ 0` and `-C * z + A ≠ 0`. -/
theorem moebiusTransform_invMoebiusTransform {𝕜 : Type*} [Field 𝕜] {A B C D z : 𝕜}
    (hdet : A * D - B * C ≠ 0) (hz : -C * z + A ≠ 0) :
    moebiusTransform A B C D (invMoebiusTransform A B C D z) = z := by
  have h1 : C * ((D * z - B) / (-C * z + A)) + D = (A * D - B * C) / (-C * z + A) := by
    rw [mul_div_assoc', div_add' _ _ _ hz]
    congr 1
    ring
  rw [moebiusTransform_apply, invMoebiusTransform_apply, h1,
    div_eq_iff (div_ne_zero hdet hz), mul_div_assoc', div_add' _ _ _ hz,
    ← mul_div_assoc, div_eq_div_iff hz hz]
  ring

/-- Left-inversion of `moebiusTransform` by `invMoebiusTransform` over any field `𝕜` when
`A * D - B * C ≠ 0` and `C * z + D ≠ 0`. -/
theorem invMoebiusTransform_moebiusTransform {𝕜 : Type*} [Field 𝕜] {A B C D z : 𝕜}
    (hdet : A * D - B * C ≠ 0) (hz : C * z + D ≠ 0) :
    invMoebiusTransform A B C D (moebiusTransform A B C D z) = z := by
  have h1 : -C * ((A * z + B) / (C * z + D)) + A = (A * D - B * C) / (C * z + D) := by
    rw [mul_div_assoc', div_add' _ _ _ hz]
    congr 1
    ring
  rw [invMoebiusTransform_apply, moebiusTransform_apply, h1,
    div_eq_iff (div_ne_zero hdet hz), mul_div_assoc', div_sub',
    ← mul_div_assoc, div_eq_div_iff hz hz]
  · ring
  · exact hz

/-- Derivative transformation law (Eq. (S4)): if `σ (x₀ + (A * D - B * C) * y)` equals
`moebiusTransform A B C D (σTilde y)` for all `y`, with `A * D - B * C ≠ 0` and
`C * σTilde xTilde + D ≠ 0`, then
`deriv σ (conformalCoord x₀ A B C D xTilde) = deriv σTilde xTilde / (C * σTilde xTilde + D) ^ 2`. -/
theorem deriv_moebiusTransform_comp_conformalCoord {σ σTilde : ℝ → ℝ} {x₀ A B C D xTilde : ℝ}
    (hdet : A * D - B * C ≠ 0) (hden : C * σTilde xTilde + D ≠ 0)
    (hσ : DifferentiableAt ℝ σ (conformalCoord x₀ A B C D xTilde))
    (hσTilde : DifferentiableAt ℝ σTilde xTilde)
    (hrel : ∀ y, σ (conformalCoord x₀ A B C D y) = moebiusTransform A B C D (σTilde y)) :
    deriv σ (conformalCoord x₀ A B C D xTilde) =
      deriv σTilde xTilde / (C * σTilde xTilde + D) ^ 2 := by
  let f : ℝ → ℝ := fun y ↦ conformalCoord x₀ A B C D y
  let g : ℝ → ℝ := fun u ↦ moebiusTransform A B C D u
  have hf : HasDerivAt f (A * D - B * C) xTilde := by
    have hlin : HasDerivAt (fun y : ℝ ↦ x₀ + (A * D - B * C) * y) ((A * D - B * C) * 1) xTilde :=
      ((hasDerivAt_id xTilde).const_mul (A * D - B * C)).const_add x₀
    simpa [f, conformalCoord_apply] using hlin
  have hg : HasDerivAt g ((A * D - B * C) / (C * σTilde xTilde + D) ^ 2) (σTilde xTilde) := by
    have hnum : HasDerivAt (fun u : ℝ ↦ A * u + B) (A * 1) (σTilde xTilde) :=
      ((hasDerivAt_id (σTilde xTilde)).const_mul A).add_const B
    have hden' : HasDerivAt (fun u : ℝ ↦ C * u + D) (C * 1) (σTilde xTilde) :=
      ((hasDerivAt_id (σTilde xTilde)).const_mul C).add_const D
    have hdiv := hnum.fun_div hden' hden
    have hsimp :
        (A * 1 * (C * σTilde xTilde + D) - (A * σTilde xTilde + B) * (C * 1)) /
          (C * σTilde xTilde + D) ^ 2 =
          (A * D - B * C) / (C * σTilde xTilde + D) ^ 2 := by
      ring
    rw [hsimp] at hdiv
    simpa [g, moebiusTransform_apply] using hdiv
  have hlhs : HasDerivAt (σ ∘ f) (deriv σ (f xTilde) * (A * D - B * C)) xTilde :=
    hσ.hasDerivAt.comp xTilde hf
  have hrhs :
      HasDerivAt (g ∘ σTilde)
        (((A * D - B * C) / (C * σTilde xTilde + D) ^ 2) * deriv σTilde xTilde) xTilde :=
    hg.comp xTilde hσTilde.hasDerivAt
  have hcomp : σ ∘ f = g ∘ σTilde := funext hrel
  rw [hcomp] at hlhs
  have heq := hlhs.unique hrhs
  apply mul_right_cancel₀ hdet
  calc
    deriv σ (conformalCoord x₀ A B C D xTilde) * (A * D - B * C)
      = ((A * D - B * C) / (C * σTilde xTilde + D) ^ 2) * deriv σTilde xTilde := heq
    _ = (deriv σTilde xTilde / (C * σTilde xTilde + D) ^ 2) * (A * D - B * C) := by ring

/-- Rational transformation of a degree-`N` polynomial under a M\"obius substitution (Eqs.
(S1)--(S2)): clearing denominators produces the homogeneous binary form
$\sum_{i=0}^{N} \alpha_i (A \tilde{X} + B)^i (C \tilde{X} + D)^{N - i}$ divided by
$(C \tilde{X} + D)^N$. -/
theorem hyperelliptic_curve_moebius_transform {𝕜 : Type*} [Field 𝕜]
    (N : ℕ) (α : ℕ → 𝕜) (A B C D X_tilde : 𝕜) (hden : C * X_tilde + D ≠ 0) :
    (∑ i ∈ Finset.range (N + 1), Polynomial.C (α i) * Polynomial.X ^ i).eval
        (moebiusTransform A B C D X_tilde) =
      (∑ i ∈ Finset.range (N + 1),
        α i * (A * X_tilde + B) ^ i * (C * X_tilde + D) ^ (N - i)) /
        (C * X_tilde + D) ^ N := by
  have heval_sum :
      ∀ s : Finset ℕ,
        (∑ i ∈ s, Polynomial.C (α i) * Polynomial.X ^ i).eval
            (moebiusTransform A B C D X_tilde) =
          ∑ i ∈ s,
            (Polynomial.C (α i) * Polynomial.X ^ i).eval
              (moebiusTransform A B C D X_tilde) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.eval_add, ih]
  rw [heval_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (C * X_tilde + D) ^ (N - i) ≠ 0 := pow_ne_zero (N - i) hden
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    moebiusTransform_apply, div_pow]
  have hsplit : (C * X_tilde + D) ^ N = (C * X_tilde + D) ^ (N - i) * (C * X_tilde + D) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hiN]
  rw [hsplit, ← mul_div_assoc,
    div_eq_div_iff (pow_ne_zero i hden) (mul_ne_zero hpow (pow_ne_zero i hden))]
  ring

/-! ### Conformal Transformation of the Phase Gradient -/

/-- M\"obius transformation of the phase gradient (Eqs. (6) and (S5)--(S6)): when
$d\phi/dx = s_1 \sqrt{a_0} / \sigma$ and $d\tilde{\phi}/d\tilde{x} = s_2 \sqrt{\tilde{a}_0} /
\tilde{\sigma}$ with $\sigma = (A \tilde{\sigma} + B) / (C \tilde{\sigma} + D)$, the phase
gradient transforms by the linear fractional relation with the same coefficients $A, B, C, D$. -/
theorem phaseGradient_moebiusTransform {s₁ s₂ a₀ a₀Tilde σTilde A B C D dphi dphiTilde : ℝ}
    (_hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (ha₀Tilde : 0 < a₀Tilde)
    (hσTilde : σTilde ≠ 0) (hden : C * σTilde + D ≠ 0) (hnum : A * σTilde + B ≠ 0)
    (hden_phi : B * dphiTilde + s₂ * Real.sqrt a₀Tilde * A ≠ 0)
    (hdphi : dphi = s₁ * Real.sqrt a₀ / moebiusTransform A B C D σTilde)
    (hdphiTilde : dphiTilde = s₂ * Real.sqrt a₀Tilde / σTilde) :
    dphi =
      s₁ * Real.sqrt a₀ *
        ((D * dphiTilde + s₂ * Real.sqrt a₀Tilde * C) /
          (B * dphiTilde + s₂ * Real.sqrt a₀Tilde * A)) := by
  have hs₂_ne : s₂ ≠ 0 := by
    intro h0
    simp [h0] at hs₂
  have hsqrt_ne : Real.sqrt a₀Tilde ≠ 0 := (Real.sqrt_pos.mpr ha₀Tilde).ne'
  have hflux_ne : s₂ * Real.sqrt a₀Tilde ≠ 0 := mul_ne_zero hs₂_ne hsqrt_ne
  rw [hdphi, hdphiTilde, moebiusTransform_apply]
  rw [hdphiTilde] at hden_phi
  have hmob_ne : (A * σTilde + B) / (C * σTilde + D) ≠ 0 := div_ne_zero hnum hden
  rw [div_eq_iff hmob_ne]
  have hinner :
      (D * (s₂ * Real.sqrt a₀Tilde / σTilde) + s₂ * Real.sqrt a₀Tilde * C) /
        (B * (s₂ * Real.sqrt a₀Tilde / σTilde) + s₂ * Real.sqrt a₀Tilde * A) =
        (C * σTilde + D) / (A * σTilde + B) := by
    rw [div_eq_div_iff hden_phi hnum]
    field_simp
    ring
  rw [hinner, mul_assoc, div_mul_div_cancel₀ hnum, div_self hden, mul_one]

/-! ### Conformal Transformation of the Quartic Density ODE and Degree Reductions -/

private lemma sub_moebiusTransform_eq {𝕜 : Type*} [Field 𝕜] {A B C D σTilde σⱼ : 𝕜}
    (hC : C ≠ 0) (hj : A / C ≠ σⱼ) (hden : C * σTilde + D ≠ 0) :
    moebiusTransform A B C D σTilde - σⱼ =
      C * (A / C - σⱼ) * (σTilde - invMoebiusTransform A B C D σⱼ) / (C * σTilde + D) := by
  have hroot_den : -C * σⱼ + A ≠ 0 := by
    have h1 : -C * σⱼ + A = C * (A / C - σⱼ) := by
      rw [mul_sub, mul_div_cancel₀ _ hC]
      ring
    rw [h1]
    exact mul_ne_zero hC (sub_ne_zero.mpr hj)
  rw [moebiusTransform_apply, invMoebiusTransform_apply,
    div_sub', sub_div', mul_div_assoc', div_div,
    div_eq_div_iff hden (mul_ne_zero hroot_den hden), mul_sub C (A / C) σⱼ,
    mul_div_cancel₀ _ hC]
  · ring
  · exact hroot_den
  · exact hden

private lemma sub_moebiusTransform_of_eq_div {𝕜 : Type*} [Field 𝕜] {A B C D σTilde σⱼ : 𝕜}
    (hC : C ≠ 0) (hj : A / C = σⱼ) (hden : C * σTilde + D ≠ 0) :
    moebiusTransform A B C D σTilde - σⱼ = (B * C - A * D) / (C * (C * σTilde + D)) := by
  rw [← hj, moebiusTransform_apply, div_sub_div _ _ hden hC]
  congr 1
  · ring
  · ring

/-- Form invariance of the factored quartic density ODE under a M\"obius transformation when
`A / C` does not coincide with any root `σ₁, σ₂, σ₃, σ₄` (Eqs. (S7)--(S10)). -/
theorem conformal_quartic_ode_transform {𝕜 : Type*} [Field 𝕜]
    {a₄ A B C D σ₁ σ₂ σ₃ σ₄ σ σTilde dσ dσTilde : 𝕜}
    (hC : C ≠ 0) (h₁ : A / C ≠ σ₁) (h₂ : A / C ≠ σ₂) (h₃ : A / C ≠ σ₃) (h₄ : A / C ≠ σ₄)
    (hden : C * σTilde + D ≠ 0)
    (hσ : σ = moebiusTransform A B C D σTilde)
    (hdσ : dσ = dσTilde / (C * σTilde + D) ^ 2) :
    dσ ^ 2 = a₄ * (σ - σ₁) * (σ - σ₂) * (σ - σ₃) * (σ - σ₄) ↔
      dσTilde ^ 2 =
        (a₄ * C ^ 4 * (A / C - σ₁) * (A / C - σ₂) * (A / C - σ₃) * (A / C - σ₄)) *
          (σTilde - invMoebiusTransform A B C D σ₁) *
          (σTilde - invMoebiusTransform A B C D σ₂) *
          (σTilde - invMoebiusTransform A B C D σ₃) *
          (σTilde - invMoebiusTransform A B C D σ₄) := by
  have hden4 : (C * σTilde + D) ^ 4 ≠ 0 := pow_ne_zero 4 hden
  rw [hdσ, hσ,
    sub_moebiusTransform_eq hC h₁ hden, sub_moebiusTransform_eq hC h₂ hden,
    sub_moebiusTransform_eq hC h₃ hden, sub_moebiusTransform_eq hC h₄ hden]
  have hlhs : (dσTilde / (C * σTilde + D) ^ 2) ^ 2 = dσTilde ^ 2 / (C * σTilde + D) ^ 4 := by
    rw [div_pow, ← pow_mul]
  have hrhs :
      a₄ *
          (C * (A / C - σ₁) * (σTilde - invMoebiusTransform A B C D σ₁) / (C * σTilde + D)) *
          (C * (A / C - σ₂) * (σTilde - invMoebiusTransform A B C D σ₂) / (C * σTilde + D)) *
          (C * (A / C - σ₃) * (σTilde - invMoebiusTransform A B C D σ₃) / (C * σTilde + D)) *
          (C * (A / C - σ₄) * (σTilde - invMoebiusTransform A B C D σ₄) / (C * σTilde + D)) =
        ((a₄ * C ^ 4 * (A / C - σ₁) * (A / C - σ₂) * (A / C - σ₃) * (A / C - σ₄)) *
          (σTilde - invMoebiusTransform A B C D σ₁) *
          (σTilde - invMoebiusTransform A B C D σ₂) *
          (σTilde - invMoebiusTransform A B C D σ₃) *
          (σTilde - invMoebiusTransform A B C D σ₄)) / (C * σTilde + D) ^ 4 := by
    field_simp
  rw [hlhs, hrhs]
  exact div_left_inj₀ hden4

/-- Conformal reduction from a quartic density ODE to a cubic ODE (cubic NLSE, Eqs. (S11)--(S12))
when `A / C = σ₁` sends the simple root `σ₁` to infinity. -/
theorem conformal_quartic_to_cubic_ode {𝕜 : Type*} [Field 𝕜]
    {a₄ A B C D σ₁ σ₂ σ₃ σ₄ σ ρ dσ dρ : 𝕜}
    (hC : C ≠ 0) (h₁ : A / C = σ₁) (h₂ : A / C ≠ σ₂) (h₃ : A / C ≠ σ₃) (h₄ : A / C ≠ σ₄)
    (hden : C * ρ + D ≠ 0)
    (hσ : σ = moebiusTransform A B C D ρ)
    (hdσ : dσ = dρ / (C * ρ + D) ^ 2) :
    dσ ^ 2 = a₄ * (σ - σ₁) * (σ - σ₂) * (σ - σ₃) * (σ - σ₄) ↔
      dρ ^ 2 =
        (a₄ * C ^ 2 * (A / C - σ₂) * (A / C - σ₃) * (A / C - σ₄) * (B * C - A * D)) *
          (ρ - invMoebiusTransform A B C D σ₂) *
          (ρ - invMoebiusTransform A B C D σ₃) *
          (ρ - invMoebiusTransform A B C D σ₄) := by
  have hden4 : (C * ρ + D) ^ 4 ≠ 0 := pow_ne_zero 4 hden
  rw [hdσ, hσ,
    sub_moebiusTransform_of_eq_div hC h₁ hden, sub_moebiusTransform_eq hC h₂ hden,
    sub_moebiusTransform_eq hC h₃ hden, sub_moebiusTransform_eq hC h₄ hden]
  have hlhs : (dρ / (C * ρ + D) ^ 2) ^ 2 = dρ ^ 2 / (C * ρ + D) ^ 4 := by
    rw [div_pow, ← pow_mul]
  have hrhs :
      a₄ *
          ((B * C - A * D) / (C * (C * ρ + D))) *
          (C * (A / C - σ₂) * (ρ - invMoebiusTransform A B C D σ₂) / (C * ρ + D)) *
          (C * (A / C - σ₃) * (ρ - invMoebiusTransform A B C D σ₃) / (C * ρ + D)) *
          (C * (A / C - σ₄) * (ρ - invMoebiusTransform A B C D σ₄) / (C * ρ + D)) =
        ((a₄ * C ^ 2 * (A / C - σ₂) * (A / C - σ₃) * (A / C - σ₄) * (B * C - A * D)) *
          (ρ - invMoebiusTransform A B C D σ₂) *
          (ρ - invMoebiusTransform A B C D σ₃) *
          (ρ - invMoebiusTransform A B C D σ₄)) / (C * ρ + D) ^ 4 := by
    field_simp
  rw [hlhs, hrhs]
  exact div_left_inj₀ hden4

/-- Conformal reduction from a quartic density ODE with a double root `σ₁ = σ₂ = A / C` to a
quadratic ODE (linear Schr\"odinger equation, Eqs. (S13)--(S14)). -/
theorem conformal_quartic_to_quadratic_ode {𝕜 : Type*} [Field 𝕜]
    {a₄ A B C D σ₁ σ₂ σ₃ σ₄ σ lam dσ dlam : 𝕜}
    (hC : C ≠ 0) (h₁ : σ₁ = A / C) (h₂ : σ₂ = A / C) (h₃ : A / C ≠ σ₃) (h₄ : A / C ≠ σ₄)
    (hden : C * lam + D ≠ 0)
    (hσ : σ = moebiusTransform A B C D lam)
    (hdσ : dσ = dlam / (C * lam + D) ^ 2) :
    dσ ^ 2 = a₄ * (σ - σ₁) * (σ - σ₂) * (σ - σ₃) * (σ - σ₄) ↔
      dlam ^ 2 =
        (a₄ * (A / C - σ₃) * (A / C - σ₄) * (B * C - A * D) ^ 2) *
          (lam - invMoebiusTransform A B C D σ₃) *
          (lam - invMoebiusTransform A B C D σ₄) := by
  have hden4 : (C * lam + D) ^ 4 ≠ 0 := pow_ne_zero 4 hden
  rw [hdσ, hσ,
    sub_moebiusTransform_of_eq_div hC h₁.symm hden,
    sub_moebiusTransform_of_eq_div hC h₂.symm hden,
    sub_moebiusTransform_eq hC h₃ hden, sub_moebiusTransform_eq hC h₄ hden]
  have hlhs : (dlam / (C * lam + D) ^ 2) ^ 2 = dlam ^ 2 / (C * lam + D) ^ 4 := by
    rw [div_pow, ← pow_mul]
  have hrhs :
      a₄ *
          ((B * C - A * D) / (C * (C * lam + D))) *
          ((B * C - A * D) / (C * (C * lam + D))) *
          (C * (A / C - σ₃) * (lam - invMoebiusTransform A B C D σ₃) / (C * lam + D)) *
          (C * (A / C - σ₄) * (lam - invMoebiusTransform A B C D σ₄) / (C * lam + D)) =
        ((a₄ * (A / C - σ₃) * (A / C - σ₄) * (B * C - A * D) ^ 2) *
          (lam - invMoebiusTransform A B C D σ₃) *
          (lam - invMoebiusTransform A B C D σ₄)) / (C * lam + D) ^ 4 := by
    field_simp
  rw [hlhs, hrhs]
  exact div_left_inj₀ hden4

/-- Conformal reduction from a quartic density ODE with a triple root `σ₁ = σ₂ = σ₃ = A / C` to a
linear ODE (free/zero-energy linear Schr\"odinger limit). -/
theorem conformal_quartic_to_linear_ode {𝕜 : Type*} [Field 𝕜]
    {a₄ A B C D σ₁ σ₂ σ₃ σ₄ σ η dσ dη : 𝕜}
    (hC : C ≠ 0) (h₁ : σ₁ = A / C) (h₂ : σ₂ = A / C) (h₃ : σ₃ = A / C) (h₄ : A / C ≠ σ₄)
    (hden : C * η + D ≠ 0)
    (hσ : σ = moebiusTransform A B C D η)
    (hdσ : dσ = dη / (C * η + D) ^ 2) :
    dσ ^ 2 = a₄ * (σ - σ₁) * (σ - σ₂) * (σ - σ₃) * (σ - σ₄) ↔
      dη ^ 2 =
        (a₄ * (A / C - σ₄) * (B * C - A * D) ^ 3 / C ^ 2) *
          (η - invMoebiusTransform A B C D σ₄) := by
  have hden4 : (C * η + D) ^ 4 ≠ 0 := pow_ne_zero 4 hden
  rw [hdσ, hσ,
    sub_moebiusTransform_of_eq_div hC h₁.symm hden,
    sub_moebiusTransform_of_eq_div hC h₂.symm hden,
    sub_moebiusTransform_of_eq_div hC h₃.symm hden,
    sub_moebiusTransform_eq hC h₄ hden]
  have hlhs : (dη / (C * η + D) ^ 2) ^ 2 = dη ^ 2 / (C * η + D) ^ 4 := by
    rw [div_pow, ← pow_mul]
  have hrhs :
      a₄ *
          ((B * C - A * D) / (C * (C * η + D))) *
          ((B * C - A * D) / (C * (C * η + D))) *
          ((B * C - A * D) / (C * (C * η + D))) *
          (C * (A / C - σ₄) * (η - invMoebiusTransform A B C D σ₄) / (C * η + D)) =
        ((a₄ * (A / C - σ₄) * (B * C - A * D) ^ 3 / C ^ 2) *
          (η - invMoebiusTransform A B C D σ₄)) / (C * η + D) ^ 4 := by
    field_simp
  rw [hlhs, hrhs]
  exact div_left_inj₀ hden4

/-- Conformal reduction from a quartic density ODE with a quadruple root
`σ₁ = σ₂ = σ₃ = σ₄ = A / C` to a constant-right-hand-side ODE. -/
theorem conformal_quartic_to_constant_ode {𝕜 : Type*} [Field 𝕜]
    {a₄ A B C D σ₁ σ₂ σ₃ σ₄ σ η dσ dη : 𝕜}
    (hC : C ≠ 0) (h₁ : σ₁ = A / C) (h₂ : σ₂ = A / C) (h₃ : σ₃ = A / C) (h₄ : σ₄ = A / C)
    (hden : C * η + D ≠ 0)
    (hσ : σ = moebiusTransform A B C D η)
    (hdσ : dσ = dη / (C * η + D) ^ 2) :
    dσ ^ 2 = a₄ * (σ - σ₁) * (σ - σ₂) * (σ - σ₃) * (σ - σ₄) ↔
      dη ^ 2 = a₄ * (B * C - A * D) ^ 4 / C ^ 4 := by
  have hden4 : (C * η + D) ^ 4 ≠ 0 := pow_ne_zero 4 hden
  rw [hdσ, hσ,
    sub_moebiusTransform_of_eq_div hC h₁.symm hden,
    sub_moebiusTransform_of_eq_div hC h₂.symm hden,
    sub_moebiusTransform_of_eq_div hC h₃.symm hden,
    sub_moebiusTransform_of_eq_div hC h₄.symm hden]
  have hlhs : (dη / (C * η + D) ^ 2) ^ 2 = dη ^ 2 / (C * η + D) ^ 4 := by
    rw [div_pow, ← pow_mul]
  have hrhs :
      a₄ *
          ((B * C - A * D) / (C * (C * η + D))) *
          ((B * C - A * D) / (C * (C * η + D))) *
          ((B * C - A * D) / (C * (C * η + D))) *
          ((B * C - A * D) / (C * (C * η + D))) =
        (a₄ * (B * C - A * D) ^ 4 / C ^ 4) / (C * η + D) ^ 4 := by
    field_simp
  rw [hlhs, hrhs]
  exact div_left_inj₀ hden4

/-! ### Cross-Ratio Invariance, Elliptic Moduli, and Class-Change Example -/

/-- Bridge between the paper's four-point cross-ratio `crossRatio4 z₁ z₂ z₃ z₄` (Eq. (S15)) and
`Field.crossRatio z₁ z₄ z₂ z₃` from `PaperLib.Algebra.Field.CrossRatio`. -/
theorem crossRatio4_eq_field_crossRatio {𝕜 : Type*} [Field 𝕜] (z₁ z₂ z₃ z₄ : 𝕜) :
    crossRatio4 z₁ z₂ z₃ z₄ = Field.crossRatio z₁ z₄ z₂ z₃ := by
  rw [crossRatio4_apply, Field.crossRatio_def, div_mul_div_comm]

/-- Klein four-group symmetry of `crossRatio4`: simultaneously swapping `(z₁, z₂)` and `(z₃, z₄)`
preserves `crossRatio4`. -/
theorem crossRatio4_swap_pairs_12_34 {𝕜 : Type*} [Field 𝕜] (z₁ z₂ z₃ z₄ : 𝕜) :
    crossRatio4 z₂ z₁ z₄ z₃ = crossRatio4 z₁ z₂ z₃ z₄ := by
  rw [crossRatio4_eq_field_crossRatio, crossRatio4_eq_field_crossRatio,
    Field.crossRatio_swap_pairs]

/-- Klein four-group symmetry of `crossRatio4`: swapping the pairs `(z₁, z₂) ↔ (z₃, z₄)`
preserves `crossRatio4`. -/
theorem crossRatio4_swap_pairs_13_24 {𝕜 : Type*} [Field 𝕜] (z₁ z₂ z₃ z₄ : 𝕜) :
    crossRatio4 z₃ z₄ z₁ z₂ = crossRatio4 z₁ z₂ z₃ z₄ := by
  rw [crossRatio4_eq_field_crossRatio, crossRatio4_eq_field_crossRatio,
    Field.crossRatio_reverse]

/-- Klein four-group symmetry of `crossRatio4`: reversing `(z₁, z₂, z₃, z₄) ↦ (z₄, z₃, z₂, z₁)`
preserves `crossRatio4`. -/
theorem crossRatio4_reverse {𝕜 : Type*} [Field 𝕜] (z₁ z₂ z₃ z₄ : 𝕜) :
    crossRatio4 z₄ z₃ z₂ z₁ = crossRatio4 z₁ z₂ z₃ z₄ := by
  rw [crossRatio4_eq_field_crossRatio, crossRatio4_eq_field_crossRatio,
    Field.crossRatio_swap_both]

/-- **M\"obius invariance of `crossRatio4`**: any non-degenerate linear fractional map
(`A * D - B * C ≠ 0`) with nonvanishing denominators `C * zⱼ + D ≠ 0` preserves
`crossRatio4 z₁ z₂ z₃ z₄`. -/
theorem crossRatio4_moebius_invariant {𝕜 : Type*} [Field 𝕜] {A B C D z₁ z₂ z₃ z₄ : 𝕜}
    (hdet : A * D - B * C ≠ 0)
    (h₁ : C * z₁ + D ≠ 0) (h₂ : C * z₂ + D ≠ 0) (h₃ : C * z₃ + D ≠ 0) (h₄ : C * z₄ + D ≠ 0) :
    crossRatio4 (moebiusTransform A B C D z₁) (moebiusTransform A B C D z₂)
      (moebiusTransform A B C D z₃) (moebiusTransform A B C D z₄) =
      crossRatio4 z₁ z₂ z₃ z₄ := by
  simp only [crossRatio4_eq_field_crossRatio, moebiusTransform_apply]
  exact Field.crossRatio_moebius hdet h₁ h₄ h₂ h₃

/-- Expression for the squared elliptic modulus $k^2 = (\Lambda - 1) / \Lambda$ in terms of the
four-point cross-ratio $\Lambda$ (Eq. (S16)). -/
theorem ellipticModulusSq_eq_crossRatio_sub_one_div {𝕜 : Type*} [Field 𝕜] {σ₁ σ₂ σ₃ σ₄ : 𝕜}
    (h₃₁ : σ₃ ≠ σ₁) (h₄₂ : σ₄ ≠ σ₂) (h₃₂ : σ₃ ≠ σ₂) (h₄₁ : σ₄ ≠ σ₁) :
    ellipticModulusSq σ₁ σ₂ σ₃ σ₄ =
      (crossRatio4 σ₁ σ₂ σ₃ σ₄ - 1) / crossRatio4 σ₁ σ₂ σ₃ σ₄ := by
  have d₃₁ : σ₃ - σ₁ ≠ 0 := sub_ne_zero.mpr h₃₁
  have d₄₂ : σ₄ - σ₂ ≠ 0 := sub_ne_zero.mpr h₄₂
  have d₃₂ : σ₃ - σ₂ ≠ 0 := sub_ne_zero.mpr h₃₂
  have d₄₁ : σ₄ - σ₁ ≠ 0 := sub_ne_zero.mpr h₄₁
  rw [ellipticModulusSq_apply, crossRatio4_apply]
  field_simp
  ring

/-- Expression for the complementary squared elliptic modulus $k'^2 = \Lambda^{-1}$ in terms of
the four-point cross-ratio $\Lambda$ (Eq. (S17)). -/
theorem complementaryModulusSq_eq_inv_crossRatio {𝕜 : Type*} [Field 𝕜] (σ₁ σ₂ σ₃ σ₄ : 𝕜) :
    complementaryModulusSq σ₁ σ₂ σ₃ σ₄ = (crossRatio4 σ₁ σ₂ σ₃ σ₄)⁻¹ := by
  rw [complementaryModulusSq_apply, crossRatio4_apply, mul_inv, inv_div, inv_div]
  ring

/-- Pythagorean identity $k^2 + k'^2 = 1$ relating the squared elliptic modulus and its
complementary modulus. -/
theorem ellipticModulusSq_add_complementaryModulusSq {𝕜 : Type*} [Field 𝕜] {σ₁ σ₂ σ₃ σ₄ : 𝕜}
    (h₃₁ : σ₃ ≠ σ₁) (h₄₂ : σ₄ ≠ σ₂) :
    ellipticModulusSq σ₁ σ₂ σ₃ σ₄ + complementaryModulusSq σ₁ σ₂ σ₃ σ₄ = 1 := by
  have d₃₁ : σ₃ - σ₁ ≠ 0 := sub_ne_zero.mpr h₃₁
  have d₄₂ : σ₄ - σ₂ ≠ 0 := sub_ne_zero.mpr h₄₂
  rw [ellipticModulusSq_apply, complementaryModulusSq_apply]
  field_simp
  ring

/-- Right-hand trigonometric limit $k^2 = 0$ when the upper roots coalesce (`σ₃ = σ₄`). -/
theorem ellipticModulusSq_trig_limit_right {𝕜 : Type*} [Field 𝕜] {σ₁ σ₂ σ₃ σ₄ : 𝕜}
    (h : σ₃ = σ₄) :
    ellipticModulusSq σ₁ σ₂ σ₃ σ₄ = 0 := by
  simp [ellipticModulusSq_apply, h]

/-- Left-hand trigonometric limit $k^2 = 0$ when the lower roots coalesce (`σ₁ = σ₂`). -/
theorem ellipticModulusSq_trig_limit_left {𝕜 : Type*} [Field 𝕜] {σ₁ σ₂ σ₃ σ₄ : 𝕜}
    (h : σ₁ = σ₂) :
    ellipticModulusSq σ₁ σ₂ σ₃ σ₄ = 0 := by
  simp [ellipticModulusSq_apply, h]

/-- Hyperbolic (solitonic) limit $k^2 = 1$ when the middle roots coalesce (`σ₂ = σ₃`) with
`σ₄ ≠ σ₂` and `σ₃ ≠ σ₁`. -/
theorem ellipticModulusSq_hyp_limit {𝕜 : Type*} [Field 𝕜] {σ₁ σ₂ σ₃ σ₄ : 𝕜}
    (h : σ₂ = σ₃) (h₄₂ : σ₄ ≠ σ₂) (h₃₁ : σ₃ ≠ σ₁) :
    ellipticModulusSq σ₁ σ₂ σ₃ σ₄ = 1 := by
  have d₄₂ : σ₄ - σ₂ ≠ 0 := sub_ne_zero.mpr h₄₂
  have d₂₁ : σ₂ - σ₁ ≠ 0 := sub_ne_zero.mpr (h ▸ h₃₁)
  rw [ellipticModulusSq_apply, ← h, div_self d₄₂, div_self d₂₁, mul_one]

/-- Explicit complex M\"obius transformation (`A = -2 + 3i`, `B = 3`, `C = -2 + i`, `D = 3`,
det `A D - B C = 6i ≠ 0`) realizing the class-changing conformal duality of Fig. 1: it maps the
four distinct real roots `(0, 1, 3/2, 3)` ($\Delta > 0$ for any $a_4 \neq 0$) to
`(1, 2 + i, 3, 2 - i)` ($\Delta < 0$), preserving both the cross-ratio $\Lambda = 2$ and the
elliptic modulus $k^2 = 1/2$. -/
theorem conformal_class_change_fig1 (a₄ a₄Tilde : ℝ) (ha₄ : a₄ ≠ 0) (ha₄Tilde : a₄Tilde ≠ 0) :
    let A : ℂ := -2 + 3 * Complex.I
    let B : ℂ := 3
    let C : ℂ := -2 + Complex.I
    let D : ℂ := 3
    A * D - B * C = 6 * Complex.I ∧
      A * D - B * C ≠ 0 ∧
      moebiusTransform A B C D 0 = 1 ∧
      moebiusTransform A B C D 1 = 2 + Complex.I ∧
      moebiusTransform A B C D (3 / 2) = 3 ∧
      moebiusTransform A B C D 3 = 2 - Complex.I ∧
      0 < quarticRootDiscriminant a₄ 0 1 (3 / 2) 3 ∧
      quarticRootDiscriminant (a₄Tilde : ℂ) 1 (2 + Complex.I) 3 (2 - Complex.I) =
        ((-256 * a₄Tilde ^ 6 : ℝ) : ℂ) ∧
      -256 * a₄Tilde ^ 6 < 0 ∧
      crossRatio4 (0 : ℂ) 1 (3 / 2) 3 = 2 ∧
      crossRatio4 (1 : ℂ) (2 + Complex.I) 3 (2 - Complex.I) = 2 ∧
      ellipticModulusSq (0 : ℂ) 1 (3 / 2) 3 = 1 / 2 ∧
      ellipticModulusSq (1 : ℂ) (2 + Complex.I) 3 (2 - Complex.I) = 1 / 2 := by
  dsimp only
  have hdet_eq :
      (-2 + 3 * Complex.I) * 3 - 3 * (-2 + Complex.I) = 6 * Complex.I := by
    ring
  have hdet_ne : (-2 + 3 * Complex.I) * 3 - 3 * (-2 + Complex.I) ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hm0 : moebiusTransform (-2 + 3 * Complex.I) 3 (-2 + Complex.I) 3 0 = 1 := by
    rw [moebiusTransform_apply]
    norm_num
  have hm1 : moebiusTransform (-2 + 3 * Complex.I) 3 (-2 + Complex.I) 3 1 = 2 + Complex.I := by
    have hden : (-2 + Complex.I) * 1 + 3 ≠ 0 := by
      intro h
      have him := congr_arg Complex.im h
      norm_num at him
    rw [moebiusTransform_apply, div_eq_iff hden]
    apply Complex.ext <;> norm_num
  have hm32 : moebiusTransform (-2 + 3 * Complex.I) 3 (-2 + Complex.I) 3 (3 / 2) = 3 := by
    have hden : (-2 + Complex.I) * (3 / 2) + 3 ≠ 0 := by
      intro h
      have him := congr_arg Complex.im h
      norm_num at him
    rw [moebiusTransform_apply, div_eq_iff hden]
    ring
  have hm3 : moebiusTransform (-2 + 3 * Complex.I) 3 (-2 + Complex.I) 3 3 = 2 - Complex.I := by
    have hden : (-2 + Complex.I) * 3 + 3 ≠ 0 := by
      intro h
      have him := congr_arg Complex.im h
      norm_num at him
    rw [moebiusTransform_apply, div_eq_iff hden]
    apply Complex.ext <;> norm_num
  have hdisc_pos : 0 < quarticRootDiscriminant a₄ 0 1 (3 / 2) 3 := by
    rw [quarticRootDiscriminant_apply]
    have ha4_6 : 0 < a₄ ^ 6 := by positivity
    have hval :
        ((0 - 1 : ℝ) * (0 - 3 / 2) * (0 - 3) * (1 - 3 / 2) * (1 - 3) * (3 / 2 - 3)) ^ 2 =
          729 / 16 := by
      norm_num
    rw [hval]
    positivity
  have hdisc_neg :
      quarticRootDiscriminant (a₄Tilde : ℂ) 1 (2 + Complex.I) 3 (2 - Complex.I) =
        ((-256 * a₄Tilde ^ 6 : ℝ) : ℂ) := by
    rw [quarticRootDiscriminant_apply]
    have hprod :
        ((1 : ℂ) - (2 + Complex.I)) * (1 - 3) * (1 - (2 - Complex.I)) *
            ((2 + Complex.I) - 3) * ((2 + Complex.I) - (2 - Complex.I)) *
            (3 - (2 - Complex.I)) =
          16 * Complex.I := by
      apply Complex.ext <;> norm_num
    rw [hprod]
    push_cast
    linear_combination (256 * (a₄Tilde : ℂ) ^ 6) * Complex.I_sq
  have hneg_real : -256 * a₄Tilde ^ 6 < 0 := by
    have ha4_6 : 0 < a₄Tilde ^ 6 := by positivity
    linarith
  have hcr0 : crossRatio4 (0 : ℂ) 1 (3 / 2) 3 = 2 := by
    rw [crossRatio4_apply]
    norm_num
  have hcr1 : crossRatio4 (1 : ℂ) (2 + Complex.I) 3 (2 - Complex.I) = 2 := by
    rw [crossRatio4_apply]
    have hd1 : (3 : ℂ) - (2 + Complex.I) ≠ 0 := by
      intro h
      have him := congr_arg Complex.im h
      norm_num at him
    have hd2 : (2 - Complex.I) - (1 : ℂ) ≠ 0 := by
      intro h
      have him := congr_arg Complex.im h
      norm_num at him
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hd1 hd2)]
    apply Complex.ext <;> norm_num
  have hk0 : ellipticModulusSq (0 : ℂ) 1 (3 / 2) 3 = 1 / 2 := by
    rw [ellipticModulusSq_apply]
    norm_num
  have hk1 : ellipticModulusSq (1 : ℂ) (2 + Complex.I) 3 (2 - Complex.I) = 1 / 2 := by
    rw [ellipticModulusSq_apply]
    have hd1 : (2 - Complex.I) - (2 + Complex.I) ≠ 0 := by
      intro h
      have him := congr_arg Complex.im h
      norm_num at him
    have hd2 : (3 : ℂ) - (1 : ℂ) ≠ 0 := by norm_num
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hd1 hd2)]
    apply Complex.ext <;> norm_num
  exact ⟨hdet_eq, hdet_ne, hm0, hm1, hm32, hm3, hdisc_pos, hdisc_neg, hneg_real,
    hcr0, hcr1, hk0, hk1⟩

end Papers.arxiv_2306_17720
