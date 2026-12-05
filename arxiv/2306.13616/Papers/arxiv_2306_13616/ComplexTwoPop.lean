module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungjae Lee, Katharina Krischer, "Chimera
   Dynamics of Generalized Kuramoto-Sakaguchi Oscillators in Two-population Networks",
   arXiv:2306.13616 (v1), https://arxiv.org/abs/2306.13616v1, DOI:
   https://doi.org/10.1088/1751-8121/acf4d6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13616.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Two-Population Kuramoto-Sakaguchi Dynamics, Symmetries, and Poisson Kernels

This module formalizes the analytical results of Section 3 (`sec:complex_system`) of
`IOPLaTeXGuidelines.tex` (`arXiv:2306.13616v1`):

1. **Norm and inner-product ODEs and reduction to the 2D Ott-Antonsen system
   (`subsec:stationary_breathing`, Eqs. `eq:WS_complex_two_pop_governing`–`eq:OA_two_pop`)**:
   - Exact time derivatives of $\|\boldsymbol{\psi}_1\|^2$, $\|\boldsymbol{\psi}_2\|^2$, and
     $\langle \boldsymbol{\psi}_1, \boldsymbol{\psi}_2 \rangle$ along solutions of
     `twoPopComplexRHS`.
   - Invariance of the synchronized unit sphere $\|\boldsymbol{\psi}_2\| = 1$ and reduction to
     the two-dimensional Abrams-Strogatz / Ott-Antonsen system for $(\rho_1, \Theta)$.
2. **Unitary equivariance and conserved quantities $C_1, C_2$ in $\mathbb{C}^2$
   (`eq:unitary_tr`, `eq:sym1`, `eq:sym2`)**:
   - Equivariance of `twoPopComplexRHS` under any unitary matrix $U \in U(M)$, instantiated in
     particular by the diagonal phase-shift transformation $\mathrm{diag}(e^{-i\theta_1},
     e^{-i\theta_2})$.
   - Lagrange / Cauchy-Schwarz factorization in $\mathbb{C}^2$, characterization of the
     invariant manifold $C_1 = C_2 = 0$ via complex collinearity, and flow invariance of the
     determinant locus $z_1 w_2 - z_2 w_1 = 0$.
3. **Marginal 1D and higher-dimensional Poisson kernel moment identities
   (`subsec:microscopic_complex`, Eqs. `eq:dist1`–`eq:higher_poisson_real`)**:
   - Reduction of the generalized Watanabe-Strogatz transformation along $\boldsymbol{\psi}_1$
     to the 1D disk Möbius map and differentiation of the inverse phase map to obtain
     `poissonKernel1D`.
   - 3D spherical-harmonic / Legendre generating function derivative (`eq:higher_poisson_real`)
     and exact radial-angular Poisson kernel moment integrals in $\mathbb{C}^1$, $\mathbb{C}^2$,
     and $\mathbb{R}^3$ (`eq:higher_poisson`, `eq:higher_poisson_real`), proving why the real
     Poisson kernel moment $\boldsymbol{\psi}$ differs from `realOrderScale (‖ψ‖ ^ 2) 3 • ψ`.

## Source correspondence

Formalizes `subsec:stationary_breathing`, `subsec:antiphase_chaos`, and
`subsec:microscopic_complex` (Eqs. `eq:WS_complex_two_pop_governing`, `eq:OA_two_pop`,
`eq:unitary_tr`, `eq:sym1`, `eq:sym2`, `eq:dist1`, `eq:normalized_Poisson`, `eq:higher_poisson`,
`eq:higher_poisson_real`) of `IOPLaTeXGuidelines.tex`
(`arXiv:2306.13616v1`).

## Formalization Notes

None (see `README.md#formalization-notes` for typographical errata in the source paper).
-/

public section

namespace Papers.arxiv_2306_13616

open scoped InnerProductSpace Matrix

/-! ### 1. Complex two-population norm and inner-product ODEs (`subsec:stationary_breathing`) -/

private lemma inner_self_eq_norm_sq_complex {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  simp

private lemma re_inner_twoPopComplexRHS_self {M : ℕ} (μ ν α : ℝ)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin M)) :
    (inner ℂ ψ₁ (twoPopComplexRHS μ ν α ψ₁ ψ₂)).re =
      (1 - ‖ψ₁‖ ^ 2) *
        (μ * Real.cos α * ‖ψ₁‖ ^ 2 +
          ν * (Complex.exp (-Complex.I * (α : ℂ)) * inner ℂ ψ₁ ψ₂).re) := by
  rw [twoPopComplexRHS_def, microVectorField_def, applyMat_complexCouplingMatrix,
    applyMat_complexCouplingMatrix]
  set e : ℂ := Complex.exp (-Complex.I * (α : ℂ))
  set g : EuclideanSpace ℂ (Fin M) := ((μ : ℂ) • (e • ψ₁)) + ((ν : ℂ) • (e • ψ₂))
  have hg : inner ℂ ψ₁ g =
      (μ : ℂ) * e * ((‖ψ₁‖ ^ 2 : ℝ) : ℂ) + (ν : ℂ) * e * inner ℂ ψ₁ ψ₂ := by
    simp only [g, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_complex]; ring
  have h1 : inner ℂ ψ₁ (-(inner ℂ g ψ₁) • ψ₁ + g) =
      -(star (inner ℂ ψ₁ g)) * ((‖ψ₁‖ ^ 2 : ℝ) : ℂ) + inner ℂ ψ₁ g := by
    rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_complex,
      ← inner_conj_symm g ψ₁, starRingEnd_apply]
  have hre : (-(star (inner ℂ ψ₁ g)) * ((‖ψ₁‖ ^ 2 : ℝ) : ℂ) + inner ℂ ψ₁ g).re =
      (1 - ‖ψ₁‖ ^ 2) * (inner ℂ ψ₁ g).re := by
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.conj_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def]; ring
  have hcos : e.re = Real.cos α := by
    have : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show e = Complex.exp (-Complex.I * (α : ℂ)) from rfl, this,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [h1, hre, hg]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hcos]
  ring

private lemma twoPopComplexRHS_expand {M : ℕ} (μ ν α : ℝ)
    (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin M)) :
    twoPopComplexRHS μ ν α ψ₁ ψ₂ =
      (-((μ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * ((‖ψ₁‖ ^ 2 : ℝ) : ℂ) +
          (ν : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * inner ℂ ψ₂ ψ₁) +
        (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) • ψ₁ +
      ((ν : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) • ψ₂ := by
  rw [twoPopComplexRHS_def, microVectorField_def, applyMat_complexCouplingMatrix,
    applyMat_complexCouplingMatrix]
  set e : ℂ := Complex.exp (-Complex.I * (α : ℂ))
  have he_star : star e = Complex.exp (Complex.I * (α : ℂ)) := by
    simp [e, ← Complex.exp_conj]
  set g : EuclideanSpace ℂ (Fin M) := (μ : ℂ) • (e • ψ₁) + (ν : ℂ) • (e • ψ₂)
  have hg : inner ℂ g ψ₁ =
      (μ : ℂ) * star e * ((‖ψ₁‖ ^ 2 : ℝ) : ℂ) + (ν : ℂ) * star e * inner ℂ ψ₂ ψ₁ := by
    simp only [g, inner_add_left, inner_smul_left, inner_self_eq_norm_sq_complex, starRingEnd_apply]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hg, he_star]
  simp only [g, smul_smul, add_smul, neg_add_rev]
  module

/-- Time derivative of $\|\boldsymbol{\psi}_1(t)\|^2$ along a solution of the two-population
complex Watanabe-Strogatz dynamics (`subsec:stationary_breathing`, line 320). -/
theorem hasDerivAt_norm_sq_twoPopComplex_fst {M : ℕ} {μ ν α t : ℝ}
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℂ (Fin M)}
    (hψ₁ : HasDerivAt ψ₁ (twoPopComplexRHS μ ν α (ψ₁ t) (ψ₂ t)) t) :
    HasDerivAt (fun s ↦ ‖ψ₁ s‖ ^ 2)
      (2 * (1 - ‖ψ₁ t‖ ^ 2) *
        (μ * Real.cos α * ‖ψ₁ t‖ ^ 2 +
          ν * (Complex.exp (-Complex.I * (α : ℂ)) * inner ℂ (ψ₁ t) (ψ₂ t)).re)) t := by
  have hd := hψ₁.norm_sq
  have hinner_re : inner ℝ (ψ₁ t) (twoPopComplexRHS μ ν α (ψ₁ t) (ψ₂ t)) =
      (inner ℂ (ψ₁ t) (twoPopComplexRHS μ ν α (ψ₁ t) (ψ₂ t))).re := by
    simp only [PiLp.inner_apply, Complex.inner, Complex.re_sum, RCLike.inner_apply]
  have hval : 2 * inner ℝ (ψ₁ t) (twoPopComplexRHS μ ν α (ψ₁ t) (ψ₂ t)) =
      2 * (1 - ‖ψ₁ t‖ ^ 2) * (μ * Real.cos α * ‖ψ₁ t‖ ^ 2 +
        ν * (Complex.exp (-Complex.I * (α : ℂ)) * inner ℂ (ψ₁ t) (ψ₂ t)).re) := by
    rw [hinner_re, re_inner_twoPopComplexRHS_self]; ring
  simpa only [hval] using hd

/-- Time derivative of $\|\boldsymbol{\psi}_2(t)\|^2$ along a solution of the two-population
complex Watanabe-Strogatz dynamics (`subsec:stationary_breathing`, line 321). -/
theorem hasDerivAt_norm_sq_twoPopComplex_snd {M : ℕ} {μ ν α t : ℝ}
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℂ (Fin M)}
    (hψ₂ : HasDerivAt ψ₂ (twoPopComplexRHS μ ν α (ψ₂ t) (ψ₁ t)) t) :
    HasDerivAt (fun s ↦ ‖ψ₂ s‖ ^ 2)
      (2 * (1 - ‖ψ₂ t‖ ^ 2) *
        (μ * Real.cos α * ‖ψ₂ t‖ ^ 2 +
          ν * (Complex.exp (-Complex.I * (α : ℂ)) * inner ℂ (ψ₂ t) (ψ₁ t)).re)) t :=
  hasDerivAt_norm_sq_twoPopComplex_fst hψ₂

/-- Unit-sphere invariance for a synchronized population $\|\boldsymbol{\psi}_2(t)\| = 1$:
the derivative of $\|\boldsymbol{\psi}_2(t)\|^2$ vanishes identically. -/
theorem hasDerivAt_norm_sq_twoPopComplex_unit_sphere {M : ℕ} {μ ν α t : ℝ}
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℂ (Fin M)}
    (hψ₂ : HasDerivAt ψ₂ (twoPopComplexRHS μ ν α (ψ₂ t) (ψ₁ t)) t)
    (hunit : ‖ψ₂ t‖ = 1) :
    HasDerivAt (fun s ↦ ‖ψ₂ s‖ ^ 2) 0 t := by
  simpa only [hunit, one_pow, sub_self, mul_zero, zero_mul] using
    hasDerivAt_norm_sq_twoPopComplex_snd hψ₂

/-- Time derivative of the complex cross-inner-product $\langle \boldsymbol{\psi}_1(t),
\boldsymbol{\psi}_2(t) \rangle$ along solutions of `twoPopComplexRHS`
(`subsec:stationary_breathing`, lines 324–325). -/
theorem hasDerivAt_inner_twoPopComplex {M : ℕ} {μ ν α t : ℝ}
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℂ (Fin M)}
    (hψ₁ : HasDerivAt ψ₁ (twoPopComplexRHS μ ν α (ψ₁ t) (ψ₂ t)) t)
    (hψ₂ : HasDerivAt ψ₂ (twoPopComplexRHS μ ν α (ψ₂ t) (ψ₁ t)) t) :
    HasDerivAt (fun s ↦ inner ℂ (ψ₁ s) (ψ₂ s))
      ((μ : ℂ) *
          (((1 - ‖ψ₁ t‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
            ((1 - ‖ψ₂ t‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))) *
          inner ℂ (ψ₁ t) (ψ₂ t) +
        (ν : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
          (((‖ψ₁ t‖ ^ 2 : ℝ) : ℂ) - inner ℂ (ψ₁ t) (ψ₂ t) ^ 2) +
        (ν : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
          (((‖ψ₂ t‖ ^ 2 : ℝ) : ℂ) - inner ℂ (ψ₁ t) (ψ₂ t) ^ 2)) t := by
  have hd := hψ₁.inner ℂ hψ₂
  rw [twoPopComplexRHS_expand, twoPopComplexRHS_expand, add_comm] at hd
  set e : ℂ := Complex.exp (-Complex.I * (α : ℂ))
  set eb : ℂ := Complex.exp (Complex.I * (α : ℂ))
  set w : ℂ := inner ℂ (ψ₁ t) (ψ₂ t)
  set r₁ : ℂ := ((‖ψ₁ t‖ ^ 2 : ℝ) : ℂ)
  set r₂ : ℂ := ((‖ψ₂ t‖ ^ 2 : ℝ) : ℂ)
  have hconj_e : star e = eb := by simp [e, eb, ← Complex.exp_conj]
  have hconj_eb : star eb = e := by simp [e, eb, ← Complex.exp_conj]
  have hw_symm : inner ℂ (ψ₂ t) (ψ₁ t) = star w := by simp [w, inner_conj_symm]
  have hval :
      inner ℂ
          ((-((μ : ℂ) * eb * r₁ + (ν : ℂ) * eb * inner ℂ (ψ₂ t) (ψ₁ t)) + (μ : ℂ) * e) • ψ₁ t +
            ((ν : ℂ) * e) • ψ₂ t)
          (ψ₂ t) +
        inner ℂ (ψ₁ t)
          ((-((μ : ℂ) * eb * r₂ + (ν : ℂ) * eb * w) + (μ : ℂ) * e) • ψ₂ t +
            ((ν : ℂ) * e) • ψ₁ t) =
      (μ : ℂ) * (((1 - ‖ψ₁ t‖ ^ 2 : ℝ) : ℂ) * e + ((1 - ‖ψ₂ t‖ ^ 2 : ℝ) : ℂ) * eb) * w +
        (ν : ℂ) * e * (r₁ - w ^ 2) + (ν : ℂ) * eb * (r₂ - w ^ 2) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_complex, starRingEnd_apply]
    rw [hw_symm]
    simp only [star_add, star_neg, star_mul, hconj_e, hconj_eb, star_star]
    rw [show star r₁ = r₁ by simp [r₁], show star (μ : ℂ) = (μ : ℂ) by simp,
      show star (ν : ℂ) = (ν : ℂ) by simp, show ((1 - ‖ψ₁ t‖ ^ 2 : ℝ) : ℂ) = 1 - r₁ by simp [r₁],
      show ((1 - ‖ψ₂ t‖ ^ 2 : ℝ) : ℂ) = 1 - r₂ by simp [r₂]]
    dsimp only [w, r₁, r₂]
    ring
  simpa only [hval] using hd

/-- Reduction of the two-population complex Watanabe-Strogatz system on the synchronized-incoherent
manifold ($\|\boldsymbol{\psi}_2\| = 1$, $\|\boldsymbol{\psi}_1\| = \rho_1 > 0$,
$\langle \boldsymbol{\psi}_1, \boldsymbol{\psi}_2 \rangle = \rho_1 e^{i\Theta}$) to the 2D
Abrams-Strogatz Ott-Antonsen equations (`eq:OA_two_pop`). -/
theorem oa_twoPop_reduction {M : ℕ} {μ ν α t ρ₁' Θ' : ℝ}
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℂ (Fin M)} {ρ₁ Θ : ℝ → ℝ}
    (hψ₁ : HasDerivAt ψ₁ (twoPopComplexRHS μ ν α (ψ₁ t) (ψ₂ t)) t)
    (hψ₂ : HasDerivAt ψ₂ (twoPopComplexRHS μ ν α (ψ₂ t) (ψ₁ t)) t)
    (hunit : ‖ψ₂ t‖ = 1)
    (hρ₁_pos : 0 < ρ₁ t)
    (hρ₁_deriv : HasDerivAt ρ₁ ρ₁' t)
    (hΘ_deriv : HasDerivAt Θ Θ' t)
    (hnorm : ∀ s, ‖ψ₁ s‖ = ρ₁ s)
    (hinner : ∀ s, inner ℂ (ψ₁ s) (ψ₂ s) = (ρ₁ s : ℂ) * Complex.exp (Complex.I * (Θ s : ℂ))) :
    ρ₁' = ((1 - ρ₁ t ^ 2) / ρ₁ t) *
        (μ * Real.cos α * ρ₁ t ^ 2 + ν * ρ₁ t * Real.cos (Θ t - α)) ∧
      Θ' = μ * Real.sin α * (ρ₁ t ^ 2 - 1) +
        ν * (-2 * ρ₁ t * Real.sin (Θ t + α) +
          Real.sin (Θ t - α) * (-1 / ρ₁ t - ρ₁ t)) := by
  have hρ₁_ne : ρ₁ t ≠ 0 := ne_of_gt hρ₁_pos
  have hd_norm : HasDerivAt (fun s ↦ ρ₁ s ^ 2)
      (2 * (1 - ‖ψ₁ t‖ ^ 2) *
        (μ * Real.cos α * ‖ψ₁ t‖ ^ 2 +
          ν * (Complex.exp (-Complex.I * (α : ℂ)) * inner ℂ (ψ₁ t) (ψ₂ t)).re)) t :=
    (funext fun s ↦ congrArg (· ^ 2) (hnorm s)) ▸ hasDerivAt_norm_sq_twoPopComplex_fst hψ₁
  have hd_ρ₁_sq : HasDerivAt (fun s ↦ ρ₁ s ^ 2) (2 * ρ₁ t * ρ₁') t := by
    convert hρ₁_deriv.fun_pow 2 using 1; simp
  have h_eq1 := hd_ρ₁_sq.unique hd_norm
  rw [hnorm t, hinner t] at h_eq1
  have hexp_re : (Complex.exp (-Complex.I * (α : ℂ)) *
      ((ρ₁ t : ℂ) * Complex.exp (Complex.I * (Θ t : ℂ)))).re =
      ρ₁ t * Real.cos (Θ t - α) := by
    have hmul : Complex.exp (-Complex.I * (α : ℂ)) *
        ((ρ₁ t : ℂ) * Complex.exp (Complex.I * (Θ t : ℂ))) =
        (ρ₁ t : ℂ) * Complex.exp (((Θ t - α : ℝ) : ℂ) * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hexp_re] at h_eq1
  have hρ₁_eq : ρ₁' = ((1 - ρ₁ t ^ 2) / ρ₁ t) *
      (μ * Real.cos α * ρ₁ t ^ 2 + ν * ρ₁ t * Real.cos (Θ t - α)) := by
    field_simp [hρ₁_ne] at h_eq1 ⊢
    linarith
  refine ⟨hρ₁_eq, ?_⟩
  have hd_inner : HasDerivAt (fun s ↦ (ρ₁ s : ℂ) * Complex.exp (Complex.I * (Θ s : ℂ)))
      ((μ : ℂ) *
          (((1 - ‖ψ₁ t‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
            ((1 - ‖ψ₂ t‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))) *
          inner ℂ (ψ₁ t) (ψ₂ t) +
        (ν : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
          (((‖ψ₁ t‖ ^ 2 : ℝ) : ℂ) - inner ℂ (ψ₁ t) (ψ₂ t) ^ 2) +
        (ν : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
          (((‖ψ₂ t‖ ^ 2 : ℝ) : ℂ) - inner ℂ (ψ₁ t) (ψ₂ t) ^ 2)) t :=
    (funext hinner) ▸ hasDerivAt_inner_twoPopComplex hψ₁ hψ₂
  have hd_prod : HasDerivAt (fun s ↦ (ρ₁ s : ℂ) * Complex.exp (Complex.I * (Θ s : ℂ)))
      ((ρ₁' : ℂ) * Complex.exp (Complex.I * (Θ t : ℂ)) +
        (ρ₁ t : ℂ) * (Complex.exp (Complex.I * (Θ t : ℂ)) * (Complex.I * (Θ' : ℂ)))) t :=
    (hρ₁_deriv.ofReal_comp).mul
      ((Complex.hasDerivAt_exp _).comp t ((hΘ_deriv.ofReal_comp).const_mul Complex.I))
  have h_eq2 := hd_prod.unique hd_inner
  rw [hnorm t, hunit, hinner t] at h_eq2
  have h_eq2_rot := congrArg (fun z : ℂ ↦ z * Complex.exp (-Complex.I * (Θ t : ℂ))) h_eq2
  have hexp_cancel :
      Complex.exp (Complex.I * (Θ t : ℂ)) * Complex.exp (-Complex.I * (Θ t : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (Θ t : ℂ) + -Complex.I * (Θ t : ℂ) = 0 by ring,
      Complex.exp_zero]
  have h_lhs :
      ((ρ₁' : ℂ) * Complex.exp (Complex.I * (Θ t : ℂ)) +
          (ρ₁ t : ℂ) * (Complex.exp (Complex.I * (Θ t : ℂ)) * (Complex.I * (Θ' : ℂ)))) *
        Complex.exp (-Complex.I * (Θ t : ℂ)) =
      (ρ₁' : ℂ) + (ρ₁ t : ℂ) * (Θ' : ℂ) * Complex.I := by
    calc ((ρ₁' : ℂ) * Complex.exp (Complex.I * (Θ t : ℂ)) +
            (ρ₁ t : ℂ) * (Complex.exp (Complex.I * (Θ t : ℂ)) * (Complex.I * (Θ' : ℂ)))) *
          Complex.exp (-Complex.I * (Θ t : ℂ))
        = (ρ₁' : ℂ) * (Complex.exp (Complex.I * (Θ t : ℂ)) * Complex.exp (-Complex.I * (Θ t : ℂ))) +
            (ρ₁ t : ℂ) * (Θ' : ℂ) * Complex.I *
              (Complex.exp (Complex.I * (Θ t : ℂ)) * Complex.exp (-Complex.I * (Θ t : ℂ))) := by
            ring
      _ = (ρ₁' : ℂ) + (ρ₁ t : ℂ) * (Θ' : ℂ) * Complex.I := by rw [hexp_cancel]; ring
  rw [h_lhs] at h_eq2_rot
  have h_im := congrArg Complex.im h_eq2_rot
  have h_lhs_im : ((ρ₁' : ℂ) + (ρ₁ t : ℂ) * (Θ' : ℂ) * Complex.I).im = ρ₁ t * Θ' := by simp
  rw [h_lhs_im] at h_im
  have hexp_sq : ((ρ₁ t : ℂ) * Complex.exp (Complex.I * (Θ t : ℂ))) ^ 2 =
      ((ρ₁ t ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * (Θ t : ℂ)) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
  have h_rhs_simp :
      ((μ : ℂ) *
            (((1 - ρ₁ t ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
              ((1 - 1 ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (α : ℂ))) *
            ((ρ₁ t : ℂ) * Complex.exp (Complex.I * (Θ t : ℂ))) +
          (ν : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
            (((ρ₁ t ^ 2 : ℝ) : ℂ) - ((ρ₁ t : ℂ) * Complex.exp (Complex.I * (Θ t : ℂ))) ^ 2) +
          (ν : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
            (((1 ^ 2 : ℝ) : ℂ) - ((ρ₁ t : ℂ) * Complex.exp (Complex.I * (Θ t : ℂ))) ^ 2)) *
        Complex.exp (-Complex.I * (Θ t : ℂ)) =
      (μ : ℂ) * ((1 - ρ₁ t ^ 2 : ℝ) : ℂ) * (ρ₁ t : ℂ) *
          Complex.exp (((-α : ℝ) : ℂ) * Complex.I) +
        (ν : ℂ) * ((ρ₁ t ^ 2 : ℝ) : ℂ) * Complex.exp (((-(Θ t + α) : ℝ) : ℂ) * Complex.I) -
        (ν : ℂ) * ((ρ₁ t ^ 2 : ℝ) : ℂ) * Complex.exp (((Θ t - α : ℝ) : ℂ) * Complex.I) +
        (ν : ℂ) * Complex.exp (((-(Θ t - α) : ℝ) : ℂ) * Complex.I) -
        (ν : ℂ) * ((ρ₁ t ^ 2 : ℝ) : ℂ) * Complex.exp (((Θ t + α : ℝ) : ℂ) * Complex.I) := by
    rw [hexp_sq]
    have h1 : (((1 - 1 ^ 2 : ℝ) : ℂ)) = 0 := by norm_num
    rw [h1, zero_mul, add_zero]
    simp only [one_pow, Complex.ofReal_one]
    have ha : Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (Θ t : ℂ)) *
        Complex.exp (-Complex.I * (Θ t : ℂ)) = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
      rw [mul_assoc, hexp_cancel, mul_one]; congr 1; push_cast; ring
    have hb : Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (Θ t : ℂ)) =
        Complex.exp (((-(Θ t + α) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hc : Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (2 * Complex.I * (Θ t : ℂ)) *
        Complex.exp (-Complex.I * (Θ t : ℂ)) = Complex.exp (((Θ t - α : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hd' : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (Θ t : ℂ)) =
        Complex.exp (((-(Θ t - α) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (2 * Complex.I * (Θ t : ℂ)) *
        Complex.exp (-Complex.I * (Θ t : ℂ)) = Complex.exp (((Θ t + α : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc ((μ : ℂ) * (((1 - ρ₁ t ^ 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (α : ℂ))) *
              ((ρ₁ t : ℂ) * Complex.exp (Complex.I * (Θ t : ℂ))) +
            (ν : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) *
              (((ρ₁ t ^ 2 : ℝ) : ℂ) -
                ((ρ₁ t ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * (Θ t : ℂ))) +
            (ν : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
              (1 - ((ρ₁ t ^ 2 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * (Θ t : ℂ)))) *
          Complex.exp (-Complex.I * (Θ t : ℂ))
        = (μ : ℂ) * ((1 - ρ₁ t ^ 2 : ℝ) : ℂ) * (ρ₁ t : ℂ) *
              (Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (Θ t : ℂ)) *
                Complex.exp (-Complex.I * (Θ t : ℂ))) +
            (ν : ℂ) * ((ρ₁ t ^ 2 : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (Θ t : ℂ))) -
            (ν : ℂ) * ((ρ₁ t ^ 2 : ℝ) : ℂ) *
              (Complex.exp (-Complex.I * (α : ℂ)) * Complex.exp (2 * Complex.I * (Θ t : ℂ)) *
                Complex.exp (-Complex.I * (Θ t : ℂ))) +
            (ν : ℂ) * (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-Complex.I * (Θ t : ℂ))) -
            (ν : ℂ) * ((ρ₁ t ^ 2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (2 * Complex.I * (Θ t : ℂ)) *
                Complex.exp (-Complex.I * (Θ t : ℂ))) := by ring
      _ = _ := by rw [ha, hb, hc, hd', he]
  rw [h_rhs_simp] at h_im
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg, zero_mul, mul_zero, add_zero] at h_im
  field_simp [hρ₁_ne] at h_im ⊢
  linear_combination h_im

/-! ### 2. Unitary symmetry and conserved quantities $C_1, C_2$ in $\mathbb{C}^2$ -/

/-- Unitary matrices preserve the Hermitian inner product on `EuclideanSpace ℂ (Fin M)`. -/
theorem inner_applyMat_unitary {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ)
    (x y : EuclideanSpace ℂ (Fin M)) :
    inner ℂ (applyMat U.1 x) (applyMat U.1 y) = inner ℂ x y := by
  rw [inner_applyMat_left, ← applyMat_mul]
  have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [hU, applyMat_one]

/-- Unitary equivariance of the two-population complex Watanabe-Strogatz vector field
(`eq:unitary_tr`). -/
theorem twoPopComplexRHS_unitary_equivariant {M : ℕ} (μ ν α : ℝ)
    (U : Matrix.unitaryGroup (Fin M) ℂ) (ψ₁ ψ₂ : EuclideanSpace ℂ (Fin M)) :
    twoPopComplexRHS μ ν α (applyMat U.1 ψ₁) (applyMat U.1 ψ₂) =
      applyMat U.1 (twoPopComplexRHS μ ν α ψ₁ ψ₂) := by
  rw [twoPopComplexRHS_def, twoPopComplexRHS_def, microVectorField_def, microVectorField_def,
    applyMat_complexCouplingMatrix, applyMat_complexCouplingMatrix,
    applyMat_complexCouplingMatrix, applyMat_complexCouplingMatrix]
  set e : ℂ := Complex.exp (-Complex.I * (α : ℂ))
  have hcomm :
      (μ : ℂ) • (e • applyMat U.1 ψ₁) + (ν : ℂ) • (e • applyMat U.1 ψ₂) =
        applyMat U.1 ((μ : ℂ) • (e • ψ₁) + (ν : ℂ) • (e • ψ₂)) := by
    simp only [applyMat_add, applyMat_smul_vec]
  rw [hcomm, inner_applyMat_unitary]
  simp only [applyMat_add, applyMat_smul_vec]

/-- Diagonal unitary phase-shift transformation $\mathrm{diag}(e^{-i\theta_1}, e^{-i\theta_2})
\in U(2)$ (`eq:unitary_tr`). -/
@[expose] noncomputable def phaseShiftUnitary (θ₁ θ₂ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![Complex.exp (-Complex.I * (θ₁ : ℂ)), Complex.exp (-Complex.I * (θ₂ : ℂ))], by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, ← Complex.exp_conj, ← Complex.exp_add]⟩

/-- Definitional unfolding of `phaseShiftUnitary`. -/
theorem phaseShiftUnitary_def (θ₁ θ₂ : ℝ) :
    (phaseShiftUnitary θ₁ θ₂ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (-Complex.I * (θ₁ : ℂ)),
        Complex.exp (-Complex.I * (θ₂ : ℂ))] :=
  rfl

/-- Lagrange / Cauchy-Schwarz identity in $\mathbb{C}^2$:
$\|\mathbf{z}\|^2 \|\mathbf{w}\|^2 - |\langle \mathbf{z}, \mathbf{w} \rangle|^2 =
|z_1 w_2 - z_2 w_1|^2$. -/
theorem complex2_lagrange_identity (z w : EuclideanSpace ℂ (Fin 2)) :
    ‖z‖ ^ 2 * ‖w‖ ^ 2 - ‖inner ℂ z w‖ ^ 2 = ‖z 0 * w 1 - z 1 * w 0‖ ^ 2 := by
  have hz : ‖z‖ ^ 2 = Complex.normSq (z 0) + Complex.normSq (z 1) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Complex.normSq_eq_norm_sq]
  have hw : ‖w‖ ^ 2 = Complex.normSq (w 0) + Complex.normSq (w 1) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Complex.normSq_eq_norm_sq]
  have hip : inner ℂ z w = star (z 0) * w 0 + star (z 1) * w 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hz, hw, hip, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Nonnegativity of `complexConservedC2` (`eq:sym2`). -/
theorem complexConservedC2_nonneg (z w : EuclideanSpace ℂ (Fin 2)) :
    0 ≤ complexConservedC2 z w := by
  rw [complexConservedC2_def]
  exact sq_nonneg _

private lemma complex2_det_polar {z w : EuclideanSpace ℂ (Fin 2)} {θ₁ θ₂ φ₁ φ₂ Θ₁ Θ₂ : ℝ}
    (hz0 : z 0 = (‖z 0‖ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)))
    (hz1 : z 1 = (‖z 1‖ : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ)))
    (hw0 : w 0 = (‖w 0‖ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)))
    (hw1 : w 1 = (‖w 1‖ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ)))
    (hΘ₁ : Θ₁ = φ₁ - θ₁) (hΘ₂ : Θ₂ = φ₂ - θ₂) :
    z 0 * w 1 = ((‖z 0‖ * ‖w 1‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ₁ + φ₂ : ℝ) : ℂ)) ∧
      z 1 * w 0 = ((‖z 1‖ * ‖w 0‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Θ₁ - Θ₂ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ₁ + φ₂ : ℝ) : ℂ)) := by
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hz0, hw1]
    rw [Complex.ofReal_mul]
    have hexp : Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (φ₂ : ℂ)) =
        Complex.exp (Complex.I * ((θ₁ + φ₂ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination ((‖z 0‖ : ℂ) * (‖w 1‖ : ℂ)) * hexp
  · conv_lhs => rw [hz1, hw0]
    rw [Complex.ofReal_mul]
    have hexp : Complex.exp (Complex.I * (θ₂ : ℂ)) * Complex.exp (Complex.I * (φ₁ : ℂ)) =
        Complex.exp (Complex.I * ((Θ₁ - Θ₂ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ₁ + φ₂ : ℝ) : ℂ)) := by
      conv_lhs => rw [← Complex.exp_add]
      conv_rhs => rw [← Complex.exp_add]
      rw [hΘ₁, hΘ₂]; congr 1; push_cast; ring
    linear_combination ((‖z 1‖ : ℂ) * (‖w 0‖ : ℂ)) * hexp

/-- Vanishing of $C_1$ and $C_2$ implies complex collinearity $z_1 w_2 = \pm z_2 w_1$ in
$\mathbb{C}^2$ (`subsec:antiphase_chaos`, Eqs. `eq:sym1`–`eq:sym2`). -/
theorem complexConservedC1_C2_zero_imp_collinear {z w : EuclideanSpace ℂ (Fin 2)}
    {θ₁ θ₂ φ₁ φ₂ Θ₁ Θ₂ : ℝ}
    (hz0 : z 0 = (‖z 0‖ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)))
    (hz1 : z 1 = (‖z 1‖ : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ)))
    (hw0 : w 0 = (‖w 0‖ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)))
    (hw1 : w 1 = (‖w 1‖ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ)))
    (hΘ₁ : Θ₁ = φ₁ - θ₁) (hΘ₂ : Θ₂ = φ₂ - θ₂)
    (hC1 : complexConservedC1 Θ₁ Θ₂ = 0)
    (hC2 : complexConservedC2 z w = 0) :
    z 0 * w 1 = z 1 * w 0 ∨ z 0 * w 1 = -(z 1 * w 0) := by
  rw [complexConservedC1_def] at hC1
  rw [complexConservedC2_def, sq_eq_zero_iff, sub_eq_zero] at hC2
  obtain ⟨hd1, hd2⟩ := complex2_det_polar hz0 hz1 hw0 hw1 hΘ₁ hΘ₂
  have hcos_sq : Real.cos (Θ₁ - Θ₂) ^ 2 = 1 := by
    have hpyth := Real.sin_sq_add_cos_sq (Θ₁ - Θ₂)
    rw [hC1] at hpyth; linarith
  have hexp : Complex.exp (Complex.I * ((Θ₁ - Θ₂ : ℝ) : ℂ)) = (Real.cos (Θ₁ - Θ₂) : ℂ) := by
    have : Complex.I * ((Θ₁ - Θ₂ : ℝ) : ℂ) = ((Θ₁ - Θ₂ : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [this, Complex.exp_ofReal_mul_I, hC1]; simp
  rcases sq_eq_one_iff.mp hcos_sq with hcos | hcos
  · left; rw [hd1, hd2, hC2, hexp, hcos]; simp
  · right; rw [hd1, hd2, hC2, hexp, hcos]; simp

/-- Equivalence between $C_1 = C_2 = 0$ and complex collinearity $z_1 w_2 = \pm z_2 w_1$ on the
non-degenerate locus where $z_1 w_2 \neq 0$ or $z_2 w_1 \neq 0$. -/
theorem complexConservedC1_C2_zero_iff_collinear {z w : EuclideanSpace ℂ (Fin 2)}
    {θ₁ θ₂ φ₁ φ₂ Θ₁ Θ₂ : ℝ}
    (hz0 : z 0 = (‖z 0‖ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)))
    (hz1 : z 1 = (‖z 1‖ : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ)))
    (hw0 : w 0 = (‖w 0‖ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)))
    (hw1 : w 1 = (‖w 1‖ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ)))
    (hΘ₁ : Θ₁ = φ₁ - θ₁) (hΘ₂ : Θ₂ = φ₂ - θ₂)
    (hne : z 0 * w 1 ≠ 0 ∨ z 1 * w 0 ≠ 0) :
    complexConservedC1 Θ₁ Θ₂ = 0 ∧ complexConservedC2 z w = 0 ↔
      z 0 * w 1 = z 1 * w 0 ∨ z 0 * w 1 = -(z 1 * w 0) := by
  refine ⟨fun ⟨hC1, hC2⟩ ↦
    complexConservedC1_C2_zero_imp_collinear hz0 hz1 hw0 hw1 hΘ₁ hΘ₂ hC1 hC2, fun hcol ↦ ?_⟩
  have hnorm_eq : ‖z 0‖ * ‖w 1‖ = ‖z 1‖ * ‖w 0‖ := by
    rcases hcol with h | h
    · simpa [norm_mul] using congrArg norm h
    · simpa [norm_mul, norm_neg] using congrArg norm h
  have hC2 : complexConservedC2 z w = 0 := by rw [complexConservedC2_def, hnorm_eq]; ring
  refine ⟨?_, hC2⟩
  obtain ⟨hd1, hd2⟩ := complex2_det_polar hz0 hz1 hw0 hw1 hΘ₁ hΘ₂
  have hb_ne : ((‖z 1‖ * ‖w 0‖ : ℝ) : ℂ) ≠ 0 := by
    intro hb0
    have ha0 : ((‖z 0‖ * ‖w 1‖ : ℝ) : ℂ) = 0 := by
      exact_mod_cast hnorm_eq.trans (by exact_mod_cast hb0)
    rcases hne with h1 | h2
    · apply h1; rw [hd1, ha0, zero_mul]
    · apply h2; rw [hd2, hb0, zero_mul, zero_mul]
  have he_ne : Complex.exp (Complex.I * ((θ₁ + φ₂ : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hexp_eq : Complex.exp (Complex.I * ((Θ₁ - Θ₂ : ℝ) : ℂ)) = 1 ∨
      Complex.exp (Complex.I * ((Θ₁ - Θ₂ : ℝ) : ℂ)) = -1 := by
    rcases hcol with h | h
    · left
      rw [hd1, hd2, hnorm_eq] at h
      exact mul_left_cancel₀ hb_ne ((mul_right_cancel₀ he_ne h).symm.trans (mul_one _).symm)
    · right
      rw [hd1, hd2, hnorm_eq, ← neg_mul] at h
      have h' := mul_right_cancel₀ he_ne h
      exact mul_left_cancel₀ hb_ne (by linear_combination h')
  rw [complexConservedC1_def]
  have him : (Complex.exp (Complex.I * ((Θ₁ - Θ₂ : ℝ) : ℂ))).im = Real.sin (Θ₁ - Θ₂) := by
    have : Complex.I * ((Θ₁ - Θ₂ : ℝ) : ℂ) = ((Θ₁ - Θ₂ : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [this, Complex.exp_ofReal_mul_I_im]
  rcases hexp_eq with h1 | hm1
  · rw [← him, h1, Complex.one_im]
  · rw [← him, hm1, Complex.neg_im, Complex.one_im, neg_zero]

/-- On the phase-locked invariant manifold $\Theta_1 = \Theta_2$ with $C_2 = 0$, the inner product
satisfies $\langle \mathbf{z}, \mathbf{w} \rangle = \|\mathbf{z}\| \|\mathbf{w}\| e^{i\Theta_1}$
(`subsec:antiphase_chaos`, line 383). -/
theorem inner_eq_norm_mul_exp_of_conserved {z w : EuclideanSpace ℂ (Fin 2)}
    {θ₁ θ₂ φ₁ φ₂ Θ₁ Θ₂ : ℝ}
    (hz0 : z 0 = (‖z 0‖ : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)))
    (hz1 : z 1 = (‖z 1‖ : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ)))
    (hw0 : w 0 = (‖w 0‖ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)))
    (hw1 : w 1 = (‖w 1‖ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ)))
    (hΘ₁ : Θ₁ = φ₁ - θ₁) (hΘ₂ : Θ₂ = φ₂ - θ₂)
    (hΘ_eq : Θ₁ = Θ₂)
    (hC2 : complexConservedC2 z w = 0) :
    inner ℂ z w = ((‖z‖ * ‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (Θ₁ : ℂ)) := by
  rw [complexConservedC2_def, sq_eq_zero_iff, sub_eq_zero] at hC2
  have h0 : star (z 0) * w 0 = ((‖z 0‖ * ‖w 0‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (Θ₁ : ℂ)) := by
    conv_lhs => rw [hz0, hw0]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.ofReal_mul]
    have hexp : Complex.exp (-Complex.I * (θ₁ : ℂ)) * Complex.exp (Complex.I * (φ₁ : ℂ)) =
        Complex.exp (Complex.I * (Θ₁ : ℂ)) := by
      rw [← Complex.exp_add, hΘ₁]; congr 2; push_cast; ring
    linear_combination ((‖z 0‖ : ℂ) * (‖w 0‖ : ℂ)) * hexp
  have h1 : star (z 1) * w 1 = ((‖z 1‖ * ‖w 1‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (Θ₁ : ℂ)) := by
    conv_lhs => rw [hz1, hw1]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.ofReal_mul]
    have hexp : Complex.exp (-Complex.I * (θ₂ : ℂ)) * Complex.exp (Complex.I * (φ₂ : ℂ)) =
        Complex.exp (Complex.I * (Θ₁ : ℂ)) := by
      rw [← Complex.exp_add, hΘ_eq, hΘ₂]; congr 2; push_cast; ring
    linear_combination ((‖z 1‖ : ℂ) * (‖w 1‖ : ℂ)) * hexp
  have hsum_sq : (‖z 0‖ * ‖w 0‖ + ‖z 1‖ * ‖w 1‖) ^ 2 = (‖z‖ * ‖w‖) ^ 2 := by
    have hz : ‖z‖ ^ 2 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hw : ‖w‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    calc (‖z 0‖ * ‖w 0‖ + ‖z 1‖ * ‖w 1‖) ^ 2
        = (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) -
            (‖z 0‖ * ‖w 1‖ - ‖z 1‖ * ‖w 0‖) ^ 2 := by ring
      _ = (‖z‖ * ‖w‖) ^ 2 := by rw [mul_pow, hz, hw, hC2]; ring
  have hsum_eq : ‖z 0‖ * ‖w 0‖ + ‖z 1‖ * ‖w 1‖ = ‖z‖ * ‖w‖ := by
    have : 0 ≤ ‖z 0‖ * ‖w 0‖ + ‖z 1‖ * ‖w 1‖ := by positivity
    have : 0 ≤ ‖z‖ * ‖w‖ := by positivity
    nlinarith
  have hip : inner ℂ z w = star (z 0) * w 0 + star (z 1) * w 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hip, h0, h1, ← add_mul, ← Complex.ofReal_add, hsum_eq]

/-- Linear homogeneous ODE satisfied by the $\mathbb{C}^2$ determinant
$D(t) = \psi_{1,1}(t)\psi_{2,2}(t) - \psi_{1,2}(t)\psi_{2,1}(t)$ along any solution of the
two-population complex system. -/
theorem hasDerivAt_complex2_det_twoPopComplex {μ ν α t : ℝ}
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℂ (Fin 2)}
    (hψ₁ : HasDerivAt ψ₁ (twoPopComplexRHS μ ν α (ψ₁ t) (ψ₂ t)) t)
    (hψ₂ : HasDerivAt ψ₂ (twoPopComplexRHS μ ν α (ψ₂ t) (ψ₁ t)) t) :
    HasDerivAt (fun s ↦ ψ₁ s 0 * ψ₂ s 1 - ψ₁ s 1 * ψ₂ s 0)
      ((-((μ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * ((‖ψ₁ t‖ ^ 2 : ℝ) : ℂ) +
            (ν : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * inner ℂ (ψ₂ t) (ψ₁ t)) +
          (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ)) +
          (-((μ : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * ((‖ψ₂ t‖ ^ 2 : ℝ) : ℂ) +
              (ν : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * inner ℂ (ψ₁ t) (ψ₂ t)) +
            (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ)))) *
        (ψ₁ t 0 * ψ₂ t 1 - ψ₁ t 1 * ψ₂ t 0)) t := by
  let p0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (1 : Fin 2)
  have h10 : HasDerivAt (fun s ↦ ψ₁ s 0) (twoPopComplexRHS μ ν α (ψ₁ t) (ψ₂ t) 0) t :=
    (p0.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ₁
  have h11 : HasDerivAt (fun s ↦ ψ₁ s 1) (twoPopComplexRHS μ ν α (ψ₁ t) (ψ₂ t) 1) t :=
    (p1.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ₁
  have h20 : HasDerivAt (fun s ↦ ψ₂ s 0) (twoPopComplexRHS μ ν α (ψ₂ t) (ψ₁ t) 0) t :=
    (p0.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ₂
  have h21 : HasDerivAt (fun s ↦ ψ₂ s 1) (twoPopComplexRHS μ ν α (ψ₂ t) (ψ₁ t) 1) t :=
    (p1.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ₂
  have hd := (h10.fun_mul h21).fun_sub (h11.fun_mul h20)
  rw [twoPopComplexRHS_expand, twoPopComplexRHS_expand] at hd
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hd
  convert hd using 1
  ring

/-- Flow invariance of the complex collinearity locus $\psi_{1,1}\psi_{2,2} - \psi_{1,2}\psi_{2,1}
= 0$ in $\mathbb{C}^2$: whenever the determinant vanishes at $t$, its time derivative is $0$. -/
theorem complex2_collinear_manifold_invariant {μ ν α t : ℝ}
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℂ (Fin 2)}
    (hψ₁ : HasDerivAt ψ₁ (twoPopComplexRHS μ ν α (ψ₁ t) (ψ₂ t)) t)
    (hψ₂ : HasDerivAt ψ₂ (twoPopComplexRHS μ ν α (ψ₂ t) (ψ₁ t)) t)
    (hdet : ψ₁ t 0 * ψ₂ t 1 - ψ₁ t 1 * ψ₂ t 0 = 0) :
    HasDerivAt (fun s ↦ ψ₁ s 0 * ψ₂ s 1 - ψ₁ s 1 * ψ₂ s 0) 0 t := by
  have hd := hasDerivAt_complex2_det_twoPopComplex hψ₁ hψ₂
  rw [hdet, mul_zero] at hd
  exact hd

/-! ### 3. Marginal 1D and higher-dimensional Poisson kernels (`subsec:microscopic_complex`) -/

-- The positive polar factor `wsPolarFactor b` is Hermitian for any vector `b`.
private lemma wsPolarFactor_hermitian {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (b : EuclideanSpace 𝕜 (Fin M)) :
    (wsPolarFactor b)ᴴ = wsPolarFactor b := by
  rw [wsPolarFactor_def]
  split_ifs with hb
  · simp
  · have hstar_am (r : ℝ) : star (algebraMap ℝ 𝕜 r) = algebraMap ℝ 𝕜 r := by
      rw [RCLike.star_def, RCLike.conj_ofReal]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, star_add, star_sub, star_mul,
      star_one, star_star, hstar_am]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, star_one]; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte, star_zero]; ring

-- The polar factor `wsPolarFactor b` fixes `b` itself.
private lemma applyMat_wsPolarFactor_self {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    (b : EuclideanSpace 𝕜 (Fin M)) :
    applyMat (wsPolarFactor b) b = b := by
  rw [wsPolarFactor_def]
  split_ifs with hb
  · simp [hb]
  · dsimp only
    have h_outer : applyMat (Matrix.of fun i j ↦ b i * star (b j)) b = inner 𝕜 b b • b := by
      ext i; simp only [applyMat_apply, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hmat_add : ∀ X Y : Matrix (Fin M) (Fin M) 𝕜,
        applyMat (X + Y) b = applyMat X b + applyMat Y b := fun X Y ↦ by
      ext i; simp [applyMat_apply, add_mul, Finset.sum_add_distrib]
    rw [hmat_add, applyMat_smul, applyMat_one, applyMat_smul, h_outer,
      inner_self_eq_norm_sq_to_K, smul_smul, mul_assoc, ← map_pow, ← map_mul]
    have hnorm_ne : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
    rw [inv_mul_cancel₀ hnorm_ne, map_one, mul_one, ← add_smul, add_sub_cancel, one_smul]

private lemma marginal_mobius_formula {M : ℕ} {ψ₁ x₀ : EuclideanSpace ℂ (Fin M)}
    (hr_pos : 0 < ‖ψ₁‖) :
    let r : ℝ := ‖ψ₁‖
    let A := wsPolarFactor ψ₁
    let x := mobiusTransformVec A ψ₁ x₀
    let u : ℂ := (r : ℂ)⁻¹ * inner ℂ ψ₁ x
    let u₀ : ℂ := (r : ℂ)⁻¹ * inner ℂ ψ₁ x₀
    (r : ℂ) * u₀ + 1 ≠ 0 → u = (u₀ + (r : ℂ)) / ((r : ℂ) * u₀ + 1) := by
  intro r A x u u₀ hden0
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  have hA_inner : inner ℂ ψ₁ (applyMat A x₀) = inner ℂ ψ₁ x₀ := by
    calc inner ℂ ψ₁ (applyMat A x₀)
        = inner ℂ ψ₁ (applyMat Aᴴ x₀) := by rw [wsPolarFactor_hermitian]
      _ = inner ℂ (applyMat A ψ₁) x₀ := (inner_applyMat_left A ψ₁ x₀).symm
      _ = inner ℂ ψ₁ x₀ := by rw [applyMat_wsPolarFactor_self]
  have hx_inner : inner ℂ ψ₁ x =
      (inner ℂ ψ₁ x₀ + 1)⁻¹ * (inner ℂ ψ₁ x₀ + ((r ^ 2 : ℝ) : ℂ)) := by
    simp only [x, mobiusTransformVec_def, inner_smul_right, inner_add_right, hA_inner,
      inner_self_eq_norm_sq_complex, r]
  have hru₀ : (r : ℂ) * u₀ = inner ℂ ψ₁ x₀ := by simp only [u₀]; field_simp [hr_c]
  simp only [u, hx_inner]; rw [← hru₀]; push_cast; field_simp [hr_c, hden0]

/-- Non-vanishing of the marginal Möbius denominators on the unit sphere $\|\mathbf{x}_0\| = 1$
when $0 < \|\boldsymbol{\psi}_1\| < 1$. -/
theorem marginal_mobius_denom_ne_zero {M : ℕ} {ψ₁ x₀ : EuclideanSpace ℂ (Fin M)}
    (hr_pos : 0 < ‖ψ₁‖) (hr_lt : ‖ψ₁‖ < 1) (hx₀ : ‖x₀‖ = 1) :
    let r : ℝ := ‖ψ₁‖
    let A := wsPolarFactor ψ₁
    let x := mobiusTransformVec A ψ₁ x₀
    let u : ℂ := (r : ℂ)⁻¹ * inner ℂ ψ₁ x
    let u₀ : ℂ := (r : ℂ)⁻¹ * inner ℂ ψ₁ x₀
    (r : ℂ) * u₀ + 1 ≠ 0 ∧ 1 - (r : ℂ) * u ≠ 0 := by
  intro r A x u u₀
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hu₀_le : ‖u₀‖ ≤ 1 := by
    have hcs : ‖inner ℂ ψ₁ x₀‖ ≤ r * 1 := by simpa [r, hx₀] using norm_inner_le_norm ψ₁ x₀
    have hnorm_u₀ : ‖u₀‖ = r⁻¹ * ‖inner ℂ ψ₁ x₀‖ := by
      dsimp only [u₀]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    rw [hnorm_u₀]; nlinarith [inv_mul_cancel₀ hr_ne]
  have hden0 : (r : ℂ) * u₀ + 1 ≠ 0 := by
    intro h0
    have hnorm_eq : r * ‖u₀‖ = 1 := by
      have h := congrArg norm (eq_neg_of_add_eq_zero_left h0)
      rw [norm_neg, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos] at h
      exact h
    nlinarith
  have hden1 : 1 - (r : ℂ) * u ≠ 0 := by
    have hu_eq : u = (u₀ + (r : ℂ)) / ((r : ℂ) * u₀ + 1) :=
      marginal_mobius_formula hr_pos hden0
    rw [hu_eq]
    have h1r : 1 - (r : ℂ) ^ 2 ≠ 0 := by
      intro h0
      have h0' : 1 - r ^ 2 = 0 := Complex.ofReal_eq_zero.mp (by exact_mod_cast h0)
      nlinarith
    have hsimp : 1 - (r : ℂ) * ((u₀ + (r : ℂ)) / ((r : ℂ) * u₀ + 1)) =
        (1 - (r : ℂ) ^ 2) / ((r : ℂ) * u₀ + 1) := by
      rw [mul_div_assoc', one_sub_div hden0]; congr 1; ring
    rw [hsimp]
    exact div_ne_zero h1r hden0
  exact ⟨hden0, hden1⟩

/-- Marginal Möbius identity along the order-parameter direction $\boldsymbol{\psi}_1$
(`subsec:microscopic_complex`, Eq. `eq:dist1` and line 445). -/
theorem marginal_mobius_forward_and_inverse {M : ℕ} {ψ₁ x₀ : EuclideanSpace ℂ (Fin M)}
    (hr_pos : 0 < ‖ψ₁‖) (hr_lt : ‖ψ₁‖ < 1) :
    let r : ℝ := ‖ψ₁‖
    let A := wsPolarFactor ψ₁
    let x := mobiusTransformVec A ψ₁ x₀
    let u : ℂ := (r : ℂ)⁻¹ * inner ℂ ψ₁ x
    let u₀ : ℂ := (r : ℂ)⁻¹ * inner ℂ ψ₁ x₀
    ((r : ℂ) * u₀ + 1 ≠ 0 → u = (u₀ + (r : ℂ)) / ((r : ℂ) * u₀ + 1)) ∧
      ((r : ℂ) * u₀ + 1 ≠ 0 → 1 - (r : ℂ) * u ≠ 0 →
        u₀ = (u - (r : ℂ)) / (1 - (r : ℂ) * u)) := by
  intro r A x u u₀
  refine ⟨marginal_mobius_formula hr_pos, fun hden0 hden1 ↦ ?_⟩
  have hu_eq : u = (u₀ + (r : ℂ)) / ((r : ℂ) * u₀ + 1) :=
    marginal_mobius_formula hr_pos hden0
  rw [hu_eq] at hden1 ⊢
  have h1r : 1 - (r : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have h0' : 1 - r ^ 2 = 0 := Complex.ofReal_eq_zero.mp (by exact_mod_cast h0)
    nlinarith
  have hnum : (u₀ + (r : ℂ)) / ((r : ℂ) * u₀ + 1) - (r : ℂ) =
      (u₀ * (1 - (r : ℂ) ^ 2)) / ((r : ℂ) * u₀ + 1) := by
    rw [div_sub' hden0]; congr 1; ring
  have hden : 1 - (r : ℂ) * ((u₀ + (r : ℂ)) / ((r : ℂ) * u₀ + 1)) =
      (1 - (r : ℂ) ^ 2) / ((r : ℂ) * u₀ + 1) := by
    rw [mul_div_assoc', one_sub_div hden0]; congr 1; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hden0, mul_div_cancel_right₀ _ h1r]

/-- Derivative of the inverse Möbius phase map $T^{-1}(\varphi)$ equals the normalized 1D
Poisson kernel (`subsec:microscopic_complex`, Eq. `eq:normalized_Poisson`). -/
theorem deriv_inverse_mobius_phase_eq_poissonKernel1D {r φ : ℝ} {Tinv : ℝ → ℝ}
    (hr_nonneg : 0 ≤ r) (hr_lt : r < 1)
    (hdiff : DifferentiableAt ℝ Tinv φ)
    (hTinv : ∀ s, Complex.exp (Complex.I * (Tinv s : ℂ)) =
      (Complex.exp (Complex.I * (s : ℂ)) - (r : ℂ)) /
        (1 - (r : ℂ) * Complex.exp (Complex.I * (s : ℂ)))) :
    (1 / (2 * Real.pi)) * deriv Tinv φ = poissonKernel1D r φ := by
  set z : ℂ := Complex.exp (Complex.I * (φ : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    simp [z, mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hden_ne : 1 - (r : ℂ) * z ≠ 0 := by
    intro h0
    have := congrArg norm (sub_eq_zero.mp h0).symm
    simp [abs_of_nonneg hr_nonneg, hz_norm] at this
    linarith
  have hd_lhs := (Complex.hasDerivAt_exp _).comp φ
    (hdiff.hasDerivAt.ofReal_comp.const_mul Complex.I)
  have hd_z : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ))) (z * Complex.I) φ := by
    convert (Complex.hasDerivAt_exp _).comp φ
      ((hasDerivAt_id φ).ofReal_comp.const_mul Complex.I) using 1
    · ext s; rfl
    · dsimp [z]; ring
  have hd_rhs := (hd_z.sub_const (r : ℂ)).div ((hd_z.const_mul (r : ℂ)).const_sub 1) hden_ne
  have hd_lhs' : HasDerivAt
      (fun s : ℝ ↦ (Complex.exp (Complex.I * (s : ℂ)) - (r : ℂ)) /
        (1 - (r : ℂ) * Complex.exp (Complex.I * (s : ℂ))))
      (Complex.exp (Complex.I * (Tinv φ : ℂ)) *
        (Complex.I * ((deriv Tinv φ : ℝ) : ℂ))) φ := by
    convert hd_lhs using 1
    ext s; exact (hTinv s).symm
  have h_eq := hd_lhs'.unique hd_rhs
  rw [hTinv φ] at h_eq
  have h_prod : ((z - (r : ℂ)) * (1 - (r : ℂ) * z)) * ((deriv Tinv φ : ℝ) : ℂ) =
      z * (1 - (r : ℂ) ^ 2) := by
    have h_mul := congrArg (fun w : ℂ ↦ w * (1 - (r : ℂ) * z) ^ 2) h_eq
    have h_l : (z - (r : ℂ)) / (1 - (r : ℂ) * z) * (Complex.I * ((deriv Tinv φ : ℝ) : ℂ)) *
        (1 - (r : ℂ) * z) ^ 2 =
        Complex.I * (((z - (r : ℂ)) * (1 - (r : ℂ) * z)) * ((deriv Tinv φ : ℝ) : ℂ)) := by
      calc (z - (r : ℂ)) / (1 - (r : ℂ) * z) * (Complex.I * ((deriv Tinv φ : ℝ) : ℂ)) *
            (1 - (r : ℂ) * z) ^ 2
          = ((z - (r : ℂ)) / (1 - (r : ℂ) * z) * (1 - (r : ℂ) * z)) *
              ((1 - (r : ℂ) * z) * (Complex.I * ((deriv Tinv φ : ℝ) : ℂ))) := by ring
        _ = (z - (r : ℂ)) * ((1 - (r : ℂ) * z) * (Complex.I * ((deriv Tinv φ : ℝ) : ℂ))) := by
              rw [div_mul_cancel₀ _ hden_ne]
        _ = Complex.I * (((z - (r : ℂ)) * (1 - (r : ℂ) * z)) * ((deriv Tinv φ : ℝ) : ℂ)) := by ring
    have h_r : (z * Complex.I * (1 - (r : ℂ) * z) -
          (z - (r : ℂ)) * -((r : ℂ) * (z * Complex.I))) / (1 - (r : ℂ) * z) ^ 2 *
        (1 - (r : ℂ) * z) ^ 2 = Complex.I * (z * (1 - (r : ℂ) ^ 2)) := by
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne)]; ring
    rw [h_l, h_r] at h_mul
    exact mul_left_cancel₀ Complex.I_ne_zero h_mul
  have hz_inv : z * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    simp only [z, ← Complex.exp_add]
    rw [show Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 by ring, Complex.exp_zero]
  have hcos_sum : z + Complex.exp (-Complex.I * (φ : ℂ)) = ((2 * Real.cos φ : ℝ) : ℂ) := by
    have h1 : Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I := mul_comm _ _
    have h2 : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hz_re : z.re = Real.cos φ := by
      rw [show z = Complex.exp (Complex.I * (φ : ℂ)) from rfl, h1, Complex.exp_ofReal_mul_I_re]
    have hz_im : z.im = Real.sin φ := by
      rw [show z = Complex.exp (Complex.I * (φ : ℂ)) from rfl, h1, Complex.exp_ofReal_mul_I_im]
    have hzw_re : (Complex.exp (-Complex.I * (φ : ℂ))).re = Real.cos φ := by
      rw [h2, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hzw_im : (Complex.exp (-Complex.I * (φ : ℂ))).im = -Real.sin φ := by
      rw [h2, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    apply Complex.ext
    · rw [Complex.add_re, hz_re, hzw_re, Complex.ofReal_re]; ring
    · rw [Complex.add_im, hz_im, hzw_im, Complex.ofReal_im]; ring
  have hdenom_id : (z - (r : ℂ)) * (1 - (r : ℂ) * z) =
      z * ((1 - 2 * r * Real.cos φ + r ^ 2 : ℝ) : ℂ) := by
    calc (z - (r : ℂ)) * (1 - (r : ℂ) * z)
        = z - (r : ℂ) * z ^ 2 - (r : ℂ) * (z * Complex.exp (-Complex.I * (φ : ℂ))) +
            (r : ℂ) ^ 2 * z := by rw [hz_inv]; ring
      _ = z * (1 - (r : ℂ) * (z + Complex.exp (-Complex.I * (φ : ℂ))) + (r : ℂ) ^ 2) := by ring
      _ = z * ((1 - 2 * r * Real.cos φ + r ^ 2 : ℝ) : ℂ) := by rw [hcos_sum]; push_cast; ring
  rw [hdenom_id, mul_assoc] at h_prod
  have h_re := congrArg Complex.re (mul_left_cancel₀ hz_ne h_prod)
  simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow,
    Complex.ofReal_re] at h_re
  have hdenom_pos : 0 < 1 - 2 * r * Real.cos φ + r ^ 2 := by
    have := Real.cos_le_one φ; nlinarith
  rw [poissonKernel1D_def]; congr 1; rw [eq_div_iff (ne_of_gt hdenom_pos), mul_comm]; exact h_re

/-- 3D spherical-harmonic / Legendre generating function derivative identity
(`subsec:microscopic_complex`, lines 486–489). -/
theorem legendre_generating_deriv_3d {ρ u : ℝ}
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / (4 * Real.pi)) *
        (2 * ρ * deriv (fun s ↦ (1 + s ^ 2 - 2 * s * u) ^ (-(1 / 2 : ℝ))) ρ +
          (1 + ρ ^ 2 - 2 * ρ * u) ^ (-(1 / 2 : ℝ))) =
      (1 / (4 * Real.pi)) * ((1 - ρ ^ 2) / (1 + ρ ^ 2 - 2 * ρ * u) ^ ((3 : ℝ) / 2)) := by
  set D : ℝ := 1 + ρ ^ 2 - 2 * ρ * u
  have hD_pos : 0 < D := by
    have hρ_abs : |ρ| < 1 := abs_lt.mpr hρ
    have hu_abs : |u| ≤ 1 := abs_le.mpr hu
    have hprod : ρ * u ≤ |ρ| := by
      calc ρ * u ≤ |ρ * u| := le_abs_self _
        _ = |ρ| * |u| := abs_mul ρ u
        _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left hu_abs (abs_nonneg ρ)
        _ = |ρ| := mul_one _
    have hsq : |ρ| ^ 2 = ρ ^ 2 := sq_abs ρ
    nlinarith [sq_pos_of_pos (sub_pos.mpr hρ_abs)]
  have hd_inner : HasDerivAt (fun s ↦ 1 + s ^ 2 - 2 * s * u) (2 * ρ - 2 * u) ρ := by
    convert ((hasDerivAt_pow 2 ρ).const_add (1 : ℝ)).fun_sub
      (((hasDerivAt_id ρ).const_mul (2 : ℝ)).mul_const u) using 1
    · ext s; simp only [id_eq]
    · ring
  rw [(hd_inner.rpow_const (Or.inl (ne_of_gt hD_pos))).deriv]
  have hpow1 : D ^ (-(1 / 2 : ℝ)) = D * D ^ (-(3 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℝ)) = 1 + (-(3 / 2 : ℝ)) by norm_num, Real.rpow_add hD_pos, Real.rpow_one]
  have hpow2 : D ^ (-(1 / 2 : ℝ) - 1) = D ^ (-(3 / 2 : ℝ)) := by congr 1; norm_num
  have hpow3 : D ^ (-(3 / 2 : ℝ)) = (D ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show (-(3 / 2 : ℝ)) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg (le_of_lt hD_pos)]
  rw [hpow1, hpow2, hpow3]
  have hD32_ne : D ^ ((3 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hD_pos _)
  dsimp only [D]
  field_simp [hD32_ne]
  ring

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma poisson_denom_pos {r θ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < 1 + r ^ 2 - 2 * r * Real.cos θ := by
  have := Real.cos_le_one θ; nlinarith

private lemma integral_poisson_unit_circle_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) =
      2 * Real.pi := by
  set F : ℝ → ℝ := fun θ ↦ θ + 2 * Real.arctan (r * Real.sin θ / (1 - r * Real.cos θ))
  have hF_deriv : ∀ θ : ℝ,
      HasDerivAt F ((1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ)) θ := by
    intro θ
    have hden_pos : 0 < 1 - r * Real.cos θ := by have := Real.cos_le_one θ; nlinarith
    have hden_ne : 1 - r * Real.cos θ ≠ 0 := ne_of_gt hden_pos
    have hden_d : HasDerivAt (fun s ↦ 1 - r * Real.cos s) (r * Real.sin θ) θ := by
      convert ((Real.hasDerivAt_cos θ).const_mul r).const_sub (1 : ℝ) using 1
      ring
    have hquot := ((Real.hasDerivAt_sin θ).const_mul r).fun_div hden_d hden_ne
    have hsum :=
      (hasDerivAt_id θ).fun_add (((Real.hasDerivAt_arctan _).comp θ hquot).const_mul (2 : ℝ))
    have hval : 1 + 2 * (1 / (1 + (r * Real.sin θ / (1 - r * Real.cos θ)) ^ 2) *
        ((r * Real.cos θ * (1 - r * Real.cos θ) - r * Real.sin θ * (r * Real.sin θ)) /
          (1 - r * Real.cos θ) ^ 2)) =
        (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ) := by
      have hp_ne : 1 + r ^ 2 - 2 * r * Real.cos θ ≠ 0 :=
        ne_of_gt (poisson_denom_pos hr0 hr1)
      have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      field_simp [hden_ne, hp_ne]
      rw [hsin2]
      ring
    convert hsum using 1
    · ext θ; rfl
    · exact hval.symm
  have hint : IntervalIntegrable
      (fun θ ↦ (1 - r ^ 2) / (1 + r ^ 2 - 2 * r * Real.cos θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (Continuous.div continuous_const (by fun_prop)
      fun θ ↦ ne_of_gt (poisson_denom_pos hr0 hr1)) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF_deriv θ) hint]
  simp [F, Real.sin_two_pi, Real.arctan_zero]

private lemma integral_poisson_unit_circle_sin {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ) = 0 := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [integral_sin]
  · set F : ℝ → ℝ := fun θ ↦ (1 / (2 * r)) * Real.log (1 + r ^ 2 - 2 * r * Real.cos θ)
    have hF_deriv : ∀ θ : ℝ,
        HasDerivAt F (Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ)) θ := by
      intro θ
      have hp_ne : 1 + r ^ 2 - 2 * r * Real.cos θ ≠ 0 :=
        ne_of_gt (poisson_denom_pos hr0 hr1)
      have hinner : HasDerivAt (fun s ↦ 1 + r ^ 2 - 2 * r * Real.cos s)
          (2 * r * Real.sin θ) θ := by
        convert ((Real.hasDerivAt_cos θ).const_mul (2 * r)).const_sub (1 + r ^ 2) using 1
        ring
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hval : 1 / (2 * r) * (2 * r * Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ)) =
          Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ) := by field_simp [hr_ne, hp_ne]
      simpa only [F, hval] using (HasDerivAt.log hinner hp_ne).const_mul (1 / (2 * r))
    have hint : IntervalIntegrable
        (fun θ ↦ Real.sin θ / (1 + r ^ 2 - 2 * r * Real.cos θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (Continuous.div Real.continuous_sin (by fun_prop)
        fun θ ↦ ne_of_gt (poisson_denom_pos hr0 hr1)) 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF_deriv θ) hint]
    simp [F, Real.cos_two_pi]

private lemma integral_exp_div_real_trig {f : ℝ → ℝ} (hf_pos : ∀ θ, 0 < f θ)
    (hf_cont : Continuous f) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ : ℂ)) / ((f θ : ℝ) : ℂ) =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ / f θ : ℝ) : ℂ) +
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ / f θ : ℝ) : ℂ) * Complex.I := by
  have hint_re : IntervalIntegrable (fun θ ↦ ((Real.cos θ / f θ : ℝ) : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable
      (Complex.continuous_ofReal.comp
        (Continuous.div Real.continuous_cos hf_cont fun θ ↦ ne_of_gt (hf_pos θ)))
      0 (2 * Real.pi)
  have hint_im : IntervalIntegrable (fun θ ↦ ((Real.sin θ / f θ : ℝ) : ℂ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable
      (Complex.continuous_ofReal.comp
        (Continuous.div Real.continuous_sin hf_cont fun θ ↦ ne_of_gt (hf_pos θ)))
      0 (2 * Real.pi)
  have hfun :
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) / ((f θ : ℝ) : ℂ)) =
      fun θ : ℝ ↦ ((Real.cos θ / f θ : ℝ) : ℂ) + ((Real.sin θ / f θ : ℝ) : ℂ) * Complex.I := by
    ext θ
    have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
    rw [h1, Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [hfun, intervalIntegral.integral_add hint_re (hint_im.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]

/-- Complex 1D unit-circle Poisson kernel first Fourier moment identity
(`subsec:microscopic_complex`, Eq. `eq:higher_poisson` for $M = 1$):
$\frac{1 - r^2}{2\pi} \int_0^{2\pi} \frac{e^{i\theta}}{1 + r^2 - 2r\cos\theta}\,d\theta = r$
for $0 \le r < 1$. -/
theorem poissonKernel1D_complex_first_moment {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (((1 - r ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (θ : ℂ)) / ((1 + r ^ 2 - 2 * r * Real.cos θ : ℝ) : ℂ) =
      (r : ℂ) := by
  rw [integral_exp_div_real_trig (fun θ ↦ poisson_denom_pos hr0 hr1) (by fun_prop),
    integral_poisson_unit_circle_sin hr0 hr1]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  norm_cast
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [integral_cos]
  · have h1r_ne : 1 - r ^ 2 ≠ 0 := by nlinarith
    have hint_one :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos θ) =
          (2 * Real.pi) / (1 - r ^ 2) := by
      have hmul : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 - r ^ 2) * ((1 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos θ)) = 2 * Real.pi := by
        simpa [div_eq_mul_inv] using integral_poisson_unit_circle_inv hr0 hr1
      rw [intervalIntegral.integral_const_mul] at hmul
      rw [eq_div_iff h1r_ne, mul_comm]; exact hmul
    have hint1_int : IntervalIntegrable
        (fun θ ↦ (1 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (Continuous.div continuous_const (by fun_prop)
        fun θ ↦ ne_of_gt (poisson_denom_pos hr0 hr1)) 0 (2 * Real.pi)
    have h_alg :
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (1 + r ^ 2) * ((1 : ℝ) / (1 + r ^ 2 - 2 * r * Real.cos θ)) - (1 : ℝ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * r) * (Real.cos θ / (1 + r ^ 2 - 2 * r * Real.cos θ)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hp_ne : 1 + r ^ 2 - 2 * r * Real.cos θ ≠ 0 :=
        ne_of_gt (poisson_denom_pos hr0 hr1)
      rw [mul_one_div, div_sub_one hp_ne, mul_div_assoc']; congr 1; ring
    rw [intervalIntegral.integral_sub (hint1_int.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hint_one, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul] at h_alg
    simp only [sub_zero, smul_eq_mul, mul_one] at h_alg
    set I : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos θ / (1 + r ^ 2 - 2 * r * Real.cos θ)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [h1r_ne] at h_alg
    have hI : (1 - r ^ 2) * I = 2 * Real.pi * r := by
      have h1 : r * ((1 - r ^ 2) * I - 2 * Real.pi * r) = 0 := by linear_combination -h_alg
      rcases mul_eq_zero.mp h1 with hr0' | hzero
      · exact absurd hr0' hr_ne
      · linarith
    rw [div_mul_eq_mul_div, hI]
    field_simp [hpi_ne]

private lemma integral_cos_sq_denom {a b : ℝ} (hb0 : 0 ≤ b) (hab : b < a) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ / (a - b * Real.cos θ) ^ 2 =
      (2 * Real.pi * b) / (a ^ 2 - b ^ 2) ^ ((3 : ℝ) / 2) := by
  have hab_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hab_ne : a ^ 2 - b ^ 2 ≠ 0 := ne_of_gt hab_pos
  have hden_pos : ∀ θ : ℝ, 0 < a - b * Real.cos θ := fun θ ↦ by
    have := Real.cos_le_one θ; nlinarith
  have hden_ne : ∀ θ : ℝ, a - b * Real.cos θ ≠ 0 := fun θ ↦ ne_of_gt (hden_pos θ)
  set c : ℝ := (a + Real.sqrt (a ^ 2 - b ^ 2)) / 2
  set ρ : ℝ := b / (a + Real.sqrt (a ^ 2 - b ^ 2))
  have hsqrt_pos : 0 < Real.sqrt (a ^ 2 - b ^ 2) := Real.sqrt_pos.mpr hab_pos
  have hden_c_pos : 0 < a + Real.sqrt (a ^ 2 - b ^ 2) := by linarith
  have hden_c_ne : a + Real.sqrt (a ^ 2 - b ^ 2) ≠ 0 := ne_of_gt hden_c_pos
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  have hρ_nonneg : 0 ≤ ρ := div_nonneg hb0 (le_of_lt hden_c_pos)
  have hρ_lt : ρ < 1 := by rw [div_lt_one hden_c_pos]; linarith
  have h1ρ_ne : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hsqrt_sq : Real.sqrt (a ^ 2 - b ^ 2) ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (le_of_lt hab_pos)
  have hc_id1 : c * (1 + ρ ^ 2) = a := by dsimp [c, ρ]; field_simp [hden_c_ne]; nlinarith [hsqrt_sq]
  have hc_id2 : 2 * c * ρ = b := by dsimp [c, ρ]; field_simp [hden_c_ne]
  have hc_id3 : c * (1 - ρ ^ 2) = Real.sqrt (a ^ 2 - b ^ 2) := by
    dsimp [c, ρ]; field_simp [hden_c_ne]; nlinarith [hsqrt_sq]
  have hint_inv1 :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) / (a - b * Real.cos θ) =
        (2 * Real.pi) / Real.sqrt (a ^ 2 - b ^ 2) := by
    have hmul : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 - ρ ^ 2) * ((1 : ℝ) / (1 + ρ ^ 2 - 2 * ρ * Real.cos θ)) = 2 * Real.pi := by
      simpa [div_eq_mul_inv] using integral_poisson_unit_circle_inv hρ_nonneg hρ_lt
    rw [intervalIntegral.integral_const_mul] at hmul
    have hcongr :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) / (a - b * Real.cos θ) =
        c⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) / (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hp_ne : 1 + ρ ^ 2 - 2 * ρ * Real.cos θ ≠ 0 :=
        ne_of_gt (poisson_denom_pos hρ_nonneg hρ_lt)
      have hab_eq : a - b * Real.cos θ = c * (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) := by
        calc a - b * Real.cos θ
            = c * (1 + ρ ^ 2) - (2 * c * ρ) * Real.cos θ := by rw [hc_id1, hc_id2]
          _ = c * (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) := by ring
      rw [hab_eq]; field_simp [hc_ne, hp_ne]
    rw [hcongr, ← hc_id3]
    have hmul' : ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) / (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) =
        (2 * Real.pi) / (1 - ρ ^ 2) := by
      rw [eq_div_iff h1ρ_ne, mul_comm]; exact hmul
    rw [hmul']; field_simp [hc_ne, h1ρ_ne]
  have hd_G1 : ∀ θ : ℝ,
      HasDerivAt (fun s ↦ Real.sin s / (a - b * Real.cos s))
        ((a * Real.cos θ - b) / (a - b * Real.cos θ) ^ 2) θ := by
    intro θ
    have hq := (Real.hasDerivAt_sin θ).div
      (by simpa using ((Real.hasDerivAt_cos θ).const_mul b).const_sub a) (hden_ne θ)
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hval : (Real.cos θ * (a - b * Real.cos θ) - Real.sin θ * (b * Real.sin θ)) /
        (a - b * Real.cos θ) ^ 2 = (a * Real.cos θ - b) / (a - b * Real.cos θ) ^ 2 := by
      congr 1; linear_combination -b * hsc
    convert hq using 1
    exact hval.symm
  have hint_G1_int : IntervalIntegrable
      (fun θ ↦ (a * Real.cos θ - b) / (a - b * Real.cos θ) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (Continuous.div (by fun_prop) (by fun_prop)
      fun θ ↦ pow_ne_zero 2 (hden_ne θ)) 0 (2 * Real.pi)
  have hrel1 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (a * Real.cos θ - b) / (a - b * Real.cos θ) ^ 2 = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd_G1 θ) hint_G1_int]
    simp [Real.sin_two_pi]
  have hint_cos2 : IntervalIntegrable
      (fun θ ↦ Real.cos θ / (a - b * Real.cos θ) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (Continuous.div Real.continuous_cos (by fun_prop)
      fun θ ↦ pow_ne_zero 2 (hden_ne θ)) 0 (2 * Real.pi)
  have hint_one2 : IntervalIntegrable
      (fun θ ↦ (1 : ℝ) / (a - b * Real.cos θ) ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (Continuous.div continuous_const (by fun_prop)
      fun θ ↦ pow_ne_zero 2 (hden_ne θ)) 0 (2 * Real.pi)
  have hint_one1 : IntervalIntegrable
      (fun θ ↦ (1 : ℝ) / (a - b * Real.cos θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (Continuous.div continuous_const (by fun_prop) hden_ne)
      0 (2 * Real.pi)
  have hsplit1 :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (a * Real.cos θ - b) / (a - b * Real.cos θ) ^ 2 =
      a * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ / (a - b * Real.cos θ) ^ 2) -
        b * (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) / (a - b * Real.cos θ) ^ 2) := by
    have hfn : (fun θ ↦ (a * Real.cos θ - b) / (a - b * Real.cos θ) ^ 2) =
        fun θ ↦ a * (Real.cos θ / (a - b * Real.cos θ) ^ 2) -
          b * ((1 : ℝ) / (a - b * Real.cos θ) ^ 2) := by ext θ; ring
    rw [hfn, intervalIntegral.integral_sub (hint_cos2.const_mul _) (hint_one2.const_mul _)]
    simp_rw [intervalIntegral.integral_const_mul]
  have hrel2 :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (-(b * (a * Real.cos θ - b))) / ((a ^ 2 - b ^ 2) * (a - b * Real.cos θ) ^ 2) = 0 := by
    have hfn :
        (fun θ ↦ (-(b * (a * Real.cos θ - b))) / ((a ^ 2 - b ^ 2) * (a - b * Real.cos θ) ^ 2)) =
        fun θ ↦ (-b / (a ^ 2 - b ^ 2)) * ((a * Real.cos θ - b) / (a - b * Real.cos θ) ^ 2) := by
      ext θ
      have hd1 := hden_ne θ
      field_simp [hab_ne, hd1]
    rw [hfn, intervalIntegral.integral_const_mul, hrel1, mul_zero]
  have hsplit2 :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (-(b * (a * Real.cos θ - b))) / ((a ^ 2 - b ^ 2) * (a - b * Real.cos θ) ^ 2) =
      (a / (a ^ 2 - b ^ 2)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) / (a - b * Real.cos θ)) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) / (a - b * Real.cos θ) ^ 2) := by
    have hfn :
        (fun θ ↦ (-(b * (a * Real.cos θ - b))) / ((a ^ 2 - b ^ 2) * (a - b * Real.cos θ) ^ 2)) =
        fun θ ↦ (a / (a ^ 2 - b ^ 2)) * ((1 : ℝ) / (a - b * Real.cos θ)) -
          (1 : ℝ) / (a - b * Real.cos θ) ^ 2 := by
      ext θ
      have hd1 := hden_ne θ
      field_simp [hab_ne, hd1]
      ring
    rw [hfn, intervalIntegral.integral_sub (hint_one1.const_mul _) hint_one2,
      intervalIntegral.integral_const_mul]
  rw [rpow_three_halves_eq_mul_sqrt hab_pos]
  have ha_ne : a ≠ 0 := by linarith
  have hsqrt_ne : Real.sqrt (a ^ 2 - b ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
  set I₁ : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) / (a - b * Real.cos θ) ^ 2
  set I₂ : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ / (a - b * Real.cos θ) ^ 2
  rw [hint_inv1] at hsplit2
  have h1 : I₁ = (a / (a ^ 2 - b ^ 2)) * ((2 * Real.pi) / Real.sqrt (a ^ 2 - b ^ 2)) := by
    linarith [hrel2, hsplit2]
  rw [h1] at hsplit1
  have h2 : a * I₂ =
      b * ((a / (a ^ 2 - b ^ 2)) * ((2 * Real.pi) / Real.sqrt (a ^ 2 - b ^ 2))) := by
    linarith [hrel1, hsplit1]
  field_simp [ha_ne, hab_ne, hsqrt_ne] at h2 ⊢
  linarith

/-- Complex 2D ($M = 2$, unit sphere $S^3 \subset \mathbb{C}^2$) radial-angular Poisson kernel
moment identity (`subsec:microscopic_complex`, Eq. `eq:higher_poisson` for $M = 2$ with
prefactor $\frac{S_2}{S_4}(1 - r^2) = \frac{1 - r^2}{\pi}$):
$\frac{1 - r^2}{\pi} \int_0^1 \int_0^{2\pi} \frac{r_0^2 e^{i\theta}}
{(1 + r^2 - 2 r r_0 \cos\theta)^2}\,d\theta\,dr_0 = r$ for $0 \le r < 1$. -/
theorem complexPoissonKernel_disk_moment_2d {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (((1 - r ^ 2) / Real.pi : ℝ) : ℂ) *
        ∫ r₀ in (0 : ℝ)..1,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((r₀ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) /
              (((1 + r ^ 2 - 2 * r * r₀ * Real.cos θ) ^ 2 : ℝ) : ℂ) =
      (r : ℂ) := by
  have hden_pos : ∀ r₀ ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ,
      0 < 1 + r ^ 2 - 2 * r * r₀ * Real.cos θ := by
    intro r₀ ⟨hr₀_0, hr₀_1⟩ θ
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hrr₀ : 0 ≤ 2 * r * r₀ := by positivity
    nlinarith
  have hinner_eval : ∀ r₀ ∈ Set.Icc (0 : ℝ) 1,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((r₀ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) /
          (((1 + r ^ 2 - 2 * r * r₀ * Real.cos θ) ^ 2 : ℝ) : ℂ)) =
      (((4 * Real.pi * r * r₀ ^ 3) /
        ((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
    intro r₀ hr₀_mem
    have hden_ne : ∀ θ : ℝ, 1 + r ^ 2 - 2 * r * r₀ * Real.cos θ ≠ 0 :=
      fun θ ↦ ne_of_gt (hden_pos r₀ hr₀_mem θ)
    have hint_im : IntervalIntegrable
        (fun θ ↦ Real.sin θ / (1 + r ^ 2 - 2 * r * r₀ * Real.cos θ) ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (Continuous.div Real.continuous_sin (by fun_prop)
        fun θ ↦ pow_ne_zero 2 (hden_ne θ)) 0 (2 * Real.pi)
    have him_zero :
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.sin θ / (1 + r ^ 2 - 2 * r * r₀ * Real.cos θ) ^ 2 = 0 := by
      rcases eq_or_lt_of_le (show 0 ≤ 2 * r * r₀ by
        rcases hr₀_mem with ⟨h0, _⟩; positivity) with hb0 | hb_pos
      · have hfn : (fun θ : ℝ ↦ Real.sin θ / (1 + r ^ 2 - 2 * r * r₀ * Real.cos θ) ^ 2) =
            fun θ : ℝ ↦ ((1 + r ^ 2) ^ 2)⁻¹ * Real.sin θ := by
          ext θ; rw [← hb0]; simp [div_eq_mul_inv, mul_comm]
        rw [hfn, intervalIntegral.integral_const_mul]; simp [integral_sin]
      · set G : ℝ → ℝ := fun θ ↦
          -((2 * r * r₀) * (1 + r ^ 2 - 2 * r * r₀ * Real.cos θ))⁻¹
        have hG_deriv : ∀ θ : ℝ,
            HasDerivAt G (Real.sin θ / (1 + r ^ 2 - 2 * r * r₀ * Real.cos θ) ^ 2) θ := by
          intro θ
          have h1 : HasDerivAt (fun s ↦ (2 * r * r₀) * (1 + r ^ 2 - 2 * r * r₀ * Real.cos s))
              ((2 * r * r₀) * ((2 * r * r₀) * Real.sin θ)) θ := by
            simpa using (((Real.hasDerivAt_cos θ).const_mul (2 * r * r₀)).const_sub
              (1 + r ^ 2)).const_mul (2 * r * r₀)
          have hr_ne : r ≠ 0 := by intro h; simp [h] at hb_pos
          have hr₀_ne : r₀ ≠ 0 := by intro h; simp [h] at hb_pos
          have hb_ne : 2 * r * r₀ ≠ 0 := ne_of_gt hb_pos
          have hd_ne : 1 + r ^ 2 - 2 * r * r₀ * Real.cos θ ≠ 0 := hden_ne θ
          have hval : -(-((2 * r * r₀) * ((2 * r * r₀) * Real.sin θ)) /
              ((2 * r * r₀) * (1 + r ^ 2 - 2 * r * r₀ * Real.cos θ)) ^ 2) =
              Real.sin θ / (1 + r ^ 2 - 2 * r * r₀ * Real.cos θ) ^ 2 := by
            field_simp [hr_ne, hr₀_ne, hd_ne]
          convert (h1.inv (mul_ne_zero hb_ne hd_ne)).neg using 1
          exact hval.symm
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hG_deriv θ) hint_im]
        simp [G, Real.cos_two_pi]
    have hb_lt : 2 * r * r₀ < 1 + r ^ 2 := by rcases hr₀_mem with ⟨h0, h1⟩; nlinarith
    have hre_val := integral_cos_sq_denom (show 0 ≤ 2 * r * r₀ by
      rcases hr₀_mem with ⟨h0, _⟩; positivity) hb_lt
    have hpull :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((r₀ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) /
            (((1 + r ^ 2 - 2 * r * r₀ * Real.cos θ) ^ 2 : ℝ) : ℂ)) =
        ((r₀ ^ 2 : ℝ) : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (θ : ℂ)) /
              (((1 + r ^ 2 - 2 * r * r₀ * Real.cos θ) ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_; ring
    rw [hpull, integral_exp_div_real_trig (fun θ ↦ sq_pos_of_ne_zero (hden_ne θ)) (by fun_prop),
      him_zero, hre_val]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    norm_cast
    ring
  have houter_congr :
      (∫ r₀ in (0 : ℝ)..1,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((r₀ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) /
            (((1 + r ^ 2 - 2 * r * r₀ * Real.cos θ) ^ 2 : ℝ) : ℂ)) =
      ((∫ r₀ in (0 : ℝ)..1,
        (4 * Real.pi * r * r₀ ^ 3) /
          ((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun r₀ hr₀_mem ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hr₀_mem
    exact hinner_eval r₀ hr₀_mem
  rw [houter_congr]
  norm_cast
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp
  · have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hu_pos : ∀ r₀ ∈ Set.Icc (0 : ℝ) 1, 0 < (1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2 := by
      intro r₀ ⟨h0, h1⟩
      have hlt : 2 * r * r₀ < 1 + r ^ 2 := by nlinarith
      have hnonneg : 0 ≤ 2 * r * r₀ := by positivity
      nlinarith
    set H : ℝ → ℝ := fun r₀ ↦
      (Real.pi * ((1 + r ^ 2) ^ 2 - 2 * r ^ 2 * r₀ ^ 2)) /
        (2 * r ^ 3 * Real.sqrt ((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2))
    have hH_deriv : ∀ r₀ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt H
          ((4 * Real.pi * r * r₀ ^ 3) /
            ((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2) ^ ((3 : ℝ) / 2)) r₀ := by
      intro r₀ hr₀_mem
      have hup := hu_pos r₀ hr₀_mem
      have hu_d : HasDerivAt (fun s ↦ (1 + r ^ 2) ^ 2 - (2 * r * s) ^ 2) (-8 * r ^ 2 * r₀) r₀ := by
        have h1 : HasDerivAt (fun s ↦ (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * s ^ 2)
            (-8 * r ^ 2 * r₀) r₀ := by
          convert ((hasDerivAt_pow 2 r₀).const_mul (4 * r ^ 2)).const_sub ((1 + r ^ 2) ^ 2) using 1
          ring
        have hfn : (fun s ↦ (1 + r ^ 2) ^ 2 - (2 * r * s) ^ 2) =
            fun s ↦ (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * s ^ 2 := by ext s; ring
        rwa [hfn]
      have hnum_d : HasDerivAt (fun s ↦ Real.pi * ((1 + r ^ 2) ^ 2 - 2 * r ^ 2 * s ^ 2))
          (-4 * Real.pi * r ^ 2 * r₀) r₀ := by
        convert (((hasDerivAt_pow 2 r₀).const_mul (2 * r ^ 2)).const_sub
          ((1 + r ^ 2) ^ 2)).const_mul Real.pi using 1
        ring
      have hden_ne : 2 * r ^ 3 * Real.sqrt ((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2) ≠ 0 := by positivity
      have hq := hnum_d.div ((hu_d.sqrt (ne_of_gt hup)).const_mul (2 * r ^ 3)) hden_ne
      rw [rpow_three_halves_eq_mul_sqrt hup]
      have hval : (-4 * Real.pi * r ^ 2 * r₀ *
            (2 * r ^ 3 * Real.sqrt ((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2)) -
          Real.pi * ((1 + r ^ 2) ^ 2 - 2 * r ^ 2 * r₀ ^ 2) *
            (2 * r ^ 3 * ((-8 * r ^ 2 * r₀) /
              (2 * Real.sqrt ((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2))))) /
          (2 * r ^ 3 * Real.sqrt ((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2)) ^ 2 =
          (4 * Real.pi * r * r₀ ^ 3) /
            (((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2) *
              Real.sqrt ((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2)) := by
        set U : ℝ := (1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2
        have hsq : Real.sqrt U ^ 2 = U := Real.sq_sqrt (le_of_lt hup)
        have hsqrt_ne : Real.sqrt U ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hup)
        have hU_ne : U ≠ 0 := ne_of_gt hup
        have hnum : -4 * Real.pi * r ^ 2 * r₀ * (2 * r ^ 3 * Real.sqrt U) -
            Real.pi * ((1 + r ^ 2) ^ 2 - 2 * r ^ 2 * r₀ ^ 2) *
              (2 * r ^ 3 * ((-8 * r ^ 2 * r₀) / (2 * Real.sqrt U))) =
            (16 * Real.pi * r ^ 7 * r₀ ^ 3) / Real.sqrt U := by
          field_simp [hsqrt_ne]; rw [hsq]; dsimp only [U]; ring
        have hden : (2 * r ^ 3 * Real.sqrt U) ^ 2 = 4 * r ^ 6 * U := by
          rw [mul_pow, mul_pow, hsq]; ring
        rw [hnum, hden]; field_simp [hr_ne, hsqrt_ne, hU_ne]; ring
      exact hval ▸ hq
    have hint_outer : IntervalIntegrable
        (fun r₀ ↦ (4 * Real.pi * r * r₀ ^ 3) /
          ((1 + r ^ 2) ^ 2 - (2 * r * r₀) ^ 2) ^ ((3 : ℝ) / 2))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.div (by fun_prop) ?_ fun r₀ hr₀_mem ↦
        ne_of_gt (Real.rpow_pos_of_pos (hu_pos r₀ hr₀_mem) _)
      exact Continuous.continuousOn (by fun_prop) |>.rpow_const fun r₀ hr₀_mem ↦
        Or.inl (ne_of_gt (hu_pos r₀ hr₀_mem))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r₀ h ↦ hH_deriv r₀ (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ h)) hint_outer]
    have hsq1 : (1 + r ^ 2) ^ 2 - (2 * r * 1) ^ 2 = (1 - r ^ 2) ^ 2 := by ring
    have hsq0 : (1 + r ^ 2) ^ 2 - (2 * r * 0) ^ 2 = (1 + r ^ 2) ^ 2 := by ring
    have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith
    have h1r_plus : 0 < 1 + r ^ 2 := by positivity
    simp only [H, hsq1, hsq0, Real.sqrt_sq (le_of_lt h1r_pos), Real.sqrt_sq (le_of_lt h1r_plus)]
    field_simp [hr_ne, ne_of_gt h1r_pos, ne_of_gt h1r_plus, Real.pi_ne_zero]
    ring

/-- Real 3D ($M = 3$, unit sphere $S^2 \subset \mathbb{R}^3$) radial Poisson kernel moment
identity (`subsec:microscopic_complex`, Eq. `eq:higher_poisson_real` for $M = 3$):
$\frac{1}{2}(1 - r^2) \int_{-1}^{1} \frac{\eta}{(1 + r^2 - 2r\eta)^{3/2}}\,d\eta = r$
for $0 \le r < 1$. -/
theorem realPoissonKernel_radial_moment_3d {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 / 2 : ℝ) * (1 - r ^ 2) *
        ∫ η in (-1 : ℝ)..1, η / (1 + r ^ 2 - 2 * r * η) ^ ((3 : ℝ) / 2) = r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [integral_id]
  · have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hD_pos : ∀ η ∈ Set.Icc (-1 : ℝ) 1, 0 < 1 + r ^ 2 - 2 * r * η := by
      intro η ⟨h1, h2⟩; nlinarith
    set F : ℝ → ℝ := fun η ↦ (1 + r ^ 2 - r * η) / (r ^ 2 * Real.sqrt (1 + r ^ 2 - 2 * r * η))
    have hF_deriv : ∀ η ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivAt F (η / (1 + r ^ 2 - 2 * r * η) ^ ((3 : ℝ) / 2)) η := by
      intro η hη_mem
      have hDp := hD_pos η hη_mem
      have hnum : HasDerivAt (fun s ↦ 1 + r ^ 2 - r * s) (-r) η := by
        simpa using ((hasDerivAt_id η).const_mul r).const_sub (1 + r ^ 2)
      have hD_d : HasDerivAt (fun s ↦ 1 + r ^ 2 - 2 * r * s) (-2 * r) η := by
        simpa using ((hasDerivAt_id η).const_mul (2 * r)).const_sub (1 + r ^ 2)
      have hden_ne : r ^ 2 * Real.sqrt (1 + r ^ 2 - 2 * r * η) ≠ 0 := by positivity
      have hq := hnum.div ((hD_d.sqrt (ne_of_gt hDp)).const_mul (r ^ 2)) hden_ne
      rw [rpow_three_halves_eq_mul_sqrt hDp]
      set D : ℝ := 1 + r ^ 2 - 2 * r * η
      have hsqrt_ne : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDp)
      have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hDp)
      have hD_ne : D ≠ 0 := ne_of_gt hDp
      have hnum_alg : -r * (r ^ 2 * Real.sqrt D) -
          (1 + r ^ 2 - r * η) * (r ^ 2 * ((-2 * r) / (2 * Real.sqrt D))) =
          (r ^ 4 * η) / Real.sqrt D := by
        field_simp [hsqrt_ne]; rw [hsq]; dsimp only [D]; ring
      have hden_alg : (r ^ 2 * Real.sqrt D) ^ 2 = r ^ 4 * D := by rw [mul_pow, hsq]; ring
      have hval : (-r * (r ^ 2 * Real.sqrt D) -
            (1 + r ^ 2 - r * η) * (r ^ 2 * ((-2 * r) / (2 * Real.sqrt D)))) /
          (r ^ 2 * Real.sqrt D) ^ 2 = η / (D * Real.sqrt D) := by
        rw [hnum_alg, hden_alg]; field_simp [hr_ne, hsqrt_ne, hD_ne]
      exact hval ▸ hq
    have hint : IntervalIntegrable
        (fun η ↦ η / (1 + r ^ 2 - 2 * r * η) ^ ((3 : ℝ) / 2)) MeasureTheory.volume (-1) 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      refine ContinuousOn.div continuousOn_id ?_ fun η hη_mem ↦
        ne_of_gt (Real.rpow_pos_of_pos (hD_pos η hη_mem) _)
      exact Continuous.continuousOn (by fun_prop) |>.rpow_const fun η hη_mem ↦
        Or.inl (ne_of_gt (hD_pos η hη_mem))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun η h ↦ hF_deriv η (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ h)) hint]
    have hsq1 : 1 + r ^ 2 - 2 * r * 1 = (1 - r) ^ 2 := by ring
    have hsqm1 : 1 + r ^ 2 - 2 * r * (-1) = (1 + r) ^ 2 := by ring
    simp only [F, hsq1, hsqm1, Real.sqrt_sq (by linarith : 0 ≤ 1 - r),
      Real.sqrt_sq (by linarith : 0 ≤ 1 + r)]
    field_simp [hr_ne, (by linarith : 1 - r ≠ 0), (by linarith : 1 + r ≠ 0)]
    ring

private lemma realOrderScale_three_coeff (n : ℕ) :
    (2 / 3 : ℝ) *
        (((n.factorial : ℝ)⁻¹) * (ascPochhammer ℝ n).eval (1 / 2) *
          (ascPochhammer ℝ n).eval 1 * ((ascPochhammer ℝ n).eval (5 / 2))⁻¹) =
      1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3) := by
  have hp1 : (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ k ih =>
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul]
        push_cast; ring
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hp1, mul_right_comm ((n.factorial : ℝ)⁻¹), inv_mul_cancel₀ hfact_ne, one_mul]
  clear hp1 hfact_ne
  have hpoch_ne : ∀ m : ℕ, (ascPochhammer ℝ m).eval (5 / 2) ≠ 0 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_natCast]
        exact mul_ne_zero ihm (by positivity)
  suffices h : (2 / 3 : ℝ) * (ascPochhammer ℝ n).eval (1 / 2) *
      ((ascPochhammer ℝ n).eval (5 / 2))⁻¹ =
      1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3) by linarith [h]
  induction n with
  | zero =>
      simp only [ascPochhammer_zero, Polynomial.eval_one, inv_one, mul_one, Nat.cast_zero]; norm_num
  | succ k ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_X, Polynomial.eval_natCast,
        Polynomial.eval_natCast]
      have hk1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have hk3 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
      have hk5 : 2 * (k : ℝ) + 5 ≠ 0 := by positivity
      have hstep : (2 / 3 : ℝ) * ((ascPochhammer ℝ k).eval (1 / 2) * ((1 / 2 : ℝ) + (k : ℝ))) *
          ((ascPochhammer ℝ k).eval (5 / 2) * ((5 / 2 : ℝ) + (k : ℝ)))⁻¹ =
          ((2 / 3 : ℝ) * (ascPochhammer ℝ k).eval (1 / 2) *
            ((ascPochhammer ℝ k).eval (5 / 2))⁻¹) *
            (((1 / 2 : ℝ) + (k : ℝ)) / ((5 / 2 : ℝ) + (k : ℝ))) := by
        field_simp [hpoch_ne k, hk5]
      rw [hstep, ih]; push_cast; field_simp [hk1, hk3, hk5]; ring

/-- In dimension $M = 3$, Tanaka's hypergeometric order-parameter scaling factor satisfies
$h(s, 3) < 1$ for every $s \in [0, 1)$, so `realOrderScale (‖ψ‖ ^ 2) 3 • ψ ≠ ψ` whenever
$0 < \|\boldsymbol{\psi}\| < 1$ (`subsec:microscopic_complex`, line 474). -/
theorem realOrderScale_three_lt_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    realOrderScale s 3 < 1 := by
  rw [realOrderScale_def, ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  set a : ℕ → ℝ := fun n ↦ 1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3)
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ by
    dsimp [a]; rw [sub_nonneg, one_div_le_one_div (by positivity) (by positivity)]; linarith
  have ha_sum : HasSum a 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg ha_nonneg]
    have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, a j = 1 - 1 / (2 * (N : ℝ) + 1) := fun N ↦ by
      induction N with
      | zero => simp only [Finset.sum_range_zero, Nat.cast_zero]; norm_num
      | succ k ih =>
          rw [Finset.sum_range_succ, ih]; dsimp [a]; push_cast
          have hk1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          have hk3 : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
          field_simp [hk1, hk3]; ring
    simp_rw [hpart]
    have htend :
        Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 * (N : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
          tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub htend
  have h23 : (((3 : ℕ) : ℝ) - 1) / ((3 : ℕ) : ℝ) = 2 / 3 := by norm_num
  have h52 : (((3 : ℕ) : ℝ) + 2) / 2 = 5 / 2 := by norm_num
  rw [h23, h52]
  have hterm : ∀ n : ℕ, (2 / 3 : ℝ) *
      ((((n.factorial : ℝ)⁻¹) * (ascPochhammer ℝ n).eval (1 / 2) *
          (ascPochhammer ℝ n).eval 1 * ((ascPochhammer ℝ n).eval (5 / 2))⁻¹) • s ^ n) =
      a n * s ^ n := fun n ↦ by
    rw [smul_eq_mul, ← mul_assoc, realOrderScale_three_coeff]
  simp_rw [hterm]
  have hsum_f : Summable (fun n ↦ a n * s ^ n) :=
    ha_sum.summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha_nonneg n) (pow_nonneg hs0 n))
      (fun n ↦ mul_le_of_le_one_right (ha_nonneg n) (pow_le_one₀ hs0 (le_of_lt hs1)))
  rw [← ha_sum.tsum_eq]
  exact hsum_f.tsum_lt_tsum (i := 1)
    (fun n ↦ mul_le_of_le_one_right (ha_nonneg n) (pow_le_one₀ hs0 (le_of_lt hs1)))
    (by have ha1 : 0 < a 1 := by dsimp [a]; norm_num
        simpa using mul_lt_of_lt_one_right ha1 hs1) ha_sum.summable

/-- Incompatibility of the 3D real Poisson kernel order parameter $\boldsymbol{\psi}$ with
Tanaka's real-space relation $\mathbf{m} = h(\|\boldsymbol{\psi}\|^2, 3)\boldsymbol{\psi}$ on
the open unit ball $0 < \|\boldsymbol{\psi}\| < 1$ (`subsec:microscopic_complex`, line 474). -/
theorem realOrderScale_three_smul_ne_self {ψ : EuclideanSpace ℝ (Fin 3)}
    (hψ0 : 0 < ‖ψ‖) (hψ1 : ‖ψ‖ < 1) :
    realOrderScale (‖ψ‖ ^ 2) 3 • ψ ≠ ψ := by
  intro heq
  have hlt := realOrderScale_three_lt_one (sq_nonneg _) (by nlinarith)
  have hψ_ne : ψ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hψ0)
  have hsub : (realOrderScale (‖ψ‖ ^ 2) 3 - 1) • ψ = 0 := by
    rw [sub_smul, one_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hc | hv
  · linarith
  · exact absurd hv hψ_ne

end Papers.arxiv_2306_13616
