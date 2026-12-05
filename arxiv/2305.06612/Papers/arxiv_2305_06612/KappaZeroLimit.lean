module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06612.SpectralFactorization
public import Papers.arxiv_2305_06612.ResolventSpectrum

/-!
# Polynomial Desingularization Identities and the $\kappa \to 0$ Spectral Limit

This module proves the exact polynomial remainder cancellation identities for the shear and
diffusive-acoustic spectral factors under 4-term and 6-term plasma dispersion expansions, proves
the $\kappa \to 0$ convergence of all spectral factors and the aligned determinant on both sides of
the essential-spectrum line $\mathrm{Re}\,\lambda = -1/\tau$, and records the counterexample to
the incompatible real-part sign assumptions in the source $\kappa \to 0$ discussion under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.asympPoly4`, `Papers.arxiv_2305_06612.asympPoly6`,
  `Papers.arxiv_2305_06612.shearAsympPoly`, `Papers.arxiv_2305_06612.diffAcAsympPoly`,
  `Papers.arxiv_2305_06612.sigmaShearOf_eq_asympPoly_add`,
  `Papers.arxiv_2305_06612.sigmaDiffAcOf_eq_asympPoly_add`:
  truncated asymptotic polynomials and exact remainder identities cancelling negative powers of
  $\kappa$.
- `Papers.arxiv_2305_06612.tendsto_sigmaShear_kappa_zero`,
  `Papers.arxiv_2305_06612.tendsto_sigmaDiffAc_kappa_zero`,
  `Papers.arxiv_2305_06612.tendsto_spectralFunction_kappa_zero`,
  `Papers.arxiv_2305_06612.tendsto_sigmaShearPos_kappa_zero`,
  `Papers.arxiv_2305_06612.tendsto_sigmaDiffAcPos_kappa_zero`,
  `Papers.arxiv_2305_06612.tendsto_sigmaShearNeg_kappa_zero`,
  `Papers.arxiv_2305_06612.tendsto_sigmaDiffAcNeg_kappa_zero`,
  `Papers.arxiv_2305_06612.tendsto_spectralFunctionPos_kappa_zero`,
  `Papers.arxiv_2305_06612.tendsto_spectralFunctionNeg_kappa_zero`:
  exact $\kappa \to 0$ convergence off the essential-spectrum line $\mathrm{Re}\,\lambda = -1/\tau$.
- `Papers.arxiv_2305_06612.kappa_limit_assumption_counterexample`:
  witness refuting the incompatible real-part sign assumptions on $\lambda$ in the $\kappa \to 0$
  limit discussion.

## Source correspondence

Formalizes the $\kappa \to 0$ spectral limit in Subsection 4.3 of Florian
Kogelbauer and Ilya Karlin, *Spectral Analysis and Hydrodynamic Manifolds for the Linearized
Shakhov Model*, `arXiv:2305.06612v1`.

## Formalization Notes

- In Subsection 4.3 (`main.tex:778, 781`) of `arXiv:2305.06612v1`, the $\kappa \to 0$ asymptotic
  limit simultaneously invokes $\mathrm{Re}\,\lambda < 0$ for $\mathrm{Im}\,\zeta > 0$ and restricts
  the spectral limit to $\mathrm{Re}\,\lambda > 0$. In fact,
  $\mathrm{Im}\,\zeta = (\tau\,\mathrm{Re}\,\lambda + 1)/\kappa$, so $\mathrm{Re}\,\lambda < 0$
  does not imply $\mathrm{Im}\,\zeta > 0$ (witnessed at $\lambda = -2, \tau = 1$ by
  `kappa_limit_assumption_counterexample`), $\mathrm{Im}\,\zeta > 0$ holds at $\lambda = 0$, and
  the $\kappa \to 0$ limit holds for all $\mathrm{Re}\,\lambda \neq -1/\tau$ via the two-sided
  asymptotic expansion.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open Complex Filter Real Set
open scoped Nat Topology

/-! ### 1. Exact Polynomial Desingularization Identities -/

/-- Real-coefficient 4-term asymptotic series $\frac{1}{w} - \frac{t^2}{w^3} + \frac{3t^4}{w^5} -
\frac{15t^6}{w^7}$ satisfying $\hat{P}_4(t, w) = \mathrm{i}\,\hat{P}_{4,\mathbb{R}}(t, w)$. -/
def asympPoly4Real (t : ℝ) (w : ℂ) : ℂ :=
  1 / w - (t : ℂ) ^ 2 / w ^ 3 + 3 * (t : ℂ) ^ 4 / w ^ 5 - 15 * (t : ℂ) ^ 6 / w ^ 7

/-- Defining formula for `asympPoly4Real`. -/
theorem asympPoly4Real_def (t : ℝ) (w : ℂ) :
    asympPoly4Real t w =
      1 / w - (t : ℂ) ^ 2 / w ^ 3 + 3 * (t : ℂ) ^ 4 / w ^ 5 - 15 * (t : ℂ) ^ 6 / w ^ 7 := by
  unfold asympPoly4Real; rfl

/-- Exact truncated 4-term asymptotic polynomial $\hat{P}_4(t, w) = \sum_{k=0}^3 (-1)^k
(2k-1)!! \, \mathrm{i} \, t^{2k} / w^{2k+1}$. -/
def asympPoly4 (t : ℝ) (w : ℂ) : ℂ :=
  Complex.I * asympPoly4Real t w

/-- Defining formula for `asympPoly4`. -/
theorem asympPoly4_def (t : ℝ) (w : ℂ) :
    asympPoly4 t w = Complex.I * asympPoly4Real t w := by
  unfold asympPoly4; rfl

/-- Real-coefficient 6-term asymptotic series satisfying
$\hat{P}_6(t, w) = \mathrm{i}\,\hat{P}_{6,\mathbb{R}}(t, w)$. -/
def asympPoly6Real (t : ℝ) (w : ℂ) : ℂ :=
  asympPoly4Real t w + 105 * (t : ℂ) ^ 8 / w ^ 9 - 945 * (t : ℂ) ^ 10 / w ^ 11

/-- Defining formula for `asympPoly6Real`. -/
theorem asympPoly6Real_def (t : ℝ) (w : ℂ) :
    asympPoly6Real t w =
      asympPoly4Real t w + 105 * (t : ℂ) ^ 8 / w ^ 9 - 945 * (t : ℂ) ^ 10 / w ^ 11 := by
  unfold asympPoly6Real; rfl

/-- Exact truncated 6-term asymptotic polynomial $\hat{P}_6(t, w) = \sum_{k=0}^5 (-1)^k
(2k-1)!! \, \mathrm{i} \, t^{2k} / w^{2k+1}$. -/
def asympPoly6 (t : ℝ) (w : ℂ) : ℂ :=
  Complex.I * asympPoly6Real t w

/-- Defining formula for `asympPoly6`. -/
theorem asympPoly6_def (t : ℝ) (w : ℂ) :
    asympPoly6 t w = Complex.I * asympPoly6Real t w := by
  unfold asympPoly6; rfl

/-- Real-coefficient rescaled polynomial $t^3 \Sigma_1(t, r, \mathrm{i}w/t) / \mathrm{i}$. -/
def scaledSigmaPoly1Real (r t : ℝ) (w : ℂ) : ℂ :=
  9 * (r : ℂ) * (t : ℂ) ^ 4 + 2 * (r : ℂ) * (t : ℂ) ^ 2 * w ^ 2 - (r : ℂ) * (t : ℂ) ^ 2 * w +
    (r : ℂ) * w ^ 4 - (r : ℂ) * w ^ 3 + 10 * (t : ℂ) ^ 4

/-- Defining formula for `scaledSigmaPoly1Real`. -/
theorem scaledSigmaPoly1Real_def (r t : ℝ) (w : ℂ) :
    scaledSigmaPoly1Real r t w =
      9 * (r : ℂ) * (t : ℂ) ^ 4 + 2 * (r : ℂ) * (t : ℂ) ^ 2 * w ^ 2 -
        (r : ℂ) * (t : ℂ) ^ 2 * w + (r : ℂ) * w ^ 4 - (r : ℂ) * w ^ 3 + 10 * (t : ℂ) ^ 4 := by
  unfold scaledSigmaPoly1Real; rfl

/-- Rescaled shear polynomial $t^3 \Sigma_1(t, r, \mathrm{i}w/t)$. -/
def scaledSigmaPoly1 (r t : ℝ) (w : ℂ) : ℂ :=
  Complex.I * scaledSigmaPoly1Real r t w

/-- Defining formula for `scaledSigmaPoly1`. -/
theorem scaledSigmaPoly1_def (r t : ℝ) (w : ℂ) :
    scaledSigmaPoly1 r t w = Complex.I * scaledSigmaPoly1Real r t w := by
  unfold scaledSigmaPoly1; rfl

/-- Polynomial part of the 4-step desingularized shear spectral factor. -/
def shearAsympPoly (r t : ℝ) (w : ℂ) : ℂ :=
  -((r : ℂ) - w) * (w - 1) / w ^ 2 +
    (t : ℂ) ^ 2 * (9 * (r : ℂ) * w - 14 * (r : ℂ) + 5 * w) / (5 * w ^ 4) +
    (t : ℂ) ^ 4 * (3 * (r : ℂ) * w + 41 * (r : ℂ) - 30 * w) / (10 * w ^ 6) +
    (t : ℂ) ^ 6 * 3 * (45 * (r : ℂ) * w - 96 * (r : ℂ) + 50 * w) / (10 * w ^ 8) +
    (t : ℂ) ^ 8 * 156 * (r : ℂ) / (5 * w ^ 10) -
    (t : ℂ) ^ 10 * 72 * (r : ℂ) / w ^ 12 +
    (t : ℂ) ^ 12 * 180 * (r : ℂ) / w ^ 14

/-- Defining formula for `shearAsympPoly`. -/
theorem shearAsympPoly_def (r t : ℝ) (w : ℂ) :
    shearAsympPoly r t w =
      -((r : ℂ) - w) * (w - 1) / w ^ 2 +
        (t : ℂ) ^ 2 * (9 * (r : ℂ) * w - 14 * (r : ℂ) + 5 * w) / (5 * w ^ 4) +
        (t : ℂ) ^ 4 * (3 * (r : ℂ) * w + 41 * (r : ℂ) - 30 * w) / (10 * w ^ 6) +
        (t : ℂ) ^ 6 * 3 * (45 * (r : ℂ) * w - 96 * (r : ℂ) + 50 * w) / (10 * w ^ 8) +
        (t : ℂ) ^ 8 * 156 * (r : ℂ) / (5 * w ^ 10) -
        (t : ℂ) ^ 10 * 72 * (r : ℂ) / w ^ 12 +
        (t : ℂ) ^ 12 * 180 * (r : ℂ) / w ^ 14 := by
  unfold shearAsympPoly; rfl

/-- Real-coefficient rescaled polynomial $t^3 \Sigma_4(t, r, \mathrm{i}w/t) / \mathrm{i}$. -/
def scaledSigmaPoly4Real (r t : ℝ) (w : ℂ) : ℂ :=
  -39 * (r : ℂ) * (t : ℂ) ^ 4 * w ^ 2 + 23 * (r : ℂ) * (t : ℂ) ^ 4 * w +
    16 * (r : ℂ) * (t : ℂ) ^ 4 - 18 * (r : ℂ) * (t : ℂ) ^ 2 * w ^ 4 +
    64 * (r : ℂ) * (t : ℂ) ^ 2 * w ^ 3 - 79 * (r : ℂ) * (t : ℂ) ^ 2 * w ^ 2 +
    33 * (r : ℂ) * (t : ℂ) ^ 2 * w - 3 * (r : ℂ) * w ^ 6 + 9 * (r : ℂ) * w ^ 5 -
    9 * (r : ℂ) * w ^ 4 + 3 * (r : ℂ) * w ^ 3 + 55 * (t : ℂ) ^ 6 -
    20 * (t : ℂ) ^ 4 * w ^ 2 + 25 * (t : ℂ) ^ 4 + 5 * (t : ℂ) ^ 2 * w ^ 4 -
    10 * (t : ℂ) ^ 2 * w ^ 3 + 5 * (t : ℂ) ^ 2 * w ^ 2

/-- Defining formula for `scaledSigmaPoly4Real`. -/
theorem scaledSigmaPoly4Real_def (r t : ℝ) (w : ℂ) :
    scaledSigmaPoly4Real r t w =
      -39 * (r : ℂ) * (t : ℂ) ^ 4 * w ^ 2 + 23 * (r : ℂ) * (t : ℂ) ^ 4 * w +
        16 * (r : ℂ) * (t : ℂ) ^ 4 - 18 * (r : ℂ) * (t : ℂ) ^ 2 * w ^ 4 +
        64 * (r : ℂ) * (t : ℂ) ^ 2 * w ^ 3 - 79 * (r : ℂ) * (t : ℂ) ^ 2 * w ^ 2 +
        33 * (r : ℂ) * (t : ℂ) ^ 2 * w - 3 * (r : ℂ) * w ^ 6 + 9 * (r : ℂ) * w ^ 5 -
        9 * (r : ℂ) * w ^ 4 + 3 * (r : ℂ) * w ^ 3 + 55 * (t : ℂ) ^ 6 -
        20 * (t : ℂ) ^ 4 * w ^ 2 + 25 * (t : ℂ) ^ 4 + 5 * (t : ℂ) ^ 2 * w ^ 4 -
        10 * (t : ℂ) ^ 2 * w ^ 3 + 5 * (t : ℂ) ^ 2 * w ^ 2 := by
  unfold scaledSigmaPoly4Real; rfl

/-- Rescaled diffusive-acoustic polynomial $t^3 \Sigma_4(t, r, \mathrm{i}w/t)$. -/
def scaledSigmaPoly4 (r t : ℝ) (w : ℂ) : ℂ :=
  Complex.I * scaledSigmaPoly4Real r t w

/-- Defining formula for `scaledSigmaPoly4`. -/
theorem scaledSigmaPoly4_def (r t : ℝ) (w : ℂ) :
    scaledSigmaPoly4 r t w = Complex.I * scaledSigmaPoly4Real r t w := by
  unfold scaledSigmaPoly4; rfl

/-- Rescaled diffusive-acoustic polynomial $t^2 \Sigma_5(t, r, \mathrm{i}w/t)$. -/
def scaledSigmaPoly5 (r t : ℝ) (w : ℂ) : ℂ :=
  20 * (r : ℂ) * (t : ℂ) ^ 2 * w ^ 2 - 20 * (r : ℂ) * (t : ℂ) ^ 2 * w - 12 * (r : ℂ) * w ^ 4 +
    24 * (r : ℂ) * w ^ 3 - 12 * (r : ℂ) * w ^ 2 - 20 * (t : ℂ) ^ 4 +
    20 * (t : ℂ) ^ 2 * w ^ 2 - 20 * (t : ℂ) ^ 2 * w

/-- Defining formula for `scaledSigmaPoly5`. -/
theorem scaledSigmaPoly5_def (r t : ℝ) (w : ℂ) :
    scaledSigmaPoly5 r t w =
      20 * (r : ℂ) * (t : ℂ) ^ 2 * w ^ 2 - 20 * (r : ℂ) * (t : ℂ) ^ 2 * w -
        12 * (r : ℂ) * w ^ 4 + 24 * (r : ℂ) * w ^ 3 - 12 * (r : ℂ) * w ^ 2 -
        20 * (t : ℂ) ^ 4 + 20 * (t : ℂ) ^ 2 * w ^ 2 - 20 * (t : ℂ) ^ 2 * w := by
  unfold scaledSigmaPoly5; rfl

/-- Quotient `diffAcAsympTail r t w / t^3`. -/
def diffAcAsympTailDivT3 (r t : ℝ) (w : ℂ) : ℂ :=
  -(t : ℂ) * (765 * (r : ℂ) * w ^ 3 - 2919 * (r : ℂ) * w ^ 2 + 3333 * (r : ℂ) * w -
      1179 * (r : ℂ) + 495 * w ^ 3 - 955 * w ^ 2 + 435 * w) / (15 * w ^ 8) -
    (t : ℂ) ^ 3 * (861 * (r : ℂ) * w ^ 3 - 1787 * (r : ℂ) * w ^ 2 + 1253 * (r : ℂ) * w -
      327 * (r : ℂ) - 510 * w ^ 3 + 1010 * w ^ 2 - 472 * w) / (2 * w ^ 10) -
    (t : ℂ) ^ 5 * (2457 * (r : ℂ) * w ^ 3 - 6565 * (r : ℂ) * w ^ 2 + 6304 * (r : ℂ) * w -
      2196 * (r : ℂ) + 1645 * w ^ 3 - 3252 * w ^ 2 + 1345 * w) / (2 * w ^ 12) -
    (t : ℂ) ^ 7 * (10716 * (r : ℂ) * w ^ 2 - 17772 * (r : ℂ) * w + 7056 * (r : ℂ) -
      3465 * w ^ 3 + 6580 * w ^ 2 - 3660 * w) / (2 * w ^ 14) +
    (t : ℂ) ^ 9 * 30 * (721 * (r : ℂ) * w ^ 2 - 1246 * (r : ℂ) * w + 525 * (r : ℂ) +
      257 * w ^ 2 - 196 * w) / w ^ 16 -
    (t : ℂ) ^ 11 * 210 * (503 * (r : ℂ) * w ^ 2 - 881 * (r : ℂ) * w + 378 * (r : ℂ) +
      153 * w ^ 2 - 125 * w) / w ^ 18 +
    (t : ℂ) ^ 13 * 210 * (2331 * (r : ℂ) * w ^ 2 - 4032 * (r : ℂ) * w + 1701 * (r : ℂ) +
      755 * w ^ 2 - 630 * w) / w ^ 20 -
    (t : ℂ) ^ 15 * 66150 * (9 * (r : ℂ) * w - 9 * (r : ℂ) + 11 * w - 9) / w ^ 21 +
    (t : ℂ) ^ 17 * 595350 / w ^ 22

/-- Defining formula for `diffAcAsympTailDivT3`. -/
theorem diffAcAsympTailDivT3_def (r t : ℝ) (w : ℂ) :
    diffAcAsympTailDivT3 r t w =
      -(t : ℂ) * (765 * (r : ℂ) * w ^ 3 - 2919 * (r : ℂ) * w ^ 2 + 3333 * (r : ℂ) * w -
          1179 * (r : ℂ) + 495 * w ^ 3 - 955 * w ^ 2 + 435 * w) / (15 * w ^ 8) -
        (t : ℂ) ^ 3 * (861 * (r : ℂ) * w ^ 3 - 1787 * (r : ℂ) * w ^ 2 + 1253 * (r : ℂ) * w -
          327 * (r : ℂ) - 510 * w ^ 3 + 1010 * w ^ 2 - 472 * w) / (2 * w ^ 10) -
        (t : ℂ) ^ 5 * (2457 * (r : ℂ) * w ^ 3 - 6565 * (r : ℂ) * w ^ 2 + 6304 * (r : ℂ) * w -
          2196 * (r : ℂ) + 1645 * w ^ 3 - 3252 * w ^ 2 + 1345 * w) / (2 * w ^ 12) -
        (t : ℂ) ^ 7 * (10716 * (r : ℂ) * w ^ 2 - 17772 * (r : ℂ) * w + 7056 * (r : ℂ) -
          3465 * w ^ 3 + 6580 * w ^ 2 - 3660 * w) / (2 * w ^ 14) +
        (t : ℂ) ^ 9 * 30 * (721 * (r : ℂ) * w ^ 2 - 1246 * (r : ℂ) * w + 525 * (r : ℂ) +
          257 * w ^ 2 - 196 * w) / w ^ 16 -
        (t : ℂ) ^ 11 * 210 * (503 * (r : ℂ) * w ^ 2 - 881 * (r : ℂ) * w + 378 * (r : ℂ) +
          153 * w ^ 2 - 125 * w) / w ^ 18 +
        (t : ℂ) ^ 13 * 210 * (2331 * (r : ℂ) * w ^ 2 - 4032 * (r : ℂ) * w + 1701 * (r : ℂ) +
          755 * w ^ 2 - 630 * w) / w ^ 20 -
        (t : ℂ) ^ 15 * 66150 * (9 * (r : ℂ) * w - 9 * (r : ℂ) + 11 * w - 9) / w ^ 21 +
        (t : ℂ) ^ 17 * 595350 / w ^ 22 := by
  unfold diffAcAsympTailDivT3; rfl

/-- Polynomial part of the 6-step desingularized diffusive-acoustic spectral factor. -/
def diffAcAsympPoly (r t : ℝ) (w : ℂ) : ℂ :=
  -((r : ℂ) - w) * (w - 1) ^ 3 / w ^ 4 +
    (t : ℂ) ^ 2 * (w - 1) * (81 * (r : ℂ) * w ^ 2 - 232 * (r : ℂ) * w + 126 * (r : ℂ) +
      95 * w ^ 2 - 70 * w) / (15 * w ^ 6) + (t : ℂ) ^ 3 * diffAcAsympTailDivT3 r t w

/-- Defining formula for `diffAcAsympPoly`. -/
theorem diffAcAsympPoly_def (r t : ℝ) (w : ℂ) :
    diffAcAsympPoly r t w =
      -((r : ℂ) - w) * (w - 1) ^ 3 / w ^ 4 +
        (t : ℂ) ^ 2 * (w - 1) * (81 * (r : ℂ) * w ^ 2 - 232 * (r : ℂ) * w + 126 * (r : ℂ) +
          95 * w ^ 2 - 70 * w) / (15 * w ^ 6) + (t : ℂ) ^ 3 * diffAcAsympTailDivT3 r t w := by
  unfold diffAcAsympPoly; rfl

private lemma cpow_I_even (n : ℕ) : Complex.I ^ (2 * n) = (-1 : ℂ) ^ n := by
  rw [pow_mul, Complex.I_sq]

private lemma cpow_I_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, cpow_I_even]; norm_num

private lemma cpow_I_six : Complex.I ^ 6 = -1 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, cpow_I_even]; norm_num

private lemma quadratic_shift (A B C Z0 d R : ℂ) :
    A + B * (Z0 + d * R) + C * (Z0 + d * R) ^ 2 =
      (A + B * Z0 + C * Z0 ^ 2) + d * R * (B + C * (2 * Z0 + d * R)) := by
  ring

private def scaledSigmaPoly0 (r t : ℝ) (w : ℂ) : ℂ :=
  10 * (t : ℂ) ^ 4 + (r : ℂ) * w * (w ^ 2 - w + (t : ℂ) ^ 2)

private lemma sigmaPoly0_scaled {r t : ℝ} (ht : t ≠ 0) (w : ℂ) :
    sigmaPoly0 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) =
      (t : ℂ) ^ (-2 : ℤ) * scaledSigmaPoly0 r t w := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [sigmaPoly0_def, scaledSigmaPoly0]
  field_simp [htC]
  ring_nf
  rw [Complex.I_sq, cpow_I_four]
  ring

theorem scaledSigmaPoly1_eq {r t : ℝ} (ht : t ≠ 0) (w : ℂ) :
    scaledSigmaPoly1 r t w =
      (t : ℂ) ^ 3 * sigmaPoly1 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [scaledSigmaPoly1_def, scaledSigmaPoly1Real_def, sigmaPoly1_def]
  field_simp [htC]
  ring_nf
  rw [Complex.I_sq, cpow_I_four]
  ring

private lemma sigmaPoly1_scaled {r t : ℝ} (ht : t ≠ 0) (w : ℂ) :
    sigmaPoly1 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) =
      (Complex.I / (t : ℂ) ^ 3) * scaledSigmaPoly1Real r t w := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have h : Complex.I * scaledSigmaPoly1Real r t w =
      (t : ℂ) ^ 3 * sigmaPoly1 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) := by
    rw [← scaledSigmaPoly1_def, scaledSigmaPoly1_eq ht w]
  field_simp [htC]
  exact h.symm

private def scaledSigmaPoly3 (r t : ℝ) (w : ℂ) : ℂ :=
  5 * (t : ℂ) ^ 2 *
      (w ^ 3 - 2 * w ^ 2 - (5 * (t : ℂ) ^ 2 - 1) * w + 6 * ((t : ℂ) ^ 4 + (t : ℂ) ^ 2)) +
    (r : ℂ) * (-3 * w ^ 5 + 9 * w ^ 4 - 3 * (5 * (t : ℂ) ^ 2 + 3) * w ^ 3 +
      (43 * (t : ℂ) ^ 2 + 3) * w ^ 2 - 2 * (15 * (t : ℂ) ^ 2 + 23) * (t : ℂ) ^ 2 * w +
      6 * (5 * (t : ℂ) ^ 2 + 3) * (t : ℂ) ^ 2)

private lemma sigmaPoly3_scaled {r t : ℝ} (ht : t ≠ 0) (w : ℂ) :
    sigmaPoly3 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) =
      (t : ℂ) ^ (-2 : ℤ) * scaledSigmaPoly3 r t w := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [sigmaPoly3_def, scaledSigmaPoly3]
  field_simp [htC]
  ring_nf
  rw [Complex.I_sq, cpow_I_four, cpow_I_six]
  ring

theorem scaledSigmaPoly4_eq {r t : ℝ} (ht : t ≠ 0) (w : ℂ) :
    scaledSigmaPoly4 r t w =
      (t : ℂ) ^ 3 * sigmaPoly4 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [scaledSigmaPoly4_def, scaledSigmaPoly4Real_def, sigmaPoly4_def]
  field_simp [htC]
  ring_nf
  rw [Complex.I_sq, cpow_I_four, cpow_I_six]
  ring

private lemma sigmaPoly4_scaled {r t : ℝ} (ht : t ≠ 0) (w : ℂ) :
    sigmaPoly4 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) =
      (Complex.I / (t : ℂ) ^ 3) * scaledSigmaPoly4Real r t w := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have h : Complex.I * scaledSigmaPoly4Real r t w =
      (t : ℂ) ^ 3 * sigmaPoly4 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) := by
    rw [← scaledSigmaPoly4_def, scaledSigmaPoly4_eq ht w]
  field_simp [htC]
  exact h.symm

theorem scaledSigmaPoly5_eq {r t : ℝ} (ht : t ≠ 0) (w : ℂ) :
    scaledSigmaPoly5 r t w =
      (t : ℂ) ^ 2 * sigmaPoly5 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [scaledSigmaPoly5_def, sigmaPoly5_def]
  field_simp [htC]
  ring_nf
  rw [Complex.I_sq, cpow_I_four]
  ring

private lemma sigmaPoly5_scaled {r t : ℝ} (ht : t ≠ 0) (w : ℂ) :
    sigmaPoly5 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) =
      (1 / (t : ℂ) ^ 2) * scaledSigmaPoly5 r t w := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [scaledSigmaPoly5_eq ht]
  field_simp [htC]

private lemma shearAsympPoly_core {r t : ℝ} (ht : t ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    (1 / (10 * (t : ℂ) ^ 2)) *
        ((t : ℂ) ^ (-2 : ℤ) * scaledSigmaPoly0 r t w -
          (scaledSigmaPoly1Real r t w / (t : ℂ) ^ 2) * asympPoly4Real t w +
          8 * (r : ℂ) * ((t : ℂ) * asympPoly4Real t w) ^ 2) =
      shearAsympPoly r t w := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [scaledSigmaPoly0, scaledSigmaPoly1Real_def, asympPoly4Real_def, shearAsympPoly_def]
  field_simp [htC, hw]
  ring

private lemma diffAcAsympPoly_core {r t : ℝ} (ht : t ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    (1 / (30 * (t : ℂ) ^ 4)) *
        ((t : ℂ) ^ (-2 : ℤ) * scaledSigmaPoly3 r t w -
          (scaledSigmaPoly4Real r t w / (t : ℂ) ^ 2) * asympPoly6Real t w -
          scaledSigmaPoly5 r t w * (asympPoly6Real t w) ^ 2) =
      diffAcAsympPoly r t w := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [scaledSigmaPoly3, scaledSigmaPoly4Real_def, scaledSigmaPoly5_def, asympPoly6Real_def,
    asympPoly4Real_def, diffAcAsympPoly_def, diffAcAsympTailDivT3_def]
  field_simp [htC, hw]
  ring

/-- Exact algebraic cancellation identity for `sigmaShearOf` under the 4-term remainder
decomposition $Z = t(\hat{P}_4(t, w) + t^8 R_4)$. -/
theorem sigmaShearOf_eq_asympPoly_add {r t : ℝ} (ht : t ≠ 0) {w : ℂ} (hw : w ≠ 0) (R4 : ℂ) :
    sigmaShearOf (t : ℂ) (r : ℂ)
        ((t : ℂ) * (asympPoly4 t w + (t : ℂ) ^ 8 * R4)) (Complex.I * w / (t : ℂ)) =
      shearAsympPoly r t w + (t : ℂ) ^ 4 * R4 *
        (scaledSigmaPoly1 r t w + (-8 * (r : ℂ)) *
          (2 * asympPoly4 t w * (t : ℂ) ^ 4 + (t : ℂ) ^ 12 * R4)) / 10 := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [sigmaShearOf_def,
    show (t : ℂ) * (asympPoly4 t w + (t : ℂ) ^ 8 * R4) =
      (t : ℂ) * asympPoly4 t w + (t : ℂ) ^ 9 * R4 by ring,
    quadratic_shift]
  have h1 : sigmaPoly0 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) +
      sigmaPoly1 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) * ((t : ℂ) * asympPoly4 t w) +
      sigmaPoly2 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) * ((t : ℂ) * asympPoly4 t w) ^ 2 =
      10 * (t : ℂ) ^ 2 * shearAsympPoly r t w := by
    rw [← shearAsympPoly_core ht hw, sigmaPoly0_scaled ht, sigmaPoly1_scaled ht, sigmaPoly2_def,
      asympPoly4_def]
    field_simp [htC]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [mul_add, h1, sigmaPoly1_scaled ht, sigmaPoly2_def, scaledSigmaPoly1_def]
  field_simp [htC]

/-- Exact algebraic cancellation identity for `sigmaDiffAcOf` under the 6-term remainder
decomposition $Z = t(\hat{P}_6(t, w) + t^{12} R_6)$. -/
theorem sigmaDiffAcOf_eq_asympPoly_add {r t : ℝ} (ht : t ≠ 0) {w : ℂ} (hw : w ≠ 0) (R6 : ℂ) :
    sigmaDiffAcOf (t : ℂ) (r : ℂ)
        ((t : ℂ) * (asympPoly6 t w + (t : ℂ) ^ 12 * R6)) (Complex.I * w / (t : ℂ)) =
      diffAcAsympPoly r t w + (t : ℂ) ^ 6 * R6 *
        (scaledSigmaPoly4 r t w + scaledSigmaPoly5 r t w *
          (2 * asympPoly6 t w * (t : ℂ) ^ 2 + (t : ℂ) ^ 14 * R6)) / 30 := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [sigmaDiffAcOf_def,
    show (t : ℂ) * (asympPoly6 t w + (t : ℂ) ^ 12 * R6) =
      (t : ℂ) * asympPoly6 t w + (t : ℂ) ^ 13 * R6 by ring,
    quadratic_shift]
  have h1 : sigmaPoly3 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) +
      sigmaPoly4 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) * ((t : ℂ) * asympPoly6 t w) +
      sigmaPoly5 (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) * ((t : ℂ) * asympPoly6 t w) ^ 2 =
      30 * (t : ℂ) ^ 4 * diffAcAsympPoly r t w := by
    rw [← diffAcAsympPoly_core ht hw, sigmaPoly3_scaled ht, sigmaPoly4_scaled ht,
      sigmaPoly5_scaled ht, asympPoly6_def]
    field_simp [htC]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [mul_add, h1, sigmaPoly4_scaled ht, sigmaPoly5_scaled ht, scaledSigmaPoly4_def]
  field_simp [htC]

/-! ### 2. The $\kappa \to 0$ Spectral Limit and Conflicting-Sign Erratum -/

private lemma asympPoly4_eq_neg_sum (κ : ℝ) {w : ℂ} (hκ : κ ≠ 0) (hw : w ≠ 0) :
    (κ : ℂ) * asympPoly4 κ w =
      -∑ n ∈ Finset.range 4, ((2 * n - 1)‼ : ℂ) / (Complex.I * w / (κ : ℂ)) ^ (2 * n + 1) := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.doubleFactorial]
  rw [asympPoly4_def, asympPoly4Real_def]
  field_simp [hκC, hw, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq, cpow_I_four, cpow_I_six,
    show Complex.I ^ 8 = 1 by rw [show (8 : ℕ) = 2 * 4 by rfl, cpow_I_even]; norm_num]
  ring

private lemma asympPoly6_eq_neg_sum (κ : ℝ) {w : ℂ} (hκ : κ ≠ 0) (hw : w ≠ 0) :
    (κ : ℂ) * asympPoly6 κ w =
      -∑ n ∈ Finset.range 6, ((2 * n - 1)‼ : ℂ) / (Complex.I * w / (κ : ℂ)) ^ (2 * n + 1) := by
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.doubleFactorial]
  rw [asympPoly6_def, asympPoly6Real_def, asympPoly4Real_def]
  field_simp [hκC, hw, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq, cpow_I_four, cpow_I_six,
    show Complex.I ^ 8 = 1 by rw [show (8 : ℕ) = 2 * 4 by rfl, cpow_I_even]; norm_num,
    show Complex.I ^ 10 = -1 by rw [show (10 : ℕ) = 2 * 5 by rfl, cpow_I_even]; norm_num,
    show Complex.I ^ 12 = 1 by rw [show (12 : ℕ) = 2 * 6 by rfl, cpow_I_even]; norm_num]
  ring

private lemma w_re_ne_zero_of_re_ne {τ : ℝ} (hτ : τ ≠ 0) {lam : ℂ} (hlam : lam.re ≠ -(1 / τ)) :
    ((τ : ℂ) * lam + 1).re ≠ 0 := by
  intro h
  apply hlam
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.one_re] at h
  field_simp [hτ]
  linarith

private lemma tendsto_shearAsympPoly_zero (r : ℝ) (w : ℂ) :
    Tendsto (fun κ : ℝ ↦ shearAsympPoly r κ w) (𝓝 0)
      (𝓝 ((w - 1) * (w - (r : ℂ)) / w ^ 2)) := by
  have hcont : Continuous fun κ : ℝ ↦ shearAsympPoly r κ w := by
    simp only [shearAsympPoly_def]; fun_prop
  have h0 : shearAsympPoly r 0 w = (w - 1) * (w - (r : ℂ)) / w ^ 2 := by
    rw [shearAsympPoly_def]; simp; ring
  exact h0 ▸ hcont.continuousAt.tendsto

private lemma tendsto_diffAcAsympPoly_zero (r : ℝ) (w : ℂ) :
    Tendsto (fun κ : ℝ ↦ diffAcAsympPoly r κ w) (𝓝 0)
      (𝓝 ((w - 1) ^ 3 * (w - (r : ℂ)) / w ^ 4)) := by
  have hcont : Continuous fun κ : ℝ ↦ diffAcAsympPoly r κ w := by
    simp only [diffAcAsympPoly_def, diffAcAsympTailDivT3_def]; fun_prop
  have h0 : diffAcAsympPoly r 0 w = (w - 1) ^ 3 * (w - (r : ℂ)) / w ^ 4 := by
    rw [diffAcAsympPoly_def, diffAcAsympTailDivT3_def]; simp; ring
  exact h0 ▸ hcont.continuousAt.tendsto

private lemma eventually_norm_le_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    ∀ᶠ κ : ℝ in 𝓝 (0 : ℝ), ‖f κ‖ ≤ ‖f 0‖ + 1 := by
  have ht := Metric.tendsto_nhds.mp (hf.continuousAt (x := 0)).tendsto 1 zero_lt_one
  filter_upwards [ht] with κ hκ
  rw [dist_eq_norm] at hκ
  exact (norm_le_norm_add_norm_sub' (f κ) (f 0)).trans (by linarith)

private lemma tendsto_sigmaShearOf_asymp_zero (Zfun : ℂ → ℂ) (r : ℝ) {w : ℂ} (hw : w ≠ 0)
    {s : Set ℝ} (hs : ∀ᶠ κ : ℝ in 𝓝[s] (0 : ℝ), κ ≠ 0)
    (hbd : ∃ C > 0, ∀ᶠ κ : ℝ in 𝓝[s] (0 : ℝ),
      ‖Zfun (Complex.I * w / (κ : ℂ)) +
        ∑ n ∈ Finset.range 4, ((2 * n - 1)‼ : ℂ) / (Complex.I * w / (κ : ℂ)) ^ (2 * n + 1)‖ ≤
        C / ‖Complex.I * w / (κ : ℂ)‖ ^ 9) :
    Tendsto (fun κ : ℝ ↦ sigmaShearOf (κ : ℂ) (r : ℂ) (Zfun (Complex.I * w / (κ : ℂ)))
        (Complex.I * w / (κ : ℂ))) (𝓝[s] (0 : ℝ)) (𝓝 ((w - 1) * (w - (r : ℂ)) / w ^ 2)) := by
  obtain ⟨C, _, hZ⟩ := hbd
  let R4 : ℝ → ℂ := fun κ ↦
    (Zfun (Complex.I * w / (κ : ℂ)) / (κ : ℂ) - asympPoly4 κ w) / (κ : ℂ) ^ 8
  have hR4_bd : ∀ᶠ κ : ℝ in 𝓝[s] (0 : ℝ), ‖R4 κ‖ ≤ C / ‖w‖ ^ 9 := by
    filter_upwards [hs, hZ] with κ hκ hb
    have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
    have hsub : Zfun (Complex.I * w / (κ : ℂ)) +
        ∑ n ∈ Finset.range 4, ((2 * n - 1)‼ : ℂ) / (Complex.I * w / (κ : ℂ)) ^ (2 * n + 1) =
        Zfun (Complex.I * w / (κ : ℂ)) - (κ : ℂ) * asympPoly4 κ w := by
      rw [asympPoly4_eq_neg_sum κ hκ hw]; ring
    rw [hsub] at hb
    have hnormζ : ‖Complex.I * w / (κ : ℂ)‖ = ‖w‖ / |κ| := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have heq : R4 κ =
        (Zfun (Complex.I * w / (κ : ℂ)) - (κ : ℂ) * asympPoly4 κ w) / (κ : ℂ) ^ 9 := by
      dsimp only [R4]; field_simp [hκC]
    rw [heq, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hnormζ, div_pow, div_div_eq_mul_div, mul_comm C] at hb
    rw [div_le_div_iff₀ (pow_pos (abs_pos.mpr hκ) 9) (pow_pos (norm_pos_iff.mpr hw) 9)]
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr hw) 9)] at hb
    linarith
  let tail : ℝ → ℂ := fun κ ↦ (κ : ℂ) ^ 4 * R4 κ *
    (scaledSigmaPoly1 r κ w + (-8 * (r : ℂ)) *
      (2 * asympPoly4 κ w * (κ : ℂ) ^ 4 + (κ : ℂ) ^ 12 * R4 κ)) / 10
  have hcont1 : Continuous fun κ : ℝ ↦ scaledSigmaPoly1 r κ w := by
    simp only [scaledSigmaPoly1_def, scaledSigmaPoly1Real_def]; fun_prop
  have hcont2 : Continuous fun κ : ℝ ↦ 2 * asympPoly4 κ w * (κ : ℂ) ^ 4 := by
    have heq : (fun κ : ℝ ↦ 2 * asympPoly4 κ w * (κ : ℂ) ^ 4) =
        fun κ : ℝ ↦ 2 * Complex.I * ((κ : ℂ) ^ 4 / w - (κ : ℂ) ^ 6 / w ^ 3 +
          3 * (κ : ℂ) ^ 8 / w ^ 5 - 15 * (κ : ℂ) ^ 10 / w ^ 7) := by
      ext κ; rw [asympPoly4_def, asympPoly4Real_def]; ring
    rw [heq]; fun_prop
  have hκ1 : ∀ᶠ κ : ℝ in 𝓝[s] (0 : ℝ), |κ| ≤ 1 :=
    nhdsWithin_le_nhds (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      fun κ hκ ↦ by simpa [Real.dist_eq] using hκ.le)
  let M : ℝ := (C / ‖w‖ ^ 9) * ((‖scaledSigmaPoly1 r 0 w‖ + 1) +
    ‖-8 * (r : ℂ)‖ * ((‖2 * asympPoly4 0 w * (0 : ℂ) ^ 4‖ + 1) + C / ‖w‖ ^ 9)) / 10
  have htail : Tendsto tail (𝓝[s] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (((continuous_pow 4).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).mul_const M)
    filter_upwards [hR4_bd, nhdsWithin_le_nhds (eventually_norm_le_of_continuous hcont1),
      nhdsWithin_le_nhds (eventually_norm_le_of_continuous hcont2), hκ1]
      with κ hR h1 h2 hκ_le
    dsimp only [tail]
    have hpow12 : ‖(κ : ℂ) ^ 12‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) hκ_le
    have h4 : ‖(κ : ℂ) ^ 4‖ = |κ| ^ 4 := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hinner : ‖scaledSigmaPoly1 r κ w + (-8 * (r : ℂ)) *
        (2 * asympPoly4 κ w * (κ : ℂ) ^ 4 + (κ : ℂ) ^ 12 * R4 κ)‖ ≤
        (‖scaledSigmaPoly1 r 0 w‖ + 1) + ‖-8 * (r : ℂ)‖ *
          ((‖2 * asympPoly4 0 w * (0 : ℂ) ^ 4‖ + 1) + C / ‖w‖ ^ 9) := by
      refine (norm_add_le _ _).trans (add_le_add h1 ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h2 ?_)) (norm_nonneg _)
      rw [norm_mul]
      exact (mul_le_mul hpow12 hR (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    rw [norm_div, norm_mul, norm_mul, h4, show ‖(10 : ℂ)‖ = 10 by norm_num]
    calc |κ| ^ 4 * ‖R4 κ‖ * ‖scaledSigmaPoly1 r κ w + _‖ / 10
        ≤ |κ| ^ 4 * (C / ‖w‖ ^ 9) * ((‖scaledSigmaPoly1 r 0 w‖ + 1) + ‖-8 * (r : ℂ)‖ *
            ((‖2 * asympPoly4 0 w * (0 : ℂ) ^ 4‖ + 1) + C / ‖w‖ ^ 9)) / 10 := by
          gcongr
      _ = |κ| ^ 4 * M := by dsimp only [M]; ring
      _ = κ ^ 4 * M := by rw [show |κ| ^ 4 = (|κ| ^ 2) ^ 2 by ring, sq_abs, ← pow_mul]
  have hpoly := (tendsto_shearAsympPoly_zero r w).mono_left (nhdsWithin_le_nhds (s := s))
  have hsum : Tendsto (fun κ : ℝ ↦ shearAsympPoly r κ w + tail κ) (𝓝[s] (0 : ℝ))
      (𝓝 ((w - 1) * (w - (r : ℂ)) / w ^ 2)) := by
    simpa only [add_zero] using hpoly.add htail
  refine hsum.congr' ?_
  filter_upwards [hs] with κ hκ
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hZeq : Zfun (Complex.I * w / (κ : ℂ)) =
      (κ : ℂ) * (asympPoly4 κ w + (κ : ℂ) ^ 8 * R4 κ) := by
    dsimp only [R4]; field_simp [hκC]; ring
  rw [hZeq, sigmaShearOf_eq_asympPoly_add hκ hw (R4 κ)]

private lemma tendsto_sigmaDiffAcOf_asymp_zero (Zfun : ℂ → ℂ) (r : ℝ) {w : ℂ} (hw : w ≠ 0)
    {s : Set ℝ} (hs : ∀ᶠ κ : ℝ in 𝓝[s] (0 : ℝ), κ ≠ 0)
    (hbd : ∃ C > 0, ∀ᶠ κ : ℝ in 𝓝[s] (0 : ℝ),
      ‖Zfun (Complex.I * w / (κ : ℂ)) +
        ∑ n ∈ Finset.range 6, ((2 * n - 1)‼ : ℂ) / (Complex.I * w / (κ : ℂ)) ^ (2 * n + 1)‖ ≤
        C / ‖Complex.I * w / (κ : ℂ)‖ ^ 13) :
    Tendsto (fun κ : ℝ ↦ sigmaDiffAcOf (κ : ℂ) (r : ℂ) (Zfun (Complex.I * w / (κ : ℂ)))
        (Complex.I * w / (κ : ℂ))) (𝓝[s] (0 : ℝ)) (𝓝 ((w - 1) ^ 3 * (w - (r : ℂ)) / w ^ 4)) := by
  obtain ⟨C, _, hZ⟩ := hbd
  let R6 : ℝ → ℂ := fun κ ↦
    (Zfun (Complex.I * w / (κ : ℂ)) / (κ : ℂ) - asympPoly6 κ w) / (κ : ℂ) ^ 12
  have hR6_bd : ∀ᶠ κ : ℝ in 𝓝[s] (0 : ℝ), ‖R6 κ‖ ≤ C / ‖w‖ ^ 13 := by
    filter_upwards [hs, hZ] with κ hκ hb
    have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
    have hsub : Zfun (Complex.I * w / (κ : ℂ)) +
        ∑ n ∈ Finset.range 6, ((2 * n - 1)‼ : ℂ) / (Complex.I * w / (κ : ℂ)) ^ (2 * n + 1) =
        Zfun (Complex.I * w / (κ : ℂ)) - (κ : ℂ) * asympPoly6 κ w := by
      rw [asympPoly6_eq_neg_sum κ hκ hw]; ring
    rw [hsub] at hb
    have hnormζ : ‖Complex.I * w / (κ : ℂ)‖ = ‖w‖ / |κ| := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have heq : R6 κ =
        (Zfun (Complex.I * w / (κ : ℂ)) - (κ : ℂ) * asympPoly6 κ w) / (κ : ℂ) ^ 13 := by
      dsimp only [R6]; field_simp [hκC]
    rw [heq, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [hnormζ, div_pow, div_div_eq_mul_div, mul_comm C] at hb
    rw [div_le_div_iff₀ (pow_pos (abs_pos.mpr hκ) 13) (pow_pos (norm_pos_iff.mpr hw) 13)]
    rw [le_div_iff₀ (pow_pos (norm_pos_iff.mpr hw) 13)] at hb
    linarith
  let tail : ℝ → ℂ := fun κ ↦ (κ : ℂ) ^ 6 * R6 κ *
    (scaledSigmaPoly4 r κ w + scaledSigmaPoly5 r κ w *
      (2 * asympPoly6 κ w * (κ : ℂ) ^ 2 + (κ : ℂ) ^ 14 * R6 κ)) / 30
  have hcont4 : Continuous fun κ : ℝ ↦ scaledSigmaPoly4 r κ w := by
    simp only [scaledSigmaPoly4_def, scaledSigmaPoly4Real_def]; fun_prop
  have hcont5 : Continuous fun κ : ℝ ↦ scaledSigmaPoly5 r κ w := by
    simp only [scaledSigmaPoly5_def]; fun_prop
  have hcont6 : Continuous fun κ : ℝ ↦ 2 * asympPoly6 κ w * (κ : ℂ) ^ 2 := by
    have heq : (fun κ : ℝ ↦ 2 * asympPoly6 κ w * (κ : ℂ) ^ 2) =
        fun κ : ℝ ↦ 2 * Complex.I * ((κ : ℂ) ^ 2 / w - (κ : ℂ) ^ 4 / w ^ 3 +
          3 * (κ : ℂ) ^ 6 / w ^ 5 - 15 * (κ : ℂ) ^ 8 / w ^ 7 +
          105 * (κ : ℂ) ^ 10 / w ^ 9 - 945 * (κ : ℂ) ^ 12 / w ^ 11) := by
      ext κ; rw [asympPoly6_def, asympPoly6Real_def, asympPoly4Real_def]; ring
    rw [heq]; fun_prop
  have hκ1 : ∀ᶠ κ : ℝ in 𝓝[s] (0 : ℝ), |κ| ≤ 1 :=
    nhdsWithin_le_nhds (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      fun κ hκ ↦ by simpa [Real.dist_eq] using hκ.le)
  let M : ℝ := (C / ‖w‖ ^ 13) * ((‖scaledSigmaPoly4 r 0 w‖ + 1) +
    (‖scaledSigmaPoly5 r 0 w‖ + 1) *
      ((‖2 * asympPoly6 0 w * (0 : ℂ) ^ 2‖ + 1) + C / ‖w‖ ^ 13)) / 30
  have htail : Tendsto tail (𝓝[s] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using (((continuous_pow 6).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).mul_const M)
    filter_upwards [hR6_bd, nhdsWithin_le_nhds (eventually_norm_le_of_continuous hcont4),
      nhdsWithin_le_nhds (eventually_norm_le_of_continuous hcont5),
      nhdsWithin_le_nhds (eventually_norm_le_of_continuous hcont6), hκ1]
      with κ hR h4 h5 h6 hκ_le
    dsimp only [tail]
    have hpow14 : ‖(κ : ℂ) ^ 14‖ ≤ 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) hκ_le
    have hpow6 : ‖(κ : ℂ) ^ 6‖ = |κ| ^ 6 := by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hinner : ‖scaledSigmaPoly4 r κ w + scaledSigmaPoly5 r κ w *
        (2 * asympPoly6 κ w * (κ : ℂ) ^ 2 + (κ : ℂ) ^ 14 * R6 κ)‖ ≤
        (‖scaledSigmaPoly4 r 0 w‖ + 1) + (‖scaledSigmaPoly5 r 0 w‖ + 1) *
          ((‖2 * asympPoly6 0 w * (0 : ℂ) ^ 2‖ + 1) + C / ‖w‖ ^ 13) := by
      refine (norm_add_le _ _).trans (add_le_add h4 ?_)
      rw [norm_mul]
      refine mul_le_mul h5 ((norm_add_le _ _).trans (add_le_add h6 ?_)) (norm_nonneg _) ?_
      · rw [norm_mul]
        exact (mul_le_mul hpow14 hR (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      · positivity
    rw [norm_div, norm_mul, norm_mul, hpow6, show ‖(30 : ℂ)‖ = 30 by norm_num]
    calc |κ| ^ 6 * ‖R6 κ‖ * ‖scaledSigmaPoly4 r κ w + _‖ / 30
        ≤ |κ| ^ 6 * (C / ‖w‖ ^ 13) * ((‖scaledSigmaPoly4 r 0 w‖ + 1) +
            (‖scaledSigmaPoly5 r 0 w‖ + 1) *
              ((‖2 * asympPoly6 0 w * (0 : ℂ) ^ 2‖ + 1) + C / ‖w‖ ^ 13)) / 30 := by
          gcongr
      _ = |κ| ^ 6 * M := by dsimp only [M]; ring
      _ = κ ^ 6 * M := by rw [show |κ| ^ 6 = (|κ| ^ 2) ^ 3 by ring, sq_abs, ← pow_mul]
  have hpoly := (tendsto_diffAcAsympPoly_zero r w).mono_left (nhdsWithin_le_nhds (s := s))
  have hsum : Tendsto (fun κ : ℝ ↦ diffAcAsympPoly r κ w + tail κ) (𝓝[s] (0 : ℝ))
      (𝓝 ((w - 1) ^ 3 * (w - (r : ℂ)) / w ^ 4)) := by
    simpa only [add_zero] using hpoly.add htail
  refine hsum.congr' ?_
  filter_upwards [hs] with κ hκ
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hZeq : Zfun (Complex.I * w / (κ : ℂ)) =
      (κ : ℂ) * (asympPoly6 κ w + (κ : ℂ) ^ 12 * R6 κ) := by
    dsimp only [R6]; field_simp [hκC]; ring
  rw [hZeq, sigmaDiffAcOf_eq_asympPoly_add hκ hw (R6 κ)]

private lemma im_I_mul_div_ofReal_ne_zero {w : ℂ} (hwre : w.re ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) :
    (Complex.I * w / (κ : ℂ)).im ≠ 0 := by
  rw [Complex.div_ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add]
  exact div_ne_zero hwre hκ

private lemma im_I_mul_div_ofReal_nonneg {w : ℂ} (hwre : 0 < w.re) {κ : ℝ} (hκ : 0 < κ) :
    0 ≤ (Complex.I * w / (κ : ℂ)).im := by
  rw [Complex.div_ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add]
  exact (div_pos hwre hκ).le

private lemma im_I_mul_div_ofReal_nonpos {w : ℂ} (hwre : w.re < 0) {κ : ℝ} (hκ : 0 < κ) :
    (Complex.I * w / (κ : ℂ)).im ≤ 0 := by
  rw [Complex.div_ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add]
  exact (div_neg_of_neg_of_pos hwre hκ).le

/-- For fixed $\tau \neq 0$, $r \in \mathbb{R}$, and $\lambda \in \mathbb{C}$ off the essential
line ($\mathrm{Re}\,\lambda \neq -1/\tau$), as $\kappa \to 0$ in $\mathbb{R} \setminus \{0\}$,
$\Sigma_{\mathrm{shear}}(\kappa, r, \mathrm{i}\frac{\tau\lambda + 1}{\kappa}) \to
\frac{\tau\lambda(\tau\lambda + 1 - r)}{(\tau\lambda + 1)^2}$. -/
theorem tendsto_sigmaShear_kappa_zero {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {lam : ℂ}
    (hlam : lam.re ≠ -(1 / τ)) :
    Tendsto
      (fun κ : ℝ ↦ sigmaShear (κ : ℂ) (r : ℂ) (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (((τ : ℂ) * lam) * ((τ : ℂ) * lam + 1 - (r : ℂ)) / ((τ : ℂ) * lam + 1) ^ 2)) := by
  set w : ℂ := (τ : ℂ) * lam + 1
  have hwre : w.re ≠ 0 := w_re_ne_zero_of_re_ne hτ hlam
  have hw : w ≠ 0 := fun h ↦ hwre (by simp [h])
  obtain ⟨C, hC, hbd⟩ := Complex.exists_bound_plasmaDispersion_asymp 4
  have hs : ∀ᶠ κ : ℝ in 𝓝[≠] (0 : ℝ), κ ≠ 0 := eventually_mem_nhdsWithin
  have hlim := tendsto_sigmaShearOf_asymp_zero Complex.plasmaDispersion r hw hs
    ⟨C, hC, hs.mono fun κ hκ ↦ hbd _ (im_I_mul_div_ofReal_ne_zero hwre hκ)⟩
  simpa only [sigmaShear_def, show w - 1 = (τ : ℂ) * lam from by dsimp only [w]; ring,
    show w - (r : ℂ) = (τ : ℂ) * lam + 1 - (r : ℂ) from rfl] using hlim

/-- For fixed $\tau \neq 0$, $r \in \mathbb{R}$, and $\lambda \in \mathbb{C}$ off the essential
line ($\mathrm{Re}\,\lambda \neq -1/\tau$), as $\kappa \to 0$ in $\mathbb{R} \setminus \{0\}$,
$\Sigma_{\mathrm{diff,ac}}(\kappa, r, \mathrm{i}\frac{\tau\lambda + 1}{\kappa}) \to
\frac{(\tau\lambda)^3(\tau\lambda + 1 - r)}{(\tau\lambda + 1)^4}$. -/
theorem tendsto_sigmaDiffAc_kappa_zero {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {lam : ℂ}
    (hlam : lam.re ≠ -(1 / τ)) :
    Tendsto
      (fun κ : ℝ ↦ sigmaDiffAc (κ : ℂ) (r : ℂ) (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (((τ : ℂ) * lam) ^ 3 * ((τ : ℂ) * lam + 1 - (r : ℂ)) / ((τ : ℂ) * lam + 1) ^ 4)) := by
  set w : ℂ := (τ : ℂ) * lam + 1
  have hwre : w.re ≠ 0 := w_re_ne_zero_of_re_ne hτ hlam
  have hw : w ≠ 0 := fun h ↦ hwre (by simp [h])
  obtain ⟨C, hC, hbd⟩ := Complex.exists_bound_plasmaDispersion_asymp 6
  have hs : ∀ᶠ κ : ℝ in 𝓝[≠] (0 : ℝ), κ ≠ 0 := eventually_mem_nhdsWithin
  have hlim := tendsto_sigmaDiffAcOf_asymp_zero Complex.plasmaDispersion r hw hs
    ⟨C, hC, hs.mono fun κ hκ ↦ hbd _ (im_I_mul_div_ofReal_ne_zero hwre hκ)⟩
  simpa only [sigmaDiffAc_def, show w - 1 = (τ : ℂ) * lam from by dsimp only [w]; ring,
    show w - (r : ℂ) = (τ : ℂ) * lam + 1 - (r : ℂ) from rfl] using hlim

private lemma prod_limit_algebra (a b c : ℂ) :
    (a * b / c ^ 2) ^ 2 * (a ^ 3 * b / c ^ 4) = a ^ 5 * b ^ 3 / c ^ 8 := by
  rw [div_pow, div_mul_div_comm, ← pow_mul, ← pow_add]
  ring

/-- For fixed $\tau \neq 0$, $r \in \mathbb{R}$, and $\lambda \in \mathbb{C}$ off the essential
line ($\mathrm{Re}\,\lambda \neq -1/\tau$), the aligned spectral determinant
$\det(\mathbf{D}_r G_S^{\mathrm{aligned}}(\kappa, -\tau\lambda - 1) - \mathrm{Id})$ converges as
$\kappa \to 0$ to $\frac{(\tau\lambda)^5 (\tau\lambda + 1 - r)^3}{(\tau\lambda + 1)^8}$. -/
theorem tendsto_spectralFunction_kappa_zero {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) {lam : ℂ}
    (hlam : lam.re ≠ -(1 / τ)) :
    Tendsto
      (fun κ : ℝ ↦ (diagDr r * alignedGreenMatrix κ (-(τ : ℂ) * lam - 1) - 1).det)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (((τ : ℂ) * lam) ^ 5 * ((τ : ℂ) * lam + 1 - (r : ℂ)) ^ 3 /
        ((τ : ℂ) * lam + 1) ^ 8)) := by
  have hz : (-(τ : ℂ) * lam - 1).re ≠ 0 := by
    have hre := w_re_ne_zero_of_re_ne hτ hlam
    intro h0
    apply hre
    have h1 : (-(τ : ℂ) * lam - 1).re = -((τ : ℂ) * lam + 1).re := by
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re]; ring
    linarith
  have hprod := ((tendsto_sigmaShear_kappa_zero hτ r hlam).pow 2).mul
    (tendsto_sigmaDiffAc_kappa_zero hτ r hlam)
  rw [prod_limit_algebra] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : κ ≠ 0)
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hzeta : (-(τ : ℂ) * lam - 1) / (Complex.I * (κ : ℂ)) =
      Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ) := by
    field_simp [Complex.I_ne_zero, hκC]; rw [Complex.I_sq]; ring
  rw [alignedGreenMatrix_eq_smul_matrixN hκ hz, hzeta, ← diagDrC_ofReal r]
  have hmat : diagDrC (r : ℂ) *
        ((Complex.I * (κ : ℂ))⁻¹ • matrixN (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ))) - 1 =
      (Complex.I * (κ : ℂ))⁻¹ •
        (diagDrC (r : ℂ) * matrixN (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ)) -
          (Complex.I * (κ : ℂ)) • 1) := by
    have hIC : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hκC
    rw [Matrix.mul_smul, smul_sub, smul_smul, inv_mul_cancel₀ hIC, one_smul]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, matrixN_def,
    det_diagDrC_mul_matrixNOf_sub_smul_one, sigmaShear_def, sigmaShearOf_def,
    sigmaDiffAc_def, sigmaDiffAcOf_def]
  have hI8 : (Complex.I * (κ : ℂ))⁻¹ ^ 8 = ((κ : ℂ) ^ 8)⁻¹ := by
    rw [inv_pow, mul_pow, show (Complex.I : ℂ) ^ 8 = 1 by
      rw [show (8 : ℕ) = 2 * 4 by rfl, cpow_I_even]; norm_num, one_mul]
  rw [hI8]; field_simp [hκC]; ring

/-- One-sided $\kappa \to 0^+$ convergence of `sigmaShearPos` on
$\tau\,\mathrm{Re}\,\lambda + 1 > 0$. -/
theorem tendsto_sigmaShearPos_kappa_zero (r : ℝ) {τ : ℝ} {lam : ℂ}
    (hlam : 0 < τ * lam.re + 1) :
    Tendsto
      (fun κ : ℝ ↦ sigmaShearPos (κ : ℂ) (r : ℂ) (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((τ : ℂ) * lam) * ((τ : ℂ) * lam + 1 - (r : ℂ)) / ((τ : ℂ) * lam + 1) ^ 2)) := by
  set w : ℂ := (τ : ℂ) * lam + 1
  have hwre : 0 < w.re := by simpa [w] using hlam
  have hw : w ≠ 0 := fun h ↦ hwre.ne' (by simp [h])
  obtain ⟨C, hC, hbd⟩ := Complex.exists_bound_plasmaDispersionPos_asymp 4
  have hs : ∀ᶠ κ : ℝ in 𝓝[>] (0 : ℝ), κ ≠ 0 := eventually_mem_nhdsWithin.mono fun _ h ↦ h.ne'
  have hlim := tendsto_sigmaShearOf_asymp_zero Complex.plasmaDispersionPos r hw hs
    ⟨C, hC, eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ hbd _
      (im_I_mul_div_ofReal_nonneg hwre hκ) fun h0 ↦ absurd h0
        (div_ne_zero (mul_ne_zero Complex.I_ne_zero hw) (Complex.ofReal_ne_zero.mpr hκ.ne'))⟩
  simpa only [sigmaShearPos_def, show w - 1 = (τ : ℂ) * lam from by dsimp only [w]; ring,
    show w - (r : ℂ) = (τ : ℂ) * lam + 1 - (r : ℂ) from rfl] using hlim

/-- One-sided $\kappa \to 0^+$ convergence of `sigmaDiffAcPos` on
$\tau\,\mathrm{Re}\,\lambda + 1 > 0$. -/
theorem tendsto_sigmaDiffAcPos_kappa_zero (r : ℝ) {τ : ℝ} {lam : ℂ}
    (hlam : 0 < τ * lam.re + 1) :
    Tendsto
      (fun κ : ℝ ↦ sigmaDiffAcPos (κ : ℂ) (r : ℂ) (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((τ : ℂ) * lam) ^ 3 * ((τ : ℂ) * lam + 1 - (r : ℂ)) / ((τ : ℂ) * lam + 1) ^ 4)) := by
  set w : ℂ := (τ : ℂ) * lam + 1
  have hwre : 0 < w.re := by simpa [w] using hlam
  have hw : w ≠ 0 := fun h ↦ hwre.ne' (by simp [h])
  obtain ⟨C, hC, hbd⟩ := Complex.exists_bound_plasmaDispersionPos_asymp 6
  have hs : ∀ᶠ κ : ℝ in 𝓝[>] (0 : ℝ), κ ≠ 0 := eventually_mem_nhdsWithin.mono fun _ h ↦ h.ne'
  have hlim := tendsto_sigmaDiffAcOf_asymp_zero Complex.plasmaDispersionPos r hw hs
    ⟨C, hC, eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ hbd _
      (im_I_mul_div_ofReal_nonneg hwre hκ) fun h0 ↦ absurd h0
        (div_ne_zero (mul_ne_zero Complex.I_ne_zero hw) (Complex.ofReal_ne_zero.mpr hκ.ne'))⟩
  simpa only [sigmaDiffAcPos_def, show w - 1 = (τ : ℂ) * lam from by dsimp only [w]; ring,
    show w - (r : ℂ) = (τ : ℂ) * lam + 1 - (r : ℂ) from rfl] using hlim

/-- One-sided $\kappa \to 0^+$ convergence of `sigmaShearNeg` on
$\tau\,\mathrm{Re}\,\lambda + 1 < 0$. -/
theorem tendsto_sigmaShearNeg_kappa_zero (r : ℝ) {τ : ℝ} {lam : ℂ}
    (hlam : τ * lam.re + 1 < 0) :
    Tendsto
      (fun κ : ℝ ↦ sigmaShearNeg (κ : ℂ) (r : ℂ) (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((τ : ℂ) * lam) * ((τ : ℂ) * lam + 1 - (r : ℂ)) / ((τ : ℂ) * lam + 1) ^ 2)) := by
  set w : ℂ := (τ : ℂ) * lam + 1
  have hwre : w.re < 0 := by simpa [w] using hlam
  have hw : w ≠ 0 := fun h ↦ hwre.ne (by simp [h])
  obtain ⟨C, hC, hbd⟩ := Complex.exists_bound_plasmaDispersionNeg_asymp 4
  have hs : ∀ᶠ κ : ℝ in 𝓝[>] (0 : ℝ), κ ≠ 0 := eventually_mem_nhdsWithin.mono fun _ h ↦ h.ne'
  have hlim := tendsto_sigmaShearOf_asymp_zero Complex.plasmaDispersionNeg r hw hs
    ⟨C, hC, eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ hbd _
      (im_I_mul_div_ofReal_nonpos hwre hκ) fun h0 ↦ absurd h0
        (div_ne_zero (mul_ne_zero Complex.I_ne_zero hw) (Complex.ofReal_ne_zero.mpr hκ.ne'))⟩
  simpa only [sigmaShearNeg_def, show w - 1 = (τ : ℂ) * lam from by dsimp only [w]; ring,
    show w - (r : ℂ) = (τ : ℂ) * lam + 1 - (r : ℂ) from rfl] using hlim

/-- One-sided $\kappa \to 0^+$ convergence of `sigmaDiffAcNeg` on
$\tau\,\mathrm{Re}\,\lambda + 1 < 0$. -/
theorem tendsto_sigmaDiffAcNeg_kappa_zero (r : ℝ) {τ : ℝ} {lam : ℂ}
    (hlam : τ * lam.re + 1 < 0) :
    Tendsto
      (fun κ : ℝ ↦ sigmaDiffAcNeg (κ : ℂ) (r : ℂ) (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((τ : ℂ) * lam) ^ 3 * ((τ : ℂ) * lam + 1 - (r : ℂ)) / ((τ : ℂ) * lam + 1) ^ 4)) := by
  set w : ℂ := (τ : ℂ) * lam + 1
  have hwre : w.re < 0 := by simpa [w] using hlam
  have hw : w ≠ 0 := fun h ↦ hwre.ne (by simp [h])
  obtain ⟨C, hC, hbd⟩ := Complex.exists_bound_plasmaDispersionNeg_asymp 6
  have hs : ∀ᶠ κ : ℝ in 𝓝[>] (0 : ℝ), κ ≠ 0 := eventually_mem_nhdsWithin.mono fun _ h ↦ h.ne'
  have hlim := tendsto_sigmaDiffAcOf_asymp_zero Complex.plasmaDispersionNeg r hw hs
    ⟨C, hC, eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ hbd _
      (im_I_mul_div_ofReal_nonpos hwre hκ) fun h0 ↦ absurd h0
        (div_ne_zero (mul_ne_zero Complex.I_ne_zero hw) (Complex.ofReal_ne_zero.mpr hκ.ne'))⟩
  simpa only [sigmaDiffAcNeg_def, show w - 1 = (τ : ℂ) * lam from by dsimp only [w]; ring,
    show w - (r : ℂ) = (τ : ℂ) * lam + 1 - (r : ℂ) from rfl] using hlim

/-- One-sided $\kappa \to 0^+$ convergence of the upper-sheet spectral product on
$\tau\,\mathrm{Re}\,\lambda + 1 > 0$. -/
theorem tendsto_spectralFunctionPos_kappa_zero (r : ℝ) {τ : ℝ} {lam : ℂ}
    (hlam : 0 < τ * lam.re + 1) :
    Tendsto
      (fun κ : ℝ ↦
        (sigmaShearPos (κ : ℂ) (r : ℂ) (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ))) ^ 2 *
          sigmaDiffAcPos (κ : ℂ) (r : ℂ) (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((τ : ℂ) * lam) ^ 5 * ((τ : ℂ) * lam + 1 - (r : ℂ)) ^ 3 /
        ((τ : ℂ) * lam + 1) ^ 8)) := by
  have hprod := ((tendsto_sigmaShearPos_kappa_zero r hlam).pow 2).mul
    (tendsto_sigmaDiffAcPos_kappa_zero r hlam)
  rwa [prod_limit_algebra] at hprod

/-- One-sided $\kappa \to 0^+$ convergence of the lower-sheet spectral product on
$\tau\,\mathrm{Re}\,\lambda + 1 < 0$. -/
theorem tendsto_spectralFunctionNeg_kappa_zero (r : ℝ) {τ : ℝ} {lam : ℂ}
    (hlam : τ * lam.re + 1 < 0) :
    Tendsto
      (fun κ : ℝ ↦
        (sigmaShearNeg (κ : ℂ) (r : ℂ) (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ))) ^ 2 *
          sigmaDiffAcNeg (κ : ℂ) (r : ℂ) (Complex.I * ((τ : ℂ) * lam + 1) / (κ : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (((τ : ℂ) * lam) ^ 5 * ((τ : ℂ) * lam + 1 - (r : ℂ)) ^ 3 /
        ((τ : ℂ) * lam + 1) ^ 8)) := by
  have hprod := ((tendsto_sigmaShearNeg_kappa_zero r hlam).pow 2).mul
    (tendsto_sigmaDiffAcNeg_kappa_zero r hlam)
  rwa [prod_limit_algebra] at hprod

/-- Counterexample refuting the conflicting real-part sign assumptions in the source $\kappa \to 0$
discussion (`main.tex:778, 781`): at $\tau = 1, \lambda = -2$, we have $\mathrm{Re}\,\lambda < 0$
yet $\mathrm{Im}\,\zeta < 0$ for all $\kappa > 0$; conversely at $\lambda = 0$,
$\mathrm{Im}\,\zeta > 0$ holds even though neither $\mathrm{Re}\,\lambda < 0$ nor
$\mathrm{Re}\,\lambda > 0$ holds. -/
theorem kappa_limit_assumption_counterexample (k : WaveVec) (hk : 0 < waveNumber k) :
    ((-2 : ℂ).re < 0 ∧
      (Complex.I * ((1 : ℝ) * (-2 : ℂ) + 1) / ((1 * waveNumber k : ℝ) : ℂ)).im < 0) ∧
    (¬ 0 < (0 : ℂ).re ∧ ¬ (0 : ℂ).re < 0 ∧
      0 < (Complex.I * ((1 : ℝ) * (0 : ℂ) + 1) / ((1 * waveNumber k : ℝ) : ℂ)).im) := by
  have him1 : (Complex.I * ((1 : ℝ) * (-2 : ℂ) + 1) / ((1 * waveNumber k : ℝ) : ℂ)).im =
      -(waveNumber k)⁻¹ := by
    rw [Complex.div_ofReal_im]; simp [one_mul]; ring
  have him0 : (Complex.I * ((1 : ℝ) * (0 : ℂ) + 1) / ((1 * waveNumber k : ℝ) : ℂ)).im =
      (waveNumber k)⁻¹ := by
    rw [Complex.div_ofReal_im]; simp [one_mul]
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩⟩
  · rw [him1]; exact neg_lt_zero.mpr (inv_pos.mpr hk)
  · rw [him0]; exact inv_pos.mpr hk

end Papers.arxiv_2305_06612

end
