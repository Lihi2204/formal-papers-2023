module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Grønborg, "Chimeras in the
   two-community Kuramoto model with an external drive", arXiv:2309.12848 (v1),
   https://arxiv.org/abs/2309.12848v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2309_12848.LorentzianReduction

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Polar Reduction, Chimera Equilibria, and Bifurcation Criteria

This module formalizes the analytical derivations and bifurcation criteria in the Numerical
Analysis section of Jens Grønborg, *Chimeras in the two-community Kuramoto model with an external
drive* (`arXiv:2309.12848v1`):

1. **Symmetric normalized coupling and 3D polar reduction** (`symmetricCoupling`,
   `shiftedSakaguchi`, `detuningFreq`, `chimeraPolarVectorField`,
   `twoCommunityComplexODE_eq_symmetricZeroDisp`, `complexODE_reduces_to_chimeraPolar`):
   under $K_{11} = K_{22} = \frac{1+A}{2}$, $K_{12} = K_{21} = \frac{1-A}{2}$,
   $\beta_{\mathrm{OA}} = \frac{\pi}{2} - \beta$, $\omega_\sigma = \Omega - \omega_{0\sigma}$,
   zero frequency dispersion $\Delta_\sigma = 0$, and synchronized first community
   $r_1 = e^{-i\phi_1}$ ($|r_1| = 1$) with $r_2 = r e^{-i\phi_2}$ ($r > 0$), the two-community
   complex Ott-Antonsen ODE reduces to the 3D polar system.
2. **Solid-torus state space and invariant synchronized manifold** (`IsFullSyncState`,
   `IsChimeraState`, `chimeraPolar_r_eq_one_invariant`, `chimeraPolar_periodic_phi1`,
   `chimeraPolar_periodic_phi2`):
   $2\pi$-periodicity in $(\phi_1, \phi_2)$ on the solid torus $[0, 1] \times \mathbb{T}^2$
   and invariance of the boundary torus $\{r = 1\}$ representing complete synchronization, while
   chimera states occupy the interior $0 < r < 1$.
3. **Interior chimera equilibria** (`IsChimeraEquilibrium`,
   `exists_chimeraEquilibrium_of_target`, `exists_chimeraEquilibrium_concrete`):
   algebraic characterization of fixed points in $(0, 1) \times \mathbb{R}^2$ and an explicit
   non-degenerate interior chimera equilibrium witness.
4. **Bifurcation and Shilnikov saddle-focus divergence criteria** (`chimeraJacobian`,
   `chimeraJacobian_trace`, `IsSaddleFocusEigenvalues`,
   `saddleFocus_neutral_divergence_iff_trace_zero`, `shilnikov_repeller_iff_trace_sign`,
   `IsSaddleNodeMatrix`, `IsBogdanovTakensMatrix`, `IsZeroHopfMatrix`):
   proving that for a saddle-focus equilibrium with eigenvalues $\lambda_1 \in \mathbb{R}$ and
   $\mu_{1,2} = \sigma \pm i\omega$ ($\omega \neq 0$, $\lambda_1 \sigma < 0$), the neutral
   saddle-focus condition $\lambda_1 + \mathrm{Re}(\mu_1) + \mathrm{Re}(\mu_2) = 0$ is equivalent
   to $\mathrm{tr}(Df) = 0$, and the Shilnikov chaotic repeller inequality $|\sigma| < |\lambda_1|$
   holds if and only if $\lambda_1 \cdot \mathrm{tr}(Df) > 0$.

## Main declarations

- `Papers.arxiv_2309_12848.chimeraPolarVectorField`: 3D polar vector field.
- `Papers.arxiv_2309_12848.twoCommunityComplexODE_eq_symmetricZeroDisp`: specialization of
  `twoCommunityComplexODE` to symmetric zero-dispersion coupling.
- `Papers.arxiv_2309_12848.complexODE_reduces_to_chimeraPolar`: equivalence between the
  symmetric zero-dispersion complex ODE on $|r_1| = 1$, $r_2 = r e^{-i\phi_2}$ ($r > 0$) and the
  3D polar ODE system.
- `Papers.arxiv_2309_12848.chimeraPolar_r_eq_one_invariant`: invariance of the synchronized
  torus boundary $r = 1$.
- `Papers.arxiv_2309_12848.exists_chimeraEquilibrium_concrete`: explicit non-degenerate
  interior chimera equilibrium with $0 < r < 1$.
- `Papers.arxiv_2309_12848.saddleFocus_neutral_divergence_iff_trace_zero`: equivalence of
  $\lambda_1 + \mathrm{Re}(\mu_1) + \mathrm{Re}(\mu_2) = 0$ and $\mathrm{tr}(J) = 0$.

## Source correspondence

- `nr.tex`: parameter reductions (lines 5–13), 3D polar ODE
  system `\label{kuf}` (lines 14–20), solid-torus state space & chimera interior (lines 30–32,
  41–43), codimension-1/2 bifurcations (lines 37–40), and neutrally-divergent saddle-focus /
  Shilnikov criterion (lines 70–73).

## Formalization Notes

1. In `nr.tex` (`\label{kuf}`, line 18), the coupling term inside $d\phi_2/dt$ is misprinted as
   $(1-A)\sin(\phi_1 - \phi_2 + \beta)$ instead of $(1-A)\cos(\phi_1 - \phi_2 + \beta)$ when
   taking the imaginary part of $\dot r_2 / r_2$ under the phase shift
   $\beta_{\mathrm{OA}} = \pi/2 - \beta$; we formalize the exact cosine term in
   `chimeraPolarVectorField` and prove its derivation in `complexODE_reduces_to_chimeraPolar`.
-/

public section

open Complex Matrix Polynomial
open scoped Real

namespace Papers.arxiv_2309_12848

/-! ### 1. Symmetric Coupling & 3D Polar Reduction -/

/-- Symmetric normalized coupling matrix $K_{11} = K_{22} = \frac{1+A}{2}$ and
$K_{12} = K_{21} = \frac{1-A}{2}$ satisfying $K_{11} + K_{12} = 1$ and $K_{11} - K_{12} = A$. -/
noncomputable def symmetricCoupling (A : ℝ) (σ σ' : Fin 2) : ℝ :=
  if σ = σ' then (1 + A) / 2 else (1 - A) / 2

@[simp]
theorem symmetricCoupling_diag (A : ℝ) (σ : Fin 2) :
    symmetricCoupling A σ σ = (1 + A) / 2 := by
  simp [symmetricCoupling]

@[simp]
theorem symmetricCoupling_offDiag (A : ℝ) {σ σ' : Fin 2} (h : σ ≠ σ') :
    symmetricCoupling A σ σ' = (1 - A) / 2 := by
  simp [symmetricCoupling, h]

theorem symmetricCoupling_sum_eq_one (A : ℝ) :
    symmetricCoupling A 0 0 + symmetricCoupling A 0 1 = 1 := by
  simp [symmetricCoupling]
  ring

theorem symmetricCoupling_diff_eq (A : ℝ) :
    symmetricCoupling A 0 0 - symmetricCoupling A 0 1 = A := by
  simp [symmetricCoupling]
  ring

/-- Shifted Sakaguchi phase-lag parameter $\beta_{\mathrm{OA}} = \frac{\pi}{2} - \beta$. -/
noncomputable def shiftedSakaguchi (β : ℝ) : ℝ :=
  Real.pi / 2 - β

/-- Detuning frequency $\omega_\sigma = \Omega - \omega_{0\sigma}$. -/
def detuningFreq (Ω ω₀ : ℝ) : ℝ :=
  Ω - ω₀

/-- 3D polar chimera vector field $(F_r, F_{\phi_1}, F_{\phi_2})$ for parameters
$(A, \beta, \Lambda, \omega_1, \omega_2)$ and state $(r, \phi_1, \phi_2) \in \mathbb{R}^3$. -/
noncomputable def chimeraPolarVectorField (A β Λ ω₁ ω₂ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := x.1
  let φ₁ := x.2.1
  let φ₂ := x.2.2
  ( ((1 - r ^ 2) / 4) *
      ((1 - A) * Real.sin (φ₁ - φ₂ + β) + (1 + A) * r * Real.sin β + 2 * Λ * Real.cos φ₂),
    ω₁ - ((1 - A) / 2) * r * Real.cos (φ₂ - φ₁ + β) - ((1 + A) / 2) * Real.cos β -
      Λ * Real.sin φ₁,
    ω₂ - ((1 + r ^ 2) / (4 * r)) *
      ((1 - A) * Real.cos (φ₁ - φ₂ + β) + (1 + A) * r * Real.cos β + 2 * Λ * Real.sin φ₂) )

/-- Unfolding identity for `chimeraPolarVectorField`. -/
theorem chimeraPolarVectorField_apply (A β Λ ω₁ ω₂ r φ₁ φ₂ : ℝ) :
    chimeraPolarVectorField A β Λ ω₁ ω₂ (r, φ₁, φ₂) =
      ( ((1 - r ^ 2) / 4) *
          ((1 - A) * Real.sin (φ₁ - φ₂ + β) + (1 + A) * r * Real.sin β + 2 * Λ * Real.cos φ₂),
        ω₁ - ((1 - A) / 2) * r * Real.cos (φ₂ - φ₁ + β) - ((1 + A) / 2) * Real.cos β -
          Λ * Real.sin φ₁,
        ω₂ - ((1 + r ^ 2) / (4 * r)) *
          ((1 - A) * Real.cos (φ₁ - φ₂ + β) +
            (1 + A) * r * Real.cos β + 2 * Λ * Real.sin φ₂) ) := by
  unfold chimeraPolarVectorField
  rfl

/-- Zero-dispersion symmetric complex Ott-Antonsen right-hand side for community
$\sigma \in \mathrm{Fin}\,2$ with external drive weight $\Lambda$. -/
noncomputable def symmetricZeroDispComplexRHS (A β ω_det Λ : ℝ) (r₁ r₂ : ℂ)
    (σ : Fin 2) : ℂ :=
  let rσ : ℂ := if σ = 0 then r₁ else r₂
  let β_oa : ℝ := shiftedSakaguchi β
  (-Complex.I * (ω_det : ℂ) * rσ) +
    (1 / 2 : ℂ) *
      ((symmetricCoupling A σ 0 : ℂ) * r₁ * Complex.exp (Complex.I * (β_oa : ℂ)) +
        (symmetricCoupling A σ 1 : ℂ) * r₂ * Complex.exp (Complex.I * (β_oa : ℂ)) +
        (Λ : ℂ) -
        ((symmetricCoupling A σ 0 : ℂ) * starRingEnd ℂ r₁ *
            Complex.exp (-Complex.I * (β_oa : ℂ)) +
          (symmetricCoupling A σ 1 : ℂ) * starRingEnd ℂ r₂ *
            Complex.exp (-Complex.I * (β_oa : ℂ)) +
          (Λ : ℂ)) * rσ ^ 2)

/-- Specialization of `twoCommunityComplexODE` at zero dispersion
$\Delta_\sigma = 0$, symmetric coupling `symmetricCoupling A`, detuning frequencies
$\omega_{0\sigma} = \Omega - \omega_\sigma$, and phase-lag angle
$-\beta_{\mathrm{OA}} = -(\pi/2 - \beta)$ to `symmetricZeroDispComplexRHS`. -/
theorem twoCommunityComplexODE_eq_symmetricZeroDisp (A β Λ Ω ω₁ ω₂ : ℝ)
    (r₁ r₂ : ℂ) (σ : Fin 2) :
    let ω₀ : Fin 2 → ℝ := fun τ ↦ Ω - if τ = 0 then ω₁ else ω₂
    let r : Fin 2 → ℂ := fun τ ↦ if τ = 0 then r₁ else r₂
    twoCommunityComplexODE ω₀ (fun _ ↦ 0) (symmetricCoupling A)
        (-(shiftedSakaguchi β)) Λ Ω r σ =
      symmetricZeroDispComplexRHS A β (if σ = 0 then ω₁ else ω₂) Λ r₁ r₂ σ := by
  intro ω₀ r
  rw [twoCommunityComplexODE_def, twoCommunityCouplingField_def]
  unfold symmetricZeroDispComplexRHS
  dsimp only [ω₀, r]
  have hfreq : (Ω - (if σ = 0 then ω₁ else ω₂) - Ω : ℝ) = -(if σ = 0 then ω₁ else ω₂) := by
    ring
  rw [Fin.sum_univ_two, hfreq]
  simp only [↓reduceIte, one_ne_zero, neg_zero, Complex.ofReal_zero, zero_add, Complex.ofReal_neg,
    neg_neg, mul_neg, neg_mul, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I]

private lemma exp_I_shiftedSakaguchi (β : ℝ) :
    Complex.exp (Complex.I * (shiftedSakaguchi β : ℂ)) =
      Complex.I * Complex.exp (-Complex.I * (β : ℂ)) := by
  unfold shiftedSakaguchi
  have h1 : Complex.I * ((Real.pi / 2 - β : ℝ) : ℂ) =
      Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + (-Complex.I * (β : ℂ)) := by
    push_cast; ring
  rw [h1, Complex.exp_add]
  have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  rw [hpi2]

private lemma exp_neg_I_shiftedSakaguchi (β : ℝ) :
    Complex.exp (-Complex.I * (shiftedSakaguchi β : ℂ)) =
      -Complex.I * Complex.exp (Complex.I * (β : ℂ)) := by
  unfold shiftedSakaguchi
  have h1 : -Complex.I * ((Real.pi / 2 - β : ℝ) : ℂ) =
      -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) + Complex.I * (β : ℂ) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_neg]
  have hpi2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  rw [hpi2, inv_I]

/-- Polar reduction (`\label{kuf}`, eq. (11)): for $r_1 = e^{-i\phi_1}$ and $r_2 = r e^{-i\phi_2}$
with $r \neq 0$, the zero-dispersion symmetric complex Ott-Antonsen vector field with external
drive $\Lambda$ matches the 3D polar vector field `chimeraPolarVectorField` identically:
- Community 1 (`σ = 0`): `RHS_0 = -i F_{φ₁} r₁` (tangent to the unit circle $|r_1| = 1$);
- Community 2 (`σ = 1`): `RHS_1 = (F_r - i r F_{φ₂}) e^{-iφ₂}`. -/
theorem complexODE_reduces_to_chimeraPolar (A β Λ ω₁ ω₂ r φ₁ φ₂ : ℝ) (hr : r ≠ 0) :
    let r₁ : ℂ := Complex.exp (-Complex.I * (φ₁ : ℂ))
    let r₂ : ℂ := (r : ℂ) * Complex.exp (-Complex.I * (φ₂ : ℂ))
    let F := chimeraPolarVectorField A β Λ ω₁ ω₂ (r, φ₁, φ₂)
    symmetricZeroDispComplexRHS A β ω₁ Λ r₁ r₂ 0 =
      -Complex.I * (F.2.1 : ℂ) * r₁ ∧
    symmetricZeroDispComplexRHS A β ω₂ Λ r₁ r₂ 1 =
      ((F.1 : ℂ) - Complex.I * (r : ℂ) * (F.2.2 : ℂ)) *
        Complex.exp (-Complex.I * (φ₂ : ℂ)) := by
  intro r₁ r₂ F
  have hcr₁ : starRingEnd ℂ r₁ = Complex.exp (Complex.I * (φ₁ : ℂ)) := by
    simp only [r₁, ← Complex.exp_conj]
    congr 1; simp
  have hcr₂ : starRingEnd ℂ r₂ = (r : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ)) := by
    simp only [r₂, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; simp
  have hs1 := exp_I_shiftedSakaguchi β
  have hs2 := exp_neg_I_shiftedSakaguchi β
  have hsin_c : ∀ x : ℝ, (Real.sin x : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-Complex.I * (x : ℂ))) /
        (2 * Complex.I) := by
    intro x
    have h1 : Complex.exp (Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp
    have h2 : Complex.exp (-Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
      have : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I]; simp [sub_eq_add_neg]
    rw [h1, h2]
    have hI : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hI]
    ring
  have hcos_c : ∀ x : ℝ, (Real.cos x : ℂ) =
      (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ))) / 2 := by
    intro x
    have h1 : Complex.exp (Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp
    have h2 : Complex.exp (-Complex.I * (x : ℂ)) =
        (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
      have : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I]; simp [sub_eq_add_neg]
    rw [h1, h2]
    ring
  constructor
  · -- Community 1 (`σ = 0`)
    unfold symmetricZeroDispComplexRHS
    dsimp only [F, chimeraPolarVectorField, r₁, r₂]
    rw [ite_eq_left rfl, symmetricCoupling_diag,
      symmetricCoupling_offDiag A (by decide : (0 : Fin 2) ≠ 1)]
    rw [hcr₁, hcr₂, hs1, hs2]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_one, hcos_c, hsin_c, mul_add, mul_sub,
      Complex.exp_add, Complex.exp_sub]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have he1 : Complex.exp (Complex.I * (φ₁ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have he2 : Complex.exp (Complex.I * (φ₂ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have heb : Complex.exp (Complex.I * (β : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hneg1 : Complex.exp (-Complex.I * (φ₁ : ℂ)) = (Complex.exp (Complex.I * (φ₁ : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hneg2 : Complex.exp (-Complex.I * (φ₂ : ℂ)) = (Complex.exp (Complex.I * (φ₂ : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hnegb : Complex.exp (-Complex.I * (β : ℂ)) = (Complex.exp (Complex.I * (β : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    simp only [hneg1, hneg2, hnegb]
    field_simp [hI, h2, he1, he2, heb]
    linear_combination (0 : ℂ) * Complex.I_sq
  · -- Community 2 (`σ = 1`)
    unfold symmetricZeroDispComplexRHS
    dsimp only [F, chimeraPolarVectorField, r₁, r₂]
    rw [ite_eq_right one_ne_zero, symmetricCoupling_diag,
      symmetricCoupling_offDiag A (by decide : (1 : Fin 2) ≠ 0)]
    rw [hcr₁, hcr₂, hs1, hs2]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one, hcos_c, hsin_c, mul_add,
      mul_sub, Complex.exp_add, Complex.exp_sub]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have he1 : Complex.exp (Complex.I * (φ₁ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have he2 : Complex.exp (Complex.I * (φ₂ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have heb : Complex.exp (Complex.I * (β : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hneg1 : Complex.exp (-Complex.I * (φ₁ : ℂ)) = (Complex.exp (Complex.I * (φ₁ : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hneg2 : Complex.exp (-Complex.I * (φ₂ : ℂ)) = (Complex.exp (Complex.I * (φ₂ : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have hnegb : Complex.exp (-Complex.I * (β : ℂ)) = (Complex.exp (Complex.I * (β : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    simp only [hneg1, hneg2, hnegb]
    field_simp [hI, h2, hr_c, he1, he2, heb]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-! ### 2. Solid-Torus State Space & Invariant Synchronized Manifold -/

/-- Complete synchronization state ($r = |r_2| = 1$, boundary of the solid torus). -/
def IsFullSyncState (r : ℝ) : Prop :=
  r = 1

/-- Chimera state ($0 < r = |r_2| < 1$, interior of the solid torus where community 1 is
synchronized and community 2 is partially desynchronized). -/
def IsChimeraState (r : ℝ) : Prop :=
  0 < r ∧ r < 1

/-- Invariance of the synchronized boundary torus $r = 1$: the radial velocity vanishes
identically whenever $r = 1$. -/
@[simp]
theorem chimeraPolar_r_eq_one_invariant (A β Λ ω₁ ω₂ φ₁ φ₂ : ℝ) :
    (chimeraPolarVectorField A β Λ ω₁ ω₂ (1, φ₁, φ₂)).1 = 0 := by
  simp [chimeraPolarVectorField]

/-- $2\pi$-periodicity of `chimeraPolarVectorField` in $\phi_1$. -/
theorem chimeraPolar_periodic_phi1 (A β Λ ω₁ ω₂ r φ₁ φ₂ : ℝ) :
    chimeraPolarVectorField A β Λ ω₁ ω₂ (r, φ₁ + 2 * Real.pi, φ₂) =
      chimeraPolarVectorField A β Λ ω₁ ω₂ (r, φ₁, φ₂) := by
  have h1 : φ₁ + 2 * Real.pi - φ₂ + β = (φ₁ - φ₂ + β) + 2 * Real.pi := by ring
  have h2 : φ₂ - (φ₁ + 2 * Real.pi) + β = (φ₂ - φ₁ + β) - 2 * Real.pi := by ring
  simp [chimeraPolarVectorField, h1, h2, Real.sin_add_two_pi, Real.cos_add_two_pi,
    Real.cos_sub_two_pi]

/-- $2\pi$-periodicity of `chimeraPolarVectorField` in $\phi_2$. -/
theorem chimeraPolar_periodic_phi2 (A β Λ ω₁ ω₂ r φ₁ φ₂ : ℝ) :
    chimeraPolarVectorField A β Λ ω₁ ω₂ (r, φ₁, φ₂ + 2 * Real.pi) =
      chimeraPolarVectorField A β Λ ω₁ ω₂ (r, φ₁, φ₂) := by
  have h1 : φ₁ - (φ₂ + 2 * Real.pi) + β = (φ₁ - φ₂ + β) - 2 * Real.pi := by ring
  have h2 : φ₂ + 2 * Real.pi - φ₁ + β = (φ₂ - φ₁ + β) + 2 * Real.pi := by ring
  simp [chimeraPolarVectorField, h1, h2, Real.sin_sub_two_pi, Real.sin_add_two_pi,
    Real.cos_add_two_pi, Real.cos_sub_two_pi]

/-! ### 3. Interior Chimera Equilibria -/

/-- An interior chimera equilibrium $(r, \phi_1, \phi_2) \in (0, 1) \times \mathbb{R}^2$ of the
3D polar system. -/
def IsChimeraEquilibrium (A β Λ ω₁ ω₂ : ℝ) (x : ℝ × ℝ × ℝ) : Prop :=
  IsChimeraState x.1 ∧ chimeraPolarVectorField A β Λ ω₁ ω₂ x = 0

/-- For any interior state $(r, \phi_1, \phi_2)$ with $0 < r < 1$ satisfying the radial amplitude
balance $(1-A)\sin(\phi_1 - \phi_2 + \beta) + (1+A)r\sin\beta + 2\Lambda\cos\phi_2 = 0$, there exist
unique detuning frequencies $(\omega_1, \omega_2)$ making $(r, \phi_1, \phi_2)$ an interior
chimera equilibrium. -/
theorem exists_chimeraEquilibrium_of_target {A β Λ r φ₁ φ₂ : ℝ} (hr : IsChimeraState r)
    (hrad : (1 - A) * Real.sin (φ₁ - φ₂ + β) + (1 + A) * r * Real.sin β + 2 * Λ * Real.cos φ₂ = 0) :
    ∃! p : ℝ × ℝ, IsChimeraEquilibrium A β Λ p.1 p.2 (r, φ₁, φ₂) := by
  let ω₁₀ : ℝ :=
    ((1 - A) / 2) * r * Real.cos (φ₂ - φ₁ + β) + ((1 + A) / 2) * Real.cos β + Λ * Real.sin φ₁
  let ω₂₀ : ℝ :=
    ((1 + r ^ 2) / (4 * r)) *
      ((1 - A) * Real.cos (φ₁ - φ₂ + β) + (1 + A) * r * Real.cos β + 2 * Λ * Real.sin φ₂)
  refine ⟨(ω₁₀, ω₂₀), ⟨hr, ?_⟩, ?_⟩
  · simp only [chimeraPolarVectorField, hrad, mul_zero, Prod.mk_eq_zero, true_and]
    constructor <;> dsimp [ω₁₀, ω₂₀] <;> ring
  · rintro ⟨ω₁, ω₂⟩ ⟨_, hvec⟩
    simp only [chimeraPolarVectorField, Prod.mk_eq_zero] at hvec
    obtain ⟨_, h2, h3⟩ := hvec
    ext
    · dsimp [ω₁₀]; linarith
    · dsimp [ω₂₀]; linarith

/-- Explicit non-vacuity witness: there exist parameters $(A, \beta, \Lambda, \omega_1, \omega_2)$
with $A = 1/2$, $\beta = \pi/6$, $\Lambda = 0$ admitting a concrete interior chimera equilibrium
at $r = 1/2 \in (0, 1)$, $\phi_1 = 0$, $\phi_2 = \pi/6 + \arcsin(3/4)$. -/
theorem exists_chimeraEquilibrium_concrete :
    ∃ (ω₁ ω₂ : ℝ) (x : ℝ × ℝ × ℝ),
      IsChimeraEquilibrium (1 / 2) (Real.pi / 6) 0 ω₁ ω₂ x := by
  let r : ℝ := 1 / 2
  let φ₁ : ℝ := 0
  let φ₂ : ℝ := Real.pi / 6 + Real.arcsin (3 / 4)
  have hr : IsChimeraState r := ⟨by norm_num [r], by norm_num [r]⟩
  have hrad :
      (1 - (1 / 2 : ℝ)) * Real.sin (φ₁ - φ₂ + Real.pi / 6) +
        (1 + (1 / 2 : ℝ)) * r * Real.sin (Real.pi / 6) + 2 * 0 * Real.cos φ₂ = 0 := by
    have hang : φ₁ - φ₂ + Real.pi / 6 = -Real.arcsin (3 / 4) := by
      dsimp [φ₁, φ₂]; ring
    rw [hang, Real.sin_neg, Real.sin_arcsin (by norm_num) (by norm_num), Real.sin_pi_div_six]
    dsimp [r]
    norm_num
  obtain ⟨⟨ω₁, ω₂⟩, heq, _⟩ := exists_chimeraEquilibrium_of_target hr hrad
  exact ⟨ω₁, ω₂, (r, φ₁, φ₂), heq⟩

/-! ### 4. Bifurcation & Shilnikov Saddle-Focus Divergence Criteria -/

/-- Explicit $3 \times 3$ Jacobian matrix $Df(r, \phi_1, \phi_2)$ of `chimeraPolarVectorField`
for $r \neq 0$. -/
noncomputable def chimeraJacobian (A β Λ r φ₁ φ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let S := (1 - A) * Real.sin (φ₁ - φ₂ + β) + (1 + A) * r * Real.sin β + 2 * Λ * Real.cos φ₂
  let C := (1 - A) * Real.cos (φ₁ - φ₂ + β) + (1 + A) * r * Real.cos β + 2 * Λ * Real.sin φ₂
  Matrix.of ![
    ![ (-r / 2) * S + ((1 - r ^ 2) / 4) * ((1 + A) * Real.sin β),
       ((1 - r ^ 2) / 4) * ((1 - A) * Real.cos (φ₁ - φ₂ + β)),
       ((1 - r ^ 2) / 4) * (-(1 - A) * Real.cos (φ₁ - φ₂ + β) - 2 * Λ * Real.sin φ₂) ],
    ![ -((1 - A) / 2) * Real.cos (φ₂ - φ₁ + β),
       -((1 - A) / 2) * r * Real.sin (φ₂ - φ₁ + β) - Λ * Real.cos φ₁,
       ((1 - A) / 2) * r * Real.sin (φ₂ - φ₁ + β) ],
    ![ -((r ^ 2 - 1) / (4 * r ^ 2)) * C - ((1 + r ^ 2) / (4 * r)) * ((1 + A) * Real.cos β),
       ((1 + r ^ 2) / (4 * r)) * ((1 - A) * Real.sin (φ₁ - φ₂ + β)),
       -((1 + r ^ 2) / (4 * r)) * ((1 - A) * Real.sin (φ₁ - φ₂ + β) + 2 * Λ * Real.cos φ₂) ]
  ]

/-- Phase-space divergence (trace of the $3 \times 3$ Jacobian matrix `chimeraJacobian`). -/
theorem chimeraJacobian_trace (A β Λ r φ₁ φ₂ : ℝ) :
    Matrix.trace (chimeraJacobian A β Λ r φ₁ φ₂) =
      ((-r / 2) * ((1 - A) * Real.sin (φ₁ - φ₂ + β) + (1 + A) * r * Real.sin β +
          2 * Λ * Real.cos φ₂) +
        ((1 - r ^ 2) / 4) * ((1 + A) * Real.sin β)) +
      (-((1 - A) / 2) * r * Real.sin (φ₂ - φ₁ + β) - Λ * Real.cos φ₁) +
      (-((1 + r ^ 2) / (4 * r)) *
        ((1 - A) * Real.sin (φ₁ - φ₂ + β) + 2 * Λ * Real.cos φ₂)) := by
  simp [chimeraJacobian, Matrix.trace, Fin.sum_univ_three]

/-- Fréchet derivative of `chimeraPolarVectorField` at `(r, φ₁, φ₂)` for `r ≠ 0`, certifying
every entry of `chimeraJacobian A β Λ r φ₁ φ₂`. -/
theorem chimeraPolarVectorField_hasFDerivAt (A β Λ ω₁ ω₂ r φ₁ φ₂ : ℝ) (hr : r ≠ 0) :
    let J := chimeraJacobian A β Λ r φ₁ φ₂
    let dr : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let dφ₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let dφ₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    HasFDerivAt (chimeraPolarVectorField A β Λ ω₁ ω₂)
      (((J 0 0 • dr + J 0 1 • dφ₁ + J 0 2 • dφ₂).prod
        ((J 1 0 • dr + J 1 1 • dφ₁ + J 1 2 • dφ₂).prod
         (J 2 0 • dr + J 2 1 • dφ₁ + J 2 2 • dφ₂))))
      (r, φ₁, φ₂) := by
  intro J dr dφ₁ dφ₂
  let x₀ : ℝ × ℝ × ℝ := (r, φ₁, φ₂)
  have hdr : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1) dr x₀ := hasFDerivAt_fst
  have hdφ₁ : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.1) dφ₁ x₀ :=
    hasFDerivAt_fst.comp x₀ hasFDerivAt_snd
  have hdφ₂ : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2) dφ₂ x₀ :=
    hasFDerivAt_snd.comp x₀ hasFDerivAt_snd
  have h_ang12 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.1 - x.2.2 + β) (dφ₁ - dφ₂) x₀ :=
    (hdφ₁.sub hdφ₂).add_const β
  have h_ang21 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.2.2 - x.2.1 + β) (dφ₂ - dφ₁) x₀ :=
    (hdφ₂.sub hdφ₁).add_const β
  have h_sin12 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ Real.sin (x.2.1 - x.2.2 + β))
      (Real.cos (φ₁ - φ₂ + β) • (dφ₁ - dφ₂)) x₀ :=
    h_ang12.sin
  have h_cos12 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ Real.cos (x.2.1 - x.2.2 + β))
      (-Real.sin (φ₁ - φ₂ + β) • (dφ₁ - dφ₂)) x₀ :=
    h_ang12.cos
  have h_cos21 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ Real.cos (x.2.2 - x.2.1 + β))
      (-Real.sin (φ₂ - φ₁ + β) • (dφ₂ - dφ₁)) x₀ :=
    h_ang21.cos
  have h_sin1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ Real.sin x.2.1)
      (Real.cos φ₁ • dφ₁) x₀ :=
    hdφ₁.sin
  have h_sin2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ Real.sin x.2.2)
      (Real.cos φ₂ • dφ₂) x₀ :=
    hdφ₂.sin
  have h_cos2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ Real.cos x.2.2)
      (-Real.sin φ₂ • dφ₂) x₀ :=
    hdφ₂.cos
  have hsq_r : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ x.1 ^ 2) ((2 * r) • dr) x₀ := by
    convert hdr.mul hdr using 1
    · ext x; simp [sq]
    · refine ContinuousLinearMap.ext fun v ↦ ?_; simp; ring
  -- Component 1: `F₁`
  have h_pref1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ (1 - x.1 ^ 2) / 4)
      ((-(2 * r) / 4) • dr) x₀ := by
    have hsub : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ 1 - x.1 ^ 2) (-((2 * r) • dr)) x₀ :=
      hsq_r.const_sub 1
    simp only [div_eq_mul_inv]
    convert hsub.mul_const ((4 : ℝ)⁻¹) using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp
    ring
  have h_S : HasFDerivAt
      (fun x : ℝ × ℝ × ℝ ↦ (1 - A) * Real.sin (x.2.1 - x.2.2 + β) +
        (1 + A) * x.1 * Real.sin β + 2 * Λ * Real.cos x.2.2)
      ((1 - A) • (Real.cos (φ₁ - φ₂ + β) • (dφ₁ - dφ₂)) +
        ((1 + A) * Real.sin β) • dr + (2 * Λ) • (-Real.sin φ₂ • dφ₂)) x₀ := by
    have ht1 := h_sin12.const_mul (1 - A)
    have ht2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ (1 + A) * x.1 * Real.sin β)
        (((1 + A) * Real.sin β) • dr) x₀ := by
      convert (hdr.const_mul (1 + A)).mul_const (Real.sin β) using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp
      ring
    have ht3 := h_cos2.const_mul (2 * Λ)
    exact (ht1.add ht2).add ht3
  have h_F1 : HasFDerivAt
      (fun x : ℝ × ℝ × ℝ ↦ ((1 - x.1 ^ 2) / 4) *
        ((1 - A) * Real.sin (x.2.1 - x.2.2 + β) +
          (1 + A) * x.1 * Real.sin β + 2 * Λ * Real.cos x.2.2))
      (J 0 0 • dr + J 0 1 • dφ₁ + J 0 2 • dφ₂) x₀ := by
    convert h_pref1.mul h_S using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [J, chimeraJacobian, dr, dφ₁, dφ₂]
    ring
  -- Component 2: `F₂`
  have h_F2 : HasFDerivAt
      (fun x : ℝ × ℝ × ℝ ↦ ω₁ - ((1 - A) / 2) * x.1 * Real.cos (x.2.2 - x.2.1 + β) -
        ((1 + A) / 2) * Real.cos β - Λ * Real.sin x.2.1)
      (J 1 0 • dr + J 1 1 • dφ₁ + J 1 2 • dφ₂) x₀ := by
    have hprod := (hdr.const_mul ((1 - A) / 2)).mul h_cos21
    have hsub1 := hprod.const_sub ω₁
    have hsub2 := hsub1.sub_const (((1 + A) / 2) * Real.cos β)
    have hsub3 := hsub2.sub (h_sin1.const_mul Λ)
    convert hsub3 using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [J, chimeraJacobian, dr, dφ₁, dφ₂]
    ring
  -- Component 3: `F₃`
  have h_pref3 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ (1 + x.1 ^ 2) / (4 * x.1))
      (((r ^ 2 - 1) / (4 * r ^ 2)) • dr) x₀ := by
    let g : ℝ → ℝ := fun u ↦ (1 + u ^ 2) / (4 * u)
    have h1d : HasDerivAt g
        (((2 * r) * (4 * r) - (1 + r ^ 2) * 4) / (4 * r) ^ 2) r := by
      have hnum : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * r) r := by
        simpa using ((hasDerivAt_pow 2 r).const_add 1)
      have hden : HasDerivAt (fun u : ℝ ↦ 4 * u) 4 r := by
        simpa using (hasDerivAt_id r).const_mul (4 : ℝ)
      exact hnum.div hden (mul_ne_zero (by norm_num) hr)
    have hcomp : HasFDerivAt (g ∘ fun x : ℝ × ℝ × ℝ ↦ x.1)
        ((((2 * r) * (4 * r) - (1 + r ^ 2) * 4) / (4 * r) ^ 2) • dr) x₀ :=
      h1d.comp_hasFDerivAt x₀ hdr
    have hderiv_eq :
        (((2 * r) * (4 * r) - (1 + r ^ 2) * 4) / (4 * r) ^ 2) • dr =
          ((r ^ 2 - 1) / (4 * r ^ 2)) • dr := by
      refine ContinuousLinearMap.ext fun v : ℝ × ℝ × ℝ ↦ ?_
      simp only [smul_apply, dr, ContinuousLinearMap.coe_fst', smul_eq_mul]
      field_simp [hr]
      ring
    rwa [hderiv_eq] at hcomp
  have h_C : HasFDerivAt
      (fun x : ℝ × ℝ × ℝ ↦ (1 - A) * Real.cos (x.2.1 - x.2.2 + β) +
        (1 + A) * x.1 * Real.cos β + 2 * Λ * Real.sin x.2.2)
      ((1 - A) • (-Real.sin (φ₁ - φ₂ + β) • (dφ₁ - dφ₂)) +
        ((1 + A) * Real.cos β) • dr + (2 * Λ) • (Real.cos φ₂ • dφ₂)) x₀ := by
    have ht1 := h_cos12.const_mul (1 - A)
    have ht2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ ↦ (1 + A) * x.1 * Real.cos β)
        (((1 + A) * Real.cos β) • dr) x₀ := by
      convert (hdr.const_mul (1 + A)).mul_const (Real.cos β) using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp
      ring
    have ht3 := h_sin2.const_mul (2 * Λ)
    exact (ht1.add ht2).add ht3
  have h_F3 : HasFDerivAt
      (fun x : ℝ × ℝ × ℝ ↦ ω₂ - ((1 + x.1 ^ 2) / (4 * x.1)) *
        ((1 - A) * Real.cos (x.2.1 - x.2.2 + β) +
          (1 + A) * x.1 * Real.cos β + 2 * Λ * Real.sin x.2.2))
      (J 2 0 • dr + J 2 1 • dφ₁ + J 2 2 • dφ₂) x₀ := by
    convert (h_pref3.mul h_C).const_sub ω₂ using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [J, chimeraJacobian, dr, dφ₁, dφ₂]
    ring
  exact h_F1.prodMk (h_F2.prodMk h_F3)

/-- A $3 \times 3$ real matrix $J$ has saddle-focus spectrum $(\lambda_1, \sigma \pm i\omega)$
with real saddle eigenvalue $\lambda_1 \in \mathbb{R}$, complex-conjugate focus eigenvalues
$\mu_{1,2} = \sigma \pm i\omega$ ($\omega \neq 0$), and opposite signs $\lambda_1 \sigma < 0$. -/
def IsSaddleFocusEigenvalues (J : Matrix (Fin 3) (Fin 3) ℝ) (lam₁ σ ω : ℝ) : Prop :=
  ω ≠ 0 ∧ lam₁ * σ < 0 ∧
    Matrix.charpoly J =
      (Polynomial.X - Polynomial.C lam₁) *
        ((Polynomial.X - Polynomial.C σ) ^ 2 + Polynomial.C (ω ^ 2))

private lemma trace_eq_sum_of_saddleFocus {J : Matrix (Fin 3) (Fin 3) ℝ} {lam₁ σ ω : ℝ}
    (hsf : IsSaddleFocusEigenvalues J lam₁ σ ω) :
    Matrix.trace J = lam₁ + 2 * σ := by
  have hcp := hsf.2.2
  have h_lhs : (Matrix.charpoly J).coeff 2 = -Matrix.trace J := by
    have htr := Matrix.trace_eq_neg_charpoly_coeff J
    simp only [Fintype.card_fin] at htr
    linarith
  have h_rhs :
      ((Polynomial.X - Polynomial.C lam₁) *
        ((Polynomial.X - Polynomial.C σ) ^ 2 + Polynomial.C (ω ^ 2))).coeff 2 =
      -(lam₁ + 2 * σ) := by
    have hexp :
        (Polynomial.X - Polynomial.C lam₁) *
          ((Polynomial.X - Polynomial.C σ) ^ 2 + Polynomial.C (ω ^ 2)) =
        Polynomial.X ^ 3 - Polynomial.C lam₁ * Polynomial.X ^ 2 -
          Polynomial.C (2 * σ) * Polynomial.X ^ 2 +
          Polynomial.C (2 * lam₁ * σ + σ ^ 2 + ω ^ 2) * Polynomial.X -
          Polynomial.C (lam₁ * (σ ^ 2 + ω ^ 2)) := by
      simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C_of_ne_zero (by norm_num : 2 ≠ 0)]
    norm_num
    ring
  have hcoeff2 := congrArg (fun p : ℝ[X] ↦ p.coeff 2) hcp
  rw [h_lhs, h_rhs] at hcoeff2
  linarith

/-- Neutral saddle-focus divergence criterion (`nr.tex` lines 71–73): for a saddle-focus
equilibrium with eigenvalues $\lambda_1 \in \mathbb{R}$ and $\mu_{1,2} = \sigma \pm i\omega$,
$\lambda_1 + \mathrm{Re}(\mu_1) + \mathrm{Re}(\mu_2) = 0$ holds if and only if
$\mathrm{tr}(J) = 0$. -/
theorem saddleFocus_neutral_divergence_iff_trace_zero {J : Matrix (Fin 3) (Fin 3) ℝ}
    {lam₁ σ ω : ℝ} (hsf : IsSaddleFocusEigenvalues J lam₁ σ ω) :
    lam₁ + σ + σ = 0 ↔ Matrix.trace J = 0 := by
  rw [trace_eq_sum_of_saddleFocus hsf]
  constructor <;> intro h <;> linarith

/-- Shilnikov saddle-focus chaotic repeller criterion (`nr.tex` line 73): for a saddle-focus
equilibrium with $\lambda_1 \sigma < 0$, the Shilnikov saddle-index inequality
$|\sigma| < |\lambda_1|$ (homoclinic bifurcation yielding a chaotic repeller) holds if and
only if $\lambda_1 \cdot (\mathrm{tr}(J) - \sigma) > 0$. -/
theorem shilnikov_repeller_iff_trace_sign {J : Matrix (Fin 3) (Fin 3) ℝ}
    {lam₁ σ ω : ℝ} (hsf : IsSaddleFocusEigenvalues J lam₁ σ ω) :
    |σ| < |lam₁| ↔ 0 < lam₁ * (Matrix.trace J - σ) := by
  rw [trace_eq_sum_of_saddleFocus hsf]
  have hopp := hsf.2.1
  rcases lt_trichotomy lam₁ 0 with hlam_neg | rfl | hlam_pos
  · -- `lam₁ < 0`, so `σ > 0`
    have hσ_pos : 0 < σ := by nlinarith
    rw [abs_of_pos hσ_pos, abs_of_neg hlam_neg]
    constructor
    · intro hlt
      have : lam₁ + σ < 0 := by linarith
      nlinarith
    · intro hprod
      have : lam₁ + σ < 0 := by nlinarith
      linarith
  · simp at hopp
  · -- `lam₁ > 0`, so `σ < 0`
    have hσ_neg : σ < 0 := by nlinarith
    rw [abs_of_neg hσ_neg, abs_of_pos hlam_pos]
    constructor
    · intro hlt
      have : 0 < lam₁ + σ := by linarith
      nlinarith
    · intro hprod
      have : 0 < lam₁ + σ := by nlinarith
      linarith

/-- Sum of principal $2 \times 2$ minors $\det_2(J)$ of a $3 \times 3$ matrix $J$ (the linear
coefficient of $\det(\lambda I - J)$). -/
def principalMinors2Sum (J : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (J 0 0 * J 1 1 - J 0 1 * J 1 0) +
  (J 0 0 * J 2 2 - J 0 2 * J 2 0) +
  (J 1 1 * J 2 2 - J 1 2 * J 2 1)

/-- Codimension-1 saddle-node linearization condition $\det(J) = 0$ (`nr.tex` lines 38–40). -/
def IsSaddleNodeMatrix (J : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Matrix.det J = 0

/-- Codimension-2 Bogdanov-Takens linearization condition $\det(J) = 0$ and $\det_2(J) = 0$
(double zero eigenvalue, `nr.tex` line 37). -/
def IsBogdanovTakensMatrix (J : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Matrix.det J = 0 ∧ principalMinors2Sum J = 0

/-- Codimension-2 Zero-Hopf linearization condition $\det(J) = 0$, $\mathrm{tr}(J) = 0$, and
$\det_2(J) > 0$ (one zero eigenvalue and a pure imaginary pair $\pm i\omega$, `nr.tex` line 39). -/
def IsZeroHopfMatrix (J : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Matrix.det J = 0 ∧ Matrix.trace J = 0 ∧ 0 < principalMinors2Sum J

/-- Counterexample verifying item 4 of `README.md#formalization-notes` (`nr.tex`, eq. `\label{kuf}`,
line 18): at
$r = 1$, $A = 0$, $\beta = 0$, $\Lambda = 0$, $\omega_2 = 0$, $\phi_1 = \pi/2$, $\phi_2 = 0$,
the exact polar angular velocity $(F_{\phi_2}) = -1/2$, whereas the misprinted $\sin$ formula gives
$-1 \neq -1/2$. -/
theorem chimeraPolar_dphi2_erratum_counterexample :
    (chimeraPolarVectorField 0 0 0 0 0 (1, Real.pi / 2, 0)).2.2 = -1 / 2 ∧
      (0 : ℝ) - ((1 + (1 : ℝ) ^ 2) / (4 * 1)) *
        ((1 - 0) * Real.sin (Real.pi / 2 - 0 + 0) +
          (1 + 0) * 1 * Real.cos 0 + 2 * 0 * Real.sin 0) = -1 ∧
      (chimeraPolarVectorField 0 0 0 0 0 (1, Real.pi / 2, 0)).2.2 ≠
        (0 : ℝ) - ((1 + (1 : ℝ) ^ 2) / (4 * 1)) *
          ((1 - 0) * Real.sin (Real.pi / 2 - 0 + 0) +
            (1 + 0) * 1 * Real.cos 0 + 2 * 0 * Real.sin 0) := by
  have h1 : (chimeraPolarVectorField 0 0 0 0 0 (1, Real.pi / 2, 0)).2.2 = -1 / 2 := by
    simp only [chimeraPolarVectorField, sub_zero, add_zero, Real.cos_pi_div_two, Real.cos_zero,
      Real.sin_zero]
    norm_num
  have h2 : (0 : ℝ) - ((1 + (1 : ℝ) ^ 2) / (4 * 1)) *
      ((1 - 0) * Real.sin (Real.pi / 2 - 0 + 0) +
        (1 + 0) * 1 * Real.cos 0 + 2 * 0 * Real.sin 0) = -1 := by
    simp only [sub_zero, add_zero, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

end Papers.arxiv_2309_12848
