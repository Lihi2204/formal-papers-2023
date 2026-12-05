module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravshan Ashurov and Oqila Mukhiddinova, "Inverse problem of determining the order of the
fractional derivative in the Rayleigh-Stokes equation", arXiv:2303.10669 (v1),
https://arxiv.org/abs/2303.10669. Original paper copyright (c) 2023 Ravshan Ashurov and Oqila
Mukhiddinova, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2303_10669.PropagatorODE
public import Papers.arxiv_2303_10669.SpectralOperator

import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Abstract Forward Fractional Rayleigh–Stokes Evolution, Spectral Expansion, and Observables

This module formalizes the abstract homogeneous forward fractional Rayleigh–Stokes Cauchy problem,
its basis-independent spectral propagator solution, full time regularity and uniqueness on
$[0, T]$ and $[0, \infty)$, the squared-norm observation functional $U(t_0, \alpha) = \|u(t_0)\|^2$,
the generalized spectral observable $\|\Phi(A) u(t_0)\|^2$, and concrete instantiations on model
elliptic and matrix operators from Sections 2, 6, and 7 of `arXiv:2303.10669v1`.

Let $H$ be a Hilbert space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ and let
$A : D(A) \subseteq H \to H$ satisfy `IsPositiveCompactInv LinearPMap`. For $\gamma > 0$,
$\alpha \in (0, 1)$, and arbitrary initial datum $\varphi \in H$, the forward evolution
$u(t) = B_\alpha(A, t)\varphi$ is constructed basis-independently via `spectralMap LinearPMap` and
shown to belong to $D(A)$ for all $t > 0$ with smoothing bound
$\|A u(t)\| \le C(\gamma, \alpha) \min(t^{-1}, t^{\alpha - 1}) \|\varphi\|$, to solve the guarded
abstract fractional Rayleigh–Stokes equation on $[0, \infty)$ and $[0, T]$, and to be the unique
solution on $[0, T]$.

## Main declarations

* `applyCurve`: guarded pointwise evaluation of `A : H →ₗ.[𝕜] H` along `u : ℝ → H`,
  with `applyCurve_def`, `applyCurve_of_mem`, and `applyCurve_of_notMem`.
* `IsForwardSolution` and `IsForwardSolutionIci`: guarded forward
  solution predicates on `[0, T]` and `[0, ∞)` for
  $u'(t) + A u(t) + \gamma\,\partial_t^\alpha (A u)(t) = 0$, $u(0) = \varphi$.
* `forwardSolution`: basis-independent forward propagator solution, with initial
  value `forwardSolution_zero`, eigenbasis expansion `repr_forwardSolution_apply`,
  `hasSum_forwardSolution`, and Parseval identity `norm_sq_forwardSolution`.
* `forwardSolution_mem_domain`, `norm_apply_forwardSolution_le`,
  `isForwardSolutionIci_forwardSolution`,
  `isForwardSolution_forwardSolution`, and
  `eq_forwardSolution_of_isForwardSolution`: smoothing into $D(A)$, global and
  finite-horizon forward existence and regularity, and forward uniqueness for arbitrary
  $\varphi \in H$.
* `solutionNormSq` and `observableNormSq`: squared-norm functional
  $\|u(t_0)\|^2$ and generalized spectral observable $\|\Phi(A) u(t_0)\|^2$, with Parseval series
  expansions and specializations at $\Phi \equiv 1$ (`observableNormSq_const_one`) and
  $\Phi = \mathrm{id}$ (`observableNormSq_id`).
* `isForwardSolution_harmonicDiagOp`,
  `isForwardSolution_harmonicOscillator1D`, and
  `isForwardSolution_matrixRayleighOp`: concrete forward-problem instantiations on
  $\ell^2(\mathbb{N}, \mathbb{R})$, $L^2(\mathbb{R}, \mathbb{C})$, and $\mathbb{R}^N$.

## Source correspondence

Formalizes the forward evolution and observable components of Sections 2, 6, and 7 of
`arXiv:2303.10669v1`:
* Section 2, abstract problem `\label{probAbstract}`, observation functional `\label{ad_con}`, and
  regularity conditions in `\label{def}` (items 2–3, lines 201–237):
  `applyCurve`, `IsForwardSolution`,
  `IsForwardSolutionIci`, `solutionNormSq`.
* Section 6, spectral solution representation, Parseval norm identity, and forward modal uniqueness
  (lines 640–647):
  `forwardSolution`, `hasSum_forwardSolution`,
  `norm_sq_forwardSolution`, `isForwardSolutionIci_forwardSolution`,
  `isForwardSolution_forwardSolution`,
  `eq_forwardSolution_of_isForwardSolution`,
  `solutionNormSq_eq_tsum`,
  `solutionNormSq_eq_norm_sq_of_isForwardSolution`.
* Section 7.1–7.2, concrete operator models (lines 699–704):
  `isForwardSolution_harmonicDiagOp`,
  `eq_forwardSolution_of_isForwardSolution_harmonicDiagOp`,
  `solutionNormSq_harmonicDiagOp`,
  `isForwardSolution_harmonicOscillator1D`,
  `eq_forwardSolution_of_isForwardSolution_harmonicOscillator1D`,
  `solutionNormSq_harmonicOscillator1D`,
  `isForwardSolution_matrixRayleighOp`,
  `eq_forwardSolution_of_isForwardSolution_matrixRayleighOp`,
  `solutionNormSq_matrixRayleighOp`.
* Section 7.3, generalized spectral observable `\label{ex}` and specializations $\Phi \equiv 1$ and
  $\Phi(\lambda) = \lambda$ (lines 706–725):
  `observableNormSq`, `forwardSolution_mem_spectralMap_domain`,
  `observableNormSq_eq_norm_sq`, `observableNormSq_eq_tsum`,
  `observableNormSq_const_one`, `observableNormSq_id`.

## Formalization Notes

* In Section 7.3 (lines 706–725, around `\label{ex}`), evaluating $\|\Phi(A) u(t_0)\|^2$ at
  $t_0 > 0$ using $u(t_0) \in D(A)$ relies on the domain inclusion $D(A) \subseteq D(\Phi(A))$
  rather than the reversed inclusion $D(\Phi(A)) \subseteq D(A)$ printed on line 711 (which fails
  for $\Phi \equiv 1$ whenever $A$ is unbounded; see
  `not_spectralMap_const_one_domain_le_domain_harmonicDiagOp` in
  `SpectralOperator.lean`). `forwardSolution_mem_spectralMap_domain`,
  `observableNormSq_eq_norm_sq`, and `observableNormSq_eq_tsum`
  use the inclusion `A.domain ≤ (spectralMap A hA Φ).domain`, which holds for both
  $\Phi \equiv 1$ and $\Phi = \mathrm{id}$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Topology

universe u

namespace Papers.arxiv_2303_10669

/-! ### 1. Guarded Operator-Curve Evaluation and Forward Solution Predicates -/

section ApplyCurve

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Guarded pointwise evaluation of a partial linear operator `A : H →ₗ.[𝕜] H` along a curve
`u : ℝ → H`, returning `A ⟨u t, h⟩` when `u t ∈ A.domain` and `0` otherwise. -/
noncomputable def applyCurve (A : H →ₗ.[𝕜] H) (u : ℝ → H) (t : ℝ) : H := by
  classical
  exact if h : u t ∈ A.domain then A ⟨u t, h⟩ else 0

theorem applyCurve_def (A : H →ₗ.[𝕜] H) (u : ℝ → H) (t : ℝ) :
    applyCurve A u t =
      (have := Classical.propDecidable (u t ∈ A.domain)
      if h : u t ∈ A.domain then A ⟨u t, h⟩ else 0) := rfl

@[simp, grind =]
theorem applyCurve_of_mem {A : H →ₗ.[𝕜] H} {u : ℝ → H} {t : ℝ} (h : u t ∈ A.domain) :
    applyCurve A u t = A ⟨u t, h⟩ := by
  rw [applyCurve_def]; simp only [h, ↓reduceDIte]

theorem applyCurve_of_notMem {A : H →ₗ.[𝕜] H} {u : ℝ → H} {t : ℝ} (h : u t ∉ A.domain) :
    applyCurve A u t = 0 := by
  rw [applyCurve_def]; simp only [h, ↓reduceDIte]

end ApplyCurve

section ForwardSolutionPredicates

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H]

/-- Guarded solution predicate on `[0, T]` for the abstract homogeneous fractional Rayleigh–Stokes
problem $u'(t) + A u(t) + \gamma\,\partial_t^\alpha (A u)(t) = 0$ on $(0, T)$ with
$u(t) \in D(A)$ on $(0, T]$ and initial condition $u(0) = \varphi$. -/
def IsForwardSolution (A : H →ₗ.[𝕜] H) (γ α T : ℝ) (φ : H) (u : ℝ → H) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ u 0 = φ ∧ (∀ t ∈ Ioc 0 T, u t ∈ A.domain) ∧
    DifferentiableOn ℝ u (Ioo 0 T) ∧ ContinuousOn (deriv u) (Ioo 0 T) ∧
    ContinuousOn (applyCurve A u) (Ioo 0 T) ∧
    (∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (applyCurve A u) t) ∧
    DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 (applyCurve A u)) (Ioo 0 T) ∧
    ContinuousOn (riemannLiouvilleDeriv α 0 (applyCurve A u)) (Ioo 0 T) ∧
    ∀ t ∈ Ioo 0 T,
      deriv u t + applyCurve A u t + γ • riemannLiouvilleDeriv α 0 (applyCurve A u) t = 0

theorem isForwardSolution_def (A : H →ₗ.[𝕜] H) (γ α T : ℝ) (φ : H) (u : ℝ → H) :
    IsForwardSolution A γ α T φ u =
      (ContinuousOn u (Icc 0 T) ∧ u 0 = φ ∧ (∀ t ∈ Ioc 0 T, u t ∈ A.domain) ∧
        DifferentiableOn ℝ u (Ioo 0 T) ∧ ContinuousOn (deriv u) (Ioo 0 T) ∧
        ContinuousOn (applyCurve A u) (Ioo 0 T) ∧
        (∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (applyCurve A u) t) ∧
        DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 (applyCurve A u)) (Ioo 0 T) ∧
        ContinuousOn (riemannLiouvilleDeriv α 0 (applyCurve A u)) (Ioo 0 T) ∧
        ∀ t ∈ Ioo 0 T,
          deriv u t + applyCurve A u t +
            γ • riemannLiouvilleDeriv α 0 (applyCurve A u) t = 0) := rfl

@[simp, grind =]
theorem isForwardSolution_iff {A : H →ₗ.[𝕜] H} {γ α T : ℝ} {φ : H} {u : ℝ → H} :
    IsForwardSolution A γ α T φ u ↔
      ContinuousOn u (Icc 0 T) ∧ u 0 = φ ∧ (∀ t ∈ Ioc 0 T, u t ∈ A.domain) ∧
        DifferentiableOn ℝ u (Ioo 0 T) ∧ ContinuousOn (deriv u) (Ioo 0 T) ∧
        ContinuousOn (applyCurve A u) (Ioo 0 T) ∧
        (∀ t ∈ Ioo 0 T, RiemannLiouvilleIntegrable (1 - α) 0 (applyCurve A u) t) ∧
        DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 (applyCurve A u)) (Ioo 0 T) ∧
        ContinuousOn (riemannLiouvilleDeriv α 0 (applyCurve A u)) (Ioo 0 T) ∧
        ∀ t ∈ Ioo 0 T,
          deriv u t + applyCurve A u t +
            γ • riemannLiouvilleDeriv α 0 (applyCurve A u) t = 0 := Iff.rfl

/-- Continuity on `[0, T]` of a forward Rayleigh–Stokes solution. -/
theorem IsForwardSolution.continuousOn {A : H →ₗ.[𝕜] H} {γ α T : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolution A γ α T φ u) : ContinuousOn u (Icc 0 T) := hu.1

/-- Initial value `u 0 = φ` of a forward Rayleigh–Stokes solution. -/
theorem IsForwardSolution.eval_zero {A : H →ₗ.[𝕜] H} {γ α T : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolution A γ α T φ u) : u 0 = φ := hu.2.1

/-- Domain membership `u t ∈ A.domain` on `(0, T]` for a forward Rayleigh–Stokes solution. -/
theorem IsForwardSolution.mem_domain {A : H →ₗ.[𝕜] H} {γ α T : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolution A γ α T φ u) {t : ℝ} (ht : t ∈ Ioc 0 T) : u t ∈ A.domain :=
  hu.2.2.1 t ht

/-- Differentiability of `u` on `(0, T)` for a forward Rayleigh–Stokes solution. -/
theorem IsForwardSolution.differentiableOn {A : H →ₗ.[𝕜] H} {γ α T : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolution A γ α T φ u) : DifferentiableOn ℝ u (Ioo 0 T) := hu.2.2.2.1

/-- Continuity of `deriv u` on `(0, T)` for a forward Rayleigh–Stokes solution. -/
theorem IsForwardSolution.continuousOn_deriv {A : H →ₗ.[𝕜] H} {γ α T : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolution A γ α T φ u) : ContinuousOn (deriv u) (Ioo 0 T) := hu.2.2.2.2.1

/-- Continuity of `applyCurve A u` on `(0, T)` for a forward Rayleigh–Stokes solution. -/
theorem IsForwardSolution.continuousOn_applyCurve {A : H →ₗ.[𝕜] H} {γ α T : ℝ} {φ : H}
    {u : ℝ → H} (hu : IsForwardSolution A γ α T φ u) :
    ContinuousOn (applyCurve A u) (Ioo 0 T) := hu.2.2.2.2.2.1

/-- Riemann–Liouville integrability of `applyCurve A u` of order `1 - α` on `(0, T)`. -/
theorem IsForwardSolution.riemannLiouvilleIntegrable {A : H →ₗ.[𝕜] H} {γ α T : ℝ} {φ : H}
    {u : ℝ → H} (hu : IsForwardSolution A γ α T φ u) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    RiemannLiouvilleIntegrable (1 - α) 0 (applyCurve A u) t := hu.2.2.2.2.2.2.1 t ht

/-- Differentiability of `riemannLiouvilleIntegral (1 - α) 0 (applyCurve A u)` on `(0, T)`. -/
theorem IsForwardSolution.differentiableOn_riemannLiouvilleIntegral {A : H →ₗ.[𝕜] H} {γ α T : ℝ}
    {φ : H} {u : ℝ → H} (hu : IsForwardSolution A γ α T φ u) :
    DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 (applyCurve A u)) (Ioo 0 T) :=
  hu.2.2.2.2.2.2.2.1

/-- Continuity of `riemannLiouvilleDeriv α 0 (applyCurve A u)` on `(0, T)`. -/
theorem IsForwardSolution.continuousOn_riemannLiouvilleDeriv {A : H →ₗ.[𝕜] H} {γ α T : ℝ}
    {φ : H} {u : ℝ → H} (hu : IsForwardSolution A γ α T φ u) :
    ContinuousOn (riemannLiouvilleDeriv α 0 (applyCurve A u)) (Ioo 0 T) :=
  hu.2.2.2.2.2.2.2.2.1

/-- Pointwise abstract fractional Rayleigh–Stokes evolution equation on `(0, T)`. -/
theorem IsForwardSolution.pde_on_Ioo {A : H →ₗ.[𝕜] H} {γ α T : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolution A γ α T φ u) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    deriv u t + applyCurve A u t + γ • riemannLiouvilleDeriv α 0 (applyCurve A u) t = 0 :=
  hu.2.2.2.2.2.2.2.2.2 t ht

/-- Guarded solution predicate on `[0, ∞)` for the abstract homogeneous fractional Rayleigh–Stokes
problem $u'(t) + A u(t) + \gamma\,\partial_t^\alpha (A u)(t) = 0$ on $(0, \infty)$ with
$u(t) \in D(A)$ on $(0, \infty)$ and initial condition $u(0) = \varphi$. -/
def IsForwardSolutionIci (A : H →ₗ.[𝕜] H) (γ α : ℝ) (φ : H) (u : ℝ → H) : Prop :=
  ContinuousOn u (Ici 0) ∧ u 0 = φ ∧ (∀ t ∈ Ioi 0, u t ∈ A.domain) ∧
    DifferentiableOn ℝ u (Ioi 0) ∧ ContinuousOn (deriv u) (Ioi 0) ∧
    ContinuousOn (applyCurve A u) (Ioi 0) ∧
    (∀ t ∈ Ioi 0, RiemannLiouvilleIntegrable (1 - α) 0 (applyCurve A u) t) ∧
    DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 (applyCurve A u)) (Ioi 0) ∧
    ContinuousOn (riemannLiouvilleDeriv α 0 (applyCurve A u)) (Ioi 0) ∧
    ∀ t ∈ Ioi 0,
      deriv u t + applyCurve A u t + γ • riemannLiouvilleDeriv α 0 (applyCurve A u) t = 0

theorem isForwardSolutionIci_def (A : H →ₗ.[𝕜] H) (γ α : ℝ) (φ : H) (u : ℝ → H) :
    IsForwardSolutionIci A γ α φ u =
      (ContinuousOn u (Ici 0) ∧ u 0 = φ ∧ (∀ t ∈ Ioi 0, u t ∈ A.domain) ∧
        DifferentiableOn ℝ u (Ioi 0) ∧ ContinuousOn (deriv u) (Ioi 0) ∧
        ContinuousOn (applyCurve A u) (Ioi 0) ∧
        (∀ t ∈ Ioi 0, RiemannLiouvilleIntegrable (1 - α) 0 (applyCurve A u) t) ∧
        DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 (applyCurve A u)) (Ioi 0) ∧
        ContinuousOn (riemannLiouvilleDeriv α 0 (applyCurve A u)) (Ioi 0) ∧
        ∀ t ∈ Ioi 0,
          deriv u t + applyCurve A u t +
            γ • riemannLiouvilleDeriv α 0 (applyCurve A u) t = 0) := rfl

@[simp, grind =]
theorem isForwardSolutionIci_iff {A : H →ₗ.[𝕜] H} {γ α : ℝ} {φ : H} {u : ℝ → H} :
    IsForwardSolutionIci A γ α φ u ↔
      ContinuousOn u (Ici 0) ∧ u 0 = φ ∧ (∀ t ∈ Ioi 0, u t ∈ A.domain) ∧
        DifferentiableOn ℝ u (Ioi 0) ∧ ContinuousOn (deriv u) (Ioi 0) ∧
        ContinuousOn (applyCurve A u) (Ioi 0) ∧
        (∀ t ∈ Ioi 0, RiemannLiouvilleIntegrable (1 - α) 0 (applyCurve A u) t) ∧
        DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 (applyCurve A u)) (Ioi 0) ∧
        ContinuousOn (riemannLiouvilleDeriv α 0 (applyCurve A u)) (Ioi 0) ∧
        ∀ t ∈ Ioi 0,
          deriv u t + applyCurve A u t +
            γ • riemannLiouvilleDeriv α 0 (applyCurve A u) t = 0 := Iff.rfl

/-- Continuity on `[0, ∞)` of a global forward Rayleigh–Stokes solution. -/
theorem IsForwardSolutionIci.continuousOn {A : H →ₗ.[𝕜] H} {γ α : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolutionIci A γ α φ u) : ContinuousOn u (Ici 0) := hu.1

/-- Initial value `u 0 = φ` of a global forward Rayleigh–Stokes solution. -/
theorem IsForwardSolutionIci.eval_zero {A : H →ₗ.[𝕜] H} {γ α : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolutionIci A γ α φ u) : u 0 = φ := hu.2.1

/-- Domain membership `u t ∈ A.domain` for `t > 0` of a global forward Rayleigh–Stokes solution. -/
theorem IsForwardSolutionIci.mem_domain {A : H →ₗ.[𝕜] H} {γ α : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolutionIci A γ α φ u) {t : ℝ} (ht : t ∈ Ioi 0) : u t ∈ A.domain :=
  hu.2.2.1 t ht

/-- Differentiability of `u` on `(0, ∞)` for a global forward Rayleigh–Stokes solution. -/
theorem IsForwardSolutionIci.differentiableOn {A : H →ₗ.[𝕜] H} {γ α : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolutionIci A γ α φ u) : DifferentiableOn ℝ u (Ioi 0) := hu.2.2.2.1

/-- Continuity of `deriv u` on `(0, ∞)` for a global forward Rayleigh–Stokes solution. -/
theorem IsForwardSolutionIci.continuousOn_deriv {A : H →ₗ.[𝕜] H} {γ α : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolutionIci A γ α φ u) : ContinuousOn (deriv u) (Ioi 0) := hu.2.2.2.2.1

/-- Continuity of `applyCurve A u` on `(0, ∞)` for a global forward Rayleigh–Stokes solution. -/
theorem IsForwardSolutionIci.continuousOn_applyCurve {A : H →ₗ.[𝕜] H} {γ α : ℝ} {φ : H}
    {u : ℝ → H} (hu : IsForwardSolutionIci A γ α φ u) :
    ContinuousOn (applyCurve A u) (Ioi 0) := hu.2.2.2.2.2.1

/-- Riemann–Liouville integrability of `applyCurve A u` of order `1 - α` on `(0, ∞)`. -/
theorem IsForwardSolutionIci.riemannLiouvilleIntegrable {A : H →ₗ.[𝕜] H} {γ α : ℝ} {φ : H}
    {u : ℝ → H} (hu : IsForwardSolutionIci A γ α φ u) {t : ℝ} (ht : t ∈ Ioi 0) :
    RiemannLiouvilleIntegrable (1 - α) 0 (applyCurve A u) t := hu.2.2.2.2.2.2.1 t ht

/-- Differentiability of `riemannLiouvilleIntegral (1 - α) 0 (applyCurve A u)` on `(0, ∞)`. -/
theorem IsForwardSolutionIci.differentiableOn_riemannLiouvilleIntegral {A : H →ₗ.[𝕜] H} {γ α : ℝ}
    {φ : H} {u : ℝ → H} (hu : IsForwardSolutionIci A γ α φ u) :
    DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 (applyCurve A u)) (Ioi 0) :=
  hu.2.2.2.2.2.2.2.1

/-- Continuity of `riemannLiouvilleDeriv α 0 (applyCurve A u)` on `(0, ∞)`. -/
theorem IsForwardSolutionIci.continuousOn_riemannLiouvilleDeriv {A : H →ₗ.[𝕜] H} {γ α : ℝ}
    {φ : H} {u : ℝ → H} (hu : IsForwardSolutionIci A γ α φ u) :
    ContinuousOn (riemannLiouvilleDeriv α 0 (applyCurve A u)) (Ioi 0) :=
  hu.2.2.2.2.2.2.2.2.1

/-- Pointwise abstract fractional Rayleigh–Stokes evolution equation on `(0, ∞)`. -/
theorem IsForwardSolutionIci.pde_on_Ioi {A : H →ₗ.[𝕜] H} {γ α : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolutionIci A γ α φ u) {t : ℝ} (ht : t ∈ Ioi 0) :
    deriv u t + applyCurve A u t + γ • riemannLiouvilleDeriv α 0 (applyCurve A u) t = 0 :=
  hu.2.2.2.2.2.2.2.2.2 t ht

/-- Restriction of a global forward solution on `[0, ∞)` to `[0, T]` for any `T : ℝ`. -/
theorem IsForwardSolutionIci.restrict {A : H →ₗ.[𝕜] H} {γ α : ℝ} {φ : H} {u : ℝ → H}
    (hu : IsForwardSolutionIci A γ α φ u) (T : ℝ) :
    IsForwardSolution A γ α T φ u := by
  rcases hu with ⟨hc, h0, hdom, hd, hdc, hac, hrlint, hrld, hrlc, hpde⟩
  exact ⟨hc.mono Icc_subset_Ici_self, h0, fun t ht ↦ hdom t ht.1,
    hd.mono Ioo_subset_Ioi_self, hdc.mono Ioo_subset_Ioi_self,
    hac.mono Ioo_subset_Ioi_self, fun t ht ↦ hrlint t ht.1,
    hrld.mono Ioo_subset_Ioi_self, hrlc.mono Ioo_subset_Ioi_self,
    fun t ht ↦ hpde t ht.1⟩

end ForwardSolutionPredicates

/-! ### 2. Basis-Independent Forward Propagator Solution and Spectral Expansion -/

section SpectralPropagator

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma propagator_le_one {γ α lam t : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht : 0 ≤ t) :
    propagator γ α lam t ≤ 1 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact (propagator_zero hγ hα hlam).le
  · exact (propagator_lt_one hγ hα hlam ht_pos).le

/-- Every initial vector `φ : H` belongs to the domain of the spectral propagator operator
`spectralMap A hA (fun lam ↦ if 0 ≤ t then propagator γ α lam t else 1)` for `0 < γ` and
`α ∈ Set.Ioo 0 1`. -/
theorem mem_spectralMap_propagator_domain {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) (t : ℝ) :
    φ ∈ (spectralMap A hA (fun lam ↦ if 0 ≤ t then propagator γ α lam t else 1)).domain := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  rw [mem_spectralMap_domain_iff hA hb]
  have hsum : Summable (fun i : κ ↦ ‖b.repr φ i‖ ^ 2) :=
    (b.summable_norm_sq_inner φ).congr fun i ↦ by rw [← b.repr_apply_apply]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hsum
  by_cases ht : 0 ≤ t
  · simp only [ht, ↓reduceIte, mul_pow]
    have hnn : 0 ≤ propagator γ α (lam i) t := (propagator_pos hγ hα (hb.pos i) ht).le
    have hle1 : propagator γ α (lam i) t ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ hnn (propagator_le_one hγ hα (hb.pos i) ht) 2
    exact mul_le_of_le_one_left (sq_nonneg _) hle1
  · simp only [ht, ↓reduceIte, one_mul]; exact le_rfl

/-- **Basis-independent forward propagator solution** of the abstract fractional Rayleigh–Stokes
problem, defined via `spectralMap A hA` with symbol `lam ↦ B_α(lam, t)` for `t ≥ 0` (and `1` for
`t < 0`). -/
noncomputable def forwardSolution (A : H →ₗ.[𝕜] H) (hA : IsPositiveCompactInv A)
    (γ α : ℝ) (φ : H) (t : ℝ) : H :=
  applyCurve (spectralMap A hA (fun lam ↦ if 0 ≤ t then propagator γ α lam t else 1))
    (fun _ ↦ φ) t

theorem forwardSolution_def (A : H →ₗ.[𝕜] H) (hA : IsPositiveCompactInv A)
    (γ α : ℝ) (φ : H) (t : ℝ) :
    forwardSolution A hA γ α φ t =
      applyCurve (spectralMap A hA (fun lam ↦ if 0 ≤ t then propagator γ α lam t else 1))
        (fun _ ↦ φ) t := rfl

/-- Evaluation of `forwardSolution` as direct application of `spectralMap A hA` for `0 < γ` and
`α ∈ Set.Ioo 0 1`. -/
theorem forwardSolution_eq_spectralMap {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) (t : ℝ) :
    forwardSolution A hA γ α φ t =
      (spectralMap A hA (fun lam ↦ if 0 ≤ t then propagator γ α lam t else 1))
        ⟨φ, mem_spectralMap_propagator_domain hA hγ hα φ t⟩ := by
  rw [forwardSolution_def, applyCurve_of_mem (mem_spectralMap_propagator_domain hA hγ hα φ t)]

/-- At `t = 0`, the forward propagator solution recovers the initial datum `φ` for `0 < γ` and
`α ∈ Set.Ioo 0 1`. -/
theorem forwardSolution_zero {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) :
    forwardSolution A hA γ α φ 0 = φ := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  apply b.repr.injective; ext i
  rw [forwardSolution_eq_spectralMap hA hγ hα φ 0,
    repr_spectralMap_apply hA hb _ i]
  simp only [le_rfl, ↓reduceIte, propagator_zero hγ hα (hb.pos i), RCLike.ofReal_one, one_mul]

/-- **Eigenbasis coordinate formula for `forwardSolution`**: in any eigenbasis `(b, lam)` of `A`,
for `0 < γ`, `α ∈ Set.Ioo 0 1`, and `0 ≤ t`,
`b.repr (forwardSolution A hA γ α φ t) i = (propagator γ α (lam i) t : 𝕜) * b.repr φ i`. -/
theorem repr_forwardSolution_apply {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    b.repr (forwardSolution A hA γ α φ t) i =
      (propagator γ α (lam i) t : 𝕜) * b.repr φ i := by
  rw [forwardSolution_eq_spectralMap hA hγ hα φ t,
    repr_spectralMap_apply hA hb _ i]
  simp only [ht, ↓reduceIte]

/-- **Spectral expansion of `forwardSolution`**: in any eigenbasis `(b, lam)` of `A`, for
`0 < γ`, `α ∈ Set.Ioo 0 1`, and `0 ≤ t`,
`forwardSolution A hA γ α φ t = ∑' i, (B_α(lam i, t) * b.repr φ i) • b i` as an unconditional
`HasSum`. -/
theorem hasSum_forwardSolution {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun i ↦ ((propagator γ α (lam i) t : 𝕜) * b.repr φ i) • b i)
      (forwardSolution A hA γ α φ t) := by
  simpa only [repr_forwardSolution_apply hA hb hγ hα φ ht] using
    b.hasSum_repr (forwardSolution A hA γ α φ t)

/-- **Parseval norm-square identity for `forwardSolution`**: in any eigenbasis `(b, lam)` of `A`,
for `0 < γ`, `α ∈ Set.Ioo 0 1`, and `0 ≤ t`,
`‖forwardSolution A hA γ α φ t‖ ^ 2 = ∑' i, propagator γ α (lam i) t ^ 2 * ‖b.repr φ i‖ ^ 2`. -/
theorem norm_sq_forwardSolution {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t : ℝ} (ht : 0 ≤ t) :
    ‖forwardSolution A hA γ α φ t‖ ^ 2 =
      ∑' i, propagator γ α (lam i) t ^ 2 * ‖b.repr φ i‖ ^ 2 := by
  rw [forwardSolution_eq_spectralMap hA hγ hα φ t,
    norm_sq_spectralMap_apply hA hb]
  refine tsum_congr fun i ↦ ?_
  simp only [ht, ↓reduceIte]

/-- **Instantaneous smoothing into `A.domain`**: for `0 < γ`, `α ∈ Set.Ioo 0 1`, any `φ : H`, and
any `t > 0`, `forwardSolution A hA γ α φ t ∈ A.domain`. -/
theorem forwardSolution_mem_domain {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t : ℝ} (ht : 0 < t) :
    forwardSolution A hA γ α φ t ∈ A.domain := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  rw [hA.mem_domain_iff_summable hb]
  set M : ℝ := propagatorDecayConst γ α * min t⁻¹ (t ^ (α - 1))
  have hsum : Summable (fun i : κ ↦ M ^ 2 * ‖b.repr φ i‖ ^ 2) :=
    ((b.summable_norm_sq_inner φ).congr fun i ↦ by rw [← b.repr_apply_apply]).mul_left (M ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hsum
  have hpos := propagator_pos hγ hα (hb.pos i) ht.le
  rw [repr_forwardSolution_apply hA hb hγ hα φ ht.le i, norm_mul, RCLike.norm_ofReal,
    abs_of_pos hpos, ← mul_assoc, mul_pow]
  have hlt : lam i * propagator γ α (lam i) t < M :=
    mul_propagator_lt_min hγ hα (hb.pos i) ht
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (hb.pos i).le hpos.le) hlt.le 2) (sq_nonneg _)

/-- **Operator-norm smoothing bound**: for `0 < γ`, `α ∈ Set.Ioo 0 1`, `φ : H`, and `t > 0`,
`‖A (forwardSolution A hA γ α φ t)‖ ≤ propagatorDecayConst γ α * min t⁻¹ (t ^ (α - 1)) * ‖φ‖`. -/
theorem norm_apply_forwardSolution_le {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t : ℝ} (ht : 0 < t) :
    ‖A ⟨forwardSolution A hA γ α φ t, forwardSolution_mem_domain hA hγ hα φ ht⟩‖ ≤
      propagatorDecayConst γ α * min t⁻¹ (t ^ (α - 1)) * ‖φ‖ := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  set M : ℝ := propagatorDecayConst γ α * min t⁻¹ (t ^ (α - 1))
  have hM_pos : 0 < M := mul_pos (propagatorDecayConst_pos hγ hα)
    (lt_min (inv_pos.mpr ht) (Real.rpow_pos_of_pos ht (α - 1)))
  set ut : A.domain := ⟨forwardSolution A hA γ α φ t, forwardSolution_mem_domain hA hγ hα φ ht⟩
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_pos.le (norm_nonneg φ))).mp ?_
  rw [mul_pow]
  refine hasSum_le (fun i ↦ ?_) (b.hasSum_norm_sq_inner (A ut))
    ((b.hasSum_norm_sq_inner φ).mul_left (M ^ 2))
  have hpos := propagator_pos hγ hα (hb.pos i) ht.le
  rw [← b.repr_apply_apply, ← b.repr_apply_apply, hA.repr_apply_eq hb ut i,
    repr_forwardSolution_apply hA hb hγ hα φ ht.le i, ← mul_assoc, ← RCLike.ofReal_mul,
    norm_mul, RCLike.norm_ofReal, abs_of_pos (mul_pos (hb.pos i) hpos), mul_pow]
  have hlt : lam i * propagator γ α (lam i) t < M :=
    mul_propagator_lt_min hγ hα (hb.pos i) ht
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (hb.pos i).le hpos.le) hlt.le 2) (sq_nonneg _)

end SpectralPropagator

/-! ### 3. Forward Existence, Regularity, and Uniqueness on `[0, ∞)` and `[0, T]` -/

private lemma continuousOn_of_repr_mul {𝕜 : Type*} {H : Type u} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {ι : Type*} (b : HilbertBasis ι 𝕜 H) (φ : H)
    {U : Set ℝ} {C : ℝ} {f : ℝ → H} {m : ι → ℝ → ℝ}
    (hrepr : ∀ t ∈ U, ∀ i, b.repr (f t) i = (m i t : 𝕜) * b.repr φ i)
    (hcont : ∀ i, ContinuousOn (m i) U)
    (hbnd : ∀ t ∈ U, ∀ i, |m i t| ≤ C) :
    ContinuousOn f U := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let g : ι → ℝ → ℝ := fun i t ↦ (m i t - m i t₀) ^ 2 * ‖b.repr φ i‖ ^ 2
  have hsum_φ : Summable (fun i : ι ↦ ‖b.repr φ i‖ ^ 2) :=
    (b.summable_norm_sq_inner φ).congr fun i ↦ by rw [← b.repr_apply_apply]
  have hsum_dom : Summable (fun i : ι ↦ (2 * C) ^ 2 * ‖b.repr φ i‖ ^ 2) :=
    hsum_φ.mul_left ((2 * C) ^ 2)
  have hg_cont : ∀ i, ContinuousOn (g i) U := fun i ↦
    (((hcont i).sub continuousOn_const).pow 2).mul continuousOn_const
  have hg_bnd : ∀ i t, t ∈ U → ‖g i t‖ ≤ (2 * C) ^ 2 * ‖b.repr φ i‖ ^ 2 := fun i t ht ↦ by
    have hsub : |m i t - m i t₀| ≤ 2 * C := by
      calc |m i t - m i t₀| ≤ |m i t| + |m i t₀| := abs_sub _ _
        _ ≤ C + C := add_le_add (hbnd t ht i) (hbnd t₀ ht₀ i)
        _ = 2 * C := by ring
    have hsq : (m i t - m i t₀) ^ 2 ≤ (2 * C) ^ 2 := by
      rw [← sq_abs (m i t - m i t₀)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
    dsimp only [g]
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have htsum_cont : ContinuousOn (fun t ↦ ∑' i, g i t) U :=
    continuousOn_tsum hg_cont hsum_dom hg_bnd
  have hsqrt_cont : ContinuousOn (fun t ↦ Real.sqrt (∑' i, g i t)) U :=
    Real.continuous_sqrt.comp_continuousOn htsum_cont
  have heq : Set.EqOn (fun t ↦ ‖f t - f t₀‖) (fun t ↦ Real.sqrt (∑' i, g i t)) U := fun t ht ↦ by
    have hnorm_sq : ‖f t - f t₀‖ ^ 2 = ∑' i, g i t := by
      rw [← b.tsum_norm_sq_inner (f t - f t₀)]
      refine tsum_congr fun i ↦ ?_
      rw [← b.repr_apply_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, hrepr t ht i,
        hrepr t₀ ht₀ i, ← sub_mul, ← RCLike.ofReal_sub, norm_mul, RCLike.norm_ofReal,
        mul_pow, sq_abs]
    dsimp only
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hc : ContinuousWithinAt (fun t ↦ ‖f t - f t₀‖) U t₀ :=
    (hsqrt_cont t₀ ht₀).congr_of_eventuallyEq (eventuallyEq_nhdsWithin_of_eqOn heq) (heq ht₀)
  simpa using hc.tendsto

private lemma real_smul_eq_coe_smul {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] (c : ℝ) (x : H) :
    c • x = (c : 𝕜) • x := by
  have hc : (c : 𝕜) = c • (1 : 𝕜) := by rw [RCLike.real_smul_eq_coe_mul, mul_one]
  rw [hc, smul_assoc, one_smul]

private lemma abs_dslope_propagator_le {γ α lam t₀ t : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht : t ∈ Set.Icc (t₀ / 2) (2 * t₀)) :
    |dslope (propagator γ α lam) t₀ t| ≤ 2 / t₀ := by
  have hhalf : 0 < t₀ / 2 := half_pos ht₀
  have ht₀_mem : t₀ ∈ Set.Icc (t₀ / 2) (2 * t₀) := ⟨(half_lt_self ht₀).le, by linarith⟩
  rcases eq_or_ne t t₀ with rfl | hne
  · rw [dslope_same]
    exact (abs_deriv_propagator_le_inv hγ hα hlam ht₀).trans (by
      rw [div_le_div_iff₀ ht₀ ht₀]; linarith)
  · rw [dslope_of_ne _ hne, slope_def_field, abs_div]
    have hmvt : ‖propagator γ α lam t - propagator γ α lam t₀‖ ≤
        (2 / t₀) * ‖t - t₀‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
        (s := Set.Icc (t₀ / 2) (2 * t₀))
        (fun s hs ↦ (hasDerivAt_propagator hγ hα hlam (hhalf.trans_le hs.1)).differentiableAt)
        (fun s hs ↦ ?_) (convex_Icc (t₀ / 2) (2 * t₀)) ht₀_mem ht
      rw [Real.norm_eq_abs]
      exact (abs_deriv_propagator_le_inv hγ hα hlam (hhalf.trans_le hs.1)).trans
        ((one_div_le_one_div_of_le hhalf hs.1).trans_eq (by field_simp [ht₀.ne']))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr hmvt

private lemma integrableOn_rpow_mul_sub_rpow {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-α) * s ^ (α - 1)) (Set.Ioo 0 t) := by
  have hhalf : 0 < t / 2 := half_pos ht
  have hunion : Set.Ioo 0 t = Set.Ioc 0 (t / 2) ∪ Set.Ioo (t / 2) t := by
    ext s; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hs ↦ (le_or_gt s (t / 2)).imp (fun h ↦ ⟨hs.1, h⟩) (fun h ↦ ⟨h, hs.2⟩),
      fun h ↦ h.elim (fun hs ↦ ⟨hs.1, hs.2.trans_lt (half_lt_self ht)⟩)
        (fun hs ↦ ⟨hhalf.trans hs.1, hs.2⟩)⟩
  have hmeas : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-α) * s ^ (α - 1)) (Set.Ioo 0 t) :=
    (((continuousOn_const (s := Set.Ioo 0 t)).sub continuousOn_id).rpow_const
      fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').mul
      ((continuousOn_id' (Set.Ioo 0 t)).rpow_const fun s hs ↦ Or.inl hs.1.ne')
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hdom : IntegrableOn (fun s : ℝ ↦ (t / 2) ^ (-α) * s ^ (α - 1)) (Set.Ioo 0 (t / 2)) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hhalf.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.1]))).const_mul _
    refine hdom.mono'
      ((hmeas.mono (Set.Ioo_subset_Ioo_right (half_lt_self ht).le)).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : t / 2 ≤ t - s := by linarith [hs.2]
    have h1 : (t - s) ^ (-α) ≤ (t / 2) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hhalf hts (neg_nonpos.mpr hα.1.le)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg hs.1.le _))]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs.1.le _)
  · have hdom : IntegrableOn (fun s : ℝ ↦ (t / 2) ^ (α - 1) * (t - s) ^ (-α))
        (Set.Ioo (t / 2) t) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (t - t / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2])
      have h1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-α)) volume (t / 2) t := by
        simpa [sub_self] using (h0.comp_sub_left t).symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (half_lt_self ht).le).mp h1).const_mul _
    refine hdom.mono' ((hmeas.mono (Set.Ioo_subset_Ioo_left hhalf.le)).aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h1 : s ^ (α - 1) ≤ (t / 2) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hhalf hs.1.le (by linarith [hα.2])
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      (Real.rpow_nonneg (hhalf.trans hs.1).le _)), mul_comm ((t / 2) ^ (α - 1))]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)

private lemma hasDerivAt_setIntegral_Ioo_of_continuousOn_Ioi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {v : ℝ → E}
    (hv_cont : ContinuousOn v (Set.Ioi 0))
    (hv_int : ∀ s > 0, IntegrableOn v (Set.Ioo 0 s))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ τ in Set.Ioo 0 s, v τ) (v t) t := by
  let a : ℝ := t / 2
  let b : ℝ := 2 * t
  have ha : 0 < a := half_pos ht
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have ht_Ioo : t ∈ Set.Ioo a b := ⟨half_lt_self ht, by dsimp [b]; linarith⟩
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  have hmem : ∀ s, clamp s ∈ Set.Icc a b := fun s ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  let vext : ℝ → E := fun s ↦ v (clamp s)
  have hvext_cont : Continuous vext :=
    (hv_cont.mono (fun _ (hs : _ ∈ Set.Icc a b) ↦ ha.trans_le hs.1)).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) hmem
  have hvext_eq : Set.EqOn vext v (Set.Icc a b) := fun s hs ↦ by
    simp [vext, clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hd_right : HasDerivAt (fun s ↦ ∫ τ in a..s, vext τ) (v t) t := by
    simpa only [hvext_eq (Set.Ioo_subset_Icc_self ht_Ioo)] using
      intervalIntegral.integral_hasDerivAt_right (hvext_cont.intervalIntegrable a t)
        hvext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hvext_cont.continuousAt
  let C : E := ∫ τ in (0 : ℝ)..a, v τ
  have hd_sum : HasDerivAt (fun s ↦ C + ∫ τ in a..s, vext τ) (v t) t :=
    hd_right.const_add C
  refine hd_sum.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
  have hs_pos : 0 < s := ha.trans hs.1
  have hv_0a : IntervalIntegrable v volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le).mpr (hv_int a ha)
  have hv_as : IntervalIntegrable v volume a s :=
    (hv_cont.mono (fun x hx ↦ by
      rw [Set.uIcc_of_le hs.1.le] at hx; exact ha.trans_le hx.1)).intervalIntegrable
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals hv_0a hv_as]
  congr 1
  rw [intervalIntegral.integral_of_le hs.1.le, intervalIntegral.integral_of_le hs.1.le]
  exact setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦
    (hvext_eq ⟨hτ.1.le, hτ.2.trans hs.2.le⟩).symm

section SpectralRegularityHelpers

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma mem_spectralMap_bounded_domain {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {Ψ : ℝ → ℝ} {C : ℝ} (hΨ : ∀ lam > 0, |Ψ lam| ≤ C) (φ : H) :
    φ ∈ (spectralMap A hA Ψ).domain := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  rw [mem_spectralMap_domain_iff hA hb]
  have hsum : Summable (fun i : κ ↦ C ^ 2 * ‖b.repr φ i‖ ^ 2) :=
    ((b.summable_norm_sq_inner φ).congr fun i ↦ by rw [← b.repr_apply_apply]).mul_left (C ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hsum
  rw [mul_pow, ← sq_abs (Ψ (lam i))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hΨ (lam i) (hb.pos i)) 2) (sq_nonneg _)

private lemma continuousOn_forwardSolution_Ici {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) :
    ContinuousOn (forwardSolution A hA γ α φ) (Set.Ici 0) := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  refine continuousOn_of_repr_mul b φ (C := 1)
    (fun t (ht : 0 ≤ t) i ↦ repr_forwardSolution_apply hA hb hγ hα φ ht i)
    (fun i ↦ continuousOn_propagator_Ici hγ hα (hb.pos i))
    (fun t (ht : 0 ≤ t) i ↦ ?_)
  rw [abs_of_pos (propagator_pos hγ hα (hb.pos i) ht)]
  exact propagator_le_one hγ hα (hb.pos i) ht

private lemma continuousOn_applyCurve_forwardSolution_Ioi {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) :
    ContinuousOn (applyCurve A (forwardSolution A hA γ α φ)) (Set.Ioi 0) := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  let u := forwardSolution A hA γ α φ
  let v := applyCurve A u
  intro t₀ (ht₀ : 0 < t₀)
  have hhalf : 0 < t₀ / 2 := half_pos ht₀
  have hcont_U : ContinuousOn v (Set.Ici (t₀ / 2)) := by
    refine continuousOn_of_repr_mul b φ (C := propagatorDecayConst γ α * (t₀ / 2)⁻¹)
      (m := fun i t ↦ lam i * propagator γ α (lam i) t)
      (fun t (ht : t₀ / 2 ≤ t) i ↦ ?_)
      (fun i ↦ continuousOn_const.mul
        ((continuousOn_propagator_Ici hγ hα (hb.pos i)).mono
          (Set.Ici_subset_Ici.mpr hhalf.le)))
      (fun t (ht : t₀ / 2 ≤ t) i ↦ ?_)
    · have ht_pos : 0 < t := hhalf.trans_le ht
      dsimp only [v, u]
      rw [applyCurve_of_mem (forwardSolution_mem_domain hA hγ hα φ ht_pos),
        hA.repr_apply_eq hb _ i, repr_forwardSolution_apply hA hb hγ hα φ ht_pos.le i,
        ← mul_assoc, RCLike.ofReal_mul]
    · have ht_pos : 0 < t := hhalf.trans_le ht
      rw [abs_of_pos (mul_pos (hb.pos i) (propagator_pos hγ hα (hb.pos i) ht_pos.le))]
      calc lam i * propagator γ α (lam i) t
          ≤ propagatorDecayConst γ α * min t⁻¹ (t ^ (α - 1)) :=
            (mul_propagator_lt_min hγ hα (hb.pos i) ht_pos).le
        _ ≤ propagatorDecayConst γ α * t⁻¹ :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (propagatorDecayConst_pos hγ hα).le
        _ ≤ propagatorDecayConst γ α * (t₀ / 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hhalf ht) (propagatorDecayConst_pos hγ hα).le
  exact (hcont_U.continuousAt (Ici_mem_nhds (half_lt_self ht₀))).continuousWithinAt

private noncomputable def forwardDerivCandidate (A : H →ₗ.[𝕜] H) (hA : IsPositiveCompactInv A)
    (γ α : ℝ) (φ : H) (t : ℝ) : H :=
  applyCurve (spectralMap A hA (fun lam ↦ if 0 < t then deriv (propagator γ α lam) t else 0))
    (fun _ ↦ φ) t

private lemma repr_forwardDerivCandidate {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t : ℝ} (ht : 0 < t) (i : ι) :
    b.repr (forwardDerivCandidate A hA γ α φ t) i =
      ((deriv (propagator γ α (lam i)) t : ℝ) : 𝕜) * b.repr φ i := by
  have hmem : φ ∈ (spectralMap A hA
      (fun μ ↦ if 0 < t then deriv (propagator γ α μ) t else 0)).domain :=
    mem_spectralMap_bounded_domain hA (C := 1 / t)
      (fun μ hμ ↦ by simp only [ht, ↓reduceIte]; exact abs_deriv_propagator_le_inv hγ hα hμ ht) φ
  rw [forwardDerivCandidate, applyCurve_of_mem hmem,
    repr_spectralMap_apply hA hb hmem i]
  simp only [ht, ↓reduceIte]

private lemma continuousOn_forwardDerivCandidate_Ioi {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) :
    ContinuousOn (forwardDerivCandidate A hA γ α φ) (Set.Ioi 0) := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  intro t₀ (ht₀ : 0 < t₀)
  have hhalf : 0 < t₀ / 2 := half_pos ht₀
  have hcont_U : ContinuousOn (forwardDerivCandidate A hA γ α φ) (Set.Ici (t₀ / 2)) := by
    refine continuousOn_of_repr_mul b φ (C := 1 / (t₀ / 2))
      (m := fun i t ↦ deriv (propagator γ α (lam i)) t)
      (fun t (ht : t₀ / 2 ≤ t) i ↦
        repr_forwardDerivCandidate hA hb hγ hα φ (hhalf.trans_le ht) i)
      (fun i ↦ (continuousOn_deriv_propagator_Ioi hγ hα (hb.pos i)).mono
        (fun _ hs ↦ hhalf.trans_le hs))
      (fun t (ht : t₀ / 2 ≤ t) i ↦ ?_)
    exact (abs_deriv_propagator_le_inv hγ hα (hb.pos i) (hhalf.trans_le ht)).trans
      (one_div_le_one_div_of_le hhalf ht)
  exact (hcont_U.continuousAt (Ici_mem_nhds (half_lt_self ht₀))).continuousWithinAt

private lemma norm_applyCurve_forwardSolution_le_rpow {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H)
    {s : ℝ} (hs : 0 < s) :
    ‖applyCurve A (forwardSolution A hA γ α φ) s‖ ≤
      (propagatorDecayConst γ α * ‖φ‖) * s ^ (α - 1) := by
  rw [applyCurve_of_mem (forwardSolution_mem_domain hA hγ hα φ hs)]
  calc ‖A ⟨forwardSolution A hA γ α φ s, forwardSolution_mem_domain hA hγ hα φ hs⟩‖
      ≤ propagatorDecayConst γ α * min s⁻¹ (s ^ (α - 1)) * ‖φ‖ :=
        norm_apply_forwardSolution_le hA hγ hα φ hs
    _ ≤ propagatorDecayConst γ α * s ^ (α - 1) * ‖φ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (propagatorDecayConst_pos hγ hα).le)
          (norm_nonneg φ)
    _ = (propagatorDecayConst γ α * ‖φ‖) * s ^ (α - 1) := by ring

private lemma integrableOn_applyCurve_forwardSolution {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (applyCurve A (forwardSolution A hA γ α φ)) (Set.Ioo 0 t) := by
  have hv_cont : ContinuousOn (applyCurve A (forwardSolution A hA γ α φ)) (Set.Ioo 0 t) :=
    (continuousOn_applyCurve_forwardSolution_Ioi hA hγ hα φ).mono Set.Ioo_subset_Ioi_self
  have hdom : IntegrableOn
      (fun s : ℝ ↦ (propagatorDecayConst γ α * ‖φ‖) * s ^ (α - 1)) (Set.Ioo 0 t) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.1]))).const_mul _
  refine hdom.mono' (hv_cont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact norm_applyCurve_forwardSolution_le_rpow hA hγ hα φ hs.1

end SpectralRegularityHelpers

private lemma riemannLiouvilleIntegrable_applyCurve_forwardSolution
    {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0
      (applyCurve A (forwardSolution A hA γ α φ)) t := by
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
  let v := applyCurve A (forwardSolution A hA γ α φ)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hcont_ker : ContinuousOn
      (fun s : ℝ ↦ ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • v s) (Set.Ioo 0 t) :=
    ((((continuousOn_const (s := Set.Ioo 0 t)).sub continuousOn_id).rpow_const
      fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne').div_const _).smul
      ((continuousOn_applyCurve_forwardSolution_Ioi hA hγ hα φ).mono Set.Ioo_subset_Ioi_self)
  have hdom : IntegrableOn
      (fun s : ℝ ↦ (propagatorDecayConst γ α * ‖φ‖ / Real.Gamma (1 - α)) *
        ((t - s) ^ (-α) * s ^ (α - 1))) (Set.Ioo 0 t) :=
    (integrableOn_rpow_mul_sub_rpow hα ht).const_mul _
  refine hdom.mono' (hcont_ker.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  rw [norm_smul, Real.norm_eq_abs, show 1 - α - 1 = -α by ring, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG]
  calc (t - s) ^ (-α) / Real.Gamma (1 - α) * ‖v s‖
      ≤ (t - s) ^ (-α) / Real.Gamma (1 - α) *
          ((propagatorDecayConst γ α * ‖φ‖) * s ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left
          (norm_applyCurve_forwardSolution_le_rpow hA hγ hα φ hs.1) (by positivity)
    _ = (propagatorDecayConst γ α * ‖φ‖ / Real.Gamma (1 - α)) *
          ((t - s) ^ (-α) * s ^ (α - 1)) := by ring

section ForwardExistenceUniqueness

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

private lemma hasDerivAt_forwardSolution {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (forwardSolution A hA γ α φ) (forwardDerivCandidate A hA γ α φ t₀) t₀ := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  let U : Set ℝ := Set.Icc (t₀ / 2) (2 * t₀)
  have hhalf : 0 < t₀ / 2 := half_pos ht₀
  have hU_nhds : U ∈ 𝓝 t₀ := Icc_mem_nhds (half_lt_self ht₀) (by linarith)
  have ht₀_U : t₀ ∈ U := ⟨(half_lt_self ht₀).le, by linarith⟩
  let F : ℝ → H := fun t ↦
    applyCurve
      (spectralMap A hA (fun μ ↦ if t ∈ U then dslope (propagator γ α μ) t₀ t else 0))
      (fun _ ↦ φ) t
  have hF_repr : ∀ t ∈ U, ∀ i,
      b.repr (F t) i = ((dslope (propagator γ α (lam i)) t₀ t : ℝ) : 𝕜) * b.repr φ i := by
    intro t ht i
    have hmem : φ ∈ (spectralMap A hA
        (fun μ ↦ if t ∈ U then dslope (propagator γ α μ) t₀ t else 0)).domain :=
      mem_spectralMap_bounded_domain hA (C := 2 / t₀)
        (fun μ hμ ↦ by simp only [ht, ↓reduceIte]; exact abs_dslope_propagator_le hγ hα hμ ht₀ ht)
        φ
    dsimp only [F]
    rw [applyCurve_of_mem hmem, repr_spectralMap_apply hA hb hmem i]
    simp only [ht, ↓reduceIte]
  have hF_cont : ContinuousOn F U := by
    refine continuousOn_of_repr_mul b φ (C := 2 / t₀) hF_repr (fun i ↦ ?_)
      (fun t ht i ↦ abs_dslope_propagator_le hγ hα (hb.pos i) ht₀ ht)
    rw [continuousOn_dslope hU_nhds]
    exact ⟨(continuousOn_propagator_Ici hγ hα (hb.pos i)).mono
      (fun s (hs : s ∈ Set.Icc (t₀ / 2) (2 * t₀)) ↦ (hhalf.trans_le hs.1).le),
      (hasDerivAt_propagator hγ hα (hb.pos i) ht₀).differentiableAt⟩
  have hFt₀ : F t₀ = forwardDerivCandidate A hA γ α φ t₀ := by
    apply b.repr.injective; ext i
    rw [hF_repr t₀ ht₀_U i, dslope_same, repr_forwardDerivCandidate hA hb hγ hα φ ht₀ i]
  have hF_eq_slope : F =ᶠ[𝓝[≠] t₀] slope (forwardSolution A hA γ α φ) t₀ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU_nhds, self_mem_nhdsWithin] with t ht hne
    have ht_pos : 0 < t := hhalf.trans_le ht.1
    apply b.repr.injective; ext i
    rw [hF_repr t ht i, dslope_of_ne _ hne, slope_def_field, slope_def_module,
      real_smul_eq_coe_smul (𝕜 := 𝕜), map_smul, map_sub, lp.coeFn_smul, lp.coeFn_sub,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      repr_forwardSolution_apply hA hb hγ hα φ ht_pos.le i,
      repr_forwardSolution_apply hA hb hγ hα φ ht₀.le i]
    push_cast
    ring
  rw [hasDerivAt_iff_tendsto_slope]
  have htend : Tendsto F (𝓝[≠] t₀) (𝓝 (F t₀)) :=
    (hF_cont.continuousAt hU_nhds).tendsto.mono_left nhdsWithin_le_nhds
  rw [hFt₀] at htend
  exact htend.congr' hF_eq_slope

private lemma riemannLiouvilleIntegral_applyCurve_forwardSolution_eq {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (applyCurve A (forwardSolution A hA γ α φ)) t =
      γ⁻¹ • (φ - forwardSolution A hA γ α φ t -
        ∫ τ in Set.Ioo 0 t, applyCurve A (forwardSolution A hA γ α φ) τ) := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  let u := forwardSolution A hA γ α φ
  let v := applyCurve A u
  have hv_int : IntegrableOn v (Set.Ioo 0 t) :=
    integrableOn_applyCurve_forwardSolution hA hγ hα φ ht
  have hv_rl_int : MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 v t :=
    riemannLiouvilleIntegrable_applyCurve_forwardSolution hA hγ hα φ ht
  suffices hγ_eq : γ • MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 v t =
      φ - u t - ∫ τ in Set.Ioo 0 t, v τ by
    rw [← hγ_eq, inv_smul_smul₀ hγ.ne']
  apply b.repr.injective; ext i
  let L : H →L[ℝ] 𝕜 := (innerSL 𝕜 (b i)).restrictScalars ℝ
  have hL_apply : ∀ x : H, L x = ⟪b i, x⟫_𝕜 := fun _ ↦ rfl
  have hLv_eq : Set.EqOn (L ∘ v)
      (fun τ ↦ (lam i * propagator γ α (lam i) τ) • ⟪b i, φ⟫_𝕜) (Set.Ioo 0 t) := by
    intro τ hτ
    change ⟪b i, applyCurve A (forwardSolution A hA γ α φ) τ⟫_𝕜 =
      (lam i * propagator γ α (lam i) τ) • ⟪b i, φ⟫_𝕜
    rw [← b.repr_apply_apply, applyCurve_of_mem (forwardSolution_mem_domain hA hγ hα φ hτ.1),
      hA.repr_apply_eq hb _ i, repr_forwardSolution_apply hA hb hγ hα φ hτ.1.le i,
      b.repr_apply_apply, ← mul_assoc, ← RCLike.ofReal_mul, ← RCLike.real_smul_eq_coe_mul]
  have hlhs : b.repr (γ • MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 v t) i =
      (lam i * γ *
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (propagator γ α (lam i)) t) •
        ⟪b i, φ⟫_𝕜 := by
    rw [b.repr_apply_apply, ← hL_apply, L.map_smul,
      continuousLinearMap_riemannLiouvilleIntegral L hv_rl_int,
      MeasureTheory.riemannLiouvilleIntegral_congr hLv_eq,
      MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def]
    have hpull : (∫ τ in Set.Ioo 0 t,
          ((t - τ) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
            (lam i * propagator γ α (lam i) τ) • ⟪b i, φ⟫_𝕜) =
        (lam i * ∫ τ in Set.Ioo 0 t,
          ((t - τ) ^ (1 - α - 1) / Real.Gamma (1 - α)) • propagator γ α (lam i) τ) •
          ⟪b i, φ⟫_𝕜 := by
      have hcongr : Set.EqOn
          (fun τ ↦ ((t - τ) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
            (lam i * propagator γ α (lam i) τ) • ⟪b i, φ⟫_𝕜)
          (fun τ ↦ (lam i * (((t - τ) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
            propagator γ α (lam i) τ)) • ⟪b i, φ⟫_𝕜) (Set.Ioo 0 t) := fun τ _ ↦ by
        dsimp only; rw [smul_smul, smul_eq_mul]; congr 1; ring
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_smul_const, integral_const_mul]
    rw [hpull, smul_smul]; congr 1; ring
  have hrhs : b.repr (φ - u t - ∫ τ in Set.Ioo 0 t, v τ) i =
      (1 - propagator γ α (lam i) t -
        lam i * ∫ τ in Set.Ioo 0 t, propagator γ α (lam i) τ) • ⟪b i, φ⟫_𝕜 := by
    have hint_comm : L (∫ τ in Set.Ioo 0 t, v τ) = ∫ τ in Set.Ioo 0 t, (L ∘ v) τ :=
      (L.integral_comp_comm hv_int).symm
    rw [b.repr_apply_apply, ← hL_apply, map_sub, map_sub, hint_comm,
      setIntegral_congr_fun measurableSet_Ioo hLv_eq, integral_smul_const, integral_const_mul,
      hL_apply, hL_apply]
    dsimp only [u]
    rw [← b.repr_apply_apply (v := forwardSolution A hA γ α φ t),
      repr_forwardSolution_apply hA hb hγ hα φ ht.le i, b.repr_apply_apply,
      ← RCLike.real_smul_eq_coe_mul, sub_smul, sub_smul, one_smul]
  rw [hlhs, hrhs]
  congr 1
  linarith [volterra_propagator hγ hα (hb.pos i) ht.le]

/-- **Global forward existence and regularity on `[0, ∞)`**: for `0 < γ`, `α ∈ Set.Ioo 0 1`, and
any initial datum `φ : H`, `forwardSolution A hA γ α φ` solves `IsForwardSolutionIci A γ α φ`. -/
theorem isForwardSolutionIci_forwardSolution {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) :
    IsForwardSolutionIci A γ α φ (forwardSolution A hA γ α φ) := by
  set u := forwardSolution A hA γ α φ
  set v := applyCurve A u
  have hu_cont := continuousOn_forwardSolution_Ici hA hγ hα φ
  have hu0 := forwardSolution_zero hA hγ hα φ
  have hdom : ∀ t ∈ Set.Ioi 0, u t ∈ A.domain :=
    fun _ ht ↦ forwardSolution_mem_domain hA hγ hα φ ht
  have hu_hasDeriv : ∀ t ∈ Set.Ioi 0, HasDerivAt u (forwardDerivCandidate A hA γ α φ t) t :=
    fun _ ht ↦ hasDerivAt_forwardSolution hA hγ hα φ ht
  have hu_diff : DifferentiableOn ℝ u (Set.Ioi 0) :=
    fun t ht ↦ (hu_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : Set.EqOn (deriv u) (forwardDerivCandidate A hA γ α φ) (Set.Ioi 0) :=
    fun t ht ↦ (hu_hasDeriv t ht).deriv
  have hu_deriv_cont : ContinuousOn (deriv u) (Set.Ioi 0) :=
    (continuousOn_forwardDerivCandidate_Ioi hA hγ hα φ).congr hderiv_eq
  have hv_cont := continuousOn_applyCurve_forwardSolution_Ioi hA hγ hα φ
  have hv_rl_int : ∀ t ∈ Set.Ioi 0,
      MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 v t :=
    fun _ ht ↦ riemannLiouvilleIntegrable_applyCurve_forwardSolution hA hγ hα φ ht
  have hrl_hasDeriv : ∀ t ∈ Set.Ioi 0,
      HasDerivAt (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 v)
        (γ⁻¹ • (-(deriv u t + v t))) t := by
    intro t (ht : 0 < t)
    have hdu : HasDerivAt u (deriv u t) t := by
      rw [hderiv_eq ht]; exact hu_hasDeriv t ht
    have hdint := hasDerivAt_setIntegral_Ioo_of_continuousOn_Ioi hv_cont
      (fun _ hs ↦ integrableOn_applyCurve_forwardSolution hA hγ hα φ hs) ht
    have hdrhs : HasDerivAt (fun s ↦ γ⁻¹ • (φ - u s - ∫ τ in Set.Ioo 0 s, v τ))
        (γ⁻¹ • (-(deriv u t + v t))) t := by
      refine ((((hasDerivAt_const t φ).sub hdu).sub hdint).const_smul γ⁻¹).congr_deriv ?_
      rw [zero_sub, sub_eq_add_neg, ← neg_add]
    refine hdrhs.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact riemannLiouvilleIntegral_applyCurve_forwardSolution_eq hA hγ hα φ hs
  have hrld_eq : Set.EqOn (MeasureTheory.riemannLiouvilleDeriv α 0 v)
      (fun t ↦ γ⁻¹ • (-(deriv u t + v t))) (Set.Ioi 0) := fun t ht ↦ by
    rw [MeasureTheory.riemannLiouvilleDeriv_def]
    exact (hrl_hasDeriv t ht).deriv
  refine ⟨hu_cont, hu0, hdom, hu_diff, hu_deriv_cont, hv_cont, hv_rl_int,
    fun t ht ↦ (hrl_hasDeriv t ht).differentiableAt.differentiableWithinAt,
    ((hu_deriv_cont.add hv_cont).neg.const_smul γ⁻¹).congr hrld_eq, fun t ht ↦ ?_⟩
  rw [hrld_eq ht, smul_inv_smul₀ hγ.ne', add_neg_cancel]

/-- **Finite-horizon forward existence and regularity on `[0, T]`**: for `0 < γ`,
`α ∈ Set.Ioo 0 1`, any `φ : H`, and any `T : ℝ`, `forwardSolution A hA γ α φ` solves
`IsForwardSolution A γ α T φ`. -/
theorem isForwardSolution_forwardSolution {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) (T : ℝ) :
    IsForwardSolution A γ α T φ (forwardSolution A hA γ α φ) :=
  (isForwardSolutionIci_forwardSolution hA hγ hα φ).restrict T

/-- **Forward uniqueness on `[0, T]`**: for `0 < γ` and `α ∈ Set.Ioo 0 1`, every solution `u` of
`IsForwardSolution A γ α T φ u` coincides on `[0, T]` with `forwardSolution A hA γ α φ`. -/
theorem eq_forwardSolution_of_isForwardSolution {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α T : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) {φ : H} {u : ℝ → H}
    (hu : IsForwardSolution A γ α T φ u) :
    ∀ t ∈ Set.Icc 0 T, u t = forwardSolution A hA γ α φ t := by
  obtain ⟨κ, b, lam, hb⟩ := hA.exists_isEigenbasisOf
  intro t ht
  apply b.repr.injective; ext i
  rw [b.repr_apply_apply, repr_forwardSolution_apply hA hb hγ hα φ ht.1 i, b.repr_apply_apply]
  refine inner_eq_mul_of_isScalarCauchySolution_one hα.2 (hb.pos i)
    (isScalarCauchySolution_propagator hγ hα (hb.pos i) T)
    hu.continuousOn hu.eval_zero hu.differentiableOn hu.continuousOn_deriv
    (fun s hs ↦ hu.riemannLiouvilleIntegrable hs)
    hu.differentiableOn_riemannLiouvilleIntegral
    hu.continuousOn_riemannLiouvilleDeriv
    (fun s hs ↦ hu.pde_on_Ioo hs)
    (fun s hs ↦ ?_) t ht
  have hs_dom : u s ∈ A.domain := hu.mem_domain ⟨hs.1, hs.2.le⟩
  rw [applyCurve_of_mem hs_dom, ← b.repr_apply_apply, hA.repr_apply_eq hb ⟨u s, hs_dom⟩ i,
    b.repr_apply_apply]

/-- **Global forward uniqueness on `[0, ∞)`**: for `0 < γ` and `α ∈ Set.Ioo 0 1`, every solution
`u` of `IsForwardSolutionIci A γ α φ u` coincides on `[0, ∞)` with `forwardSolution A hA γ α φ`. -/
theorem eq_forwardSolution_of_isForwardSolutionIci {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) {φ : H} {u : ℝ → H}
    (hu : IsForwardSolutionIci A γ α φ u) :
    ∀ t ∈ Set.Ici 0, u t = forwardSolution A hA γ α φ t :=
  fun t ht ↦ eq_forwardSolution_of_isForwardSolution hA hγ hα (hu.restrict t) t ⟨ht, le_rfl⟩

end ForwardExistenceUniqueness

/-! ### 4. Squared-Norm Function `solutionNormSq` and Generalized Spectral Observable -/

section Observables

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Squared-norm observation function `U(t₀, α) = ‖u(t₀)‖²` evaluated along the forward
Rayleigh–Stokes propagator solution. -/
noncomputable def solutionNormSq (A : H →ₗ.[𝕜] H) (hA : IsPositiveCompactInv A)
    (γ α : ℝ) (φ : H) (t₀ : ℝ) : ℝ :=
  ‖forwardSolution A hA γ α φ t₀‖ ^ 2

theorem solutionNormSq_def (A : H →ₗ.[𝕜] H) (hA : IsPositiveCompactInv A)
    (γ α : ℝ) (φ : H) (t₀ : ℝ) :
    solutionNormSq A hA γ α φ t₀ = ‖forwardSolution A hA γ α φ t₀‖ ^ 2 := rfl

/-- **Parseval expansion of `solutionNormSq`**: in any eigenbasis `(b, lam)` of `A`, for `0 < γ`,
`α ∈ Set.Ioo 0 1`, and `0 ≤ t₀`,
`solutionNormSq A hA γ α φ t₀ = ∑' i, propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2`. -/
theorem solutionNormSq_eq_tsum {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    solutionNormSq A hA γ α φ t₀ =
      ∑' i, propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2 :=
  norm_sq_forwardSolution hA hb hγ hα φ ht₀

/-- Generalized spectral observable `‖Φ(A) u(t₀)‖²` evaluated along `forwardSolution` via guarded
operator-curve evaluation `applyCurve (spectralMap A hA Φ)`. -/
noncomputable def observableNormSq (A : H →ₗ.[𝕜] H) (hA : IsPositiveCompactInv A)
    (Φ : ℝ → ℝ) (γ α : ℝ) (φ : H) (t₀ : ℝ) : ℝ :=
  ‖applyCurve (spectralMap A hA Φ) (forwardSolution A hA γ α φ) t₀‖ ^ 2

theorem observableNormSq_def (A : H →ₗ.[𝕜] H) (hA : IsPositiveCompactInv A)
    (Φ : ℝ → ℝ) (γ α : ℝ) (φ : H) (t₀ : ℝ) :
    observableNormSq A hA Φ γ α φ t₀ =
      ‖applyCurve (spectralMap A hA Φ) (forwardSolution A hA γ α φ) t₀‖ ^ 2 := rfl

/-- Whenever `A.domain ≤ (spectralMap A hA Φ).domain`, `0 < γ`, `α ∈ Set.Ioo 0 1`, and `0 < t₀`,
`forwardSolution A hA γ α φ t₀` belongs to `(spectralMap A hA Φ).domain`. -/
theorem forwardSolution_mem_spectralMap_domain {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {Φ : ℝ → ℝ} (hdom : A.domain ≤ (spectralMap A hA Φ).domain)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    forwardSolution A hA γ α φ t₀ ∈ (spectralMap A hA Φ).domain :=
  hdom (forwardSolution_mem_domain hA hγ hα φ ht₀)

/-- Whenever `A.domain ≤ (spectralMap A hA Φ).domain`, `0 < γ`, `α ∈ Set.Ioo 0 1`, and `0 < t₀`,
`observableNormSq A hA Φ γ α φ t₀` equals `‖Φ(A) (u t₀)‖²`. -/
theorem observableNormSq_eq_norm_sq {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {Φ : ℝ → ℝ} (hdom : A.domain ≤ (spectralMap A hA Φ).domain)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    observableNormSq A hA Φ γ α φ t₀ =
      ‖(spectralMap A hA Φ)
        ⟨forwardSolution A hA γ α φ t₀,
          forwardSolution_mem_spectralMap_domain hA hdom hγ hα φ ht₀⟩‖ ^ 2 := by
  rw [observableNormSq_def,
    applyCurve_of_mem (forwardSolution_mem_spectralMap_domain hA hdom hγ hα φ ht₀)]

/-- **Parseval expansion of `observableNormSq`**: whenever
`A.domain ≤ (spectralMap A hA Φ).domain`, `0 < γ`, `α ∈ Set.Ioo 0 1`, and `0 < t₀`, in any
eigenbasis `(b, lam)` of `A`, `observableNormSq A hA Φ γ α φ t₀` equals
`∑' i, Φ (lam i) ^ 2 * propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2`. -/
theorem observableNormSq_eq_tsum {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {ι : Type*} {b : HilbertBasis ι 𝕜 H} {lam : ι → ℝ} (hb : IsEigenbasisOf A b lam)
    {Φ : ℝ → ℝ} (hdom : A.domain ≤ (spectralMap A hA Φ).domain)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    observableNormSq A hA Φ γ α φ t₀ =
      ∑' i, Φ (lam i) ^ 2 * propagator γ α (lam i) t₀ ^ 2 * ‖b.repr φ i‖ ^ 2 := by
  rw [observableNormSq_eq_norm_sq hA hdom hγ hα φ ht₀, norm_sq_spectralMap_apply hA hb]
  refine tsum_congr fun i ↦ ?_
  rw [repr_forwardSolution_apply hA hb hγ hα φ ht₀.le i, norm_mul, RCLike.norm_ofReal,
    mul_pow, sq_abs, ← mul_assoc]

/-- For the constant symbol `Φ ≡ 1`, `observableNormSq` coincides with `solutionNormSq`. -/
@[simp, grind =]
theorem observableNormSq_const_one {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    (γ α : ℝ) (φ : H) (t₀ : ℝ) :
    observableNormSq A hA (fun _ ↦ 1) γ α φ t₀ = solutionNormSq A hA γ α φ t₀ := by
  rw [observableNormSq_def, solutionNormSq_def,
    applyCurve_of_mem (mem_spectralMap_const_one_domain hA _),
    spectralMap_const_one_apply]

/-- For the identity symbol `Φ = id` (`Φ(λ) = λ`), `0 < γ`, `α ∈ Set.Ioo 0 1`, and `0 < t₀`,
`observableNormSq A hA id γ α φ t₀ = ‖A (u t₀)‖²`. -/
theorem observableNormSq_id {A : H →ₗ.[𝕜] H} (hA : IsPositiveCompactInv A)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) (φ : H) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    observableNormSq A hA id γ α φ t₀ =
      ‖A ⟨forwardSolution A hA γ α φ t₀, forwardSolution_mem_domain hA hγ hα φ ht₀⟩‖ ^ 2 := by
  rw [observableNormSq_def, spectralMap_id hA,
    applyCurve_of_mem (forwardSolution_mem_domain hA hγ hα φ ht₀)]

end Observables

section ObservableUniqueness

variable {𝕜 : Type*} {H : Type u} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] [CompleteSpace H]

/-- For any solution `u` of `IsForwardSolution A γ α T φ u` (`0 < γ`, `α ∈ Set.Ioo 0 1`) and any
`t₀ ∈ Set.Icc 0 T`, `‖u t₀‖ ^ 2 = solutionNormSq A hA γ α φ t₀`. -/
theorem solutionNormSq_eq_norm_sq_of_isForwardSolution {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {γ α T : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    {φ : H} {u : ℝ → H} (hu : IsForwardSolution A γ α T φ u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    ‖u t₀‖ ^ 2 = solutionNormSq A hA γ α φ t₀ := by
  rw [eq_forwardSolution_of_isForwardSolution hA hγ hα hu t₀ ht₀, solutionNormSq_def]

/-- For any solution `u` of `IsForwardSolution A γ α T φ u` (`0 < γ`, `α ∈ Set.Ioo 0 1`), symbol
`Φ : ℝ → ℝ` with `A.domain ≤ (spectralMap A hA Φ).domain`, and `t₀ ∈ Set.Ioc 0 T`,
`‖Φ(A) (u t₀)‖ ^ 2 = observableNormSq A hA Φ γ α φ t₀`. -/
theorem observableNormSq_eq_norm_sq_of_isForwardSolution {A : H →ₗ.[𝕜] H}
    (hA : IsPositiveCompactInv A) {Φ : ℝ → ℝ} (hdom : A.domain ≤ (spectralMap A hA Φ).domain)
    {γ α T : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    {φ : H} {u : ℝ → H} (hu : IsForwardSolution A γ α T φ u)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc 0 T) :
    ‖(spectralMap A hA Φ) ⟨u t₀, hdom (hu.mem_domain ht₀)⟩‖ ^ 2 =
      observableNormSq A hA Φ γ α φ t₀ := by
  have heq := eq_forwardSolution_of_isForwardSolution hA hγ hα hu t₀ ⟨ht₀.1.le, ht₀.2⟩
  have hmem_fwd : forwardSolution A hA γ α φ t₀ ∈ (spectralMap A hA Φ).domain :=
    heq ▸ hdom (hu.mem_domain ht₀)
  rw [observableNormSq_def, applyCurve_of_mem hmem_fwd]
  exact congrArg (fun x ↦ ‖(spectralMap A hA Φ) x‖ ^ 2) (Subtype.ext heq)

end ObservableUniqueness

/-! ### 5. Concrete Model Operator Instantiations (Sections 7.1 and 7.2) -/

section ConcreteExamples

/-- Forward Rayleigh–Stokes existence on `ℓ²(ℕ, ℝ)` for the unbounded diagonal Sturm–Liouville
operator `harmonicDiagOp` with eigenvalues `n + 1`. -/
theorem isForwardSolution_harmonicDiagOp {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (φ : lp (fun _ : ℕ ↦ ℝ) 2) (T : ℝ) :
    IsForwardSolution harmonicDiagOp γ α T φ
      (forwardSolution harmonicDiagOp isPositiveCompactInv_harmonicDiagOp γ α φ) :=
  isForwardSolution_forwardSolution isPositiveCompactInv_harmonicDiagOp hγ hα φ T

/-- Forward Rayleigh–Stokes uniqueness on `ℓ²(ℕ, ℝ)` for `harmonicDiagOp`. -/
theorem eq_forwardSolution_of_isForwardSolution_harmonicDiagOp {γ α T : ℝ}
    (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) {φ : lp (fun _ : ℕ ↦ ℝ) 2}
    {u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2} (hu : IsForwardSolution harmonicDiagOp γ α T φ u) :
    ∀ t ∈ Set.Icc 0 T,
      u t = forwardSolution harmonicDiagOp isPositiveCompactInv_harmonicDiagOp γ α φ t :=
  eq_forwardSolution_of_isForwardSolution isPositiveCompactInv_harmonicDiagOp hγ hα hu

/-- Coordinate-explicit squared-norm series for `harmonicDiagOp` on `ℓ²(ℕ, ℝ)`. -/
theorem solutionNormSq_harmonicDiagOp {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (φ : lp (fun _ : ℕ ↦ ℝ) 2) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    solutionNormSq harmonicDiagOp isPositiveCompactInv_harmonicDiagOp γ α φ t₀ =
      ∑' n : ℕ, propagator γ α ((n : ℝ) + 1) t₀ ^ 2 * (φ n) ^ 2 := by
  rw [solutionNormSq_eq_tsum isPositiveCompactInv_harmonicDiagOp isEigenbasisOf_harmonicDiagOp
    hγ hα φ ht₀]
  refine tsum_congr fun n ↦ ?_
  simp only [lpStdBasis_repr, LinearIsometryEquiv.coe_refl, id_eq, Real.norm_eq_abs, sq_abs]

/-- Forward Rayleigh–Stokes existence on `L²(ℝ, ℂ)` for the 1D quantum harmonic oscillator
`TauCeti.harmonicOscillator1D` (`-d²/dx² + x²`). -/
theorem isForwardSolution_harmonicOscillator1D {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) (T : ℝ) :
    IsForwardSolution TauCeti.harmonicOscillator1D γ α T φ
      (forwardSolution TauCeti.harmonicOscillator1D
        isPositiveCompactInv_harmonicOscillator1D γ α φ) :=
  isForwardSolution_forwardSolution isPositiveCompactInv_harmonicOscillator1D hγ hα φ T

/-- Forward Rayleigh–Stokes uniqueness on `L²(ℝ, ℂ)` for `TauCeti.harmonicOscillator1D`. -/
theorem eq_forwardSolution_of_isForwardSolution_harmonicOscillator1D {γ α T : ℝ}
    (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) {φ : Lp ℂ 2 (volume : Measure ℝ)}
    {u : ℝ → Lp ℂ 2 (volume : Measure ℝ)}
    (hu : IsForwardSolution TauCeti.harmonicOscillator1D γ α T φ u) :
    ∀ t ∈ Set.Icc 0 T,
      u t = forwardSolution TauCeti.harmonicOscillator1D
        isPositiveCompactInv_harmonicOscillator1D γ α φ t :=
  eq_forwardSolution_of_isForwardSolution isPositiveCompactInv_harmonicOscillator1D hγ hα hu

/-- Hermite-mode squared-norm series for `TauCeti.harmonicOscillator1D` on `L²(ℝ, ℂ)` with
eigenvalues `2 j + 1`. -/
theorem solutionNormSq_harmonicOscillator1D {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (φ : Lp ℂ 2 (volume : Measure ℝ)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    solutionNormSq TauCeti.harmonicOscillator1D
        isPositiveCompactInv_harmonicOscillator1D γ α φ t₀ =
      ∑' j : ℕ, propagator γ α (2 * (j : ℝ) + 1) t₀ ^ 2 *
        ‖⟪TauCeti.hermiteFunctionLp ℂ j, φ⟫_ℂ‖ ^ 2 := by
  rw [solutionNormSq_eq_tsum isPositiveCompactInv_harmonicOscillator1D
    isEigenbasisOf_harmonicOscillator1D hγ hα φ ht₀]
  refine tsum_congr fun j ↦ ?_
  rw [(TauCeti.hermiteHilbertBasis ℂ).repr_apply_apply,
    congrFun (TauCeti.coe_hermiteHilbertBasis ℂ) j]

/-- Forward Rayleigh–Stokes existence on `EuclideanSpace ℝ (Fin N)` for any positive-definite
symmetric `N × N` real matrix `M`. -/
theorem isForwardSolution_matrixRayleighOp {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (φ : EuclideanSpace ℝ (Fin N)) (T : ℝ) :
    IsForwardSolution (matrixRayleighOp M) γ α T φ
      (forwardSolution (matrixRayleighOp M) (isPositiveCompactInv_matrixRayleighOp hM) γ α φ) :=
  isForwardSolution_forwardSolution (isPositiveCompactInv_matrixRayleighOp hM) hγ hα φ T

/-- Forward Rayleigh–Stokes uniqueness on `EuclideanSpace ℝ (Fin N)` for `matrixRayleighOp M`. -/
theorem eq_forwardSolution_of_isForwardSolution_matrixRayleighOp {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef) {γ α T : ℝ}
    (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1) {φ : EuclideanSpace ℝ (Fin N)}
    {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hu : IsForwardSolution (matrixRayleighOp M) γ α T φ u) :
    ∀ t ∈ Set.Icc 0 T,
      u t = forwardSolution (matrixRayleighOp M)
        (isPositiveCompactInv_matrixRayleighOp hM) γ α φ t :=
  eq_forwardSolution_of_isForwardSolution (isPositiveCompactInv_matrixRayleighOp hM) hγ hα hu

/-- Finite-sum squared-norm representation for `matrixRayleighOp M` on `EuclideanSpace ℝ (Fin N)`
in its orthonormal eigenvector basis. -/
theorem solutionNormSq_matrixRayleighOp {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo 0 1)
    (φ : EuclideanSpace ℝ (Fin N)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    solutionNormSq (matrixRayleighOp M) (isPositiveCompactInv_matrixRayleighOp hM) γ α φ t₀ =
      ∑ i : Fin N, propagator γ α (hM.isHermitian.eigenvalues i) t₀ ^ 2 *
        ‖hM.isHermitian.eigenvectorBasis.repr φ i‖ ^ 2 := by
  rw [solutionNormSq_eq_tsum (isPositiveCompactInv_matrixRayleighOp hM)
    (isEigenbasisOf_matrixRayleighOp hM) hγ hα φ ht₀, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [HilbertBasis.repr_apply_apply, OrthonormalBasis.coe_toHilbertBasis,
    OrthonormalBasis.repr_apply_apply]

end ConcreteExamples

end Papers.arxiv_2303_10669
