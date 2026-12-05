module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldad Bettelheim, "Whitham Approach to
   Certain Large Fluctuation Problems in Statistical Mechanics", arXiv:2307.09030 (v1),
   https://arxiv.org/abs/2307.09030. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Real-Field Nonlinear Schrödinger System, Madelung Transformation, and Riemann Invariants

This module formalizes Section 1 (`(1.1)`–`(1.3)`) and Section 2 (*Naïve Inviscid Limit*,
`(2.1)`–`(2.8)`) of Eldad Bettelheim, *Whitham Approach to Certain Large Fluctuation Problems in
Statistical Mechanics* (`arXiv:2307.09030v1`):

1. **Macroscopic Fluctuation Theory NLS System and Boundary Conditions**:
   The coupled real-field nonlinear Schrödinger system
   $$\partial_t q = \partial_x^2 q + \frac{1}{4} q^2 p, \qquad
     \partial_t p = -\partial_x^2 p - \frac{1}{4} q p^2$$
   on open space-time domains $\Omega \times I \subseteq \mathbb{R} \times \mathbb{R}$, together
   with the MFT boundary conditions $q(x, 0) = f(x)$ and $p(x, 1) = \Lambda \delta(x)$ formulated
   via Schwartz distributions `𝓓'((⊤ : Opens ℝ), ℝ)` and verified against compactly supported
   continuous test functions via the heat-kernel Dirac approximation `TauCeti.heatKernel`.
2. **Madelung / Cole–Hopf Transformation**:
   Under the potential parameterization $q = e^{-S/2}$ and $p = -2\rho e^{S/2}$ with
   $\partial_x S = v$ and $C^2$ regularity of $S$ on open $\Omega \times I$, we prove that the
   real-field NLS system implies the viscous/dispersive hydrodynamic system
   $$\partial_t \rho + \partial_x(\rho v) = -\partial_x^2 \rho, \qquad
     \partial_t v + v \partial_x v - \partial_x \rho = \partial_x^2 v,$$
   and conversely that every smooth solution $(\rho, v)$ of the viscous hydrodynamic system lifts
   to a solution of the real-field NLS system whenever $S$ satisfies the Hamilton–Jacobi phase
   relation $\partial_t S = \partial_x v - \frac{1}{2} v^2 + \rho$.
3. **Naïve Inviscid Limit and Riemann Invariants**:
   Discarding the second-order dispersive terms yields the inviscid fluid equations
   $\partial_t \rho + \partial_x(\rho v) = 0$ and
   $\partial_t v + v \partial_x v - \partial_x \rho = 0$.
   For $\rho > 0$, introducing the complex Riemann invariants
   $\lambda_{1,2} = \frac{i v}{2} \mp \sqrt{\rho}$, we prove exact algebraic inversion formulas and
   prove the bidirectional equivalence between the inviscid fluid system and the Whitham universal
   Riemann-invariant equations
   $$\partial_t \lambda_1 = \left(\frac{3}{2}\lambda_1 + \frac{1}{2}\lambda_2\right) i
     \partial_x \lambda_1, \qquad
     \partial_t \lambda_2 = \left(\frac{3}{2}\lambda_2 + \frac{1}{2}\lambda_1\right) i
     \partial_x \lambda_2.$$

## Main declarations

* `Papers.«arxiv-2307.09030».IsRealNLSSolutionOn`: classical solution predicate for the coupled
  real-field nonlinear Schrödinger system on $\Omega \times I$.
* `Papers.«arxiv-2307.09030».HasMFTBoundaryConditions`,
  `Papers.«arxiv-2307.09030».IsMFTBoundaryProblemOn`,
  `Papers.«arxiv-2307.09030».dirac_approx_heatKernel_tendsto`,
  `Papers.«arxiv-2307.09030».isMFTBoundaryProblemOn_heatKernel_witness`: MFT boundary-value
  specification ($q(x, 0) = f(x)$, $p(\cdot, 1) = \Lambda \delta_0$), distributional pairing,
  approximate-identity limit, and backward heat-kernel PDE witness.
* `Papers.«arxiv-2307.09030».coleHopfQ`, `Papers.«arxiv-2307.09030».coleHopfP`: Madelung /
  Cole–Hopf fields $q = e^{-S/2}$ and $p = -2\rho e^{S/2}$.
* `Papers.«arxiv-2307.09030».IsViscousHydroSolutionOn`,
  `Papers.«arxiv-2307.09030».IsInviscidHydroSolutionOn`: viscous/dispersive and naïve inviscid
  hydrodynamic solution predicates.
* `Papers.«arxiv-2307.09030».coleHopf_nls_to_viscousHydro`,
  `Papers.«arxiv-2307.09030».viscousHydro_to_coleHopf_nls`,
  `Papers.«arxiv-2307.09030».coleHopf_nonconst_x_witness`: forward and converse Madelung /
  Cole–Hopf correspondence theorems and non-constant positive-density witness.
* `Papers.«arxiv-2307.09030».riemannInvariant₁`, `Papers.«arxiv-2307.09030».riemannInvariant₂`,
  `Papers.«arxiv-2307.09030».IsWhithamTwoWaveOn`,
  `Papers.«arxiv-2307.09030».inviscidHydro_iff_whithamTwoWave`,
  `Papers.«arxiv-2307.09030».inviscidHydro_and_whithamTwoWave_nonconst_witness`: Riemann
  invariants, equivalence with the two-wave Whitham system, and $(x, t)$-varying witness.

## Source correspondence

* `WhithamArxiv2.tex` (`arXiv:2307.09030v1`):
  * Eqs. `(1.1)`–`(1.2)` (`\label{NLS1}`, `\label{NLS2}`, `WhithamArxiv2.tex:91–92`):
    `IsRealNLSSolutionOn`.
  * Eq. `(1.3)` (`\label{BoundaryConditions}`, `WhithamArxiv2.tex:96`):
    `HasMFTBoundaryConditions`, `hasMFTBoundaryConditions_iff`, `IsMFTBoundaryProblemOn`,
    `hasMFTBoundaryConditions_witness`, `dirac_approx_heatKernel_tendsto`,
    `isMFTBoundaryProblemOn_heatKernel_witness`.
  * Eq. `(2.1)` (`\label{ColeHopf}`, `WhithamArxiv2.tex:124`): `coleHopfQ`, `coleHopfP`.
  * Eqs. `(2.2)`–`(2.3)` (`WhithamArxiv2.tex:128–129`): `IsViscousHydroSolutionOn`,
    `coleHopf_nls_to_viscousHydro`, `viscousHydro_to_coleHopf_nls`,
    `viscousHydro_and_nls_coleHopf_witness`, `coleHopf_nonconst_x_witness`.
  * Eqs. `(2.4)`–`(2.5)` (`\label{inviscid1}`, `\label{inviscid2}`, `WhithamArxiv2.tex:133–134`):
    `IsInviscidHydroSolutionOn`.
  * Eq. `(2.6)` (`\label{transformToInvariants}`, `WhithamArxiv2.tex:138`):
    `riemannInvariant₁`, `riemannInvariant₂`, `riemannInvariant_sum`, `riemannInvariant_sub`,
    `riemannInvariant_recover`.
  * Eqs. `(2.7)`–`(2.8)` (`\label{RiemannInvariant1}`, `\label{RiemannInvariant2}`,
    `WhithamArxiv2.tex:141–142`): `IsWhithamTwoWaveOn`, `inviscidHydro_iff_whithamTwoWave`,
    `inviscidHydro_and_whithamTwoWave_nonconst_witness`,
    `const_witness_inviscidHydro_and_whithamTwoWave`.

## Formalization Notes

* **Eq. `(1.3)` vs. `WhithamArxiv2.tex:239` (`arXiv:2307.09030v1`) — Boundary factor on
  `p(x, 1)`**: Eq. `(1.3)` (`WhithamArxiv2.tex:96`) states the terminal boundary condition as
  $p(x, 1) = \Lambda \delta(x)$, whereas Section 4.1 (`WhithamArxiv2.tex:239`) instead writes
  $p(x, 1) = -8 \Lambda \delta(x)$ (an implicit parameter rescaling $\Lambda \mapsto -8\Lambda$
  matching $U_{12} = -p/8 = \Lambda \delta(x)$ in Eq. `(4.11)`). See
  `eq1_3_vs_sec4_delta_reparam` and `printed_eq1_3_vs_sec4_delta_counterexample`.
-/

public section

namespace Papers.arxiv_2307_09030

open scoped Topology Convolution

/-! ### Real-Field NLS, MFT Boundary Conditions, and Madelung / Cole–Hopf Systems -/

section MadelungTransformation

/-- Pointwise classical solution predicate on `Ω × I` for the coupled real-field nonlinear
Schrödinger equations `∂_t q = ∂_x^2 q + (1/4) q^2 p` and `∂_t p = -∂_x^2 p - (1/4) q p^2`. -/
def IsRealNLSSolutionOn (q p : ℝ → ℝ → ℝ) (Ω I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    DifferentiableAt ℝ (fun y ↦ q y t) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ q y t)) x ∧
    DifferentiableAt ℝ (fun s ↦ q x s) t ∧
    DifferentiableAt ℝ (fun y ↦ p y t) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ p y t)) x ∧
    DifferentiableAt ℝ (fun s ↦ p x s) t ∧
    deriv (fun s ↦ q x s) t =
      deriv (deriv (fun y ↦ q y t)) x + (1 / 4 : ℝ) * (q x t) ^ 2 * p x t ∧
    deriv (fun s ↦ p x s) t =
      -deriv (deriv (fun y ↦ p y t)) x - (1 / 4 : ℝ) * q x t * (p x t) ^ 2

/-- Unfolding identity for `IsRealNLSSolutionOn`. -/
theorem isRealNLSSolutionOn_def (q p : ℝ → ℝ → ℝ) (Ω I : Set ℝ) :
    IsRealNLSSolutionOn q p Ω I =
      (∀ x ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℝ (fun y ↦ q y t) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ q y t)) x ∧
        DifferentiableAt ℝ (fun s ↦ q x s) t ∧
        DifferentiableAt ℝ (fun y ↦ p y t) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ p y t)) x ∧
        DifferentiableAt ℝ (fun s ↦ p x s) t ∧
        deriv (fun s ↦ q x s) t =
          deriv (deriv (fun y ↦ q y t)) x + (1 / 4 : ℝ) * (q x t) ^ 2 * p x t ∧
        deriv (fun s ↦ p x s) t =
          -deriv (deriv (fun y ↦ p y t)) x - (1 / 4 : ℝ) * q x t * (p x t) ^ 2) := (rfl)

/-- Distributional boundary-condition predicate for the MFT problem (Eq. `(1.3)`): initial data
`q(x, 0) = f(x)` for all `x ∈ ℝ`, and terminal distribution `p₁ = Λ δ₀` in `𝓓'(ℝ, ℝ)`. -/
def HasMFTBoundaryConditions (q : ℝ → ℝ → ℝ)
    (p₁ : Distribution (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤) (f : ℝ → ℝ) (Λ : ℝ) : Prop :=
  (∀ x, q x 0 = f x) ∧ p₁ = Λ • Distribution.delta (0 : ℝ)

/-- Unfolding identity for `HasMFTBoundaryConditions`. -/
theorem hasMFTBoundaryConditions_def (q : ℝ → ℝ → ℝ)
    (p₁ : Distribution (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤) (f : ℝ → ℝ) (Λ : ℝ) :
    HasMFTBoundaryConditions q p₁ f Λ =
      ((∀ x, q x 0 = f x) ∧ p₁ = Λ • Distribution.delta (0 : ℝ)) := (rfl)

/-- Distributional pairing characterization of `HasMFTBoundaryConditions`: `q(x, 0) = f(x)` and
`p₁ φ = Λ * φ 0` for every smooth compactly supported test function `φ`. -/
theorem hasMFTBoundaryConditions_iff (q : ℝ → ℝ → ℝ)
    (p₁ : Distribution (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤) (f : ℝ → ℝ) (Λ : ℝ) :
    HasMFTBoundaryConditions q p₁ f Λ ↔
      (∀ x, q x 0 = f x) ∧
        ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤, p₁ φ = Λ * φ 0 := by
  constructor
  · rintro ⟨hq, rfl⟩
    refine ⟨hq, fun φ ↦ ?_⟩
    simp [smul_eq_mul]
  · rintro ⟨hq, hp₁⟩
    refine ⟨hq, ?_⟩
    ext φ
    simpa [smul_eq_mul] using hp₁ φ

/-- Full MFT boundary-value problem specification on `Ω × I` (Eqs. `(1.1)`–`(1.3)`): `(q, p)`
solves the real-field NLS system on `Ω × I`, satisfies `HasMFTBoundaryConditions q p₁ f Λ`, and
`p(·, t)` attains the distributional terminal value `Λ δ₀` against every compactly supported
continuous test function `φ` as `t → 1⁻`. -/
def IsMFTBoundaryProblemOn (q p : ℝ → ℝ → ℝ)
    (p₁ : Distribution (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤)
    (f : ℝ → ℝ) (Λ : ℝ) (Ω I : Set ℝ) : Prop :=
  IsRealNLSSolutionOn q p Ω I ∧
    HasMFTBoundaryConditions q p₁ f Λ ∧
    ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      Filter.Tendsto (fun t ↦ ∫ x, p x t * φ x) (𝓝[<] 1) (𝓝 (Λ * φ 0))

/-- Unfolding identity for `IsMFTBoundaryProblemOn`. -/
theorem isMFTBoundaryProblemOn_def (q p : ℝ → ℝ → ℝ)
    (p₁ : Distribution (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤)
    (f : ℝ → ℝ) (Λ : ℝ) (Ω I : Set ℝ) :
    IsMFTBoundaryProblemOn q p p₁ f Λ Ω I =
      (IsRealNLSSolutionOn q p Ω I ∧
        HasMFTBoundaryConditions q p₁ f Λ ∧
        ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
          Filter.Tendsto (fun t ↦ ∫ x, p x t * φ x) (𝓝[<] 1) (𝓝 (Λ * φ 0))) := (rfl)

/-- Concrete non-vacuity witness inhabiting `HasMFTBoundaryConditions` for arbitrary initial profile
`f` and parameter `Λ`. -/
theorem hasMFTBoundaryConditions_witness (f : ℝ → ℝ) (Λ : ℝ) :
    HasMFTBoundaryConditions (fun x _ ↦ f x) (Λ • Distribution.delta (0 : ℝ)) f Λ :=
  ⟨fun _ ↦ rfl, rfl⟩

/-- Dirac approximate-identity witness for `p(·, 1) = Λ δ₀`: pairing the scaled 1D heat kernel
`x ↦ Λ * TauCeti.heatKernel ε x` against any compactly supported continuous `φ` converges to
`Λ * φ 0` as `ε → 0⁺`. -/
theorem dirac_approx_heatKernel_tendsto (Λ : ℝ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Filter.Tendsto (fun ε ↦ ∫ x, (Λ * TauCeti.heatKernel ε x) * φ x) (𝓝[>] 0) (𝓝 (Λ * φ 0)) := by
  obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hsupp
  have hconv := TauCeti.tendsto_heatKernel_convolution (E := ℝ) (F := ℝ) (x₀ := (0 : ℝ))
    hφ.aestronglyMeasurable (Filter.Eventually.of_forall hM) hφ.continuousAt
  have hzero : Filter.Tendsto (fun ε : ℝ ↦ (ε, (0 : ℝ))) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 0) :=
    Filter.tendsto_id.prodMk tendsto_const_nhds
  have ht := (hconv.comp hzero).const_mul Λ
  refine ht.congr fun ε ↦ ?_
  dsimp only [Function.comp_apply]
  have heq : (TauCeti.heatKernel ε ⋆ φ) (0 : ℝ) = ∫ x, TauCeti.heatKernel ε x * φ x := by
    rw [MeasureTheory.convolution_def, ← MeasureTheory.integral_neg_eq_self]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [TauCeti.heatKernel_neg]
  rw [heq, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- Sequential Dirac approximate-identity witness along `εₙ = 1 / (n + 1)` as `n → ∞`. -/
theorem dirac_approx_heatKernel_seq_tendsto (Λ : ℝ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ x, (Λ * TauCeti.heatKernel (1 / (n + 1 : ℝ)) x) * φ x)
      Filter.atTop (𝓝 (Λ * φ 0)) := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩
  exact (dirac_approx_heatKernel_tendsto Λ hφ hsupp).comp ht

private lemma hasDerivAt_heatKernel_space_real {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ TauCeti.heatKernel s y)
      (-(x / (2 * s)) * TauCeti.heatKernel s x) x := by
  have hfun : (fun y : ℝ ↦ TauCeti.heatKernel s y) =
      fun y ↦ (4 * Real.pi * s) ^ (-(1 : ℝ) / 2) * Real.exp (-y ^ 2 / (4 * s)) := by
    ext y
    rw [TauCeti.heatKernel_apply]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hfun]
  have hexp : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (4 * s)) (-(x / (2 * s))) x := by
    have hp := (((hasDerivAt_pow 2 x).neg).div_const (4 * s))
    refine hp.congr_deriv ?_
    field_simp
    ring
  refine ((hexp.exp).const_mul ((4 * Real.pi * s) ^ (-(1 : ℝ) / 2))).congr_deriv ?_
  rw [TauCeti.heatKernel_apply]
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma deriv_deriv_heatKernel_space_real {s : ℝ} (hs : 0 < s) (x : ℝ) :
    DifferentiableAt ℝ (deriv (fun y : ℝ ↦ TauCeti.heatKernel s y)) x ∧
      deriv (deriv (fun y : ℝ ↦ TauCeti.heatKernel s y)) x =
        (x ^ 2 / (4 * s ^ 2) - 1 / (2 * s)) * TauCeti.heatKernel s x := by
  have hd_eq : deriv (fun y : ℝ ↦ TauCeti.heatKernel s y) =
      fun y ↦ -(y / (2 * s)) * TauCeti.heatKernel s y := by
    ext y
    exact (hasDerivAt_heatKernel_space_real hs y).deriv
  rw [hd_eq]
  have hlin : HasDerivAt (fun y : ℝ ↦ -(y / (2 * s))) (-(1 / (2 * s))) x :=
    (((hasDerivAt_id x).div_const (2 * s)).neg).congr_deriv (by ring)
  have hprod := hlin.mul (hasDerivAt_heatKernel_space_real hs x)
  refine ⟨hprod.differentiableAt, ?_⟩
  change deriv ((fun y : ℝ ↦ -(y / (2 * s))) * fun y ↦ TauCeti.heatKernel s y) x = _
  rw [hprod.deriv]
  field_simp
  ring

/-- Non-vacuity witness for `IsMFTBoundaryProblemOn` for arbitrary `Λ : ℝ` with zero initial datum:
`q(x, t) = 0` and the backward heat kernel `p(x, t) = Λ * TauCeti.heatKernel (1 - t) x` solve the
real-field NLS system on `ℝ × (-∞, 1)`, satisfy `HasMFTBoundaryConditions` at `t = 0` and `t = 1`,
and pair with every compactly supported continuous `φ` to `Λ * φ 0` as `t → 1⁻`. -/
theorem isMFTBoundaryProblemOn_heatKernel_witness (Λ : ℝ) :
    IsMFTBoundaryProblemOn (fun _ _ ↦ 0) (fun x t ↦ Λ * TauCeti.heatKernel (1 - t) x)
      (Λ • Distribution.delta (0 : ℝ)) (fun _ ↦ 0) Λ Set.univ (Set.Iio 1) := by
  refine ⟨?_, ⟨fun _ ↦ rfl, rfl⟩, ?_⟩
  · intro x _ t ht
    have hs : 0 < 1 - t := sub_pos.mpr ht
    have hpx : DifferentiableAt ℝ (fun y : ℝ ↦ Λ * TauCeti.heatKernel (1 - t) y) x :=
      (hasDerivAt_heatKernel_space_real hs x).differentiableAt.const_mul Λ
    have hpxx_pair := deriv_deriv_heatKernel_space_real hs x
    have hd_mul : deriv (fun y : ℝ ↦ Λ * TauCeti.heatKernel (1 - t) y) =
        fun y : ℝ ↦ Λ * deriv (fun z : ℝ ↦ TauCeti.heatKernel (1 - t) z) y := by
      ext y
      exact deriv_const_mul Λ (hasDerivAt_heatKernel_space_real hs y).differentiableAt
    have hpxx : DifferentiableAt ℝ (deriv (fun y : ℝ ↦ Λ * TauCeti.heatKernel (1 - t) y)) x := by
      rw [hd_mul]
      exact hpxx_pair.1.const_mul Λ
    have hpxx_val : deriv (deriv (fun y : ℝ ↦ Λ * TauCeti.heatKernel (1 - t) y)) x =
        Λ * ((x ^ 2 / (4 * (1 - t) ^ 2) - 1 / (2 * (1 - t))) *
          TauCeti.heatKernel (1 - t) x) := by
      rw [hd_mul, deriv_const_mul Λ hpxx_pair.1, hpxx_pair.2]
    have htime_sub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hpt_base : HasDerivAt (fun u : ℝ ↦ TauCeti.heatKernel (1 - u) x)
        (-((x ^ 2 / (4 * (1 - t) ^ 2) - 1 / (2 * (1 - t))) *
          TauCeti.heatKernel (1 - t) x)) t := by
      have hhk := (TauCeti.hasDerivAt_heatKernel (E := ℝ) hs x).comp t htime_sub
      rw [TauCeti.laplacian_heatKernel] at hhk
      refine hhk.congr_deriv ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hpt : HasDerivAt (fun u : ℝ ↦ Λ * TauCeti.heatKernel (1 - u) x)
        (-(Λ * ((x ^ 2 / (4 * (1 - t) ^ 2) - 1 / (2 * (1 - t))) *
          TauCeti.heatKernel (1 - t) x))) t := by
      simpa using hpt_base.const_mul Λ
    refine ⟨differentiableAt_const _, ?_, differentiableAt_const _, hpx, hpxx,
      hpt.differentiableAt, ?_, ?_⟩
    · simp [deriv_const']
    · simp [deriv_const']
    · rw [hpt.deriv, hpxx_val]
      ring
  · intro φ hφ hsupp
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 0) := by
      have hca : ContinuousAt (fun t : ℝ ↦ 1 - t) 1 :=
        continuousAt_const.sub continuousAt_id
      simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
    have ht : Filter.Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨ht0, Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : t < 1) ↦ sub_pos.mpr ht⟩
    exact (dirac_approx_heatKernel_tendsto Λ hφ hsupp).comp ht

/-- Parameter-rescaling reconciliation between Eq. `(1.3)` (`p(x, 1) = Λ δ(x)`) and Section 4.1
(`WhithamArxiv2.tex:239`, `p(x, 1) = -8 Λ δ(x)`): replacing `Λ` by `-8 * Λ` puts the Section 4.1
terminal condition into the Eq. `(1.3)` predicate. -/
theorem eq1_3_vs_sec4_delta_reparam (q : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (Λ : ℝ)
    (hq : ∀ x, q x 0 = f x) :
    HasMFTBoundaryConditions q ((-8 * Λ) • Distribution.delta (0 : ℝ)) f (-8 * Λ) :=
  ⟨hq, rfl⟩

/-- Explicit mismatch witness between Eq. `(1.3)` (`p(x, 1) = Λ δ(x)`) and Section 4.1
(`WhithamArxiv2.tex:239`, `p(x, 1) = -8 Λ δ(x)`): for any `Λ ≠ 0`, the two Dirac distributions are
unequal, so the `-8 * Λ` terminal distribution cannot satisfy `HasMFTBoundaryConditions` with
unrescaled parameter `Λ`. -/
theorem printed_eq1_3_vs_sec4_delta_counterexample {Λ : ℝ} (hΛ : Λ ≠ 0)
    (q : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    Λ • Distribution.delta (0 : ℝ) ≠
        ((-8 * Λ) • Distribution.delta (0 : ℝ) :
          Distribution (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤) ∧
      ¬ HasMFTBoundaryConditions q ((-8 * Λ) • Distribution.delta (0 : ℝ)) f Λ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤ :=
    ⟨b, b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩
  have hφ0 : φ 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hne : Λ • Distribution.delta (0 : ℝ) ≠
      ((-8 * Λ) • Distribution.delta (0 : ℝ) :
        Distribution (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤) := by
    intro heq
    have heval := congrArg (fun T : Distribution (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤ ↦ T φ) heq
    simp only [smul_apply, Distribution.delta_apply, smul_eq_mul, hφ0, mul_one] at heval
    have : 9 * Λ = 0 := by linarith
    exact hΛ (by linarith)
  exact ⟨hne, fun h ↦ hne h.2.symm⟩

/-- Madelung / Cole–Hopf forward field `q(x, t) = exp(-S(x, t) / 2)`. -/
noncomputable def coleHopfQ (S : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-S x t / 2)

/-- Unfolding identity for `coleHopfQ`. -/
theorem coleHopfQ_def (S : ℝ → ℝ → ℝ) :
    coleHopfQ S = fun x t ↦ Real.exp (-S x t / 2) := (rfl)

@[simp, grind =]
lemma coleHopfQ_apply (S : ℝ → ℝ → ℝ) (x t : ℝ) :
    coleHopfQ S x t = Real.exp (-S x t / 2) := (rfl)

/-- Madelung / Cole–Hopf adjoint field `p(x, t) = -2 ρ(x, t) exp(S(x, t) / 2)`. -/
noncomputable def coleHopfP (ρ S : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -2 * ρ x t * Real.exp (S x t / 2)

/-- Unfolding identity for `coleHopfP`. -/
theorem coleHopfP_def (ρ S : ℝ → ℝ → ℝ) :
    coleHopfP ρ S = fun x t ↦ -2 * ρ x t * Real.exp (S x t / 2) := (rfl)

@[simp, grind =]
lemma coleHopfP_apply (ρ S : ℝ → ℝ → ℝ) (x t : ℝ) :
    coleHopfP ρ S x t = -2 * ρ x t * Real.exp (S x t / 2) := (rfl)

/-- Pointwise classical solution predicate on `Ω × I` for the viscous/dispersive hydrodynamic
equations `∂_t ρ + ∂_x(ρ v) = -∂_x^2 ρ` and `∂_t v + v ∂_x v - ∂_x ρ = ∂_x^2 v`. -/
def IsViscousHydroSolutionOn (ρ v : ℝ → ℝ → ℝ) (Ω I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ ρ y t)) x ∧
    DifferentiableAt ℝ (fun s ↦ ρ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ v y t) x ∧
    DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x ∧
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧
    deriv (fun s ↦ ρ x s) t + deriv (fun y ↦ ρ y t * v y t) x =
      -deriv (deriv (fun y ↦ ρ y t)) x ∧
    deriv (fun s ↦ v x s) t + v x t * deriv (fun y ↦ v y t) x - deriv (fun y ↦ ρ y t) x =
      deriv (deriv (fun y ↦ v y t)) x

/-- Unfolding identity for `IsViscousHydroSolutionOn`. -/
theorem isViscousHydroSolutionOn_def (ρ v : ℝ → ℝ → ℝ) (Ω I : Set ℝ) :
    IsViscousHydroSolutionOn ρ v Ω I =
      (∀ x ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ ρ y t)) x ∧
        DifferentiableAt ℝ (fun s ↦ ρ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ v y t) x ∧
        DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        deriv (fun s ↦ ρ x s) t + deriv (fun y ↦ ρ y t * v y t) x =
          -deriv (deriv (fun y ↦ ρ y t)) x ∧
        deriv (fun s ↦ v x s) t + v x t * deriv (fun y ↦ v y t) x - deriv (fun y ↦ ρ y t) x =
          deriv (deriv (fun y ↦ v y t)) x) := (rfl)

private lemma hasDerivAt_coleHopfQ_space {S : ℝ → ℝ → ℝ} {x t : ℝ}
    (hSx : DifferentiableAt ℝ (fun y ↦ S y t) x) :
    HasDerivAt (fun y ↦ coleHopfQ S y t)
      (-(1 / 2 : ℝ) * deriv (fun y ↦ S y t) x * coleHopfQ S x t) x := by
  have h1 : HasDerivAt (fun y ↦ -S y t / 2) (-(1 / 2 : ℝ) * deriv (fun y ↦ S y t) x) x := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (hSx.hasDerivAt.neg.div_const (2 : ℝ))
  simpa [coleHopfQ_apply, mul_comm, mul_left_comm, mul_assoc] using h1.exp

private lemma hasDerivAt_coleHopfQ_time {S : ℝ → ℝ → ℝ} {x t : ℝ}
    (hSt : DifferentiableAt ℝ (fun s ↦ S x s) t) :
    HasDerivAt (fun s ↦ coleHopfQ S x s)
      (-(1 / 2 : ℝ) * deriv (fun s ↦ S x s) t * coleHopfQ S x t) t := by
  have h1 : HasDerivAt (fun s ↦ -S x s / 2) (-(1 / 2 : ℝ) * deriv (fun s ↦ S x s) t) t := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (hSt.hasDerivAt.neg.div_const (2 : ℝ))
  simpa [coleHopfQ_apply, mul_comm, mul_left_comm, mul_assoc] using h1.exp

private lemma deriv_deriv_coleHopfQ_space {S : ℝ → ℝ → ℝ} {x t : ℝ}
    (hSx : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ S z t) y)
    (hSxx : DifferentiableAt ℝ (deriv (fun z ↦ S z t)) x) :
    deriv (deriv (fun y ↦ coleHopfQ S y t)) x =
      (-(1 / 2 : ℝ) * deriv (deriv (fun y ↦ S y t)) x +
        (1 / 4 : ℝ) * (deriv (fun y ↦ S y t) x) ^ 2) * coleHopfQ S x t := by
  have hev : deriv (fun y ↦ coleHopfQ S y t) =ᶠ[nhds x]
      fun y ↦ -(1 / 2 : ℝ) * deriv (fun z ↦ S z t) y * coleHopfQ S y t := by
    filter_upwards [hSx] with y hy
    exact (hasDerivAt_coleHopfQ_space hy).deriv
  rw [Filter.EventuallyEq.deriv_eq hev]
  have hq0 := hasDerivAt_coleHopfQ_space hSx.self_of_nhds
  have hprod : HasDerivAt (fun y ↦ -(1 / 2 : ℝ) * deriv (fun z ↦ S z t) y * coleHopfQ S y t)
      ((-(1 / 2 : ℝ) * deriv (deriv (fun z ↦ S z t)) x) * coleHopfQ S x t +
        (-(1 / 2 : ℝ) * deriv (fun z ↦ S z t) x) *
          (-(1 / 2 : ℝ) * deriv (fun z ↦ S z t) x * coleHopfQ S x t)) x :=
    (hSxx.hasDerivAt.const_mul (-(1 / 2 : ℝ))).mul hq0
  rw [hprod.deriv]
  ring

private lemma hasDerivAt_coleHopfP_space {ρ S : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρx : DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hSx : DifferentiableAt ℝ (fun y ↦ S y t) x) :
    HasDerivAt (fun y ↦ coleHopfP ρ S y t)
      ((-2 * deriv (fun y ↦ ρ y t) x - ρ x t * deriv (fun y ↦ S y t) x) *
        Real.exp (S x t / 2)) x := by
  have hexp : HasDerivAt (fun y ↦ Real.exp (S y t / 2))
      (Real.exp (S x t / 2) * (deriv (fun y ↦ S y t) x / 2)) x :=
    (hSx.hasDerivAt.div_const (2 : ℝ)).exp
  have hprod := (hρx.hasDerivAt.const_mul (-2 : ℝ)).mul hexp
  convert hprod using 1
  · ext y; simp [coleHopfP_apply]
  · ring

private lemma hasDerivAt_coleHopfP_time {ρ S : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ x s) t)
    (hSt : DifferentiableAt ℝ (fun s ↦ S x s) t) :
    HasDerivAt (fun s ↦ coleHopfP ρ S x s)
      ((-2 * deriv (fun s ↦ ρ x s) t - ρ x t * deriv (fun s ↦ S x s) t) *
        Real.exp (S x t / 2)) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (S x s / 2))
      (Real.exp (S x t / 2) * (deriv (fun s ↦ S x s) t / 2)) t :=
    (hSt.hasDerivAt.div_const (2 : ℝ)).exp
  have hprod := (hρt.hasDerivAt.const_mul (-2 : ℝ)).mul hexp
  convert hprod using 1
  · ext s; simp [coleHopfP_apply]
  · ring

private lemma deriv_deriv_coleHopfP_space {ρ S : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρx : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ ρ z t) y)
    (hSx : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ S z t) y)
    (hρxx : DifferentiableAt ℝ (deriv (fun z ↦ ρ z t)) x)
    (hSxx : DifferentiableAt ℝ (deriv (fun z ↦ S z t)) x) :
    deriv (deriv (fun y ↦ coleHopfP ρ S y t)) x =
      (-2 * deriv (deriv (fun y ↦ ρ y t)) x -
        2 * deriv (fun y ↦ ρ y t) x * deriv (fun y ↦ S y t) x -
        ρ x t * deriv (deriv (fun y ↦ S y t)) x -
        (1 / 2 : ℝ) * ρ x t * (deriv (fun y ↦ S y t) x) ^ 2) * Real.exp (S x t / 2) := by
  have hev : deriv (fun y ↦ coleHopfP ρ S y t) =ᶠ[nhds x]
      fun y ↦ (-2 * deriv (fun z ↦ ρ z t) y - ρ y t * deriv (fun z ↦ S z t) y) *
        Real.exp (S y t / 2) := by
    filter_upwards [hρx, hSx] with y hyρ hyS
    exact (hasDerivAt_coleHopfP_space hyρ hyS).deriv
  rw [Filter.EventuallyEq.deriv_eq hev]
  have hρ0 := hρx.self_of_nhds
  have hS0 := hSx.self_of_nhds
  have hcoef : HasDerivAt (fun y ↦ -2 * deriv (fun z ↦ ρ z t) y - ρ y t * deriv (fun z ↦ S z t) y)
      (-2 * deriv (deriv (fun z ↦ ρ z t)) x -
        (deriv (fun z ↦ ρ z t) x * deriv (fun z ↦ S z t) x +
          ρ x t * deriv (deriv (fun z ↦ S z t)) x)) x :=
    (hρxx.hasDerivAt.const_mul (-2 : ℝ)).sub (hρ0.hasDerivAt.mul hSxx.hasDerivAt)
  have hexp : HasDerivAt (fun y ↦ Real.exp (S y t / 2))
      (Real.exp (S x t / 2) * (deriv (fun y ↦ S y t) x / 2)) x :=
    (hS0.hasDerivAt.div_const (2 : ℝ)).exp
  exact (hcoef.mul hexp).deriv.trans (by ring)

private lemma mixed_deriv_comm_of_contDiffAt_real {S v : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (hI : IsOpen I)
    (hS_c2 : ∀ x ∈ Ω, ∀ t ∈ I, ContDiffAt ℝ 2 (Function.uncurry S) (x, t))
    (hSv : ∀ x ∈ Ω, ∀ t ∈ I, deriv (fun y ↦ S y t) x = v x t)
    {x t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I)
    (hvt : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    deriv (fun y ↦ deriv (fun s ↦ S y s) t) x = deriv (fun s ↦ v x s) t := by
  let u : ℝ × ℝ → ℝ := Function.uncurry S
  have hf : ContDiffAt ℝ 2 u (x, t) := hS_c2 x hx t ht
  have hsymm : fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hu_diff : ∀ᶠ p in 𝓝 (x, t), DifferentiableAt ℝ u p := by
    have hev : ∀ᶠ p in 𝓝 (x, t), ContDiffAt ℝ 2 u p := hf.eventually (by simp)
    exact hev.mono fun p hp ↦ hp.differentiableAt (by simp)
  have hdft : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      fderiv ℝ u p (0, 1) = deriv (fun s ↦ S p.1 s) p.2 := by
    filter_upwards [hu_diff] with p hp
    have hcurve : HasDerivAt (fun s : ℝ ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hp.hasFDerivAt.comp_hasDerivAt p.2 hcurve).deriv.symm
  have hdfx : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      fderiv ℝ u p (1, 0) = deriv (fun y ↦ S y p.2) p.1 := by
    filter_upwards [hu_diff] with p hp
    have hcurve : HasDerivAt (fun y : ℝ ↦ (y, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hp.hasFDerivAt.comp_hasDerivAt p.1 hcurve).deriv.symm
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ u) (x, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_tend : Filter.Tendsto (fun s : ℝ ↦ (x, s)) (𝓝 t) (𝓝 (x, t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hx_tend : Filter.Tendsto (fun y : ℝ ↦ (y, t)) (𝓝 x) (𝓝 (x, t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hd_xt : HasDerivAt (fun s ↦ fderiv ℝ u (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0)) t := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (x, t)
      hdf_diff.hasFDerivAt
    have hcurve : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact hclm.comp_hasDerivAt t hcurve
  have hd_tx : HasDerivAt (fun y ↦ fderiv ℝ u (y, t) (0, 1))
      (fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1)) x := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (x, t)
      hdf_diff.hasFDerivAt
    have hcurve : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact hclm.comp_hasDerivAt x hcurve
  have hev_xt : (fun s ↦ v x s) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ u (x, s) (1, 0) := by
    filter_upwards [hI.mem_nhds ht, ht_tend.eventually hdfx] with s hs hfx
    rw [hfx, hSv x hx s hs]
  have hev_tx : (fun y ↦ deriv (fun s ↦ S y s) t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u (y, t) (0, 1) :=
    (hx_tend.eventually hdft).mono fun _ h ↦ h.symm
  have hxt_eq : fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0) = deriv (fun s ↦ v x s) t :=
    (hd_xt.congr_of_eventuallyEq hev_xt).unique hvt.hasDerivAt
  have htx_eq : deriv (fun y ↦ deriv (fun s ↦ S y s) t) x =
      fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1) :=
    (hd_tx.congr_of_eventuallyEq hev_tx).deriv
  rw [htx_eq, ← hsymm, hxt_eq]

/-- Forward Madelung / Cole–Hopf theorem: if `(q, p) = (coleHopfQ S, coleHopfP ρ S)` solves the
coupled real-field NLS system on an open space-time rectangle `Ω × I` with `∂_x S = v` and `C^2`
phase `S`, then `(ρ, v)` solves the viscous/dispersive hydrodynamic system on `Ω × I`. -/
theorem coleHopf_nls_to_viscousHydro {ρ v S : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hρx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hρxx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (deriv (fun y ↦ ρ y t)) x)
    (hρt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ ρ x s) t)
    (hvx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hvxx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x)
    (hvt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ v x s) t)
    (hS_c2 : ∀ x ∈ Ω, ∀ t ∈ I, ContDiffAt ℝ 2 (Function.uncurry S) (x, t))
    (hSv : ∀ x ∈ Ω, ∀ t ∈ I, deriv (fun y ↦ S y t) x = v x t)
    (hnls : IsRealNLSSolutionOn (coleHopfQ S) (coleHopfP ρ S) Ω I) :
    IsViscousHydroSolutionOn ρ v Ω I := by
  have hSx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ S y t) x := fun x hx t ht ↦ by
    have hcurve : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact (((hS_c2 x hx t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
      hcurve).differentiableAt
  have hSt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ S x s) t := fun x hx t ht ↦ by
    have hcurve : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (((hS_c2 x hx t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      hcurve).differentiableAt
  have hcomm : ∀ x ∈ Ω, ∀ t ∈ I,
      deriv (fun y ↦ deriv (fun s ↦ S y s) t) x = deriv (fun s ↦ v x s) t :=
    fun x hx t ht ↦ mixed_deriv_comm_of_contDiffAt_real hI hS_c2 hSv hx ht (hvt x hx t ht)
  intro x hx t ht
  rcases hnls x hx t ht with ⟨_, _, _, _, _, _, hq_eq, hp_eq⟩
  have hSx_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ S z t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hSx y hy t ht
  have hρx_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ ρ z t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hρx y hy t ht
  have hSxx_eq : deriv (deriv (fun y ↦ S y t)) x = deriv (fun y ↦ v y t) x := by
    have hev : deriv (fun y ↦ S y t) =ᶠ[nhds x] fun y ↦ v y t := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hSv y hy t ht
    rw [Filter.EventuallyEq.deriv_eq hev]
  have hSxx : DifferentiableAt ℝ (deriv (fun y ↦ S y t)) x := by
    have hev : deriv (fun y ↦ S y t) =ᶠ[nhds x] fun y ↦ v y t := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hSv y hy t ht
    exact (hvx x hx t ht).congr_of_eventuallyEq hev
  have hqt : deriv (fun s ↦ coleHopfQ S x s) t =
      -(1 / 2 : ℝ) * deriv (fun s ↦ S x s) t * coleHopfQ S x t :=
    (hasDerivAt_coleHopfQ_time (hSt x hx t ht)).deriv
  have hqxx := deriv_deriv_coleHopfQ_space hSx_nhds hSxx
  have hq_exp : deriv (fun s ↦ S x s) t =
      deriv (fun y ↦ v y t) x - (1 / 2 : ℝ) * (v x t) ^ 2 + ρ x t := by
    rw [hqt, hqxx, hSv x hx t ht, hSxx_eq] at hq_eq
    have hexp_prod : coleHopfQ S x t * Real.exp (S x t / 2) = 1 := by
      rw [coleHopfQ_apply, ← Real.exp_add]
      have : -S x t / 2 + S x t / 2 = 0 := by ring
      rw [this, Real.exp_zero]
    have hq_ne : coleHopfQ S x t ≠ 0 := Real.exp_ne_zero _
    have hnonlin : (1 / 4 : ℝ) * (coleHopfQ S x t) ^ 2 * coleHopfP ρ S x t =
        -(1 / 2 : ℝ) * ρ x t * coleHopfQ S x t := by
      rw [coleHopfP_apply]
      calc
        (1 / 4 : ℝ) * (coleHopfQ S x t) ^ 2 * (-2 * ρ x t * Real.exp (S x t / 2))
          = -(1 / 2 : ℝ) * ρ x t * coleHopfQ S x t * (coleHopfQ S x t * Real.exp (S x t / 2)) := by
              ring
        _ = -(1 / 2 : ℝ) * ρ x t * coleHopfQ S x t := by rw [hexp_prod, mul_one]
    rw [hnonlin] at hq_eq
    have hdiff : (-(1 / 2 : ℝ) * deriv (fun s ↦ S x s) t -
        (-(1 / 2 : ℝ) * deriv (fun y ↦ v y t) x + (1 / 4 : ℝ) * (v x t) ^ 2 -
          (1 / 2 : ℝ) * ρ x t)) * coleHopfQ S x t = 0 := by
      linarith
    have hzero : -(1 / 2 : ℝ) * deriv (fun s ↦ S x s) t -
        (-(1 / 2 : ℝ) * deriv (fun y ↦ v y t) x + (1 / 4 : ℝ) * (v x t) ^ 2 -
          (1 / 2 : ℝ) * ρ x t) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right hq_ne
    linarith
  have hv_pde : deriv (fun s ↦ v x s) t + v x t * deriv (fun y ↦ v y t) x -
      deriv (fun y ↦ ρ y t) x = deriv (deriv (fun y ↦ v y t)) x := by
    have hev : (fun y ↦ deriv (fun s ↦ S y s) t) =ᶠ[nhds x]
        fun y ↦ deriv (fun z ↦ v z t) y - (1 / 2 : ℝ) * (v y t) ^ 2 + ρ y t := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have hqt_y : deriv (fun s ↦ coleHopfQ S y s) t =
          -(1 / 2 : ℝ) * deriv (fun s ↦ S y s) t * coleHopfQ S y t :=
        (hasDerivAt_coleHopfQ_time (hSt y hy t ht)).deriv
      have hSx_y_nhds : ∀ᶠ z in nhds y, DifferentiableAt ℝ (fun w ↦ S w t) z := by
        filter_upwards [hΩ.mem_nhds hy] with z hz
        exact hSx z hz t ht
      have hSxx_y : DifferentiableAt ℝ (deriv (fun z ↦ S z t)) y := by
        have hev' : deriv (fun z ↦ S z t) =ᶠ[nhds y] fun z ↦ v z t := by
          filter_upwards [hΩ.mem_nhds hy] with z hz
          exact hSv z hz t ht
        exact (hvx y hy t ht).congr_of_eventuallyEq hev'
      have hSxx_eq_y : deriv (deriv (fun z ↦ S z t)) y = deriv (fun z ↦ v z t) y := by
        have hev' : deriv (fun z ↦ S z t) =ᶠ[nhds y] fun z ↦ v z t := by
          filter_upwards [hΩ.mem_nhds hy] with z hz
          exact hSv z hz t ht
        rw [Filter.EventuallyEq.deriv_eq hev']
      have hqxx_y := deriv_deriv_coleHopfQ_space hSx_y_nhds hSxx_y
      have hq_eq_y := (hnls y hy t ht).2.2.2.2.2.2.1
      rw [hqt_y, hqxx_y, hSv y hy t ht, hSxx_eq_y] at hq_eq_y
      have hexp_prod : coleHopfQ S y t * Real.exp (S y t / 2) = 1 := by
        rw [coleHopfQ_apply, ← Real.exp_add]
        have : -S y t / 2 + S y t / 2 = 0 := by ring
        rw [this, Real.exp_zero]
      have hq_ne : coleHopfQ S y t ≠ 0 := Real.exp_ne_zero _
      have hnonlin : (1 / 4 : ℝ) * (coleHopfQ S y t) ^ 2 * coleHopfP ρ S y t =
          -(1 / 2 : ℝ) * ρ y t * coleHopfQ S y t := by
        rw [coleHopfP_apply]
        calc
          (1 / 4 : ℝ) * (coleHopfQ S y t) ^ 2 * (-2 * ρ y t * Real.exp (S y t / 2))
            = -(1 / 2 : ℝ) * ρ y t * coleHopfQ S y t *
                (coleHopfQ S y t * Real.exp (S y t / 2)) := by ring
          _ = -(1 / 2 : ℝ) * ρ y t * coleHopfQ S y t := by rw [hexp_prod, mul_one]
      rw [hnonlin] at hq_eq_y
      have hdiff : (-(1 / 2 : ℝ) * deriv (fun s ↦ S y s) t -
          (-(1 / 2 : ℝ) * deriv (fun z ↦ v z t) y + (1 / 4 : ℝ) * (v y t) ^ 2 -
            (1 / 2 : ℝ) * ρ y t)) * coleHopfQ S y t = 0 := by
        linarith
      have hzero : -(1 / 2 : ℝ) * deriv (fun s ↦ S y s) t -
          (-(1 / 2 : ℝ) * deriv (fun z ↦ v z t) y + (1 / 4 : ℝ) * (v y t) ^ 2 -
            (1 / 2 : ℝ) * ρ y t) = 0 :=
        (mul_eq_zero.mp hdiff).resolve_right hq_ne
      change deriv (fun s ↦ S y s) t =
        deriv (fun z ↦ v z t) y - (1 / 2 : ℝ) * (v y t) ^ 2 + ρ y t
      linarith
    have hdrv : HasDerivAt (fun y ↦ deriv (fun z ↦ v z t) y - (1 / 2 : ℝ) * (v y t) ^ 2 + ρ y t)
        (deriv (deriv (fun z ↦ v z t)) x -
          (1 / 2 : ℝ) * (2 * v x t * deriv (fun z ↦ v z t) x) + deriv (fun z ↦ ρ z t) x) x := by
      convert ((hvxx x hx t ht).hasDerivAt.sub
        (((hvx x hx t ht).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ))).add
        (hρx x hx t ht).hasDerivAt using 1
      ring
    have hStx_val := (hdrv.congr_of_eventuallyEq hev).deriv
    rw [hcomm x hx t ht] at hStx_val
    linarith
  have hpt : deriv (fun s ↦ coleHopfP ρ S x s) t =
      (-2 * deriv (fun s ↦ ρ x s) t - ρ x t * deriv (fun s ↦ S x s) t) * Real.exp (S x t / 2) :=
    (hasDerivAt_coleHopfP_time (hρt x hx t ht) (hSt x hx t ht)).deriv
  have hpxx := deriv_deriv_coleHopfP_space hρx_nhds hSx_nhds (hρxx x hx t ht) hSxx
  have hρ_pde : deriv (fun s ↦ ρ x s) t + deriv (fun y ↦ ρ y t * v y t) x =
      -deriv (deriv (fun y ↦ ρ y t)) x := by
    rw [hpt, hpxx, hSv x hx t ht, hSxx_eq, hq_exp] at hp_eq
    have hexp_prod : coleHopfQ S x t * Real.exp (S x t / 2) = 1 := by
      rw [coleHopfQ_apply, ← Real.exp_add]
      have : -S x t / 2 + S x t / 2 = 0 := by ring
      rw [this, Real.exp_zero]
    have hexp_ne : Real.exp (S x t / 2) ≠ 0 := Real.exp_ne_zero _
    have hnonlin_p : (1 / 4 : ℝ) * coleHopfQ S x t * (coleHopfP ρ S x t) ^ 2 =
        (ρ x t) ^ 2 * Real.exp (S x t / 2) := by
      rw [coleHopfP_apply]
      calc
        (1 / 4 : ℝ) * coleHopfQ S x t * (-2 * ρ x t * Real.exp (S x t / 2)) ^ 2
          = (ρ x t) ^ 2 * Real.exp (S x t / 2) *
              (coleHopfQ S x t * Real.exp (S x t / 2)) := by ring
        _ = (ρ x t) ^ 2 * Real.exp (S x t / 2) := by rw [hexp_prod, mul_one]
    rw [hnonlin_p] at hp_eq
    have hdiff : (-2 * deriv (fun s ↦ ρ x s) t -
        ρ x t * (deriv (fun y ↦ v y t) x - (1 / 2 : ℝ) * (v x t) ^ 2 + ρ x t) -
        (-(-2 * deriv (deriv (fun y ↦ ρ y t)) x -
          2 * deriv (fun y ↦ ρ y t) x * v x t -
          ρ x t * deriv (fun y ↦ v y t) x -
          (1 / 2 : ℝ) * ρ x t * (v x t) ^ 2) - (ρ x t) ^ 2)) *
        Real.exp (S x t / 2) = 0 := by
      linarith
    have hzero := (mul_eq_zero.mp hdiff).resolve_right hexp_ne
    have hprod_rv : deriv (fun y ↦ ρ y t * v y t) x =
        deriv (fun y ↦ ρ y t) x * v x t + ρ x t * deriv (fun y ↦ v y t) x :=
      ((hρx x hx t ht).hasDerivAt.mul (hvx x hx t ht).hasDerivAt).deriv
    linarith
  exact ⟨hρx x hx t ht, hρxx x hx t ht, hρt x hx t ht,
    hvx x hx t ht, hvxx x hx t ht, hvt x hx t ht, hρ_pde, hv_pde⟩

/-- Converse Madelung / Cole–Hopf theorem: if `(ρ, v)` solves the viscous/dispersive hydrodynamic
system on `Ω × I` and `S` satisfies `∂_x S = v` and `∂_t S = ∂_x v - (1/2) v^2 + ρ`, then
`(coleHopfQ S, coleHopfP ρ S)` solves the coupled real-field NLS system on `Ω × I`. -/
theorem viscousHydro_to_coleHopf_nls {ρ v S : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (hΩ : IsOpen Ω)
    (hSx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ S y t) x)
    (hSt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ S x s) t)
    (hSv : ∀ x ∈ Ω, ∀ t ∈ I, deriv (fun y ↦ S y t) x = v x t)
    (hSt_eq : ∀ x ∈ Ω, ∀ t ∈ I,
      deriv (fun s ↦ S x s) t = deriv (fun y ↦ v y t) x - (1 / 2 : ℝ) * (v x t) ^ 2 + ρ x t)
    (hhydro : IsViscousHydroSolutionOn ρ v Ω I) :
    IsRealNLSSolutionOn (coleHopfQ S) (coleHopfP ρ S) Ω I := by
  intro x hx t ht
  rcases hhydro x hx t ht with ⟨hρx, hρxx, hρt, hvx, hvxx, hvt, hρ_pde, hv_pde⟩
  have hSx_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ S z t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hSx y hy t ht
  have hρx_nhds : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ ρ z t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (hhydro y hy t ht).1
  have hSxx_eq : deriv (deriv (fun y ↦ S y t)) x = deriv (fun y ↦ v y t) x := by
    have hev : deriv (fun y ↦ S y t) =ᶠ[nhds x] fun y ↦ v y t := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hSv y hy t ht
    rw [Filter.EventuallyEq.deriv_eq hev]
  have hSxx : DifferentiableAt ℝ (deriv (fun y ↦ S y t)) x := by
    have hev : deriv (fun y ↦ S y t) =ᶠ[nhds x] fun y ↦ v y t := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hSv y hy t ht
    exact hvx.congr_of_eventuallyEq hev
  have hqx_diff : DifferentiableAt ℝ (fun y ↦ coleHopfQ S y t) x :=
    (hasDerivAt_coleHopfQ_space (hSx x hx t ht)).differentiableAt
  have hqt_diff : DifferentiableAt ℝ (fun s ↦ coleHopfQ S x s) t :=
    (hasDerivAt_coleHopfQ_time (hSt x hx t ht)).differentiableAt
  have hqxx_diff : DifferentiableAt ℝ (deriv (fun y ↦ coleHopfQ S y t)) x := by
    have hev : deriv (fun y ↦ coleHopfQ S y t) =ᶠ[nhds x]
        fun y ↦ -(1 / 2 : ℝ) * deriv (fun z ↦ S z t) y * coleHopfQ S y t := by
      filter_upwards [hSx_nhds] with y hy
      exact (hasDerivAt_coleHopfQ_space hy).deriv
    exact ((hSxx.const_mul (-(1 / 2 : ℝ))).mul hqx_diff).congr_of_eventuallyEq hev
  have hpx_diff : DifferentiableAt ℝ (fun y ↦ coleHopfP ρ S y t) x :=
    (hasDerivAt_coleHopfP_space hρx (hSx x hx t ht)).differentiableAt
  have hpt_diff : DifferentiableAt ℝ (fun s ↦ coleHopfP ρ S x s) t :=
    (hasDerivAt_coleHopfP_time hρt (hSt x hx t ht)).differentiableAt
  have hpxx_diff : DifferentiableAt ℝ (deriv (fun y ↦ coleHopfP ρ S y t)) x := by
    have hev : deriv (fun y ↦ coleHopfP ρ S y t) =ᶠ[nhds x]
        fun y ↦ (-2 * deriv (fun z ↦ ρ z t) y - ρ y t * deriv (fun z ↦ S z t) y) *
          Real.exp (S y t / 2) := by
      filter_upwards [hρx_nhds, hSx_nhds] with y hyρ hyS
      exact (hasDerivAt_coleHopfP_space hyρ hyS).deriv
    have h1 := ((hρxx.const_mul (-2 : ℝ)).sub (hρx.mul hSxx)).mul
      ((hSx x hx t ht).div_const (2 : ℝ)).exp
    exact h1.congr_of_eventuallyEq hev
  have hexp_prod : coleHopfQ S x t * Real.exp (S x t / 2) = 1 := by
    rw [coleHopfQ_apply, ← Real.exp_add]
    have : -S x t / 2 + S x t / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  have hq_eq : deriv (fun s ↦ coleHopfQ S x s) t =
      deriv (deriv (fun y ↦ coleHopfQ S y t)) x +
        (1 / 4 : ℝ) * (coleHopfQ S x t) ^ 2 * coleHopfP ρ S x t := by
    rw [(hasDerivAt_coleHopfQ_time (hSt x hx t ht)).deriv,
      deriv_deriv_coleHopfQ_space hSx_nhds hSxx, hSv x hx t ht, hSxx_eq, hSt_eq x hx t ht,
      coleHopfP_apply]
    have hq_nonlin : (1 / 4 : ℝ) * (coleHopfQ S x t) ^ 2 * (-2 * ρ x t * Real.exp (S x t / 2)) =
        -(1 / 2 : ℝ) * ρ x t * coleHopfQ S x t := by
      calc
        (1 / 4 : ℝ) * (coleHopfQ S x t) ^ 2 * (-2 * ρ x t * Real.exp (S x t / 2))
          = -(1 / 2 : ℝ) * ρ x t * coleHopfQ S x t *
              (coleHopfQ S x t * Real.exp (S x t / 2)) := by ring
        _ = -(1 / 2 : ℝ) * ρ x t * coleHopfQ S x t := by rw [hexp_prod, mul_one]
    rw [hq_nonlin]
    ring
  have hprod_rv : deriv (fun y ↦ ρ y t * v y t) x =
      deriv (fun y ↦ ρ y t) x * v x t + ρ x t * deriv (fun y ↦ v y t) x :=
    (hρx.hasDerivAt.mul hvx.hasDerivAt).deriv
  have hp_eq : deriv (fun s ↦ coleHopfP ρ S x s) t =
      -deriv (deriv (fun y ↦ coleHopfP ρ S y t)) x -
        (1 / 4 : ℝ) * coleHopfQ S x t * (coleHopfP ρ S x t) ^ 2 := by
    rw [(hasDerivAt_coleHopfP_time hρt (hSt x hx t ht)).deriv,
      deriv_deriv_coleHopfP_space hρx_nhds hSx_nhds hρxx hSxx, hSv x hx t ht, hSxx_eq,
      hSt_eq x hx t ht, coleHopfP_apply]
    have hρt_val : deriv (fun s ↦ ρ x s) t =
        -deriv (deriv (fun y ↦ ρ y t)) x -
          (deriv (fun y ↦ ρ y t) x * v x t + ρ x t * deriv (fun y ↦ v y t) x) := by
      linarith
    have hp_nonlin : (1 / 4 : ℝ) * coleHopfQ S x t * (-2 * ρ x t * Real.exp (S x t / 2)) ^ 2 =
        (ρ x t) ^ 2 * Real.exp (S x t / 2) := by
      calc
        (1 / 4 : ℝ) * coleHopfQ S x t * (-2 * ρ x t * Real.exp (S x t / 2)) ^ 2
          = (ρ x t) ^ 2 * Real.exp (S x t / 2) *
              (coleHopfQ S x t * Real.exp (S x t / 2)) := by ring
        _ = (ρ x t) ^ 2 * Real.exp (S x t / 2) := by rw [hexp_prod, mul_one]
    rw [hρt_val, hp_nonlin]
    ring
  exact ⟨hqx_diff, hqxx_diff, hqt_diff, hpx_diff, hpxx_diff, hpt_diff, hq_eq, hp_eq⟩

/-- Joint non-vacuity witness for `coleHopf_nls_to_viscousHydro` and
`viscousHydro_to_coleHopf_nls`: for any `ρ₀ > 0` and `v₀`, the uniform density/velocity pair
`(ρ₀, v₀)` and linear Hamilton–Jacobi phase `S(x, t) = v₀ x + (ρ₀ - v₀^2 / 2) t` simultaneously
satisfy positivity `0 < ρ`, all differentiability, compatibility, viscous hydrodynamic, and
real-field NLS hypotheses on `Set.univ × Set.univ` (yielding genuinely non-constant fields `(q, p)`
whenever `v₀ ≠ 0` or `ρ₀ ≠ v₀^2 / 2`). -/
theorem viscousHydro_and_nls_coleHopf_witness (ρ₀ v₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    let ρ : ℝ → ℝ → ℝ := fun _ _ ↦ ρ₀
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ v₀
    let S : ℝ → ℝ → ℝ := fun x t ↦ v₀ * x + (ρ₀ - v₀ ^ 2 / 2) * t
    (∀ x t, 0 < ρ x t) ∧
      IsViscousHydroSolutionOn ρ v Set.univ Set.univ ∧
      IsRealNLSSolutionOn (coleHopfQ S) (coleHopfP ρ S) Set.univ Set.univ ∧
      (∀ x t, deriv (fun y ↦ S y t) x = v x t) ∧
      (∀ x t, deriv (fun s ↦ S x s) t =
        deriv (fun y ↦ v y t) x - (1 / 2 : ℝ) * (v x t) ^ 2 + ρ x t) := by
  intro ρ v S
  have hSx_has : ∀ x t, HasDerivAt (fun y ↦ S y t) v₀ x := by
    intro x t
    simpa [S] using ((hasDerivAt_id x).const_mul v₀).add_const ((ρ₀ - v₀ ^ 2 / 2) * t)
  have hSt_has : ∀ x t, HasDerivAt (fun s ↦ S x s) (ρ₀ - v₀ ^ 2 / 2) t := by
    intro x t
    simpa [S] using (((hasDerivAt_id t).const_mul (ρ₀ - v₀ ^ 2 / 2)).const_add (v₀ * x))
  have hhydro : IsViscousHydroSolutionOn ρ v Set.univ Set.univ := by
    intro x _ t _
    simp only [ρ, v, deriv_const']
    refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _, differentiableAt_const _, ?_, ?_⟩ <;>
      simp
  have hSv : ∀ x ∈ (Set.univ : Set ℝ), ∀ t ∈ (Set.univ : Set ℝ),
      deriv (fun y ↦ S y t) x = v x t := fun x _ t _ ↦ (hSx_has x t).deriv
  have hSt_eq : ∀ x ∈ (Set.univ : Set ℝ), ∀ t ∈ (Set.univ : Set ℝ),
      deriv (fun s ↦ S x s) t =
        deriv (fun y ↦ v y t) x - (1 / 2 : ℝ) * (v x t) ^ 2 + ρ x t := by
    intro x _ t _
    rw [(hSt_has x t).deriv]
    simp [ρ, v]
    ring
  refine ⟨fun _ _ ↦ hρ₀, hhydro, viscousHydro_to_coleHopf_nls isOpen_univ
    (fun x _ t _ ↦ (hSx_has x t).differentiableAt)
    (fun x _ t _ ↦ (hSt_has x t).differentiableAt) hSv hSt_eq hhydro,
    fun x t ↦ hSv x trivial t trivial, fun x t ↦ hSt_eq x trivial t trivial⟩

/-- Non-constant `x`-dependent positive-density joint witness for `coleHopf_nls_to_viscousHydro`
and `viscousHydro_to_coleHopf_nls`: on `(0, ∞) × ℝ`, the fields `ρ(x, t) = 4 / x^2`,
`v(x, t) = 2 / x`, and `S(x, t) = 2 log x` satisfy `0 < ρ`, `S ∈ C^2`, `q = 1 / x`,
`p = -8 / x`, compatibility, `IsRealNLSSolutionOn`, and `IsViscousHydroSolutionOn`
simultaneously, witnessing both Madelung correspondence directions. -/
theorem coleHopf_nonconst_x_witness :
    let ρ : ℝ → ℝ → ℝ := fun x _ ↦ 4 / x ^ 2
    let v : ℝ → ℝ → ℝ := fun x _ ↦ 2 / x
    let S : ℝ → ℝ → ℝ := fun x _ ↦ 2 * Real.log x
    let q : ℝ → ℝ → ℝ := fun x _ ↦ 1 / x
    let p : ℝ → ℝ → ℝ := fun x _ ↦ -8 / x
    (∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ, 0 < ρ x t) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ, coleHopfQ S x t = q x t) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ, coleHopfP ρ S x t = p x t) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), ∀ t ∈ (Set.univ : Set ℝ),
        ContDiffAt ℝ 2 (Function.uncurry S) (x, t)) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ, deriv (fun y ↦ S y t) x = v x t) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ,
        deriv (fun s ↦ S x s) t =
          deriv (fun y ↦ v y t) x - (1 / 2 : ℝ) * (v x t) ^ 2 + ρ x t) ∧
      IsRealNLSSolutionOn q p (Set.Ioi (0 : ℝ)) Set.univ ∧
      IsRealNLSSolutionOn (coleHopfQ S) (coleHopfP ρ S) (Set.Ioi (0 : ℝ)) Set.univ ∧
      IsViscousHydroSolutionOn ρ v (Set.Ioi (0 : ℝ)) Set.univ := by
  intro ρ v S q p
  have hρ_pos : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ, 0 < ρ x t := by
    intro x (hx : 0 < x) t
    dsimp only [ρ]
    positivity
  have hq_eq : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ, coleHopfQ S x t = q x t := by
    intro x (hx : 0 < x) t
    rw [coleHopfQ_apply]
    have hexp : -(2 * Real.log x) / 2 = -Real.log x := by ring
    dsimp only [q]
    rw [hexp, Real.exp_neg, Real.exp_log hx, one_div]
  have hp_eq : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ, coleHopfP ρ S x t = p x t := by
    intro x (hx : 0 < x) t
    rw [coleHopfP_apply]
    have hexp : (2 * Real.log x) / 2 = Real.log x := by ring
    rw [hexp, Real.exp_log hx]
    dsimp only [ρ, p]
    field_simp
    ring
  have hS_c2 : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t ∈ (Set.univ : Set ℝ),
      ContDiffAt ℝ 2 (Function.uncurry S) (x, t) := by
    intro x (hx : 0 < x) t _
    change ContDiffAt ℝ 2 (fun u : ℝ × ℝ ↦ 2 * Real.log u.1) (x, t)
    exact contDiffAt_const.mul ((Real.contDiffAt_log.mpr hx.ne').comp (x, t) contDiffAt_fst)
  have hSx_has : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ, HasDerivAt (fun y ↦ S y t) (2 / x) x := by
    intro x (hx : 0 < x) t
    refine ((Real.hasDerivAt_log hx.ne').const_mul 2).congr_deriv ?_
    ring
  have hρx_has : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ, HasDerivAt (fun y ↦ ρ y t) (-8 / x ^ 3) x := by
    intro x (hx : 0 < x) t
    have h1 := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne')).const_mul 4
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun y ↦ by simp [ρ, div_eq_mul_inv]
    · field_simp
      ring
  have hvx_has : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ, HasDerivAt (fun y ↦ v y t) (-2 / x ^ 2) x := by
    intro x (hx : 0 < x) t
    have h1 := (hasDerivAt_inv hx.ne').const_mul 2
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun y ↦ by simp [v, div_eq_mul_inv]
    · field_simp
  have hρxx_has : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ,
      HasDerivAt (deriv (fun y ↦ ρ y t)) (24 / x ^ 4) x := by
    intro x (hx : 0 < x) t
    have hev : deriv (fun y ↦ ρ y t) =ᶠ[nhds x] fun y ↦ -8 * (y ^ 3)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [(hρx_has y hy t).deriv]
      ring
    have h1 := ((hasDerivAt_pow 3 x).inv (pow_ne_zero 3 hx.ne')).const_mul (-8)
    exact (h1.congr_of_eventuallyEq hev).congr_deriv (by field_simp; ring)
  have hvxx_has : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t : ℝ,
      HasDerivAt (deriv (fun y ↦ v y t)) (4 / x ^ 3) x := by
    intro x (hx : 0 < x) t
    have hev : deriv (fun y ↦ v y t) =ᶠ[nhds x] fun y ↦ -2 * (y ^ 2)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      rw [(hvx_has y hy t).deriv]
      ring
    have h1 := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne')).const_mul (-2)
    exact (h1.congr_of_eventuallyEq hev).congr_deriv (by field_simp; ring)
  have hSv : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t ∈ (Set.univ : Set ℝ),
      deriv (fun y ↦ S y t) x = v x t := fun x hx t _ ↦ (hSx_has x hx t).deriv
  have hSt_eq : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ t ∈ (Set.univ : Set ℝ),
      deriv (fun s ↦ S x s) t =
        deriv (fun y ↦ v y t) x - (1 / 2 : ℝ) * (v x t) ^ 2 + ρ x t := by
    intro x (hx : 0 < x) t _
    simp only [S, deriv_const']
    rw [(hvx_has x hx t).deriv]
    dsimp only [ρ, v]
    field_simp
    ring
  have hhydro_base : IsViscousHydroSolutionOn ρ v (Set.Ioi (0 : ℝ)) Set.univ := by
    intro x (hx : 0 < x) t _
    have hρx_d := hρx_has x hx t
    have hρxx_d := hρxx_has x hx t
    have hvx_d := hvx_has x hx t
    have hvxx_d := hvxx_has x hx t
    have hprod : deriv (fun y ↦ ρ y t * v y t) x =
        (-8 / x ^ 3) * (2 / x) + (4 / x ^ 2) * (-2 / x ^ 2) :=
      (hρx_d.mul hvx_d).deriv
    refine ⟨hρx_d.differentiableAt, hρxx_d.differentiableAt, differentiableAt_const _,
      hvx_d.differentiableAt, hvxx_d.differentiableAt, differentiableAt_const _, ?_, ?_⟩
    · rw [deriv_const', hprod, hρxx_d.deriv]
      field_simp
      ring
    · rw [deriv_const', hvx_d.deriv, hρx_d.deriv, hvxx_d.deriv]
      dsimp only [v]
      field_simp
      ring
  have hnls_ch : IsRealNLSSolutionOn (coleHopfQ S) (coleHopfP ρ S) (Set.Ioi (0 : ℝ)) Set.univ :=
    viscousHydro_to_coleHopf_nls isOpen_Ioi
      (fun x hx t _ ↦ (hSx_has x hx t).differentiableAt)
      (fun x hx t _ ↦ differentiableAt_const _) hSv hSt_eq hhydro_base
  have hhydro_fwd : IsViscousHydroSolutionOn ρ v (Set.Ioi (0 : ℝ)) Set.univ :=
    coleHopf_nls_to_viscousHydro isOpen_Ioi isOpen_univ
      (fun x hx t _ ↦ (hρx_has x hx t).differentiableAt)
      (fun x hx t _ ↦ (hρxx_has x hx t).differentiableAt)
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun x hx t _ ↦ (hvx_has x hx t).differentiableAt)
      (fun x hx t _ ↦ (hvxx_has x hx t).differentiableAt)
      (fun _ _ _ _ ↦ differentiableAt_const _) hS_c2 hSv hnls_ch
  have hnls_qp : IsRealNLSSolutionOn q p (Set.Ioi (0 : ℝ)) Set.univ := by
    intro x (hx : 0 < x) t ht
    rcases hnls_ch x hx t ht with
      ⟨hqx, hqxx, hqt, hpx, hpxx, hpt, hq_pde, hp_pde⟩
    have hevq : (fun y ↦ coleHopfQ S y t) =ᶠ[nhds x] fun y ↦ q y t :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx) fun y hy ↦ hq_eq y hy t
    have hevp : (fun y ↦ coleHopfP ρ S y t) =ᶠ[nhds x] fun y ↦ p y t :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hx) fun y hy ↦ hp_eq y hy t
    have hdq_ev : deriv (fun y ↦ coleHopfQ S y t) =ᶠ[nhds x] deriv (fun y ↦ q y t) :=
      hevq.deriv
    have hdp_ev : deriv (fun y ↦ coleHopfP ρ S y t) =ᶠ[nhds x] deriv (fun y ↦ p y t) :=
      hevp.deriv
    have hq_time_eq : (fun s ↦ coleHopfQ S x s) = fun s ↦ q x s :=
      funext fun s ↦ hq_eq x hx s
    have hp_time_eq : (fun s ↦ coleHopfP ρ S x s) = fun s ↦ p x s :=
      funext fun s ↦ hp_eq x hx s
    refine ⟨hqx.congr_of_eventuallyEq hevq.symm, hqxx.congr_of_eventuallyEq hdq_ev.symm,
      hq_time_eq ▸ hqt, hpx.congr_of_eventuallyEq hevp.symm,
      hpxx.congr_of_eventuallyEq hdp_ev.symm, hp_time_eq ▸ hpt, ?_, ?_⟩
    · rw [← hq_time_eq, ← hdq_ev.deriv_eq, ← hq_eq x hx t, ← hp_eq x hx t]
      exact hq_pde
    · rw [← hp_time_eq, ← hdp_ev.deriv_eq, ← hq_eq x hx t, ← hp_eq x hx t]
      exact hp_pde
  refine ⟨hρ_pos, hq_eq, hp_eq, hS_c2, fun x hx t ↦ hSv x hx t trivial,
    fun x hx t ↦ hSt_eq x hx t trivial, hnls_qp, hnls_ch, hhydro_fwd⟩

end MadelungTransformation

/-! ### Naïve Inviscid Limit and Riemann Invariants -/

section RiemannInvariants

/-- Pointwise classical solution predicate on `Ω × I` for the naïve inviscid hydrodynamic system
`∂_t ρ + ∂_x(ρ v) = 0` and `∂_t v + v ∂_x v - ∂_x ρ = 0`. -/
def IsInviscidHydroSolutionOn (ρ v : ℝ → ℝ → ℝ) (Ω I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
    DifferentiableAt ℝ (fun s ↦ ρ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ v y t) x ∧
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧
    deriv (fun s ↦ ρ x s) t + deriv (fun y ↦ ρ y t * v y t) x = 0 ∧
    deriv (fun s ↦ v x s) t + v x t * deriv (fun y ↦ v y t) x - deriv (fun y ↦ ρ y t) x = 0

/-- Unfolding identity for `IsInviscidHydroSolutionOn`. -/
theorem isInviscidHydroSolutionOn_def (ρ v : ℝ → ℝ → ℝ) (Ω I : Set ℝ) :
    IsInviscidHydroSolutionOn ρ v Ω I =
      (∀ x ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℝ (fun y ↦ ρ y t) x ∧
        DifferentiableAt ℝ (fun s ↦ ρ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ v y t) x ∧
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        deriv (fun s ↦ ρ x s) t + deriv (fun y ↦ ρ y t * v y t) x = 0 ∧
        deriv (fun s ↦ v x s) t + v x t * deriv (fun y ↦ v y t) x -
          deriv (fun y ↦ ρ y t) x = 0) := (rfl)

/-- First complex Riemann invariant `λ₁(x, t) = i v(x, t) / 2 - √(ρ(x, t))`. -/
noncomputable def riemannInvariant₁ (ρ v : ℝ → ℝ → ℝ) (x t : ℝ) : ℂ :=
  Complex.I * (v x t : ℂ) / 2 - (Real.sqrt (ρ x t) : ℂ)

/-- Unfolding identity for `riemannInvariant₁`. -/
theorem riemannInvariant₁_def (ρ v : ℝ → ℝ → ℝ) :
    riemannInvariant₁ ρ v = fun x t ↦ Complex.I * (v x t : ℂ) / 2 - (Real.sqrt (ρ x t) : ℂ) := (rfl)

@[simp, grind =]
lemma riemannInvariant₁_apply (ρ v : ℝ → ℝ → ℝ) (x t : ℝ) :
    riemannInvariant₁ ρ v x t = Complex.I * (v x t : ℂ) / 2 - (Real.sqrt (ρ x t) : ℂ) := (rfl)

/-- Second complex Riemann invariant `λ₂(x, t) = i v(x, t) / 2 + √(ρ(x, t))`. -/
noncomputable def riemannInvariant₂ (ρ v : ℝ → ℝ → ℝ) (x t : ℝ) : ℂ :=
  Complex.I * (v x t : ℂ) / 2 + (Real.sqrt (ρ x t) : ℂ)

/-- Unfolding identity for `riemannInvariant₂`. -/
theorem riemannInvariant₂_def (ρ v : ℝ → ℝ → ℝ) :
    riemannInvariant₂ ρ v = fun x t ↦ Complex.I * (v x t : ℂ) / 2 + (Real.sqrt (ρ x t) : ℂ) := (rfl)

@[simp, grind =]
lemma riemannInvariant₂_apply (ρ v : ℝ → ℝ → ℝ) (x t : ℝ) :
    riemannInvariant₂ ρ v x t = Complex.I * (v x t : ℂ) / 2 + (Real.sqrt (ρ x t) : ℂ) := (rfl)

/-- Sum of the two Riemann invariants: `λ₁ + λ₂ = i v`. -/
theorem riemannInvariant_sum (ρ v : ℝ → ℝ → ℝ) (x t : ℝ) :
    riemannInvariant₁ ρ v x t + riemannInvariant₂ ρ v x t = Complex.I * (v x t : ℂ) := by
  simp only [riemannInvariant₁_apply, riemannInvariant₂_apply]
  ring

/-- Difference of the two Riemann invariants: `λ₂ - λ₁ = 2 √ρ`. -/
theorem riemannInvariant_sub (ρ v : ℝ → ℝ → ℝ) (x t : ℝ) :
    riemannInvariant₂ ρ v x t - riemannInvariant₁ ρ v x t = 2 * (Real.sqrt (ρ x t) : ℂ) := by
  simp only [riemannInvariant₁_apply, riemannInvariant₂_apply]
  ring

/-- Inversion recovering `v` and `ρ` from `(λ₁, λ₂)` when `0 ≤ ρ(x, t)`. -/
theorem riemannInvariant_recover {ρ v : ℝ → ℝ → ℝ} {x t : ℝ} (hρ : 0 ≤ ρ x t) :
    -Complex.I * (riemannInvariant₁ ρ v x t + riemannInvariant₂ ρ v x t) = (v x t : ℂ) ∧
      (1 / 4 : ℂ) * (riemannInvariant₂ ρ v x t - riemannInvariant₁ ρ v x t) ^ 2 = (ρ x t : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [riemannInvariant_sum]
    calc
      -Complex.I * (Complex.I * (v x t : ℂ)) = -(Complex.I * Complex.I) * (v x t : ℂ) := by ring
      _ = (v x t : ℂ) := by simp
  · rw [riemannInvariant_sub]
    have hsq : ((Real.sqrt (ρ x t) : ℂ)) ^ 2 = (ρ x t : ℂ) := by
      exact_mod_cast Real.sq_sqrt hρ
    calc
      (1 / 4 : ℂ) * (2 * (Real.sqrt (ρ x t) : ℂ)) ^ 2 = ((Real.sqrt (ρ x t) : ℂ)) ^ 2 := by ring
      _ = (ρ x t : ℂ) := hsq

/-- Pointwise solution predicate on `Ω × I` for the two-wave Whitham universal system
`∂_t λ₁ = ((3/2) λ₁ + (1/2) λ₂) i ∂_x λ₁` and `∂_t λ₂ = ((3/2) λ₂ + (1/2) λ₁) i ∂_x λ₂`. -/
def IsWhithamTwoWaveOn (lam₁ lam₂ : ℝ → ℝ → ℂ) (Ω I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    DifferentiableAt ℝ (fun y ↦ lam₁ y t) x ∧
    DifferentiableAt ℝ (fun s ↦ lam₁ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ lam₂ y t) x ∧
    DifferentiableAt ℝ (fun s ↦ lam₂ x s) t ∧
    deriv (fun s ↦ lam₁ x s) t =
      ((3 / 2 : ℂ) * lam₁ x t + (1 / 2 : ℂ) * lam₂ x t) * Complex.I *
        deriv (fun y ↦ lam₁ y t) x ∧
    deriv (fun s ↦ lam₂ x s) t =
      ((3 / 2 : ℂ) * lam₂ x t + (1 / 2 : ℂ) * lam₁ x t) * Complex.I *
        deriv (fun y ↦ lam₂ y t) x

/-- Unfolding identity for `IsWhithamTwoWaveOn`. -/
theorem isWhithamTwoWaveOn_def (lam₁ lam₂ : ℝ → ℝ → ℂ) (Ω I : Set ℝ) :
    IsWhithamTwoWaveOn lam₁ lam₂ Ω I =
      (∀ x ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℝ (fun y ↦ lam₁ y t) x ∧
        DifferentiableAt ℝ (fun s ↦ lam₁ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ lam₂ y t) x ∧
        DifferentiableAt ℝ (fun s ↦ lam₂ x s) t ∧
        deriv (fun s ↦ lam₁ x s) t =
          ((3 / 2 : ℂ) * lam₁ x t + (1 / 2 : ℂ) * lam₂ x t) * Complex.I *
            deriv (fun y ↦ lam₁ y t) x ∧
        deriv (fun s ↦ lam₂ x s) t =
          ((3 / 2 : ℂ) * lam₂ x t + (1 / 2 : ℂ) * lam₁ x t) * Complex.I *
            deriv (fun y ↦ lam₂ y t) x) := (rfl)

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {x f' : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ ↦ (f y : ℂ)) (f' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_riemannInvariant₁_space {ρ v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρ : 0 < ρ x t)
    (hρx : DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hvx : DifferentiableAt ℝ (fun y ↦ v y t) x) :
    HasDerivAt (fun y ↦ riemannInvariant₁ ρ v y t)
      (Complex.I * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ) / 2 -
        ((deriv (fun y ↦ ρ y t) x / (2 * Real.sqrt (ρ x t)) : ℝ) : ℂ)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Complex.I * ((v y t : ℝ) : ℂ) / 2)
      (Complex.I * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ) / 2) x :=
    ((hasDerivAt_ofReal_comp hvx.hasDerivAt).const_mul Complex.I).div_const 2
  have h2 : HasDerivAt (fun y : ℝ ↦ (Real.sqrt (ρ y t) : ℂ))
      ((deriv (fun y ↦ ρ y t) x / (2 * Real.sqrt (ρ x t)) : ℝ) : ℂ) x :=
    hasDerivAt_ofReal_comp (hρx.hasDerivAt.sqrt hρ.ne')
  exact h1.sub h2

private lemma hasDerivAt_riemannInvariant₁_time {ρ v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρ : 0 < ρ x t)
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ x s) t)
    (hvt : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    HasDerivAt (fun s ↦ riemannInvariant₁ ρ v x s)
      (Complex.I * ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) / 2 -
        ((deriv (fun s ↦ ρ x s) t / (2 * Real.sqrt (ρ x t)) : ℝ) : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((v x s : ℝ) : ℂ) / 2)
      (Complex.I * ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) / 2) t :=
    ((hasDerivAt_ofReal_comp hvt.hasDerivAt).const_mul Complex.I).div_const 2
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (ρ x s) : ℂ))
      ((deriv (fun s ↦ ρ x s) t / (2 * Real.sqrt (ρ x t)) : ℝ) : ℂ) t :=
    hasDerivAt_ofReal_comp (hρt.hasDerivAt.sqrt hρ.ne')
  exact h1.sub h2

private lemma hasDerivAt_riemannInvariant₂_space {ρ v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρ : 0 < ρ x t)
    (hρx : DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hvx : DifferentiableAt ℝ (fun y ↦ v y t) x) :
    HasDerivAt (fun y ↦ riemannInvariant₂ ρ v y t)
      (Complex.I * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ) / 2 +
        ((deriv (fun y ↦ ρ y t) x / (2 * Real.sqrt (ρ x t)) : ℝ) : ℂ)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Complex.I * ((v y t : ℝ) : ℂ) / 2)
      (Complex.I * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ) / 2) x :=
    ((hasDerivAt_ofReal_comp hvx.hasDerivAt).const_mul Complex.I).div_const 2
  have h2 : HasDerivAt (fun y : ℝ ↦ (Real.sqrt (ρ y t) : ℂ))
      ((deriv (fun y ↦ ρ y t) x / (2 * Real.sqrt (ρ x t)) : ℝ) : ℂ) x :=
    hasDerivAt_ofReal_comp (hρx.hasDerivAt.sqrt hρ.ne')
  exact h1.add h2

private lemma hasDerivAt_riemannInvariant₂_time {ρ v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hρ : 0 < ρ x t)
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ x s) t)
    (hvt : DifferentiableAt ℝ (fun s ↦ v x s) t) :
    HasDerivAt (fun s ↦ riemannInvariant₂ ρ v x s)
      (Complex.I * ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) / 2 +
        ((deriv (fun s ↦ ρ x s) t / (2 * Real.sqrt (ρ x t)) : ℝ) : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((v x s : ℝ) : ℂ) / 2)
      (Complex.I * ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) / 2) t :=
    ((hasDerivAt_ofReal_comp hvt.hasDerivAt).const_mul Complex.I).div_const 2
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (ρ x s) : ℂ))
      ((deriv (fun s ↦ ρ x s) t / (2 * Real.sqrt (ρ x t)) : ℝ) : ℂ) t :=
    hasDerivAt_ofReal_comp (hρt.hasDerivAt.sqrt hρ.ne')
  exact h1.add h2

/-- Pointwise equivalence between the inviscid hydrodynamic system and the two-wave Whitham
Riemann-invariant system for `C^1` fields `(ρ, v)` with strictly positive density `ρ > 0`. -/
theorem inviscidHydro_iff_whithamTwoWave {ρ v : ℝ → ℝ → ℝ} {Ω I : Set ℝ}
    (hρ_pos : ∀ x ∈ Ω, ∀ t ∈ I, 0 < ρ x t)
    (hρx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hρt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ ρ x s) t)
    (hvx : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hvt : ∀ x ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ v x s) t) :
    IsInviscidHydroSolutionOn ρ v Ω I ↔
      IsWhithamTwoWaveOn (riemannInvariant₁ ρ v) (riemannInvariant₂ ρ v) Ω I := by
  constructor
  · intro hinv x hx t ht
    rcases hinv x hx t ht with ⟨_, _, _, _, hρ_eq, hv_eq⟩
    have hρ0 := hρ_pos x hx t ht
    have hs : 0 < Real.sqrt (ρ x t) := Real.sqrt_pos.mpr hρ0
    have hs_ne : (Real.sqrt (ρ x t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hsq : (Real.sqrt (ρ x t) : ℂ) ^ 2 = (ρ x t : ℂ) := by
      exact_mod_cast Real.sq_sqrt hρ0.le
    have hprod_rv : deriv (fun y ↦ ρ y t * v y t) x =
        deriv (fun y ↦ ρ y t) x * v x t + ρ x t * deriv (fun y ↦ v y t) x :=
      ((hρx x hx t ht).hasDerivAt.mul (hvx x hx t ht).hasDerivAt).deriv
    have h1x := hasDerivAt_riemannInvariant₁_space hρ0 (hρx x hx t ht) (hvx x hx t ht)
    have h1t := hasDerivAt_riemannInvariant₁_time hρ0 (hρt x hx t ht) (hvt x hx t ht)
    have h2x := hasDerivAt_riemannInvariant₂_space hρ0 (hρx x hx t ht) (hvx x hx t ht)
    have h2t := hasDerivAt_riemannInvariant₂_time hρ0 (hρt x hx t ht) (hvt x hx t ht)
    refine ⟨h1x.differentiableAt, h1t.differentiableAt,
      h2x.differentiableAt, h2t.differentiableAt, ?_, ?_⟩
    · rw [h1t.deriv, h1x.deriv]
      simp only [riemannInvariant₁_apply, riemannInvariant₂_apply, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hv_c : ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) =
          -(v x t : ℂ) * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ) +
            ((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ) := by
        exact_mod_cast (by linarith : deriv (fun s ↦ v x s) t =
          -v x t * deriv (fun y ↦ v y t) x + deriv (fun y ↦ ρ y t) x)
      have hρ_c : ((deriv (fun s ↦ ρ x s) t : ℝ) : ℂ) =
          -(((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ) * (v x t : ℂ) +
            (ρ x t : ℂ) * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ)) := by
        exact_mod_cast (by linarith : deriv (fun s ↦ ρ x s) t =
          -(deriv (fun y ↦ ρ y t) x * v x t + ρ x t * deriv (fun y ↦ v y t) x))
      rw [hv_c, hρ_c, ← hsq]
      field_simp [hs_ne]
      ring_nf
      simp [Complex.I_sq]
      ring
    · rw [h2t.deriv, h2x.deriv]
      simp only [riemannInvariant₁_apply, riemannInvariant₂_apply, Complex.ofReal_div,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hv_c : ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) =
          -(v x t : ℂ) * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ) +
            ((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ) := by
        exact_mod_cast (by linarith : deriv (fun s ↦ v x s) t =
          -v x t * deriv (fun y ↦ v y t) x + deriv (fun y ↦ ρ y t) x)
      have hρ_c : ((deriv (fun s ↦ ρ x s) t : ℝ) : ℂ) =
          -(((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ) * (v x t : ℂ) +
            (ρ x t : ℂ) * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ)) := by
        exact_mod_cast (by linarith : deriv (fun s ↦ ρ x s) t =
          -(deriv (fun y ↦ ρ y t) x * v x t + ρ x t * deriv (fun y ↦ v y t) x))
      rw [hv_c, hρ_c, ← hsq]
      field_simp [hs_ne]
      ring_nf
      simp [Complex.I_sq]
      ring
  · intro hwh x hx t ht
    rcases hwh x hx t ht with ⟨_, _, _, _, h1_eq, h2_eq⟩
    have hρ0 := hρ_pos x hx t ht
    have hs : 0 < Real.sqrt (ρ x t) := Real.sqrt_pos.mpr hρ0
    have hs_ne : (Real.sqrt (ρ x t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hsq : (Real.sqrt (ρ x t) : ℂ) ^ 2 = (ρ x t : ℂ) := by
      exact_mod_cast Real.sq_sqrt hρ0.le
    have h1x := hasDerivAt_riemannInvariant₁_space hρ0 (hρx x hx t ht) (hvx x hx t ht)
    have h1t := hasDerivAt_riemannInvariant₁_time hρ0 (hρt x hx t ht) (hvt x hx t ht)
    have h2x := hasDerivAt_riemannInvariant₂_space hρ0 (hρx x hx t ht) (hvx x hx t ht)
    have h2t := hasDerivAt_riemannInvariant₂_time hρ0 (hρt x hx t ht) (hvt x hx t ht)
    rw [h1t.deriv, h1x.deriv] at h1_eq
    rw [h2t.deriv, h2x.deriv] at h2_eq
    simp only [riemannInvariant₁_apply, riemannInvariant₂_apply, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at h1_eq h2_eq
    have hsum_c : Complex.I * ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) =
        Complex.I * (-(v x t : ℂ) * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ) +
          ((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ)) := by
      have hadd := congrArg₂ (· + ·) h1_eq h2_eq
      calc
        Complex.I * ((deriv (fun s ↦ v x s) t : ℝ) : ℂ)
          = (Complex.I * ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) / 2 -
              ((deriv (fun s ↦ ρ x s) t : ℝ) : ℂ) / (2 * (Real.sqrt (ρ x t) : ℂ))) +
            (Complex.I * ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) / 2 +
              ((deriv (fun s ↦ ρ x s) t : ℝ) : ℂ) / (2 * (Real.sqrt (ρ x t) : ℂ))) := by ring
        _ = _ := hadd
        _ = Complex.I * (-(v x t : ℂ) * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ) +
              ((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ)) := by
              field_simp [hs_ne]
              ring_nf
              simp [Complex.I_sq]
    have hv_c : ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) =
        -(v x t : ℂ) * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ) +
          ((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero hsum_c
    have hsub_c : ((deriv (fun s ↦ ρ x s) t : ℝ) : ℂ) / (Real.sqrt (ρ x t) : ℂ) =
        -(((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ) * (v x t : ℂ) +
          (ρ x t : ℂ) * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ)) / (Real.sqrt (ρ x t) : ℂ) := by
      have hsub := congrArg₂ (· - ·) h2_eq h1_eq
      calc
        ((deriv (fun s ↦ ρ x s) t : ℝ) : ℂ) / (Real.sqrt (ρ x t) : ℂ)
          = (Complex.I * ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) / 2 +
              ((deriv (fun s ↦ ρ x s) t : ℝ) : ℂ) / (2 * (Real.sqrt (ρ x t) : ℂ))) -
            (Complex.I * ((deriv (fun s ↦ v x s) t : ℝ) : ℂ) / 2 -
              ((deriv (fun s ↦ ρ x s) t : ℝ) : ℂ) / (2 * (Real.sqrt (ρ x t) : ℂ))) := by ring
        _ = _ := hsub
        _ = -(((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ) * (v x t : ℂ) +
              ((Real.sqrt (ρ x t) : ℂ)) ^ 2 * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ)) /
              (Real.sqrt (ρ x t) : ℂ) := by
              field_simp [hs_ne]
              ring_nf
              simp [Complex.I_sq]
              ring
        _ = -(((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ) * (v x t : ℂ) +
              (ρ x t : ℂ) * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ)) / (Real.sqrt (ρ x t) : ℂ) := by
              rw [hsq]
    have hρ_c : ((deriv (fun s ↦ ρ x s) t : ℝ) : ℂ) =
        -(((deriv (fun y ↦ ρ y t) x : ℝ) : ℂ) * (v x t : ℂ) +
          (ρ x t : ℂ) * ((deriv (fun y ↦ v y t) x : ℝ) : ℂ)) :=
      div_left_inj₀ hs_ne |>.mp hsub_c
    have hv_r : deriv (fun s ↦ v x s) t =
        -v x t * deriv (fun y ↦ v y t) x + deriv (fun y ↦ ρ y t) x := by
      exact_mod_cast hv_c
    have hρ_r : deriv (fun s ↦ ρ x s) t =
        -(deriv (fun y ↦ ρ y t) x * v x t + ρ x t * deriv (fun y ↦ v y t) x) := by
      exact_mod_cast hρ_c
    have hprod_rv : deriv (fun y ↦ ρ y t * v y t) x =
        deriv (fun y ↦ ρ y t) x * v x t + ρ x t * deriv (fun y ↦ v y t) x :=
      ((hρx x hx t ht).hasDerivAt.mul (hvx x hx t ht).hasDerivAt).deriv
    refine ⟨hρx x hx t ht, hρt x hx t ht, hvx x hx t ht, hvt x hx t ht, ?_, ?_⟩
    · linarith
    · linarith

/-- Non-constant `(x, t)`-varying positive-density witness for `IsInviscidHydroSolutionOn` and
`IsWhithamTwoWaveOn`: on `ℝ × (0, ∞)`, the self-similar expansion fields `ρ(x, t) = 1 / (t + 1)`
and `v(x, t) = x / (t + 1)` satisfy `0 < ρ`, solve the inviscid hydrodynamic system, and solve the
two-wave Whitham Riemann-invariant equations simultaneously. -/
theorem inviscidHydro_and_whithamTwoWave_nonconst_witness :
    let ρ : ℝ → ℝ → ℝ := fun _ t ↦ 1 / (t + 1)
    let v : ℝ → ℝ → ℝ := fun x t ↦ x / (t + 1)
    (∀ x : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ), 0 < ρ x t) ∧
      IsInviscidHydroSolutionOn ρ v Set.univ (Set.Ioi (0 : ℝ)) ∧
      IsWhithamTwoWaveOn (riemannInvariant₁ ρ v) (riemannInvariant₂ ρ v)
        Set.univ (Set.Ioi (0 : ℝ)) := by
  intro ρ v
  have hρ_pos : ∀ x : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ), 0 < ρ x t := by
    intro _ t (ht : 0 < t)
    dsimp only [ρ]
    positivity
  have hρt_has : ∀ x : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s ↦ ρ x s) (-(1 : ℝ) / (t + 1) ^ 2) t := by
    intro x t (ht : 0 < t)
    have hadd : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hinv := hadd.inv (by positivity : t + 1 ≠ 0)
    refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [ρ, one_div]
    · ring
  have hvx_has : ∀ x : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ v y t) (1 / (t + 1)) x := by
    intro x t _
    have h1 := (hasDerivAt_id x).div_const (t + 1)
    exact h1.congr_deriv (by simp [one_div])
  have hvt_has : ∀ x : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s ↦ v x s) (-x / (t + 1) ^ 2) t := by
    intro x t (ht : 0 < t)
    have hadd : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have h1 := (hadd.inv (by positivity : t + 1 ≠ 0)).const_mul x
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [v, div_eq_mul_inv]
    · ring
  have hinv : IsInviscidHydroSolutionOn ρ v Set.univ (Set.Ioi (0 : ℝ)) := by
    intro x _ t (ht : 0 < t)
    have hρt_d := hρt_has x t ht
    have hvx_d := hvx_has x t ht
    have hvt_d := hvt_has x t ht
    have hprod : deriv (fun y ↦ ρ y t * v y t) x =
        0 * (x / (t + 1)) + (1 / (t + 1)) * (1 / (t + 1)) :=
      ((hasDerivAt_const x (1 / (t + 1))).mul hvx_d).deriv
    refine ⟨differentiableAt_const _, hρt_d.differentiableAt,
      hvx_d.differentiableAt, hvt_d.differentiableAt, ?_, ?_⟩
    · rw [hρt_d.deriv, hprod]
      field_simp
      ring
    · rw [hvt_d.deriv, hvx_d.deriv, deriv_const']
      dsimp only [v]
      field_simp
      ring
  have hwh : IsWhithamTwoWaveOn (riemannInvariant₁ ρ v) (riemannInvariant₂ ρ v)
      Set.univ (Set.Ioi (0 : ℝ)) :=
    (inviscidHydro_iff_whithamTwoWave (fun x _ t ht ↦ hρ_pos x t ht)
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun x _ t ht ↦ (hρt_has x t ht).differentiableAt)
      (fun x _ t ht ↦ (hvx_has x t ht).differentiableAt)
      (fun x _ t ht ↦ (hvt_has x t ht).differentiableAt)).mp hinv
  exact ⟨hρ_pos, hinv, hwh⟩

/-- Active-domain non-vacuity witness: any constant positive density `ρ₀ > 0` and uniform velocity
`v₀` simultaneously satisfy `IsInviscidHydroSolutionOn` and `IsWhithamTwoWaveOn`. -/
theorem const_witness_inviscidHydro_and_whithamTwoWave {ρ₀ v₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    IsInviscidHydroSolutionOn (fun _ _ ↦ ρ₀) (fun _ _ ↦ v₀) Set.univ Set.univ ∧
      IsWhithamTwoWaveOn
        (riemannInvariant₁ (fun _ _ ↦ ρ₀) (fun _ _ ↦ v₀))
        (riemannInvariant₂ (fun _ _ ↦ ρ₀) (fun _ _ ↦ v₀)) Set.univ Set.univ := by
  have hinv : IsInviscidHydroSolutionOn (fun _ _ ↦ ρ₀) (fun _ _ ↦ v₀) Set.univ Set.univ := by
    intro x _ t _
    refine ⟨differentiableAt_const _, differentiableAt_const _,
      differentiableAt_const _, differentiableAt_const _, ?_, ?_⟩ <;> simp
  refine ⟨hinv, (inviscidHydro_iff_whithamTwoWave (fun _ _ _ _ ↦ hρ₀)
    (fun _ _ _ _ ↦ differentiableAt_const _) (fun _ _ _ _ ↦ differentiableAt_const _)
    (fun _ _ _ _ ↦ differentiableAt_const _) (fun _ _ _ _ ↦ differentiableAt_const _)).mp hinv⟩

end RiemannInvariants

end Papers.arxiv_2307_09030
