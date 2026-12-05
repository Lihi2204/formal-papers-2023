module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher, William Rundell,
   "Nonlinearity parameter imaging in the frequency domain", arXiv:2303.09796,
   https://arxiv.org/abs/2303.09796. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.Wave.SphericalMean
public import PaperLib.Geometry.SmoothBoundary.Basic

/-!
# Core Definitions for Frequency-Domain Nonlinearity Parameter Imaging

This module defines the core mathematical objects of Kaltenbacher & Rundell (`arXiv:2303.09796`,
"Nonlinearity parameter imaging in the frequency domain"):

1. Physical and boundary attenuation parameters for the Westervelt equation in the frequency domain
   (`WesterveltParams`, `BoundaryImpedanceParams`, Eqns. (1)–(6)).
2. Multiharmonic quadratic coupling operators `tildeB` and `helmholtzNonlinearCoupling` in both
   the full infinite-harmonic regime `(a)` (`M = ∞`) and the truncated regime `(b)`
   (Eqns. (3), (4), (15)).
3. Weak-form elliptic/damping/mass operators `WeakHelmholtzOperators`, the all-at-once forward
   operator `allAtOnceForward`, the differential range-invariance map `rangeInvarianceMap`,
   the weighted Hilbert sequence space `ℓ²_w(ℕ; Q)` (`w_m = (m + 1)⁻²`), the constant-parameter
   penalty projection `harmonicPenaltyOp`, and the regularized frozen Newton functional
   `frozenNewtonObjective` (Eqns. (14)–(20)).
4. Homogeneous Helmholtz solutions, boundary flux moments, disjoint ball inclusions, and the
   Bessel mean-value factor for Section 2 (`lem:discs`, Eqns. (7)–(13)).

Harmonic indices are 0-indexed in Lean (`m : ℕ` corresponds to the `(m + 1)`-st harmonic
`m + 1 ≥ 1` in the paper).
-/

open scoped ComplexConjugate

namespace Papers.arxiv_2303_09796

public section

/-! ### 1. Westervelt Parameters and Wavenumbers (Section 1, Eqns. (1)–(6)) -/

/-- Physical parameters for the time-periodic Westervelt equation
`p_tt - c² Δp - b Δp_t = η (p²)ₜₜ + h` at fundamental angular frequency `ω > 0`. -/
structure WesterveltParams where
  /-- Speed of sound `c > 0`. -/
  c : ℝ
  /-- Sound diffusivity `b ≥ 0`. -/
  b : ℝ
  /-- Fundamental angular frequency `ω > 0`. -/
  ω : ℝ
  /-- Known background nonlinearity amplitude `η₀` for piecewise constant inclusions. -/
  η₀ : ℝ
  hc : 0 < c
  hb : 0 ≤ b
  hω : 0 < ω

/-- Complex wavenumber `κ = ω / √(c² + i ω b)` in the damped multiharmonic system (Eq. (4)). -/
noncomputable def WesterveltParams.complexWaveNumber (p : WesterveltParams) : ℂ :=
  (p.ω : ℂ) / Complex.sqrt ((p.c : ℂ) ^ 2 + Complex.I * (p.ω : ℂ) * (p.b : ℂ))

theorem WesterveltParams.complexWaveNumber_def (p : WesterveltParams) :
    p.complexWaveNumber =
      (p.ω : ℂ) / Complex.sqrt ((p.c : ℂ) ^ 2 + Complex.I * (p.ω : ℂ) * (p.b : ℂ)) := by
  simp [WesterveltParams.complexWaveNumber]

/-- Real second-harmonic wavenumber `κ̃ = 2 ω / c` in the boundary-attenuated regime (Eq. (7)). -/
noncomputable def WesterveltParams.realWaveNumber (p : WesterveltParams) : ℝ :=
  2 * p.ω / p.c

theorem WesterveltParams.realWaveNumber_def (p : WesterveltParams) :
    p.realWaveNumber = 2 * p.ω / p.c := by
  simp [WesterveltParams.realWaveNumber]

theorem WesterveltParams.realWaveNumber_pos (p : WesterveltParams) : 0 < p.realWaveNumber := by
  rw [WesterveltParams.realWaveNumber_def]
  have hc := p.hc
  have hω := p.hω
  positivity

/-- Absorbing impedance boundary parameters `β, γ ≥ 0` in
`∂_ν p̂_m + (i m ω β + γ) p̂_m = 0` on `∂Ω` (Eq. (5)). -/
structure BoundaryImpedanceParams where
  /-- First-order absorbing boundary damping parameter `β ≥ 0`. -/
  β : ℝ
  /-- Zero-order boundary impedance parameter `γ ≥ 0`. -/
  γ : ℝ
  hβ : 0 ≤ β
  hγ : 0 ≤ γ

/-! ### 2. Multiharmonic Quadratic Coupling Operators (Eqns. (3), (4), (15)) -/

/-- Coupling mode in Eq. (15): `full` corresponds to `(a)` (`M = ∞`, full equivalence to the
time-periodic Westervelt equation), and `truncated` corresponds to `(b)` (lower-triangular sum). -/
inductive MultiharmonicMode where
  | full
  | truncated
  deriving DecidableEq, Repr

/-- Continuous algebraic operations on a complex state space `V` (modeling `H²(Ω; ℂ) ↪ L∞(Ω; ℂ)`)
and parameter-to-target multiplier space `Q →L[ℂ] W` (modeling `L²(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)`). -/
structure MultiharmonicCouplingSetup (Q V W : Type*)
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  /-- Pointwise multiplication in the state space `V` (`H²(Ω) × H²(Ω) → H²(Ω)`). -/
  mulV : V →L[ℂ] V →L[ℂ] V
  /-- Complex conjugation in the state space `V` (`ℝ`-linear). -/
  conjV : V →L[ℝ] V
  /-- Embedding of a state element `v ∈ V` as a multiplication operator `Q →L[ℂ] W`. -/
  multOp : V →L[ℂ] (Q →L[ℂ] W)
  /-- Norm bound `‖conjV v‖ ≤ ‖v‖`. -/
  norm_conjV_le : ∀ v : V, ‖conjV v‖ ≤ ‖v‖

/-- Truncated (lower-triangular) multiharmonic quadratic combination
`B̃_m^{(b)}(c) = (1/4) ∑_{l < m} c_l * c_{m - 1 - l}` at 0-based harmonic index `m`
(representing harmonic `m + 1`). -/
noncomputable def tildeBTruncated {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (setup : MultiharmonicCouplingSetup Q V W) (p : ℕ → V) (m : ℕ) : V :=
  ((1 / 4 : ℂ)) • ∑ l ∈ Finset.range m, setup.mulV (p l) (p (m - 1 - l))

theorem tildeBTruncated_def {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (setup : MultiharmonicCouplingSetup Q V W) (p : ℕ → V) (m : ℕ) :
    tildeBTruncated setup p m =
      ((1 / 4 : ℂ)) • ∑ l ∈ Finset.range m, setup.mulV (p l) (p (m - 1 - l)) := by
  simp [tildeBTruncated]

/-- Full multiharmonic quadratic combination `B̃_m(c)` in Eq. (15) for mode `(a)` (`full`) or
mode `(b)` (`truncated`) at 0-based harmonic index `m` (harmonic `m + 1`). -/
noncomputable def tildeB {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (p : ℕ → V) (m : ℕ) : V :=
  match mode with
  | .truncated => tildeBTruncated setup p m
  | .full =>
    tildeBTruncated setup p m +
      ((1 / 2 : ℂ)) • ∑' r : ℕ, setup.mulV (setup.conjV (p r)) (p (r + m + 1))

theorem tildeB_truncated {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (setup : MultiharmonicCouplingSetup Q V W) (p : ℕ → V) (m : ℕ) :
    tildeB setup .truncated p m = tildeBTruncated setup p m := by
  simp [tildeB]

theorem tildeB_full {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (setup : MultiharmonicCouplingSetup Q V W) (p : ℕ → V) (m : ℕ) :
    tildeB setup .full p m =
      tildeBTruncated setup p m +
        ((1 / 2 : ℂ)) • ∑' r : ℕ, setup.mulV (setup.conjV (p r)) (p (r + m + 1)) := by
  simp [tildeB]

/-- Directional derivative of `tildeBTruncated` at `p₀` in direction `dp`. -/
noncomputable def dTildeBTruncated {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (setup : MultiharmonicCouplingSetup Q V W) (p₀ dp : ℕ → V) (m : ℕ) : V :=
  ((1 / 4 : ℂ)) • ∑ l ∈ Finset.range m,
    (setup.mulV (dp l) (p₀ (m - 1 - l)) + setup.mulV (p₀ l) (dp (m - 1 - l)))

theorem dTildeBTruncated_def {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (setup : MultiharmonicCouplingSetup Q V W) (p₀ dp : ℕ → V) (m : ℕ) :
    dTildeBTruncated setup p₀ dp m =
      ((1 / 4 : ℂ)) • ∑ l ∈ Finset.range m,
        (setup.mulV (dp l) (p₀ (m - 1 - l)) + setup.mulV (p₀ l) (dp (m - 1 - l))) := by
  simp [dTildeBTruncated]

/-- Directional derivative of `tildeB` at `p₀` in direction `dp` (for Eq. line 360). -/
noncomputable def dTildeB {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (p₀ dp : ℕ → V) (m : ℕ) : V :=
  match mode with
  | .truncated => dTildeBTruncated setup p₀ dp m
  | .full =>
    dTildeBTruncated setup p₀ dp m +
      ((1 / 2 : ℂ)) • ∑' r : ℕ,
        (setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1)) +
          setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1)))

theorem dTildeB_truncated {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (setup : MultiharmonicCouplingSetup Q V W) (p₀ dp : ℕ → V) (m : ℕ) :
    dTildeB setup .truncated p₀ dp m = dTildeBTruncated setup p₀ dp m := by
  simp [dTildeB]

theorem dTildeB_full {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (setup : MultiharmonicCouplingSetup Q V W) (p₀ dp : ℕ → V) (m : ℕ) :
    dTildeB setup .full p₀ dp m =
      dTildeBTruncated setup p₀ dp m +
        ((1 / 2 : ℂ)) • ∑' r : ℕ,
          (setup.mulV (setup.conjV (dp r)) (p₀ (r + m + 1)) +
            setup.mulV (setup.conjV (p₀ r)) (dp (r + m + 1))) := by
  simp [dTildeB]

/-- Multiplication operator `B_m(p̂) = (m + 1)² ω² multOp (B̃_m(p̂)) : Q →L[ℂ] W` in Eq. (15). -/
noncomputable def helmholtzNonlinearCoupling {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p : ℕ → V) (m : ℕ) : Q →L[ℂ] W :=
  ((((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2)) • setup.multOp (tildeB setup mode p m)

theorem helmholtzNonlinearCoupling_def {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p : ℕ → V) (m : ℕ) :
    helmholtzNonlinearCoupling params setup mode p m =
      ((((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2)) • setup.multOp (tildeB setup mode p m) := by
  simp [helmholtzNonlinearCoupling]

/-- Fréchet derivative `dB_m(p̂₀)(dp) : Q →L[ℂ] W` of `p̂ ↦ B_m(p̂)` at `p̂₀` in direction `dp`. -/
noncomputable def helmholtzNonlinearCouplingDeriv {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ dp : ℕ → V) (m : ℕ) : Q →L[ℂ] W :=
  ((((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2)) • setup.multOp (dTildeB setup mode p₀ dp m)

theorem helmholtzNonlinearCouplingDeriv_def {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ dp : ℕ → V) (m : ℕ) :
    helmholtzNonlinearCouplingDeriv params setup mode p₀ dp m =
      ((((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2)) •
        setup.multOp (dTildeB setup mode p₀ dp m) := by
  simp [helmholtzNonlinearCouplingDeriv]

/-! ### 3. Weak-Form Operators, All-at-Once System, Range Invariance & Penalization -/

/-- Weak-form elliptic, damping, mass, and observation operators `(𝒜, 𝒟, ℳ, C_m)`
of Eqns. (14)–(15). -/
structure WeakHelmholtzOperators (V W Y : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  /-- Stiffness / Laplacian-impedance operator `𝒜 : V →L[ℂ] W`. -/
  opA : V →L[ℂ] W
  /-- Damping operator `𝒟 : V →L[ℂ] W`. -/
  opD : V →L[ℂ] W
  /-- Mass / boundary-mass operator `ℳ : V →L[ℂ] W`. -/
  opM : V →L[ℂ] W
  /-- Boundary trace observation operator `C_m : V →L[ℂ] Y` at 0-based harmonic index `m`. -/
  obs : ℕ → (V →L[ℂ] Y)

/-- Linear Helmholtz diagonal operator
`D_m = -(m + 1)² ω² ℳ + c² 𝒜 + i (m + 1) ω 𝒟 : V →L[ℂ] W` in Eq. (15). -/
noncomputable def WeakHelmholtzOperators.diagOp {V W Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams) (m : ℕ) : V →L[ℂ] W :=
  (-(((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2)) • ops.opM +
    ((params.c : ℂ) ^ 2) • ops.opA +
    (Complex.I * (m + 1 : ℂ) * (params.ω : ℂ)) • ops.opD

theorem WeakHelmholtzOperators.diagOp_def {V W Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams) (m : ℕ) :
    ops.diagOp params m =
      (-(((m + 1 : ℂ) ^ 2) * (params.ω : ℂ) ^ 2)) • ops.opM +
        ((params.c : ℂ) ^ 2) • ops.opA +
        (Complex.I * (m + 1 : ℂ) * (params.ω : ℂ)) • ops.opD := by
  simp [WeakHelmholtzOperators.diagOp]

/-- Component `G_m(η⃗, p̂) = D_m p̂_m + B_m(p̂) η_m` of the all-at-once model operator
(Eq. (14)). -/
noncomputable def modelComponent {Q V W Y : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η : ℕ → Q) (p : ℕ → V) (m : ℕ) : W :=
  ops.diagOp params m (p m) + helmholtzNonlinearCoupling params setup mode p m (η m)

theorem modelComponent_def {Q V W Y : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η : ℕ → Q) (p : ℕ → V) (m : ℕ) :
    modelComponent ops params setup mode η p m =
      ops.diagOp params m (p m) + helmholtzNonlinearCoupling params setup mode p m (η m) := by
  simp [modelComponent]

/-- Linearized model component `G_m'(η⃗₀, p̂₀)(dη⃗, dp̂)` (Eq. line 360). -/
noncomputable def modelComponentDeriv {Q V W Y : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η₀ : ℕ → Q) (p₀ : ℕ → V) (dη : ℕ → Q) (dp : ℕ → V) (m : ℕ) : W :=
  ops.diagOp params m (dp m) +
    helmholtzNonlinearCouplingDeriv params setup mode p₀ dp m (η₀ m) +
    helmholtzNonlinearCoupling params setup mode p₀ m (dη m)

theorem modelComponentDeriv_def {Q V W Y : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η₀ : ℕ → Q) (p₀ : ℕ → V) (dη : ℕ → Q) (dp : ℕ → V) (m : ℕ) :
    modelComponentDeriv ops params setup mode η₀ p₀ dη dp m =
      ops.diagOp params m (dp m) +
        helmholtzNonlinearCouplingDeriv params setup mode p₀ dp m (η₀ m) +
        helmholtzNonlinearCoupling params setup mode p₀ m (dη m) := by
  simp [modelComponentDeriv]

/-- All-at-once forward operator `F(η⃗, p̂) = ((G_m(η⃗, p̂))_m, (C_m p̂_m)_m)` (Eq. (17)). -/
noncomputable def allAtOnceForward {Q V W Y : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η : ℕ → Q) (p : ℕ → V) : (ℕ → W) × (ℕ → Y) :=
  (fun m ↦ modelComponent ops params setup mode η p m, fun m ↦ ops.obs m (p m))

theorem allAtOnceForward_def {Q V W Y : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η : ℕ → Q) (p : ℕ → V) :
    allAtOnceForward ops params setup mode η p =
      (fun m ↦ modelComponent ops params setup mode η p m, fun m ↦ ops.obs m (p m)) := by
  simp [allAtOnceForward]

/-- Linearized all-at-once forward operator `F'(η⃗₀, p̂₀)(dη⃗, dp̂)` (Eq. (17) & line 360). -/
noncomputable def allAtOnceForwardDeriv {Q V W Y : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η₀ : ℕ → Q) (p₀ : ℕ → V) (dη : ℕ → Q) (dp : ℕ → V) : (ℕ → W) × (ℕ → Y) :=
  (fun m ↦ modelComponentDeriv ops params setup mode η₀ p₀ dη dp m,
    fun m ↦ ops.obs m (dp m))

theorem allAtOnceForwardDeriv_def {Q V W Y : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V W Y) (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup Q V W) (mode : MultiharmonicMode)
    (η₀ : ℕ → Q) (p₀ : ℕ → V) (dη : ℕ → Q) (dp : ℕ → V) :
    allAtOnceForwardDeriv ops params setup mode η₀ p₀ dη dp =
      (fun m ↦ modelComponentDeriv ops params setup mode η₀ p₀ dη dp m,
        fun m ↦ ops.obs m (dp m)) := by
  simp [allAtOnceForwardDeriv]

/-- Differential range-invariance map `r(η⃗, p̂) = (r^{η⃗}(η⃗, p̂), r^{p̂}(η⃗, p̂))` given right
inverses `B0Inv m` of `B_m(p̂₀)` (Eq. lines 366–371). -/
noncomputable def rangeInvarianceMap {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : ℕ → V) (B0Inv : ℕ → (W →L[ℂ] Q))
    (η₀ : ℕ → Q) (η : ℕ → Q) (p : ℕ → V) : (ℕ → Q) × (ℕ → V) :=
  (fun m ↦
      η m - η₀ m +
        B0Inv m
          ((helmholtzNonlinearCoupling params setup mode p m -
              helmholtzNonlinearCoupling params setup mode p₀ m) (η m) -
            helmholtzNonlinearCouplingDeriv params setup mode p₀
              (fun k ↦ p k - p₀ k) m (η₀ m)),
    fun m ↦ p m - p₀ m)

theorem rangeInvarianceMap_def {Q V W : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (params : WesterveltParams) (setup : MultiharmonicCouplingSetup Q V W)
    (mode : MultiharmonicMode) (p₀ : ℕ → V) (B0Inv : ℕ → (W →L[ℂ] Q))
    (η₀ : ℕ → Q) (η : ℕ → Q) (p : ℕ → V) :
    rangeInvarianceMap params setup mode p₀ B0Inv η₀ η p =
      (fun m ↦
          η m - η₀ m +
            B0Inv m
              ((helmholtzNonlinearCoupling params setup mode p m -
                  helmholtzNonlinearCoupling params setup mode p₀ m) (η m) -
                helmholtzNonlinearCouplingDeriv params setup mode p₀
                  (fun k ↦ p k - p₀ k) m (η₀ m)),
        fun m ↦ p m - p₀ m) := by
  simp [rangeInvarianceMap]

/-- Weight `w_m = (m + 1)⁻²` for the weighted sequence space `ℓ²_w(ℕ; Q)` (line 400). -/
noncomputable def harmonicWeight (m : ℕ) : ℝ :=
  (((m + 1 : ℝ)) ^ 2)⁻¹

theorem harmonicWeight_def (m : ℕ) : harmonicWeight m = (((m + 1 : ℝ)) ^ 2)⁻¹ := by
  simp [harmonicWeight]

theorem harmonicWeight_pos (m : ℕ) : 0 < harmonicWeight m := by
  rw [harmonicWeight_def]
  positivity

/-- Penalty operator `(P η⃗)_m = η_m - (∑_{n=0}^{M-1} w_n η_n) / (∑_{n=0}^{M-1} w_n)` for finite
truncation `M ≥ 1` (Eq. line 397). -/
noncomputable def finiteHarmonicPenalty {Q : Type*} [NormedAddCommGroup Q] [Module ℝ Q]
    (M : ℕ) (η : ℕ → Q) (m : ℕ) : Q :=
  η m -
    ((∑ n ∈ Finset.range M, harmonicWeight n)⁻¹) •
      ∑ n ∈ Finset.range M, harmonicWeight n • η n

theorem finiteHarmonicPenalty_def {Q : Type*} [NormedAddCommGroup Q] [Module ℝ Q]
    (M : ℕ) (η : ℕ → Q) (m : ℕ) :
    finiteHarmonicPenalty M η m =
      η m -
        ((∑ n ∈ Finset.range M, harmonicWeight n)⁻¹) •
          ∑ n ∈ Finset.range M, harmonicWeight n • η n := by
  simp [finiteHarmonicPenalty]

/-- Infinite-horizon penalty operator `(P η⃗)_m = η_m - (∑' n, w_n η_n) / (∑' n, w_n)` for
`M = ∞` in `ℓ²_w(ℕ; Q)` (Eq. line 397). -/
noncomputable def infHarmonicPenalty {Q : Type*} [NormedAddCommGroup Q] [Module ℝ Q]
    (η : ℕ → Q) (m : ℕ) : Q :=
  η m - ((∑' n : ℕ, harmonicWeight n)⁻¹) • ∑' n : ℕ, harmonicWeight n • η n

theorem infHarmonicPenalty_def {Q : Type*} [NormedAddCommGroup Q] [Module ℝ Q]
    (η : ℕ → Q) (m : ℕ) :
    infHarmonicPenalty η m =
      η m - ((∑' n : ℕ, harmonicWeight n)⁻¹) • ∑' n : ℕ, harmonicWeight n • η n := by
  simp [infHarmonicPenalty]

/-- Regularized frozen Newton objective functional at iterate `x_n` with regularization parameter
`α_n > 0` and noisy right-hand side `h^δ` (Eq. (20)):
`J_n(x) = ‖F'(x₀)(x - x_n) + F(x_n) - h^δ‖² + α_n ‖x - x₀‖² + ‖P x‖²`. -/
noncomputable def frozenNewtonObjective {X Y Z : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    (DF₀ : X → Y) (Fx_n h_delta : Y) (x₀ x_n : X) (P : X → Z) (α : ℝ) (x : X) : ℝ :=
  ‖DF₀ (x - x_n) + Fx_n - h_delta‖ ^ 2 + α * ‖x - x₀‖ ^ 2 + ‖P x‖ ^ 2

@[simp]
theorem frozenNewtonObjective_apply {X Y Z : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup Z]
    (DF₀ : X → Y) (Fx_n h_delta : Y) (x₀ x_n : X) (P : X → Z) (α : ℝ) (x : X) :
    frozenNewtonObjective DF₀ Fx_n h_delta x₀ x_n P α x =
      ‖DF₀ (x - x_n) + Fx_n - h_delta‖ ^ 2 + α * ‖x - x₀‖ ^ 2 + ‖P x‖ ^ 2 := by
  simp [frozenNewtonObjective]

/-! ### 4. Homogeneous Helmholtz Solutions, Flux Moments & Disjoint Balls (Section 2) -/

/-- Outward normal derivative `∂_ν u(x) = Du(x)(ν_out(x))` of a complex-valued function `u` on a
compact smooth-boundary domain `Ω ⊆ ℝ^d`. -/
noncomputable def normalDerivComplex {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  fderiv ℝ u x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)

theorem normalDerivComplex_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    normalDerivComplex Ω u x = fderiv ℝ u x (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) := by
  simp [normalDerivComplex]

/-- Predicate stating that `w : ℝ^d → ℂ` is `C²` on `U` and solves the homogeneous Helmholtz
equation `Δw + κ² w = 0` on `U` (Eq. line 167). -/
def IsHelmholtzHomogeneous {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ContDiffOn ℝ 2 w U ∧ ∀ x ∈ U, Laplacian.laplacian w x + (κ : ℂ) ^ 2 * w x = 0

theorem isHelmholtzHomogeneous_iff {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℂ) :
    IsHelmholtzHomogeneous U κ w ↔
      ContDiffOn ℝ 2 w U ∧ ∀ x ∈ U, Laplacian.laplacian w x + (κ : ℂ) ^ 2 * w x = 0 := by
  simp [IsHelmholtzHomogeneous]

/-- Boundary flux moment `∫_{∂Ω} ∂_ν u · (∂_ν w + i κ w) ds` of Eq. (11). -/
noncomputable def helmholtzFluxMoment {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (u w : EuclideanSpace ℝ (Fin d) → ℂ) : ℂ :=
  ∫ x, normalDerivComplex Ω u x * (normalDerivComplex Ω w x + Complex.I * (κ : ℂ) * w x)
    ∂TauCeti.PDE.surfaceMeasure Ω

theorem helmholtzFluxMoment_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ : ℝ)
    (u w : EuclideanSpace ℝ (Fin d) → ℂ) :
    helmholtzFluxMoment Ω κ u w =
      ∫ x, normalDerivComplex Ω u x * (normalDerivComplex Ω w x + Complex.I * (κ : ℂ) * w x)
        ∂TauCeti.PDE.surfaceMeasure Ω := by
  simp [helmholtzFluxMoment]

/-- Regularized Bessel mean-value factor
`Λ_{d/2}(z) = Γ(d/2 + 1) ∑_{j=0}^∞ (-1)^j (z/2)^{2j} / (j! Γ(j + d/2 + 1))`
which equals `Γ(d/2 + 1) J_{d/2}(z) / (z/2)^{d/2}` for `z ≠ 0` and `1` at `z = 0` (Eq. (12)). -/
noncomputable def helmholtzMeanValueFactor (d : ℕ) (z : ℝ) : ℝ :=
  Real.Gamma ((d : ℝ) / 2 + 1) *
    ∑' j : ℕ, (-1 : ℝ) ^ j * (z / 2) ^ (2 * j) /
      ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + (d : ℝ) / 2 + 1))

theorem helmholtzMeanValueFactor_def (d : ℕ) (z : ℝ) :
    helmholtzMeanValueFactor d z =
      Real.Gamma ((d : ℝ) / 2 + 1) *
        ∑' j : ℕ, (-1 : ℝ) ^ j * (z / 2) ^ (2 * j) /
          ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + (d : ℝ) / 2 + 1)) := by
  simp [helmholtzMeanValueFactor]

/-- Finite collection of pairwise disjoint open balls `B_{r_k}(S_k)` contained in `interior Ω`,
representing the multi-disc/ball inclusion `D = ⋃_{k=1}^n B_{r_k}(S_k)` in Lemma 2.1. -/
structure DisjointBallUnion (d n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) where
  /-- Ball centers `S_k ∈ Ω`. -/
  center : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Ball radii `r_k > 0`. -/
  radius : Fin n → ℝ
  radius_pos : ∀ k : Fin n, 0 < radius k
  closedBall_subset : ∀ k : Fin n, Metric.closedBall (center k) (radius k) ⊆ interior Ω
  pairwise_disjoint : Pairwise (fun i j : Fin n ↦
    Disjoint (Metric.ball (center i) (radius i)) (Metric.ball (center j) (radius j)))

/-- Union `D = ⋃_{k=1}^n B_{r_k}(S_k)` of the balls in `DisjointBallUnion`. -/
noncomputable def DisjointBallUnion.toSet {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (B : DisjointBallUnion d n Ω) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ k : Fin n, Metric.ball (B.center k) (B.radius k)

theorem DisjointBallUnion.toSet_def {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (B : DisjointBallUnion d n Ω) :
    B.toSet = ⋃ k : Fin n, Metric.ball (B.center k) (B.radius k) := by
  simp [DisjointBallUnion.toSet]

/-- Equivalent point-source weight
`λ_k = κ̃² f₀ |B_{r_k}(S_k)| Λ_{d/2}(κ̃ r_k)`
associated with the `k`-th ball in Lemma 2.1 (Eqns. (11)–(12)). -/
noncomputable def DisjointBallUnion.equivPointWeight {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (B : DisjointBallUnion d n Ω)
    (κ : ℝ) (f₀ : ℂ) (k : Fin n) : ℂ :=
  (κ : ℂ) ^ 2 * f₀ *
    ((MeasureTheory.volume.real (Metric.ball (B.center k) (B.radius k)) : ℝ) : ℂ) *
    (helmholtzMeanValueFactor d (κ * B.radius k) : ℂ)

theorem DisjointBallUnion.equivPointWeight_def {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (B : DisjointBallUnion d n Ω)
    (κ : ℝ) (f₀ : ℂ) (k : Fin n) :
    B.equivPointWeight κ f₀ k =
      (κ : ℂ) ^ 2 * f₀ *
        ((MeasureTheory.volume.real (Metric.ball (B.center k) (B.radius k)) : ℝ) : ℂ) *
        (helmholtzMeanValueFactor d (κ * B.radius k) : ℂ) := by
  simp [DisjointBallUnion.equivPointWeight]

/-- Slepian's asymptotic conditioning exponent
`γ(α) = log((√2 + √(1 + cos α)) / (√2 - √(1 + cos α)))` for partial boundary angle `α ∈ (0, 2π)`
(Eq. (13)). -/
noncomputable def slepianConditionExponent (α : ℝ) : ℝ :=
  Real.log ((Real.sqrt 2 + Real.sqrt (1 + Real.cos α)) /
    (Real.sqrt 2 - Real.sqrt (1 + Real.cos α)))

theorem slepianConditionExponent_def (α : ℝ) :
    slepianConditionExponent α =
      Real.log ((Real.sqrt 2 + Real.sqrt (1 + Real.cos α)) /
        (Real.sqrt 2 - Real.sqrt (1 + Real.cos α))) := by
  simp [slepianConditionExponent]

end

end Papers.arxiv_2303_09796
