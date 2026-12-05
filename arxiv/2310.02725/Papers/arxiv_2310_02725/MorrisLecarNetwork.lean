module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Nicks, Robert Allen, Stephen
   Coombes, "Insights into oscillator network dynamics using a phase-isostable framework",
   arXiv:2310.02725v1, https://arxiv.org/abs/2310.02725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2310_02725.MorrisLecarModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diffusively Coupled Morris–Lecar Networks and Planar Coordinate Obstruction

Diffusive voltage coupling for networks of planar Morris–Lecar neurons, exact partial Jacobians
and vanishing second Fréchet derivatives, voltage-component reduction and zero-lag diffusive
identities for the six unaveraged phase-isostable interaction kernels, transport bridges to the
general `Papers.«arxiv-2310.02725»` framework on `EuclideanSpace ℝ (Fin 2)`, and the planar
self-intersection obstruction for constant-isostable phase-locked trajectories.

## Main declarations

- `Papers.«arxiv-2310.02725».MorrisLecar.voltageCoupling`, `voltageMatrixE00`,
  `voltageCouplingJ1`, `voltageCouplingJ2`, `voltageCouplingTotalDeriv`,
  `hasFDerivAt_voltageCoupling_fst`, `hasFDerivAt_voltageCoupling_snd`,
  `hasFDerivAt_voltageCoupling`, `hasFDerivAt_fderiv_voltageCoupling_fst`,
  `hasFDerivAt_fderiv_voltageCoupling_snd`, `hasFDerivAt_fderiv_voltageCoupling`: diffusive
  voltage coupling $G(x, y) = (v_y - v_x, 0)$, constant partial Jacobians $J_1 = -E_{00}$ and
  $J_2 = E_{00}$, and identically vanishing partial and joint second Fréchet derivatives.
- `Papers.«arxiv-2310.02725».MorrisLecar.morrisLecarNetworkRHS`, `morrisLecarNetworkRHS_sync`,
  `morrisLecarNetworkRHS_globalCoupling_zero`: full coupled Morris–Lecar network vector field,
  synchronous reduction to single-node dynamics, and mean-field voltage coupling under
  `globalCoupling`.
- `Papers.«arxiv-2310.02725».MorrisLecar.mlInteractionH1` .. `mlInteractionH6`,
  `mlInteractionH1_eq` .. `mlInteractionH6_eq`, `mlInteractionH1_self`, `mlInteractionH4_self`,
  `mlInteractionH2_self`, `mlInteractionH5_self`: the six unaveraged Morris–Lecar interaction
  kernels, their reduction to voltage components alone, and diagonal diffusive identities.
- `Papers.«arxiv-2310.02725».MorrisLecar.voltageCouplingJ1Euclidean`,
  `voltageCouplingJ2Euclidean`, `morrisLecarNetworkRHS_eq_coupledNetworkRHS`,
  `mlInteractionH1_eq_interactionH1` .. `mlInteractionH6_eq_interactionH6`,
  `morrisLecar_diffusive_averagedInteractions_zero`: bridges identifying the planar Morris–Lecar
  network vector field, unaveraged kernels, and zero-lag averaged diffusive identities with
  `coupledNetworkRHS`, `interactionH1` .. `interactionH6`, and
  `diffusive_averagedInteractions_zero` on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.«arxiv-2310.02725».MorrisLecar.phaseIsostableChart_injOn`, `isostableCurve_injOn`,
  `constantIsostableOrbit_injOn`, `isPhaseLockedState_hasDerivAt_orbit`,
  `not_exists_constantIsostableOrbit_of_selfIntersection`, `figureEightOrbit`,
  `figureEightOrbit_not_constantIsostable`: injectivity of constant-isostable curves and
  phase-locked node orbits over one period, impossibility of self-intersecting planar
  constant-isostable orbits, and a concrete figure-eight witness.

## Source correspondence

Corresponds to `PINetworks.tex` (`arXiv:2310.02725v1`):
- Section 5 (`\label{sec:ML}`): diffusive voltage coupling $G(x_i, x_j) = (v_j - v_i, 0)^\top$
  and $w_{ij} = 1 / N$ in `\label{eq:fullnetwork}`, voltage-component formulas for
  `\label{eqs:hs}` (`\label{eq:h1}`, `\label{eq:h4}`, `\label{eq:h5}`, `\label{eq:h6}`), and
  zero-lag diffusive identities for `\label{eq:Hk}` (`\label{fig:MLfuncs}`).
- Section 5.1 Remarks (`\label{fig:MLtrajpd}`): planar phase-isostable coordinate uniqueness on
  $\mathcal{B}(\gamma)$, constant-isostable node orbits of `\label{eqs:piaveraged}`, and the
  obstruction preventing self-intersecting planar periodic projections from coinciding with
  constant-isostable orbits.
-/

@[expose] public section

namespace Papers.arxiv_2310_02725.MorrisLecar

open scoped BigOperators Matrix

/-! ### Diffusive voltage coupling, partial Jacobians, and vanishing Hessians -/

/-- Diffusive voltage coupling $G(x, y) = (y_0 - x_0, 0)$ between planar Morris–Lecar neurons. -/
def voltageCoupling (x y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![y 0 - x 0, 0]

@[simp]
theorem voltageCoupling_zero (x y : Fin 2 → ℝ) :
    voltageCoupling x y 0 = y 0 - x 0 :=
  rfl

@[simp]
theorem voltageCoupling_one (x y : Fin 2 → ℝ) :
    voltageCoupling x y 1 = 0 :=
  rfl

/-- Diffusive voltage coupling vanishes on the diagonal $x = y$. -/
@[simp]
theorem voltageCoupling_self (x : Fin 2 → ℝ) :
    voltageCoupling x x = 0 := by
  ext i
  fin_cases i <;> simp

/-- Skew-symmetry $G(y, x) = -G(x, y)$ of diffusive voltage coupling. -/
theorem voltageCoupling_skew (x y : Fin 2 → ℝ) :
    voltageCoupling y x = -voltageCoupling x y := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, voltageCoupling_zero, Pi.neg_apply, neg_sub]
  · simp only [Fin.mk_one, voltageCoupling_one, Pi.neg_apply, neg_zero]

/-- Diffusive voltage coupling depends only on the state difference $y - x$. -/
theorem voltageCoupling_eq_sub (x y : Fin 2 → ℝ) :
    voltageCoupling x y = ![(y - x) 0, 0] := by
  ext i
  fin_cases i <;> simp

/-- Rank-one projection matrix $E_{00}$ onto the membrane voltage coordinate. -/
def voltageMatrixE00 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

@[simp]
theorem voltageMatrixE00_apply (i j : Fin 2) :
    voltageMatrixE00 i j = if i = 0 ∧ j = 0 then 1 else 0 :=
  rfl

/-- Constant first partial Jacobian $J_1 = -E_{00}$ of `voltageCoupling`. -/
def voltageCouplingJ1 : Matrix (Fin 2) (Fin 2) ℝ :=
  -voltageMatrixE00

/-- Constant second partial Jacobian $J_2 = E_{00}$ of `voltageCoupling`. -/
def voltageCouplingJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  voltageMatrixE00

theorem voltageCouplingJ1_def : voltageCouplingJ1 = -voltageMatrixE00 :=
  rfl

theorem voltageCouplingJ2_def : voltageCouplingJ2 = voltageMatrixE00 :=
  rfl

/-- Linear decomposition $G(x, y) = J_1 x + J_2 y$ of diffusive voltage coupling. -/
theorem voltageCoupling_eq_mulVec (x y : Fin 2 → ℝ) :
    voltageCoupling x y = voltageCouplingJ1.mulVec x + voltageCouplingJ2.mulVec y := by
  ext i
  fin_cases i <;>
    simp [voltageCouplingJ1_def, voltageCouplingJ2_def, Matrix.mulVec, dotProduct,
      sub_eq_neg_add]

private lemma hasFDerivAt_proj_zero (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0) (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt

/-- The partial Fréchet derivative of `voltageCoupling` in its first argument is constantly
$J_1 = -E_{00}$. -/
theorem hasFDerivAt_voltageCoupling_fst (x y : Fin 2 → ℝ) :
    HasFDerivAt (fun u : Fin 2 → ℝ ↦ voltageCoupling u y)
      (LinearMap.toContinuousLinearMap voltageCouplingJ1.toLin') x := by
  have hpi : HasFDerivAt (fun u : Fin 2 → ℝ ↦ voltageCoupling u y)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then -ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) else 0) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa [sub_eq_add_neg] using (hasFDerivAt_proj_zero x).neg.const_add (y 0)
    · simpa using hasFDerivAt_const (0 : ℝ) x
  have hmat :
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then -ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) else 0) =
      LinearMap.toContinuousLinearMap voltageCouplingJ1.toLin' := by
    ext hvec i
    fin_cases i <;>
      simp [voltageCouplingJ1_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rwa [hmat] at hpi

/-- The partial Fréchet derivative of `voltageCoupling` in its second argument is constantly
$J_2 = E_{00}$. -/
theorem hasFDerivAt_voltageCoupling_snd (x y : Fin 2 → ℝ) :
    HasFDerivAt (fun v : Fin 2 → ℝ ↦ voltageCoupling x v)
      (LinearMap.toContinuousLinearMap voltageCouplingJ2.toLin') y := by
  have hpi : HasFDerivAt (fun v : Fin 2 → ℝ ↦ voltageCoupling x v)
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) else 0) y := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa using (hasFDerivAt_proj_zero y).sub_const (x 0)
    · simpa using hasFDerivAt_const (0 : ℝ) y
  have hmat :
      (ContinuousLinearMap.pi fun i : Fin 2 ↦
        if i = 0 then ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) else 0) =
      LinearMap.toContinuousLinearMap voltageCouplingJ2.toLin' := by
    ext hvec i
    fin_cases i <;>
      simp [voltageCouplingJ2_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rwa [hmat] at hpi

/-- The second partial Fréchet derivative of `voltageCoupling` with respect to its first argument
vanishes identically. -/
theorem hasFDerivAt_fderiv_voltageCoupling_fst (x y : Fin 2 → ℝ) :
    HasFDerivAt (fderiv ℝ (fun u : Fin 2 → ℝ ↦ voltageCoupling u y))
      (0 : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) x := by
  have hconst : fderiv ℝ (fun u : Fin 2 → ℝ ↦ voltageCoupling u y) =
      fun _ ↦ LinearMap.toContinuousLinearMap voltageCouplingJ1.toLin' := by
    funext u
    exact (hasFDerivAt_voltageCoupling_fst u y).fderiv
  rw [hconst]
  exact hasFDerivAt_const _ x

/-- The second partial Fréchet derivative of `voltageCoupling` with respect to its second
argument vanishes identically. -/
theorem hasFDerivAt_fderiv_voltageCoupling_snd (x y : Fin 2 → ℝ) :
    HasFDerivAt (fderiv ℝ (fun v : Fin 2 → ℝ ↦ voltageCoupling x v))
      (0 : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))) y := by
  have hconst : fderiv ℝ (fun v : Fin 2 → ℝ ↦ voltageCoupling x v) =
      fun _ ↦ LinearMap.toContinuousLinearMap voltageCouplingJ2.toLin' := by
    funext v
    exact (hasFDerivAt_voltageCoupling_snd x v).fderiv
  rw [hconst]
  exact hasFDerivAt_const _ y

/-- Continuous linear map $(dx, dy) \mapsto J_1 dx + J_2 dy$ representing the total derivative of
`voltageCoupling`. -/
noncomputable def voltageCouplingTotalDeriv :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 2 → ℝ) :=
  (LinearMap.toContinuousLinearMap voltageCouplingJ1.toLin').comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) +
    (LinearMap.toContinuousLinearMap voltageCouplingJ2.toLin').comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))

/-- The total Fréchet derivative of `voltageCoupling` is the constant continuous linear map
`voltageCouplingTotalDeriv`. -/
theorem hasFDerivAt_voltageCoupling (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    HasFDerivAt (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ voltageCoupling w.1 w.2)
      voltageCouplingTotalDeriv z := by
  have h1 : HasFDerivAt (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ voltageCouplingJ1.mulVec w.1)
      ((LinearMap.toContinuousLinearMap voltageCouplingJ1.toLin').comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) z :=
    (LinearMap.toContinuousLinearMap voltageCouplingJ1.toLin').hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ voltageCouplingJ2.mulVec w.2)
      ((LinearMap.toContinuousLinearMap voltageCouplingJ2.toLin').comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))) z :=
    (LinearMap.toContinuousLinearMap voltageCouplingJ2.toLin').hasFDerivAt.comp z hasFDerivAt_snd
  have hfun :
      ((fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ voltageCouplingJ1.mulVec w.1) +
        fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ voltageCouplingJ2.mulVec w.2) =
      fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ voltageCoupling w.1 w.2 := by
    funext w
    exact (voltageCoupling_eq_mulVec w.1 w.2).symm
  rw [← hfun]
  exact h1.add h2

/-- The joint second Fréchet derivative (Hessian) of `voltageCoupling` vanishes identically. -/
theorem hasFDerivAt_fderiv_voltageCoupling (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    HasFDerivAt
      (fderiv ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ voltageCoupling w.1 w.2))
      (0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ]
        (((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 2 → ℝ))) z := by
  have hconst :
      fderiv ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ voltageCoupling w.1 w.2) =
        fun _ ↦ voltageCouplingTotalDeriv := by
    funext w
    exact (hasFDerivAt_voltageCoupling w).fderiv
  rw [hconst]
  exact hasFDerivAt_const voltageCouplingTotalDeriv z

/-! ### Coupled Morris–Lecar network vector field -/

/-- Right-hand side $F(X_i) + \varepsilon \sum_{j=0}^{N-1} W_{ij} G(X_i, X_j)$ of a network of
$N$ diffusively voltage-coupled Morris–Lecar neurons. -/
noncomputable def morrisLecarNetworkRHS {N : ℕ} (p : MorrisLecarNeuron) (ε : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → Fin 2 → ℝ) (i : Fin N) : Fin 2 → ℝ :=
  morrisLecarF p (X i) + ε • ∑ j : Fin N, W i j • voltageCoupling (X i) (X j)

theorem morrisLecarNetworkRHS_def {N : ℕ} (p : MorrisLecarNeuron) (ε : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → Fin 2 → ℝ) (i : Fin N) :
    morrisLecarNetworkRHS p ε W X i =
      morrisLecarF p (X i) + ε • ∑ j : Fin N, W i j • voltageCoupling (X i) (X j) :=
  rfl

@[simp]
theorem morrisLecarNetworkRHS_zero {N : ℕ} (p : MorrisLecarNeuron) (ε : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → Fin 2 → ℝ) (i : Fin N) :
    morrisLecarNetworkRHS p ε W X i 0 =
      morrisLecarF p (X i) 0 + ε * ∑ j : Fin N, W i j * (X j 0 - X i 0) := by
  simp only [morrisLecarNetworkRHS_def, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, voltageCoupling_zero]

@[simp]
theorem morrisLecarNetworkRHS_one {N : ℕ} (p : MorrisLecarNeuron) (ε : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → Fin 2 → ℝ) (i : Fin N) :
    morrisLecarNetworkRHS p ε W X i 1 = morrisLecarF p (X i) 1 := by
  simp only [morrisLecarNetworkRHS_def, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, voltageCoupling_one, mul_zero, Finset.sum_const_zero, add_zero]

/-- In a synchronous state $X_i = x$, diffusive coupling vanishes and every neuron evolves
according to the isolated Morris–Lecar vector field `morrisLecarF p x`. -/
theorem morrisLecarNetworkRHS_sync {N : ℕ} (p : MorrisLecarNeuron) (ε : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (x : Fin 2 → ℝ) (i : Fin N) :
    morrisLecarNetworkRHS p ε W (fun _ ↦ x) i = morrisLecarF p x := by
  simp only [morrisLecarNetworkRHS_def, voltageCoupling_self, smul_zero, Finset.sum_const_zero,
    add_zero]

/-- Under all-to-all connectivity `globalCoupling N` ($W_{ij} = 1 / N$), the voltage component of
`morrisLecarNetworkRHS` equals $F_0(X_i) + (\varepsilon / N) \sum_j (v_j - v_i)$. -/
theorem morrisLecarNetworkRHS_globalCoupling_zero {N : ℕ} (p : MorrisLecarNeuron) (ε : ℝ)
    (X : Fin N → Fin 2 → ℝ) (i : Fin N) :
    morrisLecarNetworkRHS p ε (globalCoupling N) X i 0 =
      morrisLecarF p (X i) 0 + (ε / N) * ∑ j : Fin N, (X j 0 - X i 0) := by
  rw [morrisLecarNetworkRHS_zero]
  simp only [globalCoupling_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Unaveraged Morris–Lecar interaction kernels and diffusive identities -/

/-- Unaveraged interaction kernel $h_1(\theta_1, \theta_2) =
Z^{(0)}(\theta_1) \cdot G(x^\gamma(\theta_1), x^\gamma(\theta_2))$ for diffusive voltage
coupling. -/
def mlInteractionH1 (xγ Z0 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (Z0 θ₁) (voltageCoupling (xγ θ₁) (xγ θ₂))

/-- Unaveraged interaction kernel $h_2(\theta_1, \theta_2) =
Z^{(0)}(\theta_1) \cdot J_1 g^{(1)}(\theta_1) +
Z^{(1)}(\theta_1) \cdot G(x^\gamma(\theta_1), x^\gamma(\theta_2))$ for diffusive voltage
coupling. -/
def mlInteractionH2 (xγ Z0 Z1 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (Z0 θ₁) (voltageCouplingJ1.mulVec (g1 θ₁)) +
    dotProduct (Z1 θ₁) (voltageCoupling (xγ θ₁) (xγ θ₂))

/-- Unaveraged interaction kernel
$h_3(\theta_1, \theta_2) = Z^{(0)}(\theta_1) \cdot J_2 g^{(1)}(\theta_2)$ for diffusive voltage
coupling. -/
def mlInteractionH3 (Z0 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (Z0 θ₁) (voltageCouplingJ2.mulVec (g1 θ₂))

/-- Unaveraged interaction kernel $h_4(\theta_1, \theta_2) =
I^{(0)}(\theta_1) \cdot G(x^\gamma(\theta_1), x^\gamma(\theta_2))$ for diffusive voltage
coupling. -/
def mlInteractionH4 (xγ I0 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (I0 θ₁) (voltageCoupling (xγ θ₁) (xγ θ₂))

/-- Unaveraged interaction kernel $h_5(\theta_1, \theta_2) =
I^{(0)}(\theta_1) \cdot J_1 g^{(1)}(\theta_1) +
I^{(1)}(\theta_1) \cdot G(x^\gamma(\theta_1), x^\gamma(\theta_2))$ for diffusive voltage
coupling. -/
def mlInteractionH5 (xγ I0 I1 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (I0 θ₁) (voltageCouplingJ1.mulVec (g1 θ₁)) +
    dotProduct (I1 θ₁) (voltageCoupling (xγ θ₁) (xγ θ₂))

/-- Unaveraged interaction kernel
$h_6(\theta_1, \theta_2) = I^{(0)}(\theta_1) \cdot J_2 g^{(1)}(\theta_2)$ for diffusive voltage
coupling. -/
def mlInteractionH6 (I0 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  dotProduct (I0 θ₁) (voltageCouplingJ2.mulVec (g1 θ₂))

/-- First-component formula $h_1(\theta_1, \theta_2) =
Z^{(0)}_0(\theta_1) (x^\gamma_0(\theta_2) - x^\gamma_0(\theta_1))$. -/
theorem mlInteractionH1_eq (xγ Z0 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    mlInteractionH1 xγ Z0 θ₁ θ₂ = Z0 θ₁ 0 * (xγ θ₂ 0 - xγ θ₁ 0) := by
  simp [mlInteractionH1, dotProduct, Fin.sum_univ_two]

/-- First-component formula $h_2(\theta_1, \theta_2) =
-Z^{(0)}_0(\theta_1) g^{(1)}_0(\theta_1) +
Z^{(1)}_0(\theta_1) (x^\gamma_0(\theta_2) - x^\gamma_0(\theta_1))$. -/
theorem mlInteractionH2_eq (xγ Z0 Z1 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    mlInteractionH2 xγ Z0 Z1 g1 θ₁ θ₂ =
      -(Z0 θ₁ 0 * g1 θ₁ 0) + Z1 θ₁ 0 * (xγ θ₂ 0 - xγ θ₁ 0) := by
  simp [mlInteractionH2, voltageCouplingJ1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- First-component formula
$h_3(\theta_1, \theta_2) = Z^{(0)}_0(\theta_1) g^{(1)}_0(\theta_2)$. -/
theorem mlInteractionH3_eq (Z0 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    mlInteractionH3 Z0 g1 θ₁ θ₂ = Z0 θ₁ 0 * g1 θ₂ 0 := by
  simp [mlInteractionH3, voltageCouplingJ2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- First-component formula $h_4(\theta_1, \theta_2) =
I^{(0)}_0(\theta_1) (x^\gamma_0(\theta_2) - x^\gamma_0(\theta_1))$. -/
theorem mlInteractionH4_eq (xγ I0 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    mlInteractionH4 xγ I0 θ₁ θ₂ = I0 θ₁ 0 * (xγ θ₂ 0 - xγ θ₁ 0) := by
  simp [mlInteractionH4, dotProduct, Fin.sum_univ_two]

/-- First-component formula $h_5(\theta_1, \theta_2) =
-I^{(0)}_0(\theta_1) g^{(1)}_0(\theta_1) +
I^{(1)}_0(\theta_1) (x^\gamma_0(\theta_2) - x^\gamma_0(\theta_1))$. -/
theorem mlInteractionH5_eq (xγ I0 I1 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    mlInteractionH5 xγ I0 I1 g1 θ₁ θ₂ =
      -(I0 θ₁ 0 * g1 θ₁ 0) + I1 θ₁ 0 * (xγ θ₂ 0 - xγ θ₁ 0) := by
  simp [mlInteractionH5, voltageCouplingJ1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- First-component formula
$h_6(\theta_1, \theta_2) = I^{(0)}_0(\theta_1) g^{(1)}_0(\theta_2)$. -/
theorem mlInteractionH6_eq (I0 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    mlInteractionH6 I0 g1 θ₁ θ₂ = I0 θ₁ 0 * g1 θ₂ 0 := by
  simp [mlInteractionH6, voltageCouplingJ2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Diagonal diffusive identity $h_1(u, u) = 0$. -/
@[simp]
theorem mlInteractionH1_self (xγ Z0 : ℝ → Fin 2 → ℝ) (u : ℝ) :
    mlInteractionH1 xγ Z0 u u = 0 := by
  simp [mlInteractionH1_eq]

/-- Diagonal diffusive identity $h_4(u, u) = 0$. -/
@[simp]
theorem mlInteractionH4_self (xγ I0 : ℝ → Fin 2 → ℝ) (u : ℝ) :
    mlInteractionH4 xγ I0 u u = 0 := by
  simp [mlInteractionH4_eq]

/-- Diagonal diffusive identity $h_2(u, u) = -h_3(u, u)$. -/
theorem mlInteractionH2_self (xγ Z0 Z1 g1 : ℝ → Fin 2 → ℝ) (u : ℝ) :
    mlInteractionH2 xγ Z0 Z1 g1 u u = -mlInteractionH3 Z0 g1 u u := by
  simp [mlInteractionH2_eq, mlInteractionH3_eq]

/-- Diagonal diffusive identity $h_5(u, u) = -h_6(u, u)$. -/
theorem mlInteractionH5_self (xγ I0 I1 g1 : ℝ → Fin 2 → ℝ) (u : ℝ) :
    mlInteractionH5 xγ I0 I1 g1 u u = -mlInteractionH6 I0 g1 u u := by
  simp [mlInteractionH5_eq, mlInteractionH6_eq]

/-! ### Bridge to `Papers.«arxiv-2310.02725»` on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanBridge

open scoped RealInnerProductSpace

private lemma inner_euclideanEquiv (u v : Fin 2 → ℝ) :
    ⟪(EuclideanSpace.equiv (Fin 2) ℝ).symm u,
      (EuclideanSpace.equiv (Fin 2) ℝ).symm v⟫ = dotProduct u v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.equiv,
    PiLp.continuousLinearEquiv_symm_apply, dotProduct, mul_comm]

/-- First partial Jacobian $J_1 = -E_{00}$ of `voltageCoupling` transported to
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def voltageCouplingJ1Euclidean :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap voltageCouplingJ1.toLin')).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

/-- Second partial Jacobian $J_2 = E_{00}$ of `voltageCoupling` transported to
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def voltageCouplingJ2Euclidean :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap voltageCouplingJ2.toLin')).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

@[simp]
theorem voltageCouplingJ1Euclidean_apply (y : EuclideanSpace ℝ (Fin 2)) :
    voltageCouplingJ1Euclidean y =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (voltageCouplingJ1.mulVec (EuclideanSpace.equiv (Fin 2) ℝ y)) :=
  rfl

@[simp]
theorem voltageCouplingJ2Euclidean_apply (y : EuclideanSpace ℝ (Fin 2)) :
    voltageCouplingJ2Euclidean y =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (voltageCouplingJ2.mulVec (EuclideanSpace.equiv (Fin 2) ℝ y)) :=
  rfl

private lemma voltageCouplingJ1Euclidean_eq_neg :
    voltageCouplingJ1Euclidean = -voltageCouplingJ2Euclidean := by
  ext y i
  simp [voltageCouplingJ1_def, voltageCouplingJ2_def, Matrix.neg_mulVec]

private lemma voltageCouplingJ2Euclidean_sub (y₁ y₂ : EuclideanSpace ℝ (Fin 2)) :
    voltageCouplingJ2Euclidean (y₂ - y₁) =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (voltageCoupling (EuclideanSpace.equiv (Fin 2) ℝ y₁)
          (EuclideanSpace.equiv (Fin 2) ℝ y₂)) := by
  ext i
  fin_cases i <;>
    simp [voltageCouplingJ2_def, Matrix.mulVec, dotProduct]

/-- Transporting `morrisLecarNetworkRHS` across `(Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`
matches `Papers.«arxiv-2310.02725».coupledNetworkRHS`. -/
theorem morrisLecarNetworkRHS_eq_coupledNetworkRHS {N : ℕ} (p : MorrisLecarNeuron) (ε : ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (X : Fin N → Fin 2 → ℝ) (i : Fin N) :
    let e₂ : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
    e₂ (morrisLecarNetworkRHS p ε W X i) =
      coupledNetworkRHS
        (fun y ↦ e₂ (morrisLecarF p (e₂.symm y)))
        (fun y₁ y₂ ↦ e₂ (voltageCoupling (e₂.symm y₁) (e₂.symm y₂)))
        ε W (fun j ↦ e₂ (X j)) i := by
  intro e₂
  rw [morrisLecarNetworkRHS_def, coupledNetworkRHS_def _ _ ε W (fun j ↦ e₂ (X j)) i,
    map_add, map_smul, map_sum]
  simp only [map_smul, ContinuousLinearEquiv.symm_apply_apply]

/-- Transport identity `mlInteractionH1 = interactionH1` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mlInteractionH1_eq_interactionH1 (xγ Z0 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    let e₂ : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
    mlInteractionH1 xγ Z0 θ₁ θ₂ =
      interactionH1 (e₂ ∘ Z0) (e₂ ∘ xγ)
        (fun y₁ y₂ ↦ e₂ (voltageCoupling (e₂.symm y₁) (e₂.symm y₂))) θ₁ θ₂ := by
  intro e₂
  rw [interactionH1_def, mlInteractionH1]
  dsimp only [e₂]
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, inner_euclideanEquiv]

/-- Transport identity `mlInteractionH2 = interactionH2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mlInteractionH2_eq_interactionH2 (xγ Z0 Z1 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    let e₂ : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
    mlInteractionH2 xγ Z0 Z1 g1 θ₁ θ₂ =
      interactionH2 (e₂ ∘ Z0) (e₂ ∘ Z1) (e₂ ∘ g1) (e₂ ∘ xγ)
        (fun y₁ y₂ ↦ e₂ (voltageCoupling (e₂.symm y₁) (e₂.symm y₂)))
        (fun _ _ ↦ voltageCouplingJ1Euclidean) θ₁ θ₂ := by
  intro e₂
  rw [interactionH2_def, mlInteractionH2]
  dsimp only [e₂]
  simp only [Function.comp_apply, voltageCouplingJ1Euclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
    inner_euclideanEquiv]

/-- Transport identity `mlInteractionH3 = interactionH3` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mlInteractionH3_eq_interactionH3 (Z0 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    let e₂ : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
    mlInteractionH3 Z0 g1 θ₁ θ₂ =
      interactionH3 (e₂ ∘ Z0) (e₂ ∘ g1)
        (fun _ _ ↦ voltageCouplingJ2Euclidean) θ₁ θ₂ := by
  intro e₂
  rw [interactionH3_def, mlInteractionH3]
  dsimp only [e₂]
  simp only [Function.comp_apply, voltageCouplingJ2Euclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply, inner_euclideanEquiv]

/-- Transport identity `mlInteractionH4 = interactionH4` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mlInteractionH4_eq_interactionH4 (xγ I0 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    let e₂ : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
    mlInteractionH4 xγ I0 θ₁ θ₂ =
      interactionH4 (e₂ ∘ I0) (e₂ ∘ xγ)
        (fun y₁ y₂ ↦ e₂ (voltageCoupling (e₂.symm y₁) (e₂.symm y₂))) θ₁ θ₂ := by
  intro e₂
  rw [interactionH4_def, mlInteractionH4]
  dsimp only [e₂]
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, inner_euclideanEquiv]

/-- Transport identity `mlInteractionH5 = interactionH5` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mlInteractionH5_eq_interactionH5 (xγ I0 I1 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    let e₂ : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
    mlInteractionH5 xγ I0 I1 g1 θ₁ θ₂ =
      interactionH5 (e₂ ∘ I0) (e₂ ∘ I1) (e₂ ∘ g1) (e₂ ∘ xγ)
        (fun y₁ y₂ ↦ e₂ (voltageCoupling (e₂.symm y₁) (e₂.symm y₂)))
        (fun _ _ ↦ voltageCouplingJ1Euclidean) θ₁ θ₂ := by
  intro e₂
  rw [interactionH5_def, mlInteractionH5]
  dsimp only [e₂]
  simp only [Function.comp_apply, voltageCouplingJ1Euclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
    inner_euclideanEquiv]

/-- Transport identity `mlInteractionH6 = interactionH6` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem mlInteractionH6_eq_interactionH6 (I0 g1 : ℝ → Fin 2 → ℝ) (θ₁ θ₂ : ℝ) :
    let e₂ : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
    mlInteractionH6 I0 g1 θ₁ θ₂ =
      interactionH6 (e₂ ∘ I0) (e₂ ∘ g1)
        (fun _ _ ↦ voltageCouplingJ2Euclidean) θ₁ θ₂ := by
  intro e₂
  rw [interactionH6_def, mlInteractionH6]
  dsimp only [e₂]
  simp only [Function.comp_apply, voltageCouplingJ2Euclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply, inner_euclideanEquiv]

/-- Zero-lag diffusive identities $H_1(0) = 0$, $H_4(0) = 0$, $H_2(0) = -H_3(0)$, and
$H_5(0) = -H_6(0)$ for the six phase-averaged interaction functions under Morris–Lecar
diffusive voltage coupling on `EuclideanSpace ℝ (Fin 2)`. -/
theorem morrisLecar_diffusive_averagedInteractions_zero
    (Z0 Z1 I0 I1 g1 xγ : ℝ → Fin 2 → ℝ) :
    let e₂ : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
    let H := averagedInteractions (e₂ ∘ Z0) (e₂ ∘ Z1) (e₂ ∘ I0) (e₂ ∘ I1)
      (e₂ ∘ g1) (e₂ ∘ xγ)
      (fun y₁ y₂ ↦ e₂ (voltageCoupling (e₂.symm y₁) (e₂.symm y₂)))
      (fun _ _ ↦ voltageCouplingJ1Euclidean)
      (fun _ _ ↦ voltageCouplingJ2Euclidean)
    H.H₁ 0 = 0 ∧ H.H₄ 0 = 0 ∧ H.H₂ 0 = -H.H₃ 0 ∧ H.H₅ 0 = -H.H₆ 0 := by
  intro e₂
  have hG :
      (fun y₁ y₂ ↦ e₂ (voltageCoupling (e₂.symm y₁) (e₂.symm y₂))) =
        fun y₁ y₂ ↦ voltageCouplingJ2Euclidean (y₂ - y₁) := by
    funext y₁ y₂
    exact (voltageCouplingJ2Euclidean_sub y₁ y₂).symm
  have hJ1 : (fun _ _ : ℝ ↦ voltageCouplingJ1Euclidean) =
      fun _ _ ↦ -voltageCouplingJ2Euclidean := by
    funext _ _
    exact voltageCouplingJ1Euclidean_eq_neg
  dsimp only
  rw [hG, hJ1]
  exact diffusive_averagedInteractions_zero
    (e₂ ∘ Z0) (e₂ ∘ Z1) (e₂ ∘ I0) (e₂ ∘ I1) (e₂ ∘ g1) (e₂ ∘ xγ)
    voltageCouplingJ2Euclidean

end EuclideanBridge

/-! ### Planar coordinate obstruction for constant-isostable phase-locked orbits -/

section SelfIntersectionObstruction

/-- If a coordinate map `coord : E → ℝ × ℝ` assigns unique phase-isostable coordinates on
$[0, 2\pi) \times \mathbb{R}$ to states parameterized by `K : ℝ × ℝ → E`, then `K` is injective
on $[0, 2\pi) \times \mathbb{R}$. -/
theorem phaseIsostableChart_injOn {E : Type*} (K : ℝ × ℝ → E) (coord : E → ℝ × ℝ)
    (hleft : ∀ p ∈ Set.Ico 0 (2 * Real.pi) ×ˢ (Set.univ : Set ℝ), coord (K p) = p) :
    Set.InjOn K (Set.Ico 0 (2 * Real.pi) ×ˢ Set.univ) := by
  intro p₁ hp₁ p₂ hp₂ heq
  rw [← hleft p₁ hp₁, ← hleft p₂ hp₂, heq]

/-- If a phase-isostable parameterization `K : ℝ × ℝ → E` is injective on
$[0, 2\pi) \times \mathbb{R}$, then every constant-isostable curve
$\theta \mapsto K(\theta, \Psi)$ is injective on $[0, 2\pi)$ and hence has no
self-intersections. -/
theorem isostableCurve_injOn {E : Type*} (K : ℝ × ℝ → E)
    (hK : Set.InjOn K (Set.Ico 0 (2 * Real.pi) ×ˢ Set.univ)) (Ψ : ℝ) :
    Set.InjOn (fun θ : ℝ ↦ K (θ, Ψ)) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have hpair := hK (Set.mk_mem_prod hθ₁ (Set.mem_univ Ψ))
    (Set.mk_mem_prod hθ₂ (Set.mem_univ Ψ)) heq
  exact congrArg Prod.fst hpair

private lemma phase_mod_two_pi_mem_Ico (θ : ℝ) :
    θ - ⌊θ / (2 * Real.pi)⌋ * (2 * Real.pi) ∈ Set.Ico 0 (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlo : (⌊θ / (2 * Real.pi)⌋ : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
  have hhi : θ / (2 * Real.pi) < (⌊θ / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have := (le_div_iff₀ hpi).mp hlo
    linarith
  · have := (div_lt_iff₀ hpi).mp hhi
    linarith

private lemma periodic_sub_int_mul {E : Type*} (K : ℝ × ℝ → E)
    (hper : ∀ θ ψ : ℝ, K (θ + 2 * Real.pi, ψ) = K (θ, ψ)) (θ ψ : ℝ) (k : ℤ) :
    K (θ + k * (2 * Real.pi), ψ) = K (θ, ψ) := by
  have hper_f : Function.Periodic (fun u : ℝ ↦ K (u, ψ)) (2 * Real.pi) := fun u ↦ hper u ψ
  simpa [zsmul_eq_mul] using hper_f.int_mul k θ

/-- If `K : ℝ × ℝ → E` is $2\pi$-periodic in its phase argument and injective on
$[0, 2\pi) \times \mathbb{R}$, then every constant-isostable phase-locked orbit
$t \mapsto K(\varphi + \Omega t, \Psi)$ with $\Omega \ne 0$ is injective over one full period
$[0, 2\pi / |\Omega|)$. -/
theorem constantIsostableOrbit_injOn {E : Type*} (K : ℝ × ℝ → E)
    (hper : ∀ θ ψ : ℝ, K (θ + 2 * Real.pi, ψ) = K (θ, ψ))
    (hK : Set.InjOn K (Set.Ico 0 (2 * Real.pi) ×ˢ Set.univ))
    (φ Ω Ψ : ℝ) (hΩ : Ω ≠ 0) :
    Set.InjOn (fun t : ℝ ↦ K (φ + Ω * t, Ψ)) (Set.Ico 0 (2 * Real.pi / |Ω|)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  set θ₁ := φ + Ω * t₁
  set θ₂ := φ + Ω * t₂
  set k₁ : ℤ := ⌊θ₁ / (2 * Real.pi)⌋
  set k₂ : ℤ := ⌊θ₂ / (2 * Real.pi)⌋
  set r₁ := θ₁ - k₁ * (2 * Real.pi)
  set r₂ := θ₂ - k₂ * (2 * Real.pi)
  have hr₁ : r₁ ∈ Set.Ico 0 (2 * Real.pi) := phase_mod_two_pi_mem_Ico θ₁
  have hr₂ : r₂ ∈ Set.Ico 0 (2 * Real.pi) := phase_mod_two_pi_mem_Ico θ₂
  have hKr₁ : K (r₁, Ψ) = K (θ₁, Ψ) := by
    simpa [r₁, sub_eq_add_neg, neg_mul] using periodic_sub_int_mul K hper θ₁ Ψ (-k₁)
  have hKr₂ : K (r₂, Ψ) = K (θ₂, Ψ) := by
    simpa [r₂, sub_eq_add_neg, neg_mul] using periodic_sub_int_mul K hper θ₂ Ψ (-k₂)
  have hr_eq : r₁ = r₂ :=
    isostableCurve_injOn K hK Ψ hr₁ hr₂ (hKr₁.trans (heq.trans hKr₂.symm))
  have hdiff : Ω * (t₁ - t₂) = (k₁ - k₂ : ℤ) * (2 * Real.pi) := by
    push_cast
    linarith [hr_eq]
  have habs_lt : |Ω * (t₁ - t₂)| < 2 * Real.pi := by
    have hΩpos : 0 < |Ω| := abs_pos.mpr hΩ
    have ht_abs : |t₁ - t₂| < 2 * Real.pi / |Ω| := by
      rw [abs_lt]
      constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    calc
      |Ω * (t₁ - t₂)| = |Ω| * |t₁ - t₂| := abs_mul Ω (t₁ - t₂)
      _ < |Ω| * (2 * Real.pi / |Ω|) := mul_lt_mul_of_pos_left ht_abs hΩpos
      _ = 2 * Real.pi := mul_div_cancel₀ (2 * Real.pi) hΩpos.ne'
  have hk_zero : k₁ - k₂ = 0 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [hdiff, abs_mul, abs_of_pos hpi] at habs_lt
    have habs_int : |(k₁ - k₂ : ℤ)| < 1 := by
      have hreal : (|(k₁ - k₂ : ℤ)| : ℝ) < 1 := by
        have h1 : (|(k₁ - k₂ : ℤ)| : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
          simpa using habs_lt
        exact lt_of_mul_lt_mul_right h1 hpi.le
      exact_mod_cast hreal
    have habs_nonneg : 0 ≤ |(k₁ - k₂ : ℤ)| := abs_nonneg _
    exact abs_eq_zero.mp (by omega)
  have hmul : Ω * (t₁ - t₂) = 0 := by
    rw [hdiff, hk_zero]
    simp only [Int.cast_zero, zero_mul]
  have hsub : t₁ - t₂ = 0 := (mul_eq_zero.mp hmul).resolve_left hΩ
  linarith

/-- Every `1:1` phase-locked state $(\Phi, \Psi, \Omega)$ of the averaged $O(\varepsilon^2)$
phase-isostable network equations generates an exact constant-isostable trajectory
$\theta_i(t) = \Phi_i + \Omega t$, $\psi_i(t) = \Psi_i$ solving `averagedPhaseRHS` and
`averagedIsoRHS`. -/
theorem isPhaseLockedState_hasDerivAt_orbit {N : ℕ} (ω κ ε : ℝ)
    (w : Matrix (Fin N) (Fin N) ℝ) (H₁ H₂ H₃ H₄ H₅ H₆ : ℝ → ℝ)
    {Φ Ψ : Fin N → ℝ} {Ω : ℝ}
    (hlock : IsPhaseLockedState ω κ ε w H₁ H₂ H₃ H₄ H₅ H₆ Φ Ψ Ω)
    (t : ℝ) (i : Fin N) :
    HasDerivAt (fun s : ℝ ↦ Φ i + Ω * s)
      (averagedPhaseRHS ω ε w H₁ H₂ H₃ (fun j ↦ Φ j + Ω * t) Ψ i) t ∧
    HasDerivAt (fun _ : ℝ ↦ Ψ i)
      (averagedIsoRHS κ ε w H₄ H₅ H₆ (fun j ↦ Φ j + Ω * t) Ψ i) t := by
  rw [averagedPhaseRHS_add_const, averagedIsoRHS_add_const, hlock.1 i, hlock.2 i]
  refine ⟨?_, hasDerivAt_const t (Ψ i)⟩
  have hd := (hasDerivAt_const t (Φ i)).fastPhaseFromDiff (Ω := Ω)
  rw [zero_add] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
    (Dynamics.fastPhaseFromDiff_def Ω (fun _ ↦ Φ i) s).symm)

/-- Any trajectory $\gamma : \mathbb{R} \to E$ with a self-intersection within
$[0, 2\pi / |\Omega|)$ cannot coincide on $[0, 2\pi / |\Omega|)$ with any constant-isostable
phase-locked orbit $t \mapsto K(\varphi + \Omega t, \Psi)$ of a $2\pi$-periodic coordinate map
`K` that is injective on $[0, 2\pi) \times \mathbb{R}$. -/
theorem not_exists_constantIsostableOrbit_of_selfIntersection {E : Type*}
    (K : ℝ × ℝ → E) (hper : ∀ θ ψ : ℝ, K (θ + 2 * Real.pi, ψ) = K (θ, ψ))
    (hK : Set.InjOn K (Set.Ico 0 (2 * Real.pi) ×ˢ Set.univ))
    (γ : ℝ → E) (Ω : ℝ) (hΩ : Ω ≠ 0)
    (hself : ∃ t₁ ∈ Set.Ico 0 (2 * Real.pi / |Ω|), ∃ t₂ ∈ Set.Ico 0 (2 * Real.pi / |Ω|),
      t₁ ≠ t₂ ∧ γ t₁ = γ t₂) :
    ¬ ∃ φ Ψ : ℝ, ∀ t ∈ Set.Ico 0 (2 * Real.pi / |Ω|), γ t = K (φ + Ω * t, Ψ) := by
  rintro ⟨φ, Ψ, hmatch⟩
  rcases hself with ⟨t₁, ht₁, t₂, ht₂, hne, hγeq⟩
  have hKeq : K (φ + Ω * t₁, Ψ) = K (φ + Ω * t₂, Ψ) := by
    rw [← hmatch t₁ ht₁, ← hmatch t₂ ht₂, hγeq]
  exact hne (constantIsostableOrbit_injOn K hper hK φ Ω Ψ hΩ ht₁ ht₂ hKeq)

/-- Concrete $2\pi$-periodic planar figure-eight curve $t \mapsto (\sin t, \sin(2 t))$
witnessing a self-intersecting periodic node projection in `Fin 2 → ℝ`. -/
noncomputable def figureEightOrbit (t : ℝ) : Fin 2 → ℝ :=
  ![Real.sin t, Real.sin (2 * t)]

/-- The planar figure-eight curve `figureEightOrbit` is $2\pi$-periodic. -/
theorem figureEightOrbit_periodic :
    Function.Periodic figureEightOrbit (2 * Real.pi) := by
  intro t
  ext i
  fin_cases i
  · simp [figureEightOrbit, Real.sin_add_two_pi]
  · simp only [figureEightOrbit, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h : 2 * (t + 2 * Real.pi) = 2 * t + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h, Real.sin_add_nat_mul_two_pi]

/-- The planar figure-eight curve self-intersects at $t = 0$ and $t = \pi$ within $[0, 2\pi)$. -/
theorem figureEightOrbit_selfIntersection :
    ∃ t₁ ∈ Set.Ico 0 (2 * Real.pi / |(1 : ℝ)|),
      ∃ t₂ ∈ Set.Ico 0 (2 * Real.pi / |(1 : ℝ)|),
        t₁ ≠ t₂ ∧ figureEightOrbit t₁ = figureEightOrbit t₂ := by
  refine ⟨0, ?_, Real.pi, ?_, Real.pi_ne_zero.symm, ?_⟩
  · simp [Real.pi_pos]
  · simp only [abs_one, div_one, Set.mem_Ico]
    exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  · ext i
    fin_cases i <;> simp [figureEightOrbit, Real.sin_pi, Real.sin_two_pi]

/-- No $2\pi$-periodic phase-isostable parameterization `K : ℝ × ℝ → (Fin 2 → ℝ)` that is
injective on $[0, 2\pi) \times \mathbb{R}$ can realize `figureEightOrbit` as a
constant-isostable orbit of frequency $\Omega = 1$. -/
theorem figureEightOrbit_not_constantIsostable
    (K : ℝ × ℝ → Fin 2 → ℝ) (hper : ∀ θ ψ : ℝ, K (θ + 2 * Real.pi, ψ) = K (θ, ψ))
    (hK : Set.InjOn K (Set.Ico 0 (2 * Real.pi) ×ˢ Set.univ)) :
    ¬ ∃ φ Ψ : ℝ, ∀ t ∈ Set.Ico 0 (2 * Real.pi), figureEightOrbit t = K (φ + t, Ψ) := by
  have h := not_exists_constantIsostableOrbit_of_selfIntersection K hper hK
    figureEightOrbit 1 one_ne_zero figureEightOrbit_selfIntersection
  simpa using h

end SelfIntersectionObstruction

end Papers.arxiv_2310_02725.MorrisLecar
