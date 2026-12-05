module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger R Dullin, "The Lagrange top and the
   fifth Painlev\'e equation", arXiv:2310.05533 (v1), https://arxiv.org/abs/2310.05533v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2310_05533.ConfluentHeun
public import Papers.arxiv_2310_05533.LagrangeTop
public import Papers.arxiv_2310_05533.PainleveV

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Dynamics of the Lagrange Top on $T^*S^2$, $\mathbb{C}^2$ Projection, and Blow-Up of $P_V$

Formalization of the first half of Section 6 (the Euler–Poisson $T^*S^2$ reduction, conservation
laws, $S^1$ symmetry about the $z$-axis, equivalence with the algebraic $z$-form of $P_V$,
sleeping-top equilibria at the poles, the $\mathbb{C}^2$ first-order system `eqn:C2sys`, and the
exact second-order nonlinear complex ODE in $\tau$ and original time $t = e^\tau$) of Holger R.
Dullin, *"The Lagrange top and the fifth Painlevé equation"* (`arXiv:2310.05533v1`), under
standard Lean axioms.

## Main declarations

- **Euler–Poisson system on $T^*S^2$**: `sphereTopHam`, `IsSphereTopSolOn`,
  `sphereHarmonicTimePot`, `spherePainlevePot`, and coordinate `HasDerivAt` / `ContDiffOn` APIs.
- **Conservation laws & energy balance**: `IsSphereTopSolOn.hasDerivAt_normSq_a`,
  `IsSphereTopSolOn.dot_a_l_const`, `IsSphereTopSolOn.lz_const`,
  `IsSphereTopSolOn.hasDerivAt_energy`, `IsSphereTopSolOn.hasDerivAt_energy_linear_exp`,
  `IsSphereTopSolOn.energy_const`.
- **$S^1$ rotational symmetry**: `rotMatZ_mulVec_cross`, `sphereTopHam_rotMatZ`,
  `IsSphereTopSolOn.rotMatZ`.
- **Reduction to $z$-$P_V$, Euler-angle lift, Möbius norm identity & sleeping tops**:
  `IsSphereTopSolOn.a_xy_cross_l_xy_eq_neg_deriv_az`,
  `IsSphereTopSolOn.one_sub_sq_mul_l_xy_normSq`, `IsSphereTopSolOn.sphereTopHam_eq_zPainleveVHam`,
  `IsSphereTopSolOn.isZPainleveVOn`, `IsSphereTopSolOn.isZPainleveVOn_of_isPreconnected`,
  `eulerToSphereA`, `eulerToSphereL`, `IsLagrangeTopHamSolOn.isSphereTopSolOn`,
  `one_sub_sq_eq_mobiusZToW`, `a_xy_normSq_eq_mobius`, `mobiusZToW_le_zero_of_normSq_a`,
  `isSphereTopSolOn_uprightSleepingTop`, `isSphereTopSolOn_hangingSleepingTop`.
- **Complex $\mathbb{C}^2$ system & nonlinear second-order ODE**: `sphereComplexA`,
  `sphereComplexL`, `IsSphereTopSolOn.hasDerivAt_sphereComplexA`,
  `IsSphereTopSolOn.hasDerivAt_sphereComplexL`,
  `IsSphereTopSolOn.hasDerivAt_star_sphereComplexA`,
  `IsSphereTopSolOn.hasDerivAt_star_sphereComplexL`, `sphereC2Matrix`, `printedSphereC2Matrix`,
  `IsSphereTopSolOn.deriv_deriv_sphereComplexA_nonlinear`,
  `IsSphereTopSolOn.nonlinear_complex_ode_origTime`,
  `IsSphereTopSolOn.nonlinear_conj_complex_ode_origTime`, and non-degenerate witnesses
  (`isSphereTopSolOn_uniformPrecession`, `sphereTop_uniformPrecession_witness`,
  `isSphereTopSolOn_sech_tanh_exp`, `printed_nonlinear_complex_ode_fails_on_greatCircle`).

## Source correspondence & errata

Matches Section 6 (`PainleveLagrange.tex`, `arXiv:2310.05533v1`, lines 356–450). For
$a = a_x + i a_y$ and $l = l_x + i l_y$, the Euler–Poisson equations $\mathbf{a}' = -\mathbf{a}
\times \mathbf{l}$ and $\mathbf{l}' = -\mathbf{a} \times (U'(a_z)\mathbf{e}_z)$ yield
$a' = i(l_z a - a_z l)$ and $l' = i U'(a_z) a$, whereas the printed matrix in `eqn:C2sys` carries
the opposite sign of $i$ (satisfied by the complex conjugates $(\bar{a}, \bar{l})$). In addition,
eliminating $l$ and $a_z'$ in original time $t = e^\tau$ yields prefactor $-1$ rather than $+i$ on
the nonlinear right-hand side (`printed_nonlinear_complex_ode_fails_on_greatCircle`).
-/

@[expose] public section

namespace Papers.arxiv_2310_05533

open Filter Matrix Set
open scoped ContDiff Matrix Topology

/-! ### 1. The Euler–Poisson System on $T^*S^2$ -/

section EulerPoissonDefs

/-- Hamiltonian of the reduced Lagrange top on $T^*S^2$,
$H = \frac{1}{2}|\mathbf{l}|^2 + U(a_z)$. -/
noncomputable def sphereTopHam (U : ℝ → ℝ) (a l : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (l ⬝ᵥ l) + U (a 2)

/-- Definitional expansion of `sphereTopHam`. -/
theorem sphereTopHam_def (U : ℝ → ℝ) (a l : Fin 3 → ℝ) :
    sphereTopHam U a l = (1 / 2 : ℝ) * (l ⬝ᵥ l) + U (a 2) := rfl

/-- Evaluation formula for `sphereTopHam`. -/
@[simp, grind =]
theorem sphereTopHam_apply (U : ℝ → ℝ) (a l : Fin 3 → ℝ) :
    sphereTopHam U a l = (1 / 2 : ℝ) * (l ⬝ᵥ l) + U (a 2) := rfl

/-- Classical $C^2$ solution predicate for the Euler–Poisson equations on $T^*S^2$:
$|\mathbf{a}|^2 = 1$, $\mathbf{a}' = -\mathbf{a} \times \mathbf{l}$, and
$\mathbf{l}' = -\mathbf{a} \times (U'(a_z)\mathbf{e}_z)$ on an open time domain `s`. -/
def IsSphereTopSolOn (U : ℝ → ℝ → ℝ) (a l : ℝ → Fin 3 → ℝ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 a s ∧ ContDiffOn ℝ 2 l s ∧ (∀ τ ∈ s, a τ ⬝ᵥ a τ = 1) ∧
    (∀ τ ∈ s, deriv a τ = -(a τ ⨯₃ l τ)) ∧
    (∀ τ ∈ s, deriv l τ = -(a τ ⨯₃ (deriv (U τ) (a τ 2) • ![0, 0, 1])))

/-- Definitional expansion of `IsSphereTopSolOn`. -/
theorem isSphereTopSolOn_def (U : ℝ → ℝ → ℝ) (a l : ℝ → Fin 3 → ℝ) (s : Set ℝ) :
    IsSphereTopSolOn U a l s = (IsOpen s ∧ ContDiffOn ℝ 2 a s ∧ ContDiffOn ℝ 2 l s ∧
      (∀ τ ∈ s, a τ ⬝ᵥ a τ = 1) ∧ (∀ τ ∈ s, deriv a τ = -(a τ ⨯₃ l τ)) ∧
      (∀ τ ∈ s, deriv l τ = -(a τ ⨯₃ (deriv (U τ) (a τ 2) • ![0, 0, 1])))) := rfl

/-- Characterization of `IsSphereTopSolOn`. -/
@[simp, grind =]
theorem isSphereTopSolOn_iff {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ} {s : Set ℝ} :
    IsSphereTopSolOn U a l s ↔ IsOpen s ∧ ContDiffOn ℝ 2 a s ∧ ContDiffOn ℝ 2 l s ∧
      (∀ τ ∈ s, a τ ⬝ᵥ a τ = 1) ∧ (∀ τ ∈ s, deriv a τ = -(a τ ⨯₃ l τ)) ∧
      (∀ τ ∈ s, deriv l τ = -(a τ ⨯₃ (deriv (U τ) (a τ 2) • ![0, 0, 1]))) := Iff.rfl

section Accessors
variable {U : ℝ → ℝ → ℝ} {a a₁ a₂ l l₁ l₂ : ℝ → Fin 3 → ℝ} {s t : Set ℝ}

/-- Openness of the time domain of a local $T^*S^2$ solution. -/
theorem IsSphereTopSolOn.isOpen (h : IsSphereTopSolOn U a l s) : IsOpen s := h.1
/-- $C^2$ regularity of the axis trajectory $\mathbf{a}$ on `s`. -/
theorem IsSphereTopSolOn.contDiffOn_a (h : IsSphereTopSolOn U a l s) : ContDiffOn ℝ 2 a s := h.2.1
/-- $C^2$ regularity of the momentum trajectory $\mathbf{l}$ on `s`. -/
theorem IsSphereTopSolOn.contDiffOn_l (h : IsSphereTopSolOn U a l s) : ContDiffOn ℝ 2 l s :=
  h.2.2.1
/-- Unit-sphere constraint $\mathbf{a}(\tau) \cdot \mathbf{a}(\tau) = 1$ on `s`. -/
theorem IsSphereTopSolOn.normSq_a (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    a τ ⬝ᵥ a τ = 1 := h.2.2.2.1 τ hτ
/-- Axis evolution equation $\mathbf{a}'(\tau) = -\mathbf{a}(\tau) \times \mathbf{l}(\tau)$. -/
theorem IsSphereTopSolOn.deriv_a (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    deriv a τ = -(a τ ⨯₃ l τ) := h.2.2.2.2.1 τ hτ
/-- Momentum equation $\mathbf{l}'(\tau) = -\mathbf{a}(\tau) \times (U'(a_z(\tau))\mathbf{e}_z)$. -/
theorem IsSphereTopSolOn.deriv_l (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    deriv l τ = -(a τ ⨯₃ (deriv (U τ) (a τ 2) • ![0, 0, 1])) := h.2.2.2.2.2 τ hτ
/-- Restriction of a local $T^*S^2$ solution to an open subset. -/
theorem IsSphereTopSolOn.mono (h : IsSphereTopSolOn U a l t) (hst : s ⊆ t) (hs : IsOpen s) :
    IsSphereTopSolOn U a l s :=
  ⟨hs, h.contDiffOn_a.mono hst, h.contDiffOn_l.mono hst, fun _ hτ ↦ h.normSq_a (hst hτ),
    fun _ hτ ↦ h.deriv_a (hst hτ), fun _ hτ ↦ h.deriv_l (hst hτ)⟩

/-- Congruence of `IsSphereTopSolOn` under pointwise equality of `a` and `l` on `s`. -/
theorem IsSphereTopSolOn.congr (h : IsSphereTopSolOn U a₁ l₁ s) (ha : EqOn a₁ a₂ s)
    (hl : EqOn l₁ l₂ s) : IsSphereTopSolOn U a₂ l₂ s := by
  refine ⟨h.isOpen, h.contDiffOn_a.congr ha.symm, h.contDiffOn_l.congr hl.symm,
    fun τ hτ ↦ by rw [← ha hτ]; exact h.normSq_a hτ, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have ha_nhds : a₁ =ᶠ[𝓝 τ] a₂ := eventuallyEq_of_mem (h.isOpen.mem_nhds hτ) ha
    rw [← ha_nhds.deriv_eq, ← ha hτ, ← hl hτ]; exact h.deriv_a hτ
  · have hl_nhds : l₁ =ᶠ[𝓝 τ] l₂ := eventuallyEq_of_mem (h.isOpen.mem_nhds hτ) hl
    rw [← hl_nhds.deriv_eq, ← ha hτ]; exact h.deriv_l hτ

/-- Coordinate $C^2$ regularity of `fun τ ↦ a τ i` on `s`. -/
theorem IsSphereTopSolOn.contDiffOn_a_coord (h : IsSphereTopSolOn U a l s) (i : Fin 3) :
    ContDiffOn ℝ 2 (fun τ ↦ a τ i) s := (contDiffOn_pi.mp h.contDiffOn_a) i
/-- Coordinate $C^2$ regularity of `fun τ ↦ l τ i` on `s`. -/
theorem IsSphereTopSolOn.contDiffOn_l_coord (h : IsSphereTopSolOn U a l s) (i : Fin 3) :
    ContDiffOn ℝ 2 (fun τ ↦ l τ i) s := (contDiffOn_pi.mp h.contDiffOn_l) i
/-- Differentiability of `a` at any point of `s`. -/
theorem IsSphereTopSolOn.differentiableAt_a (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    DifferentiableAt ℝ a τ :=
  (h.contDiffOn_a.contDiffAt (h.isOpen.mem_nhds hτ)).differentiableAt (by decide)
/-- Differentiability of `l` at any point of `s`. -/
theorem IsSphereTopSolOn.differentiableAt_l (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    DifferentiableAt ℝ l τ :=
  (h.contDiffOn_l.contDiffAt (h.isOpen.mem_nhds hτ)).differentiableAt (by decide)
/-- `HasDerivAt` form of $\mathbf{a}' = -\mathbf{a} \times \mathbf{l}$. -/
theorem IsSphereTopSolOn.hasDerivAt_a (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt a (-(a τ ⨯₃ l τ)) τ := by
  rw [← h.deriv_a hτ]; exact (h.differentiableAt_a hτ).hasDerivAt
/-- `HasDerivAt` form of $\mathbf{l}' = -\mathbf{a} \times (U'(a_z)\mathbf{e}_z)$. -/
theorem IsSphereTopSolOn.hasDerivAt_l (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt l (-(a τ ⨯₃ (deriv (U τ) (a τ 2) • ![0, 0, 1]))) τ := by
  rw [← h.deriv_l hτ]; exact (h.differentiableAt_l hτ).hasDerivAt
/-- Componentwise `HasDerivAt` for $a_x$: $a_x' = a_z l_y - a_y l_z$. -/
theorem IsSphereTopSolOn.hasDerivAt_a_zero (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ a t 0) (a τ 2 * l τ 1 - a τ 1 * l τ 2) τ :=
  ((hasDerivAt_pi.mp (h.hasDerivAt_a hτ)) 0).congr_deriv (by simp [cross_apply])
/-- Componentwise `HasDerivAt` for $a_y$: $a_y' = a_x l_z - a_z l_x$. -/
theorem IsSphereTopSolOn.hasDerivAt_a_one (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ a t 1) (a τ 0 * l τ 2 - a τ 2 * l τ 0) τ :=
  ((hasDerivAt_pi.mp (h.hasDerivAt_a hτ)) 1).congr_deriv (by simp [cross_apply])
/-- Componentwise `HasDerivAt` for $a_z$: $a_z' = a_y l_x - a_x l_y$. -/
theorem IsSphereTopSolOn.hasDerivAt_a_two (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ a t 2) (a τ 1 * l τ 0 - a τ 0 * l τ 1) τ :=
  ((hasDerivAt_pi.mp (h.hasDerivAt_a hτ)) 2).congr_deriv (by simp [cross_apply])
/-- Componentwise `HasDerivAt` for $l_x$: $l_x' = -U'(a_z) a_y$. -/
theorem IsSphereTopSolOn.hasDerivAt_l_zero (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ l t 0) (-deriv (U τ) (a τ 2) * a τ 1) τ :=
  ((hasDerivAt_pi.mp (h.hasDerivAt_l hτ)) 0).congr_deriv (by simp [cross_apply]; ring)
/-- Componentwise `HasDerivAt` for $l_y$: $l_y' = U'(a_z) a_x$. -/
theorem IsSphereTopSolOn.hasDerivAt_l_one (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ l t 1) (deriv (U τ) (a τ 2) * a τ 0) τ :=
  ((hasDerivAt_pi.mp (h.hasDerivAt_l hτ)) 1).congr_deriv (by simp [cross_apply]; ring)
/-- Componentwise `HasDerivAt` for $l_z$: $l_z' = 0$. -/
theorem IsSphereTopSolOn.hasDerivAt_l_two (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ l t 2) 0 τ :=
  ((hasDerivAt_pi.mp (h.hasDerivAt_l hτ)) 2).congr_deriv (by simp [cross_apply])
end Accessors

/-- Time-scaled harmonic Lagrange-top potential $U(\tau, z) = c e^\tau z + d e^{2\tau} z^2$. -/
noncomputable def sphereHarmonicTimePot (c d τ z : ℝ) : ℝ :=
  harmonicPotential (c * Real.exp τ) (d * Real.exp (2 * τ)) z

/-- Definitional expansion of `sphereHarmonicTimePot`. -/
theorem sphereHarmonicTimePot_def (c d τ z : ℝ) :
    sphereHarmonicTimePot c d τ z =
      harmonicPotential (c * Real.exp τ) (d * Real.exp (2 * τ)) z := rfl

/-- Evaluation formula for `sphereHarmonicTimePot`. -/
@[simp, grind =]
theorem sphereHarmonicTimePot_apply (c d τ z : ℝ) :
    sphereHarmonicTimePot c d τ z = c * Real.exp τ * z + d * Real.exp (2 * τ) * z ^ 2 := rfl

/-- Setting $\tau = 0$ in `sphereHarmonicTimePot` recovers the autonomous `harmonicPotential`. -/
theorem sphereHarmonicTimePot_zero (c d z : ℝ) :
    sphereHarmonicTimePot c d 0 z = harmonicPotential c d z := by
  simp [sphereHarmonicTimePot_apply, harmonicPotential_apply]

/-- Spatial derivative $\partial_z U(\tau, z) = c e^\tau + 2 d e^{2\tau} z$ of
`sphereHarmonicTimePot`. -/
theorem hasDerivAt_sphereHarmonicTimePot (c d τ z : ℝ) :
    HasDerivAt (sphereHarmonicTimePot c d τ)
      (c * Real.exp τ + 2 * d * Real.exp (2 * τ) * z) z :=
  (hasDerivAt_harmonicPotential (c * Real.exp τ) (d * Real.exp (2 * τ)) z).congr_deriv (by ring)

/-- Exact `deriv` of `sphereHarmonicTimePot c d τ`. -/
@[simp]
theorem deriv_sphereHarmonicTimePot (c d τ z : ℝ) :
    deriv (sphereHarmonicTimePot c d τ) z = c * Real.exp τ + 2 * d * Real.exp (2 * τ) * z :=
  (hasDerivAt_sphereHarmonicTimePot c d τ z).deriv

/-- Time-dependent $T^*S^2$ potential corresponding to $P_V$:
$U(\tau, z) = -\left(\frac{1}{2}\gamma e^\tau z + \frac{1}{4}\delta e^{2\tau} z^2\right)$. -/
noncomputable def spherePainlevePot (γ δ τ z : ℝ) : ℝ :=
  -((1 / 2 : ℝ) * γ * Real.exp τ * z + (1 / 4 : ℝ) * δ * Real.exp (2 * τ) * z ^ 2)

/-- Definitional expansion of `spherePainlevePot`. -/
theorem spherePainlevePot_def (γ δ τ z : ℝ) : spherePainlevePot γ δ τ z =
    -((1 / 2 : ℝ) * γ * Real.exp τ * z + (1 / 4 : ℝ) * δ * Real.exp (2 * τ) * z ^ 2) := rfl

/-- Evaluation formula for `spherePainlevePot`. -/
@[simp, grind =]
theorem spherePainlevePot_apply (γ δ τ z : ℝ) : spherePainlevePot γ δ τ z =
    -((1 / 2 : ℝ) * γ * Real.exp τ * z + (1 / 4 : ℝ) * δ * Real.exp (2 * τ) * z ^ 2) := rfl

/-- Identification of `spherePainlevePot` with `sphereHarmonicTimePot`. -/
theorem spherePainlevePot_eq_sphereHarmonicTimePot (γ δ τ z : ℝ) :
    spherePainlevePot γ δ τ z =
      sphereHarmonicTimePot (-(1 / 2 : ℝ) * γ) (-(1 / 4 : ℝ) * δ) τ z := by
  simp only [spherePainlevePot_apply, sphereHarmonicTimePot_apply]; ring

/-- Spatial derivative of `spherePainlevePot γ δ τ`. -/
theorem hasDerivAt_spherePainlevePot (γ δ τ z : ℝ) :
    HasDerivAt (spherePainlevePot γ δ τ)
      (-(1 / 2 : ℝ) * γ * Real.exp τ - (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z) z := by
  have hd := hasDerivAt_sphereHarmonicTimePot (-(1 / 2 : ℝ) * γ) (-(1 / 4 : ℝ) * δ) τ z
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
    spherePainlevePot_eq_sphereHarmonicTimePot γ δ τ x)).congr_deriv (by ring)

/-- Exact `deriv` of `spherePainlevePot γ δ τ`. -/
@[simp]
theorem deriv_spherePainlevePot (γ δ τ z : ℝ) :
    deriv (spherePainlevePot γ δ τ) z =
      -(1 / 2 : ℝ) * γ * Real.exp τ - (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * z :=
  (hasDerivAt_spherePainlevePot γ δ τ z).deriv

end EulerPoissonDefs

/-! ### 2. Conservation Laws and Non-Autonomous Energy Rate -/

section ConservationLaws

private lemma dotProduct_three (u v : Fin 3 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private lemma hasDerivAt_dotProduct_three {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {τ : ℝ}
    (hu : HasDerivAt u u' τ) (hv : HasDerivAt v v' τ) :
    HasDerivAt (fun t ↦ u t ⬝ᵥ v t) (u' ⬝ᵥ v τ + u τ ⬝ᵥ v') τ := by
  have hu_i := hasDerivAt_pi.mp hu; have hv_i := hasDerivAt_pi.mp hv
  refine ((((hu_i 0).mul (hv_i 0)).add ((hu_i 1).mul (hv_i 1))).add
    ((hu_i 2).mul (hv_i 2))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ dotProduct_three (u t) (v t)) |>.congr_deriv ?_
  rw [dotProduct_three, dotProduct_three]; ring

private lemma const_of_hasDerivAt_zero_on {f : ℝ → ℝ} {s : Set ℝ} (hs_conn : IsPreconnected s)
    (hf : ∀ t ∈ s, HasDerivAt f 0 t) {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ s) (hτ₂ : τ₂ ∈ s) :
    f τ₁ = f τ₂ := by
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ 0)
    (C := 0) (fun t ht ↦ (hf t ht).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.1 hs_conn).convex hτ₂ hτ₁
  simpa [sub_eq_zero] using hd

variable {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ} {s : Set ℝ}

/-- Tangency of $\mathbf{a}' = -\mathbf{a} \times \mathbf{l}$ to concentric spheres:
$\frac{d}{d\tau}(\mathbf{a}(\tau) \cdot \mathbf{a}(\tau)) = 0$. -/
theorem IsSphereTopSolOn.hasDerivAt_normSq_a (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ a t ⬝ᵥ a t) 0 τ := by
  refine (hasDerivAt_dotProduct_three (h.hasDerivAt_a hτ) (h.hasDerivAt_a hτ)).congr_deriv ?_
  rw [dotProduct_comm (-(a τ ⨯₃ l τ)) (a τ)]; simp

/-- Vanishing of `deriv (fun τ ↦ a τ ⬝ᵥ a τ) τ` along `IsSphereTopSolOn`. -/
theorem IsSphereTopSolOn.deriv_normSq_a (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    deriv (fun t ↦ a t ⬝ᵥ a t) τ = 0 := (h.hasDerivAt_normSq_a hτ).deriv

/-- Zero derivative of the Casimir $L_3 = \mathbf{a}(\tau) \cdot \mathbf{l}(\tau)$. -/
theorem IsSphereTopSolOn.hasDerivAt_dot_a_l (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ a t ⬝ᵥ l t) 0 τ := by
  refine (hasDerivAt_dotProduct_three (h.hasDerivAt_a hτ) (h.hasDerivAt_l hτ)).congr_deriv ?_
  rw [dotProduct_comm (-(a τ ⨯₃ l τ)) (l τ)]; simp [dot_cross_self]

/-- **Conservation of $L_3 = \mathbf{a} \cdot \mathbf{l}$** on preconnected open domains `s`. -/
theorem IsSphereTopSolOn.dot_a_l_const (h : IsSphereTopSolOn U a l s) (hs_conn : IsPreconnected s)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ s) (hτ₂ : τ₂ ∈ s) : a τ₁ ⬝ᵥ l τ₁ = a τ₂ ⬝ᵥ l τ₂ :=
  const_of_hasDerivAt_zero_on hs_conn (fun _ ht ↦ h.hasDerivAt_dot_a_l ht) hτ₁ hτ₂

/-- **Conservation of $l_z = l_2$** on preconnected open domains `s`. -/
theorem IsSphereTopSolOn.lz_const (h : IsSphereTopSolOn U a l s) (hs_conn : IsPreconnected s)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ s) (hτ₂ : τ₂ ∈ s) : l τ₁ 2 = l τ₂ 2 :=
  const_of_hasDerivAt_zero_on hs_conn (fun _ ht ↦ h.hasDerivAt_l_two ht) hτ₁ hτ₂

/-- Kinetic energy rate $\frac{d}{d\tau}\left(\frac{1}{2}|\mathbf{l}|^2\right) = -U'(a_z) a_z'$. -/
theorem IsSphereTopSolOn.hasDerivAt_kinetic (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ (1 / 2 : ℝ) * (l t ⬝ᵥ l t))
      (-deriv (U τ) (a τ 2) * deriv (fun t ↦ a t 2) τ) τ := by
  refine ((hasDerivAt_dotProduct_three (h.hasDerivAt_l hτ) (h.hasDerivAt_l hτ)).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  rw [(h.hasDerivAt_a_two hτ).deriv, dotProduct_three, dotProduct_three]
  simp only [cross_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Energy rate along `IsSphereTopSolOn` given the total derivative of `t ↦ U t (a t 2)`. -/
theorem IsSphereTopSolOn.hasDerivAt_energy_of_hasDerivAt_pot (h : IsSphereTopSolOn U a l s)
    {τ dUt : ℝ} (hτ : τ ∈ s)
    (hU : HasDerivAt (fun t ↦ U t (a t 2))
      (dUt + deriv (U τ) (a τ 2) * deriv (fun t ↦ a t 2) τ) τ) :
    HasDerivAt (fun t ↦ sphereTopHam (U t) (a t) (l t)) dUt τ :=
  ((h.hasDerivAt_kinetic hτ).add hU).congr_deriv (by ring)

/-- **Non-autonomous energy balance on $T^*S^2$:** if `Function.uncurry U` is differentiable at
`(τ, a τ 2)` with partial time derivative `dUt`, then $H'(\tau) = \partial_\tau U(\tau, a_z)$. -/
theorem IsSphereTopSolOn.hasDerivAt_energy (h : IsSphereTopSolOn U a l s) {τ dUt : ℝ} (hτ : τ ∈ s)
    (hU_diff : DifferentiableAt ℝ (Function.uncurry U) (τ, a τ 2))
    (hUt : HasDerivAt (fun t ↦ U t (a τ 2)) dUt τ) :
    HasDerivAt (fun t ↦ sphereTopHam (U t) (a t) (l t)) dUt τ := by
  let L := fderiv ℝ (Function.uncurry U) (τ, a τ 2)
  have hfU : HasFDerivAt (Function.uncurry U) L (τ, a τ 2) := hU_diff.hasFDerivAt
  have h_t := hfU.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ (a τ 2)))
  have h_z : HasDerivAt (U τ) (L (0, 1)) (a τ 2) :=
    hfU.comp_hasDerivAt (a τ 2) ((hasDerivAt_const (a τ 2) τ).prodMk (hasDerivAt_id (a τ 2)))
  have haz := ((hasDerivAt_pi.mp (h.hasDerivAt_a hτ)) 2).differentiableAt.hasDerivAt
  have h_tot := hfU.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk haz)
  have hsplit : (1, deriv (fun t ↦ a t 2) τ) =
      (1, (0 : ℝ)) + deriv (fun t ↦ a t 2) τ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hL_eq : L (1, deriv (fun t ↦ a t 2) τ) =
      dUt + deriv (U τ) (a τ 2) * deriv (fun t ↦ a t 2) τ := by
    rw [hsplit, map_add, map_smul, smul_eq_mul, hUt.unique h_t, h_z.deriv, mul_comm]
  exact h.hasDerivAt_energy_of_hasDerivAt_pot hτ (hL_eq ▸ h_tot)

/-- Specialization of `hasDerivAt_energy` to $U(\tau, z) = -(\gamma e^\tau / 2) z$, giving
$H'(\tau) = -(\gamma e^\tau / 2) a_z(\tau)$. -/
theorem IsSphereTopSolOn.hasDerivAt_energy_linear_exp {γ : ℝ}
    (h : IsSphereTopSolOn (fun τ z ↦ -(γ * Real.exp τ / 2) * z) a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ sphereTopHam (fun z ↦ -(γ * Real.exp t / 2) * z) (a t) (l t))
      (-(γ * Real.exp τ / 2) * a τ 2) τ := by
  have haz := ((hasDerivAt_pi.mp (h.hasDerivAt_a hτ)) 2).differentiableAt.hasDerivAt
  have hcoef : HasDerivAt (fun t ↦ -(γ * Real.exp t / 2)) (-(γ * Real.exp τ / 2)) τ :=
    ((((Real.hasDerivAt_exp τ).const_mul γ).div_const 2).neg).congr_deriv (by ring)
  have huz : deriv (fun z : ℝ ↦ -(γ * Real.exp τ / 2) * z) (a τ 2) = -(γ * Real.exp τ / 2) := by
    simp
  exact h.hasDerivAt_energy_of_hasDerivAt_pot hτ ((hcoef.mul haz).congr_deriv (by rw [huz]))

/-- Specialization of `hasDerivAt_energy` to `spherePainlevePot γ δ`. -/
theorem IsSphereTopSolOn.hasDerivAt_energy_spherePainlevePot {γ δ : ℝ}
    (h : IsSphereTopSolOn (spherePainlevePot γ δ) a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ sphereTopHam (spherePainlevePot γ δ t) (a t) (l t))
      (-(1 / 2 : ℝ) * γ * Real.exp τ * a τ 2 -
        (1 / 2 : ℝ) * δ * Real.exp (2 * τ) * a τ 2 ^ 2) τ := by
  have haz := ((hasDerivAt_pi.mp (h.hasDerivAt_a hτ)) 2).differentiableAt.hasDerivAt
  have hexp2 : HasDerivAt (fun t ↦ Real.exp (2 * t)) (2 * Real.exp (2 * τ)) τ :=
    ((Real.hasDerivAt_exp (2 * τ)).comp τ ((hasDerivAt_id τ).const_mul (2 : ℝ))).congr_deriv
      (by ring)
  have ht1 := ((Real.hasDerivAt_exp τ).const_mul ((1 / 2 : ℝ) * γ)).mul haz
  have ht2 := (hexp2.const_mul ((1 / 4 : ℝ) * δ)).mul (haz.pow 2)
  refine h.hasDerivAt_energy_of_hasDerivAt_pot hτ (((ht1.add ht2).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by
      simp [spherePainlevePot_apply, Pi.pow_apply])).congr_deriv ?_)
  simp only [Pi.pow_apply, deriv_spherePainlevePot]; ring

/-- Zero energy derivative for an autonomous potential `U₀`. -/
theorem IsSphereTopSolOn.hasDerivAt_energy_autonomous {U₀ : ℝ → ℝ}
    (h : IsSphereTopSolOn (fun _ ↦ U₀) a l s) {τ : ℝ} (hτ : τ ∈ s)
    (hU₀ : DifferentiableAt ℝ U₀ (a τ 2)) :
    HasDerivAt (fun t ↦ sphereTopHam U₀ (a t) (l t)) 0 τ :=
  h.hasDerivAt_energy_of_hasDerivAt_pot hτ
    ((hU₀.hasDerivAt.comp τ
      ((hasDerivAt_pi.mp (h.hasDerivAt_a hτ)) 2).differentiableAt.hasDerivAt).congr_deriv
      (by ring))

/-- **Conservation of energy** on preconnected open domains `s` for autonomous `U₀`. -/
theorem IsSphereTopSolOn.energy_const {U₀ : ℝ → ℝ}
    (h : IsSphereTopSolOn (fun _ ↦ U₀) a l s) (hs_conn : IsPreconnected s)
    (hU₀ : ∀ τ ∈ s, DifferentiableAt ℝ U₀ (a τ 2)) {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ s) (hτ₂ : τ₂ ∈ s) :
    sphereTopHam U₀ (a τ₁) (l τ₁) = sphereTopHam U₀ (a τ₂) (l τ₂) :=
  const_of_hasDerivAt_zero_on hs_conn (fun _ ht ↦ h.hasDerivAt_energy_autonomous ht (hU₀ _ ht))
    hτ₁ hτ₂

end ConservationLaws

/-! ### 3. $S^1$ Rotational Symmetry About the $z$-Axis -/

section RotationalSymmetry

/-- Equivariance of the cross product under rotations `Dynamics.rotMatZ φ` about the $z$-axis. -/
theorem rotMatZ_mulVec_cross (φ : ℝ) (u v : Fin 3 → ℝ) :
    Dynamics.rotMatZ φ *ᵥ (u ⨯₃ v) = (Dynamics.rotMatZ φ *ᵥ u) ⨯₃ (Dynamics.rotMatZ φ *ᵥ v) :=
  (Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup
    (Dynamics.rotMatZ_mem_specialOrthogonalGroup φ) u v).symm

/-- `Dynamics.rotMatZ φ` preserves the third coordinate. -/
@[simp]
theorem rotMatZ_mulVec_two (φ : ℝ) (u : Fin 3 → ℝ) : (Dynamics.rotMatZ φ *ᵥ u) 2 = u 2 := by
  simp [Matrix.mulVec, dotProduct_three, Dynamics.rotMatZ_apply]

/-- `Dynamics.rotMatZ φ` fixes the vertical unit vector `![0, 0, 1]`. -/
@[simp]
theorem rotMatZ_mulVec_e2 (φ : ℝ) :
    Dynamics.rotMatZ φ *ᵥ (![0, 0, 1] : Fin 3 → ℝ) = ![0, 0, 1] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Dynamics.rotMatZ_apply]

/-- `Dynamics.rotMatZ φ` preserves the Euclidean dot product on `Fin 3 → ℝ`. -/
theorem rotMatZ_mulVec_dotProduct (φ : ℝ) (u v : Fin 3 → ℝ) :
    (Dynamics.rotMatZ φ *ᵥ u) ⬝ᵥ (Dynamics.rotMatZ φ *ᵥ v) = u ⬝ᵥ v := by
  simp only [Matrix.mulVec, dotProduct_three, Dynamics.rotMatZ_apply]
  linear_combination (u 0 * v 0 + u 1 * v 1) * Real.sin_sq_add_cos_sq φ

/-- Invariance of `sphereTopHam` under simultaneous rotation of `a` and `l` about the $z$-axis. -/
theorem sphereTopHam_rotMatZ (U : ℝ → ℝ) (φ : ℝ) (a l : Fin 3 → ℝ) :
    sphereTopHam U (Dynamics.rotMatZ φ *ᵥ a) (Dynamics.rotMatZ φ *ᵥ l) = sphereTopHam U a l := by
  simp [sphereTopHam_apply, rotMatZ_mulVec_dotProduct]

/-- **$S^1$ symmetry of the $T^*S^2$ Euler–Poisson equations:** rotating both $\mathbf{a}$ and
$\mathbf{l}$ by any constant angle $\varphi$ about the $z$-axis maps solutions to solutions. -/
theorem IsSphereTopSolOn.rotMatZ {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (h : IsSphereTopSolOn U a l s) (φ : ℝ) :
    IsSphereTopSolOn U (fun τ ↦ Dynamics.rotMatZ φ *ᵥ a τ)
      (fun τ ↦ Dynamics.rotMatZ φ *ᵥ l τ) s := by
  let R : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (Matrix.mulVecLin (Dynamics.rotMatZ φ)).toContinuousLinearMap
  have hR_apply : ∀ v : Fin 3 → ℝ, R v = Dynamics.rotMatZ φ *ᵥ v := fun _ ↦ rfl
  refine ⟨h.isOpen, R.contDiff.comp_contDiffOn h.contDiffOn_a,
    R.contDiff.comp_contDiffOn h.contDiffOn_l,
    fun τ hτ ↦ by rw [rotMatZ_mulVec_dotProduct]; exact h.normSq_a hτ,
    fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have ha_d := (R.hasFDerivAt.comp_hasDerivAt τ (h.hasDerivAt_a hτ)).deriv
    change deriv (⇑R ∘ a) τ = _
    rw [ha_d, hR_apply, Matrix.mulVec_neg, rotMatZ_mulVec_cross]
  · have hl_d := (R.hasFDerivAt.comp_hasDerivAt τ (h.hasDerivAt_l hτ)).deriv
    change deriv (⇑R ∘ l) τ = _
    rw [hl_d, hR_apply, Matrix.mulVec_neg, rotMatZ_mulVec_cross, Matrix.mulVec_smul,
      rotMatZ_mulVec_e2]
    dsimp only
    rw [rotMatZ_mulVec_two]

end RotationalSymmetry

/-! ### 4. Equivalence with $z$-$P_V$, Euler-Angle Reduction, Möbius Identity & Sleeping Tops -/

section PainleveReductionAndPoles

private lemma a_xy_normSq_eq_one_sub_sq {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) :
    a 0 ^ 2 + a 1 ^ 2 = 1 - a 2 ^ 2 := by rw [dotProduct_three] at ha; linear_combination ha

private lemma az_mem_Ioo_of_normSq_eq_one {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1)
    (h1 : a 2 ≠ 1) (hm1 : a 2 ≠ -1) : a 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hxy : 0 ≤ a 0 ^ 2 + a 1 ^ 2 := by positivity
  have hsq : a 2 ^ 2 ≤ 1 := by linarith [a_xy_normSq_eq_one_sub_sq ha]
  rcases abs_le.mp ((sq_le_one_iff_abs_le_one (a 2)).mp hsq) with ⟨hl, hu⟩
  exact ⟨lt_of_le_of_ne hl hm1.symm, lt_of_le_of_ne hu h1⟩

private lemma a_xy_dot_l_xy_eq (a l : Fin 3 → ℝ) :
    a 0 * l 0 + a 1 * l 1 = a ⬝ᵥ l - a 2 * l 2 := by rw [dotProduct_three]; ring

private lemma xy_lagrange_identity (ax ay lx ly : ℝ) :
    (ax * lx + ay * ly) ^ 2 + (ax * ly - ay * lx) ^ 2 =
      (ax ^ 2 + ay ^ 2) * (lx ^ 2 + ly ^ 2) := by ring

/-- Planar cross-product identity $a_x l_y - a_y l_x = -a_z'$ along `IsSphereTopSolOn`. -/
theorem IsSphereTopSolOn.a_xy_cross_l_xy_eq_neg_deriv_az {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    a τ 0 * l τ 1 - a τ 1 * l τ 0 = -deriv (fun t ↦ a t 2) τ := by
  rw [(h.hasDerivAt_a_two hτ).deriv]; ring

/-- Elimination of $l_x^2 + l_y^2$ along `IsSphereTopSolOn`:
$(1 - a_z^2)(l_x^2 + l_y^2) = (L_3 - a_z l_z)^2 + (a_z')^2$. -/
theorem IsSphereTopSolOn.one_sub_sq_mul_l_xy_normSq {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    (1 - a τ 2 ^ 2) * (l τ 0 ^ 2 + l τ 1 ^ 2) =
      (a τ ⬝ᵥ l τ - a τ 2 * l τ 2) ^ 2 + deriv (fun t ↦ a t 2) τ ^ 2 := by
  rw [← a_xy_normSq_eq_one_sub_sq (h.normSq_a hτ), ← xy_lagrange_identity,
    a_xy_dot_l_xy_eq, h.a_xy_cross_l_xy_eq_neg_deriv_az hτ, neg_sq]

/-- Identification of the $T^*S^2$ Hamiltonian with `zPainleveVHam` away from $a_z = \pm 1$. -/
theorem IsSphereTopSolOn.sphereTopHam_eq_zPainleveVHam {γ δ pPlus pMinus : ℝ}
    {a l : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (h : IsSphereTopSolOn (spherePainlevePot γ δ) a l s) {τ : ℝ} (hτ : τ ∈ s)
    (h1 : a τ 2 ≠ 1) (hm1 : a τ 2 ≠ -1)
    (hL3 : a τ ⬝ᵥ l τ = pPlus - pMinus) (hlz : l τ 2 = pPlus + pMinus) :
    sphereTopHam (spherePainlevePot γ δ τ) (a τ) (l τ) =
      zPainleveVHam (-pMinus ^ 2) (-pPlus ^ 2) γ δ τ (a τ 2)
        (deriv (fun t ↦ a t 2) τ / (1 - a τ 2 ^ 2)) := by
  have hIoo := az_mem_Ioo_of_normSq_eq_one (h.normSq_a hτ) h1 hm1
  have h1p : 1 + a τ 2 ≠ 0 := by linarith [hIoo.1]
  have h1m : 1 - a τ 2 ≠ 0 := by linarith [hIoo.2]
  have h1sq : 1 - a τ 2 ^ 2 ≠ 0 := by nlinarith [hIoo.1, hIoo.2]
  have hlxy := h.one_sub_sq_mul_l_xy_normSq hτ
  rw [hL3, hlz] at hlxy
  have hlxy_eq : l τ 0 ^ 2 + l τ 1 ^ 2 =
      ((pPlus - pMinus - a τ 2 * (pPlus + pMinus)) ^ 2 + deriv (fun t ↦ a t 2) τ ^ 2) /
        (1 - a τ 2 ^ 2) := by rw [eq_div_iff h1sq, mul_comm]; exact hlxy
  rw [sphereTopHam_apply, zPainleveVHam_def, spherePainlevePot_apply, dotProduct_three,
    show l τ 0 * l τ 0 + l τ 1 * l τ 1 + l τ 2 * l τ 2 = (l τ 0 ^ 2 + l τ 1 ^ 2) + l τ 2 ^ 2 by
      ring, hlxy_eq, hlz]
  field_simp [h1p, h1m, h1sq]; ring

/-- Second derivative of $a_z(\tau)$ along any `IsSphereTopSolOn` trajectory:
$a_z'' = l_z (L_3 - a_z l_z) - a_z (l_x^2 + l_y^2) - (1 - a_z^2) U'(a_z)$. -/
theorem IsSphereTopSolOn.deriv_deriv_az_eq {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    deriv (deriv (fun t ↦ a t 2)) τ =
      l τ 2 * (a τ ⬝ᵥ l τ - a τ 2 * l τ 2) - a τ 2 * (l τ 0 ^ 2 + l τ 1 ^ 2) -
        (1 - a τ 2 ^ 2) * deriv (U τ) (a τ 2) := by
  have hd_nhds : deriv (fun t ↦ a t 2) =ᶠ[𝓝 τ] fun t ↦ a t 1 * l t 0 - a t 0 * l t 1 :=
    eventuallyEq_of_mem (h.isOpen.mem_nhds hτ) fun t ht ↦ (h.hasDerivAt_a_two ht).deriv
  have hd2 := ((h.hasDerivAt_a_one hτ).mul (h.hasDerivAt_l_zero hτ)).sub
    ((h.hasDerivAt_a_zero hτ).mul (h.hasDerivAt_l_one hτ))
  rw [(hd2.congr_of_eventuallyEq hd_nhds).deriv, ← a_xy_normSq_eq_one_sub_sq (h.normSq_a hτ),
    ← a_xy_dot_l_xy_eq]; ring

/-- **Reduction from $T^*S^2$ to algebraic $z$-$P_V$ (`eqn:PVz`):** along any solution of
`IsSphereTopSolOn (spherePainlevePot γ δ) a l s` with $L_3 = \mathbf{a}\cdot\mathbf{l} =
p_+ - p_-$ and $l_z = p_+ + p_-$, $z(\tau) = a_z(\tau)$ satisfies
`IsZPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) γ δ` on $\{ \tau \in s \mid a_z(\tau) \neq \pm 1 \}$. -/
theorem IsSphereTopSolOn.isZPainleveVOn {γ δ pPlus pMinus : ℝ} {a l : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (h : IsSphereTopSolOn (spherePainlevePot γ δ) a l s)
    (hL3 : ∀ τ ∈ s, a τ ⬝ᵥ l τ = pPlus - pMinus) (hlz : ∀ τ ∈ s, l τ 2 = pPlus + pMinus) :
    IsZPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) γ δ (fun τ ↦ a τ 2)
      {τ ∈ s | a τ 2 ≠ 1 ∧ a τ 2 ≠ -1} := by
  let s' := {τ ∈ s | a τ 2 ≠ 1 ∧ a τ 2 ≠ -1}
  have hs'_open : IsOpen s' := (h.contDiffOn_a_coord 2).continuousOn.isOpen_inter_preimage
    h.isOpen ((isClosed_singleton.isOpen_compl).inter (isClosed_singleton.isOpen_compl))
  refine ⟨hs'_open, (h.contDiffOn_a_coord 2).mono (fun _ hτ ↦ hτ.1), fun τ hτ ↦
    az_mem_Ioo_of_normSq_eq_one (h.normSq_a hτ.1) hτ.2.1 hτ.2.2, fun τ hτ ↦ ?_⟩
  have hIoo := az_mem_Ioo_of_normSq_eq_one (h.normSq_a hτ.1) hτ.2.1 hτ.2.2
  have h1p : 1 + a τ 2 ≠ 0 := by linarith [hIoo.1]
  have h1m : 1 - a τ 2 ≠ 0 := by linarith [hIoo.2]
  have h1sq : 1 - a τ 2 ^ 2 ≠ 0 := by nlinarith [hIoo.1, hIoo.2]
  have hlxy := h.one_sub_sq_mul_l_xy_normSq hτ.1
  rw [hL3 τ hτ.1, hlz τ hτ.1] at hlxy
  have hlxy_eq : l τ 0 ^ 2 + l τ 1 ^ 2 =
      ((pPlus - pMinus - a τ 2 * (pPlus + pMinus)) ^ 2 + deriv (fun t ↦ a t 2) τ ^ 2) /
        (1 - a τ 2 ^ 2) := by rw [eq_div_iff h1sq, mul_comm]; exact hlxy
  rw [h.deriv_deriv_az_eq hτ.1, deriv_spherePainlevePot, hL3 τ hτ.1, hlz τ hτ.1, hlxy_eq]
  field_simp [h1p, h1m, h1sq]; ring

/-- Preconnected-domain specialization of `IsSphereTopSolOn.isZPainleveVOn` using conservation of
$L_3$ and $l_z$ from a single basepoint `τ₀ ∈ s`. -/
theorem IsSphereTopSolOn.isZPainleveVOn_of_isPreconnected {γ δ pPlus pMinus : ℝ}
    {a l : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (h : IsSphereTopSolOn (spherePainlevePot γ δ) a l s) (hs_conn : IsPreconnected s)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ s) (hL3 : a τ₀ ⬝ᵥ l τ₀ = pPlus - pMinus)
    (hlz : l τ₀ 2 = pPlus + pMinus) :
    IsZPainleveVOn (-pMinus ^ 2) (-pPlus ^ 2) γ δ (fun τ ↦ a τ 2)
      {τ ∈ s | a τ 2 ≠ 1 ∧ a τ 2 ≠ -1} :=
  h.isZPainleveVOn (fun _ hτ ↦ (h.dot_a_l_const hs_conn hτ hτ₀).trans hL3)
    (fun _ hτ ↦ (h.lz_const hs_conn hτ hτ₀).trans hlz)

/-- Symmetry axis $\mathbf{a} = R(\varphi, \theta, \psi)\mathbf{e}_z \in S^2$ in Euler angles. -/
noncomputable def eulerToSphereA (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Dynamics.eulerZXZ (q 0) (q 1) (q 2) *ᵥ ![0, 0, 1]

/-- Definitional expansion of `eulerToSphereA`. -/
theorem eulerToSphereA_def (q : Fin 3 → ℝ) :
    eulerToSphereA q = Dynamics.eulerZXZ (q 0) (q 1) (q 2) *ᵥ ![0, 0, 1] := rfl

/-- Explicit coordinate formula for `eulerToSphereA`. -/
@[simp, grind =]
theorem eulerToSphereA_apply (q : Fin 3 → ℝ) : eulerToSphereA q =
    ![Real.sin (q 0) * Real.sin (q 1), -Real.cos (q 0) * Real.sin (q 1), Real.cos (q 1)] := by
  rw [eulerToSphereA_def, Dynamics.eulerZXZ_mulVec_e2]

/-- Spatial momentum $\mathbf{l} \in \mathbb{R}^3$ reduced from Euler-angle coordinates $(q, p)$. -/
noncomputable def eulerToSphereL (q p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 1 * Real.cos (q 0) + ((p 2 - p 0 * Real.cos (q 1)) / Real.sin (q 1)) * Real.sin (q 0),
    p 1 * Real.sin (q 0) - ((p 2 - p 0 * Real.cos (q 1)) / Real.sin (q 1)) * Real.cos (q 0), p 0]

/-- Definitional expansion of `eulerToSphereL`. -/
theorem eulerToSphereL_def (q p : Fin 3 → ℝ) : eulerToSphereL q p =
  ![p 1 * Real.cos (q 0) + ((p 2 - p 0 * Real.cos (q 1)) / Real.sin (q 1)) * Real.sin (q 0),
    p 1 * Real.sin (q 0) - ((p 2 - p 0 * Real.cos (q 1)) / Real.sin (q 1)) * Real.cos (q 0),
    p 0] := rfl

/-- Evaluation formula for `eulerToSphereL`. -/
@[simp, grind =]
theorem eulerToSphereL_apply (q p : Fin 3 → ℝ) : eulerToSphereL q p =
  ![p 1 * Real.cos (q 0) + ((p 2 - p 0 * Real.cos (q 1)) / Real.sin (q 1)) * Real.sin (q 0),
    p 1 * Real.sin (q 0) - ((p 2 - p 0 * Real.cos (q 1)) / Real.sin (q 1)) * Real.cos (q 0),
    p 0] := rfl

/-- Dictionary between Euler-angle coordinates and $T^*S^2$ invariants:
$|\mathbf{a}|^2 = 1$, $a_z = \cos\theta$, $\mathbf{a}\cdot\mathbf{l} = p_\psi$, $l_z = p_\varphi$,
and `sphereTopHam` matches `lagrangeTopRoundHam 1`. -/
theorem eulerToSphere_invariants {q p : Fin 3 → ℝ} (hsin : Real.sin (q 1) ≠ 0) (U : ℝ → ℝ) :
    eulerToSphereA q ⬝ᵥ eulerToSphereA q = 1 ∧ eulerToSphereA q 2 = Real.cos (q 1) ∧
      eulerToSphereA q ⬝ᵥ eulerToSphereL q p = p 2 ∧ eulerToSphereL q p 2 = p 0 ∧
      sphereTopHam U (eulerToSphereA q) (eulerToSphereL q p) =
        lagrangeTopRoundHam 1 U (q 1) p := by
  have hs0 := Real.sin_sq_add_cos_sq (q 0); have hs1 := Real.sin_sq_add_cos_sq (q 1)
  refine ⟨?_, by simp, ?_, by simp, ?_⟩
  · simp [eulerToSphereA_apply, dotProduct, Fin.sum_univ_three]
    linear_combination Real.sin (q 1) ^ 2 * hs0 + hs1
  · simp [eulerToSphereA_apply, eulerToSphereL_apply, dotProduct, Fin.sum_univ_three]
    field_simp [hsin]; linear_combination (p 2 - p 0 * Real.cos (q 1)) * hs0
  · simp [sphereTopHam_apply, lagrangeTopRoundHam_apply, eulerToSphereA_apply, eulerToSphereL_apply,
      dotProduct, Fin.sum_univ_three]
    field_simp [hsin]; linear_combination
      (p 1 ^ 2 * Real.sin (q 1) ^ 2 + (p 2 - p 0 * Real.cos (q 1)) ^ 2) * hs0 + p 0 ^ 2 * hs1

/-- **Body-symmetry reduction (`IsLagrangeTopHamSolOn` $\to$ `IsSphereTopSolOn`):** any $C^2$
Euler-angle Lagrange-top trajectory with $I_1 \equiv 1$ projects to a $T^*S^2$ solution. -/
theorem IsLagrangeTopHamSolOn.isSphereTopSolOn {I₃ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    {q p : ℝ → Fin 3 → ℝ} {s : Set ℝ} (h : IsLagrangeTopHamSolOn (fun _ ↦ 1) I₃ U q p s)
    (hq_cd : ContDiffOn ℝ 2 q s) (hp_cd : ContDiffOn ℝ 2 p s) :
    IsSphereTopSolOn U (fun τ ↦ eulerToSphereA (q τ)) (fun τ ↦ eulerToSphereL (q τ) (p τ)) s := by
  obtain ⟨hs, hreg, hU_diff, hcoords⟩ := isLagrangeTopHamSolOn_iff_coords.mp h
  have hq_i := contDiffOn_pi.mp hq_cd; have hp_i := contDiffOn_pi.mp hp_cd
  have hsin_nz : ∀ τ ∈ s, Real.sin (q τ 1) ≠ 0 := fun τ hτ ↦ (hreg τ hτ).2.2
  have hsin0 : ContDiffOn ℝ 2 (fun x ↦ Real.sin (q x 0)) s :=
    Real.contDiff_sin.contDiffOn.comp (hq_i 0) (mapsTo_univ _ _)
  have hcos0 : ContDiffOn ℝ 2 (fun x ↦ Real.cos (q x 0)) s :=
    Real.contDiff_cos.contDiffOn.comp (hq_i 0) (mapsTo_univ _ _)
  have hsin1 : ContDiffOn ℝ 2 (fun x ↦ Real.sin (q x 1)) s :=
    Real.contDiff_sin.contDiffOn.comp (hq_i 1) (mapsTo_univ _ _)
  have hcos1 : ContDiffOn ℝ 2 (fun x ↦ Real.cos (q x 1)) s :=
    Real.contDiff_cos.contDiffOn.comp (hq_i 1) (mapsTo_univ _ _)
  have hquot : ContDiffOn ℝ 2 (fun x ↦ (p x 2 - p x 0 * Real.cos (q x 1)) / Real.sin (q x 1)) s :=
    ((hp_i 2).sub ((hp_i 0).mul hcos1)).div hsin1 hsin_nz
  have ha_cd : ContDiffOn ℝ 2 (fun τ ↦ eulerToSphereA (q τ)) s := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i <;>
      simp only [eulerToSphereA_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · exact hsin0.mul hsin1
    · exact hcos0.neg.mul hsin1
    · exact hcos1
  have hl_cd : ContDiffOn ℝ 2 (fun τ ↦ eulerToSphereL (q τ) (p τ)) s := contDiffOn_pi.mpr
    fun i ↦ by
      fin_cases i <;>
        simp only [eulerToSphereL_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]
      · exact ((hp_i 1).mul hcos0).add (hquot.mul hsin0)
      · exact ((hp_i 1).mul hsin0).sub (hquot.mul hcos0)
      · exact hp_i 0
  refine ⟨hs, ha_cd, hl_cd, fun τ hτ ↦ (eulerToSphere_invariants (p := p τ) (hsin_nz τ hτ) (U τ)).1,
    fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · obtain ⟨hq0, hq1, _, _, _, _⟩ := hcoords τ hτ
    have hs_sin0 := (Real.hasDerivAt_sin (q τ 0)).comp τ hq0
    have hs_cos0 := (Real.hasDerivAt_cos (q τ 0)).comp τ hq0
    have hs_sin1 := (Real.hasDerivAt_sin (q τ 1)).comp τ hq1
    have hs_cos1 := (Real.hasDerivAt_cos (q τ 1)).comp τ hq1
    have hsin := hsin_nz τ hτ
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    fin_cases i
    · refine ((hs_sin0.mul hs_sin1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
      simp only [eulerToSphereA_apply, eulerToSphereL_apply, cross_apply, Pi.neg_apply,
        Function.comp_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp [hsin]
      linear_combination -(p τ 0 * Real.cos (q τ 0)) * Real.sin_sq_add_cos_sq (q τ 1)
    · refine ((hs_cos0.neg.mul hs_sin1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
      simp only [eulerToSphereA_apply, eulerToSphereL_apply, cross_apply, Pi.neg_apply,
        Function.comp_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp [hsin]
      linear_combination -(p τ 0 * Real.sin (q τ 0)) * Real.sin_sq_add_cos_sq (q τ 1)
    · refine (hs_cos1.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
      simp only [eulerToSphereA_apply, eulerToSphereL_apply, cross_apply, Pi.neg_apply,
        Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; field_simp [hsin]
      linear_combination (p τ 1 * Real.sin (q τ 1)) * Real.sin_sq_add_cos_sq (q τ 0)
  · obtain ⟨hq0, hq1, _, hp0, hp1, hp2⟩ := hcoords τ hτ
    have hsin := hsin_nz τ hτ
    rw [(hasDerivAt_lagrangeTopEffPot (I₃ := I₃ τ) one_ne_zero (p τ 0) (p τ 2)
      hsin (hU_diff τ hτ)).deriv] at hp1
    have hs_sin0 := (Real.hasDerivAt_sin (q τ 0)).comp τ hq0
    have hs_cos0 := (Real.hasDerivAt_cos (q τ 0)).comp τ hq0
    have hs_sin1 := (Real.hasDerivAt_sin (q τ 1)).comp τ hq1
    have hs_cos1 := (Real.hasDerivAt_cos (q τ 1)).comp τ hq1
    have hq_div := (hp2.sub (hp0.mul hs_cos1)).div hs_sin1 hsin
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    fin_cases i
    · refine (((hp1.mul hs_cos0).add (hq_div.mul hs_sin0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
      simp only [eulerToSphereA_apply, cross_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Function.comp_apply, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; field_simp [hsin]
      linear_combination
        (p τ 0 * p τ 1 * Real.sin (q τ 0) * Real.sin (q τ 1)) * Real.sin_sq_add_cos_sq (q τ 1)
    · refine (((hp1.mul hs_sin0).sub (hq_div.mul hs_cos0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
      simp only [eulerToSphereA_apply, cross_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Function.comp_apply, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; field_simp [hsin]
      linear_combination
        -(p τ 0 * p τ 1 * Real.cos (q τ 0) * Real.sin (q τ 1)) * Real.sin_sq_add_cos_sq (q τ 1)
    · refine (hp0.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
      simp [eulerToSphereA_apply, cross_apply]

/-- **Möbius norm identity:** for $z \neq 1$ and $w = \mathrm{mobiusZToW}(z) = -(1 + z)/(1 - z)$,
$1 - z^2 = -4 w / (w - 1)^2$. -/
theorem one_sub_sq_eq_mobiusZToW {z : ℝ} (hz : z ≠ 1) :
    1 - z ^ 2 = -4 * mobiusZToW z / (mobiusZToW z - 1) ^ 2 := by
  have h1m : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hw1 : mobiusZToW z - 1 ≠ 0 := by
    rw [mobiusZToW_apply, div_sub_one h1m]; exact div_ne_zero (by linarith) h1m
  rw [mobiusZToW_apply]; field_simp [h1m, hw1]; ring

/-- **Möbius norm-squared identity on $S^2$:** for $\mathbf{a} \in S^2$ with $a_z \neq 1$,
$a_x^2 + a_y^2 = -4 w / (w - 1)^2$ where $w = \mathrm{mobiusZToW}(a_z)$. -/
theorem a_xy_normSq_eq_mobius {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hz : a 2 ≠ 1) :
    a 0 ^ 2 + a 1 ^ 2 = -4 * mobiusZToW (a 2) / (mobiusZToW (a 2) - 1) ^ 2 := by
  rw [a_xy_normSq_eq_one_sub_sq ha, one_sub_sq_eq_mobiusZToW hz]

/-- For any real configuration $\mathbf{a} \in S^2$ away from $a_z = 1$,
$w = \mathrm{mobiusZToW}(a_z) \le 0$; in particular the $P_V$ singularity $w = 1$ never occurs. -/
theorem mobiusZToW_le_zero_of_normSq_a {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hz : a 2 ≠ 1) :
    mobiusZToW (a 2) ≤ 0 ∧ mobiusZToW (a 2) ≠ 1 := by
  have hxy : 0 ≤ a 0 ^ 2 + a 1 ^ 2 := by positivity
  have hsq : a 2 ^ 2 ≤ 1 := by linarith [a_xy_normSq_eq_one_sub_sq ha]
  rcases abs_le.mp ((sq_le_one_iff_abs_le_one (a 2)).mp hsq) with ⟨hl, hu⟩
  have h1m : 0 < 1 - a 2 := sub_pos.mpr (lt_of_le_of_ne hu hz)
  have hle : mobiusZToW (a 2) ≤ 0 := by
    rw [mobiusZToW_apply]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) h1m.le
  exact ⟨hle, by linarith⟩

/-- **Global upright sleeping-top equilibrium:** $\mathbf{a}(\tau) \equiv (0, 0, 1)$ and
$\mathbf{l}(\tau) \equiv (0, 0, l_z)$ solve `IsSphereTopSolOn` smoothly on `Set.univ` for every
potential `U`, resolving the north-pole coordinate singularity $z = 1$ ($w = -\infty$). -/
theorem isSphereTopSolOn_uprightSleepingTop (U : ℝ → ℝ → ℝ) (lz : ℝ) :
    IsSphereTopSolOn U (fun _ ↦ ![0, 0, 1]) (fun _ ↦ ![0, 0, lz]) Set.univ := by
  refine ⟨isOpen_univ, contDiffOn_const, contDiffOn_const, fun _ _ ↦ by simp,
    fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> (rw [deriv_const]; ext i; fin_cases i <;> simp [cross_apply])

/-- **Global hanging sleeping-top equilibrium:** $\mathbf{a}(\tau) \equiv (0, 0, -1)$ and
$\mathbf{l}(\tau) \equiv (0, 0, l_z)$ solve `IsSphereTopSolOn` smoothly on `Set.univ` for every
potential `U`, resolving the south-pole coordinate singularity $z = -1$ ($w = 0$). -/
theorem isSphereTopSolOn_hangingSleepingTop (U : ℝ → ℝ → ℝ) (lz : ℝ) :
    IsSphereTopSolOn U (fun _ ↦ ![0, 0, -1]) (fun _ ↦ ![0, 0, lz]) Set.univ := by
  refine ⟨isOpen_univ, contDiffOn_const, contDiffOn_const, fun _ _ ↦ by simp,
    fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> (rw [deriv_const]; ext i; fin_cases i <;> simp [cross_apply])

end PainleveReductionAndPoles

/-! ### 5. Complex $\mathbb{C}^2$ System (`eqn:C2sys`), Nonlinear 2nd-Order ODE & Witnesses -/

section ComplexProjection

/-- Complex horizontal projection $a = a_x + i a_y \in \mathbb{C}$ of the axis vector. -/
def sphereComplexA (a : Fin 3 → ℝ) : ℂ := (a 0 : ℂ) + Complex.I * (a 1 : ℂ)

/-- Definitional expansion of `sphereComplexA`. -/
theorem sphereComplexA_def (a : Fin 3 → ℝ) :
    sphereComplexA a = (a 0 : ℂ) + Complex.I * (a 1 : ℂ) := rfl

/-- Evaluation formula for `sphereComplexA`. -/
@[simp, grind =]
theorem sphereComplexA_apply (a : Fin 3 → ℝ) :
    sphereComplexA a = (a 0 : ℂ) + Complex.I * (a 1 : ℂ) := rfl

/-- Complex horizontal projection $l = l_x + i l_y \in \mathbb{C}$ of the momentum vector. -/
def sphereComplexL (l : Fin 3 → ℝ) : ℂ := (l 0 : ℂ) + Complex.I * (l 1 : ℂ)

/-- Definitional expansion of `sphereComplexL`. -/
theorem sphereComplexL_def (l : Fin 3 → ℝ) :
    sphereComplexL l = (l 0 : ℂ) + Complex.I * (l 1 : ℂ) := rfl

/-- Evaluation formula for `sphereComplexL`. -/
@[simp, grind =]
theorem sphereComplexL_apply (l : Fin 3 → ℝ) :
    sphereComplexL l = (l 0 : ℂ) + Complex.I * (l 1 : ℂ) := rfl

/-- Complex norm-squared $|a|^2 = a \bar{a} = a_x^2 + a_y^2$ of `sphereComplexA`. -/
theorem normSq_sphereComplexA (a : Fin 3 → ℝ) :
    Complex.normSq (sphereComplexA a) = a 0 ^ 2 + a 1 ^ 2 := by
  have hz : sphereComplexA a = ⟨a 0, a 1⟩ := by apply Complex.ext <;> simp [sphereComplexA_apply]
  rw [hz, Complex.normSq_mk]; ring

/-- Product $a \bar{a} = (a_x^2 + a_y^2 : \mathbb{C})$ for `sphereComplexA`. -/
theorem sphereComplexA_mul_star (a : Fin 3 → ℝ) :
    sphereComplexA a * star (sphereComplexA a) = ((a 0 ^ 2 + a 1 ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, normSq_sphereComplexA]

/-- Hemisphere formula $a_z = \pm\sqrt{1 - a \bar{a}}$ on $S^2$. -/
theorem az_eq_sqrt_or_neg_sqrt_sphereComplexA {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) :
    a 2 = Real.sqrt (1 - Complex.normSq (sphereComplexA a)) ∨
      a 2 = -Real.sqrt (1 - Complex.normSq (sphereComplexA a)) := by
  have hsq : 1 - Complex.normSq (sphereComplexA a) = a 2 ^ 2 := by
    rw [normSq_sphereComplexA, a_xy_normSq_eq_one_sub_sq ha]; ring
  rw [hsq, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 (a 2) with h | h
  · exact Or.inl (abs_of_nonneg h).symm
  · exact Or.inr (by rw [abs_of_neg h, neg_neg])

/-- Möbius norm-squared formula $a \bar{a} = -4 w / (w - 1)^2$ for `sphereComplexA` on $S^2$. -/
theorem normSq_sphereComplexA_eq_mobius {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hz : a 2 ≠ 1) :
    Complex.normSq (sphereComplexA a) =
      -4 * mobiusZToW (a 2) / (mobiusZToW (a 2) - 1) ^ 2 := by
  rw [normSq_sphereComplexA, a_xy_normSq_eq_mobius ha hz]

/-- On $S^2$, $a = 0 \in \mathbb{C}$ corresponds to the poles $\mathbf{a} = (0, 0, \pm 1)$. -/
theorem sphereComplexA_eq_zero_iff_poles {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) :
    sphereComplexA a = 0 ↔ a = ![0, 0, 1] ∨ a = ![0, 0, -1] := by
  constructor
  · intro h0
    have hns : Complex.normSq (sphereComplexA a) = 0 := by rw [h0, map_zero]
    rw [normSq_sphereComplexA] at hns
    have ha0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have ha1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    have ha2_sq : a 2 ^ 2 = 1 := by
      have h := a_xy_normSq_eq_one_sub_sq ha; rw [ha0, ha1] at h; linarith
    rcases sq_eq_one_iff.mp ha2_sq with ha2 | ha2
    · left; ext i; fin_cases i <;> simp [ha0, ha1, ha2]
    · right; ext i; fin_cases i <;> simp [ha0, ha1, ha2]
  · rintro (rfl | rfl) <;> simp [sphereComplexA_apply]

/-- Action of `Dynamics.rotMatZ φ` on `sphereComplexA`: multiplication by $e^{i\varphi}$. -/
theorem sphereComplexA_rotMatZ (φ : ℝ) (a : Fin 3 → ℝ) :
    sphereComplexA (Dynamics.rotMatZ φ *ᵥ a) =
      Complex.exp (Complex.I * φ) * sphereComplexA a := by
  rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
  simp only [sphereComplexA_apply, Matrix.mulVec, dotProduct_three, Dynamics.rotMatZ_apply,
    Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_add, Complex.ofReal_zero,
    Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf; rw [Complex.I_sq]; ring

/-- Action of `Dynamics.rotMatZ φ` on `sphereComplexL`: multiplication by $e^{i\varphi}$. -/
theorem sphereComplexL_rotMatZ (φ : ℝ) (l : Fin 3 → ℝ) :
    sphereComplexL (Dynamics.rotMatZ φ *ᵥ l) =
      Complex.exp (Complex.I * φ) * sphereComplexL l := sphereComplexA_rotMatZ φ l

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' τ : ℝ} (hf : HasDerivAt f f' τ) :
    HasDerivAt (fun t ↦ (f t : ℂ)) (f' : ℂ) τ :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ hf

private lemma hasDerivAt_star_comp {g : ℝ → ℂ} {g' : ℂ} {τ : ℝ} (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun t ↦ star (g t)) (star g') τ :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ hg

/-- **Exact complex axis equation (`eqn:C2sys`, first component):** along `IsSphereTopSolOn`,
$a'(\tau) = i(l_z(\tau) a(\tau) - a_z(\tau) l(\tau))$ for $a = a_x + i a_y$, $l = l_x + i l_y$. -/
theorem IsSphereTopSolOn.hasDerivAt_sphereComplexA {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ sphereComplexA (a t))
      (Complex.I * ((l τ 2 : ℂ) * sphereComplexA (a τ) -
        (a τ 2 : ℂ) * sphereComplexL (l τ))) τ := by
  refine ((hasDerivAt_ofReal_comp (h.hasDerivAt_a_zero hτ)).add
    ((hasDerivAt_ofReal_comp (h.hasDerivAt_a_one hτ)).const_mul Complex.I)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (sphereComplexA_apply (a t)).symm) |>.congr_deriv ?_
  simp only [sphereComplexA_apply, sphereComplexL_apply, Complex.ofReal_sub, Complex.ofReal_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- **Exact complex momentum equation (`eqn:C2sys`, second component):** along `IsSphereTopSolOn`,
$l'(\tau) = i U'(a_z(\tau)) a(\tau)$. -/
theorem IsSphereTopSolOn.hasDerivAt_sphereComplexL {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ sphereComplexL (l t))
      (Complex.I * ((deriv (U τ) (a τ 2) : ℝ) : ℂ) * sphereComplexA (a τ)) τ := by
  refine ((hasDerivAt_ofReal_comp (h.hasDerivAt_l_zero hτ)).add
    ((hasDerivAt_ofReal_comp (h.hasDerivAt_l_one hτ)).const_mul Complex.I)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (sphereComplexL_apply (l t)).symm) |>.congr_deriv ?_
  simp only [sphereComplexA_apply, Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf; rw [Complex.I_sq]; ring

/-- **Conjugate complex axis equation (matching printed `eqn:C2sys`):**
$(\bar{a})'(\tau) = i(-l_z(\tau)\bar{a}(\tau) + a_z(\tau)\bar{l}(\tau))$. -/
theorem IsSphereTopSolOn.hasDerivAt_star_sphereComplexA {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ star (sphereComplexA (a t)))
      (Complex.I * (-(l τ 2 : ℂ) * star (sphereComplexA (a τ)) +
        (a τ 2 : ℂ) * star (sphereComplexL (l τ)))) τ := by
  refine (hasDerivAt_star_comp (h.hasDerivAt_sphereComplexA hτ)).congr_deriv ?_
  simp only [star_mul', star_sub, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring

/-- **Conjugate complex momentum equation (matching printed `eqn:C2sys`):**
$(\bar{l})'(\tau) = i(-U'(a_z(\tau))\bar{a}(\tau))$. -/
theorem IsSphereTopSolOn.hasDerivAt_star_sphereComplexL {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    HasDerivAt (fun t ↦ star (sphereComplexL (l t)))
      (Complex.I * (-((deriv (U τ) (a τ 2) : ℝ) : ℂ) * star (sphereComplexA (a τ)))) τ := by
  refine (hasDerivAt_star_comp (h.hasDerivAt_sphereComplexL hτ)).congr_deriv ?_
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Exact $2 \times 2$ complex matrix governing $(a, l)^T = (a_x + i a_y, l_x + i l_y)^T$. -/
def sphereC2Matrix (lz az dU : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • !![(lz : ℂ), -(az : ℂ); (dU : ℂ), 0]

/-- Evaluation formula for `sphereC2Matrix`. -/
@[simp, grind =]
theorem sphereC2Matrix_apply (lz az dU : ℝ) :
    sphereC2Matrix lz az dU = Complex.I • !![(lz : ℂ), -(az : ℂ); (dU : ℂ), 0] := rfl

/-- Printed $2 \times 2$ complex matrix in `eqn:C2sys`, which governs $(\bar{a}, \bar{l})^T$. -/
def printedSphereC2Matrix (lz az dU : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • !![-(lz : ℂ), (az : ℂ); -(dU : ℂ), 0]

/-- Evaluation formula for `printedSphereC2Matrix`. -/
@[simp, grind =]
theorem printedSphereC2Matrix_apply (lz az dU : ℝ) :
    printedSphereC2Matrix lz az dU = Complex.I • !![-(lz : ℂ), (az : ℂ); -(dU : ℂ), 0] := rfl

/-- Matrix form of the exact $\mathbb{C}^2$ system for $(a, l)$ and printed `eqn:C2sys` for
$(\bar{a}, \bar{l})$. -/
theorem IsSphereTopSolOn.c2Matrix_system {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ} {s : Set ℝ}
    (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    ![deriv (fun t ↦ sphereComplexA (a t)) τ, deriv (fun t ↦ sphereComplexL (l t)) τ] =
        sphereC2Matrix (l τ 2) (a τ 2) (deriv (U τ) (a τ 2)) *ᵥ
          ![sphereComplexA (a τ), sphereComplexL (l τ)] ∧
      ![deriv (fun t ↦ star (sphereComplexA (a t))) τ,
          deriv (fun t ↦ star (sphereComplexL (l t))) τ] =
        printedSphereC2Matrix (l τ 2) (a τ 2) (deriv (U τ) (a τ 2)) *ᵥ
          ![star (sphereComplexA (a τ)), star (sphereComplexL (l τ))] := by
  have hdA := (h.hasDerivAt_sphereComplexA hτ).deriv
  have hdL := (h.hasDerivAt_sphereComplexL hτ).deriv
  have hdAs := (h.hasDerivAt_star_sphereComplexA hτ).deriv
  have hdLs := (h.hasDerivAt_star_sphereComplexL hτ).deriv
  rw [hdA, hdL, hdAs, hdLs]
  constructor <;> (ext i; fin_cases i <;>
    simp [sphereC2Matrix_apply, printedSphereC2Matrix_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring)

/-- Elimination of $l(\tau)$ away from $a_z = 0$: $-i l = (a' - i l_z a) / a_z$. -/
theorem IsSphereTopSolOn.neg_I_mul_sphereComplexL_eq {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) (haz : a τ 2 ≠ 0) :
    -Complex.I * sphereComplexL (l τ) =
      (deriv (fun t ↦ sphereComplexA (a t)) τ -
        Complex.I * (l τ 2 : ℂ) * sphereComplexA (a τ)) / (a τ 2 : ℂ) := by
  rw [(h.hasDerivAt_sphereComplexA hτ).deriv, eq_div_iff (Complex.ofReal_ne_zero.mpr haz)]; ring

/-- Elimination of $a_z'(\tau)$ away from $a_z = 0$: $a_z' = -(a \bar{a}' + \bar{a} a') / (2 a_z)$.
-/
theorem IsSphereTopSolOn.deriv_az_eq_sphereComplexA {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) (haz : a τ 2 ≠ 0) :
    ((deriv (fun t ↦ a t 2) τ : ℝ) : ℂ) =
      -(sphereComplexA (a τ) * deriv (fun t ↦ star (sphereComplexA (a t))) τ +
          star (sphereComplexA (a τ)) * deriv (fun t ↦ sphereComplexA (a t)) τ) /
        (2 * (a τ 2 : ℂ)) := by
  have h2az : 2 * (a τ 2 : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr haz)
  have hdA := (h.hasDerivAt_sphereComplexA hτ).deriv
  have hdAs := (h.hasDerivAt_star_sphereComplexA hτ).deriv
  have hdaz := (h.hasDerivAt_a_two hτ).deriv
  rw [hdA, hdAs, hdaz, eq_div_iff h2az]
  simp only [sphereComplexA_apply, sphereComplexL_apply, Complex.star_def, map_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- Global second-order complex identity in $\tau$-time:
$a'' - i l_z a' - a_z U'(a_z) a = -i a_z' l$. -/
theorem IsSphereTopSolOn.deriv_deriv_sphereComplexA_sub {U : ℝ → ℝ → ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s) :
    deriv (deriv (fun t ↦ sphereComplexA (a t))) τ -
        Complex.I * (l τ 2 : ℂ) * deriv (fun t ↦ sphereComplexA (a t)) τ -
        (a τ 2 : ℂ) * ((deriv (U τ) (a τ 2) : ℝ) : ℂ) * sphereComplexA (a τ) =
      -Complex.I * ((deriv (fun t ↦ a t 2) τ : ℝ) : ℂ) * sphereComplexL (l τ) := by
  have hd_nhds : deriv (fun t ↦ sphereComplexA (a t)) =ᶠ[𝓝 τ] fun t ↦
      Complex.I * ((l t 2 : ℂ) * sphereComplexA (a t) - (a t 2 : ℂ) * sphereComplexL (l t)) :=
    eventuallyEq_of_mem (h.isOpen.mem_nhds hτ) fun t ht ↦ (h.hasDerivAt_sphereComplexA ht).deriv
  have hd2 := ((((hasDerivAt_ofReal_comp (h.hasDerivAt_l_two hτ)).mul
    (h.hasDerivAt_sphereComplexA hτ)).sub
    ((hasDerivAt_ofReal_comp (h.hasDerivAt_a_two hτ)).mul
      (h.hasDerivAt_sphereComplexL hτ))).const_mul Complex.I).congr_of_eventuallyEq hd_nhds
  have hdA := (h.hasDerivAt_sphereComplexA hτ).deriv
  have hdaz := (h.hasDerivAt_a_two hτ).deriv
  rw [hd2.deriv, hdA, hdaz]
  simp only [Complex.ofReal_zero, zero_mul]; ring_nf; rw [Complex.I_sq]; ring

/-- **Exact nonlinear second-order ODE for $a(\tau) = a_x(\tau) + i a_y(\tau)$:** away from
$a_z = 0$,
$a'' - i l_z a' - a_z U'(a_z) a = -\frac{a \bar{a}' + \bar{a} a'}{2 a_z^2}(a' - i l_z a)$. -/
theorem IsSphereTopSolOn.deriv_deriv_sphereComplexA_nonlinear {U : ℝ → ℝ → ℝ}
    {a l : ℝ → Fin 3 → ℝ} {s : Set ℝ} (h : IsSphereTopSolOn U a l s) {τ : ℝ} (hτ : τ ∈ s)
    (haz : a τ 2 ≠ 0) :
    deriv (deriv (fun t ↦ sphereComplexA (a t))) τ -
        Complex.I * (l τ 2 : ℂ) * deriv (fun t ↦ sphereComplexA (a t)) τ -
        (a τ 2 : ℂ) * ((deriv (U τ) (a τ 2) : ℝ) : ℂ) * sphereComplexA (a τ) =
      -((sphereComplexA (a τ) * deriv (fun t ↦ star (sphereComplexA (a t))) τ +
          star (sphereComplexA (a τ)) * deriv (fun t ↦ sphereComplexA (a t)) τ) /
        (2 * (a τ 2 : ℂ) ^ 2)) *
        (deriv (fun t ↦ sphereComplexA (a t)) τ -
          Complex.I * (l τ 2 : ℂ) * sphereComplexA (a τ)) := by
  have hazC : (a τ 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr haz
  rw [h.deriv_deriv_sphereComplexA_sub hτ,
    show -Complex.I * ((deriv (fun t ↦ a t 2) τ : ℝ) : ℂ) * sphereComplexL (l τ) =
      ((deriv (fun t ↦ a t 2) τ : ℝ) : ℂ) * (-Complex.I * sphereComplexL (l τ)) by ring,
    h.deriv_az_eq_sphereComplexA hτ haz, h.neg_I_mul_sphereComplexL_eq hτ haz]
  field_simp [hazC]

private lemma origTime_chain_derivs {g : ℝ → ℂ} {s : Set ℝ} (hs : IsOpen s)
    (hg_cd : ContDiffOn ℝ 2 g s) {t : ℝ} (ht_pos : 0 < t) (ht_mem : Real.log t ∈ s) :
    HasDerivAt (fun x ↦ g (Real.log x)) ((t : ℂ)⁻¹ * deriv g (Real.log t)) t ∧
      deriv (deriv (fun x ↦ g (Real.log x))) t =
        ((t : ℂ) ^ 2)⁻¹ * deriv (deriv g) (Real.log t) -
          ((t : ℂ) ^ 2)⁻¹ * deriv g (Real.log t) := by
  let u := {x : ℝ | 0 < x ∧ Real.log x ∈ s}
  have hu_open : IsOpen u := isOpen_iff_mem_nhds.mpr fun x ⟨hx_pos, hx_s⟩ ↦
    inter_mem (isOpen_Ioi.mem_nhds hx_pos)
      ((Real.continuousAt_log hx_pos.ne').preimage_mem_nhds (hs.mem_nhds hx_s))
  have hg1 : ∀ τ ∈ s, DifferentiableAt ℝ g τ := fun τ hτ ↦
    (hg_cd.contDiffAt (hs.mem_nhds hτ)).differentiableAt (by decide)
  have hg2 : DifferentiableAt ℝ (deriv g) (Real.log t) :=
    ((hg_cd.deriv_of_isOpen hs (by decide : (1 + 1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hs.mem_nhds ht_mem)).differentiableAt one_ne_zero
  have hd1_on : ∀ x ∈ u, HasDerivAt (fun y ↦ g (Real.log y))
      ((x : ℂ)⁻¹ * deriv g (Real.log x)) x := fun x ⟨hx_pos, hx_s⟩ ↦
    ((hg1 (Real.log x) hx_s).hasDerivAt.scomp x (Real.hasDerivAt_log hx_pos.ne')).congr_deriv
      (by rw [Complex.real_smul, Complex.ofReal_inv])
  refine ⟨hd1_on t ⟨ht_pos, ht_mem⟩, ?_⟩
  have hd1_nhds : deriv (fun y ↦ g (Real.log y)) =ᶠ[𝓝 t]
      fun x ↦ (x : ℂ)⁻¹ * deriv g (Real.log x) :=
    eventuallyEq_of_mem (hu_open.mem_nhds ⟨ht_pos, ht_mem⟩) fun x hx ↦ (hd1_on x hx).deriv
  have htC_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hinv_d : HasDerivAt (fun x : ℝ ↦ (x : ℂ)⁻¹) (-((t : ℂ) ^ 2)⁻¹) t :=
    ((hasDerivAt_ofReal_comp (hasDerivAt_id t)).inv htC_ne).congr_deriv (by simp [neg_div])
  have hdg_d : HasDerivAt (fun x : ℝ ↦ deriv g (Real.log x))
      ((t : ℂ)⁻¹ * deriv (deriv g) (Real.log t)) t :=
    (hg2.hasDerivAt.scomp t (Real.hasDerivAt_log ht_pos.ne')).congr_deriv
      (by rw [Complex.real_smul, Complex.ofReal_inv])
  rw [((hinv_d.mul hdg_d).congr_of_eventuallyEq hd1_nhds).deriv]; field_simp [htC_ne]; ring

/-- **Exact nonlinear second-order ODE in original time $t = e^\tau > 0$:** for
$A(t) = a_x(\log t) + i a_y(\log t)$ under `sphereHarmonicTimePot c d`, away from $a_z = 0$,
$t \ddot{A} + (1 - i l_z)\dot{A} - a_z(c + 2 d t a_z) A =
-\frac{A \dot{\bar{A}} + \bar{A}\dot{A}}{2 a_z^2}(t \dot{A} - i l_z A)$. -/
theorem IsSphereTopSolOn.nonlinear_complex_ode_origTime {c d : ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn (sphereHarmonicTimePot c d) a l s) {t : ℝ}
    (ht_pos : 0 < t) (ht_mem : Real.log t ∈ s) (haz : a (Real.log t) 2 ≠ 0) :
    let A : ℝ → ℂ := fun x ↦ sphereComplexA (a (Real.log x))
    let B : ℝ → ℂ := fun x ↦ star (A x)
    let az : ℝ := a (Real.log t) 2
    let lz : ℝ := l (Real.log t) 2
    (t : ℂ) * deriv (deriv A) t + (1 - Complex.I * (lz : ℂ)) * deriv A t -
        (az : ℂ) * ((c : ℂ) + 2 * (d : ℂ) * (t : ℂ) * (az : ℂ)) * A t =
      -((A t * deriv B t + B t * deriv A t) / (2 * (az : ℂ) ^ 2)) *
        ((t : ℂ) * deriv A t - Complex.I * (lz : ℂ) * A t) := by
  intro A B az lz
  let g : ℝ → ℂ := fun τ ↦ sphereComplexA (a τ)
  let gs : ℝ → ℂ := fun τ ↦ star (g τ)
  have hg_cd : ContDiffOn ℝ 2 g s :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.contDiffOn_a_coord 0)).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.contDiffOn_a_coord 1)))
  have hgs_cd : ContDiffOn ℝ 2 gs s :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hg_cd
  obtain ⟨hdA, hddA⟩ := origTime_chain_derivs h.isOpen hg_cd ht_pos ht_mem
  obtain ⟨hdB, _⟩ := origTime_chain_derivs h.isOpen hgs_cd ht_pos ht_mem
  have htau := h.deriv_deriv_sphereComplexA_nonlinear ht_mem haz
  rw [deriv_sphereHarmonicTimePot, Real.exp_log ht_pos,
    show Real.exp (2 * Real.log t) = t ^ 2 by
      rw [two_mul, Real.exp_add, Real.exp_log ht_pos, sq]] at htau
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  have hazC : (az : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr haz
  rw [hddA, hdA.deriv, hdB.deriv]
  change (t : ℂ) * (((t : ℂ) ^ 2)⁻¹ * deriv (deriv g) (Real.log t) -
        ((t : ℂ) ^ 2)⁻¹ * deriv g (Real.log t)) +
      (1 - Complex.I * (lz : ℂ)) * ((t : ℂ)⁻¹ * deriv g (Real.log t)) -
      (az : ℂ) * ((c : ℂ) + 2 * (d : ℂ) * (t : ℂ) * (az : ℂ)) * g (Real.log t) =
    -((g (Real.log t) * ((t : ℂ)⁻¹ * deriv gs (Real.log t)) +
        gs (Real.log t) * ((t : ℂ)⁻¹ * deriv g (Real.log t))) / (2 * (az : ℂ) ^ 2)) *
      ((t : ℂ) * ((t : ℂ)⁻¹ * deriv g (Real.log t)) - Complex.I * (lz : ℂ) * g (Real.log t))
  have hddg : deriv (deriv g) (Real.log t) =
      Complex.I * (lz : ℂ) * deriv g (Real.log t) +
        (az : ℂ) * ((c * t + 2 * d * t ^ 2 * az : ℝ) : ℂ) * g (Real.log t) -
        ((g (Real.log t) * deriv gs (Real.log t) + gs (Real.log t) * deriv g (Real.log t)) /
          (2 * (az : ℂ) ^ 2)) *
          (deriv g (Real.log t) - Complex.I * (lz : ℂ) * g (Real.log t)) := by
    linear_combination htau
  rw [hddg]; push_cast; field_simp [htC, hazC]; ring

/-- **Conjugate nonlinear second-order ODE in original time $t = e^\tau > 0$:** for
$B(t) = \overline{A(t)} = a_x(\log t) - i a_y(\log t)$, the right-hand side carries prefactor $-1$:
$t \ddot{B} + (1 + i l_z)\dot{B} - a_z(c + 2 d t a_z) B =
-\frac{B \dot{\bar{B}} + \bar{B}\dot{B}}{2 a_z^2}(t \dot{B} + i l_z B)$. -/
theorem IsSphereTopSolOn.nonlinear_conj_complex_ode_origTime {c d : ℝ} {a l : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} (h : IsSphereTopSolOn (sphereHarmonicTimePot c d) a l s) {t : ℝ}
    (ht_pos : 0 < t) (ht_mem : Real.log t ∈ s) (haz : a (Real.log t) 2 ≠ 0) :
    let B : ℝ → ℂ := fun x ↦ star (sphereComplexA (a (Real.log x)))
    let az : ℝ := a (Real.log t) 2
    let lz : ℝ := l (Real.log t) 2
    (t : ℂ) * deriv (deriv B) t + (1 + Complex.I * (lz : ℂ)) * deriv B t -
        (az : ℂ) * ((c : ℂ) + 2 * (d : ℂ) * (t : ℂ) * (az : ℂ)) * B t =
      -((B t * deriv (fun x ↦ star (B x)) t + star (B t) * deriv B t) / (2 * (az : ℂ) ^ 2)) *
        ((t : ℂ) * deriv B t + Complex.I * (lz : ℂ) * B t) := by
  intro B az lz
  let A : ℝ → ℂ := fun x ↦ sphereComplexA (a (Real.log x))
  rw [show (fun x ↦ star (B x)) = A from funext fun _ ↦ star_star _]
  let u := {x : ℝ | 0 < x ∧ Real.log x ∈ s}
  have hu_open : IsOpen u := isOpen_iff_mem_nhds.mpr fun x ⟨hx_pos, hx_s⟩ ↦
    inter_mem (isOpen_Ioi.mem_nhds hx_pos)
      ((Real.continuousAt_log hx_pos.ne').preimage_mem_nhds (h.isOpen.mem_nhds hx_s))
  have hg_cd : ContDiffOn ℝ 2 (fun τ ↦ sphereComplexA (a τ)) s :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.contDiffOn_a_coord 0)).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.contDiffOn_a_coord 1)))
  have hA_diff_on : ∀ x ∈ u, DifferentiableAt ℝ A x := fun x ⟨hx_pos, hx_s⟩ ↦
    (origTime_chain_derivs h.isOpen hg_cd hx_pos hx_s).1.differentiableAt
  have hdB_eq : ∀ x ∈ u, deriv B x = star (deriv A x) := fun x hx ↦
    (hasDerivAt_star_comp (hA_diff_on x hx).hasDerivAt).deriv
  have hdB_nhds : deriv B =ᶠ[𝓝 t] fun x ↦ star (deriv A x) :=
    eventuallyEq_of_mem (hu_open.mem_nhds ⟨ht_pos, ht_mem⟩) hdB_eq
  have hdA_diff : DifferentiableAt ℝ (deriv A) t := by
    have hA_cd : ContDiffOn ℝ 2 A u :=
      hg_cd.comp (Real.contDiffOn_log.mono fun _ hx ↦ hx.1.ne') fun _ hx ↦ hx.2
    exact ((hA_cd.deriv_of_isOpen hu_open (by decide : (1 + 1 : WithTop ℕ∞) ≤ 2)).contDiffAt
      (hu_open.mem_nhds ⟨ht_pos, ht_mem⟩)).differentiableAt one_ne_zero
  have hddB_eq : deriv (deriv B) t = star (deriv (deriv A) t) :=
    ((hasDerivAt_star_comp hdA_diff.hasDerivAt).congr_of_eventuallyEq hdB_nhds).deriv
  have hode := congrArg star (h.nonlinear_complex_ode_origTime ht_pos ht_mem haz)
  dsimp only at hode; rw [hddB_eq, hdB_eq t ⟨ht_pos, ht_mem⟩]
  simp only [star_add, star_sub, star_mul', star_div₀, star_neg, star_one, star_pow,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_ofNat] at hode ⊢
  have hB_def : starRingEnd ℂ (sphereComplexA (a (Real.log t))) = B t := rfl
  have hBB : starRingEnd ℂ (B t) = sphereComplexA (a (Real.log t)) := star_star _
  have hd_inner :
      starRingEnd ℂ (deriv (fun x ↦ starRingEnd ℂ (sphereComplexA (a (Real.log x)))) t) =
        deriv A t := by
    change starRingEnd ℂ (deriv B t) = deriv A t
    rw [hdB_eq t ⟨ht_pos, ht_mem⟩]; exact star_star _
  rw [hB_def, hBB, hd_inner] at hode
  rw [hBB]
  linear_combination hode

/-! ### 6. Non-Degenerate Intended-Domain Witnesses & Source-Discrepancy Counterexamples -/

/-- **Uniform precession on a parallel of latitude $z = z_0 \in (-1, 1)$:** for any autonomous
potential `U₀` and $\omega \neq 0$, $\mathbf{a}(\tau) = (r_0\cos(\omega\tau), r_0\sin(\omega\tau),
z_0)$ with $r_0 = \sqrt{1 - z_0^2}$ solves `IsSphereTopSolOn` globally on `Set.univ`. -/
theorem isSphereTopSolOn_uniformPrecession (U₀ : ℝ → ℝ) {z₀ freq : ℝ}
    (hz₀ : z₀ ∈ Set.Ioo (-1 : ℝ) 1) (hfreq : freq ≠ 0) :
    let r₀ := Real.sqrt (1 - z₀ ^ 2)
    let lr := deriv U₀ z₀ * r₀ / freq
    let lz := freq + deriv U₀ z₀ * z₀ / freq
    IsSphereTopSolOn (fun _ ↦ U₀)
      (fun τ ↦ ![r₀ * Real.cos (freq * τ), r₀ * Real.sin (freq * τ), z₀])
      (fun τ ↦ ![lr * Real.cos (freq * τ), lr * Real.sin (freq * τ), lz]) Set.univ := by
  intro r₀ lr lz
  have hr₀_sq : r₀ ^ 2 = 1 - z₀ ^ 2 := Real.sq_sqrt (by nlinarith [hz₀.1, hz₀.2])
  have hlin : ContDiff ℝ 2 (fun τ : ℝ ↦ freq * τ) := contDiff_const.mul contDiff_id
  have hcos := (Real.contDiff_cos.comp hlin).contDiffOn (s := Set.univ)
  have hsin := (Real.contDiff_sin.comp hlin).contDiffOn (s := Set.univ)
  have ha_cd : ContDiffOn ℝ 2
      (fun τ ↦ ![r₀ * Real.cos (freq * τ), r₀ * Real.sin (freq * τ), z₀]) Set.univ :=
    contDiffOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact (contDiffOn_const.mul hcos).congr fun _ _ ↦ rfl
      · exact (contDiffOn_const.mul hsin).congr fun _ _ ↦ rfl
      · exact contDiffOn_const
  have hl_cd : ContDiffOn ℝ 2
      (fun τ ↦ ![lr * Real.cos (freq * τ), lr * Real.sin (freq * τ), lz]) Set.univ :=
    contDiffOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact (contDiffOn_const.mul hcos).congr fun _ _ ↦ rfl
      · exact (contDiffOn_const.mul hsin).congr fun _ _ ↦ rfl
      · exact contDiffOn_const
  refine ⟨isOpen_univ, ha_cd, hl_cd, fun τ _ ↦ ?_, fun τ _ ↦ ?_, fun τ _ ↦ ?_⟩
  · simp; linear_combination r₀ ^ 2 * Real.sin_sq_add_cos_sq (freq * τ) + hr₀_sq
  · have hd_cos : HasDerivAt (fun t ↦ Real.cos (freq * t)) (-freq * Real.sin (freq * τ)) τ :=
      ((Real.hasDerivAt_cos (freq * τ)).comp τ ((hasDerivAt_id τ).const_mul freq)).congr_deriv
        (by ring)
    have hd_sin : HasDerivAt (fun t ↦ Real.sin (freq * t)) (freq * Real.cos (freq * τ)) τ :=
      ((Real.hasDerivAt_sin (freq * τ)).comp τ ((hasDerivAt_id τ).const_mul freq)).congr_deriv
        (by ring)
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    fin_cases i
    · refine ((hd_cos.const_mul r₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [cross_apply, lr, lz]; field_simp [hfreq]; ring
    · refine ((hd_sin.const_mul r₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [cross_apply, lr, lz]; field_simp [hfreq]; ring
    · exact ((hasDerivAt_const τ z₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [cross_apply]; ring)
  · have hd_cos : HasDerivAt (fun t ↦ Real.cos (freq * t)) (-freq * Real.sin (freq * τ)) τ :=
      ((Real.hasDerivAt_cos (freq * τ)).comp τ ((hasDerivAt_id τ).const_mul freq)).congr_deriv
        (by ring)
    have hd_sin : HasDerivAt (fun t ↦ Real.sin (freq * t)) (freq * Real.cos (freq * τ)) τ :=
      ((Real.hasDerivAt_sin (freq * τ)).comp τ ((hasDerivAt_id τ).const_mul freq)).congr_deriv
        (by ring)
    refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
    fin_cases i
    · refine ((hd_cos.const_mul lr).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [cross_apply, lr]; field_simp [hfreq]
    · refine ((hd_sin.const_mul lr).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp [cross_apply, lr]; field_simp [hfreq]
    · exact ((hasDerivAt_const τ lz).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [cross_apply])

/-- Non-degenerate uniform-precession witness at latitude $z_0 = 3/5 \in (-1, 1)$ with $\omega = 2$
under $U(z) = z$, exhibiting $L_3 = 17/10 \neq 0$, $l_z = 23/10 \neq 0$, and proving that the
printed matrix in `eqn:C2sys` fails on $(a, l)$ at $\tau = 0$. -/
theorem sphereTop_uniformPrecession_witness :
    let a : ℝ → Fin 3 → ℝ :=
      fun τ ↦ ![(4 / 5 : ℝ) * Real.cos (2 * τ), (4 / 5 : ℝ) * Real.sin (2 * τ), 3 / 5]
    let l : ℝ → Fin 3 → ℝ :=
      fun τ ↦ ![(2 / 5 : ℝ) * Real.cos (2 * τ), (2 / 5 : ℝ) * Real.sin (2 * τ), 23 / 10]
    IsSphereTopSolOn (fun _ z ↦ z) a l Set.univ ∧
      (∀ τ, a τ ⬝ᵥ l τ = 17 / 10 ∧ l τ 2 = 23 / 10) ∧
      ![deriv (fun t ↦ sphereComplexA (a t)) 0, deriv (fun t ↦ sphereComplexL (l t)) 0] ≠
        printedSphereC2Matrix (l 0 2) (a 0 2) (deriv (fun z : ℝ ↦ z) (a 0 2)) *ᵥ
          ![sphereComplexA (a 0), sphereComplexL (l 0)] := by
  intro a l
  have hsol0 := isSphereTopSolOn_uniformPrecession (fun z : ℝ ↦ z)
    (z₀ := 3 / 5) (freq := 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
  have hsqrt : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdu : deriv (fun z : ℝ ↦ z) (3 / 5 : ℝ) = 1 := by simp
  have hsol : IsSphereTopSolOn (fun _ z ↦ z) a l Set.univ :=
    hsol0.congr (fun τ _ ↦ by dsimp only [a]; rw [hsqrt]) (fun τ _ ↦ by
      ext i; fin_cases i <;> simp only [l, hsqrt, hdu] <;> ring)
  refine ⟨hsol, fun τ ↦ ⟨?_, rfl⟩, ?_⟩
  · dsimp only [a, l]; simp
    linear_combination (8 / 25 : ℝ) * Real.sin_sq_add_cos_sq (2 * τ)
  · intro heq; rw [(hsol.c2Matrix_system (mem_univ (0 : ℝ))).1] at heq
    have h0 := congrFun heq 1
    simp only [a, sphereC2Matrix_apply, printedSphereC2Matrix_apply, sphereComplexA_apply,
      sphereComplexL_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.cos_zero, Real.sin_zero] at h0
    have him := congrArg Complex.im h0; norm_num at him

/-- **Non-autonomous pole-approaching separatrix witness ($\gamma = 2, \delta = -2$):**
$\mathbf{a}(\tau) = (\mathrm{sech}(e^\tau), 0, \tanh(e^\tau))$ and
$\mathbf{l}(\tau) = (0, -e^\tau \mathrm{sech}(e^\tau), 0)$ solve
`IsSphereTopSolOn (spherePainlevePot 2 (-2))` and `IsZPainleveVOn 0 0 2 (-2)` on `Set.univ`. -/
theorem isSphereTopSolOn_sech_tanh_exp :
    let a : ℝ → Fin 3 → ℝ :=
      fun τ ↦ ![(Real.cosh (Real.exp τ))⁻¹, 0, Real.tanh (Real.exp τ)]
    let l : ℝ → Fin 3 → ℝ :=
      fun τ ↦ ![0, -Real.exp τ * (Real.cosh (Real.exp τ))⁻¹, 0]
    IsSphereTopSolOn (spherePainlevePot 2 (-2)) a l Set.univ ∧
      IsZPainleveVOn 0 0 2 (-2) (fun τ ↦ a τ 2) Set.univ ∧ deriv (fun τ ↦ a τ 2) 0 ≠ 0 := by
  intro a l
  have hcosh_cd : ContDiff ℝ 2 (fun τ ↦ Real.cosh (Real.exp τ)) :=
    Real.contDiff_cosh.comp Real.contDiff_exp
  have hsech_cd : ContDiff ℝ 2 (fun τ ↦ (Real.cosh (Real.exp τ))⁻¹) :=
    hcosh_cd.inv fun τ ↦ (Real.cosh_pos (Real.exp τ)).ne'
  have htanh_cd : ContDiff ℝ 2 (fun τ ↦ Real.tanh (Real.exp τ)) := by
    rw [show (fun τ ↦ Real.tanh (Real.exp τ)) =
        fun τ ↦ Real.sinh (Real.exp τ) / Real.cosh (Real.exp τ) from
      funext fun τ ↦ Real.tanh_eq_sinh_div_cosh (Real.exp τ)]
    exact (Real.contDiff_sinh.comp Real.contDiff_exp).div hcosh_cd
      fun τ ↦ (Real.cosh_pos (Real.exp τ)).ne'
  have ha_cd : ContDiffOn ℝ 2 a Set.univ := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i <;> [exact hsech_cd.contDiffOn; exact contDiffOn_const; exact htanh_cd.contDiffOn]
  have hl_cd : ContDiffOn ℝ 2 l Set.univ := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i <;> [exact contDiffOn_const;
      exact (Real.contDiff_exp.neg.mul hsech_cd).contDiffOn; exact contDiffOn_const]
  have hsech_d : ∀ τ : ℝ, HasDerivAt (fun t ↦ (Real.cosh (Real.exp t))⁻¹)
      (-Real.exp τ * Real.tanh (Real.exp τ) * (Real.cosh (Real.exp τ))⁻¹) τ := fun τ ↦ by
    refine (((Real.hasDerivAt_cosh (Real.exp τ)).comp τ (Real.hasDerivAt_exp τ)).inv
      (Real.cosh_pos (Real.exp τ)).ne').congr_deriv ?_
    dsimp only [Function.comp_apply]
    rw [Real.tanh_eq_sinh_div_cosh (Real.exp τ)]; field_simp [(Real.cosh_pos (Real.exp τ)).ne']
  have htanh_d : ∀ τ : ℝ, HasDerivAt (fun t ↦ Real.tanh (Real.exp t))
      (Real.exp τ * ((Real.cosh (Real.exp τ))⁻¹) ^ 2) τ := fun τ ↦ by
    have hdiv := ((Real.hasDerivAt_sinh (Real.exp τ)).comp τ (Real.hasDerivAt_exp τ)).div
      ((Real.hasDerivAt_cosh (Real.exp τ)).comp τ (Real.hasDerivAt_exp τ))
      (Real.cosh_pos (Real.exp τ)).ne'
    dsimp only [Function.comp_apply] at hdiv
    have hfn : ((Real.sinh ∘ Real.exp) / (Real.cosh ∘ Real.exp)) =
        fun t ↦ Real.tanh (Real.exp t) :=
      funext fun t ↦ (Real.tanh_eq_sinh_div_cosh (Real.exp t)).symm
    rw [hfn] at hdiv
    refine hdiv.congr_deriv ?_
    field_simp [(Real.cosh_pos (Real.exp τ)).ne']
    linear_combination Real.cosh_sq_sub_sinh_sq (Real.exp τ)
  have hsol : IsSphereTopSolOn (spherePainlevePot 2 (-2)) a l Set.univ := by
    refine ⟨isOpen_univ, ha_cd, hl_cd, fun τ _ ↦ ?_, fun τ _ ↦ ?_, fun τ _ ↦ ?_⟩
    · simp [a, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.cosh_pos (Real.exp τ)).ne']
      linear_combination -Real.cosh_sq_sub_sinh_sq (Real.exp τ)
    · refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
      fin_cases i
      · exact (hsech_d τ).congr_deriv (by simp [a, l, cross_apply]; ring)
      · exact (hasDerivAt_const τ (0 : ℝ)).congr_deriv (by simp [a, l, cross_apply])
      · exact (htanh_d τ).congr_deriv (by simp [a, l, cross_apply]; ring)
    · refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
      fin_cases i
      · exact (hasDerivAt_const τ (0 : ℝ)).congr_deriv (by simp [a, cross_apply])
      · refine ((Real.hasDerivAt_exp τ).neg.mul (hsech_d τ)).congr_deriv ?_
        simp [a, deriv_spherePainlevePot, cross_apply,
          show Real.exp (2 * τ) = Real.exp τ ^ 2 by rw [two_mul, Real.exp_add, sq]]; ring
      · exact (hasDerivAt_const τ (0 : ℝ)).congr_deriv (by simp [a, cross_apply])
  have hz_pv := hsol.isZPainleveVOn (pPlus := 0) (pMinus := 0)
    (fun τ _ ↦ by simp [a, l]) (fun _ _ ↦ by simp [l])
  have hs_eq : {τ ∈ (Set.univ : Set ℝ) | a τ 2 ≠ 1 ∧ a τ 2 ≠ -1} = Set.univ := by
    ext τ; simp only [mem_univ, true_and, iff_true]
    have hmem := zPainleveV_tanh_exp_witness.mem_Ioo (mem_univ τ); exact ⟨hmem.2.ne, hmem.1.ne'⟩
  rw [hs_eq, show -(0 : ℝ) ^ 2 = 0 by norm_num] at hz_pv
  refine ⟨hsol, hz_pv, ?_⟩
  rw [show deriv (fun τ ↦ a τ 2) 0 = ((Real.cosh 1)⁻¹) ^ 2 by simpa [a] using (htanh_d 0).deriv]
  exact pow_ne_zero 2 (inv_ne_zero (Real.cosh_pos 1).ne')

/-- Great-circle geodesic solution $\mathbf{a}(\tau) = (\sin\tau, 0, \cos\tau)$,
$\mathbf{l}(\tau) = (0, 1, 0)$ for zero potential, demonstrating that the printed $+i$ prefactor
on the right-hand side of the original-time nonlinear complex ODE fails at $t = e^{\pi/4}$ for
both $A(t) = a_x(\log t) + i a_y(\log t)$ and $\overline{A(t)}$. -/
theorem printed_nonlinear_complex_ode_fails_on_greatCircle :
    let a : ℝ → Fin 3 → ℝ := fun τ ↦ ![Real.sin τ, 0, Real.cos τ]
    let l : ℝ → Fin 3 → ℝ := fun _ ↦ ![0, 1, 0]
    let t₀ : ℝ := Real.exp (Real.pi / 4)
    let A : ℝ → ℂ := fun t ↦ sphereComplexA (a (Real.log t))
    let B : ℝ → ℂ := fun t ↦ star (A t)
    IsSphereTopSolOn (sphereHarmonicTimePot 0 0) a l Set.univ ∧ a (Real.log t₀) 2 ≠ 0 ∧
      (t₀ : ℂ) * deriv (deriv A) t₀ + (1 + Complex.I * (l (Real.log t₀) 2 : ℂ)) * deriv A t₀ ≠
        Complex.I *
          ((A t₀ * deriv B t₀ + B t₀ * deriv A t₀) / (2 * (a (Real.log t₀) 2 : ℂ) ^ 2)) *
          ((t₀ : ℂ) * deriv A t₀ + Complex.I * (l (Real.log t₀) 2 : ℂ) * A t₀) ∧
      (t₀ : ℂ) * deriv (deriv B) t₀ + (1 + Complex.I * (l (Real.log t₀) 2 : ℂ)) * deriv B t₀ ≠
        Complex.I *
          ((B t₀ * deriv A t₀ + A t₀ * deriv B t₀) / (2 * (a (Real.log t₀) 2 : ℂ) ^ 2)) *
          ((t₀ : ℂ) * deriv B t₀ + Complex.I * (l (Real.log t₀) 2 : ℂ) * B t₀) := by
  intro a l t₀ A B
  have ha_cd : ContDiffOn ℝ 2 a Set.univ := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i <;>
      [exact Real.contDiff_sin.contDiffOn; exact contDiffOn_const;
        exact Real.contDiff_cos.contDiffOn]
  have hsol : IsSphereTopSolOn (sphereHarmonicTimePot 0 0) a l Set.univ := by
    refine ⟨isOpen_univ, ha_cd, contDiffOn_const, fun τ _ ↦ ?_, fun τ _ ↦ ?_, fun τ _ ↦ ?_⟩
    · simp [a]; linear_combination Real.sin_sq_add_cos_sq τ
    · refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv
      fin_cases i
      · exact (Real.hasDerivAt_sin τ).congr_deriv (by simp [a, l, cross_apply])
      · exact (hasDerivAt_const τ (0 : ℝ)).congr_deriv (by simp [a, l, cross_apply])
      · exact (Real.hasDerivAt_cos τ).congr_deriv (by simp [a, l, cross_apply])
    · rw [deriv_const]; ext i; fin_cases i <;> simp [a, deriv_sphereHarmonicTimePot, cross_apply]
  have ht₀_pos : 0 < t₀ := Real.exp_pos _
  have hlog_t₀ : Real.log t₀ = Real.pi / 4 := Real.log_exp _
  have hcos_nz : a (Real.log t₀) 2 ≠ 0 := by
    dsimp only [a]; rw [hlog_t₀, Real.cos_pi_div_four]
    exact div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) two_ne_zero
  have hB_eq_A : B = A := by
    ext t
    simp only [B, A, sphereComplexA_apply, a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.ofReal_zero, mul_zero, add_zero, RCLike.star_def, Complex.conj_ofReal]
  have hexact := hsol.nonlinear_complex_ode_origTime ht₀_pos (mem_univ _) hcos_nz
  dsimp only at hexact
  simp only [show l (Real.log t₀) 2 = 0 from rfl, Complex.ofReal_zero, mul_zero, sub_zero,
    zero_mul, add_zero] at hexact
  let r₀ : ℝ := -(t₀⁻¹ * Real.sin (Real.pi / 4))
  have hr₀_pos : 0 < t₀⁻¹ * Real.sin (Real.pi / 4) := by
    dsimp only [t₀]; rw [Real.sin_pi_div_four]; positivity
  have hr₀_neg : r₀ < 0 := by dsimp only [r₀]; linarith
  have h_lhs_val : (t₀ : ℂ) * deriv (deriv A) t₀ + 1 * deriv A t₀ = (r₀ : ℂ) := by
    let g : ℝ → ℂ := fun τ ↦ sphereComplexA (a τ)
    have hg_cd : ContDiffOn ℝ 2 g Set.univ :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hsol.contDiffOn_a_coord 0)).add
        (contDiffOn_const.mul
          (Complex.ofRealCLM.contDiff.comp_contDiffOn (hsol.contDiffOn_a_coord 1)))
    obtain ⟨hdA, hddA⟩ := origTime_chain_derivs isOpen_univ hg_cd ht₀_pos (mem_univ _)
    have hdg1 : ∀ τ : ℝ, HasDerivAt g (Real.cos τ : ℂ) τ := fun τ ↦ by
      simpa [g, sphereComplexA_apply, a] using hasDerivAt_ofReal_comp (Real.hasDerivAt_sin τ)
    have hdg2 : HasDerivAt (deriv g) (-(Real.sin (Real.pi / 4) : ℂ)) (Real.pi / 4) := by
      rw [show deriv g = fun τ ↦ (Real.cos τ : ℂ) from funext fun τ ↦ (hdg1 τ).deriv]
      simpa using hasDerivAt_ofReal_comp (Real.hasDerivAt_cos (Real.pi / 4))
    have htC : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_pos.ne'
    rw [hddA, hdA.deriv, hlog_t₀, hdg2.deriv]
    dsimp only [r₀]; push_cast; field_simp [htC]; ring
  have hne : (t₀ : ℂ) * deriv (deriv A) t₀ +
        (1 + Complex.I * (l (Real.log t₀) 2 : ℂ)) * deriv A t₀ ≠
      Complex.I *
        ((A t₀ * deriv B t₀ + B t₀ * deriv A t₀) / (2 * (a (Real.log t₀) 2 : ℂ) ^ 2)) *
        ((t₀ : ℂ) * deriv A t₀ + Complex.I * (l (Real.log t₀) 2 : ℂ) * A t₀) := by
    simp only [show l (Real.log t₀) 2 = 0 from rfl, Complex.ofReal_zero, mul_zero, add_zero]
    intro hbad
    have hcomb : (1 + Complex.I) * ((t₀ : ℂ) * deriv (deriv A) t₀ + 1 * deriv A t₀) = 0 := by
      linear_combination Complex.I * hexact + hbad
    rw [h_lhs_val] at hcomb
    have hre := congrArg Complex.re hcomb
    simp only [Complex.add_re, Complex.one_re, Complex.I_re, Complex.add_im, Complex.one_im,
      Complex.I_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
    linarith
  exact ⟨hsol, hcos_nz, hne, by simpa [hB_eq_A] using hne⟩

end ComplexProjection

end Papers.arxiv_2310_05533
