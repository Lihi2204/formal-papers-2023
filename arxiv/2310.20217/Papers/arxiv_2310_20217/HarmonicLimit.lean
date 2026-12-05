module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Ghosh, Pijush K. Ghosh, "Quantum
   Integrability and Chaos in periodic Toda Lattice with Balanced Loss-Gain", arXiv:2310.20217
   (v1), https://arxiv.org/abs/2310.20217. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Basic
public import Papers.arxiv_2310_20217.ThreeParticleEffective

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic Oscillator Limit and $O(4)$ Block Diagonalization

Formalization of the limiting regime ($b \to 0$, $a \to \infty$ with $ab = \omega^2$ and $k = 0$)
of the three-particle periodic Toda lattice with balanced loss and gain, reducing the effective
two-dimensional magnetic system to an anisotropic harmonic oscillator in a uniform magnetic field,
together with its $\mathcal{PT}$-symmetry, phase transition at $9\omega^2 = 4\gamma^2$, phase-space
commutation matrix, eigenfrequencies $\Omega_\pm$, and explicit $O(4)$ block-diagonalizing
transformation.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_20217

open Filter Topology
open scoped Matrix

/-! ### 1. Harmonic Oscillator Limit of the Shifted Toda Potential -/

/-- Shifted two-dimensional Toda exponential potential in Jacobi coordinates $(Q_1, Q_2)$ under the
scaling $a = \omega^2 / b$ and $k = 0$ after subtracting the constant $3a/b$. -/
def shiftedTodaPotential2D (ω b Q₁ Q₂ : ℝ) : ℝ :=
  (ω ^ 2 / b ^ 2) *
    (Real.exp (-b * Real.sqrt 2 * Q₁) +
      Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
      Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂)) - 3)

/-- Definitional unfolding of `shiftedTodaPotential2D`. -/
@[simp]
theorem shiftedTodaPotential2D_def (ω b Q₁ Q₂ : ℝ) :
    shiftedTodaPotential2D ω b Q₁ Q₂ =
      (ω ^ 2 / b ^ 2) *
        (Real.exp (-b * Real.sqrt 2 * Q₁) +
          Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
          Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂)) - 3) := by
  dsimp [shiftedTodaPotential2D]

private theorem tendsto_exp_taylor2 (c : ℝ) :
    Tendsto (fun b ↦ (Real.exp (c * b) - 1 - c * b) / b ^ 2) (𝓝[≠] 0) (𝓝 (c ^ 2 / 2)) := by
  have hff' : ∀ b ∈ ({0}ᶜ : Set ℝ),
      HasDerivAt (fun x ↦ Real.exp (c * x) - 1 - c * x) (c * (Real.exp (c * b) - 1)) b := by
    intro b _
    have hlin : HasDerivAt (fun x ↦ c * x) (c * 1) b := (hasDerivAt_id b).const_mul c
    have hexp : HasDerivAt (fun x ↦ Real.exp (c * x)) (Real.exp (c * b) * (c * 1)) b :=
      (Real.hasDerivAt_exp (c * b)).comp b hlin
    exact ((hexp.sub_const 1).sub hlin).congr_deriv (by ring)
  have hgg' : ∀ b ∈ ({0}ᶜ : Set ℝ), HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * b) b := by
    intro b _
    simpa using (hasDerivAt_pow 2 b)
  have hg' : ∀ᶠ b in 𝓝[≠] (0 : ℝ), (2 * b) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact mul_ne_zero two_ne_zero hb
  have hfa : Tendsto (fun x ↦ Real.exp (c * x) - 1 - c * x) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun x ↦ Real.exp (c * x) - 1 - c * x) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const |>.sub
        (continuous_const.mul continuous_id)
    have h0 : Tendsto (fun x ↦ Real.exp (c * x) - 1 - c * x) (𝓝 0)
        (𝓝 (Real.exp (c * 0) - 1 - c * 0)) := hcont.continuousAt.tendsto
    have heval : Real.exp (c * 0) - 1 - c * 0 = 0 := by simp
    rw [heval] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hga : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto
    have heval : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [heval] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hslope0 : HasDerivAt (fun x ↦ Real.exp (c * x)) (Real.exp (c * 0) * (c * 1)) 0 :=
    (Real.hasDerivAt_exp (c * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul c)
  have hslope : Tendsto (fun b ↦ (Real.exp (c * b) - 1) / b) (𝓝[≠] 0) (𝓝 c) := by
    simpa [sub_zero, smul_eq_mul, div_eq_inv_mul] using hslope0.tendsto_slope_zero
  have hdiv :
      Tendsto (fun b ↦ (c * (Real.exp (c * b) - 1)) / (2 * b)) (𝓝[≠] 0) (𝓝 (c ^ 2 / 2)) := by
    have heq : (fun b ↦ (c * (Real.exp (c * b) - 1)) / (2 * b)) =
        (fun b ↦ (c / 2) * ((Real.exp (c * b) - 1) / b)) := by
      ext b; ring
    rw [heq]
    have hlim : (c / 2) * c = c ^ 2 / 2 := by ring
    rw [← hlim]
    exact hslope.const_mul (c / 2)
  exact HasDerivAt.lhopital_zero_nhdsNE
    (eventually_nhdsWithin_of_forall hff') (eventually_nhdsWithin_of_forall hgg') hg' hfa hga hdiv

/-- As $b \to 0$ with $ab = \omega^2$ and $k = 0$, the shifted Toda potential converges to the
isotropic quadratic harmonic potential $\frac{3\omega^2}{2}(Q_1^2 + Q_2^2)$. -/
theorem tendsto_shiftedTodaPotential2D (ω Q₁ Q₂ : ℝ) :
    Tendsto (fun b ↦ shiftedTodaPotential2D ω b Q₁ Q₂)
      (𝓝[≠] 0) (𝓝 ((3 * ω ^ 2 / 2) * (Q₁ ^ 2 + Q₂ ^ 2))) := by
  set c₁ := -Real.sqrt 2 * Q₁
  set c₂ := (Q₁ + Real.sqrt 3 * Q₂) / Real.sqrt 2
  set c₃ := (Q₁ - Real.sqrt 3 * Q₂) / Real.sqrt 2
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum_c : c₁ + c₂ + c₃ = 0 := by
    dsimp [c₁, c₂, c₃]
    field_simp [hs2]
    linear_combination -Q₁ * hsq2
  have hsum_sq : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 3 * (Q₁ ^ 2 + Q₂ ^ 2) := by
    dsimp [c₁, c₂, c₃]
    field_simp [hs2]
    linear_combination
      (Q₁ ^ 2 * (Real.sqrt 2 ^ 2 - 1) - 3 * Q₂ ^ 2) * hsq2 + 2 * Q₂ ^ 2 * hsq3
  have hrew : ∀ b ≠ (0 : ℝ), shiftedTodaPotential2D ω b Q₁ Q₂ =
      ω ^ 2 * ((Real.exp (c₁ * b) - 1 - c₁ * b) / b ^ 2 +
        (Real.exp (c₂ * b) - 1 - c₂ * b) / b ^ 2 +
        (Real.exp (c₃ * b) - 1 - c₃ * b) / b ^ 2) := by
    intro b hb
    rw [shiftedTodaPotential2D_def]
    have he1 : -b * Real.sqrt 2 * Q₁ = c₁ * b := by dsimp [c₁]; ring
    have he2 : (b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂) = c₂ * b := by dsimp [c₂]; ring
    have he3 : (b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂) = c₃ * b := by dsimp [c₃]; ring
    rw [he1, he2, he3]
    field_simp [hb]
    linear_combination ω ^ 2 * b * hsum_c
  have hlim : Tendsto
      (fun b ↦ ω ^ 2 * ((Real.exp (c₁ * b) - 1 - c₁ * b) / b ^ 2 +
        (Real.exp (c₂ * b) - 1 - c₂ * b) / b ^ 2 +
        (Real.exp (c₃ * b) - 1 - c₃ * b) / b ^ 2))
      (𝓝[≠] 0) (𝓝 (ω ^ 2 * (c₁ ^ 2 / 2 + c₂ ^ 2 / 2 + c₃ ^ 2 / 2))) :=
    (((tendsto_exp_taylor2 c₁).add (tendsto_exp_taylor2 c₂)).add
      (tendsto_exp_taylor2 c₃)).const_mul (ω ^ 2)
  have hval : ω ^ 2 * (c₁ ^ 2 / 2 + c₂ ^ 2 / 2 + c₃ ^ 2 / 2) =
      (3 * ω ^ 2 / 2) * (Q₁ ^ 2 + Q₂ ^ 2) := by
    have hhalf : c₁ ^ 2 / 2 + c₂ ^ 2 / 2 + c₃ ^ 2 / 2 = (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) / 2 := by ring
    rw [hhalf, hsum_sq]
    ring
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (hrew b hb).symm

/-- Total harmonic-limit potential in Jacobi coordinates $(Q_1, Q_2)$ combining the
velocity-mediated potential $-\frac{\gamma^2}{6}(Q_1 + \sqrt{3}Q_2)^2$ and the quadratic Toda
limit $\frac{3\omega^2}{2}(Q_1^2 + Q_2^2)$. -/
def harmonicLimitPotential (ω γ Q₁ Q₂ : ℝ) : ℝ :=
  ((9 * ω ^ 2 - γ ^ 2) / 6) * Q₁ ^ 2 +
    ((3 * ω ^ 2 - γ ^ 2) / 2) * Q₂ ^ 2 -
    (γ ^ 2 / Real.sqrt 3) * Q₁ * Q₂

/-- Definitional unfolding of `harmonicLimitPotential`. -/
@[simp]
theorem harmonicLimitPotential_def (ω γ Q₁ Q₂ : ℝ) :
    harmonicLimitPotential ω γ Q₁ Q₂ =
      ((9 * ω ^ 2 - γ ^ 2) / 6) * Q₁ ^ 2 +
        ((3 * ω ^ 2 - γ ^ 2) / 2) * Q₂ ^ 2 -
        (γ ^ 2 / Real.sqrt 3) * Q₁ * Q₂ := by
  dsimp [harmonicLimitPotential]

/-- Expansion identity equating the sum of the velocity-mediated potential and the isotropic
harmonic Toda limit to `harmonicLimitPotential`. -/
theorem harmonicLimitPotential_eq (ω γ Q₁ Q₂ : ℝ) :
    -(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 + (3 * ω ^ 2 / 2) * (Q₁ ^ 2 + Q₂ ^ 2) =
      harmonicLimitPotential ω γ Q₁ Q₂ := by
  rw [harmonicLimitPotential_def]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs3]
  linear_combination -(2 * Real.sqrt 3 * γ ^ 2 * Q₂ ^ 2 + 4 * γ ^ 2 * Q₁ * Q₂) * hsq3

/-! ### 2. $30^\circ$ Rotation, Decoupled Anisotropic Oscillator, and $\mathcal{PT}$-Symmetry -/

/-- Orthogonal coordinate transformation $(X, Y) \mapsto (Q_1, Q_2)$ corresponding to a
$30^\circ$ rotation removing the $Q_1 Q_2$ cross-coupling. -/
def rot30ToJacobi (X Y : ℝ) : ℝ × ℝ :=
  ((Real.sqrt 3 / 2) * X + (1 / 2) * Y, -(1 / 2) * X + (Real.sqrt 3 / 2) * Y)

/-- Definitional unfolding of `rot30ToJacobi`. -/
@[simp]
theorem rot30ToJacobi_def (X Y : ℝ) :
    rot30ToJacobi X Y =
      ((Real.sqrt 3 / 2) * X + (1 / 2) * Y, -(1 / 2) * X + (Real.sqrt 3 / 2) * Y) := by
  dsimp [rot30ToJacobi]

/-- Inverse $30^\circ$ rotation $(Q_1, Q_2) \mapsto (X, Y)$. -/
def rot30FromJacobi (Q₁ Q₂ : ℝ) : ℝ × ℝ :=
  ((Real.sqrt 3 / 2) * Q₁ - (1 / 2) * Q₂, (1 / 2) * Q₁ + (Real.sqrt 3 / 2) * Q₂)

/-- Definitional unfolding of `rot30FromJacobi`. -/
@[simp]
theorem rot30FromJacobi_def (Q₁ Q₂ : ℝ) :
    rot30FromJacobi Q₁ Q₂ =
      ((Real.sqrt 3 / 2) * Q₁ - (1 / 2) * Q₂, (1 / 2) * Q₁ + (Real.sqrt 3 / 2) * Q₂) := by
  dsimp [rot30FromJacobi]

/-- `rot30ToJacobi` is left-inverse to `rot30FromJacobi`. -/
theorem rot30ToJacobi_rot30FromJacobi (Q₁ Q₂ : ℝ) :
    rot30ToJacobi (rot30FromJacobi Q₁ Q₂).1 (rot30FromJacobi Q₁ Q₂).2 = (Q₁, Q₂) := by
  rw [rot30FromJacobi_def, rot30ToJacobi_def]
  ext <;> dsimp only
  · linear_combination (1 / 4 * Q₁) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  · linear_combination (1 / 4 * Q₂) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- `rot30FromJacobi` is left-inverse to `rot30ToJacobi`. -/
theorem rot30FromJacobi_rot30ToJacobi (X Y : ℝ) :
    rot30FromJacobi (rot30ToJacobi X Y).1 (rot30ToJacobi X Y).2 = (X, Y) := by
  rw [rot30ToJacobi_def, rot30FromJacobi_def]
  ext <;> dsimp only
  · linear_combination (1 / 4 * X) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  · linear_combination (1 / 4 * Y) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- Euclidean norm preservation under `rot30ToJacobi`. -/
theorem rot30ToJacobi_normSq (X Y : ℝ) :
    (rot30ToJacobi X Y).1 ^ 2 + (rot30ToJacobi X Y).2 ^ 2 = X ^ 2 + Y ^ 2 := by
  rw [rot30ToJacobi_def]
  dsimp only
  linear_combination (1 / 4 * (X ^ 2 + Y ^ 2)) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- First squared anisotropic oscillator frequency $\omega_1^2 = 3\omega^2$. -/
def omega1Sq (ω : ℝ) : ℝ := 3 * ω ^ 2

/-- Definitional unfolding of `omega1Sq`. -/
@[simp]
theorem omega1Sq_def (ω : ℝ) : omega1Sq ω = 3 * ω ^ 2 := by
  dsimp [omega1Sq]

/-- Second squared anisotropic oscillator frequency
$\omega_2^2 = 3\omega^2 - \frac{4}{3}\gamma^2$. -/
def omega2Sq (ω γ : ℝ) : ℝ := 3 * ω ^ 2 - (4 / 3) * γ ^ 2

/-- Definitional unfolding of `omega2Sq`. -/
@[simp]
theorem omega2Sq_def (ω γ : ℝ) : omega2Sq ω γ = 3 * ω ^ 2 - (4 / 3) * γ ^ 2 := by
  dsimp [omega2Sq]

/-- In rotated coordinates $(X, Y)$, `harmonicLimitPotential` decouples into the anisotropic
harmonic potential $\frac{1}{2}\omega_1^2 X^2 + \frac{1}{2}\omega_2^2 Y^2$. -/
theorem harmonicLimitPotential_rot30 (ω γ X Y : ℝ) :
    harmonicLimitPotential ω γ (rot30ToJacobi X Y).1 (rot30ToJacobi X Y).2 =
      (1 / 2) * omega1Sq ω * X ^ 2 + (1 / 2) * omega2Sq ω γ * Y ^ 2 := by
  rw [← harmonicLimitPotential_eq, rot30ToJacobi_normSq, omega1Sq_def, omega2Sq_def]
  have hlin : (rot30ToJacobi X Y).1 + Real.sqrt 3 * (rot30ToJacobi X Y).2 = 2 * Y := by
    rw [rot30ToJacobi_def]
    dsimp only
    linear_combination (1 / 2 * Y) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [hlin]
  ring

/-- Rotational covariance of the uniform magnetic minimal-coupling kinetic energy under
`rot30ToJacobi`. -/
theorem kineticMagnetic_rot30 (γ X Y PX PY : ℝ) :
    let Q := rot30ToJacobi X Y
    let P := rot30ToJacobi PX PY
    (P.1 + (γ / (4 * Real.sqrt 3)) * Q.2) ^ 2 +
        (P.2 - (γ / (4 * Real.sqrt 3)) * Q.1) ^ 2 =
      (PX + (γ / (4 * Real.sqrt 3)) * Y) ^ 2 +
        (PY - (γ / (4 * Real.sqrt 3)) * X) ^ 2 := by
  dsimp only
  rw [rot30ToJacobi_def, rot30ToJacobi_def]
  dsimp only
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs3]
  linear_combination
    (16 * Real.sqrt 3 ^ 2 * (PX ^ 2 + PY ^ 2) +
      γ ^ 2 * (X ^ 2 + Y ^ 2) + 8 * Real.sqrt 3 * γ * (PX * Y - PY * X)) * hsq3

/-- Partial derivative $\partial_X \varphi(X, Y)$ in rotated coordinates. -/
def rotPartialX (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun x ↦ φ (x, p.2)) p.1

/-- Definitional unfolding of `rotPartialX`. -/
@[simp]
theorem rotPartialX_def (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rotPartialX φ p = deriv (fun x ↦ φ (x, p.2)) p.1 := by
  dsimp [rotPartialX]

/-- Partial derivative $\partial_Y \varphi(X, Y)$ in rotated coordinates. -/
def rotPartialY (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun y ↦ φ (p.1, y)) p.2

/-- Definitional unfolding of `rotPartialY`. -/
@[simp]
theorem rotPartialY_def (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rotPartialY φ p = deriv (fun y ↦ φ (p.1, y)) p.2 := by
  dsimp [rotPartialY]

/-- Rotated kinetic momentum operator $\Pi_X = -i\partial_X + \frac{\gamma}{4\sqrt{3}} Y$. -/
def rotMagMomX (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -Complex.I * rotPartialX φ p + ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ) * φ p

/-- Definitional unfolding of `rotMagMomX`. -/
@[simp]
theorem rotMagMomX_def (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rotMagMomX γ φ p =
      -Complex.I * rotPartialX φ p + ((γ / (4 * Real.sqrt 3) * p.2 : ℝ) : ℂ) * φ p := by
  dsimp [rotMagMomX]

/-- Rotated kinetic momentum operator $\Pi_Y = -i\partial_Y - \frac{\gamma}{4\sqrt{3}} X$. -/
def rotMagMomY (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -Complex.I * rotPartialY φ p - ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ) * φ p

/-- Definitional unfolding of `rotMagMomY`. -/
@[simp]
theorem rotMagMomY_def (γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rotMagMomY γ φ p =
      -Complex.I * rotPartialY φ p - ((γ / (4 * Real.sqrt 3) * p.1 : ℝ) : ℂ) * φ p := by
  dsimp [rotMagMomY]

/-- Quantum two-dimensional anisotropic harmonic oscillator Hamiltonian in a uniform magnetic field
in rotated coordinates $(X, Y)$. -/
def harmonicLimitHam (ω γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  rotMagMomX γ (rotMagMomX γ φ) p / 2 +
    rotMagMomY γ (rotMagMomY γ φ) p / 2 +
    (((1 / 2) * omega1Sq ω * p.1 ^ 2 + (1 / 2) * omega2Sq ω γ * p.2 ^ 2 : ℝ) : ℂ) * φ p

/-- Definitional unfolding of `harmonicLimitHam`. -/
@[simp]
theorem harmonicLimitHam_def (ω γ : ℝ) (φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    harmonicLimitHam ω γ φ p =
      rotMagMomX γ (rotMagMomX γ φ) p / 2 +
        rotMagMomY γ (rotMagMomY γ φ) p / 2 +
        (((1 / 2) * omega1Sq ω * p.1 ^ 2 + (1 / 2) * omega2Sq ω γ * p.2 ^ 2 : ℝ) : ℂ) * φ p := by
  dsimp [harmonicLimitHam]

private theorem hasDerivAt_rotFromQ1 (Q : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ ↦ rot30FromJacobi x Q.2)
      ((Real.sqrt 3 / 2 : ℝ), (1 / 2 : ℝ)) Q.1 := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (Real.sqrt 3 / 2) * x - (1 / 2) * Q.2)
      (Real.sqrt 3 / 2) Q.1 := by
    have h0 := ((hasDerivAt_id Q.1).const_mul (Real.sqrt 3 / 2)).sub_const ((1 / 2) * Q.2)
    simpa [one_mul, mul_one] using h0
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2) * x + (Real.sqrt 3 / 2) * Q.2) (1 / 2) Q.1 := by
    have h0 := ((hasDerivAt_id Q.1).const_mul (1 / 2)).add_const ((Real.sqrt 3 / 2) * Q.2)
    simpa [one_mul, mul_one] using h0
  simpa [rot30FromJacobi] using h1.prodMk h2

private theorem hasDerivAt_rotFromQ2 (Q : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ rot30FromJacobi Q.1 y)
      ((-(1 / 2 : ℝ)), (Real.sqrt 3 / 2 : ℝ)) Q.2 := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (Real.sqrt 3 / 2) * Q.1 - (1 / 2) * y)
      (-(1 / 2 : ℝ)) Q.2 := by
    have h0 := ((hasDerivAt_id Q.2).const_mul (1 / 2)).const_sub ((Real.sqrt 3 / 2) * Q.1)
    simpa [one_mul, mul_one] using h0
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2) * Q.1 + (Real.sqrt 3 / 2) * y)
      (Real.sqrt 3 / 2) Q.2 := by
    have h0 := ((hasDerivAt_id Q.2).const_mul (Real.sqrt 3 / 2)).const_add ((1 / 2) * Q.1)
    simpa [one_mul, mul_one] using h0
  simpa [rot30FromJacobi] using h1.prodMk h2

private theorem partial2D1_rotPullback {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (X Y : ℝ) :
    partial2D1 (fun Q ↦ φ (rot30FromJacobi Q.1 Q.2)) (rot30ToJacobi X Y) =
      (Real.sqrt 3 / 2 : ℂ) * rotPartialX φ (X, Y) + (1 / 2 : ℂ) * rotPartialY φ (X, Y) := by
  set Q := rot30ToJacobi X Y
  have hQ_rot : rot30FromJacobi Q.1 Q.2 = (X, Y) := rot30FromJacobi_rot30ToJacobi X Y
  have h0 : HasFDerivAt φ (fderiv ℝ φ (X, Y)) (rot30FromJacobi Q.1 Q.2) := by
    rw [hQ_rot]
    exact (hφ (X, Y)).hasFDerivAt
  have hd : HasDerivAt (fun x ↦ φ (rot30FromJacobi x Q.2))
      (fderiv ℝ φ (X, Y) ((Real.sqrt 3 / 2 : ℝ), (1 / 2 : ℝ))) Q.1 :=
    h0.comp_hasDerivAt Q.1 (hasDerivAt_rotFromQ1 Q)
  rw [partial2D1_def, hd.deriv]
  have hvec : ((Real.sqrt 3 / 2 : ℝ), (1 / 2 : ℝ)) =
      (Real.sqrt 3 / 2) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hx : rotPartialX φ (X, Y) = fderiv ℝ φ (X, Y) (1, 0) :=
    ((hφ (X, Y)).hasFDerivAt.comp_hasDerivAt X
      (HasDerivAt.prodMk (hasDerivAt_id X) (hasDerivAt_const X Y))).deriv
  have hy : rotPartialY φ (X, Y) = fderiv ℝ φ (X, Y) (0, 1) :=
    ((hφ (X, Y)).hasFDerivAt.comp_hasDerivAt Y
      (HasDerivAt.prodMk (hasDerivAt_const Y X) (hasDerivAt_id Y))).deriv
  rw [hvec, map_add, map_smul, map_smul, ← hx, ← hy, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

private theorem partial2D2_rotPullback {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (X Y : ℝ) :
    partial2D2 (fun Q ↦ φ (rot30FromJacobi Q.1 Q.2)) (rot30ToJacobi X Y) =
      -(1 / 2 : ℂ) * rotPartialX φ (X, Y) + (Real.sqrt 3 / 2 : ℂ) * rotPartialY φ (X, Y) := by
  set Q := rot30ToJacobi X Y
  have hQ_rot : rot30FromJacobi Q.1 Q.2 = (X, Y) := rot30FromJacobi_rot30ToJacobi X Y
  have h0 : HasFDerivAt φ (fderiv ℝ φ (X, Y)) (rot30FromJacobi Q.1 Q.2) := by
    rw [hQ_rot]
    exact (hφ (X, Y)).hasFDerivAt
  have hd : HasDerivAt (fun y ↦ φ (rot30FromJacobi Q.1 y))
      (fderiv ℝ φ (X, Y) (-(1 / 2 : ℝ), (Real.sqrt 3 / 2 : ℝ))) Q.2 :=
    h0.comp_hasDerivAt Q.2 (hasDerivAt_rotFromQ2 Q)
  rw [partial2D2_def, hd.deriv]
  have hvec : (-(1 / 2 : ℝ), (Real.sqrt 3 / 2 : ℝ)) =
      (-(1 / 2 : ℝ)) • ((1 : ℝ), (0 : ℝ)) + (Real.sqrt 3 / 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hx : rotPartialX φ (X, Y) = fderiv ℝ φ (X, Y) (1, 0) :=
    ((hφ (X, Y)).hasFDerivAt.comp_hasDerivAt X
      (HasDerivAt.prodMk (hasDerivAt_id X) (hasDerivAt_const X Y))).deriv
  have hy : rotPartialY φ (X, Y) = fderiv ℝ φ (X, Y) (0, 1) :=
    ((hφ (X, Y)).hasFDerivAt.comp_hasDerivAt Y
      (HasDerivAt.prodMk (hasDerivAt_const Y X) (hasDerivAt_id Y))).deriv
  rw [hvec, map_add, map_smul, map_smul, ← hx, ← hy, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

private theorem symGaugeMom1_rotPullback (γ : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (Q : ℝ × ℝ) :
    symGaugeMom1 γ (fun r ↦ φ (rot30FromJacobi r.1 r.2)) Q =
      (Real.sqrt 3 / 2 : ℂ) * rotMagMomX γ φ (rot30FromJacobi Q.1 Q.2) +
        (1 / 2 : ℂ) * rotMagMomY γ φ (rot30FromJacobi Q.1 Q.2) := by
  set p := rot30FromJacobi Q.1 Q.2
  have hQ : rot30ToJacobi p.1 p.2 = Q := rot30ToJacobi_rot30FromJacobi Q.1 Q.2
  have hp : partial2D1 (fun r ↦ φ (rot30FromJacobi r.1 r.2)) Q =
      (Real.sqrt 3 / 2 : ℂ) * rotPartialX φ p + (1 / 2 : ℂ) * rotPartialY φ p := by
    have h0 := partial2D1_rotPullback hφ p.1 p.2
    rwa [hQ] at h0
  have hQ2 : Q.2 = -(1 / 2) * p.1 + (Real.sqrt 3 / 2) * p.2 := by
    have h2 := congrArg Prod.snd hQ
    rw [rot30ToJacobi_def] at h2
    exact h2.symm
  rw [symGaugeMom1_def, hp, rotMagMomX_def, rotMagMomY_def]
  change -Complex.I * ((Real.sqrt 3 / 2 : ℂ) * rotPartialX φ p + (1 / 2 : ℂ) * rotPartialY φ p) +
      ((γ / (4 * Real.sqrt 3) * Q.2 : ℝ) : ℂ) * φ p = _
  rw [hQ2]
  push_cast
  ring

private theorem symGaugeMom2_rotPullback (γ : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (Q : ℝ × ℝ) :
    symGaugeMom2 γ (fun r ↦ φ (rot30FromJacobi r.1 r.2)) Q =
      -(1 / 2 : ℂ) * rotMagMomX γ φ (rot30FromJacobi Q.1 Q.2) +
        (Real.sqrt 3 / 2 : ℂ) * rotMagMomY γ φ (rot30FromJacobi Q.1 Q.2) := by
  set p := rot30FromJacobi Q.1 Q.2
  have hQ : rot30ToJacobi p.1 p.2 = Q := rot30ToJacobi_rot30FromJacobi Q.1 Q.2
  have hp : partial2D2 (fun r ↦ φ (rot30FromJacobi r.1 r.2)) Q =
      -(1 / 2 : ℂ) * rotPartialX φ p + (Real.sqrt 3 / 2 : ℂ) * rotPartialY φ p := by
    have h0 := partial2D2_rotPullback hφ p.1 p.2
    rwa [hQ] at h0
  have hQ1 : Q.1 = (Real.sqrt 3 / 2) * p.1 + (1 / 2) * p.2 := by
    have h1 := congrArg Prod.fst hQ
    rw [rot30ToJacobi_def] at h1
    exact h1.symm
  rw [symGaugeMom2_def, hp, rotMagMomX_def, rotMagMomY_def]
  change -Complex.I * (-(1 / 2 : ℂ) * rotPartialX φ p + (Real.sqrt 3 / 2 : ℂ) * rotPartialY φ p) -
      ((γ / (4 * Real.sqrt 3) * Q.1 : ℝ) : ℂ) * φ p = _
  rw [hQ1]
  push_cast
  ring

private theorem contDiff_fderiv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → ℂ} (hf : ContDiff ℝ (m + 1) f) (v : E) :
    ContDiff ℝ m (fun x ↦ fderiv ℝ f x v) :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hf.fderiv_right le_rfl)

private theorem contDiff_rotMagMomX (γ : ℝ) {m : ℕ} {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ (m + 1) φ) :
    ContDiff ℝ m (rotMagMomX γ φ) := by
  have hpx : rotPartialX φ = fun p ↦ fderiv ℝ φ p (1, 0) := by
    ext p
    exact ((hφ.differentiable (by positivity) p).hasFDerivAt.comp_hasDerivAt p.1
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv
  have heq : rotMagMomX γ φ = fun p ↦
      -Complex.I * rotPartialX φ p + Complex.ofRealCLM (γ / (4 * Real.sqrt 3) * p.2) * φ p :=
    rfl
  rw [heq, hpx]
  exact (contDiff_const.mul (contDiff_fderiv_eval hφ _)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul (hφ.of_le (by simp)))

private theorem contDiff_rotMagMomY (γ : ℝ) {m : ℕ} {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ (m + 1) φ) :
    ContDiff ℝ m (rotMagMomY γ φ) := by
  have hpy : rotPartialY φ = fun p ↦ fderiv ℝ φ p (0, 1) := by
    ext p
    exact ((hφ.differentiable (by positivity) p).hasFDerivAt.comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv
  have heq : rotMagMomY γ φ = fun p ↦
      -Complex.I * rotPartialY φ p - Complex.ofRealCLM (γ / (4 * Real.sqrt 3) * p.1) * φ p :=
    rfl
  rw [heq, hpy]
  exact (contDiff_const.mul (contDiff_fderiv_eval hφ _)).sub
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul (hφ.of_le (by simp)))

private theorem symGaugeMom1_add_fun (γ : ℝ) (f g : ℝ × ℝ → ℂ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (Q : ℝ × ℝ) :
    symGaugeMom1 γ (fun r ↦ f r + g r) Q = symGaugeMom1 γ f Q + symGaugeMom1 γ g Q := by
  rw [symGaugeMom1_def, symGaugeMom1_def, symGaugeMom1_def,
    partial2D1_def, partial2D1_def, partial2D1_def]
  have hdf : HasDerivAt (fun x ↦ f (x, Q.2)) (fderiv ℝ f (Q.1, Q.2) (1, 0)) Q.1 :=
    (hf (Q.1, Q.2)).hasFDerivAt.comp_hasDerivAt Q.1
      (HasDerivAt.prodMk (hasDerivAt_id Q.1) (hasDerivAt_const Q.1 Q.2))
  have hdg : HasDerivAt (fun x ↦ g (x, Q.2)) (fderiv ℝ g (Q.1, Q.2) (1, 0)) Q.1 :=
    (hg (Q.1, Q.2)).hasFDerivAt.comp_hasDerivAt Q.1
      (HasDerivAt.prodMk (hasDerivAt_id Q.1) (hasDerivAt_const Q.1 Q.2))
  have hsum : (fun x ↦ f (x, Q.2) + g (x, Q.2)) =
      (fun x ↦ f (x, Q.2)) + (fun x ↦ g (x, Q.2)) := rfl
  rw [hsum, hdf.deriv, hdg.deriv, (hdf.add hdg).deriv]
  ring

private theorem symGaugeMom1_const_mul_fun (γ : ℝ) (c : ℂ) (f : ℝ × ℝ → ℂ)
    (hf : Differentiable ℝ f) (Q : ℝ × ℝ) :
    symGaugeMom1 γ (fun r ↦ c * f r) Q = c * symGaugeMom1 γ f Q := by
  rw [symGaugeMom1_def, symGaugeMom1_def, partial2D1_def, partial2D1_def]
  have hdf : HasDerivAt (fun x ↦ f (x, Q.2)) (fderiv ℝ f (Q.1, Q.2) (1, 0)) Q.1 :=
    (hf (Q.1, Q.2)).hasFDerivAt.comp_hasDerivAt Q.1
      (HasDerivAt.prodMk (hasDerivAt_id Q.1) (hasDerivAt_const Q.1 Q.2))
  rw [show (fun x ↦ c * f (x, Q.2)) = fun x ↦ c * (fun u ↦ f (u, Q.2)) x from rfl,
    hdf.deriv, (hdf.const_mul c).deriv]
  ring

private theorem symGaugeMom2_add_fun (γ : ℝ) (f g : ℝ × ℝ → ℂ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (Q : ℝ × ℝ) :
    symGaugeMom2 γ (fun r ↦ f r + g r) Q = symGaugeMom2 γ f Q + symGaugeMom2 γ g Q := by
  rw [symGaugeMom2_def, symGaugeMom2_def, symGaugeMom2_def,
    partial2D2_def, partial2D2_def, partial2D2_def]
  have hdf : HasDerivAt (fun y ↦ f (Q.1, y)) (fderiv ℝ f (Q.1, Q.2) (0, 1)) Q.2 :=
    (hf (Q.1, Q.2)).hasFDerivAt.comp_hasDerivAt Q.2
      (HasDerivAt.prodMk (hasDerivAt_const Q.2 Q.1) (hasDerivAt_id Q.2))
  have hdg : HasDerivAt (fun y ↦ g (Q.1, y)) (fderiv ℝ g (Q.1, Q.2) (0, 1)) Q.2 :=
    (hg (Q.1, Q.2)).hasFDerivAt.comp_hasDerivAt Q.2
      (HasDerivAt.prodMk (hasDerivAt_const Q.2 Q.1) (hasDerivAt_id Q.2))
  have hsum : (fun y ↦ f (Q.1, y) + g (Q.1, y)) =
      (fun y ↦ f (Q.1, y)) + (fun y ↦ g (Q.1, y)) := rfl
  rw [hsum, hdf.deriv, hdg.deriv, (hdf.add hdg).deriv]
  ring

private theorem symGaugeMom2_const_mul_fun (γ : ℝ) (c : ℂ) (f : ℝ × ℝ → ℂ)
    (hf : Differentiable ℝ f) (Q : ℝ × ℝ) :
    symGaugeMom2 γ (fun r ↦ c * f r) Q = c * symGaugeMom2 γ f Q := by
  rw [symGaugeMom2_def, symGaugeMom2_def, partial2D2_def, partial2D2_def]
  have hdf : HasDerivAt (fun y ↦ f (Q.1, y)) (fderiv ℝ f (Q.1, Q.2) (0, 1)) Q.2 :=
    (hf (Q.1, Q.2)).hasFDerivAt.comp_hasDerivAt Q.2
      (HasDerivAt.prodMk (hasDerivAt_const Q.2 Q.1) (hasDerivAt_id Q.2))
  rw [show (fun y ↦ c * f (Q.1, y)) = fun y ↦ c * (fun v ↦ f (Q.1, v)) y from rfl,
    hdf.deriv, (hdf.const_mul c).deriv]
  ring

private theorem differentiable_rotPullback {f : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun r : ℝ × ℝ ↦ f (rot30FromJacobi r.1 r.2)) := by
  have hlin : Differentiable ℝ (fun r : ℝ × ℝ ↦ rot30FromJacobi r.1 r.2) := by
    have h1 : Differentiable ℝ (fun r : ℝ × ℝ ↦ (Real.sqrt 3 / 2) * r.1 - (1 / 2) * r.2) :=
      (differentiable_fst.const_mul (Real.sqrt 3 / 2)).sub (differentiable_snd.const_mul (1 / 2))
    have h2 : Differentiable ℝ (fun r : ℝ × ℝ ↦ (1 / 2) * r.1 + (Real.sqrt 3 / 2) * r.2) :=
      (differentiable_fst.const_mul (1 / 2)).add (differentiable_snd.const_mul (Real.sqrt 3 / 2))
    exact h1.prodMk h2
  exact hf.comp hlin

/-- Differential-operator equivalence under the $30^\circ$ rotation `rot30ToJacobi`:
pulling back $\varphi(X, Y)$ to Jacobi coordinates
$\psi(Q_1, Q_2) = \varphi(\mathrm{rot30FromJacobi}(Q_1, Q_2))$ maps the harmonic-limit magnetic
Hamiltonian $(\Pi_1^2 + \Pi_2^2)/2 + V_{\mathrm{harm}}$ directly to `harmonicLimitHam`. -/
theorem harmonicLimitHam_eq_pullback (ω γ : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (X Y : ℝ) :
    let ψ : ℝ × ℝ → ℂ := fun Q ↦ φ (rot30FromJacobi Q.1 Q.2)
    let Q := rot30ToJacobi X Y
    symGaugeMom1 γ (symGaugeMom1 γ ψ) Q / 2 +
        symGaugeMom2 γ (symGaugeMom2 γ ψ) Q / 2 +
        ((harmonicLimitPotential ω γ Q.1 Q.2 : ℝ) : ℂ) * ψ Q =
      harmonicLimitHam ω γ φ (X, Y) := by
  dsimp only
  set ψ : ℝ × ℝ → ℂ := fun Q ↦ φ (rot30FromJacobi Q.1 Q.2)
  set Q := rot30ToJacobi X Y
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by positivity)
  have hmx : Differentiable ℝ (rotMagMomX γ φ) :=
    (contDiff_rotMagMomX γ hφ).differentiable (by positivity)
  have hmy : Differentiable ℝ (rotMagMomY γ φ) :=
    (contDiff_rotMagMomY γ hφ).differentiable (by positivity)
  have hmx_pb : Differentiable ℝ (fun r : ℝ × ℝ ↦ rotMagMomX γ φ (rot30FromJacobi r.1 r.2)) :=
    differentiable_rotPullback hmx
  have hmy_pb : Differentiable ℝ (fun r : ℝ × ℝ ↦ rotMagMomY γ φ (rot30FromJacobi r.1 r.2)) :=
    differentiable_rotPullback hmy
  have h1_fun : symGaugeMom1 γ ψ = fun r ↦
      (Real.sqrt 3 / 2 : ℂ) * rotMagMomX γ φ (rot30FromJacobi r.1 r.2) +
        (1 / 2 : ℂ) * rotMagMomY γ φ (rot30FromJacobi r.1 r.2) :=
    funext (symGaugeMom1_rotPullback γ hφ1)
  have h2_fun : symGaugeMom2 γ ψ = fun r ↦
      -(1 / 2 : ℂ) * rotMagMomX γ φ (rot30FromJacobi r.1 r.2) +
        (Real.sqrt 3 / 2 : ℂ) * rotMagMomY γ φ (rot30FromJacobi r.1 r.2) :=
    funext (symGaugeMom2_rotPullback γ hφ1)
  have h11 : symGaugeMom1 γ (symGaugeMom1 γ ψ) Q =
      (Real.sqrt 3 / 2 : ℂ) *
          ((Real.sqrt 3 / 2 : ℂ) * rotMagMomX γ (rotMagMomX γ φ) (X, Y) +
            (1 / 2 : ℂ) * rotMagMomY γ (rotMagMomX γ φ) (X, Y)) +
        (1 / 2 : ℂ) *
          ((Real.sqrt 3 / 2 : ℂ) * rotMagMomX γ (rotMagMomY γ φ) (X, Y) +
            (1 / 2 : ℂ) * rotMagMomY γ (rotMagMomY γ φ) (X, Y)) := by
    rw [h1_fun, symGaugeMom1_add_fun γ _ _ (hmx_pb.const_mul _) (hmy_pb.const_mul _),
      symGaugeMom1_const_mul_fun γ _ _ hmx_pb, symGaugeMom1_const_mul_fun γ _ _ hmy_pb,
      symGaugeMom1_rotPullback γ hmx, symGaugeMom1_rotPullback γ hmy,
      rot30FromJacobi_rot30ToJacobi]
  have h22 : symGaugeMom2 γ (symGaugeMom2 γ ψ) Q =
      -(1 / 2 : ℂ) *
          (-(1 / 2 : ℂ) * rotMagMomX γ (rotMagMomX γ φ) (X, Y) +
            (Real.sqrt 3 / 2 : ℂ) * rotMagMomY γ (rotMagMomX γ φ) (X, Y)) +
        (Real.sqrt 3 / 2 : ℂ) *
          (-(1 / 2 : ℂ) * rotMagMomX γ (rotMagMomY γ φ) (X, Y) +
            (Real.sqrt 3 / 2 : ℂ) * rotMagMomY γ (rotMagMomY γ φ) (X, Y)) := by
    rw [h2_fun, symGaugeMom2_add_fun γ _ _ (hmx_pb.const_mul _) (hmy_pb.const_mul _),
      symGaugeMom2_const_mul_fun γ _ _ hmx_pb, symGaugeMom2_const_mul_fun γ _ _ hmy_pb,
      symGaugeMom2_rotPullback γ hmx, symGaugeMom2_rotPullback γ hmy,
      rot30FromJacobi_rot30ToJacobi]
  have hpot : harmonicLimitPotential ω γ Q.1 Q.2 =
      (1 / 2) * omega1Sq ω * X ^ 2 + (1 / 2) * omega2Sq ω γ * Y ^ 2 :=
    harmonicLimitPotential_rot30 ω γ X Y
  have hpsi : φ (rot30FromJacobi Q.1 Q.2) = φ (X, Y) := by
    dsimp only [Q]
    rw [rot30FromJacobi_rot30ToJacobi]
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [h11, h22, hpot, hpsi, harmonicLimitHam_def]
  linear_combination
    (rotMagMomX γ (rotMagMomX γ φ) (X, Y) + rotMagMomY γ (rotMagMomY γ φ) (X, Y)) / 8 * hsq3

private theorem hasDerivAt_rotPartialX {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    HasDerivAt (fun x ↦ φ (x, p.2)) (rotPartialX φ p) p.1 := by
  have hd : HasDerivAt (fun x ↦ φ (x, p.2))
      (fderiv ℝ φ p (1, 0)) p.1 :=
    (hφ p).hasFDerivAt.comp_hasDerivAt p.1
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
  simpa [rotPartialX, hd.deriv] using hd

private theorem hasDerivAt_rotPartialY {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (p : ℝ × ℝ) :
    HasDerivAt (fun y ↦ φ (p.1, y)) (rotPartialY φ p) p.2 := by
  have hd : HasDerivAt (fun y ↦ φ (p.1, y))
      (fderiv ℝ φ p (0, 1)) p.2 :=
    (hφ p).hasFDerivAt.comp_hasDerivAt p.2
      (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
  simpa [rotPartialY, hd.deriv] using hd

private theorem rotPartialX_pt {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (X Y : ℝ) :
    rotPartialX (fun p ↦ star (φ (p.1, -p.2))) (X, Y) = star (rotPartialX φ (X, -Y)) := by
  have hx : HasDerivAt (fun x ↦ φ (x, -Y)) (rotPartialX φ (X, -Y)) X :=
    hasDerivAt_rotPartialX hφ (X, -Y)
  have hstar : HasDerivAt (fun x ↦ Complex.conjCLE (φ (x, -Y)))
      (Complex.conjCLE (rotPartialX φ (X, -Y))) X :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt X hx
  exact hstar.deriv

private theorem rotPartialY_pt {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (X Y : ℝ) :
    rotPartialY (fun p ↦ star (φ (p.1, -p.2))) (X, Y) = -star (rotPartialY φ (X, -Y)) := by
  have hcoord : HasDerivAt (fun y : ℝ ↦ (X, -y)) ((0 : ℝ), (-1 : ℝ)) Y :=
    HasDerivAt.prodMk (hasDerivAt_const Y X) (hasDerivAt_neg Y)
  have hneg : HasDerivAt (fun y : ℝ ↦ φ (X, -y)) (fderiv ℝ φ (X, -Y) (0, -1)) Y :=
    (hφ (X, -Y)).hasFDerivAt.comp_hasDerivAt Y hcoord
  have hlin : fderiv ℝ φ (X, -Y) (0, -1) = -rotPartialY φ (X, -Y) := by
    have heq : ((0 : ℝ), (-1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hy : rotPartialY φ (X, -Y) = fderiv ℝ φ (X, -Y) (0, 1) :=
      ((hφ (X, -Y)).hasFDerivAt.comp_hasDerivAt (-Y)
        (HasDerivAt.prodMk (hasDerivAt_const (-Y) X) (hasDerivAt_id (-Y)))).deriv
    rw [heq, ContinuousLinearMap.map_neg, hy]
  rw [hlin] at hneg
  have hstar : HasDerivAt (fun y : ℝ ↦ Complex.conjCLE (φ (X, -y)))
      (Complex.conjCLE (-rotPartialY φ (X, -Y))) Y :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt Y hneg
  rw [rotPartialY_def]
  simpa [Complex.conjCLE_apply] using hstar.deriv

private theorem rotMagMomX_pt (γ : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (X Y : ℝ) :
    rotMagMomX γ (fun p ↦ star (φ (p.1, -p.2))) (X, Y) = -star (rotMagMomX γ φ (X, -Y)) := by
  rw [rotMagMomX_def, rotMagMomX_def, rotPartialX_pt hφ X Y]
  simp only [RCLike.star_def, map_add, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private theorem rotMagMomY_pt (γ : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : Differentiable ℝ φ) (X Y : ℝ) :
    rotMagMomY γ (fun p ↦ star (φ (p.1, -p.2))) (X, Y) = star (rotMagMomY γ φ (X, -Y)) := by
  rw [rotMagMomY_def, rotMagMomY_def, rotPartialY_pt hφ X Y]
  simp only [RCLike.star_def, map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem rotMagMomX_neg (γ : ℝ) (ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rotMagMomX γ (-ψ) p = -rotMagMomX γ ψ p := by
  rw [rotMagMomX_def, rotMagMomX_def, rotPartialX_def, rotPartialX_def]
  have hd : deriv (fun x ↦ (-ψ) (x, p.2)) p.1 = -deriv (fun x ↦ ψ (x, p.2)) p.1 := deriv.neg
  rw [hd, Pi.neg_apply]
  ring

/-- $\mathcal{PT}$-symmetry of `harmonicLimitHam` under parity
$\mathcal{P}: (X, Y) \mapsto (X, -Y)$ and time reversal
$\mathcal{T}: \varphi \mapsto \overline{\varphi}$. -/
theorem harmonicLimitHam_pt_symmetric (ω γ : ℝ) {φ : ℝ × ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (X Y : ℝ) :
    harmonicLimitHam ω γ (fun p ↦ star (φ (p.1, -p.2))) (X, Y) =
      star (harmonicLimitHam ω γ φ (X, -Y)) := by
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by positivity)
  have hmx1 : Differentiable ℝ (rotMagMomX γ φ) :=
    (contDiff_rotMagMomX γ hφ).differentiable (by positivity)
  have hmy1 : Differentiable ℝ (rotMagMomY γ φ) :=
    (contDiff_rotMagMomY γ hφ).differentiable (by positivity)
  have hstepX : rotMagMomX γ (fun p ↦ star (φ (p.1, -p.2))) =
      -(fun p ↦ star (rotMagMomX γ φ (p.1, -p.2))) := by
    ext p; exact rotMagMomX_pt γ hφ1 p.1 p.2
  have hstepY : rotMagMomY γ (fun p ↦ star (φ (p.1, -p.2))) =
      fun p ↦ star (rotMagMomY γ φ (p.1, -p.2)) := by
    ext p; exact rotMagMomY_pt γ hφ1 p.1 p.2
  have hX2 : rotMagMomX γ (rotMagMomX γ (fun p ↦ star (φ (p.1, -p.2)))) (X, Y) =
      star (rotMagMomX γ (rotMagMomX γ φ) (X, -Y)) := by
    rw [hstepX, rotMagMomX_neg, rotMagMomX_pt γ hmx1 X Y, neg_neg]
  have hY2 : rotMagMomY γ (rotMagMomY γ (fun p ↦ star (φ (p.1, -p.2)))) (X, Y) =
      star (rotMagMomY γ (rotMagMomY γ φ) (X, -Y)) := by
    rw [hstepY, rotMagMomY_pt γ hmy1 X Y]
  rw [harmonicLimitHam_def, harmonicLimitHam_def, hX2, hY2]
  simp only [RCLike.star_def, map_add, map_div₀, map_ofNat, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-! ### 3. Phase-Space Commutation Matrix, Eigenfrequencies, and Phase Transition -/

/-- Skew-symmetric $4 \times 4$ phase-space commutation matrix $M$ satisfying
$[U_i, U_j] = i M_{ij}$ for $U = (\omega_1 X, \Pi_X, \omega_2 Y, \Pi_Y)$. -/
def phaseSpaceCommMatrix (ω₁ ω₂ γ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => ω₁
    | 1, 0 => -ω₁
    | 1, 3 => γ / (2 * Real.sqrt 3)
    | 3, 1 => -(γ / (2 * Real.sqrt 3))
    | 2, 3 => ω₂
    | 3, 2 => -ω₂
    | _, _ => 0

/-- Definitional unfolding of `phaseSpaceCommMatrix`. -/
@[simp]
theorem phaseSpaceCommMatrix_apply (ω₁ ω₂ γ : ℝ) (i j : Fin 4) :
    phaseSpaceCommMatrix ω₁ ω₂ γ i j =
      match i, j with
      | 0, 1 => ω₁
      | 1, 0 => -ω₁
      | 1, 3 => γ / (2 * Real.sqrt 3)
      | 3, 1 => -(γ / (2 * Real.sqrt 3))
      | 2, 3 => ω₂
      | 3, 2 => -ω₂
      | _, _ => 0 := by
  rw [phaseSpaceCommMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- Skew-symmetry $M^T = -M$ of `phaseSpaceCommMatrix`. -/
theorem phaseSpaceCommMatrix_transpose (ω₁ ω₂ γ : ℝ) :
    (phaseSpaceCommMatrix ω₁ ω₂ γ)ᵀ = -phaseSpaceCommMatrix ω₁ ω₂ γ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseSpaceCommMatrix]

/-- Upper squared normal-mode frequency $\Omega_+^2$ of the coupled magnetic oscillator. -/
def eigenFreqPlusSq (ω γ : ℝ) : ℝ :=
  3 * (ω ^ 2 + (5 * |γ| / 24) * Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) - (5 / 24) * γ ^ 2)

/-- Definitional unfolding of `eigenFreqPlusSq`. -/
@[simp]
theorem eigenFreqPlusSq_def (ω γ : ℝ) :
    eigenFreqPlusSq ω γ =
      3 * (ω ^ 2 + (5 * |γ| / 24) * Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) - (5 / 24) * γ ^ 2) := by
  dsimp [eigenFreqPlusSq]

/-- Lower squared normal-mode frequency $\Omega_-^2$ of the coupled magnetic oscillator. -/
def eigenFreqMinusSq (ω γ : ℝ) : ℝ :=
  3 * (ω ^ 2 - (5 * |γ| / 24) * Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) - (5 / 24) * γ ^ 2)

/-- Definitional unfolding of `eigenFreqMinusSq`. -/
@[simp]
theorem eigenFreqMinusSq_def (ω γ : ℝ) :
    eigenFreqMinusSq ω γ =
      3 * (ω ^ 2 - (5 * |γ| / 24) * Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) - (5 / 24) * γ ^ 2) := by
  dsimp [eigenFreqMinusSq]

/-- Upper normal-mode frequency $\Omega_+ = \sqrt{\Omega_+^2}$. -/
def eigenFreqPlus (ω γ : ℝ) : ℝ :=
  Real.sqrt (eigenFreqPlusSq ω γ)

/-- Definitional unfolding of `eigenFreqPlus`. -/
@[simp]
theorem eigenFreqPlus_def (ω γ : ℝ) :
    eigenFreqPlus ω γ = Real.sqrt (eigenFreqPlusSq ω γ) := by
  dsimp [eigenFreqPlus]

/-- Lower normal-mode frequency $\Omega_- = \sqrt{\Omega_-^2}$. -/
def eigenFreqMinus (ω γ : ℝ) : ℝ :=
  Real.sqrt (eigenFreqMinusSq ω γ)

/-- Definitional unfolding of `eigenFreqMinus`. -/
@[simp]
theorem eigenFreqMinus_def (ω γ : ℝ) :
    eigenFreqMinus ω γ = Real.sqrt (eigenFreqMinusSq ω γ) := by
  dsimp [eigenFreqMinus]

/-- Sum of squared normal-mode frequencies
$\Omega_+^2 + \Omega_-^2 = 6\omega^2 - \frac{5}{4}\gamma^2$. -/
theorem eigenFreqSq_add (ω γ : ℝ) :
    eigenFreqPlusSq ω γ + eigenFreqMinusSq ω γ = 6 * ω ^ 2 - (5 / 4) * γ ^ 2 := by
  rw [eigenFreqPlusSq_def, eigenFreqMinusSq_def]
  ring

/-- Product of squared normal-mode frequencies
$\Omega_+^2 \Omega_-^2 = \omega^2 (9\omega^2 - 4\gamma^2)$. -/
theorem eigenFreqSq_mul (ω γ : ℝ) :
    eigenFreqPlusSq ω γ * eigenFreqMinusSq ω γ = ω ^ 2 * (9 * ω ^ 2 - 4 * γ ^ 2) := by
  rw [eigenFreqPlusSq_def, eigenFreqMinusSq_def]
  have hsq : Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) ^ 2 = γ ^ 2 + (16 / 25) * ω ^ 2 :=
    Real.sq_sqrt (by positivity)
  have habs : |γ| ^ 2 = γ ^ 2 := sq_abs γ
  calc
    (3 * (ω ^ 2 + (5 * |γ| / 24) * Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) - (5 / 24) * γ ^ 2)) *
        (3 * (ω ^ 2 - (5 * |γ| / 24) * Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) - (5 / 24) * γ ^ 2))
      = 9 * ((ω ^ 2 - (5 / 24) * γ ^ 2) ^ 2 -
          (25 / 576) * |γ| ^ 2 * Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) ^ 2) := by ring
    _ = 9 * ((ω ^ 2 - (5 / 24) * γ ^ 2) ^ 2 -
          (25 / 576) * γ ^ 2 * (γ ^ 2 + (16 / 25) * ω ^ 2)) := by rw [hsq, habs]
    _ = ω ^ 2 * (9 * ω ^ 2 - 4 * γ ^ 2) := by ring

private theorem eigenFreqMinusSq_le_eigenFreqPlusSq (ω γ : ℝ) :
    eigenFreqMinusSq ω γ ≤ eigenFreqPlusSq ω γ := by
  rw [eigenFreqMinusSq_def, eigenFreqPlusSq_def]
  have hnonneg : 0 ≤ (5 * |γ| / 24) * Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) := by positivity
  linarith

/-- Secular polynomial factorization and root identities for $\Omega_\pm^2$ whenever
$\omega_1^2 = 3\omega^2$ and $\omega_2^2 = 3\omega^2 - \frac{4}{3}\gamma^2$. -/
theorem eigenFreq_secular_eq (ω γ ω₁ ω₂ lam : ℝ)
    (h1 : ω₁ ^ 2 = 3 * ω ^ 2) (h2 : ω₂ ^ 2 = 3 * ω ^ 2 - (4 / 3) * γ ^ 2) :
    ((lam ^ 2 - ω₁ ^ 2) * (lam ^ 2 - ω₂ ^ 2) - (γ ^ 2 / 12) * lam ^ 2 =
        (lam ^ 2 - eigenFreqPlusSq ω γ) * (lam ^ 2 - eigenFreqMinusSq ω γ)) ∧
      ((eigenFreqPlusSq ω γ - ω₁ ^ 2) * (eigenFreqPlusSq ω γ - ω₂ ^ 2) =
        (γ ^ 2 / 12) * eigenFreqPlusSq ω γ) ∧
      ((eigenFreqMinusSq ω γ - ω₁ ^ 2) * (eigenFreqMinusSq ω γ - ω₂ ^ 2) =
        (γ ^ 2 / 12) * eigenFreqMinusSq ω γ) := by
  have hpoly : ∀ x : ℝ, (x - ω₁ ^ 2) * (x - ω₂ ^ 2) - (γ ^ 2 / 12) * x =
      (x - eigenFreqPlusSq ω γ) * (x - eigenFreqMinusSq ω γ) := by
    intro x
    have hadd := eigenFreqSq_add ω γ
    have hmul := eigenFreqSq_mul ω γ
    calc
      (x - ω₁ ^ 2) * (x - ω₂ ^ 2) - (γ ^ 2 / 12) * x
        = x ^ 2 - (ω₁ ^ 2 + ω₂ ^ 2 + γ ^ 2 / 12) * x + ω₁ ^ 2 * ω₂ ^ 2 := by ring
      _ = x ^ 2 - (6 * ω ^ 2 - (5 / 4) * γ ^ 2) * x + ω ^ 2 * (9 * ω ^ 2 - 4 * γ ^ 2) := by
        rw [h1, h2]; ring
      _ = x ^ 2 - (eigenFreqPlusSq ω γ + eigenFreqMinusSq ω γ) * x +
            eigenFreqPlusSq ω γ * eigenFreqMinusSq ω γ := by rw [← hadd, ← hmul]
      _ = (x - eigenFreqPlusSq ω γ) * (x - eigenFreqMinusSq ω γ) := by ring
  refine ⟨hpoly (lam ^ 2), ?_, ?_⟩
  · have hp := hpoly (eigenFreqPlusSq ω γ)
    linarith
  · have hm := hpoly (eigenFreqMinusSq ω γ)
    linarith

/-- Determinant of $i M$: $\det(i M) = \omega_1^2 \omega_2^2$. -/
theorem complexCommMatrix_det (ω₁ ω₂ γ : ℝ) :
    (Complex.I • (phaseSpaceCommMatrix ω₁ ω₂ γ).map Complex.ofReal).det =
      ((ω₁ ^ 2 * ω₂ ^ 2 : ℝ) : ℂ) := by
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    Complex.I • (phaseSpaceCommMatrix ω₁ ω₂ γ).map Complex.ofReal
  have hA : ∀ i j, A i j =
      match i, j with
      | 0, 1 => Complex.I * (ω₁ : ℂ)
      | 1, 0 => -(Complex.I * (ω₁ : ℂ))
      | 1, 3 => Complex.I * ((γ / (2 * Real.sqrt 3) : ℝ) : ℂ)
      | 3, 1 => -(Complex.I * ((γ / (2 * Real.sqrt 3) : ℝ) : ℂ))
      | 2, 3 => Complex.I * (ω₂ : ℂ)
      | 3, 2 => -(Complex.I * (ω₂ : ℂ))
      | _, _ => 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A, phaseSpaceCommMatrix]
  change A.det = _
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue]
  norm_num [Fin.succAbove]
  simp only [hA, Fin.isValue]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination ((ω₁ : ℂ) ^ 2 * (ω₂ : ℂ) ^ 2 * (Complex.I ^ 2 - 1)) * hI

/-- Specialization of $\det(i M)$ to $\omega_1^2 = 3\omega^2$ and
$\omega_2^2 = 3\omega^2 - \frac{4}{3}\gamma^2$: $\det(i M) = \omega^2(9\omega^2 - 4\gamma^2)$. -/
theorem complexCommMatrix_det_eq (ω γ ω₁ ω₂ : ℝ)
    (h1 : ω₁ ^ 2 = 3 * ω ^ 2) (h2 : ω₂ ^ 2 = 3 * ω ^ 2 - (4 / 3) * γ ^ 2) :
    (Complex.I • (phaseSpaceCommMatrix ω₁ ω₂ γ).map Complex.ofReal).det =
      ((ω ^ 2 * (9 * ω ^ 2 - 4 * γ ^ 2) : ℝ) : ℂ) := by
  rw [complexCommMatrix_det]
  congr 1
  rw [h1, h2]
  ring

/-- Unbroken $\mathcal{PT}$-symmetric phase ($\omega^2 > \frac{4}{9}\gamma^2$): both normal-mode
eigenfrequencies $\Omega_-$ and $\Omega_+$ are strictly positive real numbers. -/
theorem unbroken_phase_eigenFreq_pos (ω γ : ℝ) (h : (4 / 9) * γ ^ 2 < ω ^ 2) :
    0 < eigenFreqMinus ω γ ∧ 0 < eigenFreqPlus ω γ := by
  have hω : 0 < ω ^ 2 := by
    have hγ : 0 ≤ γ ^ 2 := sq_nonneg γ
    linarith
  have hmul : 0 < eigenFreqPlusSq ω γ * eigenFreqMinusSq ω γ := by
    rw [eigenFreqSq_mul]
    have hfac : 0 < 9 * ω ^ 2 - 4 * γ ^ 2 := by linarith
    exact mul_pos hω hfac
  have hadd : 0 < eigenFreqPlusSq ω γ + eigenFreqMinusSq ω γ := by
    rw [eigenFreqSq_add]
    have hγ : 0 ≤ γ ^ 2 := sq_nonneg γ
    linarith
  have hm : 0 < eigenFreqMinusSq ω γ := by nlinarith
  have hp : 0 < eigenFreqPlusSq ω γ := by nlinarith
  exact ⟨Real.sqrt_pos.mpr hm, Real.sqrt_pos.mpr hp⟩

/-- Critical phase boundary ($\omega^2 = \frac{4}{9}\gamma^2$): the lower eigenfrequency vanishes
($\Omega_- = 0$) and $\Omega_+^2 = \frac{17}{12}\gamma^2$. -/
theorem critical_phase_eigenFreq_zero (ω γ : ℝ) (h : ω ^ 2 = (4 / 9) * γ ^ 2) :
    eigenFreqMinus ω γ = 0 ∧ eigenFreqPlusSq ω γ = (17 / 12) * γ ^ 2 := by
  have hmul : eigenFreqPlusSq ω γ * eigenFreqMinusSq ω γ = 0 := by
    rw [eigenFreqSq_mul, h]
    ring
  have hadd : eigenFreqPlusSq ω γ + eigenFreqMinusSq ω γ = (17 / 12) * γ ^ 2 := by
    rw [eigenFreqSq_add, h]
    ring
  have hle : eigenFreqMinusSq ω γ ≤ eigenFreqPlusSq ω γ :=
    eigenFreqMinusSq_le_eigenFreqPlusSq ω γ
  have hγ : 0 ≤ γ ^ 2 := sq_nonneg γ
  rcases mul_eq_zero.mp hmul with hp0 | hm0
  · have hm_nonpos : eigenFreqMinusSq ω γ ≤ 0 := by linarith
    have hm_zero : eigenFreqMinusSq ω γ = 0 := by linarith
    have hp_val : eigenFreqPlusSq ω γ = (17 / 12) * γ ^ 2 := by linarith
    exact ⟨by rw [eigenFreqMinus_def, hm_zero, Real.sqrt_zero], hp_val⟩
  · have hp_val : eigenFreqPlusSq ω γ = (17 / 12) * γ ^ 2 := by linarith
    exact ⟨by rw [eigenFreqMinus_def, hm0, Real.sqrt_zero], hp_val⟩

/-- Broken $\mathcal{PT}$-symmetric phase ($0 < \omega^2 < \frac{4}{9}\gamma^2$): $\Omega_-^2 < 0$
(so $\Omega_-$ becomes purely imaginary) while $\Omega_+^2 > 0$. -/
theorem broken_phase_eigenFreqSq_neg (ω γ : ℝ) (hpos : 0 < ω ^ 2) (h : ω ^ 2 < (4 / 9) * γ ^ 2) :
    eigenFreqMinusSq ω γ < 0 ∧ 0 < eigenFreqPlusSq ω γ := by
  have hmul : eigenFreqPlusSq ω γ * eigenFreqMinusSq ω γ < 0 := by
    rw [eigenFreqSq_mul]
    have hfac : 9 * ω ^ 2 - 4 * γ ^ 2 < 0 := by linarith
    exact mul_neg_of_pos_of_neg hpos hfac
  have hle : eigenFreqMinusSq ω γ ≤ eigenFreqPlusSq ω γ :=
    eigenFreqMinusSq_le_eigenFreqPlusSq ω γ
  exact ⟨by nlinarith, by nlinarith⟩

/-! ### 4. Explicit $O(4)$ Orthogonal Block-Diagonalizer $O$ -/

/-- Block-diagonal $4 \times 4$ commutation matrix $M_B = \mathrm{diag}\!\left(\begin{pmatrix}
0 & \Omega_+ \\ -\Omega_+ & 0 \end{pmatrix}, \begin{pmatrix} 0 & \Omega_- \\ -\Omega_- & 0
\end{pmatrix}\right)$. -/
def blockDiagCommMatrix (Ωp Ωm : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => Ωp
    | 1, 0 => -Ωp
    | 2, 3 => Ωm
    | 3, 2 => -Ωm
    | _, _ => 0

/-- Definitional unfolding of `blockDiagCommMatrix`. -/
@[simp]
theorem blockDiagCommMatrix_apply (Ωp Ωm : ℝ) (i j : Fin 4) :
    blockDiagCommMatrix Ωp Ωm i j =
      match i, j with
      | 0, 1 => Ωp
      | 1, 0 => -Ωp
      | 2, 3 => Ωm
      | 3, 2 => -Ωm
      | _, _ => 0 := by
  rw [blockDiagCommMatrix, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- Normalization factor $a_\pm$ for the columns of the orthogonal transformation $O$. -/
def normFactor (ω₁ ω₂ γ Ω : ℝ) : ℝ :=
  Ω / Real.sqrt
    ((ω₂ ^ 2 - Ω ^ 2) ^ 2 * (ω₁ ^ 2 + Ω ^ 2) +
      (γ ^ 2 * Ω ^ 2 / 12) * (ω₂ ^ 2 + Ω ^ 2))

/-- Definitional unfolding of `normFactor`. -/
@[simp]
theorem normFactor_def (ω₁ ω₂ γ Ω : ℝ) :
    normFactor ω₁ ω₂ γ Ω =
      Ω / Real.sqrt
        ((ω₂ ^ 2 - Ω ^ 2) ^ 2 * (ω₁ ^ 2 + Ω ^ 2) +
          (γ ^ 2 * Ω ^ 2 / 12) * (ω₂ ^ 2 + Ω ^ 2)) := by
  dsimp [normFactor]

/-- Explicit $4 \times 4$ matrix $O$ block-diagonalizing $M$ via $M_B = O^T M O$. -/
def blockDiagOrthogonal (ω₁ ω₂ γ Ωp Ωm ap am : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (Real.sqrt 2 * ω₁ * ap / Ωp) * (ω₂ ^ 2 - Ωp ^ 2)
    | 0, 2 => (Real.sqrt 2 * ω₁ * am / Ωm) * (ω₂ ^ 2 - Ωm ^ 2)
    | 1, 1 => Real.sqrt 2 * ap * (ω₂ ^ 2 - Ωp ^ 2)
    | 1, 3 => Real.sqrt 2 * am * (ω₂ ^ 2 - Ωm ^ 2)
    | 2, 1 => -(ω₂ * γ * ap / Real.sqrt 6)
    | 2, 3 => -(ω₂ * γ * am / Real.sqrt 6)
    | 3, 0 => γ * ap * Ωp / Real.sqrt 6
    | 3, 2 => γ * am * Ωm / Real.sqrt 6
    | _, _ => 0

/-- Definitional unfolding of `blockDiagOrthogonal`. -/
@[simp]
theorem blockDiagOrthogonal_apply (ω₁ ω₂ γ Ωp Ωm ap am : ℝ) (i j : Fin 4) :
    blockDiagOrthogonal ω₁ ω₂ γ Ωp Ωm ap am i j =
      match i, j with
      | 0, 0 => (Real.sqrt 2 * ω₁ * ap / Ωp) * (ω₂ ^ 2 - Ωp ^ 2)
      | 0, 2 => (Real.sqrt 2 * ω₁ * am / Ωm) * (ω₂ ^ 2 - Ωm ^ 2)
      | 1, 1 => Real.sqrt 2 * ap * (ω₂ ^ 2 - Ωp ^ 2)
      | 1, 3 => Real.sqrt 2 * am * (ω₂ ^ 2 - Ωm ^ 2)
      | 2, 1 => -(ω₂ * γ * ap / Real.sqrt 6)
      | 2, 3 => -(ω₂ * γ * am / Real.sqrt 6)
      | 3, 0 => γ * ap * Ωp / Real.sqrt 6
      | 3, 2 => γ * am * Ωm / Real.sqrt 6
      | _, _ => 0 := by
  rw [blockDiagOrthogonal, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> rfl

private theorem normFactor_denom_pos (ω₁ ω₂ γ Ω : ℝ)
    (hω₂ : 0 < ω₂) (hγ : γ ≠ 0) (hΩ : 0 < Ω) :
    0 < (ω₂ ^ 2 - Ω ^ 2) ^ 2 * (ω₁ ^ 2 + Ω ^ 2) +
      (γ ^ 2 * Ω ^ 2 / 12) * (ω₂ ^ 2 + Ω ^ 2) := by
  have h1 : 0 ≤ (ω₂ ^ 2 - Ω ^ 2) ^ 2 * (ω₁ ^ 2 + Ω ^ 2) := by positivity
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have h2 : 0 < (γ ^ 2 * Ω ^ 2 / 12) * (ω₂ ^ 2 + Ω ^ 2) := by positivity
  linarith

private theorem normFactor_sq_identity_even (ω₁ ω₂ γ Ω : ℝ)
    (hω₂ : 0 < ω₂) (hγ : γ ≠ 0) (hΩ : 0 < Ω)
    (hsec : (Ω ^ 2 - ω₁ ^ 2) * (Ω ^ 2 - ω₂ ^ 2) = (γ ^ 2 / 12) * Ω ^ 2) :
    ((Real.sqrt 2 * ω₁ * normFactor ω₁ ω₂ γ Ω / Ω) * (ω₂ ^ 2 - Ω ^ 2)) ^ 2 +
      (γ * normFactor ω₁ ω₂ γ Ω * Ω / Real.sqrt 6) ^ 2 = 1 := by
  rw [normFactor_def]
  set D := (ω₂ ^ 2 - Ω ^ 2) ^ 2 * (ω₁ ^ 2 + Ω ^ 2) +
    (γ ^ 2 * Ω ^ 2 / 12) * (ω₂ ^ 2 + Ω ^ 2)
  have hD_pos : 0 < D := normFactor_denom_pos ω₁ ω₂ γ Ω hω₂ hγ hΩ
  have hsqrtD : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hD_pos
  have hΩ_ne : Ω ≠ 0 := ne_of_gt hΩ
  have hs6 : Real.sqrt 6 ≠ 0 := by positivity
  field_simp [hΩ_ne, hsqrtD, hs6]
  rw [Real.sq_sqrt hD_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  dsimp [D]
  linear_combination 6 * (ω₂ ^ 2 - Ω ^ 2) * hsec

private theorem normFactor_sq_identity_odd (ω₁ ω₂ γ Ω : ℝ)
    (hω₂ : 0 < ω₂) (hγ : γ ≠ 0) (hΩ : 0 < Ω)
    (hsec : (Ω ^ 2 - ω₁ ^ 2) * (Ω ^ 2 - ω₂ ^ 2) = (γ ^ 2 / 12) * Ω ^ 2) :
    (Real.sqrt 2 * normFactor ω₁ ω₂ γ Ω * (ω₂ ^ 2 - Ω ^ 2)) ^ 2 +
      (-(ω₂ * γ * normFactor ω₁ ω₂ γ Ω / Real.sqrt 6)) ^ 2 = 1 := by
  rw [normFactor_def]
  set D := (ω₂ ^ 2 - Ω ^ 2) ^ 2 * (ω₁ ^ 2 + Ω ^ 2) +
    (γ ^ 2 * Ω ^ 2 / 12) * (ω₂ ^ 2 + Ω ^ 2)
  have hD_pos : 0 < D := normFactor_denom_pos ω₁ ω₂ γ Ω hω₂ hγ hΩ
  have hsqrtD : Real.sqrt D ≠ 0 := Real.sqrt_ne_zero'.mpr hD_pos
  have hs6 : Real.sqrt 6 ≠ 0 := by positivity
  field_simp [hsqrtD, hs6]
  rw [Real.sq_sqrt hD_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  dsimp [D]
  linear_combination 6 * (Ω ^ 2 - ω₂ ^ 2) * hsec

private theorem secular_vieta_relations (ω₁ ω₂ γ Ωp Ωm : ℝ)
    (hΩp : 0 < Ωp) (hΩm : 0 < Ωm) (hne : Ωp ≠ Ωm)
    (hsecp : (Ωp ^ 2 - ω₁ ^ 2) * (Ωp ^ 2 - ω₂ ^ 2) = (γ ^ 2 / 12) * Ωp ^ 2)
    (hsecm : (Ωm ^ 2 - ω₁ ^ 2) * (Ωm ^ 2 - ω₂ ^ 2) = (γ ^ 2 / 12) * Ωm ^ 2) :
    Ωp ^ 2 + Ωm ^ 2 = ω₁ ^ 2 + ω₂ ^ 2 + γ ^ 2 / 12 ∧ Ωp ^ 2 * Ωm ^ 2 = ω₁ ^ 2 * ω₂ ^ 2 := by
  have hsq_ne : Ωp ^ 2 - Ωm ^ 2 ≠ 0 := by
    have hsum : 0 < Ωp + Ωm := add_pos hΩp hΩm
    have hdiff : Ωp - Ωm ≠ 0 := sub_ne_zero.mpr hne
    have hfac : Ωp ^ 2 - Ωm ^ 2 = (Ωp - Ωm) * (Ωp + Ωm) := by ring
    rw [hfac]
    exact mul_ne_zero hdiff (ne_of_gt hsum)
  have hdiff_eq :
      (Ωp ^ 2 - Ωm ^ 2) * (Ωp ^ 2 + Ωm ^ 2 - (ω₁ ^ 2 + ω₂ ^ 2 + γ ^ 2 / 12)) = 0 := by
    linear_combination hsecp - hsecm
  have hadd : Ωp ^ 2 + Ωm ^ 2 = ω₁ ^ 2 + ω₂ ^ 2 + γ ^ 2 / 12 := by
    have h0 := (mul_eq_zero.mp hdiff_eq).resolve_left hsq_ne
    linarith
  have hmul_eq : (Ωp ^ 2 - Ωm ^ 2) * (Ωp ^ 2 * Ωm ^ 2 - ω₁ ^ 2 * ω₂ ^ 2) = 0 := by
    linear_combination Ωm ^ 2 * hsecp - Ωp ^ 2 * hsecm
  have hmul : Ωp ^ 2 * Ωm ^ 2 = ω₁ ^ 2 * ω₂ ^ 2 := by
    have h0 := (mul_eq_zero.mp hmul_eq).resolve_left hsq_ne
    linarith
  exact ⟨hadd, hmul⟩

/-- Orthogonality $O^T O = I$ and $O O^T = I$ of `blockDiagOrthogonal` in $O(4)$. -/
theorem blockDiagOrthogonal_orthogonal (ω₁ ω₂ γ Ωp Ωm ap am : ℝ)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hγ : γ ≠ 0)
    (hΩp : 0 < Ωp) (hΩm : 0 < Ωm) (hne : Ωp ≠ Ωm)
    (hsecp : (Ωp ^ 2 - ω₁ ^ 2) * (Ωp ^ 2 - ω₂ ^ 2) = (γ ^ 2 / 12) * Ωp ^ 2)
    (hsecm : (Ωm ^ 2 - ω₁ ^ 2) * (Ωm ^ 2 - ω₂ ^ 2) = (γ ^ 2 / 12) * Ωm ^ 2)
    (hap : ap = normFactor ω₁ ω₂ γ Ωp) (ham : am = normFactor ω₁ ω₂ γ Ωm) :
    let O := blockDiagOrthogonal ω₁ ω₂ γ Ωp Ωm ap am
    (Oᵀ * O = 1 ∧ O * Oᵀ = 1) := by
  dsimp only
  set O := blockDiagOrthogonal ω₁ ω₂ γ Ωp Ωm ap am
  have hΩp_ne : Ωp ≠ 0 := ne_of_gt hΩp
  have hΩm_ne : Ωm ≠ 0 := ne_of_gt hΩm
  have hs6 : Real.sqrt 6 ≠ 0 := by positivity
  obtain ⟨hv_add, hv_mul⟩ := secular_vieta_relations ω₁ ω₂ γ Ωp Ωm hΩp hΩm hne hsecp hsecm
  have hv_prod : Ωp * Ωm = ω₁ * ω₂ := by
    have h1 : (Ωp * Ωm) ^ 2 = (ω₁ * ω₂) ^ 2 := by linear_combination hv_mul
    have hnonneg1 : 0 ≤ Ωp * Ωm := mul_nonneg hΩp.le hΩm.le
    have hnonneg2 : 0 ≤ ω₁ * ω₂ := mul_nonneg hω₁.le hω₂.le
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp h1]
  have h00 : (Oᵀ * O) 0 0 = 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, O,
      blockDiagOrthogonal_apply, Fin.isValue]
    rw [hap]
    simpa [sq] using normFactor_sq_identity_even ω₁ ω₂ γ Ωp hω₂ hγ hΩp hsecp
  have h11 : (Oᵀ * O) 1 1 = 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, O,
      blockDiagOrthogonal_apply, Fin.isValue]
    rw [hap]
    simpa [sq] using normFactor_sq_identity_odd ω₁ ω₂ γ Ωp hω₂ hγ hΩp hsecp
  have h22 : (Oᵀ * O) 2 2 = 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, O,
      blockDiagOrthogonal_apply, Fin.isValue]
    rw [ham]
    simpa [sq] using normFactor_sq_identity_even ω₁ ω₂ γ Ωm hω₂ hγ hΩm hsecm
  have h33 : (Oᵀ * O) 3 3 = 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, O,
      blockDiagOrthogonal_apply, Fin.isValue]
    rw [ham]
    simpa [sq] using normFactor_sq_identity_odd ω₁ ω₂ γ Ωm hω₂ hγ hΩm hsecm
  have h02 : (Oᵀ * O) 0 2 = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, O,
      blockDiagOrthogonal_apply, Fin.isValue]
    field_simp [hΩp_ne, hΩm_ne, hs6]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    linear_combination
      ap * am * (12 * ω₁ ^ 2 * hv_mul - 12 * ω₁ ^ 2 * ω₂ ^ 2 * hv_add +
        γ ^ 2 * (Ωp * Ωm + ω₁ * ω₂) * hv_prod)
  have h13 : (Oᵀ * O) 1 3 = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, O,
      blockDiagOrthogonal_apply, Fin.isValue]
    field_simp [hs6]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    linear_combination 12 * ap * am * (hv_mul - ω₂ ^ 2 * hv_add)
  have horthL : Oᵀ * O = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
    · exact h00
    · simp [Matrix.mul_apply, Fin.sum_univ_four, O, blockDiagOrthogonal_apply]
    · exact h02
    · simp [Matrix.mul_apply, Fin.sum_univ_four, O, blockDiagOrthogonal_apply]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, O, blockDiagOrthogonal_apply]
    · exact h11
    · simp [Matrix.mul_apply, Fin.sum_univ_four, O, blockDiagOrthogonal_apply]
    · exact h13
    · have h20 : (Oᵀ * O) 2 0 = (Oᵀ * O) 0 2 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Fin.isValue]
        ring
      rw [h20, h02, Matrix.one_apply_ne (by decide)]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, O, blockDiagOrthogonal_apply]
    · exact h22
    · simp [Matrix.mul_apply, Fin.sum_univ_four, O, blockDiagOrthogonal_apply]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, O, blockDiagOrthogonal_apply]
    · have h31 : (Oᵀ * O) 3 1 = (Oᵀ * O) 1 3 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Fin.isValue]
        ring
      rw [h31, h13, Matrix.one_apply_ne (by decide)]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, O, blockDiagOrthogonal_apply]
    · exact h33
  exact ⟨horthL, mul_eq_one_comm.mp horthL⟩

/-- Block-diagonalization identity $O^T M O = M_B$ conjugating `phaseSpaceCommMatrix` to
`blockDiagCommMatrix`. -/
theorem blockDiagOrthogonal_conj (ω₁ ω₂ γ Ωp Ωm ap am : ℝ)
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hγ : γ ≠ 0)
    (hΩp : 0 < Ωp) (hΩm : 0 < Ωm) (hne : Ωp ≠ Ωm)
    (hsecp : (Ωp ^ 2 - ω₁ ^ 2) * (Ωp ^ 2 - ω₂ ^ 2) = (γ ^ 2 / 12) * Ωp ^ 2)
    (hsecm : (Ωm ^ 2 - ω₁ ^ 2) * (Ωm ^ 2 - ω₂ ^ 2) = (γ ^ 2 / 12) * Ωm ^ 2)
    (hap : ap = normFactor ω₁ ω₂ γ Ωp) (ham : am = normFactor ω₁ ω₂ γ Ωm) :
    let O := blockDiagOrthogonal ω₁ ω₂ γ Ωp Ωm ap am
    (Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O = blockDiagCommMatrix Ωp Ωm) := by
  dsimp only
  set O := blockDiagOrthogonal ω₁ ω₂ γ Ωp Ωm ap am
  set M := phaseSpaceCommMatrix ω₁ ω₂ γ
  have horth := (blockDiagOrthogonal_orthogonal ω₁ ω₂ γ Ωp Ωm ap am hω₁ hω₂ hγ hΩp hΩm hne
    hsecp hsecm hap ham).1
  have hΩp_ne : Ωp ≠ 0 := ne_of_gt hΩp
  have hΩm_ne : Ωm ≠ 0 := ne_of_gt hΩm
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hM0 : ∀ i, (M * O) i 0 = -Ωp * O i 1 := by
    intro i
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, M, O]
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, M, O, phaseSpaceCommMatrix_apply,
        blockDiagOrthogonal_apply, Fin.isValue]
      rw [hsq6]
      field_simp [hΩp_ne, hs2, hs3]
      linear_combination
        -12 * ap * hsecp +
          2 * ap * Real.sqrt 3 ^ 2 * (Ωp ^ 2 - ω₁ ^ 2) * (ω₂ ^ 2 - Ωp ^ 2) * hsq2 +
          4 * ap * (Ωp ^ 2 - ω₁ ^ 2) * (ω₂ ^ 2 - Ωp ^ 2) * hsq3
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, M, O, phaseSpaceCommMatrix_apply,
        blockDiagOrthogonal_apply, Fin.isValue]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_four, M, O]
  have hM1 : ∀ i, (M * O) i 1 = Ωp * O i 0 := by
    intro i
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue]
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, M, O, phaseSpaceCommMatrix_apply,
        blockDiagOrthogonal_apply, Fin.isValue]
      field_simp [hΩp_ne]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_four, M, O]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, M, O]
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, M, O, phaseSpaceCommMatrix_apply,
        blockDiagOrthogonal_apply, Fin.isValue]
      rw [hsq6]
      field_simp [hΩp_ne, hs2, hs3]
      linear_combination -(γ * ap * (ω₂ ^ 2 - Ωp ^ 2)) * hsq2
  have hM2 : ∀ i, (M * O) i 2 = -Ωm * O i 3 := by
    intro i
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, M, O]
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, M, O, phaseSpaceCommMatrix_apply,
        blockDiagOrthogonal_apply, Fin.isValue]
      rw [hsq6]
      field_simp [hΩm_ne, hs2, hs3]
      linear_combination
        -12 * am * hsecm +
          2 * am * Real.sqrt 3 ^ 2 * (Ωm ^ 2 - ω₁ ^ 2) * (ω₂ ^ 2 - Ωm ^ 2) * hsq2 +
          4 * am * (Ωm ^ 2 - ω₁ ^ 2) * (ω₂ ^ 2 - Ωm ^ 2) * hsq3
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, M, O, phaseSpaceCommMatrix_apply,
        blockDiagOrthogonal_apply, Fin.isValue]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_four, M, O]
  have hM3 : ∀ i, (M * O) i 3 = Ωm * O i 2 := by
    intro i
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue]
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, M, O, phaseSpaceCommMatrix_apply,
        blockDiagOrthogonal_apply, Fin.isValue]
      field_simp [hΩm_ne]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_four, M, O]
    · simp [Matrix.mul_apply, Fin.sum_univ_four, M, O]
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, M, O, phaseSpaceCommMatrix_apply,
        blockDiagOrthogonal_apply, Fin.isValue]
      rw [hsq6]
      field_simp [hΩm_ne, hs2, hs3]
      linear_combination -(γ * am * (ω₂ ^ 2 - Ωm ^ 2)) * hsq2
  have hMO : M * O = O * blockDiagCommMatrix Ωp Ωm := by
    ext i j
    fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, blockDiagCommMatrix_apply, Fin.isValue,
        hM0 i]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, blockDiagCommMatrix_apply, Fin.isValue,
        hM1 i]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, blockDiagCommMatrix_apply, Fin.isValue,
        hM2 i]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_four, blockDiagCommMatrix_apply, Fin.isValue,
        hM3 i]
      ring
  calc
    Oᵀ * M * O = Oᵀ * (M * O) := Matrix.mul_assoc Oᵀ M O
    _ = Oᵀ * (O * blockDiagCommMatrix Ωp Ωm) := by rw [hMO]
    _ = (Oᵀ * O) * blockDiagCommMatrix Ωp Ωm := (Matrix.mul_assoc Oᵀ O _).symm
    _ = blockDiagCommMatrix Ωp Ωm := by rw [horth, Matrix.one_mul]

/-- Existence of the explicit $O(4)$ orthogonal block-diagonalizer in the unbroken
$\mathcal{PT}$-symmetric phase ($\omega^2 > \frac{4}{9}\gamma^2$, $\gamma \ne 0$) for
$\omega_1 = \sqrt{3\omega^2}$, $\omega_2 = \sqrt{3\omega^2 - \frac{4}{3}\gamma^2}$, and
$\Omega_\pm = \sqrt{\Omega_\pm^2}$. -/
theorem harmonicLimit_blockDiag_exists (ω γ : ℝ) (h : (4 / 9) * γ ^ 2 < ω ^ 2) (hγ : γ ≠ 0) :
    let ω₁ := Real.sqrt (omega1Sq ω)
    let ω₂ := Real.sqrt (omega2Sq ω γ)
    let Ωp := eigenFreqPlus ω γ
    let Ωm := eigenFreqMinus ω γ
    let O := blockDiagOrthogonal ω₁ ω₂ γ Ωp Ωm
      (normFactor ω₁ ω₂ γ Ωp) (normFactor ω₁ ω₂ γ Ωm)
    ((Oᵀ * O = 1 ∧ O * Oᵀ = 1) ∧
      Oᵀ * phaseSpaceCommMatrix ω₁ ω₂ γ * O = blockDiagCommMatrix Ωp Ωm) := by
  dsimp only
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hω2 : 0 < ω ^ 2 := by linarith
  have h1_pos : 0 < omega1Sq ω := by rw [omega1Sq_def]; linarith
  have h2_pos : 0 < omega2Sq ω γ := by rw [omega2Sq_def]; linarith
  have hω₁ : 0 < Real.sqrt (omega1Sq ω) := Real.sqrt_pos.mpr h1_pos
  have hω₂ : 0 < Real.sqrt (omega2Sq ω γ) := Real.sqrt_pos.mpr h2_pos
  have h1_sq : Real.sqrt (omega1Sq ω) ^ 2 = 3 * ω ^ 2 := by
    rw [Real.sq_sqrt h1_pos.le, omega1Sq_def]
  have h2_sq : Real.sqrt (omega2Sq ω γ) ^ 2 = 3 * ω ^ 2 - (4 / 3) * γ ^ 2 := by
    rw [Real.sq_sqrt h2_pos.le, omega2Sq_def]
  obtain ⟨hΩm, hΩp⟩ := unbroken_phase_eigenFreq_pos ω γ h
  have hΩp_sq : eigenFreqPlus ω γ ^ 2 = eigenFreqPlusSq ω γ := by
    rw [eigenFreqPlus_def]
    exact Real.sq_sqrt (Real.sqrt_pos.mp (by simpa [eigenFreqPlus_def] using hΩp)).le
  have hΩm_sq : eigenFreqMinus ω γ ^ 2 = eigenFreqMinusSq ω γ := by
    rw [eigenFreqMinus_def]
    exact Real.sq_sqrt (Real.sqrt_pos.mp (by simpa [eigenFreqMinus_def] using hΩm)).le
  have hne : eigenFreqPlus ω γ ≠ eigenFreqMinus ω γ := by
    intro heq
    have hsq_eq : eigenFreqPlusSq ω γ = eigenFreqMinusSq ω γ := by
      rw [← hΩp_sq, ← hΩm_sq, heq]
    rw [eigenFreqPlusSq_def, eigenFreqMinusSq_def] at hsq_eq
    have habs : 0 < |γ| := abs_pos.mpr hγ
    have hrad : 0 < Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hdiff : 0 < (5 * |γ| / 24) * Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) := by positivity
    linarith
  obtain ⟨_, hsecp_raw, hsecm_raw⟩ :=
    eigenFreq_secular_eq ω γ (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) 0 h1_sq h2_sq
  have hsecp : (eigenFreqPlus ω γ ^ 2 - Real.sqrt (omega1Sq ω) ^ 2) *
      (eigenFreqPlus ω γ ^ 2 - Real.sqrt (omega2Sq ω γ) ^ 2) =
      (γ ^ 2 / 12) * eigenFreqPlus ω γ ^ 2 := by
    rw [hΩp_sq]; exact hsecp_raw
  have hsecm : (eigenFreqMinus ω γ ^ 2 - Real.sqrt (omega1Sq ω) ^ 2) *
      (eigenFreqMinus ω γ ^ 2 - Real.sqrt (omega2Sq ω γ) ^ 2) =
      (γ ^ 2 / 12) * eigenFreqMinus ω γ ^ 2 := by
    rw [hΩm_sq]; exact hsecm_raw
  exact ⟨blockDiagOrthogonal_orthogonal _ _ γ _ _ _ _ hω₁ hω₂ hγ hΩp hΩm hne hsecp hsecm rfl rfl,
    blockDiagOrthogonal_conj _ _ γ _ _ _ _ hω₁ hω₂ hγ hΩp hΩm hne hsecp hsecm rfl rfl⟩

/-- Literal lower squared frequency formula printed in `toda.tex:540` with $5\gamma/24$
instead of $5|\gamma|/24$. -/
def paperLiteralEigenFreqMinusSq (ω γ : ℝ) : ℝ :=
  3 * (ω ^ 2 - (5 * γ / 24) * Real.sqrt (γ ^ 2 + (16 / 25) * ω ^ 2) - (5 / 24) * γ ^ 2)

/-- Concrete counterexample showing that without $|\gamma|$ in Eq. (24) of `toda.tex:540`,
the lower squared frequency does not vanish on the negative-$\gamma$ critical line
$\omega = -\frac{2}{3}\gamma$ (`toda.tex:545`), evaluating to $\frac{51}{4} \ne 0$ at
$\omega = 2, \gamma = -3$ whereas `eigenFreqMinusSq 2 (-3) = 0`. -/
theorem eigenFreqMinus_neg_gamma_erratum_counterexample :
    eigenFreqMinusSq 2 (-3) = 0 ∧ paperLiteralEigenFreqMinusSq 2 (-3) = 51 / 4 := by
  refine ⟨?_, ?_⟩
  · have hcrit : (2 : ℝ) ^ 2 = (4 / 9) * (-3 : ℝ) ^ 2 := by norm_num
    have hzero := (critical_phase_eigenFreq_zero 2 (-3) hcrit).1
    rw [eigenFreqMinus_def] at hzero
    have hnonneg : 0 ≤ eigenFreqMinusSq 2 (-3) := by
      rw [eigenFreqMinusSq_def]
      have hsq : Real.sqrt ((-3 : ℝ) ^ 2 + (16 / 25) * (2 : ℝ) ^ 2) = 17 / 5 := by
        rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
      rw [hsq]
      norm_num
    nlinarith [Real.sq_sqrt hnonneg]
  · rw [paperLiteralEigenFreqMinusSq]
    have hsq : Real.sqrt ((-3 : ℝ) ^ 2 + (16 / 25) * (2 : ℝ) ^ 2) = 17 / 5 := by
      rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [hsq]
    norm_num

/-- Unconditional existence of an $O(4)$ orthogonal matrix block-diagonalizing the phase-space
commutation matrix `phaseSpaceCommMatrix` throughout the entire unbroken $\mathcal{PT}$-symmetric
phase $\omega^2 > \frac{4}{9}\gamma^2$ (including the Hermitian limit $\gamma = 0$). -/
theorem exists_orthogonal_blockDiag (ω γ : ℝ) (h : (4 / 9) * γ ^ 2 < ω ^ 2) :
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ,
      (Oᵀ * O = 1 ∧ O * Oᵀ = 1) ∧
      Oᵀ * phaseSpaceCommMatrix (Real.sqrt (omega1Sq ω)) (Real.sqrt (omega2Sq ω γ)) γ * O =
        blockDiagCommMatrix (eigenFreqPlus ω γ) (eigenFreqMinus ω γ) := by
  by_cases hγ : γ = 0
  · subst hγ
    refine ⟨1, ⟨by simp, by simp⟩, ?_⟩
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    have h1 : Real.sqrt (omega1Sq ω) = Real.sqrt (3 * ω ^ 2) := by simp [omega1Sq_def]
    have h2 : Real.sqrt (omega2Sq ω 0) = Real.sqrt (3 * ω ^ 2) := by simp [omega2Sq_def]
    have hp : eigenFreqPlus ω 0 = Real.sqrt (3 * ω ^ 2) := by
      simp [eigenFreqPlus_def, eigenFreqPlusSq_def]
    have hm : eigenFreqMinus ω 0 = Real.sqrt (3 * ω ^ 2) := by
      simp [eigenFreqMinus_def, eigenFreqMinusSq_def]
    rw [h1, h2, hp, hm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseSpaceCommMatrix, blockDiagCommMatrix]
  · exact ⟨_, harmonicLimit_blockDiag_exists ω γ h hγ⟩

/-- Full operator convergence as $b \to 0$ with $a = \omega^2/b$ and $k = 0$: subtracting the
divergent constant $3a/b$ from `effectiveMagneticHam` yields the harmonic-limit magnetic
Hamiltonian in Jacobi coordinates $(Q_1, Q_2)$. -/
theorem tendsto_effectiveMagneticHam_sub_const (ω γ : ℝ) (φ : ℝ × ℝ → ℂ) (Q₁ Q₂ : ℝ) :
    Tendsto
      (fun b ↦ effectiveMagneticHam (ω ^ 2 / b) b γ 0 φ (Q₁, Q₂) -
        ((3 * (ω ^ 2 / b) / b : ℝ) : ℂ) * φ (Q₁, Q₂))
      (𝓝[≠] 0)
      (𝓝 (symGaugeMom1 γ (symGaugeMom1 γ φ) (Q₁, Q₂) / 2 +
        symGaugeMom2 γ (symGaugeMom2 γ φ) (Q₁, Q₂) / 2 +
        ((harmonicLimitPotential ω γ Q₁ Q₂ : ℝ) : ℂ) * φ (Q₁, Q₂))) := by
  have hpot : Tendsto
      (fun b ↦ -(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 + shiftedTodaPotential2D ω b Q₁ Q₂)
      (𝓝[≠] 0) (𝓝 (harmonicLimitPotential ω γ Q₁ Q₂)) := by
    rw [← harmonicLimitPotential_eq]
    exact (tendsto_shiftedTodaPotential2D ω Q₁ Q₂).const_add _
  refine (((Complex.continuous_ofReal.continuousAt.tendsto.comp hpot).mul_const
    (φ (Q₁, Q₂))).const_add (symGaugeMom1 γ (symGaugeMom1 γ φ) (Q₁, Q₂) / 2 +
      symGaugeMom2 γ (symGaugeMom2 γ φ) (Q₁, Q₂) / 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  dsimp only [Function.comp_apply]
  rw [effectiveMagneticHam_def, effectivePotential2D_def, shiftedTodaPotential2D_def]
  have hreal : -(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 +
      (ω ^ 2 / b ^ 2) * (Real.exp (-b * Real.sqrt 2 * Q₁) +
        Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
        Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂)) - 3) =
      (-(γ ^ 2 / 6) * (Q₁ + Real.sqrt 3 * Q₂) ^ 2 +
        (γ * 0 / (3 * Real.sqrt 2)) * (Q₁ + Real.sqrt 3 * Q₂) - 0 ^ 2 / 12 +
        (ω ^ 2 / b / b) * (Real.exp (-b * Real.sqrt 2 * Q₁) +
          Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
          Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂)))) -
      3 * (ω ^ 2 / b) / b := by field_simp [hb]; ring
  rw [hreal, Complex.ofReal_sub]; ring

/-- Characteristic polynomial of $i M$:
$\det(\lambda I - iM) =
  (\lambda^2 - \omega_1^2)(\lambda^2 - \omega_2^2) - \frac{\gamma^2}{12}\lambda^2$. -/
theorem complexCommMatrix_charpoly (ω₁ ω₂ γ : ℝ) (lam : ℂ) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        Complex.I • (phaseSpaceCommMatrix ω₁ ω₂ γ).map Complex.ofReal).det =
      (lam ^ 2 - (ω₁ : ℂ) ^ 2) * (lam ^ 2 - (ω₂ : ℂ) ^ 2) - ((γ : ℂ) ^ 2 / 12) * lam ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, phaseSpaceCommMatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, smul_eq_mul]
  norm_num [Fin.succAbove]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)
  field_simp [hs3]; simp only [hI, hsq3]; ring

/-- Eigenvalue factorization of $\det(\lambda I - iM)$ when $\omega_1^2 = 3\omega^2$ and
$\omega_2^2 = 3\omega^2 - \frac{4}{3}\gamma^2$, showing the roots are $\pm\Omega_+$ and
$\pm\Omega_-$. -/
theorem complexCommMatrix_charpoly_eq_eigenFreq (ω γ ω₁ ω₂ : ℝ)
    (h1 : ω₁ ^ 2 = 3 * ω ^ 2) (h2 : ω₂ ^ 2 = 3 * ω ^ 2 - (4 / 3) * γ ^ 2) (lam : ℂ) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        Complex.I • (phaseSpaceCommMatrix ω₁ ω₂ γ).map Complex.ofReal).det =
      (lam ^ 2 - (eigenFreqPlusSq ω γ : ℂ)) * (lam ^ 2 - (eigenFreqMinusSq ω γ : ℂ)) := by
  rw [complexCommMatrix_charpoly]
  have h1c : (ω₁ : ℂ) ^ 2 = 3 * (ω : ℂ) ^ 2 := by exact_mod_cast h1
  have h2c : 3 * (ω₂ : ℂ) ^ 2 = 9 * (ω : ℂ) ^ 2 - 4 * (γ : ℂ) ^ 2 := by
    exact_mod_cast (show 3 * ω₂ ^ 2 = 9 * ω ^ 2 - 4 * γ ^ 2 by linarith)
  have hadd : 4 * ((eigenFreqPlusSq ω γ : ℂ) + (eigenFreqMinusSq ω γ : ℂ)) =
      24 * (ω : ℂ) ^ 2 - 5 * (γ : ℂ) ^ 2 := by
    exact_mod_cast (show 4 * (eigenFreqPlusSq ω γ + eigenFreqMinusSq ω γ) =
      24 * ω ^ 2 - 5 * γ ^ 2 by linarith [eigenFreqSq_add ω γ])
  have hmul : (eigenFreqPlusSq ω γ : ℂ) * (eigenFreqMinusSq ω γ : ℂ) =
      (ω : ℂ) ^ 2 * (9 * (ω : ℂ) ^ 2 - 4 * (γ : ℂ) ^ 2) := by
    exact_mod_cast eigenFreqSq_mul ω γ
  linear_combination
    (-lam ^ 2 + (ω₂ : ℂ) ^ 2) * h1c + (-lam ^ 2 / 3 + (ω : ℂ) ^ 2) * h2c +
      (lam ^ 2 / 4) * hadd - hmul

/-- Simultaneous unitary diagonalization: if $S^\dagger A S = D$ and $T^\dagger B T = D$ for
unitary $S, T \in U(4)$, then $O = S T^\dagger$ satisfies $O^\dagger A O = B$. -/
theorem unitary_diag_conjugation_implies_blockDiag (S T : Matrix.unitaryGroup (Fin 4) ℂ)
    (A B D : Matrix (Fin 4) (Fin 4) ℂ) (hS : star S.1 * A * S.1 = D) (hT : star T.1 * B * T.1 = D) :
    star (S.1 * star T.1) * A * (S.1 * star T.1) = B := by
  calc star (S.1 * star T.1) * A * (S.1 * star T.1)
      = T.1 * (star S.1 * A * S.1) * star T.1 := by
        simp only [star_mul, star_star, Matrix.mul_assoc]
    _ = T.1 * (star T.1 * B * T.1) * star T.1 := by rw [hS, ← hT]
    _ = (T.1 * star T.1) * B * (T.1 * star T.1) := by simp only [Matrix.mul_assoc]
    _ = B := by simp only [T.2.2, Matrix.one_mul, Matrix.mul_one]

end Papers.arxiv_2310_20217
