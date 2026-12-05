module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stepien, Krzysztof Pomorski,
   "Bogomolny approach in description of superconducting structures", arXiv:2308.09172 (v1),
   https://arxiv.org/abs/2308.09172v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09172.VariationalCSNC

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Curved-Space Gauged Ginzburg–Landau Lagrangian and Jet Partial Derivatives

Formalization of Sections 4 and 5 of Łukasz T. Stępień and Krzysztof Pomorski,
*Bogomolny approach in description of superconducting structures* (`arXiv:2308.09172v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Covariant Derivatives & Curved-Space Ginzburg–Landau Lagrangian**:
   `glCovDerivPhi`, `glCovDerivZ`, `glCovDerivBarPhi`, `glCovDerivBarZ`, and
   `curvedGLLagrangian` with position-dependent metric coefficients `a₁, a₂, a₃, a₄` and
   field-dependent non-Hermitian coefficients `a₅, a₆, a₇, a₈`.
2. **Topological & Divergent Invariants**:
   $U(1)$ gauge-invariant topological density `gaugeTopInvariant1`, 2D divergent invariant
   `divergentInvariantGL`, and the gauged Lagrangian `gaugedCurvedGLLagrangian`.
3. **All 10 Active Jet Partial Derivatives** (`\label{gorneI_1}`–`\label{dolneI_A2}`):
   exact derivatives of `gaugedCurvedGLLagrangian` with respect to `(ω, ω*, A_φ, A_z)` and
   `(ω_{,φ}, ω_{,z}, ω*_{,φ}, ω*_{,z}, A_{φ,z}, A_{z,φ})`, plus independence from
   `A_{φ,φ}` and `A_{z,z}`.
4. **Constant-Coefficient Invariant Reductions**: algebraic reduction of `gaugeTopInvariant1`
   and `gaugeTopInvariant1Swapped` when `R₁` is constant (`gaugeTopInvariant1_eq_of_const`),
   and Euler–Lagrange vanishing of `divergentInvariantGL` for constant `R₂, R₃` partials
   (`multiEulerLagrange2D_divergentInvariantGL_const_eq_zero`; general $C^2$ invariance is
   formalized in `CurvedGLNullInvariance.lean`).
-/

public section

open Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2308_09172

/-! ### 1. Covariant Derivatives and Curved-Space Ginzburg–Landau Lagrangian -/

section CurvedGLLagrangian

/-- Covariant derivative `-i h ω_{,φ} - (e A_φ ω) / c` in jet coordinates. -/
noncomputable def glCovDerivPhi (h e c omega omegaPhi APhi : ℂ) : ℂ :=
  -Complex.I * h * omegaPhi - e * APhi * omega / c

/-- Covariant derivative `-i h ω_{,z} - (e A_z ω) / c` in jet coordinates. -/
noncomputable def glCovDerivZ (h e c omega omegaZ AZ : ℂ) : ℂ :=
  -Complex.I * h * omegaZ - e * AZ * omega / c

/-- Conjugate covariant derivative `i h ω*_{,φ} - (e A_φ ω*) / c` in jet coordinates. -/
noncomputable def glCovDerivBarPhi (h e c omegaBar omegaBarPhi APhi : ℂ) : ℂ :=
  Complex.I * h * omegaBarPhi - e * APhi * omegaBar / c

/-- Conjugate covariant derivative `i h ω*_{,z} - (e A_z ω*) / c` in jet coordinates. -/
noncomputable def glCovDerivBarZ (h e c omegaBar omegaBarZ AZ : ℂ) : ℂ :=
  Complex.I * h * omegaBarZ - e * AZ * omegaBar / c

/-- Definitional unfolding of `glCovDerivPhi`. -/
theorem glCovDerivPhi_def (h e c omega omegaPhi APhi : ℂ) :
    glCovDerivPhi h e c omega omegaPhi APhi = -Complex.I * h * omegaPhi - e * APhi * omega / c := by
  unfold glCovDerivPhi; rfl

/-- Definitional unfolding of `glCovDerivZ`. -/
theorem glCovDerivZ_def (h e c omega omegaZ AZ : ℂ) :
    glCovDerivZ h e c omega omegaZ AZ = -Complex.I * h * omegaZ - e * AZ * omega / c := by
  unfold glCovDerivZ; rfl

/-- Definitional unfolding of `glCovDerivBarPhi`. -/
theorem glCovDerivBarPhi_def (h e c omegaBar omegaBarPhi APhi : ℂ) :
    glCovDerivBarPhi h e c omegaBar omegaBarPhi APhi =
      Complex.I * h * omegaBarPhi - e * APhi * omegaBar / c := by
  unfold glCovDerivBarPhi; rfl

/-- Definitional unfolding of `glCovDerivBarZ`. -/
theorem glCovDerivBarZ_def (h e c omegaBar omegaBarZ AZ : ℂ) :
    glCovDerivBarZ h e c omegaBar omegaBarZ AZ =
      Complex.I * h * omegaBarZ - e * AZ * omegaBar / c := by
  unfold glCovDerivBarZ; rfl

/-- Evaluation of `glCovDerivPhi`. -/
@[simp] theorem glCovDerivPhi_apply (h e c omega omegaPhi APhi : ℂ) :
    glCovDerivPhi h e c omega omegaPhi APhi = -Complex.I * h * omegaPhi - e * APhi * omega / c :=
  glCovDerivPhi_def h e c omega omegaPhi APhi

/-- Evaluation of `glCovDerivZ`. -/
@[simp] theorem glCovDerivZ_apply (h e c omega omegaZ AZ : ℂ) :
    glCovDerivZ h e c omega omegaZ AZ = -Complex.I * h * omegaZ - e * AZ * omega / c :=
  glCovDerivZ_def h e c omega omegaZ AZ

/-- Evaluation of `glCovDerivBarPhi`. -/
@[simp] theorem glCovDerivBarPhi_apply (h e c omegaBar omegaBarPhi APhi : ℂ) :
    glCovDerivBarPhi h e c omegaBar omegaBarPhi APhi =
      Complex.I * h * omegaBarPhi - e * APhi * omegaBar / c :=
  glCovDerivBarPhi_def h e c omegaBar omegaBarPhi APhi

/-- Evaluation of `glCovDerivBarZ`. -/
@[simp] theorem glCovDerivBarZ_apply (h e c omegaBar omegaBarZ AZ : ℂ) :
    glCovDerivBarZ h e c omegaBar omegaBarZ AZ =
      Complex.I * h * omegaBarZ - e * AZ * omegaBar / c :=
  glCovDerivBarZ_def h e c omegaBar omegaBarZ AZ

/-- Curved-space gauged Ginzburg–Landau Lagrangian density `\mathcal{L}`,
parameterized in 4-field jet coordinates `(q, u, uPhi, uZ)` indexing
`(0 ↦ ω, 1 ↦ ω*, 2 ↦ A_φ, 3 ↦ A_z)`. -/
noncomputable def curvedGLLagrangian (h e c m c1 : ℂ)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) : ℂ :=
  a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
      glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
    a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
      glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
    a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
      glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
    a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
      glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
    a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
    a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
    a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
    a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
    V (u 0) (u 1) +
    c1 * (uZ 2 - uPhi 3) ^ 2

/-- Definitional unfolding of `curvedGLLagrangian`. -/
theorem curvedGLLagrangian_def (h e c m c1 : ℂ)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) :
    curvedGLLagrangian h e c m c1 a1 a2 a3 a4 a5 a6 a7 a8 V q u uPhi uZ =
      a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
          glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
        a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
          glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
        a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
          glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
        a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
          glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
        a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
        a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
        a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
        a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
        V (u 0) (u 1) +
        c1 * (uZ 2 - uPhi 3) ^ 2 := by
  unfold curvedGLLagrangian; rfl

/-- $U(1)$ gauge-invariant topological invariant density `I₁`:
`λ R₁'(ω ω*) [i(ω_{,φ} ω*_{,z} - ω_{,z} ω*_{,φ}) - A_φ(ω_{,z} ω* + ω ω*_{,z}) +
A_z(ω_{,φ} ω* + ω ω*_{,φ})] + R₁(ω ω*) (A_{φ,z} - A_{z,φ})`. -/
def gaugeTopInvariant1 (lam : ℂ) (R1 R1' : ℂ → ℂ) (u uPhi uZ : Fin 4 → ℂ) : ℂ :=
  lam * R1' (u 0 * u 1) *
      (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
        u 2 * (uZ 0 * u 1 + u 0 * uZ 1) +
        u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
    R1 (u 0 * u 1) * (uZ 2 - uPhi 3)

/-- Alternative sign ordering of the gauge-potential terms in `I₁` as printed in
`\label{lagrGLprzecech}` and Section 6 (`- A_z(...) + A_φ(...)`). -/
def gaugeTopInvariant1Swapped (lam : ℂ) (R1 R1' : ℂ → ℂ) (u uPhi uZ : Fin 4 → ℂ) : ℂ :=
  lam * R1' (u 0 * u 1) *
      (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
        u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1) +
        u 2 * (uZ 0 * u 1 + u 0 * uZ 1)) +
    R1 (u 0 * u 1) * (uZ 2 - uPhi 3)

/-- Definitional unfolding of `gaugeTopInvariant1`. -/
theorem gaugeTopInvariant1_def (lam : ℂ) (R1 R1' : ℂ → ℂ) (u uPhi uZ : Fin 4 → ℂ) :
    gaugeTopInvariant1 lam R1 R1' u uPhi uZ =
      lam * R1' (u 0 * u 1) *
          (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
            u 2 * (uZ 0 * u 1 + u 0 * uZ 1) +
            u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
        R1 (u 0 * u 1) * (uZ 2 - uPhi 3) := by
  unfold gaugeTopInvariant1; rfl

/-- Evaluation of `gaugeTopInvariant1`. -/
@[simp] theorem gaugeTopInvariant1_apply (lam : ℂ) (R1 R1' : ℂ → ℂ) (u uPhi uZ : Fin 4 → ℂ) :
    gaugeTopInvariant1 lam R1 R1' u uPhi uZ =
      lam * R1' (u 0 * u 1) *
          (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
            u 2 * (uZ 0 * u 1 + u 0 * uZ 1) +
            u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
        R1 (u 0 * u 1) * (uZ 2 - uPhi 3) :=
  gaugeTopInvariant1_def lam R1 R1' u uPhi uZ

/-- Definitional unfolding of `gaugeTopInvariant1Swapped`. -/
theorem gaugeTopInvariant1Swapped_def (lam : ℂ) (R1 R1' : ℂ → ℂ) (u uPhi uZ : Fin 4 → ℂ) :
    gaugeTopInvariant1Swapped lam R1 R1' u uPhi uZ =
      lam * R1' (u 0 * u 1) *
          (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
            u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1) +
            u 2 * (uZ 0 * u 1 + u 0 * uZ 1)) +
        R1 (u 0 * u 1) * (uZ 2 - uPhi 3) := by
  unfold gaugeTopInvariant1Swapped; rfl

/-- When `R₁ ≡ c_{R₁}` is constant (`R₁' ≡ 0`), `gaugeTopInvariant1` reduces to
`c_{R₁} (A_{φ,z} - A_{z,φ})`. -/
theorem gaugeTopInvariant1_eq_of_const (lam cR1 : ℂ) (u uPhi uZ : Fin 4 → ℂ) :
    gaugeTopInvariant1 lam (fun _ ↦ cR1) (fun _ ↦ 0) u uPhi uZ = cR1 * (uZ 2 - uPhi 3) := by
  simp

/-- When `R₁ ≡ c_{R₁}` is constant (`R₁' ≡ 0`), `gaugeTopInvariant1Swapped` also reduces to
`c_{R₁} (A_{φ,z} - A_{z,φ})`. -/
theorem gaugeTopInvariant1Swapped_eq_of_const (lam cR1 : ℂ) (u uPhi uZ : Fin 4 → ℂ) :
    gaugeTopInvariant1Swapped lam (fun _ ↦ cR1) (fun _ ↦ 0) u uPhi uZ =
      cR1 * (uZ 2 - uPhi 3) := by
  simp [gaugeTopInvariant1Swapped_def]

/-- Combined 2D divergent invariant `dR₂/dφ + dR₃/dz = R_{2,ω} ω_{,φ} + R_{2,ω*} ω*_{,φ} +
R_{3,ω} ω_{,z} + R_{3,ω*} ω*_{,z}` in jet coordinates. -/
def divergentInvariantGL (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (u uPhi uZ : Fin 4 → ℂ) : ℂ :=
  R2Omega (u 0) (u 1) * uPhi 0 + R2OmegaBar (u 0) (u 1) * uPhi 1 +
    R3Omega (u 0) (u 1) * uZ 0 + R3OmegaBar (u 0) (u 1) * uZ 1

/-- Definitional unfolding of `divergentInvariantGL`. -/
theorem divergentInvariantGL_def (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (u uPhi uZ : Fin 4 → ℂ) :
    divergentInvariantGL R2Omega R2OmegaBar R3Omega R3OmegaBar u uPhi uZ =
      R2Omega (u 0) (u 1) * uPhi 0 + R2OmegaBar (u 0) (u 1) * uPhi 1 +
        R3Omega (u 0) (u 1) * uZ 0 + R3OmegaBar (u 0) (u 1) * uZ 1 := by
  unfold divergentInvariantGL; rfl

/-- Evaluation of `divergentInvariantGL`. -/
@[simp] theorem divergentInvariantGL_apply (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (u uPhi uZ : Fin 4 → ℂ) :
    divergentInvariantGL R2Omega R2OmegaBar R3Omega R3OmegaBar u uPhi uZ =
      R2Omega (u 0) (u 1) * uPhi 0 + R2OmegaBar (u 0) (u 1) * uPhi 1 +
        R3Omega (u 0) (u 1) * uZ 0 + R3OmegaBar (u 0) (u 1) * uZ 1 :=
  divergentInvariantGL_def R2Omega R2OmegaBar R3Omega R3OmegaBar u uPhi uZ

/-- Gauged curved-space Ginzburg–Landau Lagrangian `\tilde{\mathcal{L}} = \mathcal{L} + I_1 +
\frac{dR_2}{d\phi} + \frac{dR_3}{dz}`. -/
noncomputable def gaugedCurvedGLLagrangian (h e c m c1 lam : ℂ)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) : ℂ :=
  curvedGLLagrangian h e c m c1 a1 a2 a3 a4 a5 a6 a7 a8 V q u uPhi uZ +
    gaugeTopInvariant1 lam R1 R1' u uPhi uZ +
    divergentInvariantGL R2Omega R2OmegaBar R3Omega R3OmegaBar u uPhi uZ

/-- Definitional unfolding of `gaugedCurvedGLLagrangian`. -/
theorem gaugedCurvedGLLagrangian_def (h e c m c1 lam : ℂ)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) :
    gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi uZ =
      curvedGLLagrangian h e c m c1 a1 a2 a3 a4 a5 a6 a7 a8 V q u uPhi uZ +
        gaugeTopInvariant1 lam R1 R1' u uPhi uZ +
        divergentInvariantGL R2Omega R2OmegaBar R3Omega R3OmegaBar u uPhi uZ := by
  unfold gaugedCurvedGLLagrangian; rfl

/-- Independence of `gaugedCurvedGLLagrangian` from `A_{φ,φ}` (`uPhi 2`). -/
theorem gaugedCurvedGLLagrangian_indep_uPhi2 (h e c m c1 lam : ℂ)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (w : ℂ) :
    gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u (Function.update uPhi 2 w) uZ =
      gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi uZ := by
  simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]

/-- Independence of `gaugedCurvedGLLagrangian` from `A_{z,z}` (`uZ 3`). -/
theorem gaugedCurvedGLLagrangian_indep_uZ3 (h e c m c1 lam : ℂ)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) (w : ℂ) :
    gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi (Function.update uZ 3 w) =
      gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi uZ := by
  simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]

end CurvedGLLagrangian

/-! ### 2. Exact Jet Partial Derivatives (`\label{gorneI_1}`–`\label{dolneI_A2}`) -/

section CurvedGLJetPartials

/-- Derivative `\partial \tilde{\mathcal{L}} / \partial \omega`. -/
theorem multiJetPartialU_gaugedCurvedGLLagrangian_zero
    {h e c m c1 lam : ℂ} (hc : c ≠ 0) (hm : m ≠ 0)
    {a1 a2 a3 a4 : ℝ × ℝ → ℂ} {a5 a6 a7 a8 V : ℂ → ℂ → ℂ}
    {a5Omega a6Omega a7Omega a8Omega VOmega : ℂ}
    {R1 R1' : ℂ → ℂ} {R1Deriv R1'' : ℂ}
    {R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ}
    {R2OmegaOmega R2OmegaBarOmega R3OmegaOmega R3OmegaBarOmega : ℂ}
    {q : ℝ × ℝ} {u uPhi uZ : Fin 4 → ℂ}
    (ha5 : HasDerivAt (fun w ↦ a5 w (u 1)) a5Omega (u 0))
    (ha6 : HasDerivAt (fun w ↦ a6 w (u 1)) a6Omega (u 0))
    (ha7 : HasDerivAt (fun w ↦ a7 w (u 1)) a7Omega (u 0))
    (ha8 : HasDerivAt (fun w ↦ a8 w (u 1)) a8Omega (u 0))
    (hV : HasDerivAt (fun w ↦ V w (u 1)) VOmega (u 0))
    (hR1 : HasDerivAt R1 R1Deriv (u 0 * u 1))
    (hR1' : HasDerivAt R1' R1'' (u 0 * u 1))
    (hR2O : HasDerivAt (fun w ↦ R2Omega w (u 1)) R2OmegaOmega (u 0))
    (hR2OB : HasDerivAt (fun w ↦ R2OmegaBar w (u 1)) R2OmegaBarOmega (u 0))
    (hR3O : HasDerivAt (fun w ↦ R3Omega w (u 1)) R3OmegaOmega (u 0))
    (hR3OB : HasDerivAt (fun w ↦ R3OmegaBar w (u 1)) R3OmegaBarOmega (u 0)) :
    multiJetPartialU
      (gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar) q u uPhi uZ 0 =
    -(a1 q * e * u 2 * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2)) / (2 * c * m) -
      a2 q * e * u 3 * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * c * m) -
      a3 q * e * u 2 * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * c * m) -
      a4 q * e * u 3 * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * c * m) +
      a5Omega * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) -
      a5 (u 0) (u 1) * e * u 2 / (2 * c * m) +
      a6Omega * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) -
      a6 (u 0) (u 1) * e * u 3 / (2 * c * m) +
      a7Omega * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
      a8Omega * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
      VOmega +
      lam * R1'' * u 1 *
        (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
          u 2 * (uZ 0 * u 1 + u 0 * uZ 1) +
          u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
      lam * R1' (u 0 * u 1) * (uPhi 1 * u 3 - uZ 1 * u 2) +
      R1Deriv * u 1 * (uZ 2 - uPhi 3) +
      R2OmegaOmega * uPhi 0 + R2OmegaBarOmega * uPhi 1 +
      R3OmegaOmega * uZ 0 + R3OmegaBarOmega * uZ 1 := by
  have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  have hd_covPhi : HasDerivAt (fun w ↦ glCovDerivPhi h e c w (uPhi 0) (u 2))
      (-(e * u 2 / c)) (u 0) := by
    have h1 := ((hasDerivAt_id (u 0)).const_mul (e * u 2)).div_const c
    have h2 := h1.const_sub (-Complex.I * h * uPhi 0)
    convert h2 using 1
    · ext w; simp
    · ring
  have hd_covZ : HasDerivAt (fun w ↦ glCovDerivZ h e c w (uZ 0) (u 3))
      (-(e * u 3 / c)) (u 0) := by
    have h1 := ((hasDerivAt_id (u 0)).const_mul (e * u 3)).div_const c
    have h2 := h1.const_sub (-Complex.I * h * uZ 0)
    convert h2 using 1
    · ext w; simp
    · ring
  have ht1 : HasDerivAt (fun w ↦ a1 q * glCovDerivPhi h e c w (uPhi 0) (u 2) *
      glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m))
      (a1 q * (-(e * u 2 / c)) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m)) (u 0) :=
    (((hd_covPhi.const_mul (a1 q)).mul_const _).div_const (2 * m))
  have ht2 : HasDerivAt (fun w ↦ a2 q * glCovDerivZ h e c w (uZ 0) (u 3) *
      glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m))
      (a2 q * (-(e * u 3 / c)) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m)) (u 0) :=
    (((hd_covZ.const_mul (a2 q)).mul_const _).div_const (2 * m))
  have ht3 : HasDerivAt (fun w ↦ a3 q * glCovDerivPhi h e c w (uPhi 0) (u 2) *
      glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m))
      (a3 q * (-(e * u 2 / c)) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m)) (u 0) :=
    (((hd_covPhi.const_mul (a3 q)).mul_const _).div_const (2 * m))
  have ht4 : HasDerivAt (fun w ↦ a4 q * glCovDerivZ h e c w (uZ 0) (u 3) *
      glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m))
      (a4 q * (-(e * u 3 / c)) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m)) (u 0) :=
    (((hd_covZ.const_mul (a4 q)).mul_const _).div_const (2 * m))
  have ht5 : HasDerivAt (fun w ↦ a5 w (u 1) * glCovDerivPhi h e c w (uPhi 0) (u 2) / (2 * m))
      ((a5Omega * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) +
        a5 (u 0) (u 1) * (-(e * u 2 / c))) / (2 * m)) (u 0) :=
    (ha5.mul hd_covPhi).div_const (2 * m)
  have ht6 : HasDerivAt (fun w ↦ a6 w (u 1) * glCovDerivZ h e c w (uZ 0) (u 3) / (2 * m))
      ((a6Omega * glCovDerivZ h e c (u 0) (uZ 0) (u 3) +
        a6 (u 0) (u 1) * (-(e * u 3 / c))) / (2 * m)) (u 0) :=
    (ha6.mul hd_covZ).div_const (2 * m)
  have ht7 : HasDerivAt (fun w ↦ a7 w (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m))
      (a7Omega * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m)) (u 0) :=
    (ha7.mul_const _).div_const (2 * m)
  have ht8 : HasDerivAt (fun w ↦ a8 w (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m))
      (a8Omega * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m)) (u 0) :=
    (ha8.mul_const _).div_const (2 * m)
  have hprod : HasDerivAt (fun w ↦ w * u 1) (1 * u 1) (u 0) := (hasDerivAt_id (u 0)).mul_const (u 1)
  have hR1_c : HasDerivAt (fun w ↦ R1 (w * u 1)) (R1Deriv * (1 * u 1)) (u 0) :=
    hR1.comp (u 0) hprod
  have hR1'_c : HasDerivAt (fun w ↦ R1' (w * u 1)) (R1'' * (1 * u 1)) (u 0) :=
    hR1'.comp (u 0) hprod
  have hbr : HasDerivAt (fun w ↦
      Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
        u 2 * (uZ 0 * u 1 + w * uZ 1) + u 3 * (uPhi 0 * u 1 + w * uPhi 1))
      (-(u 2 * (1 * uZ 1)) + u 3 * (1 * uPhi 1)) (u 0) := by
    have hb1 : HasDerivAt (fun w ↦ u 2 * (uZ 0 * u 1 + w * uZ 1)) (u 2 * (1 * uZ 1)) (u 0) :=
      (((hasDerivAt_id (u 0)).mul_const (uZ 1)).const_add (uZ 0 * u 1)).const_mul (u 2)
    have hb2 : HasDerivAt (fun w ↦ u 3 * (uPhi 0 * u 1 + w * uPhi 1))
        (u 3 * (1 * uPhi 1)) (u 0) :=
      (((hasDerivAt_id (u 0)).mul_const (uPhi 1)).const_add (uPhi 0 * u 1)).const_mul (u 3)
    exact (hb1.const_sub _).add hb2
  have hI1 : HasDerivAt (fun w ↦ lam * R1' (w * u 1) *
      (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
        u 2 * (uZ 0 * u 1 + w * uZ 1) + u 3 * (uPhi 0 * u 1 + w * uPhi 1)) +
      R1 (w * u 1) * (uZ 2 - uPhi 3))
      (lam * (R1'' * (1 * u 1)) *
          (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
            u 2 * (uZ 0 * u 1 + u 0 * uZ 1) + u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
        lam * R1' (u 0 * u 1) * (-(u 2 * (1 * uZ 1)) + u 3 * (1 * uPhi 1)) +
        (R1Deriv * (1 * u 1)) * (uZ 2 - uPhi 3)) (u 0) :=
    ((hR1'_c.const_mul lam).mul hbr).add (hR1_c.mul_const _)
  have hdiv : HasDerivAt (fun w ↦
      R2Omega w (u 1) * uPhi 0 + R2OmegaBar w (u 1) * uPhi 1 +
        R3Omega w (u 1) * uZ 0 + R3OmegaBar w (u 1) * uZ 1)
      (R2OmegaOmega * uPhi 0 + R2OmegaBarOmega * uPhi 1 +
        R3OmegaOmega * uZ 0 + R3OmegaBarOmega * uZ 1) (u 0) :=
    (((hR2O.mul_const _).add (hR2OB.mul_const _)).add (hR3O.mul_const _)).add (hR3OB.mul_const _)
  have htot := (((((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7).add ht8).add
    hV).add_const (c1 * (uZ 2 - uPhi 3) ^ 2)).add (hI1.add hdiv)
  have hfn : (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q (Function.update u 0 w) uPhi uZ) =
      fun w ↦
        (a1 q * glCovDerivPhi h e c w (uPhi 0) (u 2) *
            glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
          a2 q * glCovDerivZ h e c w (uZ 0) (u 3) *
            glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
          a3 q * glCovDerivPhi h e c w (uPhi 0) (u 2) *
            glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
          a4 q * glCovDerivZ h e c w (uZ 0) (u 3) *
            glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
          a5 w (u 1) * glCovDerivPhi h e c w (uPhi 0) (u 2) / (2 * m) +
          a6 w (u 1) * glCovDerivZ h e c w (uZ 0) (u 3) / (2 * m) +
          a7 w (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
          a8 w (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
          V w (u 1) +
          c1 * (uZ 2 - uPhi 3) ^ 2) +
        ((lam * R1' (w * u 1) *
            (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
              u 2 * (uZ 0 * u 1 + w * uZ 1) + u 3 * (uPhi 0 * u 1 + w * uPhi 1)) +
          R1 (w * u 1) * (uZ 2 - uPhi 3)) +
        (R2Omega w (u 1) * uPhi 0 + R2OmegaBar w (u 1) * uPhi 1 +
          R3Omega w (u 1) * uZ 0 + R3OmegaBar w (u 1) * uZ 1)) := by
    ext w
    simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]
    ring
  have htot' : HasDerivAt (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q (Function.update u 0 w) uPhi uZ)
      (a1 q * -(e * u 2 / c) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
        a2 q * -(e * u 3 / c) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
        a3 q * -(e * u 2 / c) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
        a4 q * -(e * u 3 / c) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
        (a5Omega * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) +
          a5 (u 0) (u 1) * -(e * u 2 / c)) / (2 * m) +
        (a6Omega * glCovDerivZ h e c (u 0) (uZ 0) (u 3) +
          a6 (u 0) (u 1) * -(e * u 3 / c)) / (2 * m) +
        a7Omega * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
        a8Omega * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
        VOmega +
        (lam * (R1'' * (1 * u 1)) *
            (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) - u 2 * (uZ 0 * u 1 + u 0 * uZ 1) +
              u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
          lam * R1' (u 0 * u 1) * (-(u 2 * (1 * uZ 1)) + u 3 * (1 * uPhi 1)) +
          R1Deriv * (1 * u 1) * (uZ 2 - uPhi 3) +
          (R2OmegaOmega * uPhi 0 + R2OmegaBarOmega * uPhi 1 +
            R3OmegaOmega * uZ 0 + R3OmegaBarOmega * uZ 1))) (u 0) := by
    convert htot using 1
  rw [multiJetPartialU_def, htot'.deriv]
  field_simp
  ring

/-- Derivative `\partial \tilde{\mathcal{L}} / \partial \omega*`. -/
theorem multiJetPartialU_gaugedCurvedGLLagrangian_one
    {h e c m c1 lam : ℂ} (hc : c ≠ 0) (hm : m ≠ 0)
    {a1 a2 a3 a4 : ℝ × ℝ → ℂ} {a5 a6 a7 a8 V : ℂ → ℂ → ℂ}
    {a5OmegaBar a6OmegaBar a7OmegaBar a8OmegaBar VOmegaBar : ℂ}
    {R1 R1' : ℂ → ℂ} {R1Deriv R1'' : ℂ}
    {R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ}
    {R2OmegaOmegaBar R2OmegaBarOmegaBar R3OmegaOmegaBar R3OmegaBarOmegaBar : ℂ}
    {q : ℝ × ℝ} {u uPhi uZ : Fin 4 → ℂ}
    (ha5 : HasDerivAt (fun w ↦ a5 (u 0) w) a5OmegaBar (u 1))
    (ha6 : HasDerivAt (fun w ↦ a6 (u 0) w) a6OmegaBar (u 1))
    (ha7 : HasDerivAt (fun w ↦ a7 (u 0) w) a7OmegaBar (u 1))
    (ha8 : HasDerivAt (fun w ↦ a8 (u 0) w) a8OmegaBar (u 1))
    (hV : HasDerivAt (fun w ↦ V (u 0) w) VOmegaBar (u 1))
    (hR1 : HasDerivAt R1 R1Deriv (u 0 * u 1))
    (hR1' : HasDerivAt R1' R1'' (u 0 * u 1))
    (hR2O : HasDerivAt (fun w ↦ R2Omega (u 0) w) R2OmegaOmegaBar (u 1))
    (hR2OB : HasDerivAt (fun w ↦ R2OmegaBar (u 0) w) R2OmegaBarOmegaBar (u 1))
    (hR3O : HasDerivAt (fun w ↦ R3Omega (u 0) w) R3OmegaOmegaBar (u 1))
    (hR3OB : HasDerivAt (fun w ↦ R3OmegaBar (u 0) w) R3OmegaBarOmegaBar (u 1)) :
    multiJetPartialU
      (gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar) q u uPhi uZ 1 =
    -(a1 q * e * u 2 * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2)) / (2 * c * m) -
      a2 q * e * u 3 * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * c * m) -
      a3 q * e * u 3 * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * c * m) -
      a4 q * e * u 2 * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * c * m) +
      a5OmegaBar * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
      a6OmegaBar * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
      a7OmegaBar * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) -
      a7 (u 0) (u 1) * e * u 2 / (2 * c * m) +
      a8OmegaBar * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) -
      a8 (u 0) (u 1) * e * u 3 / (2 * c * m) +
      VOmegaBar +
      lam * R1'' * u 0 *
        (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
          u 2 * (uZ 0 * u 1 + u 0 * uZ 1) +
          u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
      lam * R1' (u 0 * u 1) * (uPhi 0 * u 3 - uZ 0 * u 2) +
      R1Deriv * u 0 * (uZ 2 - uPhi 3) +
      R2OmegaOmegaBar * uPhi 0 + R2OmegaBarOmegaBar * uPhi 1 +
      R3OmegaOmegaBar * uZ 0 + R3OmegaBarOmegaBar * uZ 1 := by
  have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  have hd_covBarPhi : HasDerivAt (fun w ↦ glCovDerivBarPhi h e c w (uPhi 1) (u 2))
      (-(e * u 2 / c)) (u 1) := by
    have h1 := ((hasDerivAt_id (u 1)).const_mul (e * u 2)).div_const c
    have h2 := h1.const_sub (Complex.I * h * uPhi 1)
    convert h2 using 1
    · ext w; simp
    · ring
  have hd_covBarZ : HasDerivAt (fun w ↦ glCovDerivBarZ h e c w (uZ 1) (u 3))
      (-(e * u 3 / c)) (u 1) := by
    have h1 := ((hasDerivAt_id (u 1)).const_mul (e * u 3)).div_const c
    have h2 := h1.const_sub (Complex.I * h * uZ 1)
    convert h2 using 1
    · ext w; simp
    · ring
  have ht1 : HasDerivAt (fun w ↦ a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
      glCovDerivBarPhi h e c w (uPhi 1) (u 2) / (2 * m))
      ((a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) * (-(e * u 2 / c))) / (2 * m)) (u 1) :=
    (hd_covBarPhi.const_mul _).div_const (2 * m)
  have ht2 : HasDerivAt (fun w ↦ a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
      glCovDerivBarZ h e c w (uZ 1) (u 3) / (2 * m))
      ((a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) * (-(e * u 3 / c))) / (2 * m)) (u 1) :=
    (hd_covBarZ.const_mul _).div_const (2 * m)
  have ht3 : HasDerivAt (fun w ↦ a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
      glCovDerivBarZ h e c w (uZ 1) (u 3) / (2 * m))
      ((a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) * (-(e * u 3 / c))) / (2 * m)) (u 1) :=
    (hd_covBarZ.const_mul _).div_const (2 * m)
  have ht4 : HasDerivAt (fun w ↦ a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
      glCovDerivBarPhi h e c w (uPhi 1) (u 2) / (2 * m))
      ((a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) * (-(e * u 2 / c))) / (2 * m)) (u 1) :=
    (hd_covBarPhi.const_mul _).div_const (2 * m)
  have ht5 : HasDerivAt (fun w ↦ a5 (u 0) w * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m))
      (a5OmegaBar * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m)) (u 1) :=
    (ha5.mul_const _).div_const (2 * m)
  have ht6 : HasDerivAt (fun w ↦ a6 (u 0) w * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m))
      (a6OmegaBar * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m)) (u 1) :=
    (ha6.mul_const _).div_const (2 * m)
  have ht7 : HasDerivAt (fun w ↦ a7 (u 0) w * glCovDerivBarPhi h e c w (uPhi 1) (u 2) / (2 * m))
      ((a7OmegaBar * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) +
        a7 (u 0) (u 1) * (-(e * u 2 / c))) / (2 * m)) (u 1) :=
    (ha7.mul hd_covBarPhi).div_const (2 * m)
  have ht8 : HasDerivAt (fun w ↦ a8 (u 0) w * glCovDerivBarZ h e c w (uZ 1) (u 3) / (2 * m))
      ((a8OmegaBar * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) +
        a8 (u 0) (u 1) * (-(e * u 3 / c))) / (2 * m)) (u 1) :=
    (ha8.mul hd_covBarZ).div_const (2 * m)
  have hprod : HasDerivAt (fun w ↦ u 0 * w) (u 0 * 1) (u 1) := (hasDerivAt_id (u 1)).const_mul (u 0)
  have hR1_c : HasDerivAt (fun w ↦ R1 (u 0 * w)) (R1Deriv * (u 0 * 1)) (u 1) :=
    hR1.comp (u 1) hprod
  have hR1'_c : HasDerivAt (fun w ↦ R1' (u 0 * w)) (R1'' * (u 0 * 1)) (u 1) :=
    hR1'.comp (u 1) hprod
  have hbr : HasDerivAt (fun w ↦
      Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
        u 2 * (uZ 0 * w + u 0 * uZ 1) + u 3 * (uPhi 0 * w + u 0 * uPhi 1))
      (-(u 2 * (uZ 0 * 1)) + u 3 * (uPhi 0 * 1)) (u 1) := by
    have hb1 : HasDerivAt (fun w ↦ u 2 * (uZ 0 * w + u 0 * uZ 1)) (u 2 * (uZ 0 * 1)) (u 1) :=
      (((hasDerivAt_id (u 1)).const_mul (uZ 0)).add_const (u 0 * uZ 1)).const_mul (u 2)
    have hb2 : HasDerivAt (fun w ↦ u 3 * (uPhi 0 * w + u 0 * uPhi 1))
        (u 3 * (uPhi 0 * 1)) (u 1) :=
      (((hasDerivAt_id (u 1)).const_mul (uPhi 0)).add_const (u 0 * uPhi 1)).const_mul (u 3)
    exact (hb1.const_sub _).add hb2
  have hI1 : HasDerivAt (fun w ↦ lam * R1' (u 0 * w) *
      (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
        u 2 * (uZ 0 * w + u 0 * uZ 1) + u 3 * (uPhi 0 * w + u 0 * uPhi 1)) +
      R1 (u 0 * w) * (uZ 2 - uPhi 3))
      (lam * (R1'' * (u 0 * 1)) *
          (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
            u 2 * (uZ 0 * u 1 + u 0 * uZ 1) + u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
        lam * R1' (u 0 * u 1) * (-(u 2 * (uZ 0 * 1)) + u 3 * (uPhi 0 * 1)) +
        (R1Deriv * (u 0 * 1)) * (uZ 2 - uPhi 3)) (u 1) :=
    ((hR1'_c.const_mul lam).mul hbr).add (hR1_c.mul_const _)
  have hdiv : HasDerivAt (fun w ↦
      R2Omega (u 0) w * uPhi 0 + R2OmegaBar (u 0) w * uPhi 1 +
        R3Omega (u 0) w * uZ 0 + R3OmegaBar (u 0) w * uZ 1)
      (R2OmegaOmegaBar * uPhi 0 + R2OmegaBarOmegaBar * uPhi 1 +
        R3OmegaOmegaBar * uZ 0 + R3OmegaBarOmegaBar * uZ 1) (u 1) :=
    (((hR2O.mul_const _).add (hR2OB.mul_const _)).add (hR3O.mul_const _)).add (hR3OB.mul_const _)
  have htot := (((((((((ht1.add ht2).add ht3).add ht4).add ht5).add ht6).add ht7).add ht8).add
    hV).add_const (c1 * (uZ 2 - uPhi 3) ^ 2)).add (hI1.add hdiv)
  have hfn : (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q (Function.update u 1 w) uPhi uZ) =
      fun w ↦
        (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
            glCovDerivBarPhi h e c w (uPhi 1) (u 2) / (2 * m) +
          a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
            glCovDerivBarZ h e c w (uZ 1) (u 3) / (2 * m) +
          a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
            glCovDerivBarZ h e c w (uZ 1) (u 3) / (2 * m) +
          a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
            glCovDerivBarPhi h e c w (uPhi 1) (u 2) / (2 * m) +
          a5 (u 0) w * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
          a6 (u 0) w * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
          a7 (u 0) w * glCovDerivBarPhi h e c w (uPhi 1) (u 2) / (2 * m) +
          a8 (u 0) w * glCovDerivBarZ h e c w (uZ 1) (u 3) / (2 * m) +
          V (u 0) w +
          c1 * (uZ 2 - uPhi 3) ^ 2) +
        ((lam * R1' (u 0 * w) *
            (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
              u 2 * (uZ 0 * w + u 0 * uZ 1) + u 3 * (uPhi 0 * w + u 0 * uPhi 1)) +
          R1 (u 0 * w) * (uZ 2 - uPhi 3)) +
        (R2Omega (u 0) w * uPhi 0 + R2OmegaBar (u 0) w * uPhi 1 +
          R3Omega (u 0) w * uZ 0 + R3OmegaBar (u 0) w * uZ 1)) := by
    ext w
    simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]
    ring
  have htot' : HasDerivAt (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q (Function.update u 1 w) uPhi uZ)
      (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) * -(e * u 2 / c) / (2 * m) +
        a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) * -(e * u 3 / c) / (2 * m) +
        a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) * -(e * u 3 / c) / (2 * m) +
        a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) * -(e * u 2 / c) / (2 * m) +
        a5OmegaBar * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
        a6OmegaBar * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
        (a7OmegaBar * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) +
          a7 (u 0) (u 1) * -(e * u 2 / c)) / (2 * m) +
        (a8OmegaBar * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) +
          a8 (u 0) (u 1) * -(e * u 3 / c)) / (2 * m) +
        VOmegaBar +
        (lam * (R1'' * (u 0 * 1)) *
            (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) - u 2 * (uZ 0 * u 1 + u 0 * uZ 1) +
              u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
          lam * R1' (u 0 * u 1) * (-(u 2 * (uZ 0 * 1)) + u 3 * (uPhi 0 * 1)) +
          R1Deriv * (u 0 * 1) * (uZ 2 - uPhi 3) +
          (R2OmegaOmegaBar * uPhi 0 + R2OmegaBarOmegaBar * uPhi 1 +
            R3OmegaOmegaBar * uZ 0 + R3OmegaBarOmegaBar * uZ 1))) (u 1) := by
    convert htot using 1
  rw [multiJetPartialU_def, htot'.deriv]
  field_simp
  ring

/-- Derivative `\partial \tilde{\mathcal{L}} / \partial A_\phi`. -/
theorem multiJetPartialU_gaugedCurvedGLLagrangian_two
    {h e c m c1 lam : ℂ} (hc : c ≠ 0) (hm : m ≠ 0)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) :
    multiJetPartialU
      (gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar) q u uPhi uZ 2 =
    -(a1 q * e * u 0 * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2)) / (2 * c * m) -
      a1 q * e * u 1 * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * c * m) -
      a3 q * e * u 0 * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * c * m) -
      a4 q * e * u 1 * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * c * m) -
      a5 (u 0) (u 1) * e * u 0 / (2 * c * m) -
      a7 (u 0) (u 1) * e * u 1 / (2 * c * m) +
      lam * R1' (u 0 * u 1) * (-(uZ 0 * u 1) - uZ 1 * u 0) := by
  have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  have hd_covPhi : HasDerivAt (fun w ↦ glCovDerivPhi h e c (u 0) (uPhi 0) w)
      (-(e * u 0 / c)) (u 2) := by
    have h1 := ((hasDerivAt_id (u 2)).const_mul (e * u 0)).div_const c
    have h2 := h1.const_sub (-Complex.I * h * uPhi 0)
    convert h2 using 1
    · ext w; simp; ring
    · ring
  have hd_covBarPhi : HasDerivAt (fun w ↦ glCovDerivBarPhi h e c (u 1) (uPhi 1) w)
      (-(e * u 1 / c)) (u 2) := by
    have h1 := ((hasDerivAt_id (u 2)).const_mul (e * u 1)).div_const c
    have h2 := h1.const_sub (Complex.I * h * uPhi 1)
    convert h2 using 1
    · ext w; simp; ring
    · ring
  have ht1 : HasDerivAt (fun w ↦ a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) w *
      glCovDerivBarPhi h e c (u 1) (uPhi 1) w / (2 * m))
      (((a1 q * (-(e * u 0 / c))) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) +
        (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2)) * (-(e * u 1 / c))) / (2 * m)) (u 2) :=
    ((hd_covPhi.const_mul (a1 q)).mul hd_covBarPhi).div_const (2 * m)
  have ht3 : HasDerivAt (fun w ↦ a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) w *
      glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m))
      ((a3 q * (-(e * u 0 / c))) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m)) (u 2) :=
    ((hd_covPhi.const_mul (a3 q)).mul_const _).div_const (2 * m)
  have ht4 : HasDerivAt (fun w ↦ a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
      glCovDerivBarPhi h e c (u 1) (uPhi 1) w / (2 * m))
      ((a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3)) * (-(e * u 1 / c)) / (2 * m)) (u 2) :=
    (hd_covBarPhi.const_mul _).div_const (2 * m)
  have ht5 : HasDerivAt (fun w ↦ a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) w / (2 * m))
      (a5 (u 0) (u 1) * (-(e * u 0 / c)) / (2 * m)) (u 2) :=
    (hd_covPhi.const_mul _).div_const (2 * m)
  have ht7 : HasDerivAt (fun w ↦ a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) w / (2 * m))
      (a7 (u 0) (u 1) * (-(e * u 1 / c)) / (2 * m)) (u 2) :=
    (hd_covBarPhi.const_mul _).div_const (2 * m)
  have hI1 : HasDerivAt (fun w ↦ lam * R1' (u 0 * u 1) *
      (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
        w * (uZ 0 * u 1 + u 0 * uZ 1) + u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
      R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
      (lam * R1' (u 0 * u 1) * (0 - 1 * (uZ 0 * u 1 + u 0 * uZ 1) + 0)) (u 2) := by
    have hbr : HasDerivAt (fun w ↦
        Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
          w * (uZ 0 * u 1 + u 0 * uZ 1) + u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1))
        (0 - 1 * (uZ 0 * u 1 + u 0 * uZ 1) + 0) (u 2) := by
      have hm1 := ((hasDerivAt_id (u 2)).mul_const (uZ 0 * u 1 + u 0 * uZ 1)).const_sub
        (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1))
      simpa using hm1.add_const (u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1))
    simpa using (hbr.const_mul (lam * R1' (u 0 * u 1))).add_const (R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
  have htot := ((ht1.add (ht3.add (ht4.add (ht5.add ht7)))).add_const
    (a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
        glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
      a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
      a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
      V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
      divergentInvariantGL R2Omega R2OmegaBar R3Omega R3OmegaBar u uPhi uZ)).add hI1
  have hfn : (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q (Function.update u 2 w) uPhi uZ) =
      fun w ↦
        (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) w *
            glCovDerivBarPhi h e c (u 1) (uPhi 1) w / (2 * m) +
          (a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) w *
              glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            (a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
                glCovDerivBarPhi h e c (u 1) (uPhi 1) w / (2 * m) +
              (a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) w / (2 * m) +
                a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) w / (2 * m)))) +
          (a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
              glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
            a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
            divergentInvariantGL R2Omega R2OmegaBar R3Omega R3OmegaBar u uPhi uZ)) +
        (lam * R1' (u 0 * u 1) *
            (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
              w * (uZ 0 * u 1 + u 0 * uZ 1) + u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
          R1 (u 0 * u 1) * (uZ 2 - uPhi 3)) := by
    ext w
    simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]
    ring
  have htot' : HasDerivAt (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q (Function.update u 2 w) uPhi uZ)
      ((a1 q * -(e * u 0 / c) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) +
          a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) * -(e * u 1 / c)) / (2 * m) +
        (a3 q * -(e * u 0 / c) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
          (a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) * -(e * u 1 / c) / (2 * m) +
            (a5 (u 0) (u 1) * -(e * u 0 / c) / (2 * m) +
              a7 (u 0) (u 1) * -(e * u 1 / c) / (2 * m)))) +
        lam * R1' (u 0 * u 1) * (0 - 1 * (uZ 0 * u 1 + u 0 * uZ 1) + 0)) (u 2) := by
    convert htot using 1
  rw [multiJetPartialU_def, htot'.deriv]
  field_simp
  ring

/-- Derivative `\partial \tilde{\mathcal{L}} / \partial A_z`. -/
theorem multiJetPartialU_gaugedCurvedGLLagrangian_three
    {h e c m c1 lam : ℂ} (hc : c ≠ 0) (hm : m ≠ 0)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) :
    multiJetPartialU
      (gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar) q u uPhi uZ 3 =
    -(a2 q * e * u 0 * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3)) / (2 * c * m) -
      a2 q * e * u 1 * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * c * m) -
      a3 q * e * u 1 * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * c * m) -
      a4 q * e * u 0 * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * c * m) -
      a6 (u 0) (u 1) * e * u 0 / (2 * c * m) -
      a8 (u 0) (u 1) * e * u 1 / (2 * c * m) +
      lam * R1' (u 0 * u 1) * (uPhi 0 * u 1 + uPhi 1 * u 0) := by
  have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  have hd_covZ : HasDerivAt (fun w ↦ glCovDerivZ h e c (u 0) (uZ 0) w)
      (-(e * u 0 / c)) (u 3) := by
    have h1 := ((hasDerivAt_id (u 3)).const_mul (e * u 0)).div_const c
    have h2 := h1.const_sub (-Complex.I * h * uZ 0)
    convert h2 using 1
    · ext w; simp; ring
    · ring
  have hd_covBarZ : HasDerivAt (fun w ↦ glCovDerivBarZ h e c (u 1) (uZ 1) w)
      (-(e * u 1 / c)) (u 3) := by
    have h1 := ((hasDerivAt_id (u 3)).const_mul (e * u 1)).div_const c
    have h2 := h1.const_sub (Complex.I * h * uZ 1)
    convert h2 using 1
    · ext w; simp; ring
    · ring
  have ht2 : HasDerivAt (fun w ↦ a2 q * glCovDerivZ h e c (u 0) (uZ 0) w *
      glCovDerivBarZ h e c (u 1) (uZ 1) w / (2 * m))
      (((a2 q * (-(e * u 0 / c))) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) +
        (a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3)) * (-(e * u 1 / c))) / (2 * m)) (u 3) :=
    ((hd_covZ.const_mul (a2 q)).mul hd_covBarZ).div_const (2 * m)
  have ht3 : HasDerivAt (fun w ↦ a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
      glCovDerivBarZ h e c (u 1) (uZ 1) w / (2 * m))
      ((a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2)) * (-(e * u 1 / c)) / (2 * m)) (u 3) :=
    (hd_covBarZ.const_mul _).div_const (2 * m)
  have ht4 : HasDerivAt (fun w ↦ a4 q * glCovDerivZ h e c (u 0) (uZ 0) w *
      glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m))
      ((a4 q * (-(e * u 0 / c))) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m)) (u 3) :=
    ((hd_covZ.const_mul (a4 q)).mul_const _).div_const (2 * m)
  have ht6 : HasDerivAt (fun w ↦ a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) w / (2 * m))
      (a6 (u 0) (u 1) * (-(e * u 0 / c)) / (2 * m)) (u 3) :=
    (hd_covZ.const_mul _).div_const (2 * m)
  have ht8 : HasDerivAt (fun w ↦ a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) w / (2 * m))
      (a8 (u 0) (u 1) * (-(e * u 1 / c)) / (2 * m)) (u 3) :=
    (hd_covBarZ.const_mul _).div_const (2 * m)
  have hI1 : HasDerivAt (fun w ↦ lam * R1' (u 0 * u 1) *
      (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
        u 2 * (uZ 0 * u 1 + u 0 * uZ 1) + w * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
      R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
      (lam * R1' (u 0 * u 1) * (0 + 1 * (uPhi 0 * u 1 + u 0 * uPhi 1))) (u 3) := by
    have hbr : HasDerivAt (fun w ↦
        Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
          u 2 * (uZ 0 * u 1 + u 0 * uZ 1) + w * (uPhi 0 * u 1 + u 0 * uPhi 1))
        (0 + 1 * (uPhi 0 * u 1 + u 0 * uPhi 1)) (u 3) := by
      simpa using ((hasDerivAt_id (u 3)).mul_const (uPhi 0 * u 1 + u 0 * uPhi 1)).const_add
        (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) - u 2 * (uZ 0 * u 1 + u 0 * uZ 1))
    simpa using (hbr.const_mul (lam * R1' (u 0 * u 1))).add_const (R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
  have htot := ((ht2.add (ht3.add (ht4.add (ht6.add ht8)))).add_const
    (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
        glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
      a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
      a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
      V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
      divergentInvariantGL R2Omega R2OmegaBar R3Omega R3OmegaBar u uPhi uZ)).add hI1
  have hfn : (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q (Function.update u 3 w) uPhi uZ) =
      fun w ↦
        (a2 q * glCovDerivZ h e c (u 0) (uZ 0) w *
            glCovDerivBarZ h e c (u 1) (uZ 1) w / (2 * m) +
          (a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
              glCovDerivBarZ h e c (u 1) (uZ 1) w / (2 * m) +
            (a4 q * glCovDerivZ h e c (u 0) (uZ 0) w *
                glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
              (a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) w / (2 * m) +
                a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) w / (2 * m)))) +
          (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
              glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
            a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
            divergentInvariantGL R2Omega R2OmegaBar R3Omega R3OmegaBar u uPhi uZ)) +
        (lam * R1' (u 0 * u 1) *
            (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
              u 2 * (uZ 0 * u 1 + u 0 * uZ 1) + w * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
          R1 (u 0 * u 1) * (uZ 2 - uPhi 3)) := by
    ext w
    simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]
    ring
  have htot' : HasDerivAt (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q (Function.update u 3 w) uPhi uZ)
      ((a2 q * -(e * u 0 / c) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) +
          a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) * -(e * u 1 / c)) / (2 * m) +
        (a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) * -(e * u 1 / c) / (2 * m) +
          (a4 q * -(e * u 0 / c) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            (a6 (u 0) (u 1) * -(e * u 0 / c) / (2 * m) +
              a8 (u 0) (u 1) * -(e * u 1 / c) / (2 * m)))) +
        lam * R1' (u 0 * u 1) * (0 + 1 * (uPhi 0 * u 1 + u 0 * uPhi 1))) (u 3) := by
    convert htot using 1
  rw [multiJetPartialU_def, htot'.deriv]
  field_simp
  ring

/-- Derivative `\partial \tilde{\mathcal{L}} / \partial \omega_{,\phi}`. -/
theorem multiJetPartialPhi_gaugedCurvedGLLagrangian_zero
    {h e c m c1 lam : ℂ} (hm : m ≠ 0)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) :
    multiJetPartialPhi
      (gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar) q u uPhi uZ 0 =
    -(Complex.I * a1 q * h * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2)) / (2 * m) -
      Complex.I * a3 q * h * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) -
      Complex.I * a5 (u 0) (u 1) * h / (2 * m) +
      lam * R1' (u 0 * u 1) * (Complex.I * uZ 1 + u 3 * u 1) +
      R2Omega (u 0) (u 1) := by
  have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  have hd_covPhi : HasDerivAt (fun w ↦ glCovDerivPhi h e c (u 0) w (u 2))
      (-Complex.I * h) (uPhi 0) := by
    have h1 := ((hasDerivAt_id (uPhi 0)).const_mul (-Complex.I * h)).sub_const
      (e * u 2 * u 0 / c)
    convert h1 using 1
    · ext w; simp
    · ring
  have ht1 : HasDerivAt (fun w ↦ a1 q * glCovDerivPhi h e c (u 0) w (u 2) *
      glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m))
      ((a1 q * (-Complex.I * h)) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m))
      (uPhi 0) :=
    ((hd_covPhi.const_mul (a1 q)).mul_const _).div_const (2 * m)
  have ht3 : HasDerivAt (fun w ↦ a3 q * glCovDerivPhi h e c (u 0) w (u 2) *
      glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m))
      ((a3 q * (-Complex.I * h)) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m)) (uPhi 0) :=
    ((hd_covPhi.const_mul (a3 q)).mul_const _).div_const (2 * m)
  have ht5 : HasDerivAt (fun w ↦ a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) w (u 2) / (2 * m))
      (a5 (u 0) (u 1) * (-Complex.I * h) / (2 * m)) (uPhi 0) :=
    (hd_covPhi.const_mul _).div_const (2 * m)
  have hI1 : HasDerivAt (fun w ↦ lam * R1' (u 0 * u 1) *
      (Complex.I * (w * uZ 1 - uZ 0 * uPhi 1) -
        u 2 * (uZ 0 * u 1 + u 0 * uZ 1) + u 3 * (w * u 1 + u 0 * uPhi 1)) +
      R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
      (lam * R1' (u 0 * u 1) * (Complex.I * (1 * uZ 1) - 0 + u 3 * (1 * u 1)))
      (uPhi 0) := by
    have hb1 : HasDerivAt (fun w ↦ Complex.I * (w * uZ 1 - uZ 0 * uPhi 1))
        (Complex.I * (1 * uZ 1)) (uPhi 0) :=
      (((hasDerivAt_id (uPhi 0)).mul_const (uZ 1)).sub_const (uZ 0 * uPhi 1)).const_mul Complex.I
    have hb2 : HasDerivAt (fun w ↦ u 3 * (w * u 1 + u 0 * uPhi 1))
        (u 3 * (1 * u 1)) (uPhi 0) :=
      (((hasDerivAt_id (uPhi 0)).mul_const (u 1)).add_const (u 0 * uPhi 1)).const_mul (u 3)
    have hbr := (hb1.sub_const (u 2 * (uZ 0 * u 1 + u 0 * uZ 1))).add hb2
    simpa using (hbr.const_mul (lam * R1' (u 0 * u 1))).add_const (R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
  have hdiv : HasDerivAt (fun w ↦ R2Omega (u 0) (u 1) * w) (R2Omega (u 0) (u 1) * 1) (uPhi 0) :=
    (hasDerivAt_id (uPhi 0)).const_mul (R2Omega (u 0) (u 1))
  have htot := ((ht1.add (ht3.add ht5)).add_const
    (a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
        glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
      a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
        glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
      a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
      a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
      a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
      V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
      (R2OmegaBar (u 0) (u 1) * uPhi 1 + R3Omega (u 0) (u 1) * uZ 0 +
        R3OmegaBar (u 0) (u 1) * uZ 1))).add (hI1.add hdiv)
  have hfn : (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u (Function.update uPhi 0 w) uZ) =
      fun w ↦
        (a1 q * glCovDerivPhi h e c (u 0) w (u 2) *
            glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
          (a3 q * glCovDerivPhi h e c (u 0) w (u 2) *
              glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) w (u 2) / (2 * m)) +
          (a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
              glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
              glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
            a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
            (R2OmegaBar (u 0) (u 1) * uPhi 1 + R3Omega (u 0) (u 1) * uZ 0 +
              R3OmegaBar (u 0) (u 1) * uZ 1))) +
        ((lam * R1' (u 0 * u 1) *
            (Complex.I * (w * uZ 1 - uZ 0 * uPhi 1) -
              u 2 * (uZ 0 * u 1 + u 0 * uZ 1) + u 3 * (w * u 1 + u 0 * uPhi 1)) +
          R1 (u 0 * u 1) * (uZ 2 - uPhi 3)) +
        R2Omega (u 0) (u 1) * w) := by
    ext w
    simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]
    ring
  have htot' : HasDerivAt (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u (Function.update uPhi 0 w) uZ)
      (a1 q * (-Complex.I * h) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
        (a3 q * (-Complex.I * h) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
          a5 (u 0) (u 1) * (-Complex.I * h) / (2 * m)) +
        (lam * R1' (u 0 * u 1) * (Complex.I * (1 * uZ 1) - 0 + u 3 * (1 * u 1)) +
          R2Omega (u 0) (u 1) * 1)) (uPhi 0) := by
    convert htot using 1
  rw [multiJetPartialPhi_def, htot'.deriv]
  field_simp
  ring

/-- Derivative `\partial \tilde{\mathcal{L}} / \partial \omega_{,z}`. -/
theorem multiJetPartialZ_gaugedCurvedGLLagrangian_zero
    {h e c m c1 lam : ℂ} (hm : m ≠ 0)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) :
    multiJetPartialZ
      (gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar) q u uPhi uZ 0 =
    -(Complex.I * a2 q * h * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3)) / (2 * m) -
      Complex.I * a4 q * h * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) -
      Complex.I * a6 (u 0) (u 1) * h / (2 * m) +
      lam * R1' (u 0 * u 1) * (-(Complex.I * uPhi 1) - u 2 * u 1) +
      R3Omega (u 0) (u 1) := by
  have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  have hd_covZ : HasDerivAt (fun w ↦ glCovDerivZ h e c (u 0) w (u 3))
      (-Complex.I * h) (uZ 0) := by
    have h1 := ((hasDerivAt_id (uZ 0)).const_mul (-Complex.I * h)).sub_const
      (e * u 3 * u 0 / c)
    convert h1 using 1
    · ext w; simp
    · ring
  have ht2 : HasDerivAt (fun w ↦ a2 q * glCovDerivZ h e c (u 0) w (u 3) *
      glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m))
      ((a2 q * (-Complex.I * h)) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m)) (uZ 0) :=
    ((hd_covZ.const_mul (a2 q)).mul_const _).div_const (2 * m)
  have ht4 : HasDerivAt (fun w ↦ a4 q * glCovDerivZ h e c (u 0) w (u 3) *
      glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m))
      ((a4 q * (-Complex.I * h)) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m))
      (uZ 0) :=
    ((hd_covZ.const_mul (a4 q)).mul_const _).div_const (2 * m)
  have ht6 : HasDerivAt (fun w ↦ a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) w (u 3) / (2 * m))
      (a6 (u 0) (u 1) * (-Complex.I * h) / (2 * m)) (uZ 0) :=
    (hd_covZ.const_mul _).div_const (2 * m)
  have hI1 : HasDerivAt (fun w ↦ lam * R1' (u 0 * u 1) *
      (Complex.I * (uPhi 0 * uZ 1 - w * uPhi 1) -
        u 2 * (w * u 1 + u 0 * uZ 1) + u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
      R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
      (lam * R1' (u 0 * u 1) * (Complex.I * (-(1 * uPhi 1)) - u 2 * (1 * u 1) + 0))
      (uZ 0) := by
    have hb1 : HasDerivAt (fun w ↦ Complex.I * (uPhi 0 * uZ 1 - w * uPhi 1))
        (Complex.I * (-(1 * uPhi 1))) (uZ 0) :=
      (((hasDerivAt_id (uZ 0)).mul_const (uPhi 1)).const_sub (uPhi 0 * uZ 1)).const_mul Complex.I
    have hb2 : HasDerivAt (fun w ↦ u 2 * (w * u 1 + u 0 * uZ 1))
        (u 2 * (1 * u 1)) (uZ 0) :=
      (((hasDerivAt_id (uZ 0)).mul_const (u 1)).add_const (u 0 * uZ 1)).const_mul (u 2)
    have hbr := (hb1.sub hb2).add_const (u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1))
    simpa using (hbr.const_mul (lam * R1' (u 0 * u 1))).add_const (R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
  have hdiv : HasDerivAt (fun w ↦ R3Omega (u 0) (u 1) * w) (R3Omega (u 0) (u 1) * 1) (uZ 0) :=
    (hasDerivAt_id (uZ 0)).const_mul (R3Omega (u 0) (u 1))
  have htot := ((ht2.add (ht4.add ht6)).add_const
    (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
        glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
      a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
        glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
      a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
      a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
      a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
      V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
      (R2Omega (u 0) (u 1) * uPhi 0 + R2OmegaBar (u 0) (u 1) * uPhi 1 +
        R3OmegaBar (u 0) (u 1) * uZ 1))).add (hI1.add hdiv)
  have hfn : (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi (Function.update uZ 0 w)) =
      fun w ↦
        (a2 q * glCovDerivZ h e c (u 0) w (u 3) *
            glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
          (a4 q * glCovDerivZ h e c (u 0) w (u 3) *
              glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) w (u 3) / (2 * m)) +
          (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
              glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
              glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
            a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
            (R2Omega (u 0) (u 1) * uPhi 0 + R2OmegaBar (u 0) (u 1) * uPhi 1 +
              R3OmegaBar (u 0) (u 1) * uZ 1))) +
        ((lam * R1' (u 0 * u 1) *
            (Complex.I * (uPhi 0 * uZ 1 - w * uPhi 1) -
              u 2 * (w * u 1 + u 0 * uZ 1) + u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
          R1 (u 0 * u 1) * (uZ 2 - uPhi 3)) +
        R3Omega (u 0) (u 1) * w) := by
    ext w
    simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]
    ring
  have htot' : HasDerivAt (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi (Function.update uZ 0 w))
      (a2 q * (-Complex.I * h) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
        (a4 q * (-Complex.I * h) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
          a6 (u 0) (u 1) * (-Complex.I * h) / (2 * m)) +
        (lam * R1' (u 0 * u 1) * (Complex.I * (-(1 * uPhi 1)) - u 2 * (1 * u 1) + 0) +
          R3Omega (u 0) (u 1) * 1)) (uZ 0) := by
    convert htot using 1
  rw [multiJetPartialZ_def, htot'.deriv]
  field_simp
  ring

/-- Derivative `\partial \tilde{\mathcal{L}} / \partial \omega*_{,\phi}`. -/
theorem multiJetPartialPhi_gaugedCurvedGLLagrangian_one
    {h e c m c1 lam : ℂ} (hm : m ≠ 0)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) :
    multiJetPartialPhi
      (gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar) q u uPhi uZ 1 =
    Complex.I * a1 q * h * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
      Complex.I * a4 q * h * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
      Complex.I * a7 (u 0) (u 1) * h / (2 * m) +
      lam * R1' (u 0 * u 1) * (-(Complex.I * uZ 0) + u 3 * u 0) +
      R2OmegaBar (u 0) (u 1) := by
  have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  have hd_covBarPhi : HasDerivAt (fun w ↦ glCovDerivBarPhi h e c (u 1) w (u 2))
      (Complex.I * h) (uPhi 1) := by
    have h1 := ((hasDerivAt_id (uPhi 1)).const_mul (Complex.I * h)).sub_const
      (e * u 2 * u 1 / c)
    convert h1 using 1
    · ext w; simp
    · ring
  have ht1 : HasDerivAt (fun w ↦ a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
      glCovDerivBarPhi h e c (u 1) w (u 2) / (2 * m))
      ((a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2)) * (Complex.I * h) / (2 * m))
      (uPhi 1) :=
    (hd_covBarPhi.const_mul _).div_const (2 * m)
  have ht4 : HasDerivAt (fun w ↦ a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
      glCovDerivBarPhi h e c (u 1) w (u 2) / (2 * m))
      ((a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3)) * (Complex.I * h) / (2 * m)) (uPhi 1) :=
    (hd_covBarPhi.const_mul _).div_const (2 * m)
  have ht7 : HasDerivAt (fun w ↦ a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) w (u 2) / (2 * m))
      (a7 (u 0) (u 1) * (Complex.I * h) / (2 * m)) (uPhi 1) :=
    (hd_covBarPhi.const_mul _).div_const (2 * m)
  have hI1 : HasDerivAt (fun w ↦ lam * R1' (u 0 * u 1) *
      (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * w) -
        u 2 * (uZ 0 * u 1 + u 0 * uZ 1) + u 3 * (uPhi 0 * u 1 + u 0 * w)) +
      R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
      (lam * R1' (u 0 * u 1) * (Complex.I * (-(uZ 0 * 1)) - 0 + u 3 * (u 0 * 1)))
      (uPhi 1) := by
    have hb1 : HasDerivAt (fun w ↦ Complex.I * (uPhi 0 * uZ 1 - uZ 0 * w))
        (Complex.I * (-(uZ 0 * 1))) (uPhi 1) :=
      (((hasDerivAt_id (uPhi 1)).const_mul (uZ 0)).const_sub (uPhi 0 * uZ 1)).const_mul Complex.I
    have hb2 : HasDerivAt (fun w ↦ u 3 * (uPhi 0 * u 1 + u 0 * w))
        (u 3 * (u 0 * 1)) (uPhi 1) :=
      (((hasDerivAt_id (uPhi 1)).const_mul (u 0)).const_add (uPhi 0 * u 1)).const_mul (u 3)
    have hbr := (hb1.sub_const (u 2 * (uZ 0 * u 1 + u 0 * uZ 1))).add hb2
    simpa using (hbr.const_mul (lam * R1' (u 0 * u 1))).add_const (R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
  have hdiv : HasDerivAt (fun w ↦ R2OmegaBar (u 0) (u 1) * w)
      (R2OmegaBar (u 0) (u 1) * 1) (uPhi 1) :=
    (hasDerivAt_id (uPhi 1)).const_mul (R2OmegaBar (u 0) (u 1))
  have htot := ((ht1.add (ht4.add ht7)).add_const
    (a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
        glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
      a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
        glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
      a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
      a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
      a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
      V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
      (R2Omega (u 0) (u 1) * uPhi 0 + R3Omega (u 0) (u 1) * uZ 0 +
        R3OmegaBar (u 0) (u 1) * uZ 1))).add (hI1.add hdiv)
  have hfn : (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u (Function.update uPhi 1 w) uZ) =
      fun w ↦
        (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
            glCovDerivBarPhi h e c (u 1) w (u 2) / (2 * m) +
          (a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
              glCovDerivBarPhi h e c (u 1) w (u 2) / (2 * m) +
            a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) w (u 2) / (2 * m)) +
          (a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
              glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
              glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
            a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
            a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) (uZ 1) (u 3) / (2 * m) +
            V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
            (R2Omega (u 0) (u 1) * uPhi 0 + R3Omega (u 0) (u 1) * uZ 0 +
              R3OmegaBar (u 0) (u 1) * uZ 1))) +
        ((lam * R1' (u 0 * u 1) *
            (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * w) -
              u 2 * (uZ 0 * u 1 + u 0 * uZ 1) + u 3 * (uPhi 0 * u 1 + u 0 * w)) +
          R1 (u 0 * u 1) * (uZ 2 - uPhi 3)) +
        R2OmegaBar (u 0) (u 1) * w) := by
    ext w
    simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]
    ring
  have htot' : HasDerivAt (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u (Function.update uPhi 1 w) uZ)
      (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) * (Complex.I * h) / (2 * m) +
        (a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) * (Complex.I * h) / (2 * m) +
          a7 (u 0) (u 1) * (Complex.I * h) / (2 * m)) +
        (lam * R1' (u 0 * u 1) * (Complex.I * (-(uZ 0 * 1)) - 0 + u 3 * (u 0 * 1)) +
          R2OmegaBar (u 0) (u 1) * 1)) (uPhi 1) := by
    convert htot using 1
  rw [multiJetPartialPhi_def, htot'.deriv]
  field_simp
  ring

/-- Derivative `\partial \tilde{\mathcal{L}} / \partial \omega*_{,z}`. -/
theorem multiJetPartialZ_gaugedCurvedGLLagrangian_one
    {h e c m c1 lam : ℂ} (hm : m ≠ 0)
    (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) :
    multiJetPartialZ
      (gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar) q u uPhi uZ 1 =
    Complex.I * a2 q * h * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
      Complex.I * a3 q * h * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
      Complex.I * a8 (u 0) (u 1) * h / (2 * m) +
      lam * R1' (u 0 * u 1) * (Complex.I * uPhi 0 - u 2 * u 0) +
      R3OmegaBar (u 0) (u 1) := by
  have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  have hd_covBarZ : HasDerivAt (fun w ↦ glCovDerivBarZ h e c (u 1) w (u 3))
      (Complex.I * h) (uZ 1) := by
    have h1 := ((hasDerivAt_id (uZ 1)).const_mul (Complex.I * h)).sub_const
      (e * u 3 * u 1 / c)
    convert h1 using 1
    · ext w; simp
    · ring
  have ht2 : HasDerivAt (fun w ↦ a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
      glCovDerivBarZ h e c (u 1) w (u 3) / (2 * m))
      ((a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3)) * (Complex.I * h) / (2 * m)) (uZ 1) :=
    (hd_covBarZ.const_mul _).div_const (2 * m)
  have ht3 : HasDerivAt (fun w ↦ a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
      glCovDerivBarZ h e c (u 1) w (u 3) / (2 * m))
      ((a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2)) * (Complex.I * h) / (2 * m)) (uZ 1) :=
    (hd_covBarZ.const_mul _).div_const (2 * m)
  have ht8 : HasDerivAt (fun w ↦ a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) w (u 3) / (2 * m))
      (a8 (u 0) (u 1) * (Complex.I * h) / (2 * m)) (uZ 1) :=
    (hd_covBarZ.const_mul _).div_const (2 * m)
  have hI1 : HasDerivAt (fun w ↦ lam * R1' (u 0 * u 1) *
      (Complex.I * (uPhi 0 * w - uZ 0 * uPhi 1) -
        u 2 * (uZ 0 * u 1 + u 0 * w) + u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
      R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
      (lam * R1' (u 0 * u 1) * (Complex.I * (uPhi 0 * 1) - u 2 * (u 0 * 1) + 0))
      (uZ 1) := by
    have hb1 : HasDerivAt (fun w ↦ Complex.I * (uPhi 0 * w - uZ 0 * uPhi 1))
        (Complex.I * (uPhi 0 * 1)) (uZ 1) :=
      (((hasDerivAt_id (uZ 1)).const_mul (uPhi 0)).sub_const (uZ 0 * uPhi 1)).const_mul Complex.I
    have hb2 : HasDerivAt (fun w ↦ u 2 * (uZ 0 * u 1 + u 0 * w))
        (u 2 * (u 0 * 1)) (uZ 1) :=
      (((hasDerivAt_id (uZ 1)).const_mul (u 0)).const_add (uZ 0 * u 1)).const_mul (u 2)
    have hbr := (hb1.sub hb2).add_const (u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1))
    simpa using (hbr.const_mul (lam * R1' (u 0 * u 1))).add_const (R1 (u 0 * u 1) * (uZ 2 - uPhi 3))
  have hdiv : HasDerivAt (fun w ↦ R3OmegaBar (u 0) (u 1) * w)
      (R3OmegaBar (u 0) (u 1) * 1) (uZ 1) :=
    (hasDerivAt_id (uZ 1)).const_mul (R3OmegaBar (u 0) (u 1))
  have htot := ((ht2.add (ht3.add ht8)).add_const
    (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
        glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
      a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
        glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
      a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
      a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
      a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
      V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
      (R2Omega (u 0) (u 1) * uPhi 0 + R2OmegaBar (u 0) (u 1) * uPhi 1 +
        R3Omega (u 0) (u 1) * uZ 0))).add (hI1.add hdiv)
  have hfn : (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi (Function.update uZ 1 w)) =
      fun w ↦
        (a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
            glCovDerivBarZ h e c (u 1) w (u 3) / (2 * m) +
          (a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
              glCovDerivBarZ h e c (u 1) w (u 3) / (2 * m) +
            a8 (u 0) (u 1) * glCovDerivBarZ h e c (u 1) w (u 3) / (2 * m)) +
          (a1 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) *
              glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            a4 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) *
              glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            a5 (u 0) (u 1) * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) / (2 * m) +
            a6 (u 0) (u 1) * glCovDerivZ h e c (u 0) (uZ 0) (u 3) / (2 * m) +
            a7 (u 0) (u 1) * glCovDerivBarPhi h e c (u 1) (uPhi 1) (u 2) / (2 * m) +
            V (u 0) (u 1) + c1 * (uZ 2 - uPhi 3) ^ 2 +
            (R2Omega (u 0) (u 1) * uPhi 0 + R2OmegaBar (u 0) (u 1) * uPhi 1 +
              R3Omega (u 0) (u 1) * uZ 0))) +
        ((lam * R1' (u 0 * u 1) *
            (Complex.I * (uPhi 0 * w - uZ 0 * uPhi 1) -
              u 2 * (uZ 0 * u 1 + u 0 * w) + u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
          R1 (u 0 * u 1) * (uZ 2 - uPhi 3)) +
        R3OmegaBar (u 0) (u 1) * w) := by
    ext w
    simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]
    ring
  have htot' : HasDerivAt (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi (Function.update uZ 1 w))
      (a2 q * glCovDerivZ h e c (u 0) (uZ 0) (u 3) * (Complex.I * h) / (2 * m) +
        (a3 q * glCovDerivPhi h e c (u 0) (uPhi 0) (u 2) * (Complex.I * h) / (2 * m) +
          a8 (u 0) (u 1) * (Complex.I * h) / (2 * m)) +
        (lam * R1' (u 0 * u 1) * (Complex.I * (uPhi 0 * 1) - u 2 * (u 0 * 1) + 0) +
          R3OmegaBar (u 0) (u 1) * 1)) (uZ 1) := by
    convert htot using 1
  rw [multiJetPartialZ_def, htot'.deriv]
  field_simp
  ring

private noncomputable def gaugedCurvedGLNonFlux
    (h e c m lam : ℂ) (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) : ℂ :=
  curvedGLLagrangian h e c m 0 a1 a2 a3 a4 a5 a6 a7 a8 V q u uPhi uZ +
    lam * R1' (u 0 * u 1) *
      (Complex.I * (uPhi 0 * uZ 1 - uZ 0 * uPhi 1) -
        u 2 * (uZ 0 * u 1 + u 0 * uZ 1) + u 3 * (uPhi 0 * u 1 + u 0 * uPhi 1)) +
    divergentInvariantGL R2Omega R2OmegaBar R3Omega R3OmegaBar u uPhi uZ

/-- Derivative `\partial \tilde{\mathcal{L}} / \partial A_{\phi,z}`. -/
theorem multiJetPartialZ_gaugedCurvedGLLagrangian_two
    (h e c m c1 lam : ℂ) (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) :
    multiJetPartialZ
      (gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar) q u uPhi uZ 2 =
    -2 * c1 * (uPhi 3 - uZ 2) + R1 (u 0 * u 1) := by
  have hd1 : HasDerivAt (fun w : ℂ ↦ c1 * (w - uPhi 3) ^ 2)
      (c1 * (2 * (uZ 2 - uPhi 3) ^ 1 * 1)) (uZ 2) :=
    (((hasDerivAt_id (uZ 2)).sub_const (uPhi 3)).pow 2).const_mul c1
  have hd2 : HasDerivAt (fun w : ℂ ↦ R1 (u 0 * u 1) * (w - uPhi 3))
      (R1 (u 0 * u 1) * 1) (uZ 2) :=
    ((hasDerivAt_id (uZ 2)).sub_const (uPhi 3)).const_mul (R1 (u 0 * u 1))
  have hfn : (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi (Function.update uZ 2 w)) =
      fun w ↦ (c1 * (w - uPhi 3) ^ 2 + R1 (u 0 * u 1) * (w - uPhi 3)) +
        gaugedCurvedGLNonFlux h e c m lam a1 a2 a3 a4 a5 a6 a7 a8 V
          R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi uZ := by
    ext w
    simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def, gaugedCurvedGLNonFlux]
    ring
  have htot' : HasDerivAt (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi (Function.update uZ 2 w))
      (c1 * (2 * (uZ 2 - uPhi 3) ^ 1 * 1) + R1 (u 0 * u 1) * 1) (uZ 2) := by
    convert (hd1.add hd2).add_const _ using 1; exact hfn
  rw [multiJetPartialZ_def, htot'.deriv]
  ring

/-- Derivative `\partial \tilde{\mathcal{L}} / \partial A_{z,\phi}`:
exact derivative equals `2 c₁ (A_{z,φ} - A_{φ,z}) - R₁(ω ω*)` (notice the `-R₁` sign relative
to the paper's `+R₁` in `\label{dolneI_A2}`). -/
theorem multiJetPartialPhi_gaugedCurvedGLLagrangian_three
    (h e c m c1 lam : ℂ) (a1 a2 a3 a4 : ℝ × ℝ → ℂ) (a5 a6 a7 a8 V : ℂ → ℂ → ℂ)
    (R1 R1' : ℂ → ℂ) (R2Omega R2OmegaBar R3Omega R3OmegaBar : ℂ → ℂ → ℂ)
    (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ) :
    multiJetPartialPhi
      (gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
        R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar) q u uPhi uZ 3 =
    2 * c1 * (uPhi 3 - uZ 2) - R1 (u 0 * u 1) := by
  have hd1 : HasDerivAt (fun w : ℂ ↦ c1 * (uZ 2 - w) ^ 2)
      (c1 * (2 * (uZ 2 - uPhi 3) ^ 1 * (-1))) (uPhi 3) :=
    (((hasDerivAt_id (uPhi 3)).const_sub (uZ 2)).pow 2).const_mul c1
  have hd2 : HasDerivAt (fun w : ℂ ↦ R1 (u 0 * u 1) * (uZ 2 - w))
      (R1 (u 0 * u 1) * (-1)) (uPhi 3) :=
    ((hasDerivAt_id (uPhi 3)).const_sub (uZ 2)).const_mul (R1 (u 0 * u 1))
  have hfn : (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u (Function.update uPhi 3 w) uZ) =
      fun w ↦ (c1 * (uZ 2 - w) ^ 2 + R1 (u 0 * u 1) * (uZ 2 - w)) +
        gaugedCurvedGLNonFlux h e c m lam a1 a2 a3 a4 a5 a6 a7 a8 V
          R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u uPhi uZ := by
    ext w
    simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def, gaugedCurvedGLNonFlux]
    ring
  have htot' : HasDerivAt (fun w ↦ gaugedCurvedGLLagrangian h e c m c1 lam a1 a2 a3 a4 a5 a6 a7 a8 V
      R1 R1' R2Omega R2OmegaBar R3Omega R3OmegaBar q u (Function.update uPhi 3 w) uZ)
      (c1 * (2 * (uZ 2 - uPhi 3) ^ 1 * (-1)) + R1 (u 0 * u 1) * (-1)) (uPhi 3) := by
    convert (hd1.add hd2).add_const _ using 1; exact hfn
  rw [multiJetPartialPhi_def, htot'.deriv]
  ring

end CurvedGLJetPartials

/-! ### 3. Euler–Lagrange Vanishing of Constant-Coefficient Divergent Invariants -/

section DivergentInvariantEL

/-- When `R₂, R₃` have constant first partial derivatives `(c2O, c2OB, c3O, c3OB)`,
`divergentInvariantGL` identically satisfies all four 2D Euler–Lagrange equations for every field
configuration `(ω, ω*, A_φ, A_z)`. -/
theorem multiEulerLagrange2D_divergentInvariantGL_const_eq_zero
    (c2O c2OB c3O c3OB : ℂ) (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (i : Fin 4) (p : ℝ × ℝ) :
    multiEulerLagrange2D
      (fun _ u uPhi uZ ↦
        divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB) (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB)
          u uPhi uZ)
      omega omegaBar APhi AZ i p = 0 := by
  have hu : ∀ q u uPhi uZ,
      multiJetPartialU
        (fun _ u uPhi uZ ↦
          divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB) (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB)
            u uPhi uZ) q u uPhi uZ i = 0 := by
    intro q u uPhi uZ
    rw [multiJetPartialU_def]
    have hfn : (fun w ↦ divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB)
        (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB) (Function.update u i w) uPhi uZ) =
        fun _ ↦ c2O * uPhi 0 + c2OB * uPhi 1 + c3O * uZ 0 + c3OB * uZ 1 := by
      ext w; simp
    rw [hfn]; simp
  have hp : ∀ q u uPhi uZ,
      multiJetPartialPhi
        (fun _ u uPhi uZ ↦
          divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB) (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB)
            u uPhi uZ) q u uPhi uZ i =
      if i = 0 then c2O else if i = 1 then c2OB else 0 := by
    intro q u uPhi uZ
    rw [multiJetPartialPhi_def]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hfn : (fun w ↦ divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB)
          (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB) u (Function.update uPhi 0 w) uZ) =
          fun w ↦ c2O * w + (c2OB * uPhi 1 + c3O * uZ 0 + c3OB * uZ 1) := by
        ext w; simp; ring
      have hd := (((hasDerivAt_id (uPhi 0)).const_mul c2O).add_const
        (c2OB * uPhi 1 + c3O * uZ 0 + c3OB * uZ 1)).deriv
      rw [hfn]; exact hd.trans (by simp)
    · have hfn : (fun w ↦ divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB)
          (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB) u (Function.update uPhi 1 w) uZ) =
          fun w ↦ c2OB * w + (c2O * uPhi 0 + c3O * uZ 0 + c3OB * uZ 1) := by
        ext w; simp; ring
      have hd := (((hasDerivAt_id (uPhi 1)).const_mul c2OB).add_const
        (c2O * uPhi 0 + c3O * uZ 0 + c3OB * uZ 1)).deriv
      rw [hfn]; exact hd.trans (by simp)
    · have h2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
      have hfn : (fun w ↦ divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB)
          (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB) u (Function.update uPhi 2 w) uZ) =
          fun _ ↦ c2O * uPhi 0 + c2OB * uPhi 1 + c3O * uZ 0 + c3OB * uZ 1 := by
        ext w; simp
      rw [h2, hfn]; simp
    · have h3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
      have hfn : (fun w ↦ divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB)
          (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB) u (Function.update uPhi 3 w) uZ) =
          fun _ ↦ c2O * uPhi 0 + c2OB * uPhi 1 + c3O * uZ 0 + c3OB * uZ 1 := by
        ext w; simp
      rw [h3, hfn]; simp
  have hz : ∀ q u uPhi uZ,
      multiJetPartialZ
        (fun _ u uPhi uZ ↦
          divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB) (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB)
            u uPhi uZ) q u uPhi uZ i =
      if i = 0 then c3O else if i = 1 then c3OB else 0 := by
    intro q u uPhi uZ
    rw [multiJetPartialZ_def]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hfn : (fun w ↦ divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB)
          (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB) u uPhi (Function.update uZ 0 w)) =
          fun w ↦ c3O * w + (c2O * uPhi 0 + c2OB * uPhi 1 + c3OB * uZ 1) := by
        ext w; simp; ring
      have hd := (((hasDerivAt_id (uZ 0)).const_mul c3O).add_const
        (c2O * uPhi 0 + c2OB * uPhi 1 + c3OB * uZ 1)).deriv
      rw [hfn]; exact hd.trans (by simp)
    · have hfn : (fun w ↦ divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB)
          (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB) u uPhi (Function.update uZ 1 w)) =
          fun w ↦ c3OB * w + (c2O * uPhi 0 + c2OB * uPhi 1 + c3O * uZ 0) := by
        ext w; simp; ring
      have hd := (((hasDerivAt_id (uZ 1)).const_mul c3OB).add_const
        (c2O * uPhi 0 + c2OB * uPhi 1 + c3O * uZ 0)).deriv
      rw [hfn]; exact hd.trans (by simp)
    · have h2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
      have hfn : (fun w ↦ divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB)
          (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB) u uPhi (Function.update uZ 2 w)) =
          fun _ ↦ c2O * uPhi 0 + c2OB * uPhi 1 + c3O * uZ 0 + c3OB * uZ 1 := by
        ext w; simp
      rw [h2, hfn]; simp
    · have h3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
      have hfn : (fun w ↦ divergentInvariantGL (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB)
          (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB) u uPhi (Function.update uZ 3 w)) =
          fun _ ↦ c2O * uPhi 0 + c2OB * uPhi 1 + c3O * uZ 0 + c3OB * uZ 1 := by
        ext w; simp
      rw [h3, hfn]; simp
  rw [multiEulerLagrange2D_def, hu]
  simp only [hp, hz, partialPhi_def, partialZ_def, deriv_const']
  ring

end DivergentInvariantEL

end Papers.arxiv_2308_09172

end
