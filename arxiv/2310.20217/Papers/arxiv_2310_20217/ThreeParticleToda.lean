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
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Particle Periodic Toda Lattice with Balanced Loss-Gain

Formalization of Section III ("Periodic Toda lattice with three particles", Eqs. (10)–(14)) of
Supriyo Ghosh and Pijush K. Ghosh, *Quantum Integrability and Chaos in periodic Toda Lattice with
Balanced Loss-Gain* (`arXiv:2310.20217v1`).

## Main Results

- **Classical Hamiltonian & Equations of Motion (Eqs. 10–11, `toda.tex:347-366`)**:
  `threeParticleHam` and `threeParticle_hamiltons_equations`, deriving the three second-order
  equations of motion with balanced loss-gain (`γ + 0 + (-γ) = 0`) and velocity-mediated coupling.
- **Orthogonal Jacobi Coordinate Transformation (Eqs. 12–13, `toda.tex:376-395`)**:
  `jacobiMatrix`, `jacobiMatrix_mem_orthogonalGroup`, `threeParticleHam_eq_jacobi`, and
  `threeParticleHamJacobi_not_nonneg` (non-positive-definiteness even for `a / b < 0`).
- **Quantization & Conserved Momentum Commutativity (Eq. 14, `toda.tex:402-409`)**:
  `quantumThreeParticleHam`, `quantumThreeParticleMomentum`, and `quantumThreeParticle_commute`
  proving $[\widehat{H}, \widehat{\Pi}] = 0$ on $C^3$ wavefunctions under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_20217

open scoped Matrix

/-! ### 1. Classical Three-Particle Hamiltonian and Equations of Motion (Eqs. 10–11) -/

/-- First generalized momentum $\Pi_1 = p_1 + \frac{\gamma}{4}(q_2 + q_3)$ (Eq. 11). -/
def genMom1 (γ _q₁ q₂ q₃ p₁ : ℝ) : ℝ :=
  p₁ + (γ / 4) * (q₂ + q₃)

/-- Definitional unfolding of `genMom1`. -/
theorem genMom1_def (γ q₁ q₂ q₃ p₁ : ℝ) :
    genMom1 γ q₁ q₂ q₃ p₁ = p₁ + (γ / 4) * (q₂ + q₃) := by
  dsimp [genMom1]

/-- Second generalized momentum $\Pi_2 = p_2 - \frac{\gamma}{4}(q_1 - q_3)$ (Eq. 11). -/
def genMom2 (γ q₁ _q₂ q₃ p₂ : ℝ) : ℝ :=
  p₂ - (γ / 4) * (q₁ - q₃)

/-- Definitional unfolding of `genMom2`. -/
theorem genMom2_def (γ q₁ q₂ q₃ p₂ : ℝ) :
    genMom2 γ q₁ q₂ q₃ p₂ = p₂ - (γ / 4) * (q₁ - q₃) := by
  dsimp [genMom2]

/-- Third generalized momentum $\Pi_3 = p_3 - \frac{\gamma}{4}(q_1 + q_2)$ (Eq. 11). -/
def genMom3 (γ q₁ q₂ _q₃ p₃ : ℝ) : ℝ :=
  p₃ - (γ / 4) * (q₁ + q₂)

/-- Definitional unfolding of `genMom3`. -/
theorem genMom3_def (γ q₁ q₂ q₃ p₃ : ℝ) :
    genMom3 γ q₁ q₂ q₃ p₃ = p₃ - (γ / 4) * (q₁ + q₂) := by
  dsimp [genMom3]

/-- Three-particle periodic Toda Hamiltonian with balanced loss-gain and velocity-mediated
coupling (Eq. 10). -/
def threeParticleHam (a b γ q₁ q₂ q₃ p₁ p₂ p₃ : ℝ) : ℝ :=
  let pi1 := genMom1 γ q₁ q₂ q₃ p₁
  let pi2 := genMom2 γ q₁ q₂ q₃ p₂
  let pi3 := genMom3 γ q₁ q₂ q₃ p₃
  pi1 * pi2 + pi1 * pi3 + pi2 * pi3 +
    (a / b) * (1 - Real.exp (b * (q₂ - q₁)) - Real.exp (b * (q₃ - q₂)) - Real.exp (b * (q₁ - q₃)))

/-- Definitional unfolding of `threeParticleHam`. -/
theorem threeParticleHam_def (a b γ q₁ q₂ q₃ p₁ p₂ p₃ : ℝ) :
    threeParticleHam a b γ q₁ q₂ q₃ p₁ p₂ p₃ =
      genMom1 γ q₁ q₂ q₃ p₁ * genMom2 γ q₁ q₂ q₃ p₂ +
        genMom1 γ q₁ q₂ q₃ p₁ * genMom3 γ q₁ q₂ q₃ p₃ +
        genMom2 γ q₁ q₂ q₃ p₂ * genMom3 γ q₁ q₂ q₃ p₃ +
        (a / b) * (1 - Real.exp (b * (q₂ - q₁)) -
          Real.exp (b * (q₃ - q₂)) - Real.exp (b * (q₁ - q₃))) := by
  dsimp [threeParticleHam]

private theorem partial_p1_threeParticleHam (a b γ q₁ q₂ q₃ p₁ p₂ p₃ : ℝ) :
    deriv (fun x ↦ threeParticleHam a b γ q₁ q₂ q₃ x p₂ p₃) p₁ =
      p₂ + p₃ - (γ / 4) * (2 * q₁ + q₂ - q₃) := by
  have hd : HasDerivAt (fun x ↦ threeParticleHam a b γ q₁ q₂ q₃ x p₂ p₃)
      (genMom2 γ q₁ q₂ q₃ p₂ + genMom3 γ q₁ q₂ q₃ p₃) p₁ := by
    dsimp only [threeParticleHam, genMom1]
    have h1 : HasDerivAt (fun x ↦ x + (γ / 4) * (q₂ + q₃)) 1 p₁ :=
      ((hasDerivAt_id p₁).add (hasDerivAt_const p₁ _)).congr_deriv (by ring)
    have hm := ((h1.mul_const (genMom2 γ q₁ q₂ q₃ p₂)).add
      (h1.mul_const (genMom3 γ q₁ q₂ q₃ p₃))).add
      (hasDerivAt_const p₁ (genMom2 γ q₁ q₂ q₃ p₂ * genMom3 γ q₁ q₂ q₃ p₃))
    exact (hm.add (hasDerivAt_const p₁ ((a / b) * (1 - Real.exp (b * (q₂ - q₁)) -
      Real.exp (b * (q₃ - q₂)) - Real.exp (b * (q₁ - q₃)))))).congr_deriv (by ring)
  rw [hd.deriv, genMom2_def, genMom3_def]; ring

private theorem partial_p2_threeParticleHam (a b γ q₁ q₂ q₃ p₁ p₂ p₃ : ℝ) :
    deriv (fun x ↦ threeParticleHam a b γ q₁ q₂ q₃ p₁ x p₃) p₂ =
      p₁ + p₃ - (γ / 4) * (q₁ - q₃) := by
  have hd : HasDerivAt (fun x ↦ threeParticleHam a b γ q₁ q₂ q₃ p₁ x p₃)
      (genMom1 γ q₁ q₂ q₃ p₁ + genMom3 γ q₁ q₂ q₃ p₃) p₂ := by
    dsimp only [threeParticleHam, genMom2]
    have h2 : HasDerivAt (fun x ↦ x - (γ / 4) * (q₁ - q₃)) 1 p₂ :=
      ((hasDerivAt_id p₂).sub (hasDerivAt_const p₂ _)).congr_deriv (by ring)
    have hm := (((hasDerivAt_const p₂ (genMom1 γ q₁ q₂ q₃ p₁)).mul h2).add
      (hasDerivAt_const p₂ (genMom1 γ q₁ q₂ q₃ p₁ * genMom3 γ q₁ q₂ q₃ p₃))).add
      (h2.mul_const (genMom3 γ q₁ q₂ q₃ p₃))
    exact (hm.add (hasDerivAt_const p₂ _)).congr_deriv (by ring)
  rw [hd.deriv, genMom1_def, genMom3_def]; ring

private theorem partial_p3_threeParticleHam (a b γ q₁ q₂ q₃ p₁ p₂ p₃ : ℝ) :
    deriv (fun x ↦ threeParticleHam a b γ q₁ q₂ q₃ p₁ p₂ x) p₃ =
      p₁ + p₂ - (γ / 4) * (q₁ - q₂ - 2 * q₃) := by
  have hd : HasDerivAt (fun x ↦ threeParticleHam a b γ q₁ q₂ q₃ p₁ p₂ x)
      (genMom1 γ q₁ q₂ q₃ p₁ + genMom2 γ q₁ q₂ q₃ p₂) p₃ := by
    dsimp only [threeParticleHam, genMom3]
    have h3 : HasDerivAt (fun x ↦ x - (γ / 4) * (q₁ + q₂)) 1 p₃ :=
      ((hasDerivAt_id p₃).sub (hasDerivAt_const p₃ _)).congr_deriv (by ring)
    have hm := ((hasDerivAt_const p₃ (genMom1 γ q₁ q₂ q₃ p₁ * genMom2 γ q₁ q₂ q₃ p₂)).add
      ((hasDerivAt_const p₃ (genMom1 γ q₁ q₂ q₃ p₁)).mul h3)).add
      ((hasDerivAt_const p₃ (genMom2 γ q₁ q₂ q₃ p₂)).mul h3)
    exact (hm.add (hasDerivAt_const p₃ _)).congr_deriv (by ring)
  rw [hd.deriv, genMom1_def, genMom2_def]; ring

private theorem hasDerivAt_exp_affine (b c d x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (b * (c * t + d))) (b * c * Real.exp (b * (c * x + d))) x := by
  have h1 : HasDerivAt (fun t ↦ b * (c * t + d)) (b * c) x :=
    (((hasDerivAt_id x).const_mul c).add (hasDerivAt_const x d)).const_mul b |>.congr_deriv
      (by ring)
  exact ((Real.hasDerivAt_exp _).comp x h1).congr_deriv (by ring)

private theorem partial_q1_threeParticleHam (a b γ q₁ q₂ q₃ p₁ p₂ p₃ : ℝ) :
    deriv (fun x ↦ threeParticleHam a b γ x q₂ q₃ p₁ p₂ p₃) q₁ =
      -(γ / 4) * (genMom1 γ q₁ q₂ q₃ p₁ + genMom3 γ q₁ q₂ q₃ p₃) -
        (γ / 4) * (genMom1 γ q₁ q₂ q₃ p₁ + genMom2 γ q₁ q₂ q₃ p₂) +
        a * (Real.exp (b * (q₂ - q₁)) - Real.exp (b * (q₁ - q₃))) := by
  have hpi2 : HasDerivAt (fun x ↦ genMom2 γ x q₂ q₃ p₂) (-(γ / 4)) q₁ := by
    dsimp only [genMom2]
    exact ((hasDerivAt_const q₁ p₂).sub
      (((hasDerivAt_id q₁).sub (hasDerivAt_const q₁ q₃)).const_mul (γ / 4))).congr_deriv (by ring)
  have hpi3 : HasDerivAt (fun x ↦ genMom3 γ x q₂ q₃ p₃) (-(γ / 4)) q₁ := by
    dsimp only [genMom3]
    exact ((hasDerivAt_const q₁ p₃).sub
      (((hasDerivAt_id q₁).add (hasDerivAt_const q₁ q₂)).const_mul (γ / 4))).congr_deriv (by ring)
  have he1 : HasDerivAt (fun x ↦ Real.exp (b * (q₂ - x))) (-b * Real.exp (b * (q₂ - q₁))) q₁ := by
    simpa [sub_eq_add_neg, neg_add_eq_sub, add_comm] using hasDerivAt_exp_affine b (-1) q₂ q₁
  have he3 : HasDerivAt (fun x ↦ Real.exp (b * (x - q₃))) (b * Real.exp (b * (q₁ - q₃))) q₁ := by
    simpa [sub_eq_add_neg] using hasDerivAt_exp_affine b 1 (-q₃) q₁
  have hV : HasDerivAt (fun x ↦ (a / b) * (1 - Real.exp (b * (q₂ - x)) -
      Real.exp (b * (q₃ - q₂)) - Real.exp (b * (x - q₃))))
      ((a / b) * (b * Real.exp (b * (q₂ - q₁)) - b * Real.exp (b * (q₁ - q₃)))) q₁ :=
    ((((((hasDerivAt_const q₁ 1).sub he1).sub (hasDerivAt_const q₁ _)).sub he3).const_mul
      (a / b))).congr_deriv (by ring)
  have hd : HasDerivAt (fun x ↦ threeParticleHam a b γ x q₂ q₃ p₁ p₂ p₃)
      (-(γ / 4) * (genMom1 γ q₁ q₂ q₃ p₁ + genMom3 γ q₁ q₂ q₃ p₃) -
        (γ / 4) * (genMom1 γ q₁ q₂ q₃ p₁ + genMom2 γ q₁ q₂ q₃ p₂) +
        (a / b) * (b * Real.exp (b * (q₂ - q₁)) - b * Real.exp (b * (q₁ - q₃)))) q₁ := by
    dsimp only [threeParticleHam]
    exact (((((hasDerivAt_const q₁ _).mul hpi2).add ((hasDerivAt_const q₁ _).mul hpi3)).add
      (hpi2.mul hpi3)).add hV).congr_deriv (by ring)
  rw [hd.deriv]
  by_cases hb : b = 0
  · subst hb; simp only [zero_mul, Real.exp_zero]; ring
  · field_simp [hb]

private theorem partial_q2_threeParticleHam (a b γ q₁ q₂ q₃ p₁ p₂ p₃ : ℝ) :
    deriv (fun x ↦ threeParticleHam a b γ q₁ x q₃ p₁ p₂ p₃) q₂ =
      (γ / 4) * (genMom2 γ q₁ q₂ q₃ p₂ + genMom3 γ q₁ q₂ q₃ p₃) -
        (γ / 4) * (genMom1 γ q₁ q₂ q₃ p₁ + genMom2 γ q₁ q₂ q₃ p₂) +
        a * (Real.exp (b * (q₃ - q₂)) - Real.exp (b * (q₂ - q₁))) := by
  have hpi1 : HasDerivAt (fun x ↦ genMom1 γ q₁ x q₃ p₁) (γ / 4) q₂ := by
    dsimp only [genMom1]
    exact ((hasDerivAt_const q₂ p₁).add
      (((hasDerivAt_id q₂).add (hasDerivAt_const q₂ q₃)).const_mul (γ / 4))).congr_deriv (by ring)
  have hpi3 : HasDerivAt (fun x ↦ genMom3 γ q₁ x q₃ p₃) (-(γ / 4)) q₂ := by
    dsimp only [genMom3]
    exact ((hasDerivAt_const q₂ p₃).sub
      (((hasDerivAt_const q₂ q₁).add (hasDerivAt_id q₂)).const_mul (γ / 4))).congr_deriv (by ring)
  have he1 : HasDerivAt (fun x ↦ Real.exp (b * (x - q₁))) (b * Real.exp (b * (q₂ - q₁))) q₂ := by
    simpa [sub_eq_add_neg] using hasDerivAt_exp_affine b 1 (-q₁) q₂
  have he2 : HasDerivAt (fun x ↦ Real.exp (b * (q₃ - x))) (-b * Real.exp (b * (q₃ - q₂))) q₂ := by
    simpa [sub_eq_add_neg, neg_add_eq_sub, add_comm] using hasDerivAt_exp_affine b (-1) q₃ q₂
  have hV : HasDerivAt (fun x ↦ (a / b) * (1 - Real.exp (b * (x - q₁)) -
      Real.exp (b * (q₃ - x)) - Real.exp (b * (q₁ - q₃))))
      ((a / b) * (b * Real.exp (b * (q₃ - q₂)) - b * Real.exp (b * (q₂ - q₁)))) q₂ :=
    ((((((hasDerivAt_const q₂ 1).sub he1).sub he2).sub (hasDerivAt_const q₂ _)).const_mul
      (a / b))).congr_deriv (by ring)
  have hd : HasDerivAt (fun x ↦ threeParticleHam a b γ q₁ x q₃ p₁ p₂ p₃)
      ((γ / 4) * (genMom2 γ q₁ q₂ q₃ p₂ + genMom3 γ q₁ q₂ q₃ p₃) -
        (γ / 4) * (genMom1 γ q₁ q₂ q₃ p₁ + genMom2 γ q₁ q₂ q₃ p₂) +
        (a / b) * (b * Real.exp (b * (q₃ - q₂)) - b * Real.exp (b * (q₂ - q₁)))) q₂ := by
    dsimp only [threeParticleHam]
    exact ((((hpi1.mul (hasDerivAt_const q₂ (genMom2 γ q₁ q₂ q₃ p₂))).add (hpi1.mul hpi3)).add
      ((hasDerivAt_const q₂ (genMom2 γ q₁ q₂ q₃ p₂)).mul hpi3)).add hV).congr_deriv (by
      rw [genMom1_def, genMom2_def, genMom3_def]; ring)
  rw [hd.deriv]
  by_cases hb : b = 0
  · subst hb; simp only [zero_mul, Real.exp_zero]; ring
  · field_simp [hb]

private theorem partial_q3_threeParticleHam (a b γ q₁ q₂ q₃ p₁ p₂ p₃ : ℝ) :
    deriv (fun x ↦ threeParticleHam a b γ q₁ q₂ x p₁ p₂ p₃) q₃ =
      (γ / 4) * (genMom2 γ q₁ q₂ q₃ p₂ + genMom3 γ q₁ q₂ q₃ p₃) +
        (γ / 4) * (genMom1 γ q₁ q₂ q₃ p₁ + genMom3 γ q₁ q₂ q₃ p₃) +
        a * (Real.exp (b * (q₁ - q₃)) - Real.exp (b * (q₃ - q₂))) := by
  have hpi1 : HasDerivAt (fun x ↦ genMom1 γ q₁ q₂ x p₁) (γ / 4) q₃ := by
    dsimp only [genMom1]
    exact ((hasDerivAt_const q₃ p₁).add
      (((hasDerivAt_const q₃ q₂).add (hasDerivAt_id q₃)).const_mul (γ / 4))).congr_deriv (by ring)
  have hpi2 : HasDerivAt (fun x ↦ genMom2 γ q₁ q₂ x p₂) (γ / 4) q₃ := by
    dsimp only [genMom2]
    exact ((hasDerivAt_const q₃ p₂).sub
      (((hasDerivAt_const q₃ q₁).sub (hasDerivAt_id q₃)).const_mul (γ / 4))).congr_deriv (by ring)
  have he2 : HasDerivAt (fun x ↦ Real.exp (b * (x - q₂))) (b * Real.exp (b * (q₃ - q₂))) q₃ := by
    simpa [sub_eq_add_neg] using hasDerivAt_exp_affine b 1 (-q₂) q₃
  have he3 : HasDerivAt (fun x ↦ Real.exp (b * (q₁ - x))) (-b * Real.exp (b * (q₁ - q₃))) q₃ := by
    simpa [sub_eq_add_neg, neg_add_eq_sub, add_comm] using hasDerivAt_exp_affine b (-1) q₁ q₃
  have hV : HasDerivAt (fun x ↦ (a / b) * (1 - Real.exp (b * (q₂ - q₁)) -
      Real.exp (b * (x - q₂)) - Real.exp (b * (q₁ - x))))
      ((a / b) * (b * Real.exp (b * (q₁ - q₃)) - b * Real.exp (b * (q₃ - q₂)))) q₃ :=
    ((((((hasDerivAt_const q₃ 1).sub (hasDerivAt_const q₃ _)).sub he2).sub he3).const_mul
      (a / b))).congr_deriv (by ring)
  have hd : HasDerivAt (fun x ↦ threeParticleHam a b γ q₁ q₂ x p₁ p₂ p₃)
      ((γ / 4) * (genMom2 γ q₁ q₂ q₃ p₂ + genMom3 γ q₁ q₂ q₃ p₃) +
        (γ / 4) * (genMom1 γ q₁ q₂ q₃ p₁ + genMom3 γ q₁ q₂ q₃ p₃) +
        (a / b) * (b * Real.exp (b * (q₁ - q₃)) - b * Real.exp (b * (q₃ - q₂)))) q₃ := by
    dsimp only [threeParticleHam]
    exact ((((hpi1.mul hpi2).add (hpi1.mul (hasDerivAt_const q₃ (genMom3 γ q₁ q₂ q₃ p₃)))).add
      (hpi2.mul (hasDerivAt_const q₃ (genMom3 γ q₁ q₂ q₃ p₃)))).add hV).congr_deriv (by
      rw [genMom1_def, genMom2_def, genMom3_def]; ring)
  rw [hd.deriv]
  by_cases hb : b = 0
  · subst hb; simp only [zero_mul, Real.exp_zero]; ring
  · field_simp [hb]

/-- **Equations of Motion & Balanced Loss-Gain (`toda.tex:358-365`)**: Any differentiable
phase-space trajectory solving Hamilton's canonical equations for `threeParticleHam` satisfies the
three coupled second-order Toda equations with balanced loss-gain (`+γ` on $q_1$, `0` on $q_2$,
`-γ` on $q_3$, whose diagonal damping trace `γ + 0 + (-γ)` vanishes identically). -/
theorem threeParticle_hamiltons_equations (a b γ : ℝ) (q₁ q₂ q₃ p₁ p₂ p₃ : ℝ → ℝ)
    (hq₁ : Differentiable ℝ q₁) (hq₂ : Differentiable ℝ q₂) (hq₃ : Differentiable ℝ q₃)
    (hp₁ : Differentiable ℝ p₁) (hp₂ : Differentiable ℝ p₂) (hp₃ : Differentiable ℝ p₃)
    (hdotq₁ : ∀ t, deriv q₁ t =
      deriv (fun x ↦ threeParticleHam a b γ (q₁ t) (q₂ t) (q₃ t) x (p₂ t) (p₃ t)) (p₁ t))
    (hdotq₂ : ∀ t, deriv q₂ t =
      deriv (fun x ↦ threeParticleHam a b γ (q₁ t) (q₂ t) (q₃ t) (p₁ t) x (p₃ t)) (p₂ t))
    (hdotq₃ : ∀ t, deriv q₃ t =
      deriv (fun x ↦ threeParticleHam a b γ (q₁ t) (q₂ t) (q₃ t) (p₁ t) (p₂ t) x) (p₃ t))
    (hdotp₁ : ∀ t, deriv p₁ t =
      -deriv (fun x ↦ threeParticleHam a b γ x (q₂ t) (q₃ t) (p₁ t) (p₂ t) (p₃ t)) (q₁ t))
    (hdotp₂ : ∀ t, deriv p₂ t =
      -deriv (fun x ↦ threeParticleHam a b γ (q₁ t) x (q₃ t) (p₁ t) (p₂ t) (p₃ t)) (q₂ t))
    (hdotp₃ : ∀ t, deriv p₃ t =
      -deriv (fun x ↦ threeParticleHam a b γ (q₁ t) (q₂ t) x (p₁ t) (p₂ t) (p₃ t)) (q₃ t))
    (t : ℝ) :
    (deriv (deriv q₁) t + γ * deriv q₁ t + (γ / 2) * (deriv q₂ t - deriv q₃ t) -
      a * (Real.exp (b * (q₂ t - q₁ t)) - Real.exp (b * (q₁ t - q₃ t))) = 0) ∧
    (deriv (deriv q₂) t + (γ / 2) * (deriv q₁ t - deriv q₃ t) -
      a * (Real.exp (b * (q₃ t - q₂ t)) - Real.exp (b * (q₂ t - q₁ t))) = 0) ∧
    (deriv (deriv q₃) t - γ * deriv q₃ t + (γ / 2) * (deriv q₁ t - deriv q₂ t) -
      a * (Real.exp (b * (q₁ t - q₃ t)) - Real.exp (b * (q₃ t - q₂ t))) = 0) ∧
    (γ + 0 + (-γ) = 0) := by
  have hq₁_eq : deriv q₁ = fun s ↦ p₂ s + p₃ s - (γ / 4) * (2 * q₁ s + q₂ s - q₃ s) := by
    ext s; rw [hdotq₁ s, partial_p1_threeParticleHam]
  have hq₂_eq : deriv q₂ = fun s ↦ p₁ s + p₃ s - (γ / 4) * (q₁ s - q₃ s) := by
    ext s; rw [hdotq₂ s, partial_p2_threeParticleHam]
  have hq₃_eq : deriv q₃ = fun s ↦ p₁ s + p₂ s - (γ / 4) * (q₁ s - q₂ s - 2 * q₃ s) := by
    ext s; rw [hdotq₃ s, partial_p3_threeParticleHam]
  have hddq₁ : deriv (deriv q₁) t =
      deriv p₂ t + deriv p₃ t - (γ / 4) * (2 * deriv q₁ t + deriv q₂ t - deriv q₃ t) := by
    have h : HasDerivAt (fun s ↦ p₂ s + p₃ s - (γ / 4) * (2 * q₁ s + q₂ s - q₃ s))
        (deriv p₂ t + deriv p₃ t - (γ / 4) * (2 * deriv q₁ t + deriv q₂ t - deriv q₃ t)) t :=
      ((hp₂ t).hasDerivAt.add (hp₃ t).hasDerivAt).sub
        (((((hq₁ t).hasDerivAt.const_mul 2).add (hq₂ t).hasDerivAt).sub
          (hq₃ t).hasDerivAt).const_mul (γ / 4))
    have hd := congrArg (fun f ↦ deriv f t) hq₁_eq
    exact hd.trans h.deriv
  have hddq₂ : deriv (deriv q₂) t =
      deriv p₁ t + deriv p₃ t - (γ / 4) * (deriv q₁ t - deriv q₃ t) := by
    have h : HasDerivAt (fun s ↦ p₁ s + p₃ s - (γ / 4) * (q₁ s - q₃ s))
        (deriv p₁ t + deriv p₃ t - (γ / 4) * (deriv q₁ t - deriv q₃ t)) t :=
      ((hp₁ t).hasDerivAt.add (hp₃ t).hasDerivAt).sub
        (((hq₁ t).hasDerivAt.sub (hq₃ t).hasDerivAt).const_mul (γ / 4))
    have hd := congrArg (fun f ↦ deriv f t) hq₂_eq
    exact hd.trans h.deriv
  have hddq₃ : deriv (deriv q₃) t =
      deriv p₁ t + deriv p₂ t - (γ / 4) * (deriv q₁ t - deriv q₂ t - 2 * deriv q₃ t) := by
    have h : HasDerivAt (fun s ↦ p₁ s + p₂ s - (γ / 4) * (q₁ s - q₂ s - 2 * q₃ s))
        (deriv p₁ t + deriv p₂ t - (γ / 4) * (deriv q₁ t - deriv q₂ t - 2 * deriv q₃ t)) t :=
      ((hp₁ t).hasDerivAt.add (hp₂ t).hasDerivAt).sub
        ((((hq₁ t).hasDerivAt.sub (hq₂ t).hasDerivAt).sub
          ((hq₃ t).hasDerivAt.const_mul 2)).const_mul (γ / 4))
    have hd := congrArg (fun f ↦ deriv f t) hq₃_eq
    exact hd.trans h.deriv
  have hp₁t := hdotp₁ t; rw [partial_q1_threeParticleHam] at hp₁t
  have hp₂t := hdotp₂ t; rw [partial_q2_threeParticleHam] at hp₂t
  have hp₃t := hdotp₃ t; rw [partial_q3_threeParticleHam] at hp₃t
  have hpi1 : genMom1 γ (q₁ t) (q₂ t) (q₃ t) (p₁ t) + genMom2 γ (q₁ t) (q₂ t) (q₃ t) (p₂ t) =
      deriv q₃ t := by
    rw [congr_fun hq₃_eq t, genMom1_def, genMom2_def]; ring
  have hpi2 : genMom1 γ (q₁ t) (q₂ t) (q₃ t) (p₁ t) + genMom3 γ (q₁ t) (q₂ t) (q₃ t) (p₃ t) =
      deriv q₂ t := by
    rw [congr_fun hq₂_eq t, genMom1_def, genMom3_def]; ring
  have hpi3 : genMom2 γ (q₁ t) (q₂ t) (q₃ t) (p₂ t) + genMom3 γ (q₁ t) (q₂ t) (q₃ t) (p₃ t) =
      deriv q₁ t := by
    rw [congr_fun hq₁_eq t, genMom2_def, genMom3_def]; ring
  rw [hpi1, hpi2] at hp₁t
  rw [hpi3, hpi1] at hp₂t
  rw [hpi3, hpi2] at hp₃t
  refine ⟨?_, ?_, ?_, by ring⟩
  · rw [hddq₁, hp₂t, hp₃t]; ring
  · rw [hddq₂, hp₁t, hp₃t]; ring
  · rw [hddq₃, hp₁t, hp₂t]; ring

/-! ### 2. Orthogonal Jacobi Coordinate Transformation (Eqs. 12–13) -/

/-- Orthogonal $3 \times 3$ Jacobi coordinate matrix transforming $(q_1, q_2, q_3)$ to
$(Q_1, Q_2, Q_3)$ (`toda.tex:377-379`). -/
def jacobiMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0],
    ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -2 / Real.sqrt 6],
    ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]]

/-- Definitional unfolding of `jacobiMatrix`. -/
theorem jacobiMatrix_def :
    jacobiMatrix =
      ![![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0],
        ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -2 / Real.sqrt 6],
        ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]] := by
  dsimp [jacobiMatrix]

/-- Linear Jacobi coordinate map $v \mapsto J v$ (`toda.tex:377-379`). -/
def jacobiTransform (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  jacobiMatrix.mulVec v

/-- Definitional unfolding of `jacobiTransform`. -/
theorem jacobiTransform_def (v : Fin 3 → ℝ) :
    jacobiTransform v = jacobiMatrix.mulVec v := by
  dsimp [jacobiTransform]

private theorem jacobiTransform_coords (x y z : ℝ) :
    jacobiTransform ![x, y, z] 0 = (x - y) / Real.sqrt 2 ∧
      jacobiTransform ![x, y, z] 1 = (x + y - 2 * z) / Real.sqrt 6 ∧
      jacobiTransform ![x, y, z] 2 = (x + y + z) / Real.sqrt 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp [jacobiTransform_def, jacobiMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring

/-- Right orthogonality $J J^T = I_3$ of the Jacobi coordinate matrix. -/
theorem jacobiMatrix_mul_transpose :
    jacobiMatrix * jacobiMatrixᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have hrow0 : ∀ c : Fin 3, jacobiMatrix 0 c = ![1 / Real.sqrt 2, -1 / Real.sqrt 2, 0] c := by
    intro c; fin_cases c <;> rfl
  have hrow1 : ∀ c : Fin 3,
      jacobiMatrix 1 c = ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -2 / Real.sqrt 6] c := by
    intro c; fin_cases c <;> rfl
  have hrow2 : ∀ c : Fin 3,
      jacobiMatrix 2 c = ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] c := by
    intro c; fin_cases c <;> rfl
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs6 : Real.sqrt 6 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.transpose_apply, hrow0, hrow1, hrow2, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    first
    | (rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]; field_simp [hs2, hs3, hs6]; ring)
    | (rw [ite_true]; field_simp [hs2, hs3, hs6]; ring_nf; exact hsq2.symm)
    | (rw [ite_true]; field_simp [hs2, hs3, hs6]; ring_nf; exact hsq6.symm)
    | (rw [ite_true]; field_simp [hs2, hs3, hs6]; ring_nf; exact hsq3.symm)

/-- Left orthogonality $J^T J = I_3$ of the Jacobi coordinate matrix. -/
theorem jacobiMatrix_transpose_mul :
    jacobiMatrixᵀ * jacobiMatrix = 1 :=
  mul_eq_one_comm.mp jacobiMatrix_mul_transpose

/-- The Jacobi coordinate matrix belongs to the real orthogonal group $O(3)$. -/
theorem jacobiMatrix_mem_orthogonalGroup :
    jacobiMatrix ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨jacobiMatrix_transpose_mul, jacobiMatrix_mul_transpose⟩

/-- First modified Jacobi generalized momentum
$\tilde{\Pi}_1 = -P_1 - \frac{\gamma}{4\sqrt{3}}(Q_2 + \sqrt{2} Q_3)$ (Eq. 13). -/
def jacobiGenMom1 (γ _Q₁ Q₂ Q₃ P₁ : ℝ) : ℝ :=
  -P₁ - (γ / (4 * Real.sqrt 3)) * (Q₂ + Real.sqrt 2 * Q₃)

/-- Definitional unfolding of `jacobiGenMom1`. -/
theorem jacobiGenMom1_def (γ Q₁ Q₂ Q₃ P₁ : ℝ) :
    jacobiGenMom1 γ Q₁ Q₂ Q₃ P₁ = -P₁ - (γ / (4 * Real.sqrt 3)) * (Q₂ + Real.sqrt 2 * Q₃) := by
  dsimp [jacobiGenMom1]

/-- Second modified Jacobi generalized momentum
$\tilde{\Pi}_2 = -P_2 + \frac{\gamma}{4\sqrt{3}}(Q_1 - \sqrt{6} Q_3)$ (Eq. 13). -/
def jacobiGenMom2 (γ Q₁ _Q₂ Q₃ P₂ : ℝ) : ℝ :=
  -P₂ + (γ / (4 * Real.sqrt 3)) * (Q₁ - Real.sqrt 6 * Q₃)

/-- Definitional unfolding of `jacobiGenMom2`. -/
theorem jacobiGenMom2_def (γ Q₁ Q₂ Q₃ P₂ : ℝ) :
    jacobiGenMom2 γ Q₁ Q₂ Q₃ P₂ = -P₂ + (γ / (4 * Real.sqrt 3)) * (Q₁ - Real.sqrt 6 * Q₃) := by
  dsimp [jacobiGenMom2]

/-- Third modified Jacobi generalized momentum
$\tilde{\Pi}_3 = 2 P_3 - \frac{\gamma}{\sqrt{6}}(Q_1 + \sqrt{3} Q_2)$ (Eq. 13). -/
def jacobiGenMom3 (γ Q₁ Q₂ _Q₃ P₃ : ℝ) : ℝ :=
  2 * P₃ - (γ / Real.sqrt 6) * (Q₁ + Real.sqrt 3 * Q₂)

/-- Definitional unfolding of `jacobiGenMom3`. -/
theorem jacobiGenMom3_def (γ Q₁ Q₂ Q₃ P₃ : ℝ) :
    jacobiGenMom3 γ Q₁ Q₂ Q₃ P₃ = 2 * P₃ - (γ / Real.sqrt 6) * (Q₁ + Real.sqrt 3 * Q₂) := by
  dsimp [jacobiGenMom3]

/-- Three-particle periodic Toda Hamiltonian rewritten in Jacobi coordinates $(Q_k, P_k)$
(Eq. 12). -/
def threeParticleHamJacobi (a b γ Q₁ Q₂ Q₃ P₁ P₂ P₃ : ℝ) : ℝ :=
  let pi1 := jacobiGenMom1 γ Q₁ Q₂ Q₃ P₁
  let pi2 := jacobiGenMom2 γ Q₁ Q₂ Q₃ P₂
  let pi3 := jacobiGenMom3 γ Q₁ Q₂ Q₃ P₃
  pi3 ^ 2 / 4 - pi1 ^ 2 / 2 - pi2 ^ 2 / 2 -
    (a / b) * (Real.exp (-b * Real.sqrt 2 * Q₁) +
      Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
      Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂)) - 1)

/-- Definitional unfolding of `threeParticleHamJacobi`. -/
theorem threeParticleHamJacobi_def (a b γ Q₁ Q₂ Q₃ P₁ P₂ P₃ : ℝ) :
    threeParticleHamJacobi a b γ Q₁ Q₂ Q₃ P₁ P₂ P₃ =
      jacobiGenMom3 γ Q₁ Q₂ Q₃ P₃ ^ 2 / 4 -
        jacobiGenMom1 γ Q₁ Q₂ Q₃ P₁ ^ 2 / 2 -
        jacobiGenMom2 γ Q₁ Q₂ Q₃ P₂ ^ 2 / 2 -
        (a / b) * (Real.exp (-b * Real.sqrt 2 * Q₁) +
          Real.exp ((b / Real.sqrt 2) * (Q₁ + Real.sqrt 3 * Q₂)) +
          Real.exp ((b / Real.sqrt 2) * (Q₁ - Real.sqrt 3 * Q₂)) - 1) := by
  dsimp [threeParticleHamJacobi]

private theorem sqrt_six_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **Hamiltonian Equivalence in Jacobi Coordinates (Eqs. 12–13)**: Under $(Q_1, Q_2, Q_3) =
J(q_1, q_2, q_3)$ and $(P_1, P_2, P_3) = J(p_1, p_2, p_3)$, `threeParticleHam` equals
`threeParticleHamJacobi`. -/
theorem threeParticleHam_eq_jacobi (a b γ q₁ q₂ q₃ p₁ p₂ p₃ : ℝ) :
    let Q := jacobiTransform ![q₁, q₂, q₃]
    let P := jacobiTransform ![p₁, p₂, p₃]
    threeParticleHam a b γ q₁ q₂ q₃ p₁ p₂ p₃ =
      threeParticleHamJacobi a b γ (Q 0) (Q 1) (Q 2) (P 0) (P 1) (P 2) := by
  dsimp only
  obtain ⟨hQ0, hQ1, hQ2⟩ := jacobiTransform_coords q₁ q₂ q₃
  obtain ⟨hP0, hP1, hP2⟩ := jacobiTransform_coords p₁ p₂ p₃
  rw [threeParticleHam_def, threeParticleHamJacobi_def, hQ0, hQ1, hQ2, hP0, hP1, hP2,
    jacobiGenMom1_def, jacobiGenMom2_def, jacobiGenMom3_def]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he1 : b * (q₂ - q₁) = -b * Real.sqrt 2 * ((q₁ - q₂) / Real.sqrt 2) := by
    field_simp [hs2]; ring
  have he2 : b * (q₃ - q₂) = b / Real.sqrt 2 *
      ((q₁ - q₂) / Real.sqrt 2 - Real.sqrt 3 * ((q₁ + q₂ - 2 * q₃) / Real.sqrt 6)) := by
    rw [sqrt_six_eq]; field_simp [hs2, hs3]; ring_nf; simp only [hsq2]
  have he3 : b * (q₁ - q₃) = b / Real.sqrt 2 *
      ((q₁ - q₂) / Real.sqrt 2 + Real.sqrt 3 * ((q₁ + q₂ - 2 * q₃) / Real.sqrt 6)) := by
    rw [sqrt_six_eq]; field_simp [hs2, hs3]; ring_nf; simp only [hsq2]
  have hpi1 :
      -((p₁ - p₂) / Real.sqrt 2) - γ / (4 * Real.sqrt 3) *
        ((q₁ + q₂ - 2 * q₃) / Real.sqrt 6 + Real.sqrt 2 * ((q₁ + q₂ + q₃) / Real.sqrt 3)) =
      (genMom2 γ q₁ q₂ q₃ p₂ - genMom1 γ q₁ q₂ q₃ p₁) / Real.sqrt 2 := by
    rw [genMom1_def, genMom2_def, sqrt_six_eq]; field_simp [hs2, hs3]; ring_nf
    simp only [hsq2, hsq3]; ring
  have hpi2 :
      -((p₁ + p₂ - 2 * p₃) / Real.sqrt 6) + γ / (4 * Real.sqrt 3) *
        ((q₁ - q₂) / Real.sqrt 2 - Real.sqrt 6 * ((q₁ + q₂ + q₃) / Real.sqrt 3)) =
      (2 * genMom3 γ q₁ q₂ q₃ p₃ - genMom1 γ q₁ q₂ q₃ p₁ - genMom2 γ q₁ q₂ q₃ p₂) /
        Real.sqrt 6 := by
    rw [genMom1_def, genMom2_def, genMom3_def, sqrt_six_eq]; field_simp [hs2, hs3]; ring_nf
    simp only [hsq2]; ring
  have hpi3 :
      2 * ((p₁ + p₂ + p₃) / Real.sqrt 3) - γ / Real.sqrt 6 *
        ((q₁ - q₂) / Real.sqrt 2 + Real.sqrt 3 * ((q₁ + q₂ - 2 * q₃) / Real.sqrt 6)) =
      2 * (genMom1 γ q₁ q₂ q₃ p₁ + genMom2 γ q₁ q₂ q₃ p₂ + genMom3 γ q₁ q₂ q₃ p₃) /
        Real.sqrt 3 := by
    rw [genMom1_def, genMom2_def, genMom3_def, sqrt_six_eq]; field_simp [hs2, hs3]; ring_nf
    simp only [hsq2]; ring
  rw [he1, he2, he3, hpi1, hpi2, hpi3, sqrt_six_eq]
  field_simp [hs2, hs3]; ring_nf; simp only [hsq2, hsq3]; ring

/-- **Non-Positive-Definiteness (`toda.tex:396`)**: Even when $a / b < 0$, the Jacobi Hamiltonian
`threeParticleHamJacobi` takes strictly negative values for suitable $P_1$. -/
theorem threeParticleHamJacobi_not_nonneg (a b γ : ℝ) :
    ∃ P₁ : ℝ, threeParticleHamJacobi a b γ 0 0 0 P₁ 0 0 < 0 := by
  refine ⟨Real.sqrt (4 * |a / b| + 2), ?_⟩
  rw [threeParticleHamJacobi_def, jacobiGenMom1_def, jacobiGenMom2_def, jacobiGenMom3_def]
  have hsq : Real.sqrt (4 * |a / b| + 2) ^ 2 = 4 * |a / b| + 2 :=
    Real.sq_sqrt (by positivity)
  simp only [mul_zero, zero_add, sub_zero, neg_zero, zero_sub,
    zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, neg_sq]
  have hab : -(a / b * 2) ≤ 2 * |a / b| := by linarith [neg_le_abs (a / b)]
  linarith [hsq]

/-! ### 3. Quantization, Conserved Momentum and Commutativity (Eq. 14) -/

/-- Partial derivative $\partial_{Q_1} \psi(Q_1, Q_2, Q_3)$. -/
def partialQ1 (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  deriv (fun x ↦ ψ (x, q.2.1, q.2.2)) q.1

/-- Definitional unfolding of `partialQ1`. -/
theorem partialQ1_def (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    partialQ1 ψ q = deriv (fun x ↦ ψ (x, q.2.1, q.2.2)) q.1 := by
  dsimp [partialQ1]

/-- Partial derivative $\partial_{Q_2} \psi(Q_1, Q_2, Q_3)$. -/
def partialQ2 (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  deriv (fun y ↦ ψ (q.1, y, q.2.2)) q.2.1

/-- Definitional unfolding of `partialQ2`. -/
theorem partialQ2_def (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    partialQ2 ψ q = deriv (fun y ↦ ψ (q.1, y, q.2.2)) q.2.1 := by
  dsimp [partialQ2]

/-- Partial derivative $\partial_{Q_3} \psi(Q_1, Q_2, Q_3)$. -/
def partialQ3 (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  deriv (fun z ↦ ψ (q.1, q.2.1, z)) q.2.2

/-- Definitional unfolding of `partialQ3`. -/
theorem partialQ3_def (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    partialQ3 ψ q = deriv (fun z ↦ ψ (q.1, q.2.1, z)) q.2.2 := by
  dsimp [partialQ3]

/-- Quantized modified generalized momentum operator
$\tilde{\Pi}_1 = i\partial_{Q_1} - \frac{\gamma}{4\sqrt{3}}(Q_2 + \sqrt{2} Q_3)$. -/
def opPiTilde1 (γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  Complex.I * partialQ1 ψ q -
    ((γ / (4 * Real.sqrt 3) * (q.2.1 + Real.sqrt 2 * q.2.2) : ℝ) : ℂ) * ψ q

/-- Definitional unfolding of `opPiTilde1`. -/
theorem opPiTilde1_def (γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    opPiTilde1 γ ψ q =
      Complex.I * partialQ1 ψ q -
        ((γ / (4 * Real.sqrt 3) * (q.2.1 + Real.sqrt 2 * q.2.2) : ℝ) : ℂ) * ψ q := by
  dsimp [opPiTilde1]

/-- Quantized modified generalized momentum operator
$\tilde{\Pi}_2 = i\partial_{Q_2} + \frac{\gamma}{4\sqrt{3}}(Q_1 - \sqrt{6} Q_3)$. -/
def opPiTilde2 (γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  Complex.I * partialQ2 ψ q +
    ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) * ψ q

/-- Definitional unfolding of `opPiTilde2`. -/
theorem opPiTilde2_def (γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    opPiTilde2 γ ψ q =
      Complex.I * partialQ2 ψ q +
        ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) * ψ q := by
  dsimp [opPiTilde2]

/-- Quantized modified generalized momentum operator
$\tilde{\Pi}_3 = -2i\partial_{Q_3} - \frac{\gamma}{\sqrt{6}}(Q_1 + \sqrt{3} Q_2)$. -/
def opPiTilde3 (γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  -2 * Complex.I * partialQ3 ψ q -
    ((γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * ψ q

/-- Definitional unfolding of `opPiTilde3`. -/
theorem opPiTilde3_def (γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    opPiTilde3 γ ψ q =
      -2 * Complex.I * partialQ3 ψ q -
        ((γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * ψ q := by
  dsimp [opPiTilde3]

/-- Quantized three-particle periodic Toda Hamiltonian $\widehat{H}$ in Jacobi coordinates
with $\hbar = 1$ (Eq. 12 quantized). -/
def quantumThreeParticleHam (a b γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  opPiTilde3 γ (opPiTilde3 γ ψ) q / 4 -
    opPiTilde1 γ (opPiTilde1 γ ψ) q / 2 -
    opPiTilde2 γ (opPiTilde2 γ ψ) q / 2 -
    ((a / b * (Real.exp (-b * Real.sqrt 2 * q.1) +
      Real.exp ((b / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) +
      Real.exp ((b / Real.sqrt 2) * (q.1 - Real.sqrt 3 * q.2.1)) - 1) : ℝ) : ℂ) * ψ q

/-- Definitional unfolding of `quantumThreeParticleHam`. -/
theorem quantumThreeParticleHam_def (a b γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    quantumThreeParticleHam a b γ ψ q =
      opPiTilde3 γ (opPiTilde3 γ ψ) q / 4 -
        opPiTilde1 γ (opPiTilde1 γ ψ) q / 2 -
        opPiTilde2 γ (opPiTilde2 γ ψ) q / 2 -
        ((a / b * (Real.exp (-b * Real.sqrt 2 * q.1) +
          Real.exp ((b / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) +
          Real.exp ((b / Real.sqrt 2) * (q.1 - Real.sqrt 3 * q.2.1)) - 1) : ℝ) : ℂ) * ψ q := by
  dsimp [quantumThreeParticleHam]

/-- Conserved total momentum operator
$\widehat{\Pi} = -2\sqrt{3}i\partial_{Q_3} + \frac{\gamma}{\sqrt{2}}(Q_1 + \sqrt{3} Q_2)$
associated with translation invariance (Eq. 14). -/
def quantumThreeParticleMomentum (γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) : ℂ :=
  -2 * Real.sqrt 3 * Complex.I * partialQ3 ψ q +
    ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * ψ q

/-- Definitional unfolding of `quantumThreeParticleMomentum`. -/
theorem quantumThreeParticleMomentum_def (γ : ℝ) (ψ : ℝ × ℝ × ℝ → ℂ) (q : ℝ × ℝ × ℝ) :
    quantumThreeParticleMomentum γ ψ q =
      -2 * Real.sqrt 3 * Complex.I * partialQ3 ψ q +
        ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * ψ q := by
  dsimp [quantumThreeParticleMomentum]

private theorem hasDerivAt_coord1 (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x, q.2.1, q.2.2)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) q.1 :=
  HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 (q.2.1, q.2.2))

private theorem hasDerivAt_coord2 (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ (q.1, y, q.2.2)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) q.2.1 :=
  HasDerivAt.prodMk (hasDerivAt_const q.2.1 q.1)
    (HasDerivAt.prodMk (hasDerivAt_id q.2.1) (hasDerivAt_const q.2.1 q.2.2))

private theorem hasDerivAt_coord3 (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun z : ℝ ↦ (q.1, q.2.1, z)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) q.2.2 :=
  HasDerivAt.prodMk (hasDerivAt_const q.2.2 q.1)
    (HasDerivAt.prodMk (hasDerivAt_const q.2.2 q.2.1) (hasDerivAt_id q.2.2))

private theorem partialQ1_eq_fderiv {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (q : ℝ × ℝ × ℝ) :
    partialQ1 ψ q = fderiv ℝ ψ q (1, 0, 0) :=
  ((hψ q).hasFDerivAt.comp_hasDerivAt q.1 (hasDerivAt_coord1 q)).deriv

private theorem partialQ2_eq_fderiv {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (q : ℝ × ℝ × ℝ) :
    partialQ2 ψ q = fderiv ℝ ψ q (0, 1, 0) :=
  ((hψ q).hasFDerivAt.comp_hasDerivAt q.2.1 (hasDerivAt_coord2 q)).deriv

private theorem partialQ3_eq_fderiv {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (q : ℝ × ℝ × ℝ) :
    partialQ3 ψ q = fderiv ℝ ψ q (0, 0, 1) :=
  ((hψ q).hasFDerivAt.comp_hasDerivAt q.2.2 (hasDerivAt_coord3 q)).deriv

private theorem hasDerivAt_partialQ1 {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun x ↦ ψ (x, q.2.1, q.2.2)) (partialQ1 ψ q) q.1 :=
  partialQ1_eq_fderiv hψ q ▸ (hψ q).hasFDerivAt.comp_hasDerivAt q.1 (hasDerivAt_coord1 q)

private theorem hasDerivAt_partialQ2 {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun y ↦ ψ (q.1, y, q.2.2)) (partialQ2 ψ q) q.2.1 :=
  partialQ2_eq_fderiv hψ q ▸ (hψ q).hasFDerivAt.comp_hasDerivAt q.2.1 (hasDerivAt_coord2 q)

private theorem hasDerivAt_partialQ3 {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : Differentiable ℝ ψ)
    (q : ℝ × ℝ × ℝ) :
    HasDerivAt (fun z ↦ ψ (q.1, q.2.1, z)) (partialQ3 ψ q) q.2.2 :=
  partialQ3_eq_fderiv hψ q ▸ (hψ q).hasFDerivAt.comp_hasDerivAt q.2.2 (hasDerivAt_coord3 q)

private theorem contDiff_fderiv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {f : E → ℂ} (hf : ContDiff ℝ (m + 1) f) (v : E) :
    ContDiff ℝ m (fun x ↦ fderiv ℝ f x v) :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hf.fderiv_right le_rfl)

private theorem contDiff_partialQ1 {m : ℕ} {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : ContDiff ℝ (m + 1) ψ) :
    ContDiff ℝ m (partialQ1 ψ) :=
  (funext (partialQ1_eq_fderiv (hψ.differentiable (by positivity))) ▸
    contDiff_fderiv_eval hψ _ : ContDiff ℝ m (partialQ1 ψ))

private theorem contDiff_partialQ2 {m : ℕ} {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : ContDiff ℝ (m + 1) ψ) :
    ContDiff ℝ m (partialQ2 ψ) :=
  (funext (partialQ2_eq_fderiv (hψ.differentiable (by positivity))) ▸
    contDiff_fderiv_eval hψ _ : ContDiff ℝ m (partialQ2 ψ))

private theorem contDiff_partialQ3 {m : ℕ} {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : ContDiff ℝ (m + 1) ψ) :
    ContDiff ℝ m (partialQ3 ψ) :=
  (funext (partialQ3_eq_fderiv (hψ.differentiable (by positivity))) ▸
    contDiff_fderiv_eval hψ _ : ContDiff ℝ m (partialQ3 ψ))

private theorem contDiff_opPiTilde1 (γ : ℝ) {m : ℕ} {ψ : ℝ × ℝ × ℝ → ℂ}
    (hψ : ContDiff ℝ (m + 1) ψ) :
    ContDiff ℝ m (opPiTilde1 γ ψ) := by
  have heq : opPiTilde1 γ ψ = fun q ↦
      Complex.I * partialQ1 ψ q -
        Complex.ofRealCLM (γ / (4 * Real.sqrt 3) * (q.2.1 + Real.sqrt 2 * q.2.2)) * ψ q :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (contDiff_const.mul (contDiff_partialQ1 hψ)).sub
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (contDiff_snd.fst.add (contDiff_const.mul contDiff_snd.snd)))).mul (hψ.of_le (by simp)))

private theorem contDiff_opPiTilde2 (γ : ℝ) {m : ℕ} {ψ : ℝ × ℝ × ℝ → ℂ}
    (hψ : ContDiff ℝ (m + 1) ψ) :
    ContDiff ℝ m (opPiTilde2 γ ψ) := by
  have heq : opPiTilde2 γ ψ = fun q ↦
      Complex.I * partialQ2 ψ q +
        Complex.ofRealCLM (γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2)) * ψ q :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (contDiff_const.mul (contDiff_partialQ2 hψ)).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (contDiff_fst.sub (contDiff_const.mul contDiff_snd.snd)))).mul (hψ.of_le (by simp)))

private theorem contDiff_opPiTilde3 (γ : ℝ) {m : ℕ} {ψ : ℝ × ℝ × ℝ → ℂ}
    (hψ : ContDiff ℝ (m + 1) ψ) :
    ContDiff ℝ m (opPiTilde3 γ ψ) := by
  have heq : opPiTilde3 γ ψ = fun q ↦
      -2 * Complex.I * partialQ3 ψ q -
        Complex.ofRealCLM (γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1)) * ψ q :=
    funext fun _ ↦ rfl
  rw [heq]
  exact (contDiff_const.mul (contDiff_partialQ3 hψ)).sub
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (contDiff_fst.add (contDiff_const.mul contDiff_snd.fst)))).mul (hψ.of_le (by simp)))

private theorem partialQ_comm {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ) (q : ℝ × ℝ × ℝ) :
    partialQ1 (partialQ3 ψ) q = partialQ3 (partialQ1 ψ) q ∧
      partialQ2 (partialQ3 ψ) q = partialQ3 (partialQ2 ψ) q := by
  have h1 : Differentiable ℝ ψ := hψ.differentiable (by positivity)
  have hf' : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by positivity)
  have hd1 := (contDiff_partialQ1 hψ).differentiable (by positivity)
  have hd2 := (contDiff_partialQ2 hψ).differentiable (by positivity)
  have hd3 := (contDiff_partialQ3 hψ).differentiable (by positivity)
  have heval (v : ℝ × ℝ × ℝ) :
      fderiv ℝ (fun p ↦ fderiv ℝ ψ p v) q =
        (ContinuousLinearMap.apply ℝ ℂ v) ∘L fderiv ℝ (fderiv ℝ ψ) q :=
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp q (hf' q).hasFDerivAt).fderiv
  have hsymm1 : fderiv ℝ (fderiv ℝ ψ) q (1, 0, 0) (0, 0, 1) =
      fderiv ℝ (fderiv ℝ ψ) q (0, 0, 1) (1, 0, 0) :=
    (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0, 0) (0, 0, 1)
  have hsymm2 : fderiv ℝ (fderiv ℝ ψ) q (0, 1, 0) (0, 0, 1) =
      fderiv ℝ (fderiv ℝ ψ) q (0, 0, 1) (0, 1, 0) :=
    (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1, 0) (0, 0, 1)
  have hq1 : partialQ1 ψ = fun p ↦ fderiv ℝ ψ p (1, 0, 0) := funext (partialQ1_eq_fderiv h1)
  have hq2 : partialQ2 ψ = fun p ↦ fderiv ℝ ψ p (0, 1, 0) := funext (partialQ2_eq_fderiv h1)
  have hq3 : partialQ3 ψ = fun p ↦ fderiv ℝ ψ p (0, 0, 1) := funext (partialQ3_eq_fderiv h1)
  refine ⟨?_, ?_⟩
  · rw [partialQ1_eq_fderiv hd3, partialQ3_eq_fderiv hd1, hq3, hq1, heval, heval]
    exact hsymm1
  · rw [partialQ2_eq_fderiv hd3, partialQ3_eq_fderiv hd2, hq3, hq2, heval, heval]
    exact hsymm2

private theorem opPiTilde1_comm_momentum (γ : ℝ) {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (q : ℝ × ℝ × ℝ) :
    opPiTilde1 γ (quantumThreeParticleMomentum γ ψ) q =
      quantumThreeParticleMomentum γ (opPiTilde1 γ ψ) q := by
  have h1 : Differentiable ℝ ψ := hψ.differentiable (by positivity)
  have hd1 := (contDiff_partialQ1 hψ).differentiable (by positivity)
  have hd3 := (contDiff_partialQ3 hψ).differentiable (by positivity)
  have hq1_mom : partialQ1 (quantumThreeParticleMomentum γ ψ) q =
      -2 * Real.sqrt 3 * Complex.I * partialQ1 (partialQ3 ψ) q +
        ((γ / Real.sqrt 2 : ℝ) : ℂ) * ψ q +
        ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * partialQ1 ψ q := by
    have hr : HasDerivAt (fun x ↦ γ / Real.sqrt 2 * (x + Real.sqrt 3 * q.2.1))
        (γ / Real.sqrt 2) q.1 :=
      (((hasDerivAt_id q.1).add (hasDerivAt_const q.1 _)).const_mul _).congr_deriv (by ring)
    have hd : HasDerivAt (fun x ↦ quantumThreeParticleMomentum γ ψ (x, q.2.1, q.2.2))
        (-2 * Real.sqrt 3 * Complex.I * partialQ1 (partialQ3 ψ) q +
          (((γ / Real.sqrt 2 : ℝ) : ℂ) * ψ q +
            ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * partialQ1 ψ q)) q.1 := by
      dsimp only [quantumThreeParticleMomentum]
      exact ((hasDerivAt_partialQ1 hd3 q).const_mul _).add
        (hr.ofReal_comp.mul (hasDerivAt_partialQ1 h1 q))
    rw [partialQ1_def, hd.deriv]; ring
  have hq3_pi1 : partialQ3 (opPiTilde1 γ ψ) q =
      Complex.I * partialQ3 (partialQ1 ψ) q -
        ((γ / (4 * Real.sqrt 3) * Real.sqrt 2 : ℝ) : ℂ) * ψ q -
        ((γ / (4 * Real.sqrt 3) * (q.2.1 + Real.sqrt 2 * q.2.2) : ℝ) : ℂ) * partialQ3 ψ q := by
    have hr : HasDerivAt (fun z ↦ γ / (4 * Real.sqrt 3) * (q.2.1 + Real.sqrt 2 * z))
        (γ / (4 * Real.sqrt 3) * Real.sqrt 2) q.2.2 :=
      (((hasDerivAt_const q.2.2 _).add ((hasDerivAt_id q.2.2).const_mul _)).const_mul
        _).congr_deriv (by ring)
    have hd : HasDerivAt (fun z ↦ opPiTilde1 γ ψ (q.1, q.2.1, z))
        (Complex.I * partialQ3 (partialQ1 ψ) q -
          (((γ / (4 * Real.sqrt 3) * Real.sqrt 2 : ℝ) : ℂ) * ψ q +
            ((γ / (4 * Real.sqrt 3) * (q.2.1 + Real.sqrt 2 * q.2.2) : ℝ) : ℂ) *
              partialQ3 ψ q)) q.2.2 := by
      dsimp only [opPiTilde1]
      exact ((hasDerivAt_partialQ3 hd1 q).const_mul _).sub
        (hr.ofReal_comp.mul (hasDerivAt_partialQ3 h1 q))
    rw [partialQ3_def, hd.deriv]; ring
  rw [opPiTilde1_def, quantumThreeParticleMomentum_def, hq1_mom,
    quantumThreeParticleMomentum_def, opPiTilde1_def, hq3_pi1, (partialQ_comm hψ q).1]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hrel : 2 * Real.sqrt 3 * (γ / (4 * Real.sqrt 3) * Real.sqrt 2) = γ / Real.sqrt 2 := by
    field_simp [hs2, hs3]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hrelC : 2 * (Real.sqrt 3 : ℂ) * ((γ / (4 * Real.sqrt 3) * Real.sqrt 2 : ℝ) : ℂ) =
      ((γ / Real.sqrt 2 : ℝ) : ℂ) := by exact_mod_cast hrel
  linear_combination -Complex.I * ψ q * hrelC

private theorem opPiTilde2_comm_momentum (γ : ℝ) {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (q : ℝ × ℝ × ℝ) :
    opPiTilde2 γ (quantumThreeParticleMomentum γ ψ) q =
      quantumThreeParticleMomentum γ (opPiTilde2 γ ψ) q := by
  have h1 : Differentiable ℝ ψ := hψ.differentiable (by positivity)
  have hd2 := (contDiff_partialQ2 hψ).differentiable (by positivity)
  have hd3 := (contDiff_partialQ3 hψ).differentiable (by positivity)
  have hq2_mom : partialQ2 (quantumThreeParticleMomentum γ ψ) q =
      -2 * Real.sqrt 3 * Complex.I * partialQ2 (partialQ3 ψ) q +
        ((γ / Real.sqrt 2 * Real.sqrt 3 : ℝ) : ℂ) * ψ q +
        ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * partialQ2 ψ q := by
    have hr : HasDerivAt (fun y ↦ γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * y))
        (γ / Real.sqrt 2 * Real.sqrt 3) q.2.1 :=
      (((hasDerivAt_const q.2.1 _).add ((hasDerivAt_id q.2.1).const_mul _)).const_mul
        _).congr_deriv (by ring)
    have hd : HasDerivAt (fun y ↦ quantumThreeParticleMomentum γ ψ (q.1, y, q.2.2))
        (-2 * Real.sqrt 3 * Complex.I * partialQ2 (partialQ3 ψ) q +
          (((γ / Real.sqrt 2 * Real.sqrt 3 : ℝ) : ℂ) * ψ q +
            ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * partialQ2 ψ q)) q.2.1 := by
      dsimp only [quantumThreeParticleMomentum]
      exact ((hasDerivAt_partialQ2 hd3 q).const_mul _).add
        (hr.ofReal_comp.mul (hasDerivAt_partialQ2 h1 q))
    rw [partialQ2_def, hd.deriv]; ring
  have hq3_pi2 : partialQ3 (opPiTilde2 γ ψ) q =
      Complex.I * partialQ3 (partialQ2 ψ) q -
        ((γ / (4 * Real.sqrt 3) * Real.sqrt 6 : ℝ) : ℂ) * ψ q +
        ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) * partialQ3 ψ q := by
    have hr : HasDerivAt (fun z ↦ γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * z))
        (-(γ / (4 * Real.sqrt 3) * Real.sqrt 6)) q.2.2 :=
      (((hasDerivAt_const q.2.2 _).sub ((hasDerivAt_id q.2.2).const_mul _)).const_mul
        _).congr_deriv (by ring)
    have hd : HasDerivAt (fun z ↦ opPiTilde2 γ ψ (q.1, q.2.1, z))
        (Complex.I * partialQ3 (partialQ2 ψ) q +
          (((-(γ / (4 * Real.sqrt 3) * Real.sqrt 6) : ℝ) : ℂ) * ψ q +
            ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) *
              partialQ3 ψ q)) q.2.2 := by
      dsimp only [opPiTilde2]
      exact ((hasDerivAt_partialQ3 hd2 q).const_mul _).add
        (hr.ofReal_comp.mul (hasDerivAt_partialQ3 h1 q))
    rw [partialQ3_def, hd.deriv]; push_cast; ring
  rw [opPiTilde2_def, quantumThreeParticleMomentum_def, hq2_mom,
    quantumThreeParticleMomentum_def, opPiTilde2_def, hq3_pi2, (partialQ_comm hψ q).2]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hrel : 2 * Real.sqrt 3 * (γ / (4 * Real.sqrt 3) * Real.sqrt 6) =
      γ / Real.sqrt 2 * Real.sqrt 3 := by
    rw [sqrt_six_eq]; field_simp [hs2, hs3]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hrelC : 2 * (Real.sqrt 3 : ℂ) * ((γ / (4 * Real.sqrt 3) * Real.sqrt 6 : ℝ) : ℂ) =
      ((γ / Real.sqrt 2 * Real.sqrt 3 : ℝ) : ℂ) := by exact_mod_cast hrel
  calc Complex.I *
          (-2 * Real.sqrt 3 * Complex.I * partialQ3 (partialQ2 ψ) q +
            ((γ / Real.sqrt 2 * Real.sqrt 3 : ℝ) : ℂ) * ψ q +
            ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * partialQ2 ψ q) +
        ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) *
          (-2 * Real.sqrt 3 * Complex.I * partialQ3 ψ q +
            ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * ψ q)
      = -2 * Real.sqrt 3 * Complex.I *
          (Complex.I * partialQ3 (partialQ2 ψ) q -
            ((γ / (4 * Real.sqrt 3) * Real.sqrt 6 : ℝ) : ℂ) * ψ q +
            ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) * partialQ3 ψ q) +
          ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) *
            (Complex.I * partialQ2 ψ q +
              ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) * ψ q) -
          Complex.I * ψ q *
            (2 * (Real.sqrt 3 : ℂ) * ((γ / (4 * Real.sqrt 3) * Real.sqrt 6 : ℝ) : ℂ) -
              ((γ / Real.sqrt 2 * Real.sqrt 3 : ℝ) : ℂ)) := by ring
    _ = -2 * Real.sqrt 3 * Complex.I *
          (Complex.I * partialQ3 (partialQ2 ψ) q -
            ((γ / (4 * Real.sqrt 3) * Real.sqrt 6 : ℝ) : ℂ) * ψ q +
            ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) * partialQ3 ψ q) +
          ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) *
            (Complex.I * partialQ2 ψ q +
              ((γ / (4 * Real.sqrt 3) * (q.1 - Real.sqrt 6 * q.2.2) : ℝ) : ℂ) * ψ q) := by
        rw [hrelC]; ring

private theorem opPiTilde3_comm_momentum (γ : ℝ) {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (q : ℝ × ℝ × ℝ) :
    opPiTilde3 γ (quantumThreeParticleMomentum γ ψ) q =
      quantumThreeParticleMomentum γ (opPiTilde3 γ ψ) q := by
  have h1 : Differentiable ℝ ψ := hψ.differentiable (by positivity)
  have hd3 := (contDiff_partialQ3 hψ).differentiable (by positivity)
  have hq3_mom : partialQ3 (quantumThreeParticleMomentum γ ψ) q =
      -2 * Real.sqrt 3 * Complex.I * partialQ3 (partialQ3 ψ) q +
        ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * partialQ3 ψ q := by
    have hd : HasDerivAt (fun z ↦ quantumThreeParticleMomentum γ ψ (q.1, q.2.1, z))
        (-2 * Real.sqrt 3 * Complex.I * partialQ3 (partialQ3 ψ) q +
          ((γ / Real.sqrt 2 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * partialQ3 ψ q) q.2.2 := by
      dsimp only [quantumThreeParticleMomentum]
      exact ((hasDerivAt_partialQ3 hd3 q).const_mul _).add ((hasDerivAt_partialQ3 h1 q).const_mul _)
    rw [partialQ3_def, hd.deriv]
  have hq3_pi3 : partialQ3 (opPiTilde3 γ ψ) q =
      -2 * Complex.I * partialQ3 (partialQ3 ψ) q -
        ((γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * partialQ3 ψ q := by
    have hd : HasDerivAt (fun z ↦ opPiTilde3 γ ψ (q.1, q.2.1, z))
        (-2 * Complex.I * partialQ3 (partialQ3 ψ) q -
          ((γ / Real.sqrt 6 * (q.1 + Real.sqrt 3 * q.2.1) : ℝ) : ℂ) * partialQ3 ψ q) q.2.2 := by
      dsimp only [opPiTilde3]
      exact ((hasDerivAt_partialQ3 hd3 q).const_mul _).sub ((hasDerivAt_partialQ3 h1 q).const_mul _)
    rw [partialQ3_def, hd.deriv]
  rw [opPiTilde3_def, quantumThreeParticleMomentum_def, hq3_mom,
    quantumThreeParticleMomentum_def, opPiTilde3_def, hq3_pi3]
  ring

/-- **Exact Quantum Commutativity $[\widehat{H}, \widehat{\Pi}] = 0$ (Eq. 14, `toda.tex:402-409`)**:
For any $C^3$ wavefunction $\psi : \mathbb{R}^3 \to \mathbb{C}$, the quantized three-particle Toda
Hamiltonian and the conserved momentum operator $\widehat{\Pi}$ commute pointwise. -/
theorem quantumThreeParticle_commute (a b γ : ℝ) {ψ : ℝ × ℝ × ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ)
    (q : ℝ × ℝ × ℝ) :
    quantumThreeParticleHam a b γ (quantumThreeParticleMomentum γ ψ) q =
      quantumThreeParticleMomentum γ (quantumThreeParticleHam a b γ ψ) q := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have h1 : opPiTilde1 γ (opPiTilde1 γ (quantumThreeParticleMomentum γ ψ)) q =
      quantumThreeParticleMomentum γ (opPiTilde1 γ (opPiTilde1 γ ψ)) q := by
    rw [show opPiTilde1 γ (quantumThreeParticleMomentum γ ψ) =
        quantumThreeParticleMomentum γ (opPiTilde1 γ ψ) from
      funext (opPiTilde1_comm_momentum γ hψ2)]
    exact opPiTilde1_comm_momentum γ (contDiff_opPiTilde1 γ hψ) q
  have h2 : opPiTilde2 γ (opPiTilde2 γ (quantumThreeParticleMomentum γ ψ)) q =
      quantumThreeParticleMomentum γ (opPiTilde2 γ (opPiTilde2 γ ψ)) q := by
    rw [show opPiTilde2 γ (quantumThreeParticleMomentum γ ψ) =
        quantumThreeParticleMomentum γ (opPiTilde2 γ ψ) from
      funext (opPiTilde2_comm_momentum γ hψ2)]
    exact opPiTilde2_comm_momentum γ (contDiff_opPiTilde2 γ hψ) q
  have h3 : opPiTilde3 γ (opPiTilde3 γ (quantumThreeParticleMomentum γ ψ)) q =
      quantumThreeParticleMomentum γ (opPiTilde3 γ (opPiTilde3 γ ψ)) q := by
    rw [show opPiTilde3 γ (quantumThreeParticleMomentum γ ψ) =
        quantumThreeParticleMomentum γ (opPiTilde3 γ ψ) from
      funext (opPiTilde3_comm_momentum γ hψ2)]
    exact opPiTilde3_comm_momentum γ (contDiff_opPiTilde3 γ hψ) q
  have hq3_ham : partialQ3 (quantumThreeParticleHam a b γ ψ) q =
      partialQ3 (opPiTilde3 γ (opPiTilde3 γ ψ)) q / 4 -
        partialQ3 (opPiTilde1 γ (opPiTilde1 γ ψ)) q / 2 -
        partialQ3 (opPiTilde2 γ (opPiTilde2 γ ψ)) q / 2 -
        ((a / b * (Real.exp (-b * Real.sqrt 2 * q.1) +
          Real.exp ((b / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) +
          Real.exp ((b / Real.sqrt 2) * (q.1 - Real.sqrt 3 * q.2.1)) - 1) : ℝ) : ℂ) *
          partialQ3 ψ q := by
    have hd1 := (contDiff_opPiTilde1 γ (contDiff_opPiTilde1 γ hψ)).differentiable (by positivity)
    have hd2 := (contDiff_opPiTilde2 γ (contDiff_opPiTilde2 γ hψ)).differentiable (by positivity)
    have hd3 := (contDiff_opPiTilde3 γ (contDiff_opPiTilde3 γ hψ)).differentiable (by positivity)
    have hd : HasDerivAt (fun z ↦ quantumThreeParticleHam a b γ ψ (q.1, q.2.1, z))
        (partialQ3 (opPiTilde3 γ (opPiTilde3 γ ψ)) q / 4 -
          partialQ3 (opPiTilde1 γ (opPiTilde1 γ ψ)) q / 2 -
          partialQ3 (opPiTilde2 γ (opPiTilde2 γ ψ)) q / 2 -
          ((a / b * (Real.exp (-b * Real.sqrt 2 * q.1) +
            Real.exp ((b / Real.sqrt 2) * (q.1 + Real.sqrt 3 * q.2.1)) +
            Real.exp ((b / Real.sqrt 2) * (q.1 - Real.sqrt 3 * q.2.1)) - 1) : ℝ) : ℂ) *
            partialQ3 ψ q) q.2.2 := by
      dsimp only [quantumThreeParticleHam]
      exact (((((hasDerivAt_partialQ3 hd3 q).div_const _).sub
        ((hasDerivAt_partialQ3 hd1 q).div_const _)).sub
        ((hasDerivAt_partialQ3 hd2 q).div_const _)).sub
        ((hasDerivAt_partialQ3 (hψ.differentiable (by positivity)) q).const_mul _))
    rw [partialQ3_def, hd.deriv]
  rw [quantumThreeParticleHam_def, h1, h2, h3]
  rw [quantumThreeParticleMomentum_def (ψ := quantumThreeParticleHam a b γ ψ), hq3_ham,
    quantumThreeParticleHam_def,
    quantumThreeParticleMomentum_def (ψ := opPiTilde3 γ (opPiTilde3 γ ψ)),
    quantumThreeParticleMomentum_def (ψ := opPiTilde1 γ (opPiTilde1 γ ψ)),
    quantumThreeParticleMomentum_def (ψ := opPiTilde2 γ (opPiTilde2 γ ψ)),
    quantumThreeParticleMomentum_def (ψ := ψ)]
  ring


end Papers.arxiv_2310_20217

end
