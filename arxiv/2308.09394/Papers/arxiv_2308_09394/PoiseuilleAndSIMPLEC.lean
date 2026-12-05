module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Becker, Katharina Rauthmann, Lutz
   Pauli, Philipp Knechtges, "An Eigenvalue-Free Implementation of the Log-Conformation
   Formulation", arXiv:2308.09394 (v1), https://arxiv.org/abs/2308.09394, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105133. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.LinearAlgebra.Matrix.RealCayley
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# Viscoelastic Constitutive Models, SIMPLEC, Richardson Extrapolation, and Poiseuille Inflow

This module formalizes the viscoelastic constitutive models, stress and velocity-gradient tensors,
drag coefficient `eqn:cd`, SIMPLEC algebraic pressure-velocity decoupling, first-order Richardson
extrapolation, and Appendix A analytic Poiseuille log-conformation formula from
`main.tex` (arXiv:2308.09394v1), using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Constitutive models, kinematics, and drag (`main.tex:209-229, 601-623, 755-772, 889`)**:
   Oldroyd-B relaxation operator `oldroydBP`, Giesekus relaxation operator `giesekusP` with
   symmetry, commutativity, and `alpha → 0` limit to Oldroyd-B, Kramers' polymeric stress
   `kramersStress`, canonical strain and vorticity tensors (`Matrix.infinitesimalStrain` and
   `Matrix.infinitesimalRotation`) and canonical `Matrix.deformationMatrix` on
   `EuclideanSpace ℝ (Fin d)`, upper-convected right-hand side `upperConvectedRHS`, Cauchy stress
   `cauchyStress`, drag coefficient `dragCoefficient` (`eqn:cd`), Weissenberg number
   `weissenbergNumber`, and drag correction factor `dragCorrection`.
2. **Poiseuille inflow, continuity, erratum disproof, and repair**
   (`main.tex:212, 216, 1044-1059`):
   The Appendix A Poiseuille velocity `poiseuilleVel` (defined via `TauCeti.PDE.planarShearVelocity`
   on `EuclideanSpace ℝ (Fin 2)`) and conformation tensor `poiseuilleConf`, wall no-slip boundary
   conditions, divergence-free property, mean inflow integral, vanishing convective derivative,
   disproof showing the literal transpose-gradient convention `[\nabla u]_{ij} = \partial_i u_j`
   from `main.tex:216` fails the steady upper-convected Oldroyd-B balance, and verified repair
   showing the canonical Jacobian `[Du]_{ij} = \partial_j u_i` (`Matrix.deformationMatrix`)
   solves it identically.
3. **SIMPLEC algebraic derivation** (`main.tex:670-708`):
   Operator-level derivation of the pre-pressure-correction equation
   (`eqn:pre_pressure_correction`), pressure-correction equation (`eqn:pressure_correction`), and
   velocity-correction update (`eqn:velocity_correction`).
4. **Richardson extrapolation** (`main.tex:979`):
   Order-one cancellation and quadratic remainder bound for `2 * K (h / 2) - K h`.
5. **Appendix A Poiseuille log-conformation formula** (`main.tex:1062-1113`):
   Explicit closed-form symmetric matrix logarithm `poiseuilleLogConf` and proof that
   `NormedSpace.exp (poiseuilleLogConf l) = poiseuilleConf l` for all `l : ℝ`, along with
   positive definiteness of `poiseuilleConf l` and uniqueness of the symmetric matrix logarithm.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_09394

open scoped InnerProductSpace Matrix

/-! ### Section 1: Viscoelastic Constitutive Models, Spatial Derivatives, and Stress Tensors -/

section ConstitutiveModels

/-- Oldroyd-B relaxation operator `P(C) = (1 / λ) (C - 1)` (`main.tex:217, 616`). -/
def oldroydBP {n : Type*} [DecidableEq n] (lam : ℝ) (C : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / lam) • (C - 1)

theorem oldroydBP_def {n : Type*} [DecidableEq n] (lam : ℝ) (C : Matrix n n ℝ) :
    oldroydBP lam C = (1 / lam) • (C - 1) := by
  rfl

@[simp]
theorem oldroydBP_apply {n : Type*} [DecidableEq n] (lam : ℝ) (C : Matrix n n ℝ) (i j : n) :
    oldroydBP lam C i j = (1 / lam) * (C i j - if i = j then 1 else 0) := by
  simp [oldroydBP_def, Matrix.one_apply]

theorem oldroydBP_isSymm {n : Type*} [DecidableEq n] {lam : ℝ} {C : Matrix n n ℝ}
    (hC : C.IsSymm) : (oldroydBP lam C).IsSymm := by
  rw [oldroydBP_def]
  exact (hC.sub Matrix.isSymm_one).smul (1 / lam)

theorem oldroydBP_commute {n : Type*} [Fintype n] [DecidableEq n] (lam : ℝ)
    (C : Matrix n n ℝ) : Commute (oldroydBP lam C) C := by
  rw [oldroydBP_def]
  exact ((Commute.refl C).sub_left (Commute.one_left C)).smul_left (1 / lam)

theorem oldroydBP_exp_mul_exp_neg {n : Type*} [Fintype n] [DecidableEq n] (lam : ℝ)
    (Psi : Matrix n n ℝ) :
    oldroydBP lam (NormedSpace.exp Psi) * NormedSpace.exp (-Psi) =
      (1 / lam) • (1 - NormedSpace.exp (-Psi)) := by
  have hexp : NormedSpace.exp Psi * NormedSpace.exp (-Psi) = 1 := by
    rw [← Matrix.exp_add_of_commute Psi (-Psi) (Commute.neg_right (Commute.refl Psi)),
      add_neg_cancel, NormedSpace.exp_zero]
  rw [oldroydBP_def, Matrix.smul_mul, sub_mul, one_mul, hexp]

/-- Giesekus relaxation operator `P(C) = (1 / λ) (1 + α (C - 1)) (C - 1)` (`main.tex:217, 616`).
-/
def giesekusP {n : Type*} [Fintype n] [DecidableEq n] (lam alpha : ℝ) (C : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (1 / lam) • ((1 + alpha • (C - 1)) * (C - 1))

theorem giesekusP_def {n : Type*} [Fintype n] [DecidableEq n] (lam alpha : ℝ)
    (C : Matrix n n ℝ) :
    giesekusP lam alpha C = (1 / lam) • ((1 + alpha • (C - 1)) * (C - 1)) := by
  rfl

@[simp]
theorem giesekusP_zero {n : Type*} [Fintype n] [DecidableEq n] (lam : ℝ) (C : Matrix n n ℝ) :
    giesekusP lam 0 C = oldroydBP lam C := by
  simp [giesekusP_def, oldroydBP_def]

theorem giesekusP_isSymm {n : Type*} [Fintype n] [DecidableEq n] {lam alpha : ℝ}
    {C : Matrix n n ℝ} (hC : C.IsSymm) : (giesekusP lam alpha C).IsSymm := by
  rw [giesekusP_def, Matrix.IsSymm]
  have hC1 : (C - 1)ᵀ = C - 1 := (hC.sub Matrix.isSymm_one).eq
  have h1 : (1 + alpha • (C - 1))ᵀ = 1 + alpha • (C - 1) := by
    simp [Matrix.transpose_add, Matrix.transpose_smul, hC1]
  have hcomm : Commute (1 + alpha • (C - 1)) (C - 1) :=
    ((Commute.one_right (C - 1)).add_right ((Commute.refl (C - 1)).smul_right alpha)).symm
  rw [Matrix.transpose_smul, Matrix.transpose_mul, hC1, h1, hcomm.eq]

theorem giesekusP_commute {n : Type*} [Fintype n] [DecidableEq n] (lam alpha : ℝ)
    (C : Matrix n n ℝ) : Commute (giesekusP lam alpha C) C := by
  rw [giesekusP_def]
  have hsub : Commute C (C - 1) := (Commute.refl C).sub_right (Commute.one_right C)
  have h1 : Commute C (1 + alpha • (C - 1)) :=
    (Commute.one_right C).add_right (hsub.smul_right alpha)
  exact (h1.symm.mul_left hsub.symm).smul_left (1 / lam)

theorem tendsto_giesekusP_zero {n : Type*} [Fintype n] [DecidableEq n] (lam : ℝ)
    (C : Matrix n n ℝ) :
    Filter.Tendsto (fun alpha ↦ giesekusP lam alpha C) (nhds 0) (nhds (oldroydBP lam C)) := by
  have hcont : Continuous fun alpha : ℝ ↦ giesekusP lam alpha C := by
    simp only [giesekusP_def]
    exact ((continuous_const.add (continuous_id.smul continuous_const)).mul
      continuous_const).const_smul (1 / lam)
  simpa [giesekusP_zero] using hcont.tendsto 0

/-- Kramers' polymeric stress tensor `τ = (η_p / λ) (exp(Ψ) - 1)` (`main.tex:619`). -/
def kramersStress {n : Type*} [Fintype n] [DecidableEq n] (etap lam : ℝ)
    (Psi : Matrix n n ℝ) : Matrix n n ℝ :=
  (etap / lam) • (NormedSpace.exp Psi - 1)

theorem kramersStress_def {n : Type*} [Fintype n] [DecidableEq n] (etap lam : ℝ)
    (Psi : Matrix n n ℝ) :
    kramersStress etap lam Psi = (etap / lam) • (NormedSpace.exp Psi - 1) := by
  rfl

@[simp]
theorem kramersStress_zero {n : Type*} [Fintype n] [DecidableEq n] (etap lam : ℝ) :
    kramersStress etap lam (0 : Matrix n n ℝ) = 0 := by
  simp [kramersStress_def]

theorem kramersStress_isSymm {n : Type*} [Fintype n] [DecidableEq n] {etap lam : ℝ}
    {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) : (kramersStress etap lam Psi).IsSymm := by
  rw [kramersStress_def]
  exact (hPsi.exp.sub Matrix.isSymm_one).smul (etap / lam)

theorem kramersStress_eq_smul_oldroydBP {n : Type*} [Fintype n] [DecidableEq n] (etap lam : ℝ)
    (Psi : Matrix n n ℝ) :
    kramersStress etap lam Psi = etap • oldroydBP lam (NormedSpace.exp Psi) := by
  rw [kramersStress_def, oldroydBP_def, smul_smul, mul_one_div]

/-- Upper-convected right-hand side `J * C + C * Jᵀ` (`main.tex:212`). -/
def upperConvectedRHS {n : Type*} [Fintype n] (J C : Matrix n n ℝ) : Matrix n n ℝ :=
  J * C + C * Jᵀ

theorem upperConvectedRHS_def {n : Type*} [Fintype n] (J C : Matrix n n ℝ) :
    upperConvectedRHS J C = J * C + C * Jᵀ := by
  rfl

theorem upperConvectedRHS_isSymm {n : Type*} [Fintype n] (J : Matrix n n ℝ) {C : Matrix n n ℝ}
    (hC : C.IsSymm) : (upperConvectedRHS J C).IsSymm := by
  rw [upperConvectedRHS_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hC.eq, add_comm]

/-- Cauchy stress tensor `σ = -p 1 + η_s (J + Jᵀ) + τ` (`main.tex:762`). -/
def cauchyStress {n : Type*} [DecidableEq n] (p etas : ℝ) (J tau : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (-p) • 1 + etas • (J + Jᵀ) + tau

theorem cauchyStress_def {n : Type*} [DecidableEq n] (p etas : ℝ) (J tau : Matrix n n ℝ) :
    cauchyStress p etas J tau = (-p) • 1 + etas • (J + Jᵀ) + tau := by
  rfl

@[simp]
theorem cauchyStress_transpose {n : Type*} [DecidableEq n] (p etas : ℝ)
    (J tau : Matrix n n ℝ) :
    cauchyStress p etas Jᵀ tau = cauchyStress p etas J tau := by
  rw [cauchyStress_def, cauchyStress_def, Matrix.transpose_transpose, add_comm Jᵀ J]

theorem cauchyStress_isSymm {n : Type*} [DecidableEq n] (p etas : ℝ) (J : Matrix n n ℝ)
    {tau : Matrix n n ℝ} (htau : tau.IsSymm) :
    (cauchyStress p etas J tau).IsSymm := by
  rw [cauchyStress_def]
  exact ((Matrix.isSymm_one.smul (-p)).add
    ((Matrix.isSymm_add_transpose_self J).smul etas)).add htau

/-- Dimensionless Weissenberg number `Wi = λ ubar / R` (`main.tex:769`). -/
def weissenbergNumber (lam ubar R : ℝ) : ℝ :=
  lam * ubar / R

theorem weissenbergNumber_def (lam ubar R : ℝ) :
    weissenbergNumber lam ubar R = lam * ubar / R := by
  rfl

/-- Drag coefficient $C_d = \frac{1}{(\eta_s + \eta_p)\bar{u}}
\int_{\Gamma} \mathbf{e}_x \cdot (\bm{\sigma}\mathbf{n})$ (`eqn:cd`, `main.tex:757`). -/
noncomputable def dragCoefficient {d : ℕ} [NeZero d]
    (μΓ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tau : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (etas etap ubar : ℝ) : ℝ :=
  (1 / ((etas + etap) * ubar)) *
    ∫ x in Γ, ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
      (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
        (tau x)).toEuclideanLin (n x)⟫_ℝ ∂μΓ

theorem dragCoefficient_def {d : ℕ} [NeZero d]
    (μΓ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tau : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (etas etap ubar : ℝ) :
    dragCoefficient μΓ Γ n p u tau etas etap ubar =
      (1 / ((etas + etap) * ubar)) *
        ∫ x in Γ, ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
          (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
            (tau x)).toEuclideanLin (n x)⟫_ℝ ∂μΓ := by
  rfl

private lemma inner_single_zero_toEuclideanLin {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ), A.toEuclideanLin v⟫_ℝ =
      ∑ j : Fin d, A 0 j * v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply]
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp [EuclideanSpace.single, Matrix.mulVec, dotProduct]
  · intro i _ hi
    simp [EuclideanSpace.single, hi]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin d)) h0

/-- Component expansion of `dragCoefficient` (`eqn:cd`, `main.tex:757, 762`). -/
theorem dragCoefficient_eq_sum {d : ℕ} [NeZero d]
    (μΓ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tau : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (etas etap ubar : ℝ) :
    dragCoefficient μΓ Γ n p u tau etas etap ubar =
      (1 / ((etas + etap) * ubar)) *
        ∫ x in Γ, (-(p x * n x 0) +
          etas * ∑ j : Fin d,
            (Matrix.deformationMatrix u x 0 j + Matrix.deformationMatrix u x j 0) * n x j +
          ∑ j : Fin d, tau x 0 j * n x j) ∂μΓ := by
  rw [dragCoefficient_def]
  congr 1
  have hpt : ∀ x, ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
      (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
        (tau x)).toEuclideanLin (n x)⟫_ℝ =
      -(p x * n x 0) +
        etas * ∑ j : Fin d,
          (Matrix.deformationMatrix u x 0 j + Matrix.deformationMatrix u x j 0) * n x j +
        ∑ j : Fin d, tau x 0 j * n x j := by
    intro x
    rw [inner_single_zero_toEuclideanLin]
    simp only [cauchyStress_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.transpose_apply, smul_eq_mul]
    conv_lhs => simp only [add_mul, Finset.sum_add_distrib]
    have hdiag : (∑ j : Fin d, -p x * (if (0 : Fin d) = j then (1 : ℝ) else 0) * n x j) =
        -(p x * n x 0) := by
      rw [Finset.sum_eq_single (0 : Fin d)]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · intro h0
        exact absurd (Finset.mem_univ (0 : Fin d)) h0
    have heta : (∑ j : Fin d, etas * (Matrix.deformationMatrix u x 0 j +
          Matrix.deformationMatrix u x j 0) * n x j) =
        etas * ∑ j : Fin d,
          (Matrix.deformationMatrix u x 0 j + Matrix.deformationMatrix u x j 0) * n x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiag, heta]
  rw [show (fun x ↦ ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
      (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
        (tau x)).toEuclideanLin (n x)⟫_ℝ) =
      fun x ↦ -(p x * n x 0) +
        etas * ∑ j : Fin d,
          (Matrix.deformationMatrix u x 0 j + Matrix.deformationMatrix u x j 0) * n x j +
        ∑ j : Fin d, tau x 0 j * n x j from funext hpt]

/-- Drag correction factor `K = C_d / (6 π)` (`main.tex:943`). -/
def dragCorrection (Cd : ℝ) : ℝ :=
  Cd / (6 * Real.pi)

theorem dragCorrection_def (Cd : ℝ) : dragCorrection Cd = Cd / (6 * Real.pi) := by
  rfl

/-- Connection between `dragCorrection` and `dragCoefficient` (`main.tex:757, 943`). -/
theorem dragCorrection_dragCoefficient {d : ℕ} [NeZero d]
    (μΓ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tau : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (etas etap ubar : ℝ)
    (hηu : (etas + etap) * ubar ≠ 0)
    (hu : ∀ x ∈ Γ, DifferentiableAt ℝ u x)
    (hint : MeasureTheory.IntegrableOn
      (fun x ↦ ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
        (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
          (tau x)).toEuclideanLin (n x)⟫_ℝ) Γ μΓ) :
    dragCorrection (dragCoefficient μΓ Γ n p u tau etas etap ubar) =
      (1 / ((etas + etap) * ubar * (6 * Real.pi))) *
        ∫ x in Γ, ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
          (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
            (tau x)).toEuclideanLin (n x)⟫_ℝ ∂μΓ ∧
    (etas + etap) * ubar * (6 * Real.pi) *
        dragCorrection (dragCoefficient μΓ Γ n p u tau etas etap ubar) =
      ∫ x in Γ, ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
        (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
          (tau x)).toEuclideanLin (n x)⟫_ℝ ∂μΓ ∧
    (∀ x ∈ Γ,
      HasFDerivAt u (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.deformationMatrix u x)) x) ∧
    MeasureTheory.IntegrableOn
      (fun x ↦ (1 / ((etas + etap) * ubar * (6 * Real.pi))) *
        ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
          (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
            (tau x)).toEuclideanLin (n x)⟫_ℝ) Γ μΓ := by
  have heq :
      dragCorrection (dragCoefficient μΓ Γ n p u tau etas etap ubar) =
        (1 / ((etas + etap) * ubar * (6 * Real.pi))) *
          ∫ x in Γ, ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
            (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
              (tau x)).toEuclideanLin (n x)⟫_ℝ ∂μΓ := by
    rw [dragCorrection_def, dragCoefficient_def, div_eq_mul_inv,
      mul_comm _ ((6 * Real.pi)⁻¹), ← mul_assoc]
    congr 1
    rw [one_div, one_div, mul_comm ((6 * Real.pi)⁻¹), ← mul_inv_rev, mul_comm (6 * Real.pi)]
  refine ⟨heq, ?_, ?_, hint.const_mul _⟩
  · rw [heq]
    field_simp [Real.pi_ne_zero]
    exact mul_div_cancel_left₀ _ hηu
  · intro x hx
    have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.deformationMatrix u x) = fderiv ℝ u x :=
      ContinuousLinearMap.ext fun v ↦ Matrix.deformationMatrix_mulVec u x v
    rw [hclm]
    exact (hu x hx).hasFDerivAt

section

open scoped Matrix.Norms.L2Operator

/-- Stress-bound estimate for `dragCoefficient` on a finite-measure obstacle surface `Γ`. -/
theorem abs_dragCoefficient_le {d : ℕ} [NeZero d]
    {μΓ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))}
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tau : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {etas etap ubar M : ℝ} (hη : 0 < etas + etap) (hu : 0 < ubar)
    (hΓ : μΓ Γ < ⊤)
    (hn : ∀ x ∈ Γ, ‖n x‖ = 1)
    (hσ : ∀ x ∈ Γ, ‖cauchyStress (p x) etas (Matrix.deformationMatrix u x) (tau x)‖ ≤ M) :
    |dragCoefficient μΓ Γ n p u tau etas etap ubar| ≤
      (μΓ.real Γ * M) / ((etas + etap) * ubar) := by
  rw [dragCoefficient_def, abs_mul]
  have hden : 0 < (etas + etap) * ubar := mul_pos hη hu
  have h1 : |1 / ((etas + etap) * ubar)| = 1 / ((etas + etap) * ubar) :=
    abs_of_pos (one_div_pos.mpr hden)
  have hbound : ∀ x ∈ Γ, ‖⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
      (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
        (tau x)).toEuclideanLin (n x)⟫_ℝ‖ ≤ M := by
    intro x hx
    have he0 : ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    have hmul : ‖(cauchyStress (p x) etas (Matrix.deformationMatrix u x)
        (tau x)).toEuclideanLin (n x)‖ ≤
        ‖cauchyStress (p x) etas (Matrix.deformationMatrix u x) (tau x)‖ * ‖n x‖ := by
      simpa [Matrix.toLpLin_apply] using
        Matrix.l2_opNorm_mulVec
          (cauchyStress (p x) etas (Matrix.deformationMatrix u x) (tau x)) (n x)
    calc
      ‖⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
          (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
            (tau x)).toEuclideanLin (n x)⟫_ℝ‖
          ≤ ‖EuclideanSpace.single (0 : Fin d) (1 : ℝ)‖ *
              ‖(cauchyStress (p x) etas (Matrix.deformationMatrix u x)
                (tau x)).toEuclideanLin (n x)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖cauchyStress (p x) etas (Matrix.deformationMatrix u x) (tau x)‖ * ‖n x‖) := by
            rw [he0]
            exact mul_le_mul_of_nonneg_left hmul zero_le_one
      _ ≤ M := by
            rw [hn x hx, mul_one, one_mul]
            exact hσ x hx
  have hint := MeasureTheory.norm_setIntegral_le_of_norm_le_const hΓ hbound
  rw [Real.norm_eq_abs] at hint
  calc
    |1 / ((etas + etap) * ubar)| *
        |∫ x in Γ, ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
          (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
            (tau x)).toEuclideanLin (n x)⟫_ℝ ∂μΓ|
        = (1 / ((etas + etap) * ubar)) *
            |∫ x in Γ, ⟪EuclideanSpace.single (0 : Fin d) (1 : ℝ),
              (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
                (tau x)).toEuclideanLin (n x)⟫_ℝ ∂μΓ| := by
            rw [h1]
    _ ≤ (1 / ((etas + etap) * ubar)) * (M * μΓ.real Γ) := by
          gcongr
    _ = (μΓ.real Γ * M) / ((etas + etap) * ubar) := by ring

end

/-- Concrete non-vacuity witness for `dragCoefficient` (`eqn:cd`) and `dragCorrection` in 3D on
a point-concentrated surface measure with unit normal, nonzero velocity shear, and nonzero
polymeric stress. -/
theorem dragCoefficient_witness :
    ∃ (μΓ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
      (Γ : Set (EuclideanSpace ℝ (Fin 3)))
      (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : EuclideanSpace ℝ (Fin 3) → ℝ)
      (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (tau : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (etas etap ubar : ℝ),
      0 < etas + etap ∧ 0 < ubar ∧
      (∀ x ∈ Γ, ‖n x‖ = 1) ∧
      (∀ x ∈ Γ, DifferentiableAt ℝ u x) ∧
      MeasureTheory.IntegrableOn
        (fun x ↦ ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
          (cauchyStress (p x) etas (Matrix.deformationMatrix u x)
            (tau x)).toEuclideanLin (n x)⟫_ℝ) Γ μΓ ∧
      dragCoefficient μΓ Γ n p u tau etas etap ubar = 3 / 2 ∧
      dragCorrection (dragCoefficient μΓ Γ n p u tau etas etap ubar) = 1 / (4 * Real.pi) := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := 0
  let μΓ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)) := MeasureTheory.Measure.dirac x₀
  let Γ : Set (EuclideanSpace ℝ (Fin 3)) := Set.univ
  let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun _ ↦ EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
  let F : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦ F.toEuclideanLin y
  let tau : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun _ ↦ !![2, 1, 0; 1, 0, 0; 0, 0, 0]
  have hJ : Matrix.deformationMatrix u x₀ = F := by
    simpa [u] using Matrix.deformationMatrix_affine F 0 x₀
  have hint_val :
      ∫ x in Γ, ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
        (cauchyStress (p x) (1 / 2) (Matrix.deformationMatrix u x)
          (tau x)).toEuclideanLin (n x)⟫_ℝ ∂μΓ = 3 / 2 := by
    rw [MeasureTheory.setIntegral_univ]
    simp only [μΓ, MeasureTheory.integral_dirac]
    rw [inner_single_zero_toEuclideanLin, hJ]
    simp only [cauchyStress_def, Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.transpose_apply, smul_eq_mul, F, tau, n, p]
    norm_num
  have hcd : dragCoefficient μΓ Γ n p u tau (1 / 2) (1 / 2) 1 = 3 / 2 := by
    rw [dragCoefficient_def, hint_val]
    norm_num
  have hηu : ((1 / 2 : ℝ) + 1 / 2) * 1 ≠ 0 := by norm_num
  have hu : ∀ x ∈ Γ, DifferentiableAt ℝ u x := by
    intro x _
    change DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ F.toEuclideanLin y) x
    exact F.toEuclideanLin.toContinuousLinearMap.differentiableAt
  have hint : MeasureTheory.IntegrableOn
      (fun x ↦ ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
        (cauchyStress (p x) (1 / 2) (Matrix.deformationMatrix u x)
          (tau x)).toEuclideanLin (n x)⟫_ℝ) Γ μΓ :=
    (MeasureTheory.integrable_dirac eNorm_lt_top).integrableOn
  have hcorr :
      dragCorrection (dragCoefficient μΓ Γ n p u tau (1 / 2) (1 / 2) 1) = 1 / (4 * Real.pi) := by
    rw [(dragCorrection_dragCoefficient μΓ Γ n p u tau (1 / 2) (1 / 2) 1 hηu hu hint).1,
      hint_val]
    ring
  refine ⟨μΓ, Γ, n, p, u, tau, 1 / 2, 1 / 2, 1, by norm_num, one_pos, ?_, hu, hint, hcd, hcorr⟩
  intro x _
  simp [n, EuclideanSpace.single, PiLp.norm_single]

end ConstitutiveModels

/-! ### Section 2: Poiseuille Inflow Profile, Erratum Disproof, and Verified Repair -/

section Poiseuille

/-- Parabolic scalar profile `y ↦ (3/8) ubar (4 - (y - 2R)^2 / R^2)` for channel Poiseuille flow
(`main.tex:1050`). -/
def poiseuilleProfile (ubar R y : ℝ) : ℝ :=
  (3 / 8 : ℝ) * ubar * (4 - (y - 2 * R) ^ 2 / R ^ 2)

theorem poiseuilleProfile_def (ubar R y : ℝ) :
    poiseuilleProfile ubar R y = (3 / 8 : ℝ) * ubar * (4 - (y - 2 * R) ^ 2 / R ^ 2) := by
  rfl

/-- Poiseuille inflow velocity field on a channel of height `4 R` (`main.tex:1050`), constructed
via `TauCeti.PDE.planarShearVelocity` on `EuclideanSpace ℝ (Fin 2)`. -/
def poiseuilleVel (ubar R : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  TauCeti.PDE.planarShearVelocity (poiseuilleProfile ubar R)

theorem poiseuilleVel_def (ubar R : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    poiseuilleVel ubar R xy =
      ((3 / 8 : ℝ) * ubar * (4 - (xy 1 - 2 * R) ^ 2 / R ^ 2)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rfl

@[simp]
theorem poiseuilleVel_apply_zero (ubar R : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    poiseuilleVel ubar R xy 0 = (3 / 8 : ℝ) * ubar * (4 - (xy 1 - 2 * R) ^ 2 / R ^ 2) :=
  TauCeti.PDE.planarShearVelocity_apply_zero (poiseuilleProfile ubar R) xy

@[simp]
theorem poiseuilleVel_apply_one (ubar R : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    poiseuilleVel ubar R xy 1 = 0 :=
  TauCeti.PDE.planarShearVelocity_apply_one (poiseuilleProfile ubar R) xy

/-- Poiseuille conformation tensor `C = !![1 + 2 l^2, l; l, 1]` (`main.tex:1057`). -/
def poiseuilleConf (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + 2 * l ^ 2, l; l, 1]

theorem poiseuilleConf_def (l : ℝ) :
    poiseuilleConf l = !![1 + 2 * l ^ 2, l; l, 1] := by
  rfl

@[simp]
theorem poiseuilleConf_apply_zero_zero (l : ℝ) : poiseuilleConf l 0 0 = 1 + 2 * l ^ 2 := by
  rfl

@[simp]
theorem poiseuilleConf_apply_zero_one (l : ℝ) : poiseuilleConf l 0 1 = l := by
  rfl

@[simp]
theorem poiseuilleConf_apply_one_zero (l : ℝ) : poiseuilleConf l 1 0 = l := by
  rfl

@[simp]
theorem poiseuilleConf_apply_one_one (l : ℝ) : poiseuilleConf l 1 1 = 1 := by
  rfl

@[simp]
theorem poiseuilleConf_zero : poiseuilleConf 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem poiseuilleConf_isSymm (l : ℝ) : (poiseuilleConf l).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- No-slip boundary condition on the top and bottom channel walls `y = 0` and `y = 4 R`. -/
theorem poiseuilleVel_wall_zero {ubar R : ℝ} (hR : R ≠ 0) (x y : ℝ)
    (hy : y = 0 ∨ y = 4 * R) :
    poiseuilleVel ubar R (WithLp.toLp 2 ![x, y]) = 0 := by
  ext i
  fin_cases i
  · change poiseuilleVel ubar R (WithLp.toLp 2 ![x, y]) 0 = 0
    rw [poiseuilleVel_apply_zero]
    rcases hy with rfl | rfl <;>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] <;>
      field_simp [hR] <;>
      ring
  · change poiseuilleVel ubar R (WithLp.toLp 2 ![x, y]) 1 = 0
    exact poiseuilleVel_apply_one ubar R (WithLp.toLp 2 ![x, y])

theorem hasDerivAt_poiseuilleProfile (ubar R y : ℝ) :
    HasDerivAt (poiseuilleProfile ubar R) (-(3 * ubar * (y - 2 * R)) / (4 * R ^ 2)) y := by
  have hy1 : HasDerivAt (fun t : ℝ ↦ t - 2 * R) 1 y := (hasDerivAt_id y).sub_const (2 * R)
  have hy2 : HasDerivAt (fun t : ℝ ↦ (t - 2 * R) ^ 2) (2 * (y - 2 * R)) y := by
    have h := (hasDerivAt_pow 2 (y - 2 * R)).comp y hy1
    dsimp only [Function.comp_def, id_eq] at h
    exact h.congr_deriv (by norm_num)
  have hsub : HasDerivAt (fun t : ℝ ↦ 4 - (t - 2 * R) ^ 2 / R ^ 2)
      (-(2 * (y - 2 * R) / R ^ 2)) y :=
    (hy2.div_const (R ^ 2)).const_sub 4
  exact (hsub.const_mul ((3 / 8 : ℝ) * ubar)).congr_deriv (by ring)

theorem contDiff_poiseuilleVel (ubar R : ℝ) :
    ContDiff ℝ ⊤ (poiseuilleVel ubar R) := by
  refine TauCeti.PDE.contDiff_planarShearVelocity ?_
  unfold poiseuilleProfile
  fun_prop

theorem hasFDerivAt_poiseuilleVel (ubar R : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (poiseuilleVel ubar R)
      (((-(3 * ubar * (xy 1 - 2 * R)) / (4 * R ^ 2)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) xy := by
  have hdiff : DifferentiableAt ℝ (poiseuilleProfile ubar R) (xy 1) :=
    (hasDerivAt_poiseuilleProfile ubar R (xy 1)).differentiableAt
  have hf := TauCeti.PDE.fderiv_planarShearVelocity hdiff
  rw [(hasDerivAt_poiseuilleProfile ubar R (xy 1)).deriv] at hf
  rw [← hf]
  exact ((contDiff_poiseuilleVel ubar R).differentiable (by simp) xy).hasFDerivAt

theorem deformationMatrix_poiseuilleVel (ubar R : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    Matrix.deformationMatrix (poiseuilleVel ubar R) xy =
      !![0, -(3 * ubar * (xy 1 - 2 * R)) / (4 * R ^ 2); 0, 0] := by
  have hdiff : DifferentiableAt ℝ (poiseuilleProfile ubar R) (xy 1) :=
    (hasDerivAt_poiseuilleProfile ubar R (xy 1)).differentiableAt
  have hf := TauCeti.PDE.fderiv_planarShearVelocity hdiff
  rw [(hasDerivAt_poiseuilleProfile ubar R (xy 1)).deriv] at hf
  ext i j
  have hcol :
      (Matrix.deformationMatrix (poiseuilleVel ubar R) xy).toEuclideanLin
          (EuclideanSpace.single j (1 : ℝ)) i =
        fderiv ℝ (poiseuilleVel ubar R) xy (EuclideanSpace.single j (1 : ℝ)) i :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (Matrix.deformationMatrix_mulVec (poiseuilleVel ubar R) xy (EuclideanSpace.single j (1 : ℝ)))
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply] at hcol
  have hcol_lhs :
      (Matrix.deformationMatrix (poiseuilleVel ubar R) xy *ᵥ
          (EuclideanSpace.single j (1 : ℝ)).ofLp) i =
        Matrix.deformationMatrix (poiseuilleVel ubar R) xy i j := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro k _ hkj; simp [EuclideanSpace.single, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hcol_lhs] at hcol
  dsimp only [poiseuilleVel] at hcol ⊢
  rw [hf] at hcol
  rw [hcol]
  fin_cases i <;> fin_cases j <;> simp [ContinuousLinearMap.smulRight_apply]

/-- The Poiseuille velocity field is divergence-free (`main.tex:604`). -/
theorem poiseuilleVel_div_zero (ubar R : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (poiseuilleVel ubar R) xy = 0 ∧
      (Matrix.deformationMatrix (poiseuilleVel ubar R) xy).trace = 0 := by
  refine ⟨TauCeti.PDE.pointwiseDiv_planarShearVelocity
    (hasDerivAt_poiseuilleProfile ubar R (xy 1)).differentiableAt, ?_⟩
  rw [deformationMatrix_poiseuilleVel, Matrix.trace_fin_two]
  simp

/-- Mean inflow velocity integral `(4 R)⁻¹ ∫_0^{4R} u_x(x, y) dy = ubar` (`main.tex:772, 1053`).
-/
theorem poiseuilleVel_mean_integral {ubar R : ℝ} (hR : 0 < R) (x : ℝ) :
    (4 * R)⁻¹ *
        ∫ y in (0 : ℝ)..(4 * R), poiseuilleVel ubar R (WithLp.toLp 2 ![x, y]) 0 =
      ubar := by
  let F : ℝ → ℝ := fun y ↦
    (3 / 8 : ℝ) * ubar * (4 * y - (y - 2 * R) ^ 3 / (3 * R ^ 2))
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) (4 * R),
      HasDerivAt F (poiseuilleVel ubar R (WithLp.toLp 2 ![x, y]) 0) y := by
    intro y _
    have hy1 : HasDerivAt (fun t : ℝ ↦ t - 2 * R) 1 y := (hasDerivAt_id y).sub_const (2 * R)
    have hy3 : HasDerivAt (fun t : ℝ ↦ (t - 2 * R) ^ 3) (3 * (y - 2 * R) ^ 2) y := by
      have h := (hasDerivAt_pow 3 (y - 2 * R)).comp y hy1
      dsimp only [Function.comp_def, id_eq] at h
      exact h.congr_deriv (by norm_num)
    have hsub : HasDerivAt (fun t : ℝ ↦ 4 * t - (t - 2 * R) ^ 3 / (3 * R ^ 2))
        (4 * 1 - (3 * (y - 2 * R) ^ 2) / (3 * R ^ 2)) y :=
      ((hasDerivAt_id y).const_mul 4).sub (hy3.div_const (3 * R ^ 2))
    refine (hsub.const_mul ((3 / 8 : ℝ) * ubar)).congr_deriv ?_
    rw [poiseuilleVel_apply_zero, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hR0 : R ≠ 0 := hR.ne'
    field_simp [hR0]
  have hint : IntervalIntegrable (fun y ↦ poiseuilleVel ubar R (WithLp.toLp 2 ![x, y]) 0)
      MeasureTheory.volume 0 (4 * R) := by
    apply Continuous.intervalIntegrable
    simp only [poiseuilleVel_apply_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hR0 : R ≠ 0 := hR.ne'
  field_simp [hR0]
  ring

/-- The convective derivative `(u · ∇) C` vanishes identically for steady Poiseuille shear flow.
-/
theorem poiseuilleConf_convectiveDeriv_zero (lam ubar R : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        poiseuilleConf (lam * Matrix.deformationMatrix (poiseuilleVel ubar R) p 0 1))
      xy (poiseuilleVel ubar R xy) = 0 := by
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦
    poiseuilleConf (lam * (-(3 * ubar * (y - 2 * R)) / (4 * R ^ 2)))
  have hfun : (fun p : EuclideanSpace ℝ (Fin 2) ↦
      poiseuilleConf (lam * Matrix.deformationMatrix (poiseuilleVel ubar R) p 0 1)) =
      g ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    funext p
    rw [deformationMatrix_poiseuilleVel]
    rfl
  have hg : DifferentiableAt ℝ (fun y : ℝ ↦ fun i j : Fin 2 ↦ g y i j) (xy 1) := by
    rw [differentiableAt_pi, Fin.forall_fin_two]
    simp only [differentiableAt_pi, Fin.forall_fin_two, g,
      poiseuilleConf_apply_zero_zero, poiseuilleConf_apply_zero_one,
      poiseuilleConf_apply_one_zero, poiseuilleConf_apply_one_one]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> fun_prop
  have hg' : DifferentiableAt ℝ g (xy 1) := hg
  have hcomp := hg'.hasFDerivAt.comp xy
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  rw [hfun, hcomp.fderiv]
  simp [poiseuilleVel_apply_one]

/-- Case 1 Erratum Disproof: under the literal transpose-gradient convention
`[\nabla u]_{ij} = \partial_i u_j` from `main.tex:216` (`(Matrix.deformationMatrix u xy)ᵀ`), the
steady Poiseuille conformation tensor from `main.tex:1057` fails the upper-convected Oldroyd-B
balance whenever `λ ≠ 0`, `ubar ≠ 0`, `R ≠ 0`, and `y ≠ 2 R`. -/
theorem poiseuille_transpose_grad_fails_upperConvected {lam ubar R : ℝ}
    (hlam : lam ≠ 0) (hubar : ubar ≠ 0) (hR : R ≠ 0) {xy : EuclideanSpace ℝ (Fin 2)}
    (hy : xy 1 ≠ 2 * R) :
    upperConvectedRHS (Matrix.deformationMatrix (poiseuilleVel ubar R) xy)ᵀ
      (poiseuilleConf (lam * Matrix.deformationMatrix (poiseuilleVel ubar R) xy 0 1)) ≠
    oldroydBP lam
      (poiseuilleConf (lam * Matrix.deformationMatrix (poiseuilleVel ubar R) xy 0 1)) := by
  intro heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  rw [upperConvectedRHS_def, deformationMatrix_poiseuilleVel] at h00
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    poiseuilleConf_apply_zero_zero, poiseuilleConf_apply_zero_one, poiseuilleConf_apply_one_zero,
    oldroydBP_apply] at h00
  have hsq : 2 * lam * (-(3 * ubar * (xy 1 - 2 * R)) / (4 * R ^ 2)) ^ 2 = 0 := by
    have h00' :
        0 = (1 / lam) * (2 * (lam * (-(3 * ubar * (xy 1 - 2 * R)) / (4 * R ^ 2))) ^ 2) := by
      simpa using h00
    field_simp [hlam] at h00' ⊢
    linarith
  have hsub : xy 1 - 2 * R ≠ 0 := sub_ne_zero.mpr hy
  have hval : 2 * lam * (-(3 * ubar * (xy 1 - 2 * R)) / (4 * R ^ 2)) ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero hlam) (pow_ne_zero 2 ?_)
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hubar) hsub))
      (by positivity)
  exact hval hsq

/-- Concrete witness for the transpose-gradient erratum at `λ = 1`, `ubar = 1`, `R = 1`,
`xy = 0`. -/
theorem poiseuille_transpose_grad_fails_upperConvected_witness :
    upperConvectedRHS (Matrix.deformationMatrix (poiseuilleVel 1 1) 0)ᵀ
      (poiseuilleConf (1 * Matrix.deformationMatrix (poiseuilleVel 1 1) 0 0 1)) ≠
    oldroydBP 1
      (poiseuilleConf (1 * Matrix.deformationMatrix (poiseuilleVel 1 1) 0 0 1)) :=
  poiseuille_transpose_grad_fails_upperConvected one_ne_zero one_ne_zero one_ne_zero
    (by simp)

/-- Verified Repair: under the canonical Jacobian `[Du]_{ij} = \partial_j u_i`
(`Matrix.deformationMatrix`), the steady Poiseuille conformation tensor from `main.tex:1057`
satisfies the upper-convected Oldroyd-B balance identically. -/
theorem poiseuille_jacobian_solves_upperConvected {lam : ℝ} (hlam : lam ≠ 0)
    {R : ℝ} (hR : R ≠ 0) (ubar : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    upperConvectedRHS (Matrix.deformationMatrix (poiseuilleVel ubar R) xy)
      (poiseuilleConf (lam * Matrix.deformationMatrix (poiseuilleVel ubar R) xy 0 1)) =
    oldroydBP lam
      (poiseuilleConf (lam * Matrix.deformationMatrix (poiseuilleVel ubar R) xy 0 1)) := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, upperConvectedRHS_def, deformationMatrix_poiseuilleVel,
    poiseuilleConf_def, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    oldroydBP_apply]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> field_simp [hlam, hR]; ring

end Poiseuille

/-! ### Section 3: SIMPLEC Algebraic Derivation (`main.tex:670-708`) -/

section SIMPLEC

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Rearranging `(A - H) u* = -grad p* + b` to `u* = A⁻¹ (H u* - grad p* + b)`. -/
theorem simplec_uStar_eq {A H : V →ₗ[ℝ] V} {eA : V ≃ₗ[ℝ] V} (heA : eA.toLinearMap = A)
    {grad : W →ₗ[ℝ] V} {uStar b : V} {pStar : W}
    (hmom : (A - H) uStar = -grad pStar + b) :
    uStar = eA.symm (H uStar - grad pStar + b) := by
  have h1 : A uStar - H uStar = -grad pStar + b := by simpa [LinearMap.sub_apply] using hmom
  have h2 : eA uStar = H uStar - grad pStar + b := by
    change eA.toLinearMap uStar = H uStar - grad pStar + b
    rw [heA]
    calc A uStar = (A uStar - H uStar) + H uStar := (sub_add_cancel _ _).symm
      _ = (-grad pStar + b) + H uStar := by rw [h1]
      _ = H uStar - grad pStar + b := by abel
  exact eA.eq_symm_apply.mpr h2

/-- The SIMPLEC velocity-update approximation `(A - H₁) u' = -grad p'` yields
`u' = -(A - H₁)⁻¹ grad p'` (`main.tex:684`). -/
theorem simplec_uPrime_eq {A H1 : V →ₗ[ℝ] V} {eAH1 : V ≃ₗ[ℝ] V}
    (heAH1 : eAH1.toLinearMap = A - H1) {grad : W →ₗ[ℝ] V} {uPrime : V} {pPrime : W}
    (happrox : (A - H1) uPrime = -grad pPrime) :
    uPrime = -(eAH1.symm (grad pPrime)) := by
  have heq : eAH1 uPrime = (A - H1) uPrime := LinearMap.congr_fun heAH1 uPrime
  rw [← heq] at happrox
  have hsym := eAH1.eq_symm_apply.mpr happrox
  simpa [map_neg] using hsym

/-- Pre-pressure-correction equation (`eqn:pre_pressure_correction`, `main.tex:687-691`). -/
theorem simplec_pre_pressure_correction {A H : V →ₗ[ℝ] V} {eA eAH1 : V ≃ₗ[ℝ] V}
    (heA : eA.toLinearMap = A) {grad : W →ₗ[ℝ] V} {div : V →ₗ[ℝ] W}
    {uStar uPrime u_i b : V} {pStar pPrime p_i : W}
    (hmom : (A - H) uStar = -grad pStar + b) (hp : pPrime = p_i - pStar)
    (hup : uPrime = -(eAH1.symm (grad pPrime))) (hu : u_i = uStar + uPrime)
    (hcont : div u_i = 0) :
    0 = div (-(eAH1.symm (grad (p_i - pStar))) + eA.symm (H uStar - grad pStar + b)) := by
  have huStar : uStar = eA.symm (H uStar - grad pStar + b) := simplec_uStar_eq heA hmom
  have hsum : u_i = -(eAH1.symm (grad (p_i - pStar))) + eA.symm (H uStar - grad pStar + b) := by
    calc u_i = uStar + uPrime := hu
      _ = eA.symm (H uStar - grad pStar + b) + -(eAH1.symm (grad (p_i - pStar))) := by
        rw [hup, hp]
        nth_rw 1 [huStar]
      _ = -(eAH1.symm (grad (p_i - pStar))) + eA.symm (H uStar - grad pStar + b) := add_comm _ _
  rw [← hsum, hcont]

/-- Pressure-correction equation (`eqn:pressure_correction`, `main.tex:694-700`). -/
theorem simplec_pressure_correction {A H : V →ₗ[ℝ] V} {eA eAH1 : V ≃ₗ[ℝ] V}
    (heA : eA.toLinearMap = A) {grad : W →ₗ[ℝ] V} {div : V →ₗ[ℝ] W}
    {uStar uPrime u_i b : V} {pStar pPrime p_i : W}
    (hmom : (A - H) uStar = -grad pStar + b) (hp : pPrime = p_i - pStar)
    (hup : uPrime = -(eAH1.symm (grad pPrime))) (hu : u_i = uStar + uPrime)
    (hcont : div u_i = 0) :
    div (eAH1.symm (grad p_i)) =
      div (eA.symm (H uStar + b) +
        (eAH1.symm.toLinearMap - eA.symm.toLinearMap) (grad pStar)) := by
  have hpre := simplec_pre_pressure_correction heA hmom hp hup hu hcont
  have hlin : -(eAH1.symm (grad (p_i - pStar))) + eA.symm (H uStar - grad pStar + b) =
      (eA.symm (H uStar + b) +
        (eAH1.symm.toLinearMap - eA.symm.toLinearMap) (grad pStar)) -
      eAH1.symm (grad p_i) := by
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearEquiv.coe_coe]
    abel
  rw [hlin, map_sub] at hpre
  exact (sub_eq_zero.mp hpre.symm).symm

/-- Velocity-correction update (`eqn:velocity_correction`, `main.tex:702-708`). -/
theorem simplec_velocity_correction {A H : V →ₗ[ℝ] V} {eA eAH1 : V ≃ₗ[ℝ] V}
    (heA : eA.toLinearMap = A) {grad : W →ₗ[ℝ] V}
    {uStar uPrime u_i b : V} {pStar pPrime p_i : W}
    (hmom : (A - H) uStar = -grad pStar + b) (hp : pPrime = p_i - pStar)
    (hup : uPrime = -(eAH1.symm (grad pPrime))) (hu : u_i = uStar + uPrime) :
    u_i = eA.symm (H uStar + b) +
      (eAH1.symm.toLinearMap - eA.symm.toLinearMap) (grad pStar) -
      eAH1.symm (grad p_i) := by
  have huStar : uStar = eA.symm (H uStar - grad pStar + b) := simplec_uStar_eq heA hmom
  calc u_i = uStar + uPrime := hu
    _ = eA.symm (H uStar - grad pStar + b) + -(eAH1.symm (grad (p_i - pStar))) := by
      rw [hup, hp]
      nth_rw 1 [huStar]
    _ = eA.symm (H uStar + b) +
        (eAH1.symm.toLinearMap - eA.symm.toLinearMap) (grad pStar) -
        eAH1.symm (grad p_i) := by
      simp only [map_sub, map_add, LinearMap.sub_apply, LinearEquiv.coe_coe]
      abel

end SIMPLEC

/-! ### Section 4: First-Order Richardson Extrapolation (`main.tex:979`) -/

section Richardson

/-- First-order Richardson extrapolation `2 K(h/2) - K(h)` (`main.tex:979`). -/
def richardsonOrderOne (K₂ K₃ : ℝ) : ℝ :=
  2 * K₃ - K₂

theorem richardsonOrderOne_def (K₂ K₃ : ℝ) :
    richardsonOrderOne K₂ K₃ = 2 * K₃ - K₂ := by
  rfl

/-- Cancellation of the leading `O(h)` error term under grid halving (`main.tex:979`). -/
theorem richardson_extrapolation_order_one (K r : ℝ → ℝ) (K₀ c h : ℝ)
    (hKh2 : K (h / 2) = K₀ + c * (h / 2) + r (h / 2))
    (hKh : K h = K₀ + c * h + r h) :
    2 * K (h / 2) - K h = K₀ + (2 * r (h / 2) - r h) := by
  rw [hKh2, hKh]
  ring

/-- Quadratic error bound `|2 K(h/2) - K(h) - K₀| ≤ (3/2) M h²` when `|r(t)| ≤ M t²`. -/
theorem richardson_extrapolation_order_one_bound (K r : ℝ → ℝ) (K₀ c h M : ℝ)
    (hKh2 : K (h / 2) = K₀ + c * (h / 2) + r (h / 2))
    (hKh : K h = K₀ + c * h + r h)
    (hr2 : |r (h / 2)| ≤ M * (h / 2) ^ 2)
    (hr1 : |r h| ≤ M * h ^ 2) :
    |2 * K (h / 2) - K h - K₀| ≤ (3 / 2 : ℝ) * M * h ^ 2 := by
  have hdiff : 2 * K (h / 2) - K h - K₀ = 2 * r (h / 2) - r h := by
    linarith [richardson_extrapolation_order_one K r K₀ c h hKh2 hKh]
  rw [hdiff]
  calc |2 * r (h / 2) - r h|
      ≤ |2 * r (h / 2)| + |r h| := abs_sub _ _
    _ = 2 * |r (h / 2)| + |r h| := by rw [abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (M * (h / 2) ^ 2) + M * h ^ 2 := by gcongr
    _ = (3 / 2 : ℝ) * M * h ^ 2 := by ring

end Richardson

/-! ### Section 5: Appendix A Poiseuille Log-Conformation Formula (`main.tex:1062-1113`) -/

section PoiseuilleLogConf

/-- Auxiliary quantity `o = √(l² (1 + l²))` (`main.tex:1070`). -/
def poiseuilleO (l : ℝ) : ℝ :=
  Real.sqrt (l ^ 2 * (1 + l ^ 2))

theorem poiseuilleO_def (l : ℝ) : poiseuilleO l = Real.sqrt (l ^ 2 * (1 + l ^ 2)) := by
  rfl

@[simp]
theorem poiseuilleO_zero : poiseuilleO 0 = 0 := by
  simp [poiseuilleO_def]

/-- Auxiliary quantity `p = log(1 + l²)` (`main.tex:1071`). -/
def poiseuilleP (l : ℝ) : ℝ :=
  Real.log (1 + l ^ 2)

theorem poiseuilleP_def (l : ℝ) : poiseuilleP l = Real.log (1 + l ^ 2) := by
  rfl

@[simp]
theorem poiseuilleP_zero : poiseuilleP 0 = 0 := by
  simp [poiseuilleP_def]

/-- Auxiliary quantity `q = log(1 + 2 (l² - o))` (`main.tex:1072`). -/
def poiseuilleQ (l : ℝ) : ℝ :=
  Real.log (1 + 2 * (l ^ 2 - poiseuilleO l))

theorem poiseuilleQ_def (l : ℝ) :
    poiseuilleQ l = Real.log (1 + 2 * (l ^ 2 - poiseuilleO l)) := by
  rfl

@[simp]
theorem poiseuilleQ_zero : poiseuilleQ 0 = 0 := by
  simp [poiseuilleQ_def]

/-- Closed-form Appendix A log-conformation tensor `Ψ(l)` (`main.tex:1064-1066`), extended cleanly
by `0` at `l = 0`. -/
def poiseuilleLogConf (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if l = 0 then 0
  else
    (1 / 2 : ℝ) •
      !![poiseuilleP l - poiseuilleQ l * l ^ 2 / poiseuilleO l,
         -(poiseuilleQ l * l / poiseuilleO l);
         -(poiseuilleQ l * l / poiseuilleO l),
         poiseuilleP l + poiseuilleQ l * l ^ 2 / poiseuilleO l]

theorem poiseuilleLogConf_def (l : ℝ) :
    poiseuilleLogConf l =
      if l = 0 then 0
      else
        (1 / 2 : ℝ) •
          !![poiseuilleP l - poiseuilleQ l * l ^ 2 / poiseuilleO l,
             -(poiseuilleQ l * l / poiseuilleO l);
             -(poiseuilleQ l * l / poiseuilleO l),
             poiseuilleP l + poiseuilleQ l * l ^ 2 / poiseuilleO l] := by
  rfl

@[simp]
theorem poiseuilleLogConf_zero : poiseuilleLogConf 0 = 0 := by
  simp [poiseuilleLogConf_def]

theorem poiseuilleLogConf_of_ne_zero {l : ℝ} (hl : l ≠ 0) :
    poiseuilleLogConf l =
      (1 / 2 : ℝ) •
        !![poiseuilleP l - poiseuilleQ l * l ^ 2 / poiseuilleO l,
           -(poiseuilleQ l * l / poiseuilleO l);
           -(poiseuilleQ l * l / poiseuilleO l),
           poiseuilleP l + poiseuilleQ l * l ^ 2 / poiseuilleO l] := by
  rw [poiseuilleLogConf_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hl)]

/-- Trace-free part `B(l)` of `Ψ(l)` (`main.tex:1082`), extended cleanly by `0` at `l = 0`. -/
def poiseuilleTraceFreeB (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if l = 0 then 0
  else (poiseuilleQ l * l / (2 * poiseuilleO l)) • !![-l, -1; -1, l]

theorem poiseuilleTraceFreeB_def (l : ℝ) :
    poiseuilleTraceFreeB l =
      if l = 0 then 0
      else (poiseuilleQ l * l / (2 * poiseuilleO l)) • !![-l, -1; -1, l] := by
  rfl

@[simp]
theorem poiseuilleTraceFreeB_zero : poiseuilleTraceFreeB 0 = 0 := by
  simp [poiseuilleTraceFreeB_def]

theorem poiseuilleTraceFreeB_of_ne_zero {l : ℝ} (hl : l ≠ 0) :
    poiseuilleTraceFreeB l =
      (poiseuilleQ l * l / (2 * poiseuilleO l)) • !![-l, -1; -1, l] := by
  rw [poiseuilleTraceFreeB_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hl)]

theorem poiseuilleO_eq_abs_mul (l : ℝ) : poiseuilleO l = |l| * Real.sqrt (1 + l ^ 2) := by
  rw [poiseuilleO_def, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq_eq_abs]

theorem poiseuilleO_sq (l : ℝ) : poiseuilleO l ^ 2 = l ^ 2 * (1 + l ^ 2) := by
  rw [poiseuilleO_def, Real.sq_sqrt (by positivity)]

theorem poiseuilleO_pos {l : ℝ} (hl : l ≠ 0) : 0 < poiseuilleO l := by
  rw [poiseuilleO_eq_abs_mul]
  exact mul_pos (abs_pos.mpr hl) (Real.sqrt_pos.mpr (by positivity))

private theorem one_add_two_sub_poiseuilleO_eq_exp (l : ℝ) :
    1 + 2 * (l ^ 2 - poiseuilleO l) = Real.exp (2 * Real.arsinh (-|l|)) := by
  have h1 : Real.exp (Real.arsinh (-|l|)) = Real.sqrt (1 + l ^ 2) - |l| := by
    rw [Real.exp_arsinh]
    simp [sq_abs, add_comm, sub_eq_add_neg]
  have h2 : (Real.sqrt (1 + l ^ 2) - |l|) ^ 2 = 1 + 2 * (l ^ 2 - poiseuilleO l) := by
    rw [sub_sq, Real.sq_sqrt (by positivity), sq_abs, poiseuilleO_eq_abs_mul]
    ring
  have hexp : Real.exp (2 * Real.arsinh (-|l|)) = Real.exp (Real.arsinh (-|l|)) ^ 2 := by
    simpa using Real.exp_nat_mul (Real.arsinh (-|l|)) 2
  rw [hexp, h1, h2]

theorem one_add_two_sub_poiseuilleO_pos (l : ℝ) :
    0 < 1 + 2 * (l ^ 2 - poiseuilleO l) := by
  rw [one_add_two_sub_poiseuilleO_eq_exp]
  exact Real.exp_pos _

theorem poiseuilleQ_eq_two_arsinh (l : ℝ) : poiseuilleQ l = 2 * Real.arsinh (-|l|) := by
  rw [poiseuilleQ_def, one_add_two_sub_poiseuilleO_eq_exp, Real.log_exp]

theorem poiseuilleQ_ne_zero {l : ℝ} (hl : l ≠ 0) : poiseuilleQ l ≠ 0 := by
  rw [poiseuilleQ_eq_two_arsinh]
  refine mul_ne_zero two_ne_zero ?_
  rw [ne_eq, Real.arsinh_eq_zero_iff, neg_eq_zero, abs_eq_zero]
  exact hl

theorem poiseuilleLogConf_isSymm (l : ℝ) : (poiseuilleLogConf l).IsSymm := by
  by_cases hl : l = 0
  · subst hl
    simp
  · rw [poiseuilleLogConf_of_ne_zero hl]
    refine (Matrix.IsSymm.ext fun i j ↦ ?_).smul (1 / 2 : ℝ)
    fin_cases i <;> fin_cases j <;> rfl

theorem poiseuilleTraceFreeB_isSymm (l : ℝ) : (poiseuilleTraceFreeB l).IsSymm := by
  by_cases hl : l = 0
  · subst hl
    simp
  · rw [poiseuilleTraceFreeB_of_ne_zero hl]
    refine (Matrix.IsSymm.ext fun i j ↦ ?_).smul _
    fin_cases i <;> fin_cases j <;> rfl

theorem poiseuilleTraceFreeB_trace (l : ℝ) : (poiseuilleTraceFreeB l).trace = 0 := by
  by_cases hl : l = 0
  · subst hl
    simp
  · rw [poiseuilleTraceFreeB_of_ne_zero hl, Matrix.trace_smul, Matrix.trace_fin_two]
    simp

theorem poiseuilleLogConf_eq_split (l : ℝ) :
    poiseuilleLogConf l = (poiseuilleP l / 2) • 1 + poiseuilleTraceFreeB l := by
  by_cases hl : l = 0
  · subst hl
    simp
  · rw [poiseuilleLogConf_of_ne_zero hl, poiseuilleTraceFreeB_of_ne_zero hl]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem poiseuilleTraceFreeB_sq {l : ℝ} (hl : l ≠ 0) :
    poiseuilleTraceFreeB l ^ 2 = (poiseuilleQ l ^ 2 / 4) • 1 := by
  rw [poiseuilleTraceFreeB_of_ne_zero hl, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hM :
      !![-l, -1; -1, l] * !![-l, -1; -1, l] = (1 + l ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hM, smul_smul]
  congr 1
  have ho : poiseuilleO l ≠ 0 := (poiseuilleO_pos hl).ne'
  have ho2 : poiseuilleO l ^ 2 = l ^ 2 * (1 + l ^ 2) := poiseuilleO_sq l
  field_simp [ho]
  rw [ho2]
  ring

theorem poiseuilleTraceFreeB_pow_even {l : ℝ} (hl : l ≠ 0) (n : ℕ) :
    poiseuilleTraceFreeB l ^ (2 * n) = ((poiseuilleQ l / 2) ^ (2 * n)) • 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ih, poiseuilleTraceFreeB_sq hl, smul_mul_smul_comm, one_mul,
      pow_add]
    congr 1
    ring

theorem poiseuilleTraceFreeB_pow_odd {l : ℝ} (hl : l ≠ 0) (n : ℕ) :
    poiseuilleTraceFreeB l ^ (2 * n + 1) =
      ((poiseuilleQ l / 2) ^ (2 * n + 1) * (2 / poiseuilleQ l)) • poiseuilleTraceFreeB l := by
  rw [pow_succ, poiseuilleTraceFreeB_pow_even hl n, Matrix.smul_mul, one_mul]
  congr 1
  have hq : poiseuilleQ l ≠ 0 := poiseuilleQ_ne_zero hl
  rw [pow_succ]
  field_simp [hq]

open scoped Matrix.Norms.Operator in
private theorem summable_exp_matrix_entry {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (i j : n) :
    Summable (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹ • B ^ k) i j) := by
  let C : ℝ := max 1 ‖B‖
  have h0 : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    norm_cast
    refine Finset.sup_le fun r _ ↦ ?_
    calc ∑ c : n, ‖(1 : Matrix n n ℝ) r c‖₊
        = ∑ c : n, if r = c then (1 : NNReal) else 0 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Matrix.one_apply]
          split_ifs <;> simp
      _ ≤ 1 := by simp
  have hpow : ∀ m : ℕ, ‖B ^ m‖ ≤ C ^ m := by
    intro m
    induction m with
    | zero => simpa using h0
    | succ m ih =>
      rw [pow_succ, pow_succ]
      calc ‖B ^ m * B‖ ≤ ‖B ^ m‖ * ‖B‖ := norm_mul_le _ _
        _ ≤ C ^ m * C := mul_le_mul ih (le_max_right 1 ‖B‖) (norm_nonneg _) (by positivity)
  have hg : Summable (fun k : ℕ ↦ C ^ k / (Nat.factorial k : ℝ)) :=
    Real.summable_pow_div_factorial C
  refine Summable.of_norm_bounded hg fun k ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast,
    ← Real.norm_eq_abs]
  calc (Nat.factorial k : ℝ)⁻¹ * ‖(B ^ k) i j‖
      ≤ (Nat.factorial k : ℝ)⁻¹ * ‖B ^ k‖ :=
        mul_le_mul_of_nonneg_left
          (Matrix.norm_apply_le_linfty_opNorm (B ^ k) i j) (by positivity)
    _ ≤ (Nat.factorial k : ℝ)⁻¹ * C ^ k :=
        mul_le_mul_of_nonneg_left (hpow k) (by positivity)
    _ = C ^ k / (Nat.factorial k : ℝ) := by rw [div_eq_mul_inv, mul_comm]

private theorem hasSum_exp_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) :
    HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • B ^ k) (NormedSpace.exp B) := by
  have hs : Summable (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • B ^ k) :=
    Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ summable_exp_matrix_entry B i j
  have htsum : ∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • B ^ k = NormedSpace.exp B :=
    (congrFun (NormedSpace.exp_eq_tsum ℝ) B).symm
  rw [← htsum]
  exact hs.hasSum

theorem exp_poiseuilleTraceFreeB_eq_cosh_sinh {l : ℝ} (hl : l ≠ 0) :
    NormedSpace.exp (poiseuilleTraceFreeB l) =
      Real.cosh (poiseuilleQ l / 2) • 1 +
        (Real.sinh (poiseuilleQ l / 2) * (2 / poiseuilleQ l)) • poiseuilleTraceFreeB l := by
  let B := poiseuilleTraceFreeB l
  let q := poiseuilleQ l
  let s : Set ℕ := {k | k % 2 = 0}
  have he_bij : Function.Bijective
      (fun n : ℕ ↦ (⟨2 * n, by simp only [Set.mem_ofPred_eq, s]; omega⟩ : s)) := by
    refine ⟨fun a b h ↦ by simpa using congrArg Subtype.val h, fun ⟨k, hk⟩ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, s] at hk
    exact ⟨k / 2, Subtype.ext (by dsimp; omega)⟩
  have ho_bij : Function.Bijective
      (fun n : ℕ ↦ (⟨2 * n + 1, by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, s]; omega⟩ : (sᶜ : Set ℕ))) := by
    refine ⟨fun a b h ↦ by simpa using congrArg Subtype.val h, fun ⟨k, hk⟩ ↦ ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, s] at hk
    exact ⟨k / 2, Subtype.ext (by dsimp; omega)⟩
  let f : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ (Nat.factorial k : ℝ)⁻¹ • B ^ k
  have hcosh :
      HasSum (fun n : ℕ ↦ f (2 * n)) (Real.cosh (q / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine ((Real.hasSum_cosh (q / 2)).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).congr_fun
      fun n ↦ ?_
    simp only [f, B, q, poiseuilleTraceFreeB_pow_even hl n, smul_smul, div_eq_mul_inv]
    exact congrArg (· • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by ring)
  have hsinh : HasSum (fun n : ℕ ↦ f (2 * n + 1)) ((Real.sinh (q / 2) * (2 / q)) • B) := by
    rw [← smul_smul]
    refine ((Real.hasSum_sinh (q / 2)).smul_const ((2 / q) • B)).congr_fun fun n ↦ ?_
    simp only [f, B, q, poiseuilleTraceFreeB_pow_odd hl n, smul_smul, div_eq_mul_inv]
    exact congrArg (· • B) (by ring)
  have hsum_even : HasSum (f ∘ (↑) : s → Matrix (Fin 2) (Fin 2) ℝ)
      (Real.cosh (q / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    (Equiv.ofBijective _ he_bij).hasSum_iff.mp hcosh
  have hsum_odd : HasSum (f ∘ (↑) : (sᶜ : Set ℕ) → Matrix (Fin 2) (Fin 2) ℝ)
      ((Real.sinh (q / 2) * (2 / q)) • B) :=
    (Equiv.ofBijective _ ho_bij).hasSum_iff.mp hsinh
  have hsum_all : HasSum f (Real.cosh (q / 2) • 1 + (Real.sinh (q / 2) * (2 / q)) • B) :=
    hsum_even.add_compl hsum_odd
  exact (hasSum_exp_matrix B).unique hsum_all

theorem exp_poiseuilleTraceFreeB {l : ℝ} (hl : l ≠ 0) :
    NormedSpace.exp (poiseuilleTraceFreeB l) =
      (1 / Real.sqrt (1 + l ^ 2)) • poiseuilleConf l := by
  have hcosh : Real.cosh (poiseuilleQ l / 2) = Real.sqrt (1 + l ^ 2) := by
    rw [poiseuilleQ_eq_two_arsinh, mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_arsinh, neg_sq,
      sq_abs]
  have hsinh : Real.sinh (poiseuilleQ l / 2) = -|l| := by
    rw [poiseuilleQ_eq_two_arsinh, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]
  rw [exp_poiseuilleTraceFreeB_eq_cosh_sinh hl, hcosh, hsinh, poiseuilleTraceFreeB_of_ne_zero hl,
    smul_smul]
  have hq : poiseuilleQ l ≠ 0 := poiseuilleQ_ne_zero hl
  have ho : poiseuilleO l ≠ 0 := (poiseuilleO_pos hl).ne'
  have hcoef : (-|l| * (2 / poiseuilleQ l)) * (poiseuilleQ l * l / (2 * poiseuilleO l)) =
      -(l / Real.sqrt (1 + l ^ 2)) := by
    rw [poiseuilleO_eq_abs_mul]
    have habs : |l| ≠ 0 := abs_ne_zero.mpr hl
    have hsqrt : Real.sqrt (1 + l ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hq, habs, hsqrt]
  rw [hcoef]
  ext i j
  have hsqrt : Real.sqrt (1 + l ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : Real.sqrt (1 + l ^ 2) ^ 2 = 1 + l ^ 2 := Real.sq_sqrt (by positivity)
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hsqrt] <;> nlinarith [hsq]

/-- Main Appendix A theorem: `exp(Ψ(l)) = C(l)` for all `l : ℝ` (`main.tex:1111`). -/
theorem exp_poiseuilleLogConf (l : ℝ) :
    NormedSpace.exp (poiseuilleLogConf l) = poiseuilleConf l := by
  by_cases hl : l = 0
  · subst hl
    simp [NormedSpace.exp_zero]
  · rw [poiseuilleLogConf_eq_split, Matrix.exp_add_of_commute _ _ (by
      rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])]
    have hscal : NormedSpace.exp ((poiseuilleP l / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Real.sqrt (1 + l ^ 2) • 1 := by
      have hdiag : (poiseuilleP l / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal (fun _ ↦ poiseuilleP l / 2) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      have hdiag_sqrt : Real.sqrt (1 + l ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.diagonal (fun _ ↦ Real.sqrt (1 + l ^ 2)) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.exp_diagonal, hdiag_sqrt]
      congr 1
      ext i
      rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
      have hsq : Real.exp (poiseuilleP l / 2) ^ 2 = 1 + l ^ 2 := by
        rw [← Real.exp_nat_mul]
        push_cast
        rw [mul_div_cancel₀ _ two_ne_zero, poiseuilleP_def, Real.exp_log (by positivity)]
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hscal, exp_poiseuilleTraceFreeB hl, Matrix.smul_mul, one_mul, smul_smul]
    have hsqrt : Real.sqrt (1 + l ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [mul_one_div_cancel hsqrt, one_smul]

/-- The Poiseuille conformation tensor `poiseuilleConf l` is positive definite for all `l : ℝ`. -/
theorem poiseuilleConf_posDef (l : ℝ) : (poiseuilleConf l).PosDef := by
  rw [← exp_poiseuilleLogConf l]
  exact (Matrix.isHermitian_iff_isSymm.mpr (poiseuilleLogConf_isSymm l)).posDef_exp

/-- Uniqueness of the real symmetric matrix logarithm (`cfc Real.log` inverts `exp` on real
symmetric matrices). -/
theorem isSymm_exp_inj {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : NormedSpace.exp A = NormedSpace.exp B) :
    A = B := by
  have hA' : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  have hB' : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  rw [← hA'.cfc_log_exp, ← hB'.cfc_log_exp, h]

theorem poiseuilleLogConf_eq_cfc_log (l : ℝ) :
    poiseuilleLogConf l = cfc Real.log (poiseuilleConf l) := by
  rw [← exp_poiseuilleLogConf l]
  exact ((Matrix.isHermitian_iff_isSymm.mpr (poiseuilleLogConf_isSymm l)).cfc_log_exp).symm

theorem eq_poiseuilleLogConf_of_isSymm_exp_eq {Psi : Matrix (Fin 2) (Fin 2) ℝ}
    (hPsi : Psi.IsSymm) {l : ℝ} (h : NormedSpace.exp Psi = poiseuilleConf l) :
    Psi = poiseuilleLogConf l :=
  isSymm_exp_inj hPsi (poiseuilleLogConf_isSymm l) (h.trans (exp_poiseuilleLogConf l).symm)

end PoiseuilleLogConf

end Papers.arxiv_2308_09394
