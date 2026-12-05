module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Paulin Fuente, Carlos Manuel López
   Arellano, Jaime Manuel Cabrera, "Singular Lagrangians and the Faddeev-Jackiw Formalism in
   Classical Mechanics", arXiv:2311.09407 (v1), https://arxiv.org/abs/2311.09407, DOI:
   https://doi.org/10.1007/s10773-024-05626-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2311_09407.CompoundSpringConstraint

import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.ConstraintReduction
import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.PoissonBracket
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Compound Spring System: Symplectic Extension, Generalized Brackets, and Dynamics

Formalization under standard Lean axioms of the Barcelos-Neto–Wotzasek symplectic extension,
invertible $4 \times 4$ symplectic matrix, generalized Faddeev–Jackiw brackets, equations of
motion, closed-form harmonic trajectories, and first-order and second-order variational
verification for the compound spring system in Section 2.1 of Jorge Mauricio Paulin Fuentes,
Carlos Manuel López Arellano, and Jaime Manuel Cabrera, *Singular Lagrangians and the
Faddeev-Jackiw Formalism in Classical Mechanics*
(`Main.tex`, `arXiv:2311.09407v1`).

## Main declarations

- **Extended symplectic system & Poisson brackets**: `compoundSpringOneForm1`,
  `compoundSpringPotential1`, `faddeevJackiwLagrangian_compoundSpring1`,
  `compoundSpringPotential1_eq_bnwLift`, `compoundSpringSymplectic1`,
  `faddeevJackiwMatrix_compoundSpringOneForm1`, `det_compoundSpringSymplectic1`,
  `compoundSpringInverse1`, `faddeevJackiwBracketMatrix_compoundSpringOneForm1`,
  `isPoissonOperatorField_compoundSpringOneForm1`, `compoundSpringPaperEq16Matrix`,
  `transpose_compoundSpringPaperEq16Matrix_ne_neg`,
  `transpose_compoundSpringPaperEq16Matrix_benchmark_ne_neg`,
  `compoundSpringSymplectic1_mul_paperEq16_ne_one`,
  `compoundSpringSymplectic1_mul_paperEq16_benchmark_ne_one`, `compoundSpringBracket_x1_p1`,
  `compoundSpringBracket_x2_p1`, `compoundSpringBracket_x1_lam`, `compoundSpringBracket_x2_lam`.
- **Equations of motion & closed-form trajectories**: `compoundSpringHamiltonianVec_x1`,
  `compoundSpringHamiltonianVec_x2`, `compoundSpringHamiltonianVec_p1`,
  `compoundSpringHamiltonianVec_lam`, `bnwPhys_compoundSpringHamiltonianVec`,
  `compoundSpringHamiltonianVec_eq_bnwLift`, `compoundSpringFreq`, `compoundSpringFreq_pos`,
  `compoundSpringSolX1`, `compoundSpringSolP1`, `compoundSpringSolX2`, `compoundSpringSolLam`,
  `hasDerivAt_compoundSpringSolX1`, `hasDerivAt_compoundSpringSolP1`,
  `hasDerivAt_compoundSpringSolX2`, `hasDerivAt_compoundSpringSolLam`,
  `compoundSpringConstraint_sol`, `compoundSpringSolX1_zero`, `compoundSpringSolP1_zero`,
  `compoundSpringSolExtended`, `faddeevJackiwEOM_compoundSpringSolExtended`,
  `faddeevJackiwEOM_compoundSpringSolExtended_benchmark`, `compoundSpringSolCurve`,
  `eulerLagrange_compoundSpringSolCurve`, `eulerLagrange_compoundSpringSolCurve_benchmark`.

## Source correspondence

From `Main.tex` (`arXiv:2311.09407v1`, Section 2.1): `\label{14}`–
`\label{17}` (`compoundSpringOneForm1`, `compoundSpringPotential1`,
`faddeevJackiwLagrangian_compoundSpring1`, `compoundSpringSymplectic1`, `compoundSpringInverse1`,
`compoundSpringBracket_x1_p1`, `compoundSpringBracket_x2_p1`, `compoundSpringBracket_x1_lam`,
`compoundSpringBracket_x2_lam`); `\label{19}`, `\label{20}`
(`bnwPhys_compoundSpringHamiltonianVec`, `compoundSpringFreq`, `compoundSpringSolX1`,
`compoundSpringSolP1`, `compoundSpringSolX2`, `faddeevJackiwEOM_compoundSpringSolExtended`,
`eulerLagrange_compoundSpringSolCurve`).

## Formalization Notes

1. `\label{16}` (`Main.tex`, `arXiv:2311.09407v1`, lines 245–255):
   entry $(2, 1)$ of $[f^{(1)}]^{-1}$ is printed as $+k_1 / (k_1 + k_2)$ instead of
   $-k_1 / (k_1 + k_2)$ (`compoundSpringPaperEq16Matrix` vs. `compoundSpringInverse1`), breaking
   skew-symmetry and matrix inversion for $k_1, k_2 > 0$
   (`transpose_compoundSpringPaperEq16Matrix_ne_neg`,
   `transpose_compoundSpringPaperEq16Matrix_benchmark_ne_neg`,
   `compoundSpringSymplectic1_mul_paperEq16_ne_one`,
   `compoundSpringSymplectic1_mul_paperEq16_benchmark_ne_one`).
-/

public section
namespace Papers.arxiv_2311_09407
open Dynamics PaperLib.Dynamics
open scoped Matrix

private lemma csd_diff_coord {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j) x :=
  differentiableAt_apply (𝕜 := ℝ) j x

private lemma csd_diff_sub_sq {n : ℕ} (j : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ (y j - c) ^ 2) x := by
  rw [show (fun y : Fin n → ℝ ↦ (y j - c) ^ 2) = fun y ↦ (y j - c) * (y j - c) from
    funext fun y ↦ sq (y j - c)]
  have hsub := (csd_diff_coord j x).fun_sub (differentiableAt_const c)
  exact hsub.fun_mul hsub

private lemma csd_pd_sub_sq {n : ℕ} (i j : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ (y j - c) ^ 2) x =
      if i = j then 2 * (x j - c) else 0 := by
  have hsub := (csd_diff_coord j x).fun_sub (differentiableAt_const c)
  rw [show (fun y : Fin n → ℝ ↦ (y j - c) ^ 2) = fun y ↦ (y j - c) * (y j - c) from
      funext fun y ↦ sq (y j - c), partialDeriv_mul i hsub hsub,
    partialDeriv_sub i (csd_diff_coord j x) (differentiableAt_const c), partialDeriv_const]
  by_cases hij : i = j
  · subst hij; simp only [partialDeriv_coord_self, ↓reduceIte]; ring
  · simp only [partialDeriv_coord_of_ne hij, hij, ↓reduceIte]; ring

private lemma csd_pd_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [partialDeriv_coord_self]; simp
  · rw [partialDeriv_coord_of_ne hij]; simp [hij]

private lemma csd_fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma csd_fin4_cases (K : Fin (3 + 1)) :
    K = Fin.castAdd 1 0 ∨ K = Fin.castAdd 1 1 ∨
      K = Fin.castAdd 1 2 ∨ K = Fin.natAdd 3 0 := by
  fin_cases K <;> decide

private lemma csd_fin4_num_cases (I : Fin (3 + 1)) : I = 0 ∨ I = 1 ∨ I = 2 ∨ I = 3 := by
  fin_cases I <;> decide

/-! ### 1. Barcelos-Neto–Wotzasek extended system, inverse discrepancy, and FJ brackets -/

section BnwExtendedSystem

/-- Barcelos-Neto–Wotzasek extended canonical one-form on `Fin (3 + 1) → ℝ`. -/
def compoundSpringOneForm1 (k₁ k₂ l₁ l₂ : ℝ) : (Fin (3 + 1) → ℝ) → Fin (3 + 1) → ℝ :=
  bnwExtendedOneForm compoundSpringOneForm0 (compoundSpringConstraintVec k₁ k₂ l₁ l₂)

theorem compoundSpringOneForm1_def (k₁ k₂ l₁ l₂ : ℝ) :
    compoundSpringOneForm1 k₁ k₂ l₁ l₂ =
      bnwExtendedOneForm compoundSpringOneForm0 (compoundSpringConstraintVec k₁ k₂ l₁ l₂) := by
  rfl

@[simp, grind =]
theorem compoundSpringOneForm1_castAdd (k₁ k₂ l₁ l₂ : ℝ) (z : Fin (3 + 1) → ℝ) (i : Fin 3) :
    compoundSpringOneForm1 k₁ k₂ l₁ l₂ z (Fin.castAdd 1 i) =
      compoundSpringOneForm0 (bnwPhys z) i :=
  bnwExtendedOneForm_castAdd _ _ z i

@[simp, grind =]
theorem compoundSpringOneForm1_natAdd (k₁ k₂ l₁ l₂ : ℝ) (z : Fin (3 + 1) → ℝ) (α : Fin 1) :
    compoundSpringOneForm1 k₁ k₂ l₁ l₂ z (Fin.natAdd 3 α) =
      compoundSpringConstraintVec k₁ k₂ l₁ l₂ (bnwPhys z) α :=
  bnwExtendedOneForm_natAdd _ _ z α

/-- Constraint-reduced extended symplectic potential $V^{(1)}(z)$ on `Fin (3 + 1) → ℝ`. -/
noncomputable def compoundSpringPotential1 (m g k₁ k₂ l₁ : ℝ) (z : Fin (3 + 1) → ℝ) : ℝ :=
  z 2 ^ 2 / (2 * m) - m * g * (z 0 + z 1) +
    1 / 2 * (z 0 - l₁) ^ 2 * (k₁ + k₁ ^ 2 / k₂)

theorem compoundSpringPotential1_def (m g k₁ k₂ l₁ : ℝ) (z : Fin (3 + 1) → ℝ) :
    compoundSpringPotential1 m g k₁ k₂ l₁ z =
      z 2 ^ 2 / (2 * m) - m * g * (z 0 + z 1) +
        1 / 2 * (z 0 - l₁) ^ 2 * (k₁ + k₁ ^ 2 / k₂) := by rfl

@[simp, grind =]
theorem compoundSpringPotential1_apply (m g k₁ k₂ l₁ : ℝ) (z : Fin (3 + 1) → ℝ) :
    compoundSpringPotential1 m g k₁ k₂ l₁ z =
      z 2 ^ 2 / (2 * m) - m * g * (z 0 + z 1) +
        1 / 2 * (z 0 - l₁) ^ 2 * (k₁ + k₁ ^ 2 / k₂) := by rfl

/-- Explicit evaluation of the extended first-order Lagrangian $\mathcal{L}^{(1)}(z, w)$. -/
theorem faddeevJackiwLagrangian_compoundSpring1 (m g k₁ k₂ l₁ l₂ : ℝ) (z w : Fin (3 + 1) → ℝ) :
    faddeevJackiwLagrangian (compoundSpringOneForm1 k₁ k₂ l₁ l₂)
        (compoundSpringPotential1 m g k₁ k₂ l₁) (z, w) =
      z 2 * (w 0 + w 1) + w 3 * (k₁ * (z 0 - l₁) - k₂ * (z 1 - l₂)) -
        compoundSpringPotential1 m g k₁ k₂ l₁ z := by
  rw [faddeevJackiwLagrangian_mk, dotProduct, Fin.sum_univ_add, Fin.sum_univ_three,
    Fin.sum_univ_one]
  simp only [compoundSpringOneForm1_castAdd, compoundSpringOneForm1_natAdd,
    compoundSpringOneForm0_apply, compoundSpringConstraintVec_zero, compoundSpringConstraint_apply,
    bnwPhys_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [show Fin.castAdd 1 (0 : Fin 3) = 0 from rfl,
    show Fin.castAdd 1 (1 : Fin 3) = 1 from rfl,
    show Fin.castAdd 1 (2 : Fin 3) = 2 from rfl,
    show Fin.natAdd 3 (0 : Fin 1) = 3 from rfl]
  ring

/-- On `compoundSpringConstraint k₁ k₂ l₁ l₂ (bnwPhys z) = 0` (`k₂ ≠ 0`),
`compoundSpringPotential1` equals `bnwLift 1 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂)`. -/
theorem compoundSpringPotential1_eq_bnwLift (m g k₁ : ℝ) {k₂ : ℝ} (l₁ l₂ : ℝ)
    {z : Fin (3 + 1) → ℝ} (hk₂ : k₂ ≠ 0)
    (hΩ : compoundSpringConstraint k₁ k₂ l₁ l₂ (bnwPhys z) = 0) :
    compoundSpringPotential1 m g k₁ k₂ l₁ z =
      bnwLift 1 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) z := by
  rw [compoundSpringPotential1_apply, bnwLift_apply, compoundSpringPotential0_apply]
  rw [compoundSpringConstraint_apply, bnwPhys_apply, bnwPhys_apply] at hΩ
  rw [bnwPhys_apply, bnwPhys_apply, bnwPhys_apply]
  change _ = z 2 ^ 2 / (2 * m) - m * g * (z 0 + z 1) +
    k₁ / 2 * (z 0 - l₁) ^ 2 + k₂ / 2 * (z 1 - l₂) ^ 2
  change k₁ * (z 0 - l₁) - k₂ * (z 1 - l₂) = 0 at hΩ
  have hx2 : z 1 - l₂ = k₁ / k₂ * (z 0 - l₁) := by
    calc z 1 - l₂ = k₂ * (z 1 - l₂) / k₂ := by field_simp [hk₂]
      _ = k₁ / k₂ * (z 0 - l₁) := by
          rw [show k₂ * (z 1 - l₂) = k₁ * (z 0 - l₁) by linarith]; ring
  rw [hx2]; field_simp [hk₂]; ring

/-- Extended $4 \times 4$ Faddeev–Jackiw symplectic matrix $f^{(1)}$ on `Fin (3 + 1)`. -/
def compoundSpringSymplectic1 (k₁ k₂ : ℝ) : Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ :=
  Matrix.of fun I J ↦
    if (I = 0 ∨ I = 1) ∧ J = 2 then -1 else if I = 0 ∧ J = 3 then k₁
    else if I = 1 ∧ J = 3 then -k₂ else if I = 2 ∧ (J = 0 ∨ J = 1) then 1
    else if I = 3 ∧ J = 0 then -k₁ else if I = 3 ∧ J = 1 then k₂ else 0

theorem compoundSpringSymplectic1_def (k₁ k₂ : ℝ) :
    compoundSpringSymplectic1 k₁ k₂ = Matrix.of fun I J ↦
      if (I = 0 ∨ I = 1) ∧ J = 2 then -1 else if I = 0 ∧ J = 3 then k₁
      else if I = 1 ∧ J = 3 then -k₂ else if I = 2 ∧ (J = 0 ∨ J = 1) then 1
      else if I = 3 ∧ J = 0 then -k₁ else if I = 3 ∧ J = 1 then k₂ else 0 := by rfl

@[simp, grind =]
theorem compoundSpringSymplectic1_apply (k₁ k₂ : ℝ) (I J : Fin (3 + 1)) :
    compoundSpringSymplectic1 k₁ k₂ I J =
      if (I = 0 ∨ I = 1) ∧ J = 2 then -1 else if I = 0 ∧ J = 3 then k₁
      else if I = 1 ∧ J = 3 then -k₂ else if I = 2 ∧ (J = 0 ∨ J = 1) then 1
      else if I = 3 ∧ J = 0 then -k₁ else if I = 3 ∧ J = 1 then k₂ else 0 := by rfl

/-- `faddeevJackiwMatrix (compoundSpringOneForm1 ...)` equals `compoundSpringSymplectic1 k₁ k₂`. -/
theorem faddeevJackiwMatrix_compoundSpringOneForm1 (k₁ k₂ l₁ l₂ : ℝ) (z : Fin (3 + 1) → ℝ) :
    faddeevJackiwMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂) z =
      compoundSpringSymplectic1 k₁ k₂ := by
  rw [compoundSpringOneForm1_def]
  have hΩ0 : (fun x : Fin 3 → ℝ ↦ compoundSpringConstraintVec k₁ k₂ l₁ l₂ x 0) =
      compoundSpringConstraint k₁ k₂ l₁ l₂ :=
    funext fun x ↦ compoundSpringConstraintVec_zero k₁ k₂ l₁ l₂ x
  ext I J
  rcases csd_fin4_cases I with rfl | rfl | rfl | rfl <;>
    rcases csd_fin4_cases J with rfl | rfl | rfl | rfl <;>
    (simp only [faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_castAdd,
      faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_natAdd,
      faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_castAdd,
      faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_natAdd,
      faddeevJackiwMatrix_compoundSpringOneForm0, compoundSpringSymplectic0_apply,
      compoundSpringSymplectic1_apply, hΩ0, partialDeriv_compoundSpringConstraint]
     norm_num [Fin.ext_iff])

/-- `(compoundSpringSymplectic1 k₁ k₂).det = (k₁ + k₂) ^ 2`. -/
theorem det_compoundSpringSymplectic1 (k₁ k₂ : ℝ) :
    (compoundSpringSymplectic1 k₁ k₂).det = (k₁ + k₂) ^ 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, compoundSpringSymplectic1_apply,
    Fin.isValue]
  norm_num [Fin.succAbove, Fin.ext_iff]; ring

/-- True skew-symmetric $4 \times 4$ inverse matrix $[f^{(1)}]^{-1}$, with entry
$(2, 1) = -k_1 / (k_1 + k_2)$. -/
noncomputable def compoundSpringInverse1 (k₁ k₂ : ℝ) : Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ :=
  Matrix.of fun I J ↦
    if I = 0 ∧ J = 2 then k₂ / (k₁ + k₂) else if I = 0 ∧ J = 3 then -1 / (k₁ + k₂)
    else if I = 1 ∧ J = 2 then k₁ / (k₁ + k₂) else if I = 1 ∧ J = 3 then 1 / (k₁ + k₂)
    else if I = 2 ∧ J = 0 then -k₂ / (k₁ + k₂) else if I = 2 ∧ J = 1 then -k₁ / (k₁ + k₂)
    else if I = 3 ∧ J = 0 then 1 / (k₁ + k₂) else if I = 3 ∧ J = 1 then -1 / (k₁ + k₂) else 0

theorem compoundSpringInverse1_def (k₁ k₂ : ℝ) :
    compoundSpringInverse1 k₁ k₂ = Matrix.of fun I J ↦
      if I = 0 ∧ J = 2 then k₂ / (k₁ + k₂) else if I = 0 ∧ J = 3 then -1 / (k₁ + k₂)
      else if I = 1 ∧ J = 2 then k₁ / (k₁ + k₂) else if I = 1 ∧ J = 3 then 1 / (k₁ + k₂)
      else if I = 2 ∧ J = 0 then -k₂ / (k₁ + k₂) else if I = 2 ∧ J = 1 then -k₁ / (k₁ + k₂)
      else if I = 3 ∧ J = 0 then 1 / (k₁ + k₂) else if I = 3 ∧ J = 1 then -1 / (k₁ + k₂)
      else 0 := by rfl

@[simp, grind =]
theorem compoundSpringInverse1_apply (k₁ k₂ : ℝ) (I J : Fin (3 + 1)) :
    compoundSpringInverse1 k₁ k₂ I J =
      if I = 0 ∧ J = 2 then k₂ / (k₁ + k₂) else if I = 0 ∧ J = 3 then -1 / (k₁ + k₂)
      else if I = 1 ∧ J = 2 then k₁ / (k₁ + k₂) else if I = 1 ∧ J = 3 then 1 / (k₁ + k₂)
      else if I = 2 ∧ J = 0 then -k₂ / (k₁ + k₂) else if I = 2 ∧ J = 1 then -k₁ / (k₁ + k₂)
      else if I = 3 ∧ J = 0 then 1 / (k₁ + k₂) else if I = 3 ∧ J = 1 then -1 / (k₁ + k₂)
      else 0 := by rfl

private lemma csd_symplectic1_mul_inverse1 {k₁ k₂ : ℝ} (hk₁₂ : k₁ + k₂ ≠ 0) :
    compoundSpringSymplectic1 k₁ k₂ * compoundSpringInverse1 k₁ k₂ = 1 := by
  ext I J; rw [Matrix.mul_apply, Fin.sum_univ_four]
  rcases csd_fin4_num_cases I with rfl | rfl | rfl | rfl <;>
    rcases csd_fin4_num_cases J with rfl | rfl | rfl | rfl <;>
    (simp only [compoundSpringSymplectic1_apply, compoundSpringInverse1_apply, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and, or_true, true_or,
      or_self]; field_simp [hk₁₂]; ring)

private lemma csd_inverse1_transpose (k₁ k₂ : ℝ) :
    (compoundSpringInverse1 k₁ k₂).transpose = -compoundSpringInverse1 k₁ k₂ := by
  ext I J
  rcases csd_fin4_num_cases I with rfl | rfl | rfl | rfl <;>
    rcases csd_fin4_num_cases J with rfl | rfl | rfl | rfl <;>
    (simp only [Matrix.transpose_apply, Matrix.neg_apply, compoundSpringInverse1_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and]; ring)

/-- Whenever `k₁ + k₂ ≠ 0`, `faddeevJackiwBracketMatrix` equals `compoundSpringInverse1 k₁ k₂`. -/
theorem faddeevJackiwBracketMatrix_compoundSpringOneForm1 {k₁ k₂ : ℝ} (hk₁₂ : k₁ + k₂ ≠ 0)
    (l₁ l₂ : ℝ) (z : Fin (3 + 1) → ℝ) :
    faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂) z =
      compoundSpringInverse1 k₁ k₂ := by
  rw [faddeevJackiwBracketMatrix_def, faddeevJackiwMatrix_compoundSpringOneForm1]
  exact Matrix.inv_eq_right_inv (csd_symplectic1_mul_inverse1 hk₁₂)

/-- Whenever `k₁ + k₂ ≠ 0`, `faddeevJackiwBracketMatrix (compoundSpringOneForm1 ...)` is Poisson. -/
theorem isPoissonOperatorField_compoundSpringOneForm1 {k₁ k₂ : ℝ} (hk₁₂ : k₁ + k₂ ≠ 0)
    (l₁ l₂ : ℝ) :
    IsPoissonOperatorField (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂)) := by
  rw [show faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂) =
      fun _ ↦ compoundSpringInverse1 k₁ k₂ from
      funext (faddeevJackiwBracketMatrix_compoundSpringOneForm1 hk₁₂ l₁ l₂)]
  exact isPoissonOperatorField_const_of_transpose_eq_neg (csd_inverse1_transpose k₁ k₂)

/-- Candidate $4 \times 4$ matrix with `+k₁ / (k₁ + k₂)` at entry `(2, 1)`. -/
noncomputable def compoundSpringPaperEq16Matrix (k₁ k₂ : ℝ) :
    Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ :=
  Matrix.of fun I J ↦
    if I = 0 ∧ J = 2 then k₂ / (k₁ + k₂) else if I = 0 ∧ J = 3 then -1 / (k₁ + k₂)
    else if I = 1 ∧ J = 2 then k₁ / (k₁ + k₂) else if I = 1 ∧ J = 3 then 1 / (k₁ + k₂)
    else if I = 2 ∧ J = 0 then -k₂ / (k₁ + k₂) else if I = 2 ∧ J = 1 then k₁ / (k₁ + k₂)
    else if I = 3 ∧ J = 0 then 1 / (k₁ + k₂) else if I = 3 ∧ J = 1 then -1 / (k₁ + k₂) else 0

theorem compoundSpringPaperEq16Matrix_def (k₁ k₂ : ℝ) :
    compoundSpringPaperEq16Matrix k₁ k₂ = Matrix.of fun I J ↦
      if I = 0 ∧ J = 2 then k₂ / (k₁ + k₂) else if I = 0 ∧ J = 3 then -1 / (k₁ + k₂)
      else if I = 1 ∧ J = 2 then k₁ / (k₁ + k₂) else if I = 1 ∧ J = 3 then 1 / (k₁ + k₂)
      else if I = 2 ∧ J = 0 then -k₂ / (k₁ + k₂) else if I = 2 ∧ J = 1 then k₁ / (k₁ + k₂)
      else if I = 3 ∧ J = 0 then 1 / (k₁ + k₂) else if I = 3 ∧ J = 1 then -1 / (k₁ + k₂)
      else 0 := by rfl

@[simp, grind =]
theorem compoundSpringPaperEq16Matrix_apply (k₁ k₂ : ℝ) (I J : Fin (3 + 1)) :
    compoundSpringPaperEq16Matrix k₁ k₂ I J =
      if I = 0 ∧ J = 2 then k₂ / (k₁ + k₂) else if I = 0 ∧ J = 3 then -1 / (k₁ + k₂)
      else if I = 1 ∧ J = 2 then k₁ / (k₁ + k₂) else if I = 1 ∧ J = 3 then 1 / (k₁ + k₂)
      else if I = 2 ∧ J = 0 then -k₂ / (k₁ + k₂) else if I = 2 ∧ J = 1 then k₁ / (k₁ + k₂)
      else if I = 3 ∧ J = 0 then 1 / (k₁ + k₂) else if I = 3 ∧ J = 1 then -1 / (k₁ + k₂)
      else 0 := by rfl

/-- For `k₁ > 0` and `k₂ > 0`, `compoundSpringPaperEq16Matrix k₁ k₂` is not skew-symmetric. -/
theorem transpose_compoundSpringPaperEq16Matrix_ne_neg {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) :
    (compoundSpringPaperEq16Matrix k₁ k₂).transpose ≠ -compoundSpringPaperEq16Matrix k₁ k₂ := by
  intro h; have h12 := congrFun (congrFun h 1) 2
  simp only [Matrix.transpose_apply, Matrix.neg_apply, compoundSpringPaperEq16Matrix_apply,
    Fin.isValue] at h12
  norm_num [Fin.ext_iff] at h12
  have hpos : 0 < k₁ / (k₁ + k₂) := by positivity
  linarith

/-- Positive-parameter benchmark (`k₁ = 2, k₂ = 3`) refuting skew-symmetry of
`compoundSpringPaperEq16Matrix`. -/
theorem transpose_compoundSpringPaperEq16Matrix_benchmark_ne_neg :
    (compoundSpringPaperEq16Matrix 2 3).transpose ≠ -compoundSpringPaperEq16Matrix 2 3 :=
  transpose_compoundSpringPaperEq16Matrix_ne_neg (by norm_num) (by norm_num)

/-- For `k₁ > 0` and `k₂ > 0`, `compoundSpringPaperEq16Matrix k₁ k₂` is not a right inverse of
`compoundSpringSymplectic1 k₁ k₂`. -/
theorem compoundSpringSymplectic1_mul_paperEq16_ne_one {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) :
    compoundSpringSymplectic1 k₁ k₂ * compoundSpringPaperEq16Matrix k₁ k₂ ≠ 1 := by
  intro h; have h01 := congrFun (congrFun h 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_four] at h01
  simp only [compoundSpringSymplectic1_apply, compoundSpringPaperEq16Matrix_apply,
    Matrix.one_apply, Fin.isValue] at h01
  norm_num [Fin.ext_iff] at h01
  have hk₁₂ : (k₁ + k₂ : ℝ) ≠ 0 := by positivity
  rw [show -(k₁ / (k₁ + k₂)) + k₁ * (-1 / (k₁ + k₂)) = -(2 * k₁ / (k₁ + k₂)) by
    field_simp [hk₁₂]; ring] at h01
  have hpos : 0 < 2 * k₁ / (k₁ + k₂) := by positivity
  linarith

/-- Positive-parameter benchmark (`k₁ = 2, k₂ = 3`) refuting right inversion by
`compoundSpringPaperEq16Matrix`. -/
theorem compoundSpringSymplectic1_mul_paperEq16_benchmark_ne_one :
    compoundSpringSymplectic1 2 3 * compoundSpringPaperEq16Matrix 2 3 ≠ 1 :=
  compoundSpringSymplectic1_mul_paperEq16_ne_one (by norm_num) (by norm_num)

/-- Bracket $\{x_1, p_1\}_{\mathrm{FJ}} = k_2 / (k_1 + k_2)$ when `k₁ + k₂ ≠ 0`. -/
theorem compoundSpringBracket_x1_p1 {k₁ k₂ : ℝ} (hk₁₂ : k₁ + k₂ ≠ 0) (l₁ l₂ : ℝ)
    (z : Fin (3 + 1) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (fun y ↦ y 0) (fun y ↦ y 2) z = k₂ / (k₁ + k₂) := by
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_compoundSpringOneForm1 hk₁₂]
  simp

/-- Bracket $\{x_2, p_1\}_{\mathrm{FJ}} = k_1 / (k_1 + k_2)$ when `k₁ + k₂ ≠ 0`. -/
theorem compoundSpringBracket_x2_p1 {k₁ k₂ : ℝ} (hk₁₂ : k₁ + k₂ ≠ 0) (l₁ l₂ : ℝ)
    (z : Fin (3 + 1) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (fun y ↦ y 1) (fun y ↦ y 2) z = k₁ / (k₁ + k₂) := by
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_compoundSpringOneForm1 hk₁₂]
  simp

/-- Bracket $\{x_1, \lambda\}_{\mathrm{FJ}} = -1 / (k_1 + k_2)$ when `k₁ + k₂ ≠ 0`. -/
theorem compoundSpringBracket_x1_lam {k₁ k₂ : ℝ} (hk₁₂ : k₁ + k₂ ≠ 0) (l₁ l₂ : ℝ)
    (z : Fin (3 + 1) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (fun y ↦ y 0) (fun y ↦ y 3) z = -1 / (k₁ + k₂) := by
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_compoundSpringOneForm1 hk₁₂]
  simp

/-- Bracket $\{x_2, \lambda\}_{\mathrm{FJ}} = 1 / (k_1 + k_2)$ when `k₁ + k₂ ≠ 0`. -/
theorem compoundSpringBracket_x2_lam {k₁ k₂ : ℝ} (hk₁₂ : k₁ + k₂ ≠ 0) (l₁ l₂ : ℝ)
    (z : Fin (3 + 1) → ℝ) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (fun y ↦ y 1) (fun y ↦ y 3) z = 1 / (k₁ + k₂) := by
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_compoundSpringOneForm1 hk₁₂]
  simp

end BnwExtendedSystem

/-! ### 2. Equations of motion, closed-form harmonic solution, and variational verification -/

section EquationsOfMotionAndSolution

private lemma csd_pd_potential1 (I : Fin (3 + 1)) (m g k₁ k₂ l₁ : ℝ) (z : Fin (3 + 1) → ℝ) :
    partialDeriv I (compoundSpringPotential1 m g k₁ k₂ l₁) z =
      (2 * m)⁻¹ * (if I = 2 then 2 * z 2 else 0) -
        m * g * ((if I = 0 then 1 else 0) + (if I = 1 then 1 else 0)) +
        (1 / 2 * (k₁ + k₁ ^ 2 / k₂)) * (if I = 0 then 2 * (z 0 - l₁) else 0) := by
  let c₀ : ℝ := 1 / 2 * (k₁ + k₁ ^ 2 / k₂)
  have ht1 := (csd_diff_sub_sq 2 0 z).const_mul (2 * m)⁻¹
  have ht2 := ((csd_diff_coord 0 z).fun_add (csd_diff_coord 1 z)).const_mul (m * g)
  have ht3 := (csd_diff_sub_sq 0 l₁ z).const_mul c₀
  rw [show compoundSpringPotential1 m g k₁ k₂ l₁ = fun y ↦
      (2 * m)⁻¹ * (y 2 - 0) ^ 2 - (m * g) * (y 0 + y 1) + c₀ * (y 0 - l₁) ^ 2 from
      funext fun y ↦ by rw [compoundSpringPotential1_apply]; dsimp [c₀]; ring,
    partialDeriv_add I (ht1.fun_sub ht2) ht3, partialDeriv_sub I ht1 ht2,
    partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_const_mul,
    partialDeriv_add I (csd_diff_coord 0 z) (csd_diff_coord 1 z),
    csd_pd_sub_sq I 2 0 z, csd_pd_sub_sq I 0 l₁ z, csd_pd_coord I 0 z, csd_pd_coord I 1 z,
    sub_zero]

private lemma csd_hamVec1_phys {k₁ k₂ : ℝ} (hk₁₂ : k₁ + k₂ ≠ 0) (m g l₁ l₂ : ℝ)
    (z : Fin (3 + 1) → ℝ) (i : Fin 3) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (compoundSpringPotential1 m g k₁ k₂ l₁) z (Fin.castAdd 1 i) =
      (![k₂ / (k₁ + k₂) * ((2 * m)⁻¹ * (2 * z 2)), k₁ / (k₁ + k₂) * ((2 * m)⁻¹ * (2 * z 2)),
        -k₂ / (k₁ + k₂) * (-m * g + 1 / 2 * (k₁ + k₁ ^ 2 / k₂) * (2 * (z 0 - l₁))) +
          -k₁ / (k₁ + k₂) * (-m * g)] : Fin 3 → ℝ) i := by
  rw [noncanonicalHamiltonianVec_apply, faddeevJackiwBracketMatrix_compoundSpringOneForm1 hk₁₂,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rcases csd_fin3_cases i with rfl | rfl | rfl <;>
    first
    | (simp only [compoundSpringInverse1_apply, grad_apply, csd_pd_potential1,
        show Fin.castAdd 1 (0 : Fin 3) = 0 from rfl, show Fin.castAdd 1 (1 : Fin 3) = 1 from rfl,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and, zero_mul, mul_zero,
        add_zero, zero_add, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]; done)
    | (simp only [compoundSpringInverse1_apply, grad_apply, csd_pd_potential1,
        show Fin.castAdd 1 (2 : Fin 3) = 2 from rfl, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        and_self, and_false, false_and, zero_mul, mul_zero, add_zero, zero_add, zero_sub,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring)

/-- First equation of motion $\dot{x}_1 = \frac{k_2}{k_1 + k_2}\frac{p_1}{m}$
(`m ≠ 0`, `k₁ + k₂ ≠ 0`). -/
theorem compoundSpringHamiltonianVec_x1 {m k₁ k₂ : ℝ} (hm : m ≠ 0) (hk₁₂ : k₁ + k₂ ≠ 0)
    (g l₁ l₂ : ℝ) (z : Fin (3 + 1) → ℝ) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (compoundSpringPotential1 m g k₁ k₂ l₁) z 0 = k₂ / (k₁ + k₂) * (z 2 / m) := by
  rw [show (0 : Fin (3 + 1)) = Fin.castAdd 1 0 from rfl, csd_hamVec1_phys hk₁₂]
  dsimp; field_simp [hm, hk₁₂]

/-- Second equation $\dot{x}_2 = \frac{k_1}{k_1 + k_2}\frac{p_1}{m}$
(`m ≠ 0`, `k₁ + k₂ ≠ 0`). -/
theorem compoundSpringHamiltonianVec_x2 {m k₁ k₂ : ℝ} (hm : m ≠ 0) (hk₁₂ : k₁ + k₂ ≠ 0)
    (g l₁ l₂ : ℝ) (z : Fin (3 + 1) → ℝ) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (compoundSpringPotential1 m g k₁ k₂ l₁) z 1 = k₁ / (k₁ + k₂) * (z 2 / m) := by
  rw [show (1 : Fin (3 + 1)) = Fin.castAdd 1 1 from rfl, csd_hamVec1_phys hk₁₂]
  dsimp; field_simp [hm, hk₁₂]

/-- Momentum equation $\dot{p}_1 = mg - k_1(x_1 - l_1)$ (`k₂ ≠ 0`, `k₁ + k₂ ≠ 0`). -/
theorem compoundSpringHamiltonianVec_p1 {k₁ k₂ : ℝ} (hk₂ : k₂ ≠ 0) (hk₁₂ : k₁ + k₂ ≠ 0)
    (m g l₁ l₂ : ℝ) (z : Fin (3 + 1) → ℝ) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (compoundSpringPotential1 m g k₁ k₂ l₁) z 2 = m * g - k₁ * (z 0 - l₁) := by
  rw [show (2 : Fin (3 + 1)) = Fin.castAdd 1 2 from rfl, csd_hamVec1_phys hk₁₂]
  dsimp; field_simp [hk₂, hk₁₂]; ring

/-- Auxiliary multiplier velocity $\dot{\lambda} = \frac{k_1}{k_2}(x_1 - l_1)$ under the
reduced potential `compoundSpringPotential1` (`k₂ ≠ 0`, `k₁ + k₂ ≠ 0`). -/
theorem compoundSpringHamiltonianVec_lam {k₁ k₂ : ℝ} (hk₂ : k₂ ≠ 0) (hk₁₂ : k₁ + k₂ ≠ 0)
    (m g l₁ l₂ : ℝ) (z : Fin (3 + 1) → ℝ) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (compoundSpringPotential1 m g k₁ k₂ l₁) z 3 = k₁ / k₂ * (z 0 - l₁) := by
  rw [noncanonicalHamiltonianVec_apply, faddeevJackiwBracketMatrix_compoundSpringOneForm1 hk₁₂,
    Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  simp only [compoundSpringInverse1_apply, grad_apply, csd_pd_potential1, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, and_self, and_false, false_and, zero_mul, mul_zero, add_zero, zero_add, zero_sub]
  field_simp [hk₂, hk₁₂]; ring

/-- Combined physical equations of motion `(ẋ₁, ẋ₂, ṗ₁)` (`m, k₂, k₁ + k₂ ≠ 0`). -/
theorem bnwPhys_compoundSpringHamiltonianVec {m k₁ k₂ : ℝ} (hm : m ≠ 0) (hk₂ : k₂ ≠ 0)
    (hk₁₂ : k₁ + k₂ ≠ 0) (g l₁ l₂ : ℝ) (z : Fin (3 + 1) → ℝ) :
    bnwPhys (noncanonicalHamiltonianVec
        (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (compoundSpringPotential1 m g k₁ k₂ l₁) z) =
      ![k₂ / (k₁ + k₂) * (z 2 / m), k₁ / (k₁ + k₂) * (z 2 / m), m * g - k₁ * (z 0 - l₁)] := by
  ext i; rw [bnwPhys_apply]; rcases csd_fin3_cases i with rfl | rfl | rfl
  · exact compoundSpringHamiltonianVec_x1 hm hk₁₂ g l₁ l₂ z
  · exact compoundSpringHamiltonianVec_x2 hm hk₁₂ g l₁ l₂ z
  · exact compoundSpringHamiltonianVec_p1 hk₂ hk₁₂ m g l₁ l₂ z

/-- On `compoundSpringConstraint k₁ k₂ l₁ l₂ (bnwPhys z) = 0` (`k₂, k₁ + k₂ ≠ 0`), physical
components of the Hamiltonian vector field of `V^{(1)}` match `bnwLift 1 V^{(0)}`. -/
theorem compoundSpringHamiltonianVec_eq_bnwLift (m g k₁ : ℝ) {k₂ : ℝ} (l₁ l₂ : ℝ)
    {z : Fin (3 + 1) → ℝ} (hk₂ : k₂ ≠ 0) (hk₁₂ : k₁ + k₂ ≠ 0)
    (hΩ : compoundSpringConstraint k₁ k₂ l₁ l₂ (bnwPhys z) = 0) (i : Fin 3) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (compoundSpringPotential1 m g k₁ k₂ l₁) z (Fin.castAdd 1 i) =
      noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂))
        (bnwLift 1 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂)) z (Fin.castAdd 1 i) := by
  rw [csd_hamVec1_phys hk₁₂, noncanonicalHamiltonianVec_apply,
    faddeevJackiwBracketMatrix_compoundSpringOneForm1 hk₁₂, grad_bnwLift, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]
  have hp0 := bnwPhys_apply z 0; have hp1 := bnwPhys_apply z 1; have hp2 := bnwPhys_apply z 2
  have hl0 := liaoHuangVec_castAdd 1 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) (bnwPhys z) 0
  have hl1 := liaoHuangVec_castAdd 1 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) (bnwPhys z) 1
  have hl2 := liaoHuangVec_castAdd 1 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) (bnwPhys z) 2
  have hl3 := liaoHuangVec_natAdd 1 (compoundSpringPotential0 m g k₁ k₂ l₁ l₂) (bnwPhys z) 0
  change bnwPhys z 0 = z 0 at hp0; change bnwPhys z 1 = z 1 at hp1; change bnwPhys z 2 = z 2 at hp2
  change liaoHuangVec 1 _ _ 0 = _ at hl0; change liaoHuangVec 1 _ _ 1 = _ at hl1
  change liaoHuangVec 1 _ _ 2 = _ at hl2; change liaoHuangVec 1 _ _ 3 = 0 at hl3
  rw [compoundSpringConstraint_apply, hp0, hp1] at hΩ
  have hk : k₂ / 2 * (2 * (z 1 - l₂)) = k₁ * (z 0 - l₁) := by linarith
  rcases csd_fin3_cases i with rfl | rfl | rfl
  · simp only [compoundSpringInverse1_apply, hl0, hl1, hl2, hl3,
      partialDeriv_compoundSpringPotential0, hp2, show Fin.castAdd 1 (0 : Fin 3) = 0 from rfl,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and, Matrix.cons_val_zero]
    ring
  · simp only [compoundSpringInverse1_apply, hl0, hl1, hl2, hl3,
      partialDeriv_compoundSpringPotential0, hp2, show Fin.castAdd 1 (1 : Fin 3) = 1 from rfl,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring
  · simp only [compoundSpringInverse1_apply, hl0, hl1, hl2, hl3,
      partialDeriv_compoundSpringPotential0, hp0, hp1, show Fin.castAdd 1 (2 : Fin 3) = 2 from rfl,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, and_self, and_false, false_and, mul_zero, add_zero,
      zero_sub, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hk]; field_simp [hk₂, hk₁₂]; ring

/-- Natural angular frequency $\omega = \sqrt{\frac{k_1 k_2}{m(k_1 + k_2)}}$. -/
noncomputable def compoundSpringFreq (m k₁ k₂ : ℝ) : ℝ :=
  Real.sqrt (k₁ * k₂ / (m * (k₁ + k₂)))

theorem compoundSpringFreq_def (m k₁ k₂ : ℝ) :
    compoundSpringFreq m k₁ k₂ = Real.sqrt (k₁ * k₂ / (m * (k₁ + k₂))) := by rfl

/-- Positivity of `compoundSpringFreq m k₁ k₂` for `m > 0`, `k₁ > 0`, and `k₂ > 0`. -/
theorem compoundSpringFreq_pos {m k₁ k₂ : ℝ} (hm : 0 < m) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < compoundSpringFreq m k₁ k₂ := by
  rw [compoundSpringFreq_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- Closed-form trajectory $x_1(t)$ of the compound spring system. -/
noncomputable def compoundSpringSolX1 (m g k₁ k₂ l₁ C₁ C₂ t : ℝ) : ℝ :=
  C₂ * Real.cos (compoundSpringFreq m k₁ k₂ * t) +
    compoundSpringFreq m k₁ k₂ / k₁ * C₁ * Real.sin (compoundSpringFreq m k₁ k₂ * t) +
    l₁ + m * g / k₁

theorem compoundSpringSolX1_def (m g k₁ k₂ l₁ C₁ C₂ t : ℝ) :
    compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t =
      C₂ * Real.cos (compoundSpringFreq m k₁ k₂ * t) +
        compoundSpringFreq m k₁ k₂ / k₁ * C₁ * Real.sin (compoundSpringFreq m k₁ k₂ * t) +
        l₁ + m * g / k₁ := by rfl

/-- Closed-form momentum trajectory $p_1(t)$ of the compound spring system. -/
noncomputable def compoundSpringSolP1 (m k₁ k₂ C₁ C₂ t : ℝ) : ℝ :=
  C₁ * Real.cos (compoundSpringFreq m k₁ k₂ * t) -
    k₁ / compoundSpringFreq m k₁ k₂ * C₂ * Real.sin (compoundSpringFreq m k₁ k₂ * t)

theorem compoundSpringSolP1_def (m k₁ k₂ C₁ C₂ t : ℝ) :
    compoundSpringSolP1 m k₁ k₂ C₁ C₂ t =
      C₁ * Real.cos (compoundSpringFreq m k₁ k₂ * t) -
        k₁ / compoundSpringFreq m k₁ k₂ * C₂ * Real.sin (compoundSpringFreq m k₁ k₂ * t) := by rfl

/-- Closed-form second coordinate trajectory $x_2(t) = l_2 + \frac{k_1}{k_2}(x_1(t) - l_1)$. -/
noncomputable def compoundSpringSolX2 (m g k₁ k₂ l₁ l₂ C₁ C₂ t : ℝ) : ℝ :=
  l₂ + k₁ / k₂ * (compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t - l₁)

theorem compoundSpringSolX2_def (m g k₁ k₂ l₁ l₂ C₁ C₂ t : ℝ) :
    compoundSpringSolX2 m g k₁ k₂ l₁ l₂ C₁ C₂ t =
      l₂ + k₁ / k₂ * (compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t - l₁) := by rfl

/-- Closed-form auxiliary multiplier trajectory $\lambda(t)$ integrating
$\dot{\lambda}(t) = \frac{k_1}{k_2}(x_1(t) - l_1)$. -/
noncomputable def compoundSpringSolLam (m g k₁ k₂ C₁ C₂ lam₀ t : ℝ) : ℝ :=
  -(C₁ / k₂) * Real.cos (compoundSpringFreq m k₁ k₂ * t) +
    k₁ / (k₂ * compoundSpringFreq m k₁ k₂) * C₂ * Real.sin (compoundSpringFreq m k₁ k₂ * t) +
    m * g / k₂ * t + lam₀

theorem compoundSpringSolLam_def (m g k₁ k₂ C₁ C₂ lam₀ t : ℝ) :
    compoundSpringSolLam m g k₁ k₂ C₁ C₂ lam₀ t =
      -(C₁ / k₂) * Real.cos (compoundSpringFreq m k₁ k₂ * t) +
        k₁ / (k₂ * compoundSpringFreq m k₁ k₂) * C₂ * Real.sin (compoundSpringFreq m k₁ k₂ * t) +
        m * g / k₂ * t + lam₀ := by rfl

private lemma csd_freq_sq {m k₁ k₂ : ℝ} (hm : 0 < m) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    compoundSpringFreq m k₁ k₂ ^ 2 = k₁ * k₂ / (m * (k₁ + k₂)) := by
  rw [compoundSpringFreq_def]; exact Real.sq_sqrt (by positivity)

private lemma csd_hasDerivAt_osc (ω a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * Real.cos (ω * s) + b * Real.sin (ω * s))
      (a * (-Real.sin (ω * t) * ω) + b * (Real.cos (ω * t) * ω)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) (ω * 1) t := (hasDerivAt_id' t).const_mul ω
  rw [mul_one] at hlin
  exact (((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul a).add
    (((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul b)

/-- Time derivative $\dot{x}_1 = \frac{k_2}{k_1 + k_2}\frac{p_1}{m}$ (`m, k₁, k₂ > 0`). -/
theorem hasDerivAt_compoundSpringSolX1 {m k₁ k₂ : ℝ} (hm : 0 < m) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (g l₁ C₁ C₂ t : ℝ) :
    HasDerivAt (compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂)
      (k₂ / (k₁ + k₂) * (compoundSpringSolP1 m k₁ k₂ C₁ C₂ t / m)) t := by
  set ω := compoundSpringFreq m k₁ k₂
  have hω : ω ≠ 0 := (compoundSpringFreq_pos hm hk₁ hk₂).ne'
  rw [show compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ = fun s ↦
      (C₂ * Real.cos (ω * s) + ω / k₁ * C₁ * Real.sin (ω * s)) + l₁ + m * g / k₁ from
    funext fun s ↦ compoundSpringSolX1_def m g k₁ k₂ l₁ C₁ C₂ s]
  refine (((csd_hasDerivAt_osc ω C₂ (ω / k₁ * C₁) t).add_const l₁).add_const
    (m * g / k₁)).congr_deriv ?_
  rw [compoundSpringSolP1_def]; have hm_ne : m ≠ 0 := hm.ne'; have hk₁_ne : k₁ ≠ 0 := hk₁.ne'
  have hk₁₂_ne : k₁ + k₂ ≠ 0 := by positivity
  have hcoeff : ω / k₁ * ω = k₂ / (k₁ + k₂) / m := by
    calc ω / k₁ * ω = ω ^ 2 / k₁ := by ring
      _ = (k₁ * k₂ / (m * (k₁ + k₂))) / k₁ := by rw [csd_freq_sq hm hk₁ hk₂]
      _ = k₂ / (k₁ + k₂) / m := by field_simp [hm_ne, hk₁_ne, hk₁₂_ne]
  have hsin_c : (k₂ / (k₁ + k₂) / m) * (k₁ / ω) = ω := by
    rw [← hcoeff]; field_simp [hω, hk₁_ne]
  calc C₂ * (-Real.sin (ω * t) * ω) + ω / k₁ * C₁ * (Real.cos (ω * t) * ω)
      = (ω / k₁ * ω) * C₁ * Real.cos (ω * t) - ω * C₂ * Real.sin (ω * t) := by ring
    _ = (k₂ / (k₁ + k₂) / m) * C₁ * Real.cos (ω * t) -
          (k₂ / (k₁ + k₂) / m) * (k₁ / ω) * C₂ * Real.sin (ω * t) := by rw [hcoeff, hsin_c]
    _ = k₂ / (k₁ + k₂) *
          ((C₁ * Real.cos (ω * t) - k₁ / ω * C₂ * Real.sin (ω * t)) / m) := by ring

/-- For `m, k₁, k₂ > 0`, `compoundSpringSolP1` satisfies $\dot{p}_1 = mg - k_1(x_1 - l_1)$. -/
theorem hasDerivAt_compoundSpringSolP1 {m k₁ k₂ : ℝ} (hm : 0 < m) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (g l₁ C₁ C₂ t : ℝ) :
    HasDerivAt (compoundSpringSolP1 m k₁ k₂ C₁ C₂)
      (m * g - k₁ * (compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t - l₁)) t := by
  have hω : compoundSpringFreq m k₁ k₂ ≠ 0 := (compoundSpringFreq_pos hm hk₁ hk₂).ne'
  have hk₁_ne : k₁ ≠ 0 := hk₁.ne'
  rw [show compoundSpringSolP1 m k₁ k₂ C₁ C₂ = fun s ↦
      C₁ * Real.cos (compoundSpringFreq m k₁ k₂ * s) +
        (-(k₁ / compoundSpringFreq m k₁ k₂ * C₂)) * Real.sin (compoundSpringFreq m k₁ k₂ * s) from
    funext fun s ↦ by rw [compoundSpringSolP1_def]; ring]
  refine (csd_hasDerivAt_osc (compoundSpringFreq m k₁ k₂) C₁
    (-(k₁ / compoundSpringFreq m k₁ k₂ * C₂)) t).congr_deriv ?_
  rw [compoundSpringSolX1_def]; field_simp [hω, hk₁_ne]; ring

/-- Time derivative $\dot{x}_2 = \frac{k_1}{k_1 + k_2}\frac{p_1}{m}$ (`m, k₁, k₂ > 0`). -/
theorem hasDerivAt_compoundSpringSolX2 {m k₁ k₂ : ℝ} (hm : 0 < m) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (g l₁ l₂ C₁ C₂ t : ℝ) :
    HasDerivAt (compoundSpringSolX2 m g k₁ k₂ l₁ l₂ C₁ C₂)
      (k₁ / (k₁ + k₂) * (compoundSpringSolP1 m k₁ k₂ C₁ C₂ t / m)) t := by
  have hx1 := hasDerivAt_compoundSpringSolX1 hm hk₁ hk₂ g l₁ C₁ C₂ t
  rw [show compoundSpringSolX2 m g k₁ k₂ l₁ l₂ C₁ C₂ =
      fun s ↦ l₂ + k₁ / k₂ * (compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ s - l₁) from
    funext fun s ↦ compoundSpringSolX2_def m g k₁ k₂ l₁ l₂ C₁ C₂ s]
  refine (((hx1.sub_const l₁).const_mul (k₁ / k₂)).const_add l₂).congr_deriv ?_
  have hk₂_ne : k₂ ≠ 0 := hk₂.ne'; have hk₁₂_ne : k₁ + k₂ ≠ 0 := by positivity
  field_simp [hk₂_ne, hk₁₂_ne]

/-- Time derivative $\dot{\lambda} = \frac{k_1}{k_2}(x_1 - l_1)$ (`m, k₁, k₂ > 0`). -/
theorem hasDerivAt_compoundSpringSolLam {m k₁ k₂ : ℝ} (hm : 0 < m) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (g l₁ C₁ C₂ lam₀ t : ℝ) :
    HasDerivAt (compoundSpringSolLam m g k₁ k₂ C₁ C₂ lam₀)
      (k₁ / k₂ * (compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t - l₁)) t := by
  have hω : compoundSpringFreq m k₁ k₂ ≠ 0 := (compoundSpringFreq_pos hm hk₁ hk₂).ne'
  have hk₁_ne : k₁ ≠ 0 := hk₁.ne'; have hk₂_ne : k₂ ≠ 0 := hk₂.ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ m * g / k₂ * s) (m * g / k₂ * 1) t :=
    (hasDerivAt_id' t).const_mul (m * g / k₂)
  rw [show compoundSpringSolLam m g k₁ k₂ C₁ C₂ lam₀ = fun s ↦
      ((-(C₁ / k₂)) * Real.cos (compoundSpringFreq m k₁ k₂ * s) +
        (k₁ / (k₂ * compoundSpringFreq m k₁ k₂) * C₂) *
          Real.sin (compoundSpringFreq m k₁ k₂ * s)) + m * g / k₂ * s + lam₀ from
    funext fun s ↦ compoundSpringSolLam_def m g k₁ k₂ C₁ C₂ lam₀ s]
  refine (((csd_hasDerivAt_osc (compoundSpringFreq m k₁ k₂) (-(C₁ / k₂))
    (k₁ / (k₂ * compoundSpringFreq m k₁ k₂) * C₂) t).add hlin).add_const lam₀).congr_deriv ?_
  rw [compoundSpringSolX1_def]; field_simp [hω, hk₁_ne, hk₂_ne]; ring

/-- For `k₂ ≠ 0`, `(x₁(t), x₂(t), p₁(t))` satisfies `compoundSpringConstraint` for all `t`. -/
theorem compoundSpringConstraint_sol (m g k₁ : ℝ) {k₂ : ℝ} (hk₂ : k₂ ≠ 0) (l₁ l₂ C₁ C₂ t : ℝ) :
    compoundSpringConstraint k₁ k₂ l₁ l₂
      ![compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t,
        compoundSpringSolX2 m g k₁ k₂ l₁ l₂ C₁ C₂ t,
        compoundSpringSolP1 m k₁ k₂ C₁ C₂ t] = 0 := by
  rw [compoundSpringConstraint_apply, compoundSpringSolX2_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hk₂]; ring

/-- Initial position value at `t = 0`: `x₁(0) = C₂ + l₁ + m * g / k₁`. -/
@[simp, grind =]
theorem compoundSpringSolX1_zero (m g k₁ k₂ l₁ C₁ C₂ : ℝ) :
    compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ 0 = C₂ + l₁ + m * g / k₁ := by
  rw [compoundSpringSolX1_def]; simp

/-- Initial momentum value at `t = 0`: `p₁(0) = C₁`. -/
@[simp, grind =]
theorem compoundSpringSolP1_zero (m k₁ k₂ C₁ C₂ : ℝ) :
    compoundSpringSolP1 m k₁ k₂ C₁ C₂ 0 = C₁ := by
  rw [compoundSpringSolP1_def]; simp

/-- Extended four-component phase-space trajectory
`z(t) = ![x₁(t), x₂(t), p₁(t), λ(t)] : Fin (3 + 1) → ℝ`. -/
noncomputable def compoundSpringSolExtended (m g k₁ k₂ l₁ l₂ C₁ C₂ lam₀ t : ℝ) :
    Fin (3 + 1) → ℝ :=
  ![compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t,
    compoundSpringSolX2 m g k₁ k₂ l₁ l₂ C₁ C₂ t,
    compoundSpringSolP1 m k₁ k₂ C₁ C₂ t,
    compoundSpringSolLam m g k₁ k₂ C₁ C₂ lam₀ t]

theorem compoundSpringSolExtended_def (m g k₁ k₂ l₁ l₂ C₁ C₂ lam₀ t : ℝ) :
    compoundSpringSolExtended m g k₁ k₂ l₁ l₂ C₁ C₂ lam₀ t =
      ![compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t,
        compoundSpringSolX2 m g k₁ k₂ l₁ l₂ C₁ C₂ t,
        compoundSpringSolP1 m k₁ k₂ C₁ C₂ t,
        compoundSpringSolLam m g k₁ k₂ C₁ C₂ lam₀ t] := by rfl

@[simp, grind =]
theorem compoundSpringSolExtended_apply (m g k₁ k₂ l₁ l₂ C₁ C₂ lam₀ t : ℝ) (I : Fin (3 + 1)) :
    compoundSpringSolExtended m g k₁ k₂ l₁ l₂ C₁ C₂ lam₀ t I =
      (![compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t,
        compoundSpringSolX2 m g k₁ k₂ l₁ l₂ C₁ C₂ t,
        compoundSpringSolP1 m k₁ k₂ C₁ C₂ t,
        compoundSpringSolLam m g k₁ k₂ C₁ C₂ lam₀ t] : Fin (3 + 1) → ℝ) I := by rfl

/-- First-order Faddeev–Jackiw equation of motion
`f^{(1)}(z(t)) *ᵥ deriv z t = ∇ V^{(1)}(z(t))` along `compoundSpringSolExtended`
(`m, k₁, k₂ > 0`). -/
theorem faddeevJackiwEOM_compoundSpringSolExtended {m k₁ k₂ : ℝ} (hm : 0 < m) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (g l₁ l₂ C₁ C₂ lam₀ t : ℝ) :
    let z := compoundSpringSolExtended m g k₁ k₂ l₁ l₂ C₁ C₂ lam₀
    (faddeevJackiwMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂) (z t)).mulVec (deriv z t) =
      grad (compoundSpringPotential1 m g k₁ k₂ l₁) (z t) := by
  intro z
  have hm_ne : m ≠ 0 := hm.ne'; have hk₂_ne : k₂ ≠ 0 := hk₂.ne'
  have hk₁₂ : k₁ + k₂ ≠ 0 := by positivity
  have hdet : (faddeevJackiwMatrix (compoundSpringOneForm1 k₁ k₂ l₁ l₂) (z t)).det ≠ 0 := by
    rw [faddeevJackiwMatrix_compoundSpringOneForm1, det_compoundSpringSymplectic1]; positivity
  have hz : HasDerivAt z
      ![k₂ / (k₁ + k₂) * (compoundSpringSolP1 m k₁ k₂ C₁ C₂ t / m),
        k₁ / (k₁ + k₂) * (compoundSpringSolP1 m k₁ k₂ C₁ C₂ t / m),
        m * g - k₁ * (compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t - l₁),
        k₁ / k₂ * (compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t - l₁)] t := by
    rw [hasDerivAt_pi]; intro I; rcases csd_fin4_num_cases I with rfl | rfl | rfl | rfl
    · exact hasDerivAt_compoundSpringSolX1 hm hk₁ hk₂ g l₁ C₁ C₂ t
    · exact hasDerivAt_compoundSpringSolX2 hm hk₁ hk₂ g l₁ l₂ C₁ C₂ t
    · exact hasDerivAt_compoundSpringSolP1 hm hk₁ hk₂ g l₁ C₁ C₂ t
    · exact hasDerivAt_compoundSpringSolLam hm hk₁ hk₂ g l₁ C₁ C₂ lam₀ t
  rw [faddeevJackiwMatrix_mulVec_eq_grad_iff hdet, hz.deriv]
  ext I; rcases csd_fin4_num_cases I with rfl | rfl | rfl | rfl
  · exact (compoundSpringHamiltonianVec_x1 hm_ne hk₁₂ g l₁ l₂ (z t)).symm
  · exact (compoundSpringHamiltonianVec_x2 hm_ne hk₁₂ g l₁ l₂ (z t)).symm
  · exact (compoundSpringHamiltonianVec_p1 hk₂_ne hk₁₂ m g l₁ l₂ (z t)).symm
  · exact (compoundSpringHamiltonianVec_lam hk₂_ne hk₁₂ m g l₁ l₂ (z t)).symm

/-- Concrete benchmark for `faddeevJackiwEOM_compoundSpringSolExtended` at
`m = 1, g = 9.8, k₁ = 2, k₂ = 3`. -/
theorem faddeevJackiwEOM_compoundSpringSolExtended_benchmark (l₁ l₂ C₁ C₂ lam₀ t : ℝ) :
    let z := compoundSpringSolExtended 1 9.8 2 3 l₁ l₂ C₁ C₂ lam₀
    (faddeevJackiwMatrix (compoundSpringOneForm1 2 3 l₁ l₂) (z t)).mulVec (deriv z t) =
      grad (compoundSpringPotential1 1 9.8 2 3 l₁) (z t) :=
  faddeevJackiwEOM_compoundSpringSolExtended (by norm_num) (by norm_num) (by norm_num)
    9.8 l₁ l₂ C₁ C₂ lam₀ t

/-- Configuration-space trajectory `q(t) = ![x₁(t), x₂(t)] : Fin 2 → ℝ`. -/
noncomputable def compoundSpringSolCurve (m g k₁ k₂ l₁ l₂ C₁ C₂ t : ℝ) : Fin 2 → ℝ :=
  ![compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t, compoundSpringSolX2 m g k₁ k₂ l₁ l₂ C₁ C₂ t]

theorem compoundSpringSolCurve_def (m g k₁ k₂ l₁ l₂ C₁ C₂ t : ℝ) :
    compoundSpringSolCurve m g k₁ k₂ l₁ l₂ C₁ C₂ t =
      ![compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t,
        compoundSpringSolX2 m g k₁ k₂ l₁ l₂ C₁ C₂ t] := by rfl

@[simp, grind =]
theorem compoundSpringSolCurve_apply (m g k₁ k₂ l₁ l₂ C₁ C₂ t : ℝ) (j : Fin 2) :
    compoundSpringSolCurve m g k₁ k₂ l₁ l₂ C₁ C₂ t j =
      (![compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t,
        compoundSpringSolX2 m g k₁ k₂ l₁ l₂ C₁ C₂ t] : Fin 2 → ℝ) j := by rfl

private noncomputable def csd_dotCLM2 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 2, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)

private lemma csd_dotCLM2_apply (p w : Fin 2 → ℝ) : csd_dotCLM2 p w = dotProduct p w := by
  simp only [csd_dotCLM2, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

/-- Second-order Euler–Lagrange verification for `compoundSpringSolCurve` (`m, k₁, k₂ > 0`). -/
theorem eulerLagrange_compoundSpringSolCurve {m k₁ k₂ : ℝ} (hm : 0 < m) (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂) (g l₁ l₂ C₁ C₂ t : ℝ) :
    let q := compoundSpringSolCurve m g k₁ k₂ l₁ l₂ C₁ C₂
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ compoundSpringLagrangian m g k₁ k₂ l₁ l₂ (q s, u))
        (deriv q s))
      (fderiv ℝ (fun y ↦ compoundSpringLagrangian m g k₁ k₂ l₁ l₂ (y, deriv q t)) (q t)) t := by
  intro q; have hm_ne : m ≠ 0 := hm.ne'; have hk₂_ne : k₂ ≠ 0 := hk₂.ne'
  have hk₁₂_ne : k₁ + k₂ ≠ 0 := by positivity
  have hq_deriv : ∀ s : ℝ, HasDerivAt q
      ![k₂ / (k₁ + k₂) * (compoundSpringSolP1 m k₁ k₂ C₁ C₂ s / m),
        k₁ / (k₁ + k₂) * (compoundSpringSolP1 m k₁ k₂ C₁ C₂ s / m)] s := fun s ↦ by
    rw [hasDerivAt_pi]; intro j; fin_cases j
    · exact hasDerivAt_compoundSpringSolX1 hm hk₁ hk₂ g l₁ C₁ C₂ s
    · exact hasDerivAt_compoundSpringSolX2 hm hk₁ hk₂ g l₁ l₂ C₁ C₂ s
  have hvel : (fun s ↦ fderiv ℝ
      (fun u ↦ compoundSpringLagrangian m g k₁ k₂ l₁ l₂ (q s, u)) (deriv q s)) =
      fun s ↦ csd_dotCLM2
        ![compoundSpringSolP1 m k₁ k₂ C₁ C₂ s, compoundSpringSolP1 m k₁ k₂ C₁ C₂ s] := by
    ext s w
    rw [fderiv_apply_eq_dotProduct_grad, ← lagrangianMomentum_def, (hq_deriv s).deriv,
      lagrangianMomentum_compoundSpringLagrangian, csd_dotCLM2_apply]
    congr 1; ext j; fin_cases j <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hm_ne, hk₁₂_ne]; ring)
  have hp_vec : HasDerivAt (fun s ↦ (![compoundSpringSolP1 m k₁ k₂ C₁ C₂ s,
        compoundSpringSolP1 m k₁ k₂ C₁ C₂ s] : Fin 2 → ℝ))
      ![m * g - k₁ * (compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t - l₁),
        m * g - k₁ * (compoundSpringSolX1 m g k₁ k₂ l₁ C₁ C₂ t - l₁)] t := by
    rw [hasDerivAt_pi]; intro j
    fin_cases j <;> exact hasDerivAt_compoundSpringSolP1 hm hk₁ hk₂ g l₁ C₁ C₂ t
  rw [hvel]; refine (csd_dotCLM2.hasFDerivAt.comp_hasDerivAt t hp_vec).congr_deriv ?_
  ext w
  rw [csd_dotCLM2_apply, fderiv_apply_eq_dotProduct_grad, grad_compoundSpringLagrangian_pos]
  congr 1; ext j; fin_cases j
  · rfl
  · dsimp only [q]
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      compoundSpringSolCurve_apply, compoundSpringSolX2_def]
    field_simp [hk₂_ne]; ring

/-- Concrete non-vacuity sanity check for `eulerLagrange_compoundSpringSolCurve` at
`m = 1, g = 9.8, k₁ = 2, k₂ = 3`. -/
theorem eulerLagrange_compoundSpringSolCurve_benchmark (l₁ l₂ C₁ C₂ t : ℝ) :
    let q := compoundSpringSolCurve 1 9.8 2 3 l₁ l₂ C₁ C₂
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ compoundSpringLagrangian 1 9.8 2 3 l₁ l₂ (q s, u))
        (deriv q s))
      (fderiv ℝ (fun y ↦ compoundSpringLagrangian 1 9.8 2 3 l₁ l₂ (y, deriv q t)) (q t)) t :=
  eulerLagrange_compoundSpringSolCurve (by norm_num) (by norm_num) (by norm_num) 9.8 l₁ l₂ C₁ C₂ t

end EquationsOfMotionAndSolution

end Papers.arxiv_2311_09407
