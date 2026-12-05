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

public import Papers.arxiv_2311_09407.PendulumSpringsConstraint

import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.ConstraintReduction
import PaperLib.Dynamics.Hamiltonian.FaddeevJackiw.PoissonBracket
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pendulum and Two Springs: Symplectic Extension, Generalized Brackets, and Dynamics

Formalization under standard Lean axioms of the second half of Section 2.2 (*Pendulum and two
springs*, equations `\label{27}` through `\label{31}`, and the reduced equations of
motion) of Jorge Paulin Fuente, Carlos Manuel López Arellano, and Jaime Manuel Cabrera, *Singular
Lagrangians and the Faddeev-Jackiw Formalism in Classical Mechanics*
(`Main.tex`, `arXiv:2311.09407v1`).

## Main declarations

- **Extended Lagrangian, reduced potential, and constraint branch (`\label{27}`–`\label{28}`)**:
  `pendulumSpringsRadius`, `IsPendulumBranch`, `isPendulumBranch_iff_sin_cos`,
  `pendulumSpringsConstraint_of_isPendulumBranch`, `pendulumSpringsPotential1`,
  `faddeevJackiwLagrangian_pendulumSprings1`, `pendulumSpringsPotential1_eq_bnwLift_of_cos`,
  `pendulumSpringsPotential1_eq_bnwLift`.
- **Extended $6 \times 6$ symplectic matrix and determinant**:
  `pendulumSpringsBlockA`, `pendulumSpringsSymplectic1`,
  `faddeevJackiwMatrix_pendulumSpringsOneForm1`, `det_pendulumSpringsBlockA`,
  `det_pendulumSpringsSymplectic1`, `pendulumSpringsPaperEq29Matrix`,
  `faddeevJackiwMatrix_pendulumSpringsOneForm1_ne_paperEq29`,
  `faddeevJackiwMatrix_pendulumSpringsOneForm1_benchmark_ne_paperEq29`,
  `transpose_pendulumSpringsPaperEq29Matrix_ne_neg`,
  `transpose_pendulumSpringsPaperEq29Matrix_benchmark_ne_neg`.
- **Anti-diagonal block inverse and Poisson bracket operator (`\label{30}`–`\label{31}`)**:
  `pendulumSpringsBlockF`, `pendulumSpringsBlockA_mul_transpose_blockF`,
  `pendulumSpringsSymplectic1_mul_antiDiagBlockF`,
  `antiDiagBlockF_mul_pendulumSpringsSymplectic1`,
  `pendulumSpringsPaperEq29Matrix_mul_antiDiagBlockF_ne_one`,
  `faddeevJackiwBracketMatrix_pendulumSpringsOneForm1`,
  `isSkewSymmetricOperatorField_pendulumSpringsOneForm1`, `pendulumSpringsPaperBlockEq31`,
  `pendulumSpringsPaperBlockEq31_eq_blockF`.
- **Simplified Faddeev–Jackiw brackets & reduced dynamics**:
  `pendulumSpringsBracket_x_px`, `pendulumSpringsBracket_x_py`, `pendulumSpringsBracket_y_px`,
  `pendulumSpringsBracket_y_py`, `pendulumSpringsBracket_theta_px`,
  `pendulumSpringsBracket_theta_py`, `pendulumSpringsBracket_x_lam`,
  `pendulumSpringsBracket_y_lam`, `pendulumSpringsBracket_theta_lam`,
  `partialDeriv_pendulumSpringsPotential1`, `pendulumSpringsHamiltonianVec_phys_eq_bnwLift`,
  `pendulumSpringsHamiltonianVec_x`, `pendulumSpringsHamiltonianVec_px`,
  `pendulumSpringsHamiltonianVec_y`, `pendulumSpringsHamiltonianVec_py`,
  `pendulumSpringsHamiltonianVec_bnwLift_x`, `pendulumSpringsHamiltonianVec_bnwLift_px`,
  `pendulumSpringsHamiltonianVec_bnwLift_y`, `pendulumSpringsHamiltonianVec_bnwLift_py`,
  `exists_pendulumSprings_reduced_dynamics_witness`.

## Source correspondence

From `Main.tex` (`arXiv:2311.09407v1`, Section 2.2, lines 335–393):
- `\label{27}`–`\label{28}`: `faddeevJackiwLagrangian_pendulumSprings1`,
  `pendulumSpringsPotential1`, `pendulumSpringsPotential1_eq_bnwLift`.
- `\label{29}`: `pendulumSpringsBlockA`, `pendulumSpringsSymplectic1`,
  `faddeevJackiwMatrix_pendulumSpringsOneForm1`, `det_pendulumSpringsSymplectic1`.
- `\label{30}`–`\label{31}`: `pendulumSpringsBlockF`,
  `faddeevJackiwBracketMatrix_pendulumSpringsOneForm1`, `pendulumSpringsPaperBlockEq31`,
  `pendulumSpringsPaperBlockEq31_eq_blockF`.
- `\label{FJ1}` & lines 387–392: `IsPendulumBranch`, the nine `pendulumSpringsBracket_*` theorems,
  and the four reduced equations of motion for both `pendulumSpringsPotential1` and
  `bnwLift 1 (pendulumSpringsPotential0 m g k l d)`.

## Formalization Notes

1. `\label{29}` (`Main.tex`, `arXiv:2311.09407v1`, lines 345–358):
   both entry `(2, 5)` (`(θ, λ)`) and entry `(5, 2)` (`(λ, θ)`) of $f^{(1)}$ are printed with a
   minus sign as $-2kl(y\cos\theta - x\sin\theta)$, whereas $f^{(1)}_{2, 5} =
   \partial_\theta \Omega^{(0)}_1 = +2kl(y\cos\theta - x\sin\theta)$
   (`pendulumSpringsSymplectic1` vs. `pendulumSpringsPaperEq29Matrix`). For $k \neq 0$,
   $l \neq 0$, and $y\cos\theta \neq x\sin\theta$, the printed matrix differs from
   `faddeevJackiwMatrix (pendulumSpringsOneForm1 k l)`, fails skew-symmetry, and is not inverted
   by `\label{30}`–`\label{31}` (`faddeevJackiwMatrix_pendulumSpringsOneForm1_ne_paperEq29`,
   `transpose_pendulumSpringsPaperEq29Matrix_ne_neg`,
   `pendulumSpringsPaperEq29Matrix_mul_antiDiagBlockF_ne_one`).
-/

public section

namespace Papers.arxiv_2311_09407

open Dynamics PaperLib.Dynamics
open scoped Matrix

private lemma psd_diff_coord {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j) x :=
  differentiableAt_apply (𝕜 := ℝ) j x

private lemma psd_pd_coord {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [partialDeriv_coord_self]; simp
  · rw [partialDeriv_coord_of_ne hij]; simp [hij]

private lemma psd_diff_sq {n : ℕ} (j : Fin n) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ y j ^ 2) x := by
  rw [show (fun y : Fin n → ℝ ↦ y j ^ 2) = fun y ↦ y j * y j from funext fun y ↦ sq (y j)]
  exact (psd_diff_coord j x).fun_mul (psd_diff_coord j x)

private lemma psd_pd_sq {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j ^ 2) x = if i = j then 2 * x j else 0 := by
  rw [show (fun y : Fin n → ℝ ↦ y j ^ 2) = fun y ↦ y j * y j from funext fun y ↦ sq (y j),
    partialDeriv_mul i (psd_diff_coord j x) (psd_diff_coord j x), psd_pd_coord]
  split_ifs <;> ring

private lemma psd_bnwPhys (z : Fin (5 + 1) → ℝ) :
    bnwPhys z 0 = z 0 ∧ bnwPhys z 1 = z 1 ∧ bnwPhys z 2 = z 2 ∧
      bnwPhys z 3 = z 3 ∧ bnwPhys z 4 = z 4 :=
  ⟨bnwPhys_apply z 0, bnwPhys_apply z 1, bnwPhys_apply z 2,
    bnwPhys_apply z 3, bnwPhys_apply z 4⟩

private lemma psd_fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

private lemma psd_fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> decide

private lemma psd_fin6_num_cases (I : Fin (5 + 1)) :
    I = 0 ∨ I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 ∨ I = 5 := by fin_cases I <;> decide

private lemma psd_fin6_add1_cases (K : Fin (5 + 1)) :
    K = Fin.castAdd 1 0 ∨ K = Fin.castAdd 1 1 ∨ K = Fin.castAdd 1 2 ∨
      K = Fin.castAdd 1 3 ∨ K = Fin.castAdd 1 4 ∨ K = Fin.natAdd 5 0 := by
  fin_cases K <;> decide

private lemma psd_fin6_add3_cases (K : Fin (5 + 1)) :
    K = Fin.castAdd 3 (0 : Fin 3) ∨ K = Fin.castAdd 3 (1 : Fin 3) ∨
      K = Fin.castAdd 3 (2 : Fin 3) ∨ K = (0 : Fin 3).addNat 3 ∨
      K = (1 : Fin 3).addNat 3 ∨ K = (2 : Fin 3).addNat 3 := by
  fin_cases K <;> decide

/-! ### 1. Extended Lagrangian, reduced potential, and pendulum constraint branch -/

section ExtendedLagrangianAndBranch

/-- Pivot radial distance $r(z) = \sqrt{x^2 + y^2}$ on extended coordinates
`z = (x, y, θ, p_x, p_y, λ) : Fin (5 + 1) → ℝ`. -/
noncomputable def pendulumSpringsRadius (z : Fin (5 + 1) → ℝ) : ℝ :=
  Real.sqrt (z 0 ^ 2 + z 1 ^ 2)

theorem pendulumSpringsRadius_def (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsRadius z = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := (rfl)

@[simp, grind =]
theorem pendulumSpringsRadius_apply (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsRadius z = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := (rfl)

/-- `pendulumSpringsRadius z` is always nonnegative. -/
theorem pendulumSpringsRadius_nonneg (z : Fin (5 + 1) → ℝ) : 0 ≤ pendulumSpringsRadius z :=
  Real.sqrt_nonneg _

/-- Squaring `pendulumSpringsRadius z` recovers `z 0 ^ 2 + z 1 ^ 2`. -/
theorem sq_pendulumSpringsRadius (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsRadius z ^ 2 = z 0 ^ 2 + z 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Geometric constraint-branch predicate solving $x \cos\theta + y \sin\theta = 0$ via
$r = \sqrt{x^2 + y^2} > 0$, $\sin\theta = x / r$, and $\cos\theta = -y / r$. -/
def IsPendulumBranch (z : Fin (5 + 1) → ℝ) : Prop :=
  0 < pendulumSpringsRadius z ∧ Real.sin (z 2) = z 0 / pendulumSpringsRadius z ∧
    Real.cos (z 2) = -z 1 / pendulumSpringsRadius z

theorem isPendulumBranch_def (z : Fin (5 + 1) → ℝ) :
    IsPendulumBranch z =
      (0 < pendulumSpringsRadius z ∧ Real.sin (z 2) = z 0 / pendulumSpringsRadius z ∧
        Real.cos (z 2) = -z 1 / pendulumSpringsRadius z) := (rfl)

@[simp, grind =]
theorem isPendulumBranch_iff {z : Fin (5 + 1) → ℝ} :
    IsPendulumBranch z ↔
      0 < pendulumSpringsRadius z ∧ Real.sin (z 2) = z 0 / pendulumSpringsRadius z ∧
        Real.cos (z 2) = -z 1 / pendulumSpringsRadius z := Iff.rfl

/-- The trigonometric relations $\sin\theta = x / r$ and $\cos\theta = -y / r$ automatically force
$r > 0$ by $\cos^2\theta + \sin^2\theta = 1$. -/
theorem isPendulumBranch_iff_sin_cos {z : Fin (5 + 1) → ℝ} :
    IsPendulumBranch z ↔
      Real.sin (z 2) = z 0 / pendulumSpringsRadius z ∧
        Real.cos (z 2) = -z 1 / pendulumSpringsRadius z := by
  rw [isPendulumBranch_iff]
  refine ⟨fun h ↦ h.2, fun ⟨hsin, hcos⟩ ↦ ⟨?_, hsin, hcos⟩⟩
  refine lt_of_le_of_ne (pendulumSpringsRadius_nonneg z) fun hr0 ↦ ?_
  have hcs := Real.cos_sq_add_sin_sq (z 2)
  rw [hsin, hcos, ← hr0, div_zero, div_zero] at hcs
  norm_num at hcs

/-- Every state satisfying `IsPendulumBranch z` lies on the secondary constraint surface
`pendulumSpringsConstraint k l (bnwPhys z) = 0`. -/
theorem pendulumSpringsConstraint_of_isPendulumBranch (k l : ℝ) {z : Fin (5 + 1) → ℝ}
    (hz : IsPendulumBranch z) :
    pendulumSpringsConstraint k l (bnwPhys z) = 0 := by
  obtain ⟨hr, hsin, hcos⟩ := isPendulumBranch_iff.mp hz
  obtain ⟨hp0, hp1, hp2, -, -⟩ := psd_bnwPhys z
  rw [pendulumSpringsConstraint_apply, hp0, hp1, hp2, hsin, hcos]
  have hr_ne : pendulumSpringsRadius z ≠ 0 := hr.ne'
  field_simp [hr_ne]; ring

/-- On `IsPendulumBranch z`, the combination $x \sin\theta - y \cos\theta$ simplifies to $r$. -/
theorem IsPendulumBranch.radial_combo {z : Fin (5 + 1) → ℝ} (hz : IsPendulumBranch z) :
    z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) = pendulumSpringsRadius z := by
  obtain ⟨hr, hsin, hcos⟩ := isPendulumBranch_iff.mp hz
  have hr_ne : pendulumSpringsRadius z ≠ 0 := hr.ne'
  have hsq := sq_pendulumSpringsRadius z
  rw [hsin, hcos]; field_simp [hr_ne]; linarith

/-- On `IsPendulumBranch z`, the symplectic denominator $l + x \sin\theta - y \cos\theta$
simplifies to $l + r$. -/
theorem IsPendulumBranch.denom_eq (l : ℝ) {z : Fin (5 + 1) → ℝ} (hz : IsPendulumBranch z) :
    l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) = l + pendulumSpringsRadius z := by
  linarith [hz.radial_combo]

/-- Reduced extended symplectic potential
$V^{(1)}(z) = \frac{1}{2m}(p_x^2 + p_y^2) + k(x^2 + y^2 + d^2) + m g y (1 + l / \sqrt{x^2 + y^2})$
on `Fin (5 + 1) → ℝ`. -/
noncomputable def pendulumSpringsPotential1 (m g k l d : ℝ) (z : Fin (5 + 1) → ℝ) : ℝ :=
  1 / (2 * m) * (z 3 ^ 2 + z 4 ^ 2) + k * (z 0 ^ 2 + z 1 ^ 2 + d ^ 2) +
    m * g * z 1 * (1 + l / Real.sqrt (z 0 ^ 2 + z 1 ^ 2))

theorem pendulumSpringsPotential1_def (m g k l d : ℝ) (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsPotential1 m g k l d z =
      1 / (2 * m) * (z 3 ^ 2 + z 4 ^ 2) + k * (z 0 ^ 2 + z 1 ^ 2 + d ^ 2) +
        m * g * z 1 * (1 + l / Real.sqrt (z 0 ^ 2 + z 1 ^ 2)) := (rfl)

@[simp, grind =]
theorem pendulumSpringsPotential1_apply (m g k l d : ℝ) (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsPotential1 m g k l d z =
      1 / (2 * m) * (z 3 ^ 2 + z 4 ^ 2) + k * (z 0 ^ 2 + z 1 ^ 2 + d ^ 2) +
        m * g * z 1 * (1 + l / Real.sqrt (z 0 ^ 2 + z 1 ^ 2)) := (rfl)

/-- Explicit expansion of the extended first-order Faddeev–Jackiw Lagrangian
$\mathcal{L}^{(1)}(z, w)$ on `Fin (5 + 1) → ℝ`. -/
theorem faddeevJackiwLagrangian_pendulumSprings1 (m g k l d : ℝ) (z w : Fin (5 + 1) → ℝ) :
    faddeevJackiwLagrangian (pendulumSpringsOneForm1 k l)
        (pendulumSpringsPotential1 m g k l d) (z, w) =
      z 3 * w 0 + z 4 * w 1 +
        (z 3 * l * Real.cos (z 2) + z 4 * l * Real.sin (z 2)) * w 2 +
        w 5 * (2 * k * l * (z 0 * Real.cos (z 2) + z 1 * Real.sin (z 2))) -
        pendulumSpringsPotential1 m g k l d z := by
  rw [faddeevJackiwLagrangian_mk, pendulumSpringsOneForm1_eq_vec, dotProduct, Fin.sum_univ_add,
    Fin.sum_univ_five, Fin.sum_univ_one]
  rw [show Fin.castAdd 1 (0 : Fin 5) = 0 from rfl,
    show Fin.castAdd 1 (1 : Fin 5) = 1 from rfl,
    show Fin.castAdd 1 (2 : Fin 5) = 2 from rfl,
    show Fin.castAdd 1 (3 : Fin 5) = 3 from rfl,
    show Fin.castAdd 1 (4 : Fin 5) = 4 from rfl,
    show Fin.natAdd 5 (0 : Fin 1) = 5 from rfl]
  simp only [Fin.isValue, Matrix.cons_val]; ring

/-- Whenever $\cos\theta = -y / \sqrt{x^2 + y^2}$, `pendulumSpringsPotential1` agrees with the
Barcelos-Neto–Wotzasek lift `bnwLift 1 (pendulumSpringsPotential0 m g k l d)`. -/
theorem pendulumSpringsPotential1_eq_bnwLift_of_cos (m g k l d : ℝ) {z : Fin (5 + 1) → ℝ}
    (hcos : Real.cos (z 2) = -z 1 / Real.sqrt (z 0 ^ 2 + z 1 ^ 2)) :
    pendulumSpringsPotential1 m g k l d z =
      bnwLift 1 (pendulumSpringsPotential0 m g k l d) z := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := psd_bnwPhys z
  rw [pendulumSpringsPotential1_apply, bnwLift_apply, pendulumSpringsPotential0_apply,
    hp0, hp1, hp2, hp3, hp4, hcos]; ring

/-- On `IsPendulumBranch z`, `pendulumSpringsPotential1` agrees with
`bnwLift 1 (pendulumSpringsPotential0 m g k l d)`. -/
theorem pendulumSpringsPotential1_eq_bnwLift (m g k l d : ℝ) {z : Fin (5 + 1) → ℝ}
    (hz : IsPendulumBranch z) :
    pendulumSpringsPotential1 m g k l d z =
      bnwLift 1 (pendulumSpringsPotential0 m g k l d) z :=
  pendulumSpringsPotential1_eq_bnwLift_of_cos m g k l d (isPendulumBranch_iff.mp hz).2.2

end ExtendedLagrangianAndBranch

/-! ### 2. Extended $6 \times 6$ symplectic matrix, determinant, and sign discrepancy -/

section ExtendedSymplecticMatrix

/-- Upper-right $3 \times 3$ block $A(z)$ of the extended Faddeev–Jackiw symplectic matrix
$f^{(1)}(z) = \begin{pmatrix} 0 & A(z) \\ -A(z)^\top & 0 \end{pmatrix}$. -/
noncomputable def pendulumSpringsBlockA (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 0, 2 * k * l * Real.cos (z 2);
     0, -1, 2 * k * l * Real.sin (z 2);
     -l * Real.cos (z 2), -l * Real.sin (z 2),
       2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2))]

theorem pendulumSpringsBlockA_def (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsBlockA k l z =
      !![-1, 0, 2 * k * l * Real.cos (z 2);
         0, -1, 2 * k * l * Real.sin (z 2);
         -l * Real.cos (z 2), -l * Real.sin (z 2),
           2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2))] := (rfl)

@[simp, grind =]
theorem pendulumSpringsBlockA_apply (k l : ℝ) (z : Fin (5 + 1) → ℝ) (i j : Fin 3) :
    pendulumSpringsBlockA k l z i j =
      (!![-1, 0, 2 * k * l * Real.cos (z 2);
          0, -1, 2 * k * l * Real.sin (z 2);
          -l * Real.cos (z 2), -l * Real.sin (z 2),
            2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2))] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := (rfl)

/-- Extended $6 \times 6$ skew-symmetric Faddeev–Jackiw matrix $f^{(1)}(z)$ built as
`antiDiagSkewMatrix (pendulumSpringsBlockA k l z)`. -/
noncomputable def pendulumSpringsSymplectic1 (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    Matrix (Fin (5 + 1)) (Fin (5 + 1)) ℝ :=
  antiDiagSkewMatrix (pendulumSpringsBlockA k l z)

theorem pendulumSpringsSymplectic1_def (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsSymplectic1 k l z = antiDiagSkewMatrix (pendulumSpringsBlockA k l z) := (rfl)

/-- Skew-symmetry of `pendulumSpringsSymplectic1 k l z`. -/
theorem transpose_pendulumSpringsSymplectic1 (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    (pendulumSpringsSymplectic1 k l z).transpose = -pendulumSpringsSymplectic1 k l z := by
  rw [pendulumSpringsSymplectic1_def]
  exact antiDiagSkewMatrix_transpose (pendulumSpringsBlockA k l z)

private lemma psd_symplectic1_eval (k l : ℝ) (z : Fin (5 + 1) → ℝ) (I J : Fin (5 + 1)) :
    pendulumSpringsSymplectic1 k l z I J =
      (!![0, 0, 0, -1, 0, 2 * k * l * Real.cos (z 2);
          0, 0, 0, 0, -1, 2 * k * l * Real.sin (z 2);
          0, 0, 0, -l * Real.cos (z 2), -l * Real.sin (z 2),
            2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2));
          1, 0, l * Real.cos (z 2), 0, 0, 0;
          0, 1, l * Real.sin (z 2), 0, 0, 0;
          -2 * k * l * Real.cos (z 2), -2 * k * l * Real.sin (z 2),
            -2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2)), 0, 0, 0] :
        Matrix (Fin (5 + 1)) (Fin (5 + 1)) ℝ) I J := by
  rw [pendulumSpringsSymplectic1_def, Matrix.of_apply]
  have hc0 : Fin.castAdd 3 (0 : Fin 3) = (0 : Fin (5 + 1)) := rfl
  have hc1 : Fin.castAdd 3 (1 : Fin 3) = (1 : Fin (5 + 1)) := rfl
  have hc2 : Fin.castAdd 3 (2 : Fin 3) = (2 : Fin (5 + 1)) := rfl
  have ha0 : (0 : Fin 3).addNat 3 = (3 : Fin (5 + 1)) := rfl
  have ha1 : (1 : Fin 3).addNat 3 = (4 : Fin (5 + 1)) := rfl
  have ha2 : (2 : Fin 3).addNat 3 = (5 : Fin (5 + 1)) := rfl
  rcases psd_fin6_add3_cases I with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases psd_fin6_add3_cases J with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | rw [antiDiagSkewMatrix_castAdd_castAdd]
    | rw [antiDiagSkewMatrix_castAdd_addNat, pendulumSpringsBlockA_apply, Matrix.of_apply]
    | rw [antiDiagSkewMatrix_addNat_castAdd, pendulumSpringsBlockA_apply, Matrix.of_apply]
    | rw [antiDiagSkewMatrix_addNat_addNat]
  all_goals simp only [hc0, hc1, hc2, ha0, ha1, ha2, Fin.isValue, Matrix.cons_val]
  all_goals ring

/-- The exterior curl `faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z` equals
`pendulumSpringsSymplectic1 k l z`, with entry `(2, 5) = +2 k l (y cos θ - x sin θ)`. -/
theorem faddeevJackiwMatrix_pendulumSpringsOneForm1 (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z = pendulumSpringsSymplectic1 k l z := by
  ext I J
  rw [pendulumSpringsOneForm1_def, psd_symplectic1_eval, Matrix.of_apply]
  obtain ⟨hp0, hp1, hp2, -, -⟩ := psd_bnwPhys z
  have hc0 : Fin.castAdd 1 (0 : Fin 5) = (0 : Fin (5 + 1)) := rfl
  have hc1 : Fin.castAdd 1 (1 : Fin 5) = (1 : Fin (5 + 1)) := rfl
  have hc2 : Fin.castAdd 1 (2 : Fin 5) = (2 : Fin (5 + 1)) := rfl
  have hc3 : Fin.castAdd 1 (3 : Fin 5) = (3 : Fin (5 + 1)) := rfl
  have hc4 : Fin.castAdd 1 (4 : Fin 5) = (4 : Fin (5 + 1)) := rfl
  have hn0 : Fin.natAdd 5 (0 : Fin 1) = (5 : Fin (5 + 1)) := rfl
  rcases psd_fin6_add1_cases I with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases psd_fin6_add1_cases J with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | rw [faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_castAdd,
          faddeevJackiwMatrix_pendulumSpringsOneForm0, pendulumSpringsSymplectic0_apply,
          Matrix.of_apply]
    | rw [faddeevJackiwMatrix_bnwExtendedOneForm_castAdd_natAdd,
          partialDeriv_pendulumSpringsConstraintVec]
    | rw [faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_castAdd,
          partialDeriv_pendulumSpringsConstraintVec]
    | rw [faddeevJackiwMatrix_bnwExtendedOneForm_natAdd_natAdd]
  all_goals simp only [hc0, hc1, hc2, hc3, hc4, hn0, hp0, hp1, hp2, Fin.isValue, Matrix.cons_val]
  all_goals ring

/-- Determinant of the $3 \times 3$ block `pendulumSpringsBlockA k l z`. -/
theorem det_pendulumSpringsBlockA (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    (pendulumSpringsBlockA k l z).det =
      -2 * k * l * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)) := by
  rw [pendulumSpringsBlockA_def, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]
  linear_combination -2 * k * l ^ 2 * Real.cos_sq_add_sin_sq (z 2)

/-- Determinant of `pendulumSpringsSymplectic1 k l z`:
$\det f^{(1)}(z) = 4 k^2 l^2 (l + x \sin\theta - y \cos\theta)^2$. -/
theorem det_pendulumSpringsSymplectic1 (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    (pendulumSpringsSymplectic1 k l z).det =
      4 * k ^ 2 * l ^ 2 * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)) ^ 2 := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := pendulumSpringsBlockA k l z
  let σ : Equiv.Perm (Fin 3 ⊕ Fin 3) := Equiv.sumComm (Fin 3) (Fin 3)
  have hperm : Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) B (-B.transpose) 0 =
      (Matrix.fromBlocks (-B.transpose) 0 0 B).submatrix σ id := by
    ext (i | i) (j | j) <;> rfl
  have hsign : Equiv.Perm.sign σ = -1 := by decide
  rw [pendulumSpringsSymplectic1_def, antiDiagSkewMatrix_def, Matrix.det_reindex_self,
    show pendulumSpringsBlockA k l z = B from rfl, hperm, Matrix.det_permute, hsign,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin,
    show B = pendulumSpringsBlockA k l z from rfl, det_pendulumSpringsBlockA]
  ring

/-- Candidate $6 \times 6$ matrix matching equation `\label{29}` as printed in the source paper,
where both `(2, 5)` and `(5, 2)` carry the minus sign `-2 k l (y cos θ - x sin θ)`. -/
noncomputable def pendulumSpringsPaperEq29Matrix (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    Matrix (Fin (5 + 1)) (Fin (5 + 1)) ℝ :=
  !![0, 0, 0, -1, 0, 2 * k * l * Real.cos (z 2);
     0, 0, 0, 0, -1, 2 * k * l * Real.sin (z 2);
     0, 0, 0, -l * Real.cos (z 2), -l * Real.sin (z 2),
       -2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2));
     1, 0, l * Real.cos (z 2), 0, 0, 0;
     0, 1, l * Real.sin (z 2), 0, 0, 0;
     -2 * k * l * Real.cos (z 2), -2 * k * l * Real.sin (z 2),
       -2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2)), 0, 0, 0]

theorem pendulumSpringsPaperEq29Matrix_def (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsPaperEq29Matrix k l z =
      !![0, 0, 0, -1, 0, 2 * k * l * Real.cos (z 2);
         0, 0, 0, 0, -1, 2 * k * l * Real.sin (z 2);
         0, 0, 0, -l * Real.cos (z 2), -l * Real.sin (z 2),
           -2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2));
         1, 0, l * Real.cos (z 2), 0, 0, 0;
         0, 1, l * Real.sin (z 2), 0, 0, 0;
         -2 * k * l * Real.cos (z 2), -2 * k * l * Real.sin (z 2),
           -2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2)), 0, 0, 0] := (rfl)

@[simp, grind =]
theorem pendulumSpringsPaperEq29Matrix_apply (k l : ℝ) (z : Fin (5 + 1) → ℝ)
    (I J : Fin (5 + 1)) :
    pendulumSpringsPaperEq29Matrix k l z I J =
      (!![0, 0, 0, -1, 0, 2 * k * l * Real.cos (z 2);
          0, 0, 0, 0, -1, 2 * k * l * Real.sin (z 2);
          0, 0, 0, -l * Real.cos (z 2), -l * Real.sin (z 2),
            -2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2));
          1, 0, l * Real.cos (z 2), 0, 0, 0;
          0, 1, l * Real.sin (z 2), 0, 0, 0;
          -2 * k * l * Real.cos (z 2), -2 * k * l * Real.sin (z 2),
            -2 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2)), 0, 0, 0] :
        Matrix (Fin (5 + 1)) (Fin (5 + 1)) ℝ) I J := (rfl)

/-- Whenever `k ≠ 0`, `l ≠ 0`, and `z 1 * Real.cos (z 2) ≠ z 0 * Real.sin (z 2)`,
`faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z` differs from
`pendulumSpringsPaperEq29Matrix k l z` at entry `(2, 5)`. -/
theorem faddeevJackiwMatrix_pendulumSpringsOneForm1_ne_paperEq29 {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hz : z 1 * Real.cos (z 2) ≠ z 0 * Real.sin (z 2)) :
    faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z ≠
      pendulumSpringsPaperEq29Matrix k l z := by
  intro h
  have h25 := congrFun (congrFun h 2) 5
  rw [faddeevJackiwMatrix_pendulumSpringsOneForm1, psd_symplectic1_eval,
    pendulumSpringsPaperEq29Matrix_apply] at h25
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val] at h25
  have hmul : 4 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2)) = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk) hl) (sub_ne_zero.mpr hz) hmul

/-- Positive-parameter benchmark (`k = 1, l = 1, z = ![0, 1, 0, 0, 0, 0]`) refuting equality with
`pendulumSpringsPaperEq29Matrix`. -/
theorem faddeevJackiwMatrix_pendulumSpringsOneForm1_benchmark_ne_paperEq29 :
    faddeevJackiwMatrix (pendulumSpringsOneForm1 1 1) ![0, 1, 0, 0, 0, 0] ≠
      pendulumSpringsPaperEq29Matrix 1 1 ![0, 1, 0, 0, 0, 0] :=
  faddeevJackiwMatrix_pendulumSpringsOneForm1_ne_paperEq29 one_ne_zero one_ne_zero (by simp)

/-- Whenever `k ≠ 0`, `l ≠ 0`, and `z 1 * Real.cos (z 2) ≠ z 0 * Real.sin (z 2)`,
`pendulumSpringsPaperEq29Matrix k l z` is not skew-symmetric. -/
theorem transpose_pendulumSpringsPaperEq29Matrix_ne_neg {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hz : z 1 * Real.cos (z 2) ≠ z 0 * Real.sin (z 2)) :
    (pendulumSpringsPaperEq29Matrix k l z).transpose ≠
      -pendulumSpringsPaperEq29Matrix k l z := by
  intro h
  have h25 := congrFun (congrFun h 2) 5
  simp only [Matrix.transpose_apply, Matrix.neg_apply, pendulumSpringsPaperEq29Matrix_apply,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val] at h25
  have hmul : 4 * k * l * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2)) = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk) hl) (sub_ne_zero.mpr hz) hmul

/-- Positive-parameter benchmark (`k = 1, l = 1, z = ![0, 1, 0, 0, 0, 0]`) refuting skew-symmetry
of `pendulumSpringsPaperEq29Matrix`. -/
theorem transpose_pendulumSpringsPaperEq29Matrix_benchmark_ne_neg :
    (pendulumSpringsPaperEq29Matrix 1 1 ![0, 1, 0, 0, 0, 0]).transpose ≠
      -pendulumSpringsPaperEq29Matrix 1 1 ![0, 1, 0, 0, 0, 0] :=
  transpose_pendulumSpringsPaperEq29Matrix_ne_neg one_ne_zero one_ne_zero (by simp)

end ExtendedSymplecticMatrix

/-! ### 3. Anti-diagonal block inverse and generalized Faddeev–Jackiw bracket matrix -/

section BlockInverse

/-- Smooth upper-right $3 \times 3$ inverse block $\mathcal{F}(z)$ of $[f^{(1)}(z)]^{-1}$,
cleared of removable $\sec\theta / \csc\theta$ coordinate singularities. -/
noncomputable def pendulumSpringsBlockF (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![(Real.sin (z 2) * (l * Real.sin (z 2) + z 0) - z 1 * Real.cos (z 2)) /
       (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
     -(l * Real.sin (z 2) * Real.cos (z 2)) /
       (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
     -Real.cos (z 2) / (2 * k * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)));
     -(l * Real.sin (z 2) * Real.cos (z 2)) /
       (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
     1 - l * Real.sin (z 2) ^ 2 / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
     -Real.sin (z 2) / (2 * k * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)));
     Real.cos (z 2) / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
     Real.sin (z 2) / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
     1 / (2 * k * l * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)))]

theorem pendulumSpringsBlockF_def (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsBlockF k l z =
      !![(Real.sin (z 2) * (l * Real.sin (z 2) + z 0) - z 1 * Real.cos (z 2)) /
           (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
         -(l * Real.sin (z 2) * Real.cos (z 2)) /
           (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
         -Real.cos (z 2) / (2 * k * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)));
         -(l * Real.sin (z 2) * Real.cos (z 2)) /
           (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
         1 - l * Real.sin (z 2) ^ 2 / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
         -Real.sin (z 2) / (2 * k * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)));
         Real.cos (z 2) / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
         Real.sin (z 2) / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
         1 / (2 * k * l * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)))] := (rfl)

@[simp, grind =]
theorem pendulumSpringsBlockF_apply (k l : ℝ) (z : Fin (5 + 1) → ℝ) (i j : Fin 3) :
    pendulumSpringsBlockF k l z i j =
      (!![(Real.sin (z 2) * (l * Real.sin (z 2) + z 0) - z 1 * Real.cos (z 2)) /
            (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
          -(l * Real.sin (z 2) * Real.cos (z 2)) /
            (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
          -Real.cos (z 2) / (2 * k * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)));
          -(l * Real.sin (z 2) * Real.cos (z 2)) /
            (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
          1 - l * Real.sin (z 2) ^ 2 / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
          -Real.sin (z 2) / (2 * k * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)));
          Real.cos (z 2) / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
          Real.sin (z 2) / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
          1 / (2 * k * l * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)))] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := (rfl)

/-- Core $3 \times 3$ block identity $A(z) \, \mathcal{F}(z)^\top = -I_3$ whenever `k ≠ 0`,
`l ≠ 0`, and `l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0`. -/
theorem pendulumSpringsBlockA_mul_transpose_blockF {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0) :
    pendulumSpringsBlockA k l z * (pendulumSpringsBlockF k l z).transpose = -1 := by
  set D := l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) with hD_def
  have hcs := Real.cos_sq_add_sin_sq (z 2)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp_rw [Matrix.transpose_apply, pendulumSpringsBlockA_apply, pendulumSpringsBlockF_apply,
    ← hD_def]
  rcases psd_fin3_cases i with rfl | rfl | rfl <;>
    rcases psd_fin3_cases j with rfl | rfl | rfl <;>
    (simp only [Matrix.neg_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      Matrix.of_apply, Matrix.cons_val]; field_simp [hk, hl, hD])
  · rw [hD_def]; linear_combination -l * hcs
  · ring
  · ring
  · ring
  · rw [hD_def]; ring
  · ring
  · ring
  · rw [hD_def]; linear_combination l ^ 2 * Real.sin (z 2) * hcs
  · rw [hD_def]; linear_combination -l * hcs

/-- Right inverse identity $f^{(1)}(z) \, [f^{(1)}(z)]^{-1} = I_6$. -/
theorem pendulumSpringsSymplectic1_mul_antiDiagBlockF {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0) :
    pendulumSpringsSymplectic1 k l z * antiDiagSkewMatrix (pendulumSpringsBlockF k l z) = 1 :=
  antiDiagSkewMatrix_mul_eq_one (pendulumSpringsBlockA_mul_transpose_blockF hk hl hD)

/-- Left inverse identity $[f^{(1)}(z)]^{-1} \, f^{(1)}(z) = I_6$. -/
theorem antiDiagBlockF_mul_pendulumSpringsSymplectic1 {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0) :
    antiDiagSkewMatrix (pendulumSpringsBlockF k l z) * pendulumSpringsSymplectic1 k l z = 1 :=
  mul_antiDiagSkewMatrix_eq_one (pendulumSpringsBlockA_mul_transpose_blockF hk hl hD)

/-- Whenever `k ≠ 0`, `l ≠ 0`, `l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0`, and
`z 1 * Real.cos (z 2) ≠ z 0 * Real.sin (z 2)`, `antiDiagSkewMatrix (pendulumSpringsBlockF k l z)`
is not a right inverse of `pendulumSpringsPaperEq29Matrix k l z`. -/
theorem pendulumSpringsPaperEq29Matrix_mul_antiDiagBlockF_ne_one {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0)
    (hz : z 1 * Real.cos (z 2) ≠ z 0 * Real.sin (z 2)) :
    pendulumSpringsPaperEq29Matrix k l z *
      antiDiagSkewMatrix (pendulumSpringsBlockF k l z) ≠ 1 := by
  set D := l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) with hD_def
  intro h
  have h22 := congrFun (congrFun h 2) 2
  have hb0 : antiDiagSkewMatrix (pendulumSpringsBlockF k l z) 0 2 = 0 :=
    antiDiagSkewMatrix_castAdd_castAdd _ 0 2
  have hb1 : antiDiagSkewMatrix (pendulumSpringsBlockF k l z) 1 2 = 0 :=
    antiDiagSkewMatrix_castAdd_castAdd _ 1 2
  have hb2 : antiDiagSkewMatrix (pendulumSpringsBlockF k l z) 2 2 = 0 :=
    antiDiagSkewMatrix_castAdd_castAdd _ 2 2
  have hb3 : antiDiagSkewMatrix (pendulumSpringsBlockF k l z) 3 2 =
      -pendulumSpringsBlockF k l z 2 0 :=
    antiDiagSkewMatrix_addNat_castAdd _ 0 2
  have hb4 : antiDiagSkewMatrix (pendulumSpringsBlockF k l z) 4 2 =
      -pendulumSpringsBlockF k l z 2 1 :=
    antiDiagSkewMatrix_addNat_castAdd _ 1 2
  have hb5 : antiDiagSkewMatrix (pendulumSpringsBlockF k l z) 5 2 =
      -pendulumSpringsBlockF k l z 2 2 :=
    antiDiagSkewMatrix_addNat_castAdd _ 2 2
  rw [Matrix.mul_apply, Fin.sum_univ_six, hb0, hb1, hb2, hb3, hb4, hb5] at h22
  simp only [pendulumSpringsPaperEq29Matrix_apply, pendulumSpringsBlockF_apply, Matrix.one_apply,
    ↓reduceIte, Fin.isValue, Matrix.of_apply, Matrix.cons_val, mul_zero, zero_add, ← hD_def] at h22
  have hcs := Real.cos_sq_add_sin_sq (z 2)
  have hdiff : 2 * (z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2)) = 0 := by
    field_simp [hk, hl, hD] at h22
    rw [hD_def] at h22
    linear_combination h22 - l * hcs
  exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr hz) hdiff

/-- Whenever `k ≠ 0`, `l ≠ 0`, and `l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0`,
`faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l) z` equals
`antiDiagSkewMatrix (pendulumSpringsBlockF k l z)`. -/
theorem faddeevJackiwBracketMatrix_pendulumSpringsOneForm1 {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0) :
    faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l) z =
      antiDiagSkewMatrix (pendulumSpringsBlockF k l z) := by
  rw [faddeevJackiwBracketMatrix_def, faddeevJackiwMatrix_pendulumSpringsOneForm1,
    pendulumSpringsSymplectic1_def]
  exact antiDiagSkewMatrix_inv (pendulumSpringsBlockA_mul_transpose_blockF hk hl hD)

/-- Global skew-symmetry of `faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l)`. -/
theorem isSkewSymmetricOperatorField_pendulumSpringsOneForm1 (k l : ℝ) :
    IsSkewSymmetricOperatorField (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l)) :=
  isSkewSymmetricOperatorField_faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l)

/-- Trigonometric $3 \times 3$ block formula matching `\label{31}` verbatim via
$(\cos\theta)^{-1}$, $\tan\theta$, $(\sin\theta)^{-1}$, and $(\tan\theta)^{-1}$. -/
noncomputable def pendulumSpringsPaperBlockEq31 (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![(Real.sin (z 2) * (l * Real.sin (z 2) + z 0) - z 1 * Real.cos (z 2)) /
       (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
     -(l * Real.sin (z 2) * Real.cos (z 2)) /
       (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
     1 / (-2 * k * l * (Real.cos (z 2))⁻¹ - 2 * k * z 0 * Real.tan (z 2) + 2 * k * z 1);
     -(l * Real.sin (z 2) * Real.cos (z 2)) /
       (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
     1 - l * Real.sin (z 2) ^ 2 / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
     1 / (-2 * k * l * (Real.sin (z 2))⁻¹ - 2 * k * z 0 + 2 * k * z 1 * (Real.tan (z 2))⁻¹);
     1 / (l * (Real.cos (z 2))⁻¹ + z 0 * Real.tan (z 2) - z 1),
     1 / (l * (Real.sin (z 2))⁻¹ + z 0 - z 1 * (Real.tan (z 2))⁻¹),
     1 / (2 * k * l ^ 2 + 2 * k * l * z 0 * Real.sin (z 2) - 2 * k * l * z 1 * Real.cos (z 2))]

theorem pendulumSpringsPaperBlockEq31_def (k l : ℝ) (z : Fin (5 + 1) → ℝ) :
    pendulumSpringsPaperBlockEq31 k l z =
      !![(Real.sin (z 2) * (l * Real.sin (z 2) + z 0) - z 1 * Real.cos (z 2)) /
           (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
         -(l * Real.sin (z 2) * Real.cos (z 2)) /
           (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
         1 / (-2 * k * l * (Real.cos (z 2))⁻¹ - 2 * k * z 0 * Real.tan (z 2) + 2 * k * z 1);
         -(l * Real.sin (z 2) * Real.cos (z 2)) /
           (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
         1 - l * Real.sin (z 2) ^ 2 / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
         1 / (-2 * k * l * (Real.sin (z 2))⁻¹ - 2 * k * z 0 +
           2 * k * z 1 * (Real.tan (z 2))⁻¹);
         1 / (l * (Real.cos (z 2))⁻¹ + z 0 * Real.tan (z 2) - z 1),
         1 / (l * (Real.sin (z 2))⁻¹ + z 0 - z 1 * (Real.tan (z 2))⁻¹),
         1 / (2 * k * l ^ 2 + 2 * k * l * z 0 * Real.sin (z 2) -
           2 * k * l * z 1 * Real.cos (z 2))] := (rfl)

@[simp, grind =]
theorem pendulumSpringsPaperBlockEq31_apply (k l : ℝ) (z : Fin (5 + 1) → ℝ) (i j : Fin 3) :
    pendulumSpringsPaperBlockEq31 k l z i j =
      (!![(Real.sin (z 2) * (l * Real.sin (z 2) + z 0) - z 1 * Real.cos (z 2)) /
            (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
          -(l * Real.sin (z 2) * Real.cos (z 2)) /
            (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
          1 / (-2 * k * l * (Real.cos (z 2))⁻¹ - 2 * k * z 0 * Real.tan (z 2) + 2 * k * z 1);
          -(l * Real.sin (z 2) * Real.cos (z 2)) /
            (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
          1 - l * Real.sin (z 2) ^ 2 / (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)),
          1 / (-2 * k * l * (Real.sin (z 2))⁻¹ - 2 * k * z 0 +
            2 * k * z 1 * (Real.tan (z 2))⁻¹);
          1 / (l * (Real.cos (z 2))⁻¹ + z 0 * Real.tan (z 2) - z 1),
          1 / (l * (Real.sin (z 2))⁻¹ + z 0 - z 1 * (Real.tan (z 2))⁻¹),
          1 / (2 * k * l ^ 2 + 2 * k * l * z 0 * Real.sin (z 2) -
            2 * k * l * z 1 * Real.cos (z 2))] : Matrix (Fin 3) (Fin 3) ℝ) i j := (rfl)

/-- Away from the coordinate-chart axes $\cos\theta = 0$ and $\sin\theta = 0$, the trigonometric
matrix `pendulumSpringsPaperBlockEq31` agrees with the smooth block `pendulumSpringsBlockF`. -/
theorem pendulumSpringsPaperBlockEq31_eq_blockF (k l : ℝ) {z : Fin (5 + 1) → ℝ}
    (hcos : Real.cos (z 2) ≠ 0) (hsin : Real.sin (z 2) ≠ 0) :
    pendulumSpringsPaperBlockEq31 k l z = pendulumSpringsBlockF k l z := by
  ext i j
  rcases psd_fin3_cases i with rfl | rfl | rfl <;>
    rcases psd_fin3_cases j with rfl | rfl | rfl
  · rfl
  · rfl
  · simp only [pendulumSpringsPaperBlockEq31_apply, pendulumSpringsBlockF_apply, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val, Real.tan_eq_sin_div_cos]
    rw [show -2 * k * l * (Real.cos (z 2))⁻¹ - 2 * k * z 0 * (Real.sin (z 2) / Real.cos (z 2)) +
          2 * k * z 1 =
        (-(2 * k * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)))) / Real.cos (z 2) by
      field_simp [hcos]; ring, one_div_div, div_neg, neg_div]
  · rfl
  · rfl
  · simp only [pendulumSpringsPaperBlockEq31_apply, pendulumSpringsBlockF_apply, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val, Real.tan_eq_sin_div_cos]
    rw [show -2 * k * l * (Real.sin (z 2))⁻¹ - 2 * k * z 0 +
          2 * k * z 1 * (Real.sin (z 2) / Real.cos (z 2))⁻¹ =
        (-(2 * k * (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)))) / Real.sin (z 2) by
      field_simp [hsin, hcos]; ring, one_div_div, div_neg, neg_div]
  · simp only [pendulumSpringsPaperBlockEq31_apply, pendulumSpringsBlockF_apply, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val, Real.tan_eq_sin_div_cos]
    rw [show l * (Real.cos (z 2))⁻¹ + z 0 * (Real.sin (z 2) / Real.cos (z 2)) - z 1 =
        (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)) / Real.cos (z 2) by
      field_simp [hcos], one_div_div]
  · simp only [pendulumSpringsPaperBlockEq31_apply, pendulumSpringsBlockF_apply, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val, Real.tan_eq_sin_div_cos]
    rw [show l * (Real.sin (z 2))⁻¹ + z 0 - z 1 * (Real.sin (z 2) / Real.cos (z 2))⁻¹ =
        (l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2)) / Real.sin (z 2) by
      field_simp [hsin, hcos], one_div_div]
  · simp only [pendulumSpringsPaperBlockEq31_apply, pendulumSpringsBlockF_apply, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val]
    congr 1; ring

end BlockInverse

/-! ### 4. Simplified generalized Faddeev–Jackiw brackets on the pendulum branch -/

section SimplifiedBrackets

private lemma psd_blockF_on_branch {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z)
    (i j : Fin 3) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (fun y ↦ y (Fin.castAdd 3 i)) (fun y ↦ y (j.addNat 3)) z =
      (!![(pendulumSpringsRadius z + l * z 0 ^ 2 / pendulumSpringsRadius z ^ 2) /
            (pendulumSpringsRadius z + l),
          (l * z 0 * z 1 / pendulumSpringsRadius z ^ 2) / (pendulumSpringsRadius z + l),
          z 1 / (2 * k * pendulumSpringsRadius z * (pendulumSpringsRadius z + l));
          (l * z 0 * z 1 / pendulumSpringsRadius z ^ 2) / (pendulumSpringsRadius z + l),
          (pendulumSpringsRadius z + l * z 1 ^ 2 / pendulumSpringsRadius z ^ 2) /
            (pendulumSpringsRadius z + l),
          -z 0 / (2 * k * pendulumSpringsRadius z * (pendulumSpringsRadius z + l));
          -z 1 / (pendulumSpringsRadius z * (pendulumSpringsRadius z + l)),
          z 0 / (pendulumSpringsRadius z * (pendulumSpringsRadius z + l)),
          1 / (2 * k * l * (l + pendulumSpringsRadius z))] :
        Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0 := by rwa [hz.denom_eq l]
  obtain ⟨hr, hsin, hcos⟩ := isPendulumBranch_iff.mp hz
  have hr_ne : pendulumSpringsRadius z ≠ 0 := hr.ne'
  have hrl : pendulumSpringsRadius z + l ≠ 0 := by rwa [add_comm]
  have hsq := sq_pendulumSpringsRadius z
  rw [noncanonicalBracket_coord_coord, faddeevJackiwBracketMatrix_pendulumSpringsOneForm1 hk hl hD,
    antiDiagSkewMatrix_castAdd_addNat, pendulumSpringsBlockF_apply]
  rcases psd_fin3_cases i with rfl | rfl | rfl <;>
    rcases psd_fin3_cases j with rfl | rfl | rfl
  · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; rw [hz.denom_eq l, hsin, hcos]
    field_simp [hr_ne, hlr, hrl]
    linear_combination (pendulumSpringsRadius z + l) * pendulumSpringsRadius z * hsq.symm
  · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; rw [hz.denom_eq l, hsin, hcos]
    field_simp [hr_ne, hlr, hrl]; ring
  · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; rw [hz.denom_eq l, hcos]
    field_simp [hk, hr_ne, hlr, hrl]; ring
  · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; rw [hz.denom_eq l, hsin, hcos]
    field_simp [hr_ne, hlr, hrl]; ring
  · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; rw [hz.denom_eq l, hsin]
    field_simp [hr_ne, hlr, hrl]
    linear_combination l * (pendulumSpringsRadius z + l) * hsq
  · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; rw [hz.denom_eq l, hsin]
    field_simp [hk, hr_ne, hlr, hrl]; ring
  · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; rw [hz.denom_eq l, hcos]
    field_simp [hr_ne, hlr, hrl]; ring
  · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; rw [hz.denom_eq l, hsin]
    field_simp [hr_ne, hlr, hrl]; ring
  · simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val]; rw [hz.denom_eq l]

/-- Simplified Faddeev–Jackiw bracket $\{x, p_x\}_{\mathrm{FJ}} = \frac{r + l x^2 / r^2}{r + l}$
on `IsPendulumBranch z`. -/
theorem pendulumSpringsBracket_x_px {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (fun y ↦ y 0) (fun y ↦ y 3) z =
      (pendulumSpringsRadius z + l * z 0 ^ 2 / pendulumSpringsRadius z ^ 2) /
        (pendulumSpringsRadius z + l) :=
  psd_blockF_on_branch hk hl hlr hz 0 0

/-- Simplified Faddeev–Jackiw bracket $\{x, p_y\}_{\mathrm{FJ}} = \frac{l x y / r^2}{r + l}$
on `IsPendulumBranch z`. -/
theorem pendulumSpringsBracket_x_py {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (fun y ↦ y 0) (fun y ↦ y 4) z =
      (l * z 0 * z 1 / pendulumSpringsRadius z ^ 2) / (pendulumSpringsRadius z + l) :=
  psd_blockF_on_branch hk hl hlr hz 0 1

/-- Simplified Faddeev–Jackiw bracket $\{y, p_x\}_{\mathrm{FJ}} = \frac{l x y / r^2}{r + l}$
on `IsPendulumBranch z`. -/
theorem pendulumSpringsBracket_y_px {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (fun y ↦ y 1) (fun y ↦ y 3) z =
      (l * z 0 * z 1 / pendulumSpringsRadius z ^ 2) / (pendulumSpringsRadius z + l) :=
  psd_blockF_on_branch hk hl hlr hz 1 0

/-- Simplified Faddeev–Jackiw bracket $\{y, p_y\}_{\mathrm{FJ}} = \frac{r + l y^2 / r^2}{r + l}$
on `IsPendulumBranch z`. -/
theorem pendulumSpringsBracket_y_py {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (fun y ↦ y 1) (fun y ↦ y 4) z =
      (pendulumSpringsRadius z + l * z 1 ^ 2 / pendulumSpringsRadius z ^ 2) /
        (pendulumSpringsRadius z + l) :=
  psd_blockF_on_branch hk hl hlr hz 1 1

/-- Simplified Faddeev–Jackiw bracket $\{\theta, p_x\}_{\mathrm{FJ}} = -\frac{y}{r(r + l)}$
on `IsPendulumBranch z`. -/
theorem pendulumSpringsBracket_theta_px {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (fun y ↦ y 2) (fun y ↦ y 3) z =
      -z 1 / (pendulumSpringsRadius z * (pendulumSpringsRadius z + l)) :=
  psd_blockF_on_branch hk hl hlr hz 2 0

/-- Simplified Faddeev–Jackiw bracket $\{\theta, p_y\}_{\mathrm{FJ}} = \frac{x}{r(r + l)}$
on `IsPendulumBranch z`. -/
theorem pendulumSpringsBracket_theta_py {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (fun y ↦ y 2) (fun y ↦ y 4) z =
      z 0 / (pendulumSpringsRadius z * (pendulumSpringsRadius z + l)) :=
  psd_blockF_on_branch hk hl hlr hz 2 1

/-- Simplified Faddeev–Jackiw bracket $\{x, \lambda\}_{\mathrm{FJ}} = \frac{y}{2 k r (r + l)}$
on `IsPendulumBranch z`. -/
theorem pendulumSpringsBracket_x_lam {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (fun y ↦ y 0) (fun y ↦ y 5) z =
      z 1 / (2 * k * pendulumSpringsRadius z * (pendulumSpringsRadius z + l)) :=
  psd_blockF_on_branch hk hl hlr hz 0 2

/-- Simplified Faddeev–Jackiw bracket $\{y, \lambda\}_{\mathrm{FJ}} = -\frac{x}{2 k r (r + l)}$
on `IsPendulumBranch z`. -/
theorem pendulumSpringsBracket_y_lam {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (fun y ↦ y 1) (fun y ↦ y 5) z =
      -z 0 / (2 * k * pendulumSpringsRadius z * (pendulumSpringsRadius z + l)) :=
  psd_blockF_on_branch hk hl hlr hz 1 2

/-- Simplified Faddeev–Jackiw bracket $\{\theta, \lambda\}_{\mathrm{FJ}} = \frac{1}{2 k l (l + r)}$
on `IsPendulumBranch z`. -/
theorem pendulumSpringsBracket_theta_lam {k l : ℝ} {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z) :
    noncanonicalBracket (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (fun y ↦ y 2) (fun y ↦ y 5) z =
      1 / (2 * k * l * (l + pendulumSpringsRadius z)) :=
  psd_blockF_on_branch hk hl hlr hz 2 2

end SimplifiedBrackets

/-! ### 5. Reduced equations of motion and intended-domain non-vacuity -/

section ReducedDynamicsAndWitness

private lemma psd_diff_radius {z : Fin (5 + 1) → ℝ} (hr : 0 < pendulumSpringsRadius z) :
    DifferentiableAt ℝ pendulumSpringsRadius z := by
  have hne : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by
    intro h0; rw [pendulumSpringsRadius_def, h0, Real.sqrt_zero] at hr; exact lt_irrefl 0 hr
  exact (Real.hasDerivAt_sqrt hne).differentiableAt.comp z
    ((psd_diff_sq 0 z).fun_add (psd_diff_sq 1 z))

private lemma psd_pd_radius (I : Fin (5 + 1)) {z : Fin (5 + 1) → ℝ}
    (hr : 0 < pendulumSpringsRadius z) :
    partialDeriv I pendulumSpringsRadius z =
      (![z 0 / pendulumSpringsRadius z, z 1 / pendulumSpringsRadius z, 0, 0, 0, 0] :
        Fin (5 + 1) → ℝ) I := by
  have hne : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by
    intro h0; rw [pendulumSpringsRadius_def, h0, Real.sqrt_zero] at hr; exact lt_irrefl 0 hr
  have hsq := Real.hasDerivAt_sqrt hne
  have hf := (psd_diff_sq 0 z).fun_add (psd_diff_sq 1 z)
  have hcomp : pendulumSpringsRadius = Real.sqrt ∘ fun y : Fin (5 + 1) → ℝ ↦ y 0 ^ 2 + y 1 ^ 2 :=
    funext pendulumSpringsRadius_def
  rw [hcomp, partialDeriv_comp_real I hsq.differentiableAt hf, hsq.deriv,
    partialDeriv_add I (psd_diff_sq 0 z) (psd_diff_sq 1 z), psd_pd_sq, psd_pd_sq,
    Function.comp_apply, ← pendulumSpringsRadius_def]
  have hr_ne : pendulumSpringsRadius z ≠ 0 := hr.ne'
  rcases psd_fin6_num_cases I with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val];
      field_simp [hr_ne]; ring)

/-- Explicit coordinate partial derivatives of `pendulumSpringsPotential1` at any point with
`0 < pendulumSpringsRadius z`. -/
theorem partialDeriv_pendulumSpringsPotential1 (m g k l d : ℝ) {z : Fin (5 + 1) → ℝ}
    (hr : 0 < pendulumSpringsRadius z) (I : Fin (5 + 1)) :
    partialDeriv I (pendulumSpringsPotential1 m g k l d) z =
      (![2 * k * z 0 - m * g * l * z 0 * z 1 / pendulumSpringsRadius z ^ 3,
         2 * k * z 1 + m * g + m * g * l * z 0 ^ 2 / pendulumSpringsRadius z ^ 3,
         0, z 3 / m, z 4 / m, 0] : Fin (5 + 1) → ℝ) I := by
  have hrad := psd_diff_radius hr
  have hr_ne : pendulumSpringsRadius z ≠ 0 := hr.ne'
  have hsq := sq_pendulumSpringsRadius z
  have hl_diff : DifferentiableAt ℝ (fun _ : Fin (5 + 1) → ℝ ↦ l) z := differentiableAt_const l
  have hdiv : DifferentiableAt ℝ (fun y ↦ l / pendulumSpringsRadius y) z := by
    simp only [div_eq_mul_inv]
    exact ((hasDerivAt_inv hr_ne).differentiableAt.comp z hrad).const_mul l
  have h1 := ((psd_diff_sq 3 z).fun_add (psd_diff_sq 4 z)).const_mul (1 / (2 * m))
  have h2 := (((psd_diff_sq 0 z).fun_add (psd_diff_sq 1 z)).fun_add
    (differentiableAt_const (𝕜 := ℝ) (x := z) (d ^ 2))).const_mul k
  have hfac := (differentiableAt_const (𝕜 := ℝ) (x := z) (1 : ℝ)).fun_add hdiv
  have h3 := ((psd_diff_coord 1 z).fun_mul hfac).const_mul (m * g)
  rw [show pendulumSpringsPotential1 m g k l d = fun y : Fin (5 + 1) → ℝ ↦
      (1 / (2 * m) * (y 3 ^ 2 + y 4 ^ 2) + k * (y 0 ^ 2 + y 1 ^ 2 + d ^ 2)) +
        (m * g) * (y 1 * (1 + l / pendulumSpringsRadius y)) from
      funext fun y ↦ by rw [pendulumSpringsPotential1_def, pendulumSpringsRadius_def]; ring,
    partialDeriv_add I (h1.fun_add h2) h3, partialDeriv_add I h1 h2,
    partialDeriv_const_mul, partialDeriv_add I (psd_diff_sq 3 z) (psd_diff_sq 4 z),
    partialDeriv_const_mul,
    partialDeriv_add I ((psd_diff_sq 0 z).fun_add (psd_diff_sq 1 z)) (differentiableAt_const _),
    partialDeriv_const, add_zero, partialDeriv_add I (psd_diff_sq 0 z) (psd_diff_sq 1 z),
    partialDeriv_const_mul, partialDeriv_mul I (psd_diff_coord 1 z) hfac,
    partialDeriv_add I (differentiableAt_const (1 : ℝ)) hdiv, partialDeriv_const, zero_add,
    partialDeriv_div I hl_diff hrad hr_ne, partialDeriv_const, zero_mul,
    zero_sub, psd_pd_radius I hr, psd_pd_sq, psd_pd_sq, psd_pd_sq, psd_pd_sq, psd_pd_coord]
  rcases psd_fin6_num_cases I with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; field_simp [hr_ne]; ring
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; field_simp [hr_ne]
    rw [show pendulumSpringsRadius z ^ 3 = pendulumSpringsRadius z * pendulumSpringsRadius z ^ 2 by
      ring, hsq]
    ring
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; ring
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]
    by_cases hm : m = 0
    · subst hm; simp
    · field_simp [hm]; ring
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]
    by_cases hm : m = 0
    · subst hm; simp
    · field_simp [hm]; ring
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, Matrix.cons_val]; ring

/-- On `IsPendulumBranch z`, the extended gradient of `pendulumSpringsPotential1` differs from
that of `bnwLift 1 (pendulumSpringsPotential0 m g k l d)` by a scalar multiple of the lifted
constraint gradient. -/
private lemma psd_grad_potential1_eq_add_smul_constraint (m g : ℝ) {k : ℝ} (l d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hz : IsPendulumBranch z) :
    grad (pendulumSpringsPotential1 m g k l d) z =
      grad (bnwLift 1 (pendulumSpringsPotential0 m g k l d)) z +
        (m * g * z 0 / (2 * k * pendulumSpringsRadius z ^ 2)) •
          grad (bnwLift 1 (fun y ↦ pendulumSpringsConstraintVec k l y 0)) z := by
  obtain ⟨hr, hsin, hcos⟩ := isPendulumBranch_iff.mp hz
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := psd_bnwPhys z
  have hr_ne : pendulumSpringsRadius z ≠ 0 := hr.ne'
  have hcomb := hz.radial_combo
  ext K
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, grad_apply, grad_apply, grad_apply]
  rcases psd_fin6_add1_cases K with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [partialDeriv_bnwLift_castAdd, partialDeriv_bnwLift_castAdd,
      partialDeriv_pendulumSpringsPotential0, partialDeriv_pendulumSpringsConstraintVec,
      show Fin.castAdd 1 (0 : Fin 5) = (0 : Fin (5 + 1)) from rfl,
      partialDeriv_pendulumSpringsPotential1 m g k l d hr]
    simp only [hp0, hp2, hcos, Fin.isValue, Matrix.cons_val]
    field_simp [hk, hr_ne]; ring
  · rw [partialDeriv_bnwLift_castAdd, partialDeriv_bnwLift_castAdd,
      partialDeriv_pendulumSpringsPotential0, partialDeriv_pendulumSpringsConstraintVec,
      show Fin.castAdd 1 (1 : Fin 5) = (1 : Fin (5 + 1)) from rfl,
      partialDeriv_pendulumSpringsPotential1 m g k l d hr]
    simp only [hp1, hp2, hsin, Fin.isValue, Matrix.cons_val]
    field_simp [hk, hr_ne]
  · rw [partialDeriv_bnwLift_castAdd, partialDeriv_bnwLift_castAdd,
      partialDeriv_pendulumSpringsPotential0, partialDeriv_pendulumSpringsConstraintVec,
      show Fin.castAdd 1 (2 : Fin 5) = (2 : Fin (5 + 1)) from rfl,
      partialDeriv_pendulumSpringsPotential1 m g k l d hr]
    simp only [hp0, hp1, hp2, Fin.isValue, Matrix.cons_val]
    rw [show z 1 * Real.cos (z 2) - z 0 * Real.sin (z 2) = -pendulumSpringsRadius z by linarith,
      hsin]
    field_simp [hk, hr_ne]; ring
  · rw [partialDeriv_bnwLift_castAdd, partialDeriv_bnwLift_castAdd,
      partialDeriv_pendulumSpringsPotential0, partialDeriv_pendulumSpringsConstraintVec,
      show Fin.castAdd 1 (3 : Fin 5) = (3 : Fin (5 + 1)) from rfl,
      partialDeriv_pendulumSpringsPotential1 m g k l d hr]
    simp only [hp3, Fin.isValue, Matrix.cons_val, mul_zero, add_zero]
  · rw [partialDeriv_bnwLift_castAdd, partialDeriv_bnwLift_castAdd,
      partialDeriv_pendulumSpringsPotential0, partialDeriv_pendulumSpringsConstraintVec,
      show Fin.castAdd 1 (4 : Fin 5) = (4 : Fin (5 + 1)) from rfl,
      partialDeriv_pendulumSpringsPotential1 m g k l d hr]
    simp only [hp4, Fin.isValue, Matrix.cons_val, mul_zero, add_zero]
  · rw [partialDeriv_bnwLift_natAdd, partialDeriv_bnwLift_natAdd,
      show Fin.natAdd 5 (0 : Fin 1) = (5 : Fin (5 + 1)) from rfl,
      partialDeriv_pendulumSpringsPotential1 m g k l d hr]
    simp only [Fin.isValue, Matrix.cons_val, mul_zero, add_zero]

/-- On `IsPendulumBranch z`, all five physical components `Fin.castAdd 1 i` of the extended
Hamiltonian vector field of `pendulumSpringsPotential1` coincide with those of
`bnwLift 1 (pendulumSpringsPotential0 m g k l d)`. -/
theorem pendulumSpringsHamiltonianVec_phys_eq_bnwLift (m g : ℝ) {k l : ℝ} (d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0)
    (hz : IsPendulumBranch z) (i : Fin 5) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (pendulumSpringsPotential1 m g k l d) z (Fin.castAdd 1 i) =
      noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (bnwLift 1 (pendulumSpringsPotential0 m g k l d)) z (Fin.castAdd 1 i) := by
  have hdet : (faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z).det ≠ 0 := by
    rw [faddeevJackiwMatrix_pendulumSpringsOneForm1, det_pendulumSpringsSymplectic1, hz.denom_eq l]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)) (pow_ne_zero 2 hl))
      (pow_ne_zero 2 hlr)
  have hne : Fin.castAdd 1 i ≠ Fin.natAdd 5 (0 : Fin 1) := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
  rw [noncanonicalHamiltonianVec_apply, noncanonicalHamiltonianVec_apply,
    psd_grad_potential1_eq_add_smul_constraint m g l d hk hz, Matrix.mulVec_add,
    Matrix.mulVec_smul, pendulumSpringsOneForm1_def,
    faddeevJackiwBracketMatrix_bnwExtendedOneForm_mulVec_grad_constraint
      (by rwa [← pendulumSpringsOneForm1_def]) 0,
    Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, add_zero]

private lemma psd_hamVec_bnwLift_pos {m : ℝ} (hm : m ≠ 0) (g : ℝ) {k l : ℝ} (d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0)
    (hz : IsPendulumBranch z) (i : Fin 3) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (bnwLift 1 (pendulumSpringsPotential0 m g k l d)) z (Fin.castAdd 3 i) =
      (![(l * z 0 * (z 1 * z 4 + z 0 * z 3) + z 3 * pendulumSpringsRadius z ^ 3) /
           (m * pendulumSpringsRadius z ^ 2 * (pendulumSpringsRadius z + l)),
         (l * z 1 * (z 1 * z 4 + z 0 * z 3) + z 4 * pendulumSpringsRadius z ^ 3) /
           (m * pendulumSpringsRadius z ^ 2 * (pendulumSpringsRadius z + l)),
         (z 0 * z 4 - z 1 * z 3) /
           (m * pendulumSpringsRadius z * (pendulumSpringsRadius z + l))] : Fin 3 → ℝ) i := by
  have hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0 := by rwa [hz.denom_eq l]
  obtain ⟨hr, hsin, hcos⟩ := isPendulumBranch_iff.mp hz
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := psd_bnwPhys z
  have hr_ne : pendulumSpringsRadius z ≠ 0 := hr.ne'
  have hrl : pendulumSpringsRadius z + l ≠ 0 := by rwa [add_comm]
  have hsq := sq_pendulumSpringsRadius z
  rw [noncanonicalHamiltonianVec_apply, faddeevJackiwBracketMatrix_pendulumSpringsOneForm1 hk hl hD,
    grad_bnwLift, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_five, Fin.sum_univ_one]
  simp only [liaoHuangVec_castAdd, liaoHuangVec_natAdd, mul_zero, add_zero,
    partialDeriv_pendulumSpringsPotential0, hp0, hp1, hp2, hp3, hp4]
  have hc0 : Fin.castAdd 1 (0 : Fin 5) = Fin.castAdd 3 (0 : Fin 3) := rfl
  have hc1 : Fin.castAdd 1 (1 : Fin 5) = Fin.castAdd 3 (1 : Fin 3) := rfl
  have hc2 : Fin.castAdd 1 (2 : Fin 5) = Fin.castAdd 3 (2 : Fin 3) := rfl
  have ha0 : Fin.castAdd 1 (3 : Fin 5) = (0 : Fin 3).addNat 3 := rfl
  have ha1 : Fin.castAdd 1 (4 : Fin 5) = (1 : Fin 3).addNat 3 := rfl
  rw [hc0, hc1, hc2, ha0, ha1]
  simp only [antiDiagSkewMatrix_castAdd_castAdd, antiDiagSkewMatrix_castAdd_addNat, zero_mul,
    zero_add]
  rcases psd_fin3_cases i with rfl | rfl | rfl
  · simp only [pendulumSpringsBlockF_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val]
    rw [hz.denom_eq l, hsin, hcos]; field_simp [hm, hr_ne, hlr, hrl]
    linear_combination (pendulumSpringsRadius z + l) * pendulumSpringsRadius z * z 3 * hsq.symm
  · simp only [pendulumSpringsBlockF_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val]
    rw [hz.denom_eq l, hsin, hcos]; field_simp [hm, hr_ne, hlr, hrl]
    linear_combination l * (pendulumSpringsRadius z + l) * z 4 * hsq
  · simp only [pendulumSpringsBlockF_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val]
    rw [hz.denom_eq l, hsin, hcos]; field_simp [hm, hr_ne, hlr, hrl]; ring

private lemma psd_hamVec_bnwLift_mom (m g : ℝ) {k l : ℝ} (d : ℝ) {z : Fin (5 + 1) → ℝ}
    (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0) (hz : IsPendulumBranch z)
    (i : Fin 3) (hi : i = 0 ∨ i = 1) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (bnwLift 1 (pendulumSpringsPotential0 m g k l d)) z (i.addNat 3) =
      if i = 0 then -2 * k * z 0 else -2 * k * z 1 - m * g := by
  have hD : l + z 0 * Real.sin (z 2) - z 1 * Real.cos (z 2) ≠ 0 := by rwa [hz.denom_eq l]
  obtain ⟨hr, hsin, hcos⟩ := isPendulumBranch_iff.mp hz
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := psd_bnwPhys z
  have hr_ne : pendulumSpringsRadius z ≠ 0 := hr.ne'
  have hsq := sq_pendulumSpringsRadius z
  rw [noncanonicalHamiltonianVec_apply, faddeevJackiwBracketMatrix_pendulumSpringsOneForm1 hk hl hD,
    grad_bnwLift, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_five, Fin.sum_univ_one]
  simp only [liaoHuangVec_castAdd, liaoHuangVec_natAdd, mul_zero, add_zero,
    partialDeriv_pendulumSpringsPotential0, hp0, hp1, hp2, hp3, hp4]
  have hc0 : Fin.castAdd 1 (0 : Fin 5) = Fin.castAdd 3 (0 : Fin 3) := rfl
  have hc1 : Fin.castAdd 1 (1 : Fin 5) = Fin.castAdd 3 (1 : Fin 3) := rfl
  have hc2 : Fin.castAdd 1 (2 : Fin 5) = Fin.castAdd 3 (2 : Fin 3) := rfl
  have ha0 : Fin.castAdd 1 (3 : Fin 5) = (0 : Fin 3).addNat 3 := rfl
  have ha1 : Fin.castAdd 1 (4 : Fin 5) = (1 : Fin 3).addNat 3 := rfl
  rw [hc0, hc1, hc2, ha0, ha1]
  simp only [antiDiagSkewMatrix_addNat_castAdd, antiDiagSkewMatrix_addNat_addNat, zero_mul,
    add_zero]
  rcases hi with rfl | rfl
  · simp only [pendulumSpringsBlockF_apply, Fin.isValue, ↓reduceIte, Matrix.of_apply,
      Matrix.cons_val]
    rw [hz.denom_eq l, hsin, hcos]; field_simp [hr_ne, hlr]
    rw [hsq]; ring
  · simp only [pendulumSpringsBlockF_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
      Matrix.cons_val]
    rw [hz.denom_eq l, hsin, hcos]; field_simp [hr_ne, hlr]
    rw [hsq]; ring

/-- First reduced equation of motion for `bnwLift 1 (pendulumSpringsPotential0 m g k l d)`:
$\dot{x} = \frac{l x (y p_y + x p_x) + p_x r^3}{m r^2 (r + l)}$. -/
theorem pendulumSpringsHamiltonianVec_bnwLift_x {m : ℝ} (hm : m ≠ 0) (g : ℝ) {k l : ℝ} (d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0)
    (hz : IsPendulumBranch z) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (bnwLift 1 (pendulumSpringsPotential0 m g k l d)) z 0 =
      (l * z 0 * (z 1 * z 4 + z 0 * z 3) + z 3 * pendulumSpringsRadius z ^ 3) /
        (m * pendulumSpringsRadius z ^ 2 * (pendulumSpringsRadius z + l)) :=
  psd_hamVec_bnwLift_pos hm g d hk hl hlr hz 0

/-- Second reduced equation of motion for `bnwLift 1 (pendulumSpringsPotential0 m g k l d)`:
$\dot{p}_x = -2 k x$. -/
theorem pendulumSpringsHamiltonianVec_bnwLift_px (m g : ℝ) {k l : ℝ} (d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0)
    (hz : IsPendulumBranch z) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (bnwLift 1 (pendulumSpringsPotential0 m g k l d)) z 3 =
      -2 * k * z 0 :=
  psd_hamVec_bnwLift_mom m g d hk hl hlr hz 0 (Or.inl rfl)

/-- Third reduced equation of motion for `bnwLift 1 (pendulumSpringsPotential0 m g k l d)`:
$\dot{y} = \frac{l y (y p_y + x p_x) + p_y r^3}{m r^2 (r + l)}$. -/
theorem pendulumSpringsHamiltonianVec_bnwLift_y {m : ℝ} (hm : m ≠ 0) (g : ℝ) {k l : ℝ} (d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0)
    (hz : IsPendulumBranch z) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (bnwLift 1 (pendulumSpringsPotential0 m g k l d)) z 1 =
      (l * z 1 * (z 1 * z 4 + z 0 * z 3) + z 4 * pendulumSpringsRadius z ^ 3) /
        (m * pendulumSpringsRadius z ^ 2 * (pendulumSpringsRadius z + l)) :=
  psd_hamVec_bnwLift_pos hm g d hk hl hlr hz 1

/-- Fourth reduced equation of motion for `bnwLift 1 (pendulumSpringsPotential0 m g k l d)`:
$\dot{p}_y = -2 k y - m g$. -/
theorem pendulumSpringsHamiltonianVec_bnwLift_py (m g : ℝ) {k l : ℝ} (d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0)
    (hz : IsPendulumBranch z) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (bnwLift 1 (pendulumSpringsPotential0 m g k l d)) z 4 =
      -2 * k * z 1 - m * g :=
  psd_hamVec_bnwLift_mom m g d hk hl hlr hz 1 (Or.inr rfl)

/-- First reduced equation of motion for `pendulumSpringsPotential1`:
$\dot{x} = \frac{l x (y p_y + x p_x) + p_x r^3}{m r^2 (r + l)}$. -/
theorem pendulumSpringsHamiltonianVec_x {m : ℝ} (hm : m ≠ 0) (g : ℝ) {k l : ℝ} (d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0)
    (hz : IsPendulumBranch z) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (pendulumSpringsPotential1 m g k l d) z 0 =
      (l * z 0 * (z 1 * z 4 + z 0 * z 3) + z 3 * pendulumSpringsRadius z ^ 3) /
        (m * pendulumSpringsRadius z ^ 2 * (pendulumSpringsRadius z + l)) :=
  (pendulumSpringsHamiltonianVec_phys_eq_bnwLift m g d hk hl hlr hz 0).trans
    (pendulumSpringsHamiltonianVec_bnwLift_x hm g d hk hl hlr hz)

/-- Second reduced equation of motion for `pendulumSpringsPotential1`:
$\dot{p}_x = -2 k x$. -/
theorem pendulumSpringsHamiltonianVec_px (m g : ℝ) {k l : ℝ} (d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0)
    (hz : IsPendulumBranch z) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (pendulumSpringsPotential1 m g k l d) z 3 =
      -2 * k * z 0 :=
  (pendulumSpringsHamiltonianVec_phys_eq_bnwLift m g d hk hl hlr hz 3).trans
    (pendulumSpringsHamiltonianVec_bnwLift_px m g d hk hl hlr hz)

/-- Third reduced equation of motion for `pendulumSpringsPotential1`:
$\dot{y} = \frac{l y (y p_y + x p_x) + p_y r^3}{m r^2 (r + l)}$. -/
theorem pendulumSpringsHamiltonianVec_y {m : ℝ} (hm : m ≠ 0) (g : ℝ) {k l : ℝ} (d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0)
    (hz : IsPendulumBranch z) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (pendulumSpringsPotential1 m g k l d) z 1 =
      (l * z 1 * (z 1 * z 4 + z 0 * z 3) + z 4 * pendulumSpringsRadius z ^ 3) /
        (m * pendulumSpringsRadius z ^ 2 * (pendulumSpringsRadius z + l)) :=
  (pendulumSpringsHamiltonianVec_phys_eq_bnwLift m g d hk hl hlr hz 1).trans
    (pendulumSpringsHamiltonianVec_bnwLift_y hm g d hk hl hlr hz)

/-- Fourth reduced equation of motion for `pendulumSpringsPotential1`:
$\dot{p}_y = -2 k y - m g$. -/
theorem pendulumSpringsHamiltonianVec_py (m g : ℝ) {k l : ℝ} (d : ℝ)
    {z : Fin (5 + 1) → ℝ} (hk : k ≠ 0) (hl : l ≠ 0) (hlr : l + pendulumSpringsRadius z ≠ 0)
    (hz : IsPendulumBranch z) :
    noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (pendulumSpringsPotential1 m g k l d) z 4 =
      -2 * k * z 1 - m * g :=
  (pendulumSpringsHamiltonianVec_phys_eq_bnwLift m g d hk hl hlr hz 4).trans
    (pendulumSpringsHamiltonianVec_bnwLift_py m g d hk hl hlr hz)

/-- Intended-domain joint non-vacuity witness: strictly positive physical parameters
`m = 1, g = 98 / 10, k = 2, l = 1, d = 1` and the extended state `z = ![0, 2, π, 0, 3, 0]`
jointly satisfy `IsPendulumBranch z`, `pendulumSpringsConstraint k l (bnwPhys z) = 0`,
`(faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z).det ≠ 0`, and nontrivial reduced dynamics
`ẏ = 3` and `ṗ_y = -89 / 5`. -/
theorem exists_pendulumSprings_reduced_dynamics_witness :
    ∃ (m g k l d : ℝ) (z : Fin (5 + 1) → ℝ),
      0 < m ∧ 0 < g ∧ 0 < k ∧ 0 < l ∧ 0 < d ∧
      IsPendulumBranch z ∧
      pendulumSpringsConstraint k l (bnwPhys z) = 0 ∧
      (faddeevJackiwMatrix (pendulumSpringsOneForm1 k l) z).det ≠ 0 ∧
      noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (pendulumSpringsPotential1 m g k l d) z 1 = 3 ∧
      noncanonicalHamiltonianVec (faddeevJackiwBracketMatrix (pendulumSpringsOneForm1 k l))
        (pendulumSpringsPotential1 m g k l d) z 4 = -89 / 5 := by
  let z₀ : Fin (5 + 1) → ℝ := ![0, 2, Real.pi, 0, 3, 0]
  have hr₀ : pendulumSpringsRadius z₀ = 2 := by
    rw [pendulumSpringsRadius_apply]
    simp only [z₀, Fin.isValue, Matrix.cons_val]
    rw [show (0 : ℝ) ^ 2 + 2 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hbranch : IsPendulumBranch z₀ := by
    rw [isPendulumBranch_iff, hr₀]
    simp only [z₀, Fin.isValue, Matrix.cons_val, Real.sin_pi, Real.cos_pi]
    norm_num
  refine ⟨1, 98 / 10, 2, 1, 1, z₀, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hbranch, pendulumSpringsConstraint_of_isPendulumBranch 2 1 hbranch, ?_, ?_, ?_⟩
  · rw [faddeevJackiwMatrix_pendulumSpringsOneForm1, det_pendulumSpringsSymplectic1,
      hbranch.denom_eq 1, hr₀]
    norm_num
  · rw [pendulumSpringsHamiltonianVec_y (by norm_num) (98 / 10) 1 (by norm_num) (by norm_num)
      (by rw [hr₀]; norm_num) hbranch, hr₀]
    simp only [z₀, Fin.isValue, Matrix.cons_val]; norm_num
  · rw [pendulumSpringsHamiltonianVec_py 1 (98 / 10) 1 (by norm_num) (by norm_num)
      (by rw [hr₀]; norm_num) hbranch]
    simp only [z₀, Fin.isValue, Matrix.cons_val]; norm_num

end ReducedDynamicsAndWitness

end Papers.arxiv_2311_09407
