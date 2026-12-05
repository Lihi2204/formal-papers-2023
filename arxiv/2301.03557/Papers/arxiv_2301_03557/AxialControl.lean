module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhangi Dwivedi, Nitu Kumari, Ranjit
   Kumar Upadhyay, "Chaos synchronization: Using prey abundance to synchronize two chaotic GLV
   models", arXiv:2301.03557 (v1), https://arxiv.org/abs/2301.03557. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2301_03557.Defs

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PlanarStability
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Linear Feedback Control of the Axial Equilibrium Point

This module formalizes the linear feedback stabilization of the unstable axial equilibrium
$X_1^* = (1, 1 + r, 0)$ (and at benchmark chaotic parameters $(p, q, r) = (2.9851, 3, 2)$,
$X_1^* = (1, 3, 0)$) of the three-dimensional generalized Lotka–Volterra model in Section 3.7 of
Dwivedi, Kumari, and Upadhyay (`arXiv:2301.03557v1`).

We verify that $X_1^*$ remains an equilibrium of `controlledGlvField`, compute the exact
block-upper-triangular controlled Jacobian and linearized error system, prove the exact
general-parameter Hurwitz stability criterion and Poincaré–Lyapunov nonlinear local exponential
stability, establish the paper's main axial-control asymptotic stability theorem literally as
stated, and carry out the exact quadratic Lyapunov matrix analysis showing both the sharp
Sylvester criterion and a concrete counterexample to the intermediate rounding constant `2.2528`
used in the paper's Lyapunov proof.

## Main declarations

* `Papers.arxiv_2301_03557.controlledGlvField_eqX1`: $X_1^* = (1, 1 + r, 0)$ is an equilibrium
  of the controlled 3D GLV system.
* `Papers.arxiv_2301_03557.controlledGlvJacobian_eqX1`, `linearizedErrorField`: explicit
  controlled Jacobian at $X_1^*$ and linearized error vector field at the benchmark parameters.
* `Papers.arxiv_2301_03557.isHurwitzStable_controlledGlvJacobian_eqX1`,
  `exists_ball_localExpDecay_controlledGlvField`: exact general-parameter Hurwitz stability
  criterion and nonlinear local exponential asymptotic stability at $X_1^*$.
* `Papers.arxiv_2301_03557.theorem_axial_control_asymptotic_stability`: Hurwitz and nonlinear
  local exponential asymptotic stability of $X_1^* = (1, 3, 0)$ under the exact gain inequalities
  of Section 3.7.
* `Papers.arxiv_2301_03557.axialLyapMatrix`, `hasDerivAt_axialLyap`,
  `neg_axialLyapMatrix_posDef_iff`, `neg_axialLyapMatrix_posDef_iff_forall_neg`: exact symmetric
  Lyapunov derivative matrix $M$, time derivative of $L(e) = \frac{1}{2}(e_1^2 + e_2^2 + e_3^2)$,
  and sharp Sylvester characterization of $(-M).\mathrm{PosDef}$.
* `Papers.arxiv_2301_03557.erratum_axialLyapMatrix_not_negDef_under_paper_bound`,
  `axialControl_positive_witness`: explicit counterexample refuting negative definiteness of $M$
  under the printed bound `2.2528`, and a positive benchmark witness at $(\mu_1, \mu_2, \mu_3) =
  (6, 2, 1)$.

## Source correspondence

- `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`):
  - Section 3.7 (Eqs. (39)–(45), L555–615): `controlledGlvField_eqX1`,
    `controlledGlvJacobian_eqX1`, `linearizedErrorField`.
  - Section 3.7 (Theorem 3.6, L578–587):
    `isHurwitzStable_controlledGlvJacobian_eqX1`, `exists_ball_localExpDecay_controlledGlvField`,
    `theorem_axial_control_asymptotic_stability`.
  - Section 3.7 (Proof of Theorem 3.6, Eqs. (46)–(49), L616–642): `axialLyapMatrix`,
    `axialLyapMatrix_eq_symmPart`, `dotProduct_axialLyapMatrix_mulVec`, `hasDerivAt_axialLyap`,
    `neg_axialLyapMatrix_posDef_iff`, `neg_axialLyapMatrix_posDef_iff_forall_neg`,
    `erratum_axialLyapMatrix_not_negDef_under_paper_bound`, `axialControl_positive_witness`.
-/

public section

namespace Papers.arxiv_2301_03557

open scoped Matrix

/-! ### 1. Controlled Axial Equilibrium and Linearized Error System -/

/-- The axial equilibrium $X_1^* = (1, 1 + r, 0)$ remains an equilibrium point of the linear
feedback-controlled 3D GLV vector field `controlledGlvField` for all parameters and gains. -/
theorem controlledGlvField_eqX1 (p q r μ₁ μ₂ μ₃ : ℝ) :
    controlledGlvField p q r μ₁ μ₂ μ₃ (eqX1 r) = 0 := by
  ext i; fin_cases i
  · change controlledGlvField p q r μ₁ μ₂ μ₃ (eqX1 r) 0 = 0
    simp only [controlledGlvField_zero, eqX1_zero, eqX1_one, eqX1_two]; ring
  · change controlledGlvField p q r μ₁ μ₂ μ₃ (eqX1 r) 1 = 0
    simp only [controlledGlvField_one, eqX1_zero, eqX1_one]; ring
  · change controlledGlvField p q r μ₁ μ₂ μ₃ (eqX1 r) 2 = 0
    simp only [controlledGlvField_two, eqX1_zero, eqX1_two]; ring

/-- Explicit block-upper-triangular form of the controlled Jacobian at the axial equilibrium
$X_1^* = (1, 1 + r, 0)$. -/
theorem controlledGlvJacobian_eqX1 (p q r μ₁ μ₂ μ₃ : ℝ) :
    controlledGlvJacobian p q r μ₁ μ₂ μ₃ (eqX1 r) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => r - μ₁
        | 0, 1 => -1
        | 0, 2 => -p
        | 1, 0 => 1 + r
        | 1, 1 => -μ₂
        | 1, 2 => 0
        | 2, 0 => 0
        | 2, 1 => 0
        | 2, 2 => p - q - μ₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, controlledGlvJacobian_apply,
      glvJacobian_00, glvJacobian_01, glvJacobian_02, glvJacobian_10, glvJacobian_11,
      glvJacobian_12, glvJacobian_20, glvJacobian_21, glvJacobian_22, eqX1_zero, eqX1_one,
      eqX1_two, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq, Fin.reduceEq,
      not_false_eq_true] <;> ring

/-- Linearized error vector field $\dot{e} = J_{\mathrm{ctrl}}(X_1^*) e$ at the benchmark chaotic
parameters $(p, q, r) = (2.9851, 3, 2)$ around $X_1^* = (1, 3, 0)$. -/
noncomputable def linearizedErrorField (μ₁ μ₂ μ₃ : ℝ) (e : Fin 3 → ℝ) : Fin 3 → ℝ :=
  controlledGlvJacobian glvBenchP glvBenchQ glvBenchR μ₁ μ₂ μ₃ (eqX1 glvBenchR) *ᵥ e

lemma linearizedErrorField_def (μ₁ μ₂ μ₃ : ℝ) (e : Fin 3 → ℝ) :
    linearizedErrorField μ₁ μ₂ μ₃ e =
      controlledGlvJacobian glvBenchP glvBenchQ glvBenchR μ₁ μ₂ μ₃ (eqX1 glvBenchR) *ᵥ e := by rfl

@[simp]
lemma linearizedErrorField_zero (μ₁ μ₂ μ₃ : ℝ) (e : Fin 3 → ℝ) :
    linearizedErrorField μ₁ μ₂ μ₃ e 0 =
      (2 - μ₁) * e 0 - e 1 - (29851 / 10000 : ℝ) * e 2 := by
  rw [linearizedErrorField_def, controlledGlvJacobian_eqX1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.of_apply, glvBenchP_def, glvBenchR_def]
  ring

@[simp]
lemma linearizedErrorField_one (μ₁ μ₂ μ₃ : ℝ) (e : Fin 3 → ℝ) :
    linearizedErrorField μ₁ μ₂ μ₃ e 1 = 3 * e 0 - μ₂ * e 1 := by
  rw [linearizedErrorField_def, controlledGlvJacobian_eqX1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.of_apply, glvBenchR_def]
  ring

@[simp]
lemma linearizedErrorField_two (μ₁ μ₂ μ₃ : ℝ) (e : Fin 3 → ℝ) :
    linearizedErrorField μ₁ μ₂ μ₃ e 2 = -((149 / 10000 : ℝ) + μ₃) * e 2 := by
  rw [linearizedErrorField_def, controlledGlvJacobian_eqX1, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.of_apply, glvBenchP_def, glvBenchQ_def]
  ring

/-! ### 2. General-Parameter Hurwitz Criterion and Nonlinear Local Exponential Stability -/

/-- Exact factored form of the characteristic polynomial of the controlled Jacobian at
$X_1^* = (1, 1 + r, 0)$, reflecting its block-upper-triangular structure. -/
theorem aeval_charpoly_controlledGlvJacobian_eqX1 (p q r μ₁ μ₂ μ₃ : ℝ) (z : ℂ) :
    Polynomial.aeval z (controlledGlvJacobian p q r μ₁ μ₂ μ₃ (eqX1 r)).charpoly =
      (z - ((p - q - μ₃ : ℝ) : ℂ)) *
        (z ^ 2 + ((μ₁ + μ₂ - r : ℝ) : ℂ) * z + (((μ₁ - r) * μ₂ + (1 + r) : ℝ) : ℂ)) := by
  set J := controlledGlvJacobian p q r μ₁ μ₂ μ₃ (eqX1 r)
  have hJ : J = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => r - μ₁ | 0, 1 => -1 | 0, 2 => -p
      | 1, 0 => 1 + r | 1, 1 => -μ₂ | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => p - q - μ₃ :=
    controlledGlvJacobian_eqX1 p q r μ₁ μ₂ μ₃
  have htr : J.trace = (r - μ₁) + (-μ₂) + (p - q - μ₃) := by
    rw [Matrix.trace_fin_three, hJ]; simp
  have hm2 : J.principalMinorSum 2 =
      ((μ₁ - r) * μ₂ + (1 + r)) + (r - μ₁ - μ₂) * (p - q - μ₃) := by
    rw [Matrix.principalMinorSum_two_fin_three, hJ]; simp; ring
  have hdet : J.det = ((μ₁ - r) * μ₂ + (1 + r)) * (p - q - μ₃) := by
    rw [Matrix.det_fin_three, hJ]; simp; ring
  rw [Matrix.aeval_charpoly_fin_three, htr, hm2, hdet]
  change z ^ 3 - (((r - μ₁ + -μ₂ + (p - q - μ₃) : ℝ) : ℂ)) * z ^ 2 +
      ((((μ₁ - r) * μ₂ + (1 + r) + (r - μ₁ - μ₂) * (p - q - μ₃) : ℝ) : ℂ)) * z -
      ((((μ₁ - r) * μ₂ + (1 + r)) * (p - q - μ₃) : ℝ) : ℂ) = _
  push_cast
  ring

/-- Exact necessary and sufficient Hurwitz stability criterion for the controlled Jacobian at
$X_1^* = (1, 1 + r, 0)$ for arbitrary parameters and feedback gains:
$r < \mu_1 + \mu_2$, $0 < (\mu_1 - r)\mu_2 + (1 + r)$, and $p - q < \mu_3$. -/
theorem isHurwitzStable_controlledGlvJacobian_eqX1 (p q r μ₁ μ₂ μ₃ : ℝ) :
    (controlledGlvJacobian p q r μ₁ μ₂ μ₃ (eqX1 r)).IsHurwitzStable ↔
      r < μ₁ + μ₂ ∧ 0 < (μ₁ - r) * μ₂ + (1 + r) ∧ p - q < μ₃ := by
  rw [Matrix.isHurwitzStable_iff]
  simp only [aeval_charpoly_controlledGlvJacobian_eqX1, mul_eq_zero, sub_eq_zero]
  constructor
  · intro h
    have h3 : p - q < μ₃ := by
      have hre := h ((p - q - μ₃ : ℝ) : ℂ) (Or.inl rfl)
      rw [Complex.ofReal_re] at hre; linarith
    have hquad : ∀ z : ℂ,
        z ^ 2 + ((μ₁ + μ₂ - r : ℝ) : ℂ) * z + (((μ₁ - r) * μ₂ + (1 + r) : ℝ) : ℂ) = 0 →
        z.re < 0 := fun z hz ↦ h z (Or.inr hz)
    obtain ⟨h1, h2⟩ := (ODE.forall_re_neg_of_quadratic_iff _ _).mp hquad
    exact ⟨by linarith, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩ z (hz | hz)
    · rw [hz, Complex.ofReal_re]; linarith
    · exact (ODE.forall_re_neg_of_quadratic_iff _ _).mpr ⟨by linarith, h2⟩ z hz

private lemma norm_sq_le_dotProduct_self (u : Fin 3 → ℝ) : ‖u‖ ^ 2 ≤ dotProduct u u := by
  have hnn : 0 ≤ dotProduct u u := by
    rw [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hpi : ‖u‖ ≤ Real.sqrt (dotProduct u u) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [dotProduct, Fin.sum_univ_three]
    fin_cases i
    · change u 0 ^ 2 ≤ _; nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    · change u 1 ^ 2 ≤ _; nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
    · change u 2 ^ 2 ≤ _; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hsq := pow_le_pow_left₀ (norm_nonneg u) hpi 2
  rwa [Real.sq_sqrt hnn] at hsq

private lemma hasDerivWithinAt_quadForm_symm {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.IsSymm)
    {u : ℝ → Fin 3 → ℝ} {u' : Fin 3 → ℝ} {s : ℝ}
    (hu : HasDerivWithinAt u u' (Set.Ici s) s) :
    HasDerivWithinAt (fun τ ↦ dotProduct (u τ) (P *ᵥ u τ))
      (2 * dotProduct (u s) (P *ᵥ u')) (Set.Ici s) s := by
  have hcoord : ∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ u τ i) (u' i) (Set.Ici s) s :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivWithinAt s hu
  have hfun : (fun τ ↦ dotProduct (u τ) (P *ᵥ u τ)) =
      fun τ ↦ ∑ i : Fin 3, ∑ j : Fin 3, P i j * (u τ i * u τ j) := by
    funext τ
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  have hd : HasDerivWithinAt (fun τ ↦ ∑ i : Fin 3, ∑ j : Fin 3, P i j * (u τ i * u τ j))
      (∑ i : Fin 3, ∑ j : Fin 3, P i j * (u' i * u s j + u s i * u' j)) (Set.Ici s) s := by
    refine HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦ ?_
    exact ((hcoord i).mul (hcoord j)).const_mul (P i j)
  refine hd.congr_deriv ?_
  have hsum :
      ∑ i : Fin 3, ∑ j : Fin 3, P i j * (u' i * u s j + u s i * u' j) =
        dotProduct u' (P *ᵥ u s) + dotProduct (u s) (P *ᵥ u') := by
    simp only [mul_add, Finset.sum_add_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsym : dotProduct u' (P *ᵥ u s) = dotProduct (u s) (P *ᵥ u') := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hP.eq]
  linarith

private lemma exists_lyapMatrix_bounds_of_hurwitz {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J.IsHurwitzStable) :
    ∃ (P : Matrix (Fin 3) (Fin 3) ℝ) (c₁ c₂ : ℝ),
      P.IsSymm ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ u w : Fin 3 → ℝ, |dotProduct u (P *ᵥ w)| ≤ c₂ * ‖u‖ * ‖w‖) ∧
      (∀ u : Fin 3 → ℝ, c₁ * ‖u‖ ^ 2 ≤ dotProduct u (P *ᵥ u)) ∧
      (∀ u : Fin 3 → ℝ, dotProduct u (P *ᵥ u) ≤ c₂ * ‖u‖ ^ 2) ∧
      (∀ u : Fin 3 → ℝ, 2 * dotProduct u (P *ᵥ (J *ᵥ u)) = -(dotProduct u u)) := by
  let P : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.infiniteControllabilityGramian Jᵀ (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hJ_tr : Jᵀ.IsHurwitzStable := hJ.transpose
  have hP_symm : P.IsSymm :=
    Matrix.isSymm_infiniteControllabilityGramian Jᵀ (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hP_lyap : Jᵀ * P + P * J = -1 := by
    simpa only [P, Matrix.transpose_transpose, Matrix.transpose_one, Matrix.mul_one] using
      hJ_tr.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hP_pd : P.PosDef := by
    refine (hJ_tr.posDef_infiniteControllabilityGramian_iff (1 : Matrix (Fin 3) (Fin 3) ℝ)).mpr ?_
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    simpa only [Matrix.transpose_one, pow_zero, Matrix.mul_one, Matrix.one_mulVec] using hv 0
  let c₂ : ℝ := (∑ i : Fin 3, ∑ j : Fin 3, |P i j|) + 1
  have hc₂ : 0 < c₂ := by
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |P i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hbil : ∀ u w : Fin 3 → ℝ, |dotProduct u (P *ᵥ w)| ≤ c₂ * ‖u‖ * ‖w‖ := by
    intro u w
    have hexp : dotProduct u (P *ᵥ w) = ∑ i : Fin 3, ∑ j : Fin 3, P i j * (u i * w j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp]
    have hsum_le : |∑ i : Fin 3, ∑ j : Fin 3, P i j * (u i * w j)| ≤
        (∑ i : Fin 3, ∑ j : Fin 3, |P i j|) * (‖u‖ * ‖w‖) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul]
      have hui : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
      have hwj : |w j| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w j
      exact mul_le_mul_of_nonneg_left (mul_le_mul hui hwj (abs_nonneg _) (norm_nonneg u))
        (abs_nonneg _)
    have hle : (∑ i : Fin 3, ∑ j : Fin 3, |P i j|) * (‖u‖ * ‖w‖) ≤ c₂ * (‖u‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_right (by dsimp [c₂]; linarith)
        (mul_nonneg (norm_nonneg u) (norm_nonneg w))
    linarith
  have hup : ∀ u : Fin 3 → ℝ, dotProduct u (P *ᵥ u) ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc dotProduct u (P *ᵥ u) ≤ |dotProduct u (P *ᵥ u)| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hbil u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  have hq_cont : Continuous fun u : Fin 3 → ℝ ↦ dotProduct u (P *ᵥ u) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hS_ne : (Metric.sphere (0 : Fin 3 → ℝ) 1).Nonempty := by
    refine ⟨fun _ ↦ 1, ?_⟩
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num) ?_
    simpa only [Real.norm_eq_abs, abs_one] using norm_le_pi_norm (fun _ : Fin 3 ↦ (1 : ℝ)) 0
  obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
    (isCompact_sphere (0 : Fin 3 → ℝ) 1).exists_isMinOn hS_ne hq_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  let c₁ : ℝ := dotProduct u₀ (P *ᵥ u₀)
  have hc₁ : 0 < c₁ := by simpa only [c₁, star_trivial] using hP_pd.dotProduct_mulVec_pos hu₀_ne
  have hlow : ∀ u : Fin 3 → ℝ, c₁ * ‖u‖ ^ 2 ≤ dotProduct u (P *ᵥ u) := fun u ↦ by
    by_cases hu : u = 0
    · simp [hu]
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let v : Fin 3 → ℝ := ‖u‖⁻¹ • u
      have hvS : v ∈ Metric.sphere (0 : Fin 3 → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnu), inv_mul_cancel₀ hnu.ne']
      have hmin : c₁ ≤ dotProduct v (P *ᵥ v) := hu₀_min hvS
      have hv_eq : dotProduct v (P *ᵥ v) = (‖u‖⁻¹) ^ 2 * dotProduct u (P *ᵥ u) := by
        simp only [v, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hv_eq] at hmin
      have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖u‖)
      have hcancel : (‖u‖⁻¹) ^ 2 * dotProduct u (P *ᵥ u) * ‖u‖ ^ 2 = dotProduct u (P *ᵥ u) := by
        field_simp [hnu.ne']
      rwa [hcancel] at hmul
  have hlyap_quad : ∀ u : Fin 3 → ℝ, 2 * dotProduct u (P *ᵥ (J *ᵥ u)) = -(dotProduct u u) := by
    intro u
    have h1 : dotProduct u ((Jᵀ * P) *ᵥ u) = dotProduct u (P *ᵥ (J *ᵥ u)) :=
      calc dotProduct u ((Jᵀ * P) *ᵥ u)
          = dotProduct (J *ᵥ u) (P *ᵥ u) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = dotProduct (P *ᵥ u) (J *ᵥ u) := dotProduct_comm _ _
        _ = dotProduct u (P *ᵥ (J *ᵥ u)) := by
              rw [← Matrix.vecMul_transpose, hP_symm.eq, ← Matrix.dotProduct_mulVec]
    have h2 : dotProduct u ((Jᵀ * P + P * J) *ᵥ u) = -(dotProduct u u) := by
      rw [hP_lyap, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
    rw [Matrix.add_mulVec, dotProduct_add, h1, ← Matrix.mulVec_mulVec] at h2
    linarith
  exact ⟨P, c₁, c₂, hP_symm, hc₁, hc₂, hbil, hlow, hup, hlyap_quad⟩

private lemma exists_ball_localExpDecay_finThree_of_hurwitz
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {J : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < ρ ∧
          ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  obtain ⟨P, c₁, c₂, hP_symm, hc₁, hc₂, hbil, hlow, hup, hlyap_quad⟩ :=
    exists_lyapMatrix_bounds_of_hurwitz hJ
  have hq_cont : Continuous fun u : Fin 3 → ℝ ↦ dotProduct u (P *ᵥ u) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  let r : ℝ := min ρ ρ₁; have hr : 0 < r := lt_min hρ hρ₁
  let Bbar : ℝ := c₁ * (r / 2) ^ 2; have hBbar : 0 < Bbar := by positivity
  let μ : ℝ := 1 / (2 * c₂); have hμ : 0 < μ := by positivity
  let α : ℝ := μ / 2; have hα : 0 < α := by positivity
  let K : ℝ := max 1 (Real.sqrt (c₂ / c₁))
  let δ : ℝ := min (ρ / 2) (Real.sqrt (Bbar / c₂))
  refine ⟨δ, ⟨lt_min (half_pos hρ) (Real.sqrt_pos.mpr (div_pos hBbar hc₂)),
    (min_le_left _ _).trans_lt (half_lt_self hρ)⟩, K, le_max_left _ _, α, hα,
    fun x hx_cont hx_deriv hx0 ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ dotProduct (x s - x₀) (P *ᵥ (x s - x₀))
  let V' : ℝ → ℝ := fun s ↦ 2 * dotProduct (x s - x₀) (P *ᵥ f (x s))
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    hq_cont.comp_continuousOn (hx_cont.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    hasDerivWithinAt_quadForm_symm hP_symm
      (((hx_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs)).sub_const x₀)
  have hV0_le : V 0 ≤ Bbar := by
    have hsq : ‖x 0 - x₀‖ ^ 2 ≤ Bbar / c₂ := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hx0.le.trans (min_le_right _ _)) 2
      rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at this
    calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
      _ ≤ c₂ * (Bbar / c₂) := mul_le_mul_of_nonneg_left hsq hc₂.le
      _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
  have hbelow_norm : ∀ u : Fin 3 → ℝ, dotProduct u (P *ᵥ u) ≤ Bbar → ‖u‖ ≤ r / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
  have hV_dec : ∀ s ∈ Set.Ici (0 : ℝ), V s ≤ Bbar → V' s ≤ -μ * V s := fun s _ hVs ↦ by
    set u : Fin 3 → ℝ := x s - x₀
    have hu_lt : dist (x s) x₀ < ρ₁ := by
      rw [dist_eq_norm]
      exact (hbelow_norm u hVs).trans_lt ((half_lt_self hr).trans_le (min_le_right ρ ρ₁))
    have hrem_s : ‖f (x s) - J *ᵥ u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hf0, sub_zero, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, u]
        using hrem hu_lt
    set w : Fin 3 → ℝ := f (x s) - J *ᵥ u
    have hV's : V' s = -(dotProduct u u) + 2 * dotProduct u (P *ᵥ w) := by
      dsimp only [V']
      rw [show f (x s) = J *ᵥ u + w by simp [w], Matrix.mulVec_add, dotProduct_add, mul_add,
        hlyap_quad u]
    have hpert : 2 * dotProduct u (P *ᵥ w) ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 : dotProduct u (P *ᵥ w) ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hbil u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    have hdiv : V s / c₂ ≤ ‖u‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup u)
    have hnsq := norm_sq_le_dotProduct_self u
    calc V' s ≤ -(1 / 2 : ℝ) * ‖u‖ ^ 2 := by linarith
      _ ≤ -(1 / 2 : ℝ) * (V s / c₂) := mul_le_mul_of_nonpos_left hdiv (by norm_num)
      _ = -μ * V s := by dsimp [μ]; field_simp [hc₂.ne']
  intro t ht
  obtain ⟨hVt_bar, hVt_exp⟩ :=
    ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hμ hBbar hV_cont hV_deriv hV0_le hV_dec ht
  rw [sub_zero] at hVt_exp
  refine ⟨(hbelow_norm (x t - x₀) hVt_bar).trans_lt ((half_lt_self hr).trans_le (min_le_left ρ ρ₁)),
    le_of_sq_le_sq ?_ (by positivity)⟩
  have h1 : c₁ * ‖x t - x₀‖ ^ 2 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) :=
    (hlow _).trans (hVt_exp.trans (mul_le_mul_of_nonneg_right (hup _) (Real.exp_pos _).le))
  have h2 : ‖x t - x₀‖ ^ 2 ≤ (c₂ / c₁) * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
  have hsq_exp : (Real.exp (-α * t)) ^ 2 = Real.exp (-μ * t) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [α]; ring
  have hKsq : c₂ / c₁ ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (c₂ / c₁))) 2
    rwa [Real.sq_sqrt (div_pos hc₂ hc₁).le] at this
  calc ‖x t - x₀‖ ^ 2 ≤ (c₂ / c₁) * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) := h2
    _ ≤ K ^ 2 * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) := by gcongr
    _ = (K * Real.exp (-α * t) * ‖x 0 - x₀‖) ^ 2 := by rw [mul_pow, mul_pow, hsq_exp]; ring

/-- Nonlinear local exponential asymptotic stability of the axial equilibrium
$X_1^* = (1, 1 + r, 0)$ for the feedback-controlled 3D GLV system whenever the exact Hurwitz
conditions hold. -/
theorem exists_ball_localExpDecay_controlledGlvField {p q r μ₁ μ₂ μ₃ ρ : ℝ}
    (hρ : 0 < ρ)
    (hsum : r < μ₁ + μ₂) (hdet : 0 < (μ₁ - r) * μ₂ + (1 + r)) (h3 : p - q < μ₃) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (controlledGlvField p q r μ₁ μ₂ μ₃ (x t)) (Set.Ici 0) t) →
        ‖x 0 - eqX1 r‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - eqX1 r‖ < ρ ∧
          ‖x t - eqX1 r‖ ≤ K * Real.exp (-α * t) * ‖x 0 - eqX1 r‖ :=
  exists_ball_localExpDecay_finThree_of_hurwitz hρ
    (controlledGlvField_eqX1 p q r μ₁ μ₂ μ₃)
    (hasFDerivAt_controlledGlvField p q r μ₁ μ₂ μ₃ (eqX1 r))
    ((isHurwitzStable_controlledGlvJacobian_eqX1 p q r μ₁ μ₂ μ₃).mpr ⟨hsum, hdet, h3⟩)

/-- **Axial-control asymptotic stability at benchmark parameters**: for any positive feedback gains
$\mu_1, \mu_2, \mu_3$ satisfying the three inequalities of Section 3.7, the controlled Jacobian at
$X_1^* = (1, 3, 0)$ is Hurwitz stable and $X_1^*$ is nonlinearly locally exponentially
asymptotically stable for `controlledGlvField glvBenchP glvBenchQ glvBenchR μ₁ μ₂ μ₃`. -/
theorem theorem_axial_control_asymptotic_stability {μ₁ μ₂ μ₃ : ℝ}
    (hgains : 0 < μ₁ ∧ 0 < μ₂ ∧ 0 < μ₃)
    (hineq : 2 < μ₁ ∧ 1 + 2 * μ₂ < μ₁ * μ₂ ∧
      μ₂ * (2 * μ₃ + 22528 / 10000) + μ₃ + 149 / 10000 <
        μ₁ * μ₂ * (μ₃ + 149 / 10000)) :
    (controlledGlvJacobian glvBenchP glvBenchQ glvBenchR μ₁ μ₂ μ₃
        (eqX1 glvBenchR)).IsHurwitzStable ∧
      ∀ ρ > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt x
              (controlledGlvField glvBenchP glvBenchQ glvBenchR μ₁ μ₂ μ₃ (x t))
              (Set.Ici 0) t) →
          ‖x 0 - eqX1 glvBenchR‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - eqX1 glvBenchR‖ < ρ ∧
            ‖x t - eqX1 glvBenchR‖ ≤ K * Real.exp (-α * t) * ‖x 0 - eqX1 glvBenchR‖ := by
  have hsum : glvBenchR < μ₁ + μ₂ := by rw [glvBenchR_def]; linarith [hgains.2.1, hineq.1]
  have hdet : 0 < (μ₁ - glvBenchR) * μ₂ + (1 + glvBenchR) := by
    rw [glvBenchR_def]; linarith [hineq.2.1]
  have hΔ₂ : 0 < (μ₁ - 2) * μ₂ - 1 := by linarith [hineq.2.1]
  have hprod : 0 < ((μ₁ - 2) * μ₂ - 1) * (μ₃ + 149 / 10000) := by
    have hμ₂ : 0 < μ₂ := hgains.2.1
    have h3 := hineq.2.2
    nlinarith
  have hthird : glvBenchP - glvBenchQ < μ₃ := by
    rw [glvBenchP_def, glvBenchQ_def]
    linarith [pos_of_mul_pos_right hprod hΔ₂.le]
  refine ⟨(isHurwitzStable_controlledGlvJacobian_eqX1 glvBenchP glvBenchQ glvBenchR μ₁ μ₂ μ₃).mpr
      ⟨hsum, hdet, hthird⟩, fun ρ hρ ↦
    exists_ball_localExpDecay_controlledGlvField hρ hsum hdet hthird⟩

/-! ### 3. Faithful Lyapunov Matrix Analysis and Proof Erratum -/

/-- Exact symmetric $3 \times 3$ matrix $M$ representing the quadratic form
$\dot{L}(e) = e^T M e$ for the Lyapunov function $L(e) = \frac{1}{2}(e_1^2 + e_2^2 + e_3^2)$
along the linearized error system (with exact off-diagonal entry $-p / 2 = -29851 / 20000$). -/
noncomputable def axialLyapMatrix (μ₁ μ₂ μ₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 - μ₁
    | 0, 1 => 1
    | 0, 2 => -(glvBenchP / 2)
    | 1, 0 => 1
    | 1, 1 => -μ₂
    | 1, 2 => 0
    | 2, 0 => -(glvBenchP / 2)
    | 2, 1 => 0
    | 2, 2 => -(149 / 10000 + μ₃)

lemma axialLyapMatrix_def (μ₁ μ₂ μ₃ : ℝ) :
    axialLyapMatrix μ₁ μ₂ μ₃ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 2 - μ₁
        | 0, 1 => 1
        | 0, 2 => -(glvBenchP / 2)
        | 1, 0 => 1
        | 1, 1 => -μ₂
        | 1, 2 => 0
        | 2, 0 => -(glvBenchP / 2)
        | 2, 1 => 0
        | 2, 2 => -(149 / 10000 + μ₃) := by rfl

lemma axialLyapMatrix_isSymm (μ₁ μ₂ μ₃ : ℝ) : (axialLyapMatrix μ₁ μ₂ μ₃).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, axialLyapMatrix_def]
  fin_cases i <;> fin_cases j <;> rfl

lemma axialLyapMatrix_isHermitian (μ₁ μ₂ μ₃ : ℝ) : (axialLyapMatrix μ₁ μ₂ μ₃).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (axialLyapMatrix_isSymm μ₁ μ₂ μ₃)

/-- `axialLyapMatrix μ₁ μ₂ μ₃` is the exact symmetric part $\frac{1}{2}(J + J^T)$ of the
controlled benchmark Jacobian at $X_1^* = (1, 3, 0)$. -/
theorem axialLyapMatrix_eq_symmPart (μ₁ μ₂ μ₃ : ℝ) :
    axialLyapMatrix μ₁ μ₂ μ₃ =
      (1 / 2 : ℝ) •
        (controlledGlvJacobian glvBenchP glvBenchQ glvBenchR μ₁ μ₂ μ₃ (eqX1 glvBenchR) +
          (controlledGlvJacobian glvBenchP glvBenchQ glvBenchR μ₁ μ₂ μ₃ (eqX1 glvBenchR))ᵀ) := by
  ext i j
  rw [axialLyapMatrix_def, controlledGlvJacobian_eqX1]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, glvBenchP_def, glvBenchQ_def,
      glvBenchR_def] <;> ring

/-- Explicit quadratic-form expansion of $e^T M e$ for `axialLyapMatrix μ₁ μ₂ μ₃`. -/
theorem dotProduct_axialLyapMatrix_mulVec (μ₁ μ₂ μ₃ : ℝ) (e : Fin 3 → ℝ) :
    dotProduct e (axialLyapMatrix μ₁ μ₂ μ₃ *ᵥ e) =
      (2 - μ₁) * (e 0) ^ 2 + 2 * e 0 * e 1 - μ₂ * (e 1) ^ 2 -
        (29851 / 10000 : ℝ) * e 0 * e 2 - (149 / 10000 + μ₃) * (e 2) ^ 2 := by
  rw [axialLyapMatrix_def, dotProduct, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
    glvBenchP_def]
  ring

/-- Exact time derivative of the quadratic Lyapunov function
$L(e) = \frac{1}{2}(e_1^2 + e_2^2 + e_3^2)$ along any solution $e(t)$ of the linearized error
system `linearizedErrorField μ₁ μ₂ μ₃`. -/
theorem hasDerivAt_axialLyap {μ₁ μ₂ μ₃ : ℝ} {e : ℝ → Fin 3 → ℝ} {t : ℝ}
    (he : HasDerivAt e (linearizedErrorField μ₁ μ₂ μ₃ (e t)) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ((e s 0) ^ 2 + (e s 1) ^ 2 + (e s 2) ^ 2))
      (dotProduct (e t) (axialLyapMatrix μ₁ μ₂ μ₃ *ᵥ e t)) t := by
  have he_coord :
      ∀ i : Fin 3, HasDerivAt (fun s ↦ e s i) (linearizedErrorField μ₁ μ₂ μ₃ (e t) i) t :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt t he
  have hsum := (((he_coord 0).pow 2 |>.add ((he_coord 1).pow 2)).add
    ((he_coord 2).pow 2)).const_mul (1 / 2 : ℝ)
  refine hsum.congr_deriv ?_
  rw [dotProduct_axialLyapMatrix_mulVec, linearizedErrorField_zero, linearizedErrorField_one,
    linearizedErrorField_two]
  simp only [Nat.cast_ofNat]
  ring

private lemma neg_dotProduct_axialLyapMatrix_eq (μ₁ μ₂ μ₃ : ℝ) (e : Fin 3 → ℝ) :
    dotProduct e ((-axialLyapMatrix μ₁ μ₂ μ₃) *ᵥ e) =
      (μ₁ - 2) * (e 0) ^ 2 - 2 * e 0 * e 1 + μ₂ * (e 1) ^ 2 +
        (29851 / 10000 : ℝ) * e 0 * e 2 + (μ₃ + 149 / 10000) * (e 2) ^ 2 := by
  rw [Matrix.neg_mulVec, dotProduct_neg, dotProduct_axialLyapMatrix_mulVec]; ring

private lemma neg_dotProduct_axialLyapMatrix_sos {μ₁ μ₂ μ₃ : ℝ}
    (hμ₂ : μ₂ ≠ 0) (hd₃ : μ₃ + 149 / 10000 ≠ 0) (e : Fin 3 → ℝ) :
    dotProduct e ((-axialLyapMatrix μ₁ μ₂ μ₃) *ᵥ e) =
      ((μ₁ * μ₂ * (μ₃ + 149 / 10000) -
          (μ₂ * (2 * μ₃ + 903002201 / 400000000) + μ₃ + 149 / 10000)) /
          (μ₂ * (μ₃ + 149 / 10000))) * (e 0) ^ 2 +
        μ₂ * (e 1 - e 0 / μ₂) ^ 2 +
        (μ₃ + 149 / 10000) * (e 2 + (29851 / 20000 : ℝ) * e 0 / (μ₃ + 149 / 10000)) ^ 2 := by
  rw [neg_dotProduct_axialLyapMatrix_eq]
  have hμ₃ : μ₃ = (μ₃ + 149 / 10000) - 149 / 10000 := by ring
  generalize μ₃ + 149 / 10000 = d₃ at hd₃ hμ₃ ⊢
  rw [hμ₃]
  field_simp [hμ₂, hd₃]
  ring

/-- **Exact Sylvester criterion for negative definiteness of the Lyapunov matrix**:
$(-M)$ is positive definite if and only if $\mu_1 > 2$, $\mu_1 \mu_2 > 1 + 2\mu_2$, and
$\mu_1 \mu_2 (\mu_3 + 0.0149) > \mu_2 (2\mu_3 + 903002201 / 400000000) + \mu_3 + 0.0149$. -/
theorem neg_axialLyapMatrix_posDef_iff (μ₁ μ₂ μ₃ : ℝ) :
    (-axialLyapMatrix μ₁ μ₂ μ₃).PosDef ↔
      2 < μ₁ ∧ 1 + 2 * μ₂ < μ₁ * μ₂ ∧
      μ₂ * (2 * μ₃ + 903002201 / 400000000) + μ₃ + 149 / 10000 <
        μ₁ * μ₂ * (μ₃ + 149 / 10000) := by
  constructor
  · intro hpd
    have hpos : ∀ e : Fin 3 → ℝ, e ≠ 0 → 0 < dotProduct e ((-axialLyapMatrix μ₁ μ₂ μ₃) *ᵥ e) :=
      fun e he ↦ by simpa only [star_trivial] using hpd.dotProduct_mulVec_pos he
    have h1 : 2 < μ₁ := by
      have hval := hpos ![1, 0, 0] (fun h ↦ by simpa using congrFun h 0)
      rw [neg_dotProduct_axialLyapMatrix_eq] at hval; norm_num at hval; linarith
    have hμ₂_pos : 0 < μ₂ := by
      have hval := hpos ![0, 1, 0] (fun h ↦ by simpa using congrFun h 1)
      rw [neg_dotProduct_axialLyapMatrix_eq] at hval; norm_num at hval; exact hval
    have h2 : 1 + 2 * μ₂ < μ₁ * μ₂ := by
      have hval := hpos ![μ₂, 1, 0] (fun h ↦ by simpa using congrFun h 1)
      rw [neg_dotProduct_axialLyapMatrix_eq] at hval
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hval
      have hfac := pos_of_mul_pos_right (by linarith : 0 < μ₂ * (μ₁ * μ₂ - 2 * μ₂ - 1)) hμ₂_pos.le
      linarith
    have hd₃_pos : 0 < μ₃ + 149 / 10000 := by
      have hval := hpos ![0, 0, 1] (fun h ↦ by simpa using congrFun h 2)
      rw [neg_dotProduct_axialLyapMatrix_eq] at hval; norm_num at hval; exact hval
    have h3 : μ₂ * (2 * μ₃ + 903002201 / 400000000) + μ₃ + 149 / 10000 <
        μ₁ * μ₂ * (μ₃ + 149 / 10000) := by
      set d₃ : ℝ := μ₃ + 149 / 10000
      let v : Fin 3 → ℝ := ![μ₂ * d₃, d₃, -(29851 / 20000) * μ₂]
      have hv_ne : v ≠ 0 := fun h ↦ by
        have h0 := congrFun h 0
        simp only [v, Matrix.cons_val_zero, Pi.zero_apply] at h0
        exact (mul_pos hμ₂_pos hd₃_pos).ne' h0
      have hval := hpos v hv_ne
      rw [neg_dotProduct_axialLyapMatrix_eq] at hval
      have hsimp :
          (μ₁ - 2) * (v 0) ^ 2 - 2 * v 0 * v 1 + μ₂ * (v 1) ^ 2 +
            (29851 / 10000 : ℝ) * v 0 * v 2 + (μ₃ + 149 / 10000) * (v 2) ^ 2 =
          (μ₂ * d₃) *
            (μ₁ * μ₂ * (μ₃ + 149 / 10000) -
              (μ₂ * (2 * μ₃ + 903002201 / 400000000) + μ₃ + 149 / 10000)) := by
        simp only [v, d₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hsimp] at hval
      exact sub_pos.mp (pos_of_mul_pos_right hval (mul_pos hμ₂_pos hd₃_pos).le)
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hμ₂_pos : 0 < μ₂ := by nlinarith
    have hΔ₂ : 0 < (μ₁ - 2) * μ₂ - 1 := by linarith
    have hd₃_pos : 0 < μ₃ + 149 / 10000 := by
      have hsplit : ((μ₁ - 2) * μ₂ - 1) * (μ₃ + 149 / 10000) =
          (μ₁ * μ₂ * (μ₃ + 149 / 10000) -
            (μ₂ * (2 * μ₃ + 903002201 / 400000000) + μ₃ + 149 / 10000)) +
          μ₂ * (29851 / 20000 : ℝ) ^ 2 := by ring
      exact pos_of_mul_pos_right (by rw [hsplit]; nlinarith [sq_nonneg (29851 / 20000 : ℝ)]) hΔ₂.le
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (axialLyapMatrix_isHermitian μ₁ μ₂ μ₃).neg fun e he ↦ ?_
    simp only [star_trivial]
    rw [neg_dotProduct_axialLyapMatrix_sos hμ₂_pos.ne' hd₃_pos.ne' e]
    set c₀ : ℝ :=
      (μ₁ * μ₂ * (μ₃ + 149 / 10000) -
        (μ₂ * (2 * μ₃ + 903002201 / 400000000) + μ₃ + 149 / 10000)) /
      (μ₂ * (μ₃ + 149 / 10000))
    have hc₀ : 0 < c₀ := div_pos (by linarith) (mul_pos hμ₂_pos hd₃_pos)
    have ht1 : 0 ≤ c₀ * (e 0) ^ 2 := mul_nonneg hc₀.le (sq_nonneg _)
    have ht2 : 0 ≤ μ₂ * (e 1 - e 0 / μ₂) ^ 2 := mul_nonneg hμ₂_pos.le (sq_nonneg _)
    have ht3 : 0 ≤ (μ₃ + 149 / 10000) *
        (e 2 + (29851 / 20000 : ℝ) * e 0 / (μ₃ + 149 / 10000)) ^ 2 :=
      mul_nonneg hd₃_pos.le (sq_nonneg _)
    by_cases h0 : e 0 ≠ 0
    · linarith [mul_pos hc₀ (sq_pos_of_ne_zero h0)]
    · push Not at h0
      by_cases h1e : e 1 ≠ 0
      · have hpos1 : 0 < μ₂ * (e 1 - e 0 / μ₂) ^ 2 := by
          rw [h0, zero_div, sub_zero]; exact mul_pos hμ₂_pos (sq_pos_of_ne_zero h1e)
        linarith
      · push Not at h1e
        have h2e : e 2 ≠ 0 := fun h2z ↦ he (by ext i; fin_cases i <;> assumption)
        have hpos2 : 0 < (μ₃ + 149 / 10000) *
            (e 2 + (29851 / 20000 : ℝ) * e 0 / (μ₃ + 149 / 10000)) ^ 2 := by
          rw [h0, mul_zero, zero_div, add_zero]; exact mul_pos hd₃_pos (sq_pos_of_ne_zero h2e)
        linarith

/-- Positive definiteness of `-axialLyapMatrix μ₁ μ₂ μ₃` is equivalent to strict negativity of the
quadratic form $e^T M e$ on all nonzero error vectors $e \in \mathbb{R}^3$. -/
theorem neg_axialLyapMatrix_posDef_iff_forall_neg (μ₁ μ₂ μ₃ : ℝ) :
    (-axialLyapMatrix μ₁ μ₂ μ₃).PosDef ↔
      ∀ e : Fin 3 → ℝ, e ≠ 0 → dotProduct e (axialLyapMatrix μ₁ μ₂ μ₃ *ᵥ e) < 0 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩ e he
    have h := hpos he
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at h; linarith
  · intro hneg
    refine ⟨(axialLyapMatrix_isHermitian μ₁ μ₂ μ₃).neg, fun e he ↦ ?_⟩
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_pos]
    exact hneg e he

/-- **Erratum counterexample for the Lyapunov proof bound `2.2528`**: the positive feedback gains
$(\mu_1, \mu_2, \mu_3) = (5193 / 1000, 1, 1)$ satisfy all three printed inequalities of Section 3.7,
yet $e^T M e > 0$ at $e = (2, 2, -3)$, so `axialLyapMatrix μ₁ μ₂ μ₃` is not negative definite. -/
theorem erratum_axialLyapMatrix_not_negDef_under_paper_bound :
    let μ₁ : ℝ := 5193 / 1000
    let μ₂ : ℝ := 1
    let μ₃ : ℝ := 1
    let e : Fin 3 → ℝ := ![2, 2, -3]
    0 < μ₁ ∧ 0 < μ₂ ∧ 0 < μ₃ ∧
    2 < μ₁ ∧ 1 + 2 * μ₂ < μ₁ * μ₂ ∧
    μ₂ * (2 * μ₃ + 22528 / 10000) + μ₃ + 149 / 10000 < μ₁ * μ₂ * (μ₃ + 149 / 10000) ∧
    e ≠ 0 ∧
    0 < dotProduct e (axialLyapMatrix μ₁ μ₂ μ₃ *ᵥ e) ∧
    ¬ (-axialLyapMatrix μ₁ μ₂ μ₃).PosDef := by
  dsimp only
  have he_ne : (![2, 2, -3] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hquad_pos : 0 < dotProduct (![2, 2, -3] : Fin 3 → ℝ)
      (axialLyapMatrix (5193 / 1000) 1 1 *ᵥ ![2, 2, -3]) := by
    rw [dotProduct_axialLyapMatrix_mulVec]; norm_num
  have hnot_pd : ¬ (-axialLyapMatrix (5193 / 1000) 1 1).PosDef := by
    rw [neg_axialLyapMatrix_posDef_iff_forall_neg]
    intro hneg; linarith [hneg ![2, 2, -3] he_ne]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    he_ne, hquad_pos, hnot_pd⟩

/-- Positive non-vacuity witness at $(\mu_1, \mu_2, \mu_3) = (6, 2, 1)$, where the printed
inequalities of Section 3.7, strict negative definiteness of the exact Lyapunov matrix $M$, and
Hurwitz stability of the controlled Jacobian all hold simultaneously. -/
theorem axialControl_positive_witness :
    let μ₁ : ℝ := 6
    let μ₂ : ℝ := 2
    let μ₃ : ℝ := 1
    0 < μ₁ ∧ 0 < μ₂ ∧ 0 < μ₃ ∧
    2 < μ₁ ∧ 1 + 2 * μ₂ < μ₁ * μ₂ ∧
    μ₂ * (2 * μ₃ + 22528 / 10000) + μ₃ + 149 / 10000 < μ₁ * μ₂ * (μ₃ + 149 / 10000) ∧
    (-axialLyapMatrix μ₁ μ₂ μ₃).PosDef ∧
    (controlledGlvJacobian glvBenchP glvBenchQ glvBenchR μ₁ μ₂ μ₃
      (eqX1 glvBenchR)).IsHurwitzStable := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [neg_axialLyapMatrix_posDef_iff]; norm_num
  · rw [isHurwitzStable_controlledGlvJacobian_eqX1, glvBenchP_def, glvBenchQ_def, glvBenchR_def]
    norm_num

end Papers.arxiv_2301_03557
