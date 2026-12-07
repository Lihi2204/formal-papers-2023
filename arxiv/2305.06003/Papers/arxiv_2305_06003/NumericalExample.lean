module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On Riccati
   contraction in time-varying linear-quadratic control", arXiv:2305.06003 (v2),
   https://arxiv.org/abs/2305.06003. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06003.LiftedContraction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical Example of Lifted Riccati Contraction (Section 4)

This module formalizes the concrete $2$-state, $1$-input time-varying linear-quadratic control
example from Section 4 (`\label{sec:example}`) of `arXiv:2305.06003v2`:
$$Q_k = \begin{bmatrix} 10 & 4 \\ 4 & 7 \end{bmatrix} + \alpha^k \sin(\omega k)
  \begin{bmatrix} 2 & 1 \\ 1 & 3 \end{bmatrix}, \quad
  R_k = 5 + 4 \alpha^k \sin(\omega k),$$
$$A_k = \begin{bmatrix} 5 & 3 \\ 2 & 1 \end{bmatrix} + \alpha^k \sin(\omega k)
  \begin{bmatrix} 10 & 20 \\ 30 & 10 \end{bmatrix}, \quad
  B_k = \begin{bmatrix} 2 \\ 3 \end{bmatrix} + \alpha^k \sin(\omega k)
  \begin{bmatrix} 10 \\ 20 \end{bmatrix}$$
with $\alpha = 0.9$ and $\omega = 1$.

We establish:
- Uniform positive definiteness $Q_k \in \mathbb{S}_{++}^2$ and $R_k \in \mathbb{S}_{++}^1$ for
  all $k \in \mathbb{N}_0$.
- Non-singularity of $A_k$ for **all** $k \in \mathbb{N}_0$ (`exampleA_isStateMatrixInvertible`,
  verifying standing Assumption 1) and uniform $2$-step controllability and observability for
  **all** $t \in \mathbb{N}_0$ (`example_isUniformlyControllableObservable`, verifying
  Assumption 2), yielding a full concrete instantiation of Theorem 1
  (`example_lifted_strict_contraction`) and Proposition 3
  (`example_riccatiCompose_strict_contraction`) for every $t \in \mathbb{N}_0$, as well as
  $T = 20$ trajectory contraction (`example_trajectory_contraction`).
- Non-contraction of the un-lifted Riccati operator $\mathcal{R}_{19}$ in the induced Euclidean
  $2$-norm on $X_{20} = 10^{-2} I_2$ and $Y_{20} = 10^2 I_2$:
  $\|\mathcal{R}_{19}(X_{20}) - \mathcal{R}_{19}(Y_{20})\|_2 > \|X_{20} - Y_{20}\|_2$.

## Main declarations

- `exampleSignal`, `exampleSignal_def`, `exampleQ`, `exampleQ_def`, `exampleR`, `exampleR_def`,
  `exampleA`, `exampleA_def`, `exampleB`, `exampleB_def`.
- `exampleQ_posDef`, `exampleR_posDef`, `exampleA_isUnit_zero`, `exampleA_isUnit_one`,
  `exampleA_isUnit_of_ge`, `exampleA_isStateMatrixInvertible`.
- `example_liftedGamma_surjective`, `example_liftedXi_injective`,
  `example_liftedGamma_zero_surjective`, `example_liftedXi_zero_injective`,
  `example_isUniformlyControllableObservable`, `example_lifted_strict_contraction`,
  `example_riccatiCompose_strict_contraction`, `example_trajectory_contraction`.
- `example_l2_opNorm_noncontraction`.

## Source correspondence

- `root.tex`, Section 4 (`\label{sec:example}`):
  - System data ($\alpha = 0.9$, $\omega = 1$): `exampleQ`, `exampleR`, `exampleA`, `exampleB`.
  - Standing Assumption 1 ($A_k$ non-singular for all $k \in \mathbb{N}_0$):
    `exampleA_isStateMatrixInvertible`.
  - Uniform $2$-step controllability/observability (Assumption 2) and lifted strict contraction
    (Theorem 1 / Proposition 3): `example_isUniformlyControllableObservable`,
    `example_lifted_strict_contraction`, `example_riccatiCompose_strict_contraction`,
    `example_trajectory_contraction`.
  - Induced $2$-norm non-contraction on $X_{20} = 10^{-2} I_2, Y_{20} = 10^2 I_2$:
    `example_l2_opNorm_noncontraction`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06003

open Finset Set
open scoped BigOperators Matrix MatrixOrder InnerProductSpace RealInnerProductSpace
  Matrix.Norms.L2Operator

/-! ### System Matrices and Signal Bounds -/

section ExampleSystem

/-- Time-varying modulation signal $s_k = (9 / 10)^k \sin(k)$ for $\alpha = 0.9$, $\omega = 1$. -/
def exampleSignal (k : ℕ) : ℝ :=
  ((9 : ℝ) / 10) ^ k * Real.sin (k : ℝ)

/-- Definitional unfolding of `exampleSignal`. -/
theorem exampleSignal_def (k : ℕ) :
    exampleSignal k = ((9 : ℝ) / 10) ^ k * Real.sin (k : ℝ) := by rfl

/-- Uniform bound $|s_k| \le 1$ for all $k \in \mathbb{N}_0$. -/
theorem abs_exampleSignal_le_one (k : ℕ) : |exampleSignal k| ≤ 1 := by
  rw [exampleSignal, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : ((9 : ℝ) / 10) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  calc ((9 : ℝ) / 10) ^ k * |Real.sin (k : ℝ)|
      ≤ 1 * 1 := mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
    _ = 1 := by norm_num

/-- State cost matrix $Q_k \in \mathbb{R}^{2 \times 2}$ in Section 4. -/
def exampleQ (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 10 + 2 * exampleSignal k
    | 0, 1 => 4 + exampleSignal k
    | 1, 0 => 4 + exampleSignal k
    | _, _ => 7 + 3 * exampleSignal k

/-- Definitional unfolding of `exampleQ`. -/
theorem exampleQ_def (k : ℕ) :
    exampleQ k =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 10 + 2 * exampleSignal k
        | 0, 1 => 4 + exampleSignal k
        | 1, 0 => 4 + exampleSignal k
        | _, _ => 7 + 3 * exampleSignal k := by rfl

/-- Input cost matrix $R_k \in \mathbb{R}^{1 \times 1}$ in Section 4. -/
def exampleR (k : ℕ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 5 + 4 * exampleSignal k

/-- Definitional unfolding of `exampleR`. -/
theorem exampleR_def (k : ℕ) :
    exampleR k = Matrix.of fun _ _ ↦ 5 + 4 * exampleSignal k := by rfl

/-- State transition matrix $A_k \in \mathbb{R}^{2 \times 2}$ in Section 4. -/
def exampleA (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 5 + 10 * exampleSignal k
    | 0, 1 => 3 + 20 * exampleSignal k
    | 1, 0 => 2 + 30 * exampleSignal k
    | _, _ => 1 + 10 * exampleSignal k

/-- Definitional unfolding of `exampleA`. -/
theorem exampleA_def (k : ℕ) :
    exampleA k =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 5 + 10 * exampleSignal k
        | 0, 1 => 3 + 20 * exampleSignal k
        | 1, 0 => 2 + 30 * exampleSignal k
        | _, _ => 1 + 10 * exampleSignal k := by rfl

/-- Input matrix $B_k \in \mathbb{R}^{2 \times 1}$ in Section 4. -/
def exampleB (k : ℕ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    match i.val with
    | 0 => 2 + 10 * exampleSignal k
    | _ => 3 + 20 * exampleSignal k

/-- Definitional unfolding of `exampleB`. -/
theorem exampleB_def (k : ℕ) :
    exampleB k =
      Matrix.of fun i _ ↦
        match i.val with
        | 0 => 2 + 10 * exampleSignal k
        | _ => 3 + 20 * exampleSignal k := by rfl

/-- Positive definiteness of $Q_k$ for all $k \in \mathbb{N}_0$. -/
theorem exampleQ_posDef (k : ℕ) : (exampleQ k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleQ]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      exampleQ, Matrix.of_apply, Fin.val_zero, Fin.val_one]
    have hs := abs_le.mp (abs_exampleSignal_le_one k)
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2])
    have hsq1 : 0 ≤ (v 0) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (v 1) ^ 2 := sq_nonneg _
    have hsq_mix : 0 ≤ (2 * v 0 + v 1) ^ 2 := sq_nonneg _
    have hpos_sum : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
      rcases hv_ne with h0 | h1
      · linarith [sq_pos_of_ne_zero h0]
      · linarith [sq_pos_of_ne_zero h1]
    have hs_sq : 0 ≤ (exampleSignal k) ^ 2 := sq_nonneg _
    have hs_le_sq : (exampleSignal k) ^ 2 ≤ 1 := by nlinarith
    have hquad :
        v 0 * ((10 + 2 * exampleSignal k) * v 0 + (4 + exampleSignal k) * v 1) +
          v 1 * ((4 + exampleSignal k) * v 0 + (7 + 3 * exampleSignal k) * v 1) =
        2 * (2 * v 0 + v 1) ^ 2 + (2 + 2 * exampleSignal k) * (v 0) ^ 2 +
          (5 + 3 * exampleSignal k) * (v 1) ^ 2 + 2 * exampleSignal k * v 0 * v 1 := by ring
    have hcross : 0 ≤ 2 * (v 0) ^ 2 + 2 * (v 1) ^ 2 + 2 * exampleSignal k * v 0 * v 1 := by
      have h1 : 0 ≤ (v 0 + exampleSignal k * v 1) ^ 2 := sq_nonneg _
      have h2 : (exampleSignal k) ^ 2 * (v 1) ^ 2 ≤ (v 1) ^ 2 := by nlinarith
      nlinarith
    nlinarith

/-- Positive definiteness of $R_k$ for all $k \in \mathbb{N}_0$. -/
theorem exampleR_posDef (k : ℕ) : (exampleR k).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j; fin_cases i; fin_cases j; simp [exampleR]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one,
      exampleR, Matrix.of_apply]
    have hs := abs_le.mp (abs_exampleSignal_le_one k)
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
    have hsq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
    nlinarith

/-- Determinant formula $\det(A_k) = -(1 + 70 s_k + 500 s_k^2)$. -/
theorem det_exampleA (k : ℕ) :
    (exampleA k).det = -(1 + 70 * exampleSignal k + 500 * (exampleSignal k) ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [exampleA, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  ring

/-- Non-singularity of $A_0$. -/
theorem exampleA_isUnit_zero : IsUnit (exampleA 0) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_exampleA]
  simp [exampleSignal]

/-- Non-singularity of $A_1$. -/
theorem exampleA_isUnit_one : IsUnit (exampleA 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_exampleA]
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hs : 0 < exampleSignal 1 := by
    simp only [exampleSignal, Nat.cast_one, pow_one]
    positivity
  have hneg : -(1 + 70 * exampleSignal 1 + 500 * (exampleSignal 1) ^ 2) < 0 := by
    nlinarith [sq_nonneg (exampleSignal 1)]
  exact isUnit_iff_ne_zero.mpr hneg.ne

/-- Non-singularity of $A_k$ for all $k \ge 44$ (where $|s_k| < 10^{-2}$). -/
theorem exampleA_isUnit_of_ge {k : ℕ} (hk : 44 ≤ k) : IsUnit (exampleA k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_exampleA]
  have hpow : ((9 : ℝ) / 10) ^ k ≤ ((9 : ℝ) / 10) ^ 44 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hk
  have habs_s : |exampleSignal k| ≤ ((9 : ℝ) / 10) ^ 44 := by
    rw [exampleSignal, abs_mul, abs_of_nonneg (by positivity)]
    calc ((9 : ℝ) / 10) ^ k * |Real.sin (k : ℝ)|
        ≤ ((9 : ℝ) / 10) ^ k * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ ((9 : ℝ) / 10) ^ 44 := by linarith
  have hs_bound : |exampleSignal k| < 1 / 100 := by
    have h44 : ((9 : ℝ) / 10) ^ 44 < 1 / 100 := by norm_num
    linarith
  have hs_range := abs_lt.mp hs_bound
  have hneg : -(1 + 70 * exampleSignal k + 500 * (exampleSignal k) ^ 2) < 0 := by
    nlinarith [sq_nonneg (exampleSignal k)]
  exact isUnit_iff_ne_zero.mpr hneg.ne

end ExampleSystem

/-! ### Certified Trigonometric Bounds and All-Time Invertibility of $A_k$ -/

section TrigBounds

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x) (h0 : 0 ≤ f 0) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hf y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [(hf y).deriv]; exact hf' y (interior_subset hy))
  exact h0.trans (hmono (le_refl 0) hx hx)

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_deriv_nonneg (f := fun t ↦ t - Real.sin t) (f' := fun t ↦ 1 - Real.cos t)
    (fun t ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
    (fun t _ ↦ sub_nonneg.mpr (Real.cos_le_one t)) (by norm_num) hx
  linarith

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t ↦ t - Real.sin t)
    (fun t ↦ ((Real.hasDerivAt_cos t).sub
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by norm_num; ring))
    (fun t ht ↦ sub_nonneg.mpr (sin_le_self_of_nonneg ht)) (by norm_num) hx
  linarith

private lemma taylor3_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
    (fun t ↦ ((Real.hasDerivAt_sin t).sub
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
      (by norm_num; ring))
    (fun t ht ↦ sub_nonneg.mpr (one_sub_sq_div_two_le_cos ht)) (by norm_num) hx
  linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg (f := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t ↦ Real.sin t - (t - t ^ 3 / 6))
    (fun t ↦ ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv
      (by norm_num; ring))
    (fun t ht ↦ sub_nonneg.mpr (taylor3_le_sin ht)) (by norm_num) hx
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg (f := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (fun t ↦ ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv
      (by norm_num; ring))
    (fun t ht ↦ sub_nonneg.mpr (cos_le_taylor4 ht)) (by norm_num) hx
  linarith

private lemma taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (fun t ↦ ((Real.hasDerivAt_cos t).sub
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv
      (by norm_num; ring))
    (fun t ht ↦ sub_nonneg.mpr (sin_le_taylor5 ht)) (by norm_num) hx
  linarith

private lemma taylor7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_deriv_nonneg
    (f := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (fun t ↦ ((Real.hasDerivAt_sin t).sub
      ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub
          ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv
      (by norm_num; ring))
    (fun t ht ↦ sub_nonneg.mpr (taylor6_le_cos ht)) (by norm_num) hx
  linarith

private lemma sin_Icc_of_Icc {x a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 157 / 100)
    (hax : a ≤ x) (hxb : x ≤ b) :
    a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040 ≤ Real.sin x ∧
      Real.sin x ≤ b - b ^ 3 / 6 + b ^ 5 / 120 := by
  have hpi : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi2 : b ≤ Real.pi / 2 := by linarith
  have h1 : Real.sin a ≤ Real.sin x :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (hxb.trans hpi2) hax
  have h2 : Real.sin x ≤ Real.sin b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hpi2 hxb
  exact ⟨(taylor7_le_sin ha).trans h1, h2.trans (sin_le_taylor5 (ha.trans (hax.trans hxb)))⟩

private lemma sin_Icc_pos_even {k m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 157 / 100)
    (hlo : a ≤ (k : ℝ) - (2 * m : ℕ) * Real.pi) (hhi : (k : ℝ) - (2 * m : ℕ) * Real.pi ≤ b) :
    a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040 ≤ Real.sin (k : ℝ) ∧
      Real.sin (k : ℝ) ≤ b - b ^ 3 / 6 + b ^ 5 / 120 := by
  have h := sin_Icc_of_Icc ha hb hlo hhi
  have heq : Real.sin ((k : ℝ) - (2 * m : ℕ) * Real.pi) = Real.sin (k : ℝ) := by
    have h1 := Real.sin_sub_int_mul_pi (k : ℝ) (2 * m : ℤ)
    have hev : (-1 : ℝ) ^ (2 * m : ℤ) = 1 := by
      rw [show (2 * m : ℤ) = (2 * m : ℕ) by norm_cast, zpow_natCast, pow_mul]
      norm_num
    simpa [hev] using h1
  rwa [heq] at h

private lemma sin_Icc_pos_odd {k m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 157 / 100)
    (hlo : a ≤ (k : ℝ) - (2 * m + 1 : ℕ) * Real.pi)
    (hhi : (k : ℝ) - (2 * m + 1 : ℕ) * Real.pi ≤ b) :
    -(b - b ^ 3 / 6 + b ^ 5 / 120) ≤ Real.sin (k : ℝ) ∧
      Real.sin (k : ℝ) ≤ -(a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040) := by
  have h := sin_Icc_of_Icc ha hb hlo hhi
  have heq : Real.sin ((k : ℝ) - (2 * m + 1 : ℕ) * Real.pi) = -Real.sin (k : ℝ) := by
    have h1 := Real.sin_sub_int_mul_pi (k : ℝ) (2 * m + 1 : ℤ)
    have hodd : (-1 : ℝ) ^ (2 * m + 1 : ℤ) = -1 := by
      rw [show (2 * m + 1 : ℤ) = (2 * m + 1 : ℕ) by norm_cast, zpow_natCast, pow_succ, pow_mul]
      norm_num
    simpa [hodd] using h1
  rw [heq] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma sin_Icc_neg_even {k m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 157 / 100)
    (hlo : a ≤ (2 * m : ℕ) * Real.pi - (k : ℝ)) (hhi : (2 * m : ℕ) * Real.pi - (k : ℝ) ≤ b) :
    -(b - b ^ 3 / 6 + b ^ 5 / 120) ≤ Real.sin (k : ℝ) ∧
      Real.sin (k : ℝ) ≤ -(a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040) := by
  have h := sin_Icc_of_Icc ha hb hlo hhi
  have heq : Real.sin ((2 * m : ℕ) * Real.pi - (k : ℝ)) = -Real.sin (k : ℝ) := by
    rw [show (2 * m : ℕ) * Real.pi - (k : ℝ) = -((k : ℝ) - (2 * m : ℕ) * Real.pi) by ring,
      Real.sin_neg]
    have h1 := Real.sin_sub_int_mul_pi (k : ℝ) (2 * m : ℤ)
    have hev : (-1 : ℝ) ^ (2 * m : ℤ) = 1 := by
      rw [show (2 * m : ℤ) = (2 * m : ℕ) by norm_cast, zpow_natCast, pow_mul]
      norm_num
    have h2 : Real.sin ((k : ℝ) - (2 * m : ℕ) * Real.pi) = Real.sin (k : ℝ) := by
      simpa [hev] using h1
    rw [h2]
  rw [heq] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma sin_Icc_neg_odd {k m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 157 / 100)
    (hlo : a ≤ (2 * m + 1 : ℕ) * Real.pi - (k : ℝ))
    (hhi : (2 * m + 1 : ℕ) * Real.pi - (k : ℝ) ≤ b) :
    a - a ^ 3 / 6 + a ^ 5 / 120 - a ^ 7 / 5040 ≤ Real.sin (k : ℝ) ∧
      Real.sin (k : ℝ) ≤ b - b ^ 3 / 6 + b ^ 5 / 120 := by
  have h := sin_Icc_of_Icc ha hb hlo hhi
  have heq : Real.sin ((2 * m + 1 : ℕ) * Real.pi - (k : ℝ)) = Real.sin (k : ℝ) := by
    rw [show (2 * m + 1 : ℕ) * Real.pi - (k : ℝ) = -((k : ℝ) - (2 * m + 1 : ℕ) * Real.pi) by ring,
      Real.sin_neg]
    have h1 := Real.sin_sub_int_mul_pi (k : ℝ) (2 * m + 1 : ℤ)
    have hodd : (-1 : ℝ) ^ (2 * m + 1 : ℤ) = -1 := by
      rw [show (2 * m + 1 : ℤ) = (2 * m + 1 : ℕ) by norm_cast, zpow_natCast, pow_succ, pow_mul]
      norm_num
    have h2 : Real.sin ((k : ℝ) - (2 * m + 1 : ℕ) * Real.pi) = -Real.sin (k : ℝ) := by
      simpa [hodd] using h1
    rw [h2, neg_neg]
  rwa [heq] at h

private lemma exampleA_isUnit_of_sin_nonneg {k : ℕ} (h : 0 ≤ Real.sin (k : ℝ)) :
    IsUnit (exampleA k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_exampleA]
  have hs : 0 ≤ exampleSignal k := mul_nonneg (by positivity) h
  have hneg : -(1 + 70 * exampleSignal k + 500 * (exampleSignal k) ^ 2) < 0 := by
    nlinarith [sq_nonneg (exampleSignal k)]
  exact isUnit_iff_ne_zero.mpr hneg.ne

private lemma sin_nonneg_of_even_pi {k m : ℕ}
    (h1 : (2 * m : ℕ) * Real.pi ≤ (k : ℝ)) (h2 : (k : ℝ) ≤ (2 * m + 1 : ℕ) * Real.pi) :
    0 ≤ Real.sin (k : ℝ) := by
  have heq : Real.sin (k : ℝ) = Real.sin ((k : ℝ) - (2 * m : ℕ) * Real.pi) := by
    have h := Real.sin_sub_int_mul_pi (k : ℝ) (2 * m : ℤ)
    have hev : (-1 : ℝ) ^ (2 * m : ℤ) = 1 := by
      rw [show (2 * m : ℤ) = (2 * m : ℕ) by norm_cast, zpow_natCast, pow_mul]; norm_num
    simpa [hev] using h.symm
  rw [heq]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by push_cast at *; linarith)

private lemma exampleA_isUnit_of_signal_lt {k : ℕ} (h : exampleSignal k < -(124 : ℝ) / 1000) :
    IsUnit (exampleA k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_exampleA]
  have hneg : -(1 + 70 * exampleSignal k + 500 * (exampleSignal k) ^ 2) < 0 := by nlinarith
  exact isUnit_iff_ne_zero.mpr hneg.ne

private lemma exampleA_isUnit_of_signal_gt {k : ℕ} (h : -(16 : ℝ) / 1000 < exampleSignal k) :
    IsUnit (exampleA k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_exampleA]
  have hneg : -(1 + 70 * exampleSignal k + 500 * (exampleSignal k) ^ 2) < 0 := by
    nlinarith [sq_nonneg (exampleSignal k + 7 / 100)]
  exact isUnit_iff_ne_zero.mpr hneg.ne

private lemma exampleA_isUnit_of_signal_Ioo {k : ℕ}
    (h1 : -(123 : ℝ) / 1000 < exampleSignal k) (h2 : exampleSignal k < -(17 : ℝ) / 1000) :
    IsUnit (exampleA k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_exampleA]
  have hpos : 0 < -(1 + 70 * exampleSignal k + 500 * (exampleSignal k) ^ 2) := by nlinarith
  exact isUnit_iff_ne_zero.mpr hpos.ne'

private lemma exampleSignal_Icc_of_sin_Icc {k : ℕ} {lo hi slo shi : ℝ}
    (hsin : lo ≤ Real.sin (k : ℝ) ∧ Real.sin (k : ℝ) ≤ hi)
    (hlo : slo ≤ ((9 : ℝ) / 10) ^ k * lo) (hhi : ((9 : ℝ) / 10) ^ k * hi ≤ shi) :
    slo ≤ exampleSignal k ∧ exampleSignal k ≤ shi := by
  rw [exampleSignal]
  have hp : 0 ≤ ((9 : ℝ) / 10) ^ k := by positivity
  exact ⟨hlo.trans (mul_le_mul_of_nonneg_left hsin.1 hp),
    (mul_le_mul_of_nonneg_left hsin.2 hp).trans hhi⟩

private lemma exampleA_isUnit_of_ge_40 {k : ℕ} (hk : 40 ≤ k) : IsUnit (exampleA k) := by
  have hpow : ((9 : ℝ) / 10) ^ k ≤ ((9 : ℝ) / 10) ^ 40 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hk
  have habs_s : |exampleSignal k| ≤ ((9 : ℝ) / 10) ^ 40 := by
    rw [exampleSignal, abs_mul, abs_of_nonneg (by positivity)]
    calc ((9 : ℝ) / 10) ^ k * |Real.sin (k : ℝ)|
        ≤ ((9 : ℝ) / 10) ^ k * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ ((9 : ℝ) / 10) ^ 40 := by linarith
  have h40 : ((9 : ℝ) / 10) ^ 40 < (15 : ℝ) / 1000 := by norm_num
  exact exampleA_isUnit_of_signal_gt (by linarith [(abs_le.mp habs_s).1])

/-- **Standing Assumption 1 for Section 4**: $A_k$ is non-singular for every
$k \in \mathbb{N}_0$. -/
theorem exampleA_isStateMatrixInvertible : IsStateMatrixInvertible exampleA := by
  rw [isStateMatrixInvertible_iff]
  intro k
  by_cases hk40 : 40 ≤ k
  · exact exampleA_isUnit_of_ge_40 hk40
  have hplo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hphi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hk_lt : k < 40 := Nat.lt_of_not_ge hk40
  interval_cases k
  · exact exampleA_isUnit_zero
  · exact exampleA_isUnit_one
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 0) (by norm_num)
      (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 0) (by norm_num)
      (by push_cast; linarith))
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 4)
      (sin_Icc_pos_odd (m := 0) (a := 858 / 1000) (b := 859 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -1) (shi := -4 / 10) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_lt (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 5)
      (sin_Icc_neg_even (m := 1) (a := 1283 / 1000) (b := 1284 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -1) (shi := -5 / 10) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_lt (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 6)
      (sin_Icc_neg_even (m := 1) (a := 283 / 1000) (b := 284 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -1) (shi := -14 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_lt (by linarith [hs.2])
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 1)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 1)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 1)
      (by push_cast; linarith) (by push_cast; linarith))
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 10)
      (sin_Icc_pos_odd (m := 1) (a := 575 / 1000) (b := 576 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -1) (shi := -18 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_lt (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 11)
      (sin_Icc_neg_even (m := 2) (a := 1566 / 1000) (b := 1567 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -1) (shi := -3 / 10) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_lt (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 12)
      (sin_Icc_neg_even (m := 2) (a := 566 / 1000) (b := 567 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -1) (shi := -15 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_lt (by linarith [hs.2])
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 2)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 2)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 2)
      (by push_cast; linarith) (by push_cast; linarith))
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 16)
      (sin_Icc_pos_odd (m := 2) (a := 292 / 1000) (b := 293 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -6 / 100) (shi := -5 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_Ioo (by linarith [hs.1]) (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 17)
      (sin_Icc_pos_odd (m := 2) (a := 1292 / 1000) (b := 1293 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -1) (shi := -15 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_lt (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 18)
      (sin_Icc_neg_even (m := 3) (a := 849 / 1000) (b := 850 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -12 / 100) (shi := -10 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_Ioo (by linarith [hs.1]) (by linarith [hs.2])
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 3)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 3)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 3)
      (by push_cast; linarith) (by push_cast; linarith))
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 22)
      (sin_Icc_pos_odd (m := 3) (a := 8 / 1000) (b := 9 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -1 / 100) (shi := 0) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_gt (by linarith [hs.1])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 23)
      (sin_Icc_pos_odd (m := 3) (a := 1008 / 1000) (b := 1009 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -8 / 100) (shi := -7 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_Ioo (by linarith [hs.1]) (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 24)
      (sin_Icc_neg_even (m := 4) (a := 1132 / 1000) (b := 1133 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -8 / 100) (shi := -7 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_Ioo (by linarith [hs.1]) (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 25)
      (sin_Icc_neg_even (m := 4) (a := 132 / 1000) (b := 133 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -12 / 1000) (shi := 0) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_gt (by linarith [hs.1])
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 4)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 4)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 4)
      (by push_cast; linarith) (by push_cast; linarith))
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 29)
      (sin_Icc_pos_odd (m := 4) (a := 725 / 1000) (b := 726 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -4 / 100) (shi := -2 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_Ioo (by linarith [hs.1]) (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 30)
      (sin_Icc_neg_even (m := 5) (a := 1415 / 1000) (b := 1416 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -5 / 100) (shi := -3 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_Ioo (by linarith [hs.1]) (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 31)
      (sin_Icc_neg_even (m := 5) (a := 415 / 1000) (b := 416 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -156 / 10000) (shi := 0) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_gt (by linarith [hs.1])
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 5)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 5)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 5)
      (by push_cast; linarith) (by push_cast; linarith))
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 35)
      (sin_Icc_pos_odd (m := 5) (a := 442 / 1000) (b := 443 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -12 / 1000) (shi := 0) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_gt (by linarith [hs.1])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 36)
      (sin_Icc_pos_odd (m := 5) (a := 1442 / 1000) (b := 1443 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -3 / 100) (shi := -2 / 100) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_Ioo (by linarith [hs.1]) (by linarith [hs.2])
  · have hs := exampleSignal_Icc_of_sin_Icc (k := 37)
      (sin_Icc_neg_even (m := 6) (a := 699 / 1000) (b := 700 / 1000)
        (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
      (slo := -15 / 1000) (shi := 0) (by norm_num) (by norm_num)
    exact exampleA_isUnit_of_signal_gt (by linarith [hs.1])
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 6)
      (by push_cast; linarith) (by push_cast; linarith))
  · exact exampleA_isUnit_of_sin_nonneg (sin_nonneg_of_even_pi (m := 6)
      (by push_cast; linarith) (by push_cast; linarith))

end TrigBounds

/-! ### Two-Step Controllability, Observability, and Contraction Verification -/

section ExampleVerification

private lemma gammaDetPoly_pos_of_quad {s0 s1 a0 b0 L1 L2 U2 : ℝ}
    (hs0 : a0 ≤ s0 ∧ s0 ≤ b0)
    (hg1 : L1 ≤ 43 + 370 * s1 + 700 * s1 ^ 2)
    (hg2 : L2 ≤ 250 + 2300 * s1 + 5000 * s1 ^ 2 ∧ 250 + 2300 * s1 + 5000 * s1 ^ 2 ≤ U2)
    (h1 : 0 < L1 + a0 * L2) (h2 : 0 < L1 + a0 * U2)
    (h3 : 0 < L1 + b0 * L2) (h4 : 0 < L1 + b0 * U2) :
    0 < 43 + 250 * s0 + 370 * s1 + 700 * s1 ^ 2 + 2300 * s0 * s1 + 5000 * s0 * s1 ^ 2 := by
  set g1 := 43 + 370 * s1 + 700 * s1 ^ 2
  set g2 := 250 + 2300 * s1 + 5000 * s1 ^ 2
  have hrew : 43 + 250 * s0 + 370 * s1 + 700 * s1 ^ 2 + 2300 * s0 * s1 + 5000 * s0 * s1 ^ 2 =
      g1 + s0 * g2 := by dsimp [g1, g2]; ring
  rw [hrew]
  rcases le_total 0 g2 with hg2_nn | hg2_np
  · have hmul : a0 * g2 ≤ s0 * g2 := mul_le_mul_of_nonneg_right hs0.1 hg2_nn
    rcases le_total 0 a0 with ha0_nn | ha0_np
    · have : a0 * L2 ≤ a0 * g2 := mul_le_mul_of_nonneg_left hg2.1 ha0_nn
      linarith
    · have : a0 * U2 ≤ a0 * g2 := mul_le_mul_of_nonpos_left hg2.2 ha0_np
      linarith
  · have hmul : b0 * g2 ≤ s0 * g2 := mul_le_mul_of_nonpos_right hs0.2 hg2_np
    rcases le_total 0 b0 with hb0_nn | hb0_np
    · have : b0 * L2 ≤ b0 * g2 := mul_le_mul_of_nonneg_left hg2.1 hb0_nn
      linarith
    · have : b0 * U2 ≤ b0 * g2 := mul_le_mul_of_nonpos_left hg2.2 hb0_np
      linarith

private lemma gammaDetPoly_neg_of_quad {s0 s1 a0 b0 U1 L2 U2 : ℝ}
    (hs0 : a0 ≤ s0 ∧ s0 ≤ b0)
    (hg1 : 43 + 370 * s1 + 700 * s1 ^ 2 ≤ U1)
    (hg2 : L2 ≤ 250 + 2300 * s1 + 5000 * s1 ^ 2 ∧ 250 + 2300 * s1 + 5000 * s1 ^ 2 ≤ U2)
    (h1 : U1 + a0 * L2 < 0) (h2 : U1 + a0 * U2 < 0)
    (h3 : U1 + b0 * L2 < 0) (h4 : U1 + b0 * U2 < 0) :
    43 + 250 * s0 + 370 * s1 + 700 * s1 ^ 2 + 2300 * s0 * s1 + 5000 * s0 * s1 ^ 2 < 0 := by
  set g1 := 43 + 370 * s1 + 700 * s1 ^ 2
  set g2 := 250 + 2300 * s1 + 5000 * s1 ^ 2
  have hrew : 43 + 250 * s0 + 370 * s1 + 700 * s1 ^ 2 + 2300 * s0 * s1 + 5000 * s0 * s1 ^ 2 =
      g1 + s0 * g2 := by dsimp [g1, g2]; ring
  rw [hrew]
  rcases le_total 0 g2 with hg2_nn | hg2_np
  · have hmul : s0 * g2 ≤ b0 * g2 := mul_le_mul_of_nonneg_right hs0.2 hg2_nn
    rcases le_total 0 b0 with hb0_nn | hb0_np
    · have : b0 * g2 ≤ b0 * U2 := mul_le_mul_of_nonneg_left hg2.2 hb0_nn
      linarith
    · have : b0 * g2 ≤ b0 * L2 := mul_le_mul_of_nonpos_left hg2.1 hb0_np
      linarith
  · have hmul : s0 * g2 ≤ a0 * g2 := mul_le_mul_of_nonpos_right hs0.1 hg2_np
    rcases le_total 0 a0 with ha0_nn | ha0_np
    · have : a0 * g2 ≤ a0 * U2 := mul_le_mul_of_nonneg_left hg2.2 ha0_nn
      linarith
    · have : a0 * g2 ≤ a0 * L2 := mul_le_mul_of_nonpos_left hg2.1 ha0_np
      linarith

private lemma quad_bounds_on_Icc {x a b : ℝ} (hx : a ≤ x ∧ x ≤ b) {c2 c1 c0 L U : ℝ}
    (hc2 : 0 < c2)
    (hL : L ≤ c0 + c1 * a + c2 * a ^ 2 ∧ L ≤ c0 + c1 * b + c2 * b ^ 2 ∧
      (a ≤ -c1 / (2 * c2) ∧ -c1 / (2 * c2) ≤ b → L ≤ c0 - c1 ^ 2 / (4 * c2)))
    (hU : c0 + c1 * a + c2 * a ^ 2 ≤ U ∧ c0 + c1 * b + c2 * b ^ 2 ≤ U) :
    L ≤ c0 + c1 * x + c2 * x ^ 2 ∧ c0 + c1 * x + c2 * x ^ 2 ≤ U := by
  constructor
  · by_cases hv : a ≤ -c1 / (2 * c2) ∧ -c1 / (2 * c2) ≤ b
    · have hsq : 0 ≤ c2 * (x + c1 / (2 * c2)) ^ 2 := by positivity
      have hid : c0 + c1 * x + c2 * x ^ 2 =
          (c0 - c1 ^ 2 / (4 * c2)) + c2 * (x + c1 / (2 * c2)) ^ 2 := by
        field_simp [hc2.ne']; ring
      linarith [hL.2.2 hv]
    · have hside : -c1 / (2 * c2) < a ∨ b < -c1 / (2 * c2) := by
        by_contra h; push Not at h; exact hv h
      rcases hside with hlt | hgt
      · have h1 : 0 ≤ (x - a) * (c1 + c2 * (x + a)) := by
          have : 0 < c1 + 2 * c2 * a := by
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c2)).mp hlt
            linarith
          have hpos : 0 ≤ c1 + c2 * (x + a) := by nlinarith [hx.1, hc2]
          exact mul_nonneg (by linarith [hx.1]) hpos
        have hid : (c0 + c1 * x + c2 * x ^ 2) - (c0 + c1 * a + c2 * a ^ 2) =
            (x - a) * (c1 + c2 * (x + a)) := by ring
        linarith [hL.1]
      · have h1 : 0 ≤ (b - x) * (-(c1 + c2 * (x + b))) := by
          have : c1 + 2 * c2 * b < 0 := by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * c2)).mp hgt
            linarith
          have hpos : 0 ≤ -(c1 + c2 * (x + b)) := by nlinarith [hx.2, hc2]
          exact mul_nonneg (by linarith [hx.2]) hpos
        have hid : (c0 + c1 * x + c2 * x ^ 2) - (c0 + c1 * b + c2 * b ^ 2) =
            (b - x) * (-(c1 + c2 * (x + b))) := by ring
        linarith [hL.2.1]
  · have hconv : 0 ≤ c2 * ((b - x) * (x - a)) := by
      have : 0 ≤ (b - x) * (x - a) := mul_nonneg (by linarith [hx.2]) (by linarith [hx.1])
      exact mul_nonneg hc2.le this
    by_cases hab : a = b
    · subst hab; have hxe : x = a := le_antisymm hx.2 hx.1; subst hxe; exact hU.1
    · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hx.1.trans hx.2) hab)
      have hlin : (b - a) * (c0 + c1 * x + c2 * x ^ 2) ≤
          (b - x) * (c0 + c1 * a + c2 * a ^ 2) + (x - a) * (c0 + c1 * b + c2 * b ^ 2) := by
        have hid : ((b - x) * (c0 + c1 * a + c2 * a ^ 2) +
            (x - a) * (c0 + c1 * b + c2 * b ^ 2)) -
            (b - a) * (c0 + c1 * x + c2 * x ^ 2) =
            c2 * (b - a) * ((b - x) * (x - a)) := by ring
        have : 0 ≤ c2 * (b - a) * ((b - x) * (x - a)) := by nlinarith
        linarith
      have hupp : (b - x) * (c0 + c1 * a + c2 * a ^ 2) +
          (x - a) * (c0 + c1 * b + c2 * b ^ 2) ≤ (b - a) * U := by
        nlinarith [hU.1, hU.2, hx.1, hx.2]
      nlinarith

/-- Surjectivity (full row rank) of the $2$-step controllability matrix $\Gamma_t$
for every $t \in \mathbb{N}_0$ (Section 4). -/
theorem example_liftedGamma_surjective (t : ℕ) :
    Function.Surjective (liftedGamma exampleA exampleB 2 t).mulVec := by
  let e : Fin 2 ≃ Fin 2 × Fin 1 :=
    { toFun := fun i ↦ (i, 0)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, j⟩ ↦ by fin_cases j; rfl }
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := (liftedGamma exampleA exampleB 2 t).submatrix id e
  let s0 := exampleSignal (2 * t)
  let s1 := exampleSignal (2 * t + 1)
  have hM2_det : M2.det =
      43 + 250 * s0 + 370 * s1 + 700 * s1 ^ 2 + 2300 * s0 * s1 + 5000 * s0 * s1 ^ 2 := by
    rw [Matrix.det_fin_two]
    have h00 : M2 0 0 = (5 + 10 * s1) * (2 + 10 * s0) + (3 + 20 * s1) * (3 + 20 * s0) := by
      simp [M2, e, liftedGamma_apply, Matrix.ltvStateTransition_succ_self,
        Matrix.mul_apply, Fin.sum_univ_two, exampleA, exampleB, s0, s1,
        show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    have h01 : M2 0 1 = 2 + 10 * s1 := by
      simp [M2, e, liftedGamma_apply, exampleB, s1,
        show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    have h10 : M2 1 0 = (2 + 30 * s1) * (2 + 10 * s0) + (1 + 10 * s1) * (3 + 20 * s0) := by
      simp [M2, e, liftedGamma_apply, Matrix.ltvStateTransition_succ_self,
        Matrix.mul_apply, Fin.sum_univ_two, exampleA, exampleB, s0, s1,
        show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    have h11 : M2 1 1 = 3 + 20 * s1 := by
      simp [M2, e, liftedGamma_apply, exampleB, s1,
        show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    rw [h00, h01, h10, h11]
    ring
  have hdet_ne : M2.det ≠ 0 := by
    rw [hM2_det]
    by_cases ht14 : 14 ≤ t
    · have hbound : ∀ k, 28 ≤ k → |exampleSignal k| ≤ (53 : ℝ) / 1000 := fun k hk ↦ by
        have hpow : ((9 : ℝ) / 10) ^ k ≤ ((9 : ℝ) / 10) ^ 28 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hk
        have h28 : ((9 : ℝ) / 10) ^ 28 ≤ (53 : ℝ) / 1000 := by norm_num
        rw [exampleSignal, abs_mul, abs_of_nonneg (by positivity)]
        calc ((9 : ℝ) / 10) ^ k * |Real.sin (k : ℝ)|
            ≤ ((9 : ℝ) / 10) ^ k * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
          _ ≤ (53 : ℝ) / 1000 := by linarith
      have hs0 := abs_le.mp (hbound (2 * t) (by omega))
      have hs1 := abs_le.mp (hbound (2 * t + 1) (by omega))
      have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 25) (U := 100)
        (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
        ⟨by norm_num, by norm_num⟩
      have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 100) (U := 390)
        (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
        ⟨by norm_num, by norm_num⟩
      exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).ne'
    · have hplo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
      have hphi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
      have ht_lt : t < 14 := Nat.lt_of_not_ge ht14
      dsimp [s0, s1]
      interval_cases t
      · have hs0 : exampleSignal 0 = 0 := by simp [exampleSignal]
        have hs1 : 0 < exampleSignal 1 := by
          simp only [exampleSignal, Nat.cast_one, pow_one]
          have hsin : 0 < Real.sin 1 :=
            Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
          positivity
        rw [hs0]; nlinarith [sq_nonneg (exampleSignal 1)]
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 2)
          (sin_Icc_neg_odd (m := 0) (a := 1141 / 1000) (b := 1142 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 73 / 100) (shi := 74 / 100) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 3)
          (sin_Icc_neg_odd (m := 0) (a := 141 / 1000) (b := 142 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 10 / 100) (shi := 11 / 100) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 80) (U := 200)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 500)
          (U := 600) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 4)
          (sin_Icc_pos_odd (m := 0) (a := 858 / 1000) (b := 859 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -50 / 100) (shi := -49 / 100) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 5)
          (sin_Icc_neg_even (m := 1) (a := 1283 / 1000) (b := 1284 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -57 / 100) (shi := -56 / 100) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 0) (U := 60)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 500)
          (U := 600) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_neg_of_quad hs0 hq1.2 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 6)
          (sin_Icc_neg_even (m := 1) (a := 283 / 1000) (b := 284 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -15 / 100) (shi := -14 / 100) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 7)
          (sin_Icc_pos_even (m := 1) (a := 716 / 1000) (b := 717 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 313 / 1000) (shi := 315 / 1000) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 227) (U := 240)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 1400)
          (U := 1480) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 8)
          (sin_Icc_neg_odd (m := 1) (a := 1424 / 1000) (b := 1425 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 42 / 100) (shi := 43 / 100) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 9)
          (sin_Icc_neg_odd (m := 1) (a := 424 / 1000) (b := 425 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 15 / 100) (shi := 17 / 100) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 110) (U := 200)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 700)
          (U := 900) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 10)
          (sin_Icc_pos_odd (m := 1) (a := 575 / 1000) (b := 576 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -191 / 1000) (shi := -189 / 1000) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 11)
          (sin_Icc_neg_even (m := 2) (a := 1566 / 1000) (b := 1567 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -316 / 1000) (shi := -313 / 1000) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := -10) (U := -3)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 15) (U := 25)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_neg_of_quad hs0 hq1.2 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 12)
          (sin_Icc_neg_even (m := 2) (a := 566 / 1000) (b := 567 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -152 / 1000) (shi := -151 / 1000) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 13)
          (sin_Icc_pos_even (m := 2) (a := 433 / 1000) (b := 434 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 106 / 1000) (shi := 108 / 1000) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 90) (U := 100)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 540)
          (U := 560) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 14)
          (sin_Icc_pos_even (m := 2) (a := 1433 / 1000) (b := 1434 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 22 / 100) (shi := 23 / 100) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 15)
          (sin_Icc_neg_odd (m := 2) (a := 707 / 1000) (b := 708 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 13 / 100) (shi := 14 / 100) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 100) (U := 120)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 600)
          (U := 700) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 16)
          (sin_Icc_pos_odd (m := 2) (a := 292 / 1000) (b := 293 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -54 / 1000) (shi := -53 / 1000) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 17)
          (sin_Icc_pos_odd (m := 2) (a := 1292 / 1000) (b := 1293 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -161 / 1000) (shi := -160 / 1000) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43)
          (L := 15 / 10) (U := 5) (by norm_num)
          ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩ ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250)
          (L := 8) (U := 12) (by norm_num)
          ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩ ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 18)
          (sin_Icc_neg_even (m := 3) (a := 849 / 1000) (b := 850 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -113 / 1000) (shi := -112 / 1000) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 19)
          (sin_Icc_pos_even (m := 3) (a := 150 / 1000) (b := 151 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 20 / 1000) (shi := 21 / 1000) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 50) (U := 60)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 290)
          (U := 310) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 20)
          (sin_Icc_pos_even (m := 3) (a := 1150 / 1000) (b := 1151 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 11 / 100) (shi := 12 / 100) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 21)
          (sin_Icc_neg_odd (m := 3) (a := 991 / 1000) (b := 992 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 9 / 100) (shi := 10 / 100) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 80) (U := 100)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 490)
          (U := 540) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 22)
          (sin_Icc_pos_odd (m := 3) (a := 8 / 1000) (b := 9 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -1 / 1000) (shi := 0) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 23)
          (sin_Icc_pos_odd (m := 3) (a := 1008 / 1000) (b := 1009 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -76 / 1000) (shi := -74 / 1000) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 18) (U := 22)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 100)
          (U := 120) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 24)
          (sin_Icc_neg_even (m := 4) (a := 1132 / 1000) (b := 1133 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -73 / 1000) (shi := -72 / 1000) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 25)
          (sin_Icc_neg_even (m := 4) (a := 132 / 1000) (b := 133 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := -10 / 1000) (shi := -9 / 1000) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 39) (U := 42)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 220)
          (U := 240) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
      · have hs0 := exampleSignal_Icc_of_sin_Icc (k := 26)
          (sin_Icc_pos_even (m := 4) (a := 867 / 1000) (b := 868 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 49 / 1000) (shi := 50 / 1000) (by norm_num) (by norm_num)
        have hs1 := exampleSignal_Icc_of_sin_Icc (k := 27)
          (sin_Icc_neg_odd (m := 4) (a := 1274 / 1000) (b := 1275 / 1000)
            (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith))
          (slo := 55 / 1000) (shi := 56 / 1000) (by norm_num) (by norm_num)
        have hq1 := quad_bounds_on_Icc hs1 (c2 := 700) (c1 := 370) (c0 := 43) (L := 60) (U := 70)
          (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        have hq2 := quad_bounds_on_Icc hs1 (c2 := 5000) (c1 := 2300) (c0 := 250) (L := 380)
          (U := 410) (by norm_num) ⟨by norm_num, by norm_num, fun h ↦ by norm_num at h⟩
          ⟨by norm_num, by norm_num⟩
        exact (gammaDetPoly_pos_of_quad hs0 hq1.1 hq2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)).ne'
  have hM2_unit : IsUnit M2 :=
    (Matrix.isUnit_iff_isUnit_det M2).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  have hinj : Function.Injective M2.mulVecLin := fun x y h ↦
    Matrix.mulVec_injective_of_isUnit hM2_unit h
  intro y
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.mp hinj y
  refine ⟨fun p ↦ z (e.symm p), ?_⟩
  ext i
  have hzi := congrFun hz i
  rw [← hzi]
  simp only [M2, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  exact (Fintype.sum_equiv e (fun j ↦ liftedGamma exampleA exampleB 2 t i (e j) * z j)
    (fun p ↦ liftedGamma exampleA exampleB 2 t i p * z (e.symm p))
    fun j ↦ by simp).symm

/-- Surjectivity (full row rank) of the $2$-step controllability matrix $\Gamma_0$ at $t = 0$. -/
theorem example_liftedGamma_zero_surjective :
    Function.Surjective (liftedGamma exampleA exampleB 2 0).mulVec :=
  example_liftedGamma_surjective 0

/-- Injectivity (full column rank) of the $2$-step observability matrix $\Xi_t$
for every $t \in \mathbb{N}_0$ (Section 4). -/
theorem example_liftedXi_injective (t : ℕ) :
    Function.Injective (liftedXi exampleA exampleQ 2 t).mulVec := by
  change Function.Injective (liftedXi exampleA exampleQ 2 t).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  have hC0_pd : (CFC.sqrt (exampleQ (2 * t))).PosDef := by
    rw [CFC.sqrt_eq_rpow]; exact (exampleQ_posDef (2 * t)).rpow_posDef _
  have hC0_v : (CFC.sqrt (exampleQ (2 * t))).mulVec v = 0 := by
    ext r
    have hr := congrFun hv (0, r)
    simp only [Matrix.mulVec, dotProduct, liftedXi_apply, Fin.val_zero, add_zero,
      Matrix.ltvStateTransition_self, Pi.zero_apply] at hr ⊢
    rw [Matrix.mul_one] at hr
    exact hr
  exact Matrix.mulVec_injective_of_isUnit hC0_pd.isUnit
    (hC0_v.trans (Matrix.mulVec_zero _).symm)

/-- Injectivity (full column rank) of the $2$-step observability matrix $\Xi_0$ at $t = 0$. -/
theorem example_liftedXi_zero_injective :
    Function.Injective (liftedXi exampleA exampleQ 2 0).mulVec :=
  example_liftedXi_injective 0

/-- **Assumption 2 for Section 4**: the example system is uniformly $2$-step controllable and
observable for all $t \in \mathbb{N}_0$. -/
theorem example_isUniformlyControllableObservable :
    IsUniformlyControllableObservable exampleA exampleB exampleQ 2 :=
  isUniformlyControllableObservable_iff.mpr fun t ↦
    ⟨example_liftedGamma_surjective t, example_liftedXi_injective t⟩

/-- **Strict contraction of the $2$-step lifted Riccati operator on the Section 4 example**
(direct instantiation of Theorem 1 for every $t \in \mathbb{N}_0$):
$\delta(\tilde{\mathcal{R}}_t(X), \tilde{\mathcal{R}}_t(Y)) \le \tilde{\rho}_t \cdot \delta(X, Y)$
with $\tilde{\rho}_t < 1$ for all $X, Y \in \mathbb{S}_{++}^2$ and all $t \in \mathbb{N}_0$. -/
theorem example_lifted_strict_contraction (t : ℕ) {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    riemannianDist (liftedRiccatiOp exampleA exampleB exampleQ exampleR 2 t X)
        (liftedRiccatiOp exampleA exampleB exampleQ exampleR 2 t Y) ≤
      liftedRiccatiRate exampleA exampleB exampleQ exampleR 2 t * riemannianDist X Y ∧
        liftedRiccatiRate exampleA exampleB exampleQ exampleR 2 t < 1 :=
  liftedRiccatiOp_strict_contraction exampleA exampleB exampleQ exampleR
    exampleA_isStateMatrixInvertible exampleR_posDef
    example_isUniformlyControllableObservable t hX hY

/-- **Strict contraction of the $2$-step composed Riccati operator on the Section 4 example**
(direct instantiation of Theorem 1 and Proposition 3 for every $t \in \mathbb{N}_0$). -/
theorem example_riccatiCompose_strict_contraction (t : ℕ) {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    riemannianDist (riccatiCompose exampleA exampleB exampleQ exampleR (2 * t) 2 X)
        (riccatiCompose exampleA exampleB exampleQ exampleR (2 * t) 2 Y) ≤
      liftedRiccatiRate exampleA exampleB exampleQ exampleR 2 t * riemannianDist X Y ∧
        liftedRiccatiRate exampleA exampleB exampleQ exampleR 2 t < 1 :=
  riccatiCompose_strict_contraction exampleA exampleB exampleQ exampleR
    exampleA_isStateMatrixInvertible (fun k ↦ (exampleQ_posDef k).posSemidef) exampleR_posDef
    example_isUniformlyControllableObservable t hX hY

private lemma ltvRiccatiValue_posDef {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hA : ∀ k, IsUnit (A k)) (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    {Qf : Matrix n n ℝ} (hQf : Qf.PosDef) (H k : ℕ) :
    (Matrix.ltvRiccatiValue A B Q R Qf H k).PosDef := by
  have hrem : ∀ d a : ℕ, H ≤ a + d → (Matrix.ltvRiccatiValue A B Q R Qf H a).PosDef := by
    intro d
    induction d with
    | zero =>
      intro a ha
      rw [add_zero] at ha
      rw [Matrix.ltvRiccatiValue_self A B Q R Qf ha]
      exact hQf
    | succ d ih =>
      intro a ha
      by_cases haH : H ≤ a
      · rw [Matrix.ltvRiccatiValue_self A B Q R Qf haH]
        exact hQf
      · have hlt : a < H := Nat.lt_of_not_ge haH
        rw [Matrix.ltvRiccatiValue_lt A B Q R Qf hlt, ← riccatiOp_def]
        exact riccatiOp_posDef A B Q R a (hA a) (hQ a) (hR a)
          (ih (a + 1) (by omega))
  exact hrem (H - k) k (by omega)

private lemma riccatiCompose_ltvRiccatiValue_eq {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (Qf : Matrix n n ℝ) (H d a : ℕ) (had : a + d ≤ H) :
    riccatiCompose A B Q R a d (Matrix.ltvRiccatiValue A B Q R Qf H (a + d)) =
      Matrix.ltvRiccatiValue A B Q R Qf H a := by
  induction d generalizing a with
  | zero =>
    rw [riccatiCompose_zero, add_zero]
  | succ d ih =>
    have ha_lt : a < H := by omega
    have had1 : (a + 1) + d ≤ H := by omega
    rw [riccatiCompose_succ, show a + (d + 1) = (a + 1) + d by ring, ih (a + 1) had1]
    rw [Matrix.ltvRiccatiValue_lt A B Q R Qf ha_lt, riccatiOp_def]

/-- **Trajectory strict contraction on the $T = 20$ horizon (Section 4)**:
initializing the backward Riccati recursions $X_k = \mathcal{R}_k(X_{k+1})$ and
$Y_k = \mathcal{R}_k(Y_{k+1})$ at $X_{20} = 10^{-2} I_2$ and $Y_{20} = 10^2 I_2$, every $2$-step
decimated stage $t < 10$ preserves positive definiteness and satisfies
$\delta(X_{2t}, Y_{2t}) \le \tilde{\rho}_t \cdot \delta(X_{2(t+1)}, Y_{2(t+1)})$ with
$\tilde{\rho}_t < 1$. -/
theorem example_trajectory_contraction (t : ℕ) (ht : t < 10) :
    let X20 : Matrix (Fin 2) (Fin 2) ℝ := ((1 : ℝ) / 100) • 1
    let Y20 : Matrix (Fin 2) (Fin 2) ℝ := (100 : ℝ) • 1
    let X := Matrix.ltvRiccatiValue exampleA exampleB exampleQ exampleR X20 20
    let Y := Matrix.ltvRiccatiValue exampleA exampleB exampleQ exampleR Y20 20
    (X (2 * t)).PosDef ∧ (Y (2 * t)).PosDef ∧
      riemannianDist (X (2 * t)) (Y (2 * t)) ≤
        liftedRiccatiRate exampleA exampleB exampleQ exampleR 2 t *
          riemannianDist (X (2 * (t + 1))) (Y (2 * (t + 1))) ∧
      liftedRiccatiRate exampleA exampleB exampleQ exampleR 2 t < 1 := by
  intro X20 Y20 X Y
  have hQ_psd : ∀ k, (exampleQ k).PosSemidef := fun k ↦ (exampleQ_posDef k).posSemidef
  have hA_unit : ∀ k, IsUnit (exampleA k) :=
    isStateMatrixInvertible_iff.mp exampleA_isStateMatrixInvertible
  have hX20 : X20.PosDef := by
    simpa [X20] using
      (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul
        (by norm_num : (0 : ℝ) < (1 : ℝ) / 100)
  have hY20 : Y20.PosDef := by
    simpa [Y20] using
      (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul
        (by norm_num : (0 : ℝ) < (100 : ℝ))
  have hX_pd : ∀ k, (X k).PosDef := fun k ↦
    ltvRiccatiValue_posDef exampleA exampleB exampleQ exampleR
      hA_unit hQ_psd exampleR_posDef hX20 20 k
  have hY_pd : ∀ k, (Y k).PosDef := fun k ↦
    ltvRiccatiValue_posDef exampleA exampleB exampleQ exampleR
      hA_unit hQ_psd exampleR_posDef hY20 20 k
  have had : 2 * t + 2 ≤ 20 := by omega
  have hX_eq : X (2 * t) =
      riccatiCompose exampleA exampleB exampleQ exampleR (2 * t) 2 (X (2 * (t + 1))) := by
    rw [show 2 * (t + 1) = 2 * t + 2 by ring]
    exact (riccatiCompose_ltvRiccatiValue_eq exampleA exampleB exampleQ exampleR
      X20 20 2 (2 * t) had).symm
  have hY_eq : Y (2 * t) =
      riccatiCompose exampleA exampleB exampleQ exampleR (2 * t) 2 (Y (2 * (t + 1))) := by
    rw [show 2 * (t + 1) = 2 * t + 2 by ring]
    exact (riccatiCompose_ltvRiccatiValue_eq exampleA exampleB exampleQ exampleR
      Y20 20 2 (2 * t) had).symm
  obtain ⟨hdist, hrate⟩ := example_riccatiCompose_strict_contraction t
    (hX_pd (2 * (t + 1))) (hY_pd (2 * (t + 1)))
  rw [← hX_eq, ← hY_eq] at hdist
  exact ⟨hX_pd (2 * t), hY_pd (2 * t), hdist, hrate⟩

private lemma inv_fin_one_apply (M : Matrix (Fin 1) (Fin 1) ℝ) (hM : M 0 0 ≠ 0) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  have hdet : IsUnit M.det := by
    rw [Matrix.det_fin_one]
    exact isUnit_iff_ne_zero.mpr hM
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private lemma trace_riccati19_smul_one {c : ℝ} (hc : 0 < c) :
    let s := exampleSignal 19
    let Q19 := exampleQ 19
    let R19 := riccatiOp exampleA exampleB exampleQ exampleR 19 (c • 1)
    (R19 - Q19) 0 0 + (R19 - Q19) 1 1 =
      c * ((5 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2 + (2 + 30 * s) ^ 2 + (1 + 10 * s) ^ 2) -
        (c ^ 2 / ((5 + 4 * s) + c * ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2))) *
          (((5 + 10 * s) * (2 + 10 * s) + (2 + 30 * s) * (3 + 20 * s)) ^ 2 +
            ((3 + 20 * s) * (2 + 10 * s) + (1 + 10 * s) * (3 + 20 * s)) ^ 2) := by
  intro s Q19 R19
  let H := Matrix.lqrControlHessian (exampleB 19) (exampleR 19) (c • 1)
  have hs_lo : -(1 : ℝ) ≤ s := (abs_le.mp (abs_exampleSignal_le_one 19)).1
  have hH00 : H 0 0 = (5 + 4 * s) + c * ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2) := by
    simp only [H, Matrix.lqrControlHessian_def, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      smul_eq_mul, exampleR, exampleB, Matrix.of_apply, s]
    norm_num
    ring
  have hH00_pos : 0 < H 0 0 := by
    rw [hH00]
    have h1 : 0 < 5 + 4 * s := by linarith
    have h2 : 0 ≤ (2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2 := by positivity
    nlinarith
  have hHinv00 : H⁻¹ 0 0 = ((5 + 4 * s) + c * ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2))⁻¹ := by
    rw [inv_fin_one_apply H hH00_pos.ne', hH00]
  have hdiff_eq : R19 - Q19 =
      (exampleA 19)ᵀ *
        ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
          (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * exampleB 19 * H⁻¹ * (exampleB 19)ᵀ *
            (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
        exampleA 19 := by
    simp only [R19, Q19, riccatiOp_def, Matrix.riccatiStep_def, H, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hdiff_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one]
  simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Function.swap,
    Fin.sum_univ_two, hH00, exampleA, exampleB, s, smul_eq_mul]
  ring

private lemma perp_quad_bound {s : ℝ} (hs1 : -(14 : ℝ) / 100 < s) (hs2 : s < 14 / 100) :
    205 * ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2) <
      100 * ((11 + 50 * s - 100 * s ^ 2) ^ 2 + (7 + 90 * s + 300 * s ^ 2) ^ 2) := by
  have hv_nn : 0 ≤ (7 + 90 * s + 300 * s ^ 2) ^ 2 := sq_nonneg _
  rcases le_total 0 s with hs_nn | hs_np
  · have hb0 : 0 ≤ 2 + 10 * s ∧ 2 + 10 * s ≤ 34 / 10 := ⟨by linarith, by linarith⟩
    have hb1 : 0 ≤ 3 + 20 * s ∧ 3 + 20 * s ≤ 58 / 10 := ⟨by linarith, by linarith⟩
    have hb0_sq : (2 + 10 * s) ^ 2 ≤ (34 / 10) ^ 2 := by nlinarith
    have hb1_sq : (3 + 20 * s) ^ 2 ≤ (58 / 10) ^ 2 := by nlinarith
    have hs_sq : s ^ 2 ≤ (14 / 100) ^ 2 := by nlinarith
    have hu : (9 : ℝ) ≤ 11 + 50 * s - 100 * s ^ 2 := by linarith
    have hu_sq : (9 : ℝ) ^ 2 ≤ (11 + 50 * s - 100 * s ^ 2) ^ 2 := by nlinarith
    nlinarith
  · by_cases hs10 : s ≤ -(10 : ℝ) / 100
    · have hb0 : 0 ≤ 2 + 10 * s ∧ 2 + 10 * s ≤ 1 := ⟨by linarith, by linarith⟩
      have hb1 : 0 ≤ 3 + 20 * s ∧ 3 + 20 * s ≤ 1 := ⟨by linarith, by linarith⟩
      have hb0_sq : (2 + 10 * s) ^ 2 ≤ 1 := by nlinarith
      have hb1_sq : (3 + 20 * s) ^ 2 ≤ 1 := by nlinarith
      have hs_sq : s ^ 2 ≤ (14 / 100) ^ 2 := by nlinarith
      have hu : (204 : ℝ) / 100 ≤ 11 + 50 * s - 100 * s ^ 2 := by linarith
      have hu_sq : ((204 : ℝ) / 100) ^ 2 ≤ (11 + 50 * s - 100 * s ^ 2) ^ 2 := by nlinarith
      nlinarith
    · push Not at hs10
      by_cases hs5 : s ≤ -(5 : ℝ) / 100
      · have hb0 : 0 ≤ 2 + 10 * s ∧ 2 + 10 * s ≤ 3 / 2 := ⟨by linarith, by linarith⟩
        have hb1 : 0 ≤ 3 + 20 * s ∧ 3 + 20 * s ≤ 2 := ⟨by linarith, by linarith⟩
        have hb0_sq : (2 + 10 * s) ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith
        have hb1_sq : (3 + 20 * s) ^ 2 ≤ 2 ^ 2 := by nlinarith
        have hs_sq : s ^ 2 ≤ (10 / 100) ^ 2 := by nlinarith
        have hu : (5 : ℝ) ≤ 11 + 50 * s - 100 * s ^ 2 := by linarith
        have hu_sq : (5 : ℝ) ^ 2 ≤ (11 + 50 * s - 100 * s ^ 2) ^ 2 := by nlinarith
        nlinarith
      · push Not at hs5
        have hb0 : 0 ≤ 2 + 10 * s ∧ 2 + 10 * s ≤ 2 := ⟨by linarith, by linarith⟩
        have hb1 : 0 ≤ 3 + 20 * s ∧ 3 + 20 * s ≤ 3 := ⟨by linarith, by linarith⟩
        have hb0_sq : (2 + 10 * s) ^ 2 ≤ 2 ^ 2 := by nlinarith
        have hb1_sq : (3 + 20 * s) ^ 2 ≤ 3 ^ 2 := by nlinarith
        have hs_sq : s ^ 2 ≤ (5 / 100) ^ 2 := by nlinarith
        have hu : (8 : ℝ) ≤ 11 + 50 * s - 100 * s ^ 2 := by linarith
        have hu_sq : (8 : ℝ) ^ 2 ≤ (11 + 50 * s - 100 * s ^ 2) ^ 2 := by nlinarith
        nlinarith

/-- **Non-contraction in induced Euclidean $2$-norm at $k = 19$ (Section 4)**:
with $X_{20} = 10^{-2} I_2$ and $Y_{20} = 10^2 I_2$, we have
$\|\mathcal{R}_{19}(X_{20}) - \mathcal{R}_{19}(Y_{20})\|_2 > \|X_{20} - Y_{20}\|_2$. -/
theorem example_l2_opNorm_noncontraction :
    let X20 : Matrix (Fin 2) (Fin 2) ℝ := ((1 : ℝ) / 100) • 1
    let Y20 : Matrix (Fin 2) (Fin 2) ℝ := (100 : ℝ) • 1
    let X19 := riccatiOp exampleA exampleB exampleQ exampleR 19 X20
    let Y19 := riccatiOp exampleA exampleB exampleQ exampleR 19 Y20
    ‖X20 - Y20‖ < ‖X19 - Y19‖ := by
  intro X20 Y20 X19 Y19
  have hnorm20 : ‖X20 - Y20‖ ≤ 100 := by
    have hdiff : X20 - Y20 = -((9999 : ℝ) / 100) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      dsimp [X20, Y20]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
    rw [hdiff, norm_smul, Real.norm_of_nonpos (by norm_num), norm_one, mul_one]
    norm_num
  -- Bound `|s_19| < 14 / 100`
  have hs19_abs : |exampleSignal 19| < 14 / 100 := by
    rw [exampleSignal, abs_mul, abs_of_nonneg (by positivity)]
    have h19 : ((9 : ℝ) / 10) ^ 19 < 14 / 100 := by norm_num
    calc ((9 : ℝ) / 10) ^ 19 * |Real.sin (19 : ℝ)|
        ≤ ((9 : ℝ) / 10) ^ 19 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ < 14 / 100 := by linarith
  have hs19_b := abs_lt.mp hs19_abs
  let Q19 := exampleQ 19
  let s := exampleSignal 19
  have hR19_pos : 0 < 5 + 4 * s := by dsimp [s]; linarith [hs19_b.1]
  have hB_sq : 0 < (2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2 := by
    have : 0 < 3 + 20 * s := by dsimp [s]; linarith [hs19_b.1]
    positivity
  have hdenY : 0 < (5 + 4 * s) + 100 * ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2) := by linarith
  have hdenX : 0 < (5 + 4 * s) + ((1 : ℝ) / 100) * ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2) := by
    linarith
  have htrace_diff : 200 < (Y19 - X19) 0 0 + (Y19 - X19) 1 1 := by
    have hY_formula := trace_riccati19_smul_one (by norm_num : (0 : ℝ) < 100)
    have hX_formula := trace_riccati19_smul_one (by norm_num : (0 : ℝ) < 1 / 100)
    dsimp only at hY_formula hX_formula
    have hY_ge : 205 < (Y19 - Q19) 0 0 + (Y19 - Q19) 1 1 := by
      change 205 < (riccatiOp exampleA exampleB exampleQ exampleR 19 ((100 : ℝ) • 1) - Q19) 0 0 +
        (riccatiOp exampleA exampleB exampleQ exampleR 19 ((100 : ℝ) • 1) - Q19) 1 1
      rw [hY_formula]
      have hfrac_le :
          (100 : ℝ) ^ 2 / ((5 + 4 * s) + 100 * ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2)) ≤
            100 / ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2) := by
        rw [div_le_div_iff₀ hdenY hB_sq]
        nlinarith
      have hnum_nn : 0 ≤ ((5 + 10 * s) * (2 + 10 * s) + (2 + 30 * s) * (3 + 20 * s)) ^ 2 +
          ((3 + 20 * s) * (2 + 10 * s) + (1 + 10 * s) * (3 + 20 * s)) ^ 2 := by positivity
      have hlag :
          ((5 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2 + (2 + 30 * s) ^ 2 + (1 + 10 * s) ^ 2) *
              ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2) -
            (((5 + 10 * s) * (2 + 10 * s) + (2 + 30 * s) * (3 + 20 * s)) ^ 2 +
              ((3 + 20 * s) * (2 + 10 * s) + (1 + 10 * s) * (3 + 20 * s)) ^ 2) =
          (11 + 50 * s - 100 * s ^ 2) ^ 2 + (7 + 90 * s + 300 * s ^ 2) ^ 2 := by ring
      have hperp_ge := perp_quad_bound (s := s)
        (by dsimp [s]; linarith [hs19_b.1]) (by dsimp [s]; linarith [hs19_b.2])
      have hsub_ge :
          100 * (((11 + 50 * s - 100 * s ^ 2) ^ 2 + (7 + 90 * s + 300 * s ^ 2) ^ 2) /
            ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2)) ≤
          100 * ((5 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2 + (2 + 30 * s) ^ 2 + (1 + 10 * s) ^ 2) -
            (100 / ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2)) *
              (((5 + 10 * s) * (2 + 10 * s) + (2 + 30 * s) * (3 + 20 * s)) ^ 2 +
                ((3 + 20 * s) * (2 + 10 * s) + (1 + 10 * s) * (3 + 20 * s)) ^ 2) := by
        rw [mul_div_assoc', div_le_iff₀ hB_sq]
        have h1 : (100 / ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2)) *
              (((5 + 10 * s) * (2 + 10 * s) + (2 + 30 * s) * (3 + 20 * s)) ^ 2 +
                ((3 + 20 * s) * (2 + 10 * s) + (1 + 10 * s) * (3 + 20 * s)) ^ 2) *
              ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2) =
            100 * (((5 + 10 * s) * (2 + 10 * s) + (2 + 30 * s) * (3 + 20 * s)) ^ 2 +
              ((3 + 20 * s) * (2 + 10 * s) + (1 + 10 * s) * (3 + 20 * s)) ^ 2) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hB_sq.ne']
        nlinarith
      have hdiv_gt : 205 < 100 * (((11 + 50 * s - 100 * s ^ 2) ^ 2 +
          (7 + 90 * s + 300 * s ^ 2) ^ 2) / ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2)) := by
        rw [mul_div_assoc', lt_div_iff₀ hB_sq]; exact hperp_ge
      nlinarith
    have hX_le : (X19 - Q19) 0 0 + (X19 - Q19) 1 1 ≤ 2 := by
      change (riccatiOp exampleA exampleB exampleQ exampleR 19 (((1 : ℝ) / 100) • 1) - Q19) 0 0 +
        (riccatiOp exampleA exampleB exampleQ exampleR 19 (((1 : ℝ) / 100) • 1) - Q19) 1 1 ≤ 2
      rw [hX_formula]
      have hterm2_nn : 0 ≤
          (((1 : ℝ) / 100) ^ 2 /
              ((5 + 4 * s) + ((1 : ℝ) / 100) * ((2 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2))) *
            (((5 + 10 * s) * (2 + 10 * s) + (2 + 30 * s) * (3 + 20 * s)) ^ 2 +
              ((3 + 20 * s) * (2 + 10 * s) + (1 + 10 * s) * (3 + 20 * s)) ^ 2) := by
        positivity
      have hFrob :
          (5 + 10 * s) ^ 2 + (3 + 20 * s) ^ 2 + (2 + 30 * s) ^ 2 + (1 + 10 * s) ^ 2 ≤ 200 := by
        have hlo : -(14 : ℝ) / 100 < s := by dsimp [s]; linarith only [hs19_b.1]
        have hhi : s < 14 / 100 := by dsimp [s]; linarith only [hs19_b.2]
        have hs_sq : s ^ 2 ≤ (14 / 100) ^ 2 := by nlinarith only [hlo, hhi]
        nlinarith only [hlo, hhi, hs_sq]
      linarith only [hX_formula, hterm2_nn, hFrob]
    have hdiff0 : (Y19 - X19) 0 0 = (Y19 - Q19) 0 0 - (X19 - Q19) 0 0 := by
      simp [Matrix.sub_apply]
    have hdiff1 : (Y19 - X19) 1 1 = (Y19 - Q19) 1 1 - (X19 - Q19) 1 1 := by
      simp [Matrix.sub_apply]
    linarith only [hY_ge, hX_le, hdiff0, hdiff1]
  -- Extract basis vector `e_i` with `(Y19 - X19) i i > 100`
  have hdiag_gt : 100 < (Y19 - X19) 0 0 ∨ 100 < (Y19 - X19) 1 1 := by
    by_contra hall; push Not at hall; linarith
  have hop_gt : 100 < ‖X19 - Y19‖ := by
    rw [norm_sub_rev]
    rcases hdiag_gt with h0 | h1
    · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
      have hinner : ⟪e0, (Y19 - X19).toEuclideanLin e0⟫_ℝ = (Y19 - X19) 0 0 := by
        have hclm := Matrix.inner_toEuclideanCLM (Y19 - X19) e0 e0
        simpa [Matrix.toEuclideanCLM_apply, e0, dotProduct, Matrix.mulVec,
          Fin.sum_univ_two] using hclm
      have hle : ⟪e0, (Y19 - X19).toEuclideanLin e0⟫_ℝ ≤ ‖Y19 - X19‖ := by
        calc ⟪e0, (Y19 - X19).toEuclideanLin e0⟫_ℝ
            ≤ ‖e0‖ * ‖(Y19 - X19).toEuclideanLin e0‖ := real_inner_le_norm _ _
          _ ≤ ‖e0‖ * (‖Y19 - X19‖ * ‖e0‖) :=
                mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le _ _) (norm_nonneg _)
          _ = ‖Y19 - X19‖ := by rw [he0]; ring
      linarith
    · let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
      have hinner : ⟪e1, (Y19 - X19).toEuclideanLin e1⟫_ℝ = (Y19 - X19) 1 1 := by
        have hclm := Matrix.inner_toEuclideanCLM (Y19 - X19) e1 e1
        simpa [Matrix.toEuclideanCLM_apply, e1, dotProduct, Matrix.mulVec,
          Fin.sum_univ_two] using hclm
      have hle : ⟪e1, (Y19 - X19).toEuclideanLin e1⟫_ℝ ≤ ‖Y19 - X19‖ := by
        calc ⟪e1, (Y19 - X19).toEuclideanLin e1⟫_ℝ
            ≤ ‖e1‖ * ‖(Y19 - X19).toEuclideanLin e1‖ := real_inner_le_norm _ _
          _ ≤ ‖e1‖ * (‖Y19 - X19‖ * ‖e1‖) :=
                mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le _ _) (norm_nonneg _)
          _ = ‖Y19 - X19‖ := by rw [he1]; ring
      linarith
  linarith

end ExampleVerification

end Papers.arxiv_2305_06003
