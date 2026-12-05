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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2301_03557.Defs

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence and Uniqueness of Solutions for the Generalized Lotka–Volterra Model

This module formalizes the bounded-domain existence and uniqueness theory for the general
$n$-species and three-dimensional linear-response generalized Lotka–Volterra (GLV) models from
Dwivedi, Kumari, and Upadhyay (`arXiv:2301.03557v1`).

We establish explicit supremum and Lipschitz bounds for the 3D GLV vector field on the sup-norm
box $D = \{x \in \mathbb{R}^3 \mid \max_i |x_i| \le M\}$, deduce local existence of solutions via
Picard–Lindelöf iteration for both the general GLV model and the 3D linear-response model, prove
that the Picard integral operator is a Banach contraction on continuous box-valued curves when
$T \cdot L(p, q, r, M) < 1$, and establish both contraction-based and unconditional Grönwall
uniqueness on $[0, T]$.

## Main declarations

* `Papers.arxiv_2301_03557.glvBox`: closed sup-norm box
  $D = \{x \in \mathbb{R}^3 \mid \max_i |x_i| \le M\}$.
* `Papers.arxiv_2301_03557.glvLipConst`, `glvSupBound`: explicit Lipschitz and supremum bounds
  for `glvField p q r` on `glvBox M`.
* `Papers.arxiv_2301_03557.lipschitzOnWith_glvField_glvBox`,
  `norm_glvField_le_glvSupBound`: verified Lipschitz and supremum estimates on `glvBox M`.
* `Papers.arxiv_2301_03557.exists_solution_generalGlvField`,
  `exists_solution_glvField`: local existence of solutions on $[0, T]$ staying inside the box.
* `Papers.arxiv_2301_03557.picardOp`, `contractingWith_picardOp`,
  `existsUnique_fixedPoint_picardOp`, `hasDerivWithinAt_of_fixedPoint_picardOp`: the Picard
  integral operator, Banach contraction property, and unique fixed point solving the 3D GLV ODE.
* `Papers.arxiv_2301_03557.eqOn_of_isSolution_glvBox_of_contraction`,
  `eqOn_of_isSolution_glvBox`: contraction-based and unconditional Grönwall uniqueness on $[0, T]$.
* `Papers.arxiv_2301_03557.exists_solution_glvField_bench_witness`,
  `contractingWith_picardOp_bench_witness`: non-vacuity witnesses at the benchmark chaotic
  parameters $(p, q, r) = (2.9851, 3, 2)$.

## Source correspondence

- `Manuscript_JDSGT.tex` (`arXiv:2301.03557v1`):
  - Section `\label{sec2}` (L94–102): assumptions (i)–(ii) in `norm_generalGlvField_le`,
    `lipschitzOnWith_generalGlvField`, `exists_solution_generalGlvField`,
    `glvField_eq_generalGlvField`.
  - Section `\label{sec:leve25}` (Theorem at L394–398): `glvBox`, `glvSupBound`,
    `norm_glvField_le_glvSupBound`, `exists_solution_generalGlvField`, `exists_solution_glvField`.
  - Section `\label{sec:leve25}` (Theorem at L399–404): `glvLipConst`,
    `lipschitzOnWith_glvField_glvBox`, `picardOp`, `contractingWith_picardOp`,
    `existsUnique_fixedPoint_picardOp`, `hasDerivWithinAt_of_fixedPoint_picardOp`,
    `eqOn_of_isSolution_glvBox_of_contraction`, `eqOn_of_isSolution_glvBox`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_03557

open Metric Set
open scoped NNReal

/-! ### 1. Box Domain and Explicit Bounds for the 3D GLV Vector Field -/

/-- The closed sup-norm box $D = \{x \in \mathbb{R}^3 \mid \max_i |x_i| \le M\}$, realized as
`Metric.closedBall 0 M` in `Fin 3 → ℝ`. -/
def glvBox (M : ℝ) : Set (Fin 3 → ℝ) := Metric.closedBall 0 M

lemma glvBox_def (M : ℝ) : glvBox M = Metric.closedBall 0 M := by rfl

/-- Membership in `glvBox M` for $M \ge 0$ is equivalent to the coordinatewise bound
$|x_i| \le M$ for all $i \in \{0, 1, 2\}$. -/
lemma mem_glvBox_iff {M : ℝ} (hM : 0 ≤ M) {x : Fin 3 → ℝ} :
    x ∈ glvBox M ↔ ∀ i : Fin 3, |x i| ≤ M := by
  rw [glvBox_def, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM]
  simp only [Real.norm_eq_abs]

lemma norm_le_of_mem_glvBox {M : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ glvBox M) : ‖x‖ ≤ M := by
  rwa [glvBox_def, mem_closedBall_zero_iff] at hx

lemma abs_apply_le_of_mem_glvBox {M : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ glvBox M) (i : Fin 3) :
    |x i| ≤ M := by
  have hcoord : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at hcoord
  exact hcoord.trans (norm_le_of_mem_glvBox hx)

lemma isClosed_glvBox (M : ℝ) : IsClosed (glvBox M) := by
  rw [glvBox_def]
  exact Metric.isClosed_closedBall

/-- Explicit Lipschitz constant for `glvField p q r` on `glvBox M`:
$\max(1 + 2M + 2rM + 4pM^2,\; 1 + 2M,\; q + 2pM^2)$. -/
def glvLipConst (p q r M : ℝ) : ℝ :=
  max (max (1 + 2 * M + 2 * r * M + 4 * p * M ^ 2) (1 + 2 * M)) (q + 2 * p * M ^ 2)

lemma glvLipConst_def (p q r M : ℝ) :
    glvLipConst p q r M =
      max (max (1 + 2 * M + 2 * r * M + 4 * p * M ^ 2) (1 + 2 * M)) (q + 2 * p * M ^ 2) := by rfl

lemma glvLipConst_pos {p q r M : ℝ} (hM : 0 ≤ M) : 0 < glvLipConst p q r M := by
  rw [glvLipConst_def]
  exact (show (0 : ℝ) < 1 + 2 * M by linarith).trans_le ((le_max_right _ _).trans (le_max_left _ _))

/-- Explicit supremum norm bound for `glvField p q r` on `glvBox M`:
$\max(M(1 + M + rM + pM^2),\; M(1 + M),\; M(q + pM^2))$. -/
def glvSupBound (p q r M : ℝ) : ℝ :=
  max (max (M * (1 + M + r * M + p * M ^ 2)) (M * (1 + M))) (M * (q + p * M ^ 2))

lemma glvSupBound_def (p q r M : ℝ) :
    glvSupBound p q r M =
      max (max (M * (1 + M + r * M + p * M ^ 2)) (M * (1 + M))) (M * (q + p * M ^ 2)) := by rfl

lemma glvSupBound_nonneg {p q r M : ℝ} (hM : 0 ≤ M) : 0 ≤ glvSupBound p q r M := by
  rw [glvSupBound_def]
  exact (show (0 : ℝ) ≤ M * (1 + M) by positivity).trans
    ((le_max_right _ _).trans (le_max_left _ _))

/-- The 3D linear-response GLV vector field `glvField p q r` is bounded in sup-norm by
`glvSupBound p q r M` throughout `glvBox M`. -/
theorem norm_glvField_le_glvSupBound {p q r M : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M)
    {x : Fin 3 → ℝ} (hx : x ∈ glvBox M) :
    ‖glvField p q r x‖ ≤ glvSupBound p q r M := by
  have hx0 : |x 0| ≤ M := abs_apply_le_of_mem_glvBox hx 0
  have hx1 : |x 1| ≤ M := abs_apply_le_of_mem_glvBox hx 1
  have hx2 : |x 2| ≤ M := abs_apply_le_of_mem_glvBox hx 2
  have hx0sq : (x 0) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hx0 2
  rw [pi_norm_le_iff_of_nonneg (glvSupBound_nonneg hM.le)]
  intro i
  rw [Real.norm_eq_abs, glvSupBound_def]
  fin_cases i
  · change |glvField p q r x 0| ≤ _
    rw [glvField_zero, abs_mul]
    have hrx : |r * x 0| ≤ r * M := by
      rw [abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left hx0 hr.le
    have hpx : |p * x 2 * x 0| ≤ p * M ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hp, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hx2 hx0 (abs_nonneg _) hM.le) hp.le
    have hinner : |1 - x 1 + r * x 0 - p * x 2 * x 0| ≤ 1 + M + r * M + p * M ^ 2 := by
      have t1 := abs_sub (1 - x 1 + r * x 0) (p * x 2 * x 0)
      have t2 := abs_add_le (1 - x 1) (r * x 0)
      have t3 := abs_sub (1 : ℝ) (x 1)
      rw [abs_of_pos zero_lt_one] at t3
      linarith
    exact (mul_le_mul hx0 hinner (abs_nonneg _) hM.le).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · change |glvField p q r x 1| ≤ _
    rw [glvField_one, abs_mul]
    have hinner : |-1 + x 0| ≤ 1 + M := by
      have t1 := abs_add_le (-1 : ℝ) (x 0)
      rw [abs_neg, abs_of_pos zero_lt_one] at t1; linarith
    exact (mul_le_mul hx1 hinner (abs_nonneg _) hM.le).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · change |glvField p q r x 2| ≤ _
    rw [glvField_two, abs_mul]
    have hinner : |-q + p * (x 0) ^ 2| ≤ q + p * M ^ 2 := by
      have t1 := abs_add_le (-q) (p * (x 0) ^ 2)
      rw [abs_neg, abs_of_pos hq, abs_mul, abs_of_pos hp,
        abs_of_nonneg (sq_nonneg (x 0))] at t1
      nlinarith
    exact (mul_le_mul hx2 hinner (abs_nonneg _) hM.le).trans (le_max_right _ _)

/-- Explicit Lipschitz continuity of `glvField p q r` on `glvBox M` with constant
`glvLipConst p q r M`. -/
theorem lipschitzOnWith_glvField_glvBox {p q r M : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M) :
    LipschitzOnWith (Real.toNNReal (glvLipConst p q r M)) (glvField p q r) (glvBox M) := by
  have hLpos : 0 < glvLipConst p q r M := glvLipConst_pos hM.le
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ hLpos.le, dist_eq_norm, dist_eq_norm]
  set d : ℝ := ‖x - y‖
  have hd_nonneg : 0 ≤ d := norm_nonneg _
  have hx0 : |x 0| ≤ M := abs_apply_le_of_mem_glvBox hx 0
  have hx1 : |x 1| ≤ M := abs_apply_le_of_mem_glvBox hx 1
  have hy0 : |y 0| ≤ M := abs_apply_le_of_mem_glvBox hy 0
  have hy1 : |y 1| ≤ M := abs_apply_le_of_mem_glvBox hy 1
  have hy2 : |y 2| ≤ M := abs_apply_le_of_mem_glvBox hy 2
  have hdx : ∀ i : Fin 3, |x i - y i| ≤ d := fun i ↦ by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
  have hsum0 : |x 0 + y 0| ≤ 2 * M := by linarith [abs_add_le (x 0) (y 0)]
  have hx0sq : (x 0) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hx0 2
  have hprod0 : |x 0 + y 0| * |x 0 - y 0| ≤ (2 * M) * d :=
    mul_le_mul hsum0 (hdx 0) (abs_nonneg _) (by linarith)
  have hprod2 : |y 2| * |x 0 + y 0| * |x 0 - y 0| ≤ M * (2 * M) * d :=
    mul_le_mul (mul_le_mul hy2 hsum0 (abs_nonneg _) hM.le) (hdx 0) (abs_nonneg _) (by positivity)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hLpos.le hd_nonneg)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · change |glvField p q r x 0 - glvField p q r y 0| ≤ _
    rw [glvField_zero, glvField_zero]
    have hid :
        x 0 * (1 - x 1 + r * x 0 - p * x 2 * x 0) -
          y 0 * (1 - y 1 + r * y 0 - p * y 2 * y 0) =
          (x 0 - y 0) - (x 0 * (x 1 - y 1) + y 1 * (x 0 - y 0)) +
            r * (x 0 + y 0) * (x 0 - y 0) -
            p * ((x 0) ^ 2 * (x 2 - y 2) + y 2 * (x 0 + y 0) * (x 0 - y 0)) := by ring
    rw [hid]
    have h_a : |x 0 * (x 1 - y 1) + y 1 * (x 0 - y 0)| ≤ 2 * M * d := by
      have t := abs_add_le (x 0 * (x 1 - y 1)) (y 1 * (x 0 - y 0))
      rw [abs_mul, abs_mul] at t
      linarith [mul_le_mul hx0 (hdx 1) (abs_nonneg _) hM.le,
        mul_le_mul hy1 (hdx 0) (abs_nonneg _) hM.le]
    have h_b : |r * (x 0 + y 0) * (x 0 - y 0)| ≤ 2 * r * M * d := by
      rw [abs_mul, abs_mul, abs_of_pos hr]; nlinarith
    have h_c : |p * ((x 0) ^ 2 * (x 2 - y 2) + y 2 * (x 0 + y 0) * (x 0 - y 0))| ≤
        4 * p * M ^ 2 * d := by
      rw [abs_mul, abs_of_pos hp]
      have t := abs_add_le ((x 0) ^ 2 * (x 2 - y 2)) (y 2 * (x 0 + y 0) * (x 0 - y 0))
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (x 0))] at t
      have h2 := mul_le_mul hx0sq (hdx 2) (abs_nonneg _) (sq_nonneg M)
      have h3 : |(x 0) ^ 2 * (x 2 - y 2) + y 2 * (x 0 + y 0) * (x 0 - y 0)| ≤
          4 * M ^ 2 * d := by nlinarith [sq_nonneg M]
      exact (mul_le_mul_of_nonneg_left h3 hp.le).trans_eq (by ring)
    have hbound :
        |(x 0 - y 0) - (x 0 * (x 1 - y 1) + y 1 * (x 0 - y 0)) +
          r * (x 0 + y 0) * (x 0 - y 0) -
          p * ((x 0) ^ 2 * (x 2 - y 2) + y 2 * (x 0 + y 0) * (x 0 - y 0))| ≤
        (1 + 2 * M + 2 * r * M + 4 * p * M ^ 2) * d := by
      have t1 := abs_sub
        ((x 0 - y 0) - (x 0 * (x 1 - y 1) + y 1 * (x 0 - y 0)) + r * (x 0 + y 0) * (x 0 - y 0))
        (p * ((x 0) ^ 2 * (x 2 - y 2) + y 2 * (x 0 + y 0) * (x 0 - y 0)))
      have t2 := abs_add_le ((x 0 - y 0) - (x 0 * (x 1 - y 1) + y 1 * (x 0 - y 0)))
        (r * (x 0 + y 0) * (x 0 - y 0))
      have t3 := abs_sub (x 0 - y 0) (x 0 * (x 1 - y 1) + y 1 * (x 0 - y 0))
      linarith [hdx 0]
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (by rw [glvLipConst_def]; exact (le_max_left _ _).trans (le_max_left _ _)) hd_nonneg)
  · change |glvField p q r x 1 - glvField p q r y 1| ≤ _
    rw [glvField_one, glvField_one]
    have hid : x 1 * (-1 + x 0) - y 1 * (-1 + y 0) =
        -(x 1 - y 1) + x 1 * (x 0 - y 0) + y 0 * (x 1 - y 1) := by ring
    rw [hid]
    have hbound : |-(x 1 - y 1) + x 1 * (x 0 - y 0) + y 0 * (x 1 - y 1)| ≤ (1 + 2 * M) * d := by
      have t1 := abs_add_le (-(x 1 - y 1) + x 1 * (x 0 - y 0)) (y 0 * (x 1 - y 1))
      have t2 := abs_add_le (-(x 1 - y 1)) (x 1 * (x 0 - y 0))
      rw [abs_mul] at t1
      rw [abs_neg, abs_mul] at t2
      linarith [hdx 1, mul_le_mul hx1 (hdx 0) (abs_nonneg _) hM.le,
        mul_le_mul hy0 (hdx 1) (abs_nonneg _) hM.le]
    exact hbound.trans (mul_le_mul_of_nonneg_right
      (by rw [glvLipConst_def]; exact (le_max_right _ _).trans (le_max_left _ _)) hd_nonneg)
  · change |glvField p q r x 2 - glvField p q r y 2| ≤ _
    rw [glvField_two, glvField_two]
    have hid : x 2 * (-q + p * (x 0) ^ 2) - y 2 * (-q + p * (y 0) ^ 2) =
        (-q + p * (x 0) ^ 2) * (x 2 - y 2) + p * y 2 * (x 0 + y 0) * (x 0 - y 0) := by ring
    rw [hid]
    have htri := abs_add_le ((-q + p * (x 0) ^ 2) * (x 2 - y 2))
      (p * y 2 * (x 0 + y 0) * (x 0 - y 0))
    rw [abs_mul] at htri
    have hsecond : |p * y 2 * (x 0 + y 0) * (x 0 - y 0)| ≤ 2 * p * M ^ 2 * d := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp]; nlinarith
    rcases le_or_gt 0 (-q + p * (x 0) ^ 2) with hsign | hsign
    · have hfirst : |-q + p * (x 0) ^ 2| * |x 2 - y 2| ≤ (p * M ^ 2 - q) * d := by
        rw [abs_of_nonneg hsign]
        exact mul_le_mul (by nlinarith) (hdx 2) (abs_nonneg _) (by nlinarith)
      have hle : 3 * p * M ^ 2 - q ≤ glvLipConst p q r M := by
        rw [glvLipConst_def]
        exact (show 3 * p * M ^ 2 - q ≤ 1 + 2 * M + 2 * r * M + 4 * p * M ^ 2 by
          nlinarith [sq_nonneg M, mul_pos hr hM]).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      exact (by linarith : _ ≤ (3 * p * M ^ 2 - q) * d).trans
        (mul_le_mul_of_nonneg_right hle hd_nonneg)
    · have hfirst : |-q + p * (x 0) ^ 2| * |x 2 - y 2| ≤ q * d := by
        rw [abs_of_neg hsign]
        exact mul_le_mul (by nlinarith [sq_nonneg (x 0)]) (hdx 2) (abs_nonneg _) hq.le
      exact (by linarith : _ ≤ (q + 2 * p * M ^ 2) * d).trans
        (mul_le_mul_of_nonneg_right (by rw [glvLipConst_def]; exact le_max_right _ _) hd_nonneg)

/-- The 3D linear-response GLV vector field is an instance of the general $n$-species GLV form
`generalGlvField`. -/
lemma glvField_eq_generalGlvField (p q r : ℝ) :
    glvField p q r =
      generalGlvField ![1, -1, -q]
        ![fun x ↦ -x 1 + r * x 0 - p * x 2 * x 0, fun x ↦ x 0, fun x ↦ p * (x 0) ^ 2] := by
  funext x; ext i; fin_cases i
  · change glvField p q r x 0 = generalGlvField _ _ x 0
    simp only [glvField_zero, generalGlvField_apply, Matrix.cons_val_zero]; ring
  · change glvField p q r x 1 = generalGlvField _ _ x 1
    simp only [glvField_one, generalGlvField_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  · change glvField p q r x 2 = generalGlvField _ _ x 2
    simp only [glvField_two, generalGlvField_apply, Matrix.cons_val]

/-! ### 2. Local Existence of Solutions via Picard–Lindelöf -/

private theorem exists_solution_of_bounds {n : ℕ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {M B K T : ℝ} (hM : 0 < M) (hB : 0 ≤ B) (hT : 0 < T)
    (hnorm : ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) M, ‖g x‖ ≤ B)
    (hlip : LipschitzOnWith (Real.toNNReal K) g (Metric.closedBall 0 M))
    {x₀ : Fin n → ℝ} (hTB : ‖x₀‖ + T * B ≤ M) :
    ∃ x : ℝ → Fin n → ℝ,
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ Metric.closedBall 0 M) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt x (g (x t)) (Set.Icc 0 T) t) := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  let a : ℝ≥0 := Real.toNNReal M
  let r₀ : ℝ≥0 := Real.toNNReal ‖x₀‖
  let L : ℝ≥0 := Real.toNNReal B
  have ha : (a : ℝ) = M := Real.coe_toNNReal M hM.le
  have hr₀ : (r₀ : ℝ) = ‖x₀‖ := Real.coe_toNNReal ‖x₀‖ (norm_nonneg x₀)
  have hL : (L : ℝ) = B := Real.coe_toNNReal B hB
  have hpl : IsPicardLindelof (fun _ ↦ g) t₀ (0 : Fin n → ℝ) a r₀ L (Real.toNNReal K) := by
    refine IsPicardLindelof.of_time_independent (fun x hx ↦ ?_) (by rwa [ha]) ?_
    · rw [ha] at hx; rw [hL]; exact hnorm x hx
    · simp only [t₀, sub_zero, sub_self, max_eq_left hT.le, ha, hr₀, hL]; linarith
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : Fin n → ℝ) r₀ := by
    rw [mem_closedBall_zero_iff, hr₀]
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl hx₀_ball
  refine ⟨α.compProj, ?_, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · rw [ODE.FunSpace.compProj_of_mem ⟨le_rfl, hT.le⟩]
    change α t₀ = x₀
    rw [← hα, ODE.FunSpace.next_apply₀]
  · have hmem := α.compProj_mem_closedBall hpl.mul_max_le (t := t)
    rwa [ha] at hmem
  · refine (ODE.hasDerivWithinAt_picard_Icc t₀.2 hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le) x₀ ht).congr_of_mem ?_ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- Supremum bound for the general $n$-species GLV vector field `generalGlvField r f` on
`Metric.closedBall 0 M` under coordinatewise boundedness of `f`. -/
theorem norm_generalGlvField_le {n : ℕ} (r : Fin n → ℝ) (f : Fin n → (Fin n → ℝ) → ℝ)
    {M B : ℝ} (Bf : Fin n → ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf_bdd : ∀ i, ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) M, |f i x| ≤ Bf i)
    (hB_ge : ∀ i, M * (|r i| + Bf i) ≤ B)
    {x : Fin n → ℝ} (hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) M) :
    ‖generalGlvField r f x‖ ≤ B := by
  rw [pi_norm_le_iff_of_nonneg hB]
  intro i
  rw [Real.norm_eq_abs, generalGlvField_apply, abs_mul]
  have hxi : |x i| ≤ M := by
    have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mem_closedBall_zero_iff.mp hx)
  have hinner : |r i + f i x| ≤ |r i| + Bf i := by
    linarith [abs_add_le (r i) (f i x), hf_bdd i x hx]
  exact (mul_le_mul hxi hinner (abs_nonneg _) hM).trans (hB_ge i)

/-- Lipschitz continuity of the general $n$-species GLV vector field `generalGlvField r f` on
`Metric.closedBall 0 M` under coordinatewise boundedness and Lipschitz continuity of `f`. -/
theorem lipschitzOnWith_generalGlvField {n : ℕ} (r : Fin n → ℝ) (f : Fin n → (Fin n → ℝ) → ℝ)
    {M K : ℝ} (Bf Kf : Fin n → ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hf_bdd : ∀ i, ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) M, |f i x| ≤ Bf i)
    (hf_lip : ∀ i, ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) M,
      ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) M, |f i x - f i y| ≤ Kf i * ‖x - y‖)
    (hK_ge : ∀ i, |r i| + Bf i + M * Kf i ≤ K) :
    LipschitzOnWith (Real.toNNReal K) (generalGlvField r f) (Metric.closedBall 0 M) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal K hK, dist_eq_norm, dist_eq_norm,
    pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, generalGlvField_apply, generalGlvField_apply]
  have hid : x i * (r i + f i x) - y i * (r i + f i y) =
      (x i - y i) * (r i + f i x) + y i * (f i x - f i y) := by ring
  rw [hid]
  have hdx : |x i - y i| ≤ ‖x - y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
  have hyi : |y i| ≤ M := by
    have h1 : ‖y i‖ ≤ ‖y‖ := norm_le_pi_norm y i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mem_closedBall_zero_iff.mp hy)
  have h1 : |(x i - y i) * (r i + f i x)| ≤ (|r i| + Bf i) * ‖x - y‖ := by
    rw [abs_mul, mul_comm]
    have hinner : |r i + f i x| ≤ |r i| + Bf i := by
      linarith [abs_add_le (r i) (f i x), hf_bdd i x hx]
    exact mul_le_mul hinner hdx (abs_nonneg _)
      (by linarith [abs_nonneg (r i), abs_nonneg (f i x), hf_bdd i x hx])
  have h2 : |y i * (f i x - f i y)| ≤ M * Kf i * ‖x - y‖ := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul hyi (hf_lip i x hx y hy) (abs_nonneg _) hM
  have hsum : |(x i - y i) * (r i + f i x) + y i * (f i x - f i y)| ≤
      (|r i| + Bf i + M * Kf i) * ‖x - y‖ := by
    linarith [abs_add_le ((x i - y i) * (r i + f i x)) (y i * (f i x - f i y))]
  exact hsum.trans (mul_le_mul_of_nonneg_right (hK_ge i) (norm_nonneg _))

/-- Local existence of solutions to the general $n$-species GLV initial value problem on $[0, T]$
within the closed box `Metric.closedBall 0 M`, assuming coordinatewise boundedness and Lipschitz
continuity of the interaction functions `f i`. -/
theorem exists_solution_generalGlvField {n : ℕ} (r : Fin n → ℝ) (f : Fin n → (Fin n → ℝ) → ℝ)
    {M B K T : ℝ} (Bf Kf : Fin n → ℝ) (hM : 0 < M) (hB : 0 ≤ B) (hK : 0 ≤ K) (hT : 0 < T)
    (hf_bdd : ∀ i, ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) M, |f i x| ≤ Bf i)
    (hf_lip : ∀ i, ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) M,
      ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) M, |f i x - f i y| ≤ Kf i * ‖x - y‖)
    (hB_ge : ∀ i, M * (|r i| + Bf i) ≤ B)
    (hK_ge : ∀ i, |r i| + Bf i + M * Kf i ≤ K)
    {x₀ : Fin n → ℝ} (hTB : ‖x₀‖ + T * B ≤ M) :
    ∃ x : ℝ → Fin n → ℝ,
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ Metric.closedBall 0 M) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt x (generalGlvField r f (x t)) (Set.Icc 0 T) t) :=
  exists_solution_of_bounds hM hB hT
    (fun _ hx ↦ norm_generalGlvField_le r f Bf hM.le hB hf_bdd hB_ge hx)
    (lipschitzOnWith_generalGlvField r f Bf Kf hM.le hK hf_bdd hf_lip hK_ge) hTB

/-- Local existence of a solution to the 3D linear-response GLV ODE on $[0, T]$ remaining inside
`glvBox M` whenever $\|x_0\|_\infty + T \cdot \mathrm{glvSupBound}(p, q, r, M) \le M$. -/
theorem exists_solution_glvField {p q r M T : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M) (hT : 0 < T)
    {x₀ : Fin 3 → ℝ} (hTB : ‖x₀‖ + T * glvSupBound p q r M ≤ M) :
    ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ glvBox M) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt x (glvField p q r (x t)) (Set.Icc 0 T) t) := by
  obtain ⟨x, hx0, hmem, hderiv⟩ := exists_solution_of_bounds hM (glvSupBound_nonneg hM.le) hT
    (fun _ hx ↦ norm_glvField_le_glvSupBound hp hq hr hM (by rwa [glvBox_def]))
    (by simpa only [glvBox_def] using lipschitzOnWith_glvField_glvBox hp hq hr hM) hTB
  exact ⟨x, hx0, fun t ht ↦ by rw [glvBox_def]; exact hmem t ht, hderiv⟩

/-- Non-vacuity witness for `exists_solution_glvField` at the benchmark chaotic parameters
$(p, q, r) = (2.9851, 3, 2)$ with $M = 2$, $x_0 = (1, 1, 1)$, and $T = 1 / 100$. -/
theorem exists_solution_glvField_bench_witness :
    ∃ x : ℝ → Fin 3 → ℝ,
      x 0 = ![1, 1, 1] ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 100), x t ∈ glvBox 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 100),
        HasDerivWithinAt x (glvField glvBenchP glvBenchQ glvBenchR (x t))
          (Set.Icc 0 (1 / 100)) t) := by
  have hx₀_norm : ‖(![1, 1, 1] : Fin 3 → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp
  have hsup : glvSupBound glvBenchP glvBenchQ glvBenchR 2 ≤ 40 := by
    rw [glvSupBound_def, glvBenchP_def, glvBenchQ_def, glvBenchR_def]; norm_num
  exact exists_solution_glvField glvBenchP_pos glvBenchQ_pos glvBenchR_pos
    (by norm_num) (by norm_num) (by linarith)

/-! ### 3. Picard Integral Operator, Banach Contraction, and Uniqueness -/

/-- The subset of continuous curves on $[0, T]$ taking values in `glvBox M`. -/
def glvBoxCurves (M T : ℝ) : Set C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) :=
  {u | ∀ t, u t ∈ glvBox M}

lemma glvBoxCurves_def (M T : ℝ) :
    glvBoxCurves M T = {u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) | ∀ t, u t ∈ glvBox M} := by rfl

@[simp]
lemma mem_glvBoxCurves_iff {M T : ℝ} {u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ)} :
    u ∈ glvBoxCurves M T ↔ ∀ t, u t ∈ glvBox M := by exact Iff.rfl

/-- The set of continuous box-valued curves on $[0, T]$ is closed in $C([0, T], \mathbb{R}^3)$,
and therefore forms a complete metric space. -/
theorem isClosed_glvBoxCurves (M T : ℝ) : IsClosed (glvBoxCurves M T) := by
  have heq : glvBoxCurves M T =
      ⋂ t : Set.Icc (0 : ℝ) T,
        (fun u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ u t) ⁻¹' glvBox M := by
    ext u; simp only [mem_glvBoxCurves_iff, Set.mem_iInter, Set.mem_preimage]
  rw [heq]
  exact isClosed_iInter fun t ↦ (isClosed_glvBox M).preimage (by fun_prop)

private lemma intervalIntegrable_glvField_projIcc {p q r T : ℝ} (hT : 0 < T)
    (u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ)) (a b : ℝ) :
    IntervalIntegrable (fun τ ↦ glvField p q r (u (Set.projIcc 0 T hT.le τ)))
      MeasureTheory.volume a b :=
  ((differentiable_glvField p q r).continuous.comp
    (u.continuous.comp continuous_projIcc)).intervalIntegrable a b

private lemma dist_picardIntegral_le {p q r M T : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M) (hT : 0 < T)
    (x₀ : Fin 3 → ℝ)
    {u v : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ)}
    (hu : ∀ t, u t ∈ glvBox M) (hv : ∀ t, v t ∈ glvBox M)
    (t : Set.Icc (0 : ℝ) T) :
    dist (x₀ + ∫ τ in (0 : ℝ)..(t : ℝ), glvField p q r (u (Set.projIcc 0 T hT.le τ)))
      (x₀ + ∫ τ in (0 : ℝ)..(t : ℝ), glvField p q r (v (Set.projIcc 0 T hT.le τ))) ≤
      T * glvLipConst p q r M * dist u v := by
  have hlip := lipschitzOnWith_glvField_glvBox hp hq hr hM
  have hLpos : 0 < glvLipConst p q r M := glvLipConst_pos hM.le
  rw [dist_eq_norm, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (intervalIntegrable_glvField_projIcc hT u 0 t.1)
      (intervalIntegrable_glvField_projIcc hT v 0 t.1)]
  have hbound : ‖∫ τ in (0 : ℝ)..(t : ℝ),
      (glvField p q r (u (Set.projIcc 0 T hT.le τ)) -
        glvField p q r (v (Set.projIcc 0 T hT.le τ)))‖ ≤
      (glvLipConst p q r M * dist u v) * |(t : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ ?_
    rw [← dist_eq_norm]
    have h1 := hlip.dist_le_mul _ (hu (Set.projIcc 0 T hT.le τ)) _ (hv (Set.projIcc 0 T hT.le τ))
    rw [Real.coe_toNNReal _ hLpos.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) hLpos.le)
  have ht_abs : |(t : ℝ) - 0| ≤ T := by rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
  calc
    ‖∫ τ in (0 : ℝ)..(t : ℝ),
        (glvField p q r (u (Set.projIcc 0 T hT.le τ)) -
          glvField p q r (v (Set.projIcc 0 T hT.le τ)))‖
      ≤ (glvLipConst p q r M * dist u v) * |(t : ℝ) - 0| := hbound
    _ ≤ (glvLipConst p q r M * dist u v) * T :=
        mul_le_mul_of_nonneg_left ht_abs (mul_nonneg hLpos.le dist_nonneg)
    _ = T * glvLipConst p q r M * dist u v := by ring

/-- The Picard integral operator acting on continuous curves $u : [0, T] \to D$ taking values in
`glvBox M`, sending $u$ to $t \mapsto x_0 + \int_0^t H(u(\tau))\,d\tau$. -/
noncomputable def picardOp (p q r : ℝ) {M : ℝ} (x₀ : Fin 3 → ℝ) (T : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M) (hT : 0 < T)
    (hTB : ‖x₀‖ + T * glvSupBound p q r M ≤ M)
    (u : Subtype (fun u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ ∀ t, u t ∈ glvBox M)) :
    Subtype (fun u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ ∀ t, u t ∈ glvBox M) := by
  let f : Set.Icc (0 : ℝ) T → Fin 3 → ℝ := fun t ↦
    x₀ + ∫ τ in (0 : ℝ)..(t : ℝ), glvField p q r (u.1 (Set.projIcc 0 T hT.le τ))
  have hlip_f : LipschitzWith (Real.toNNReal (glvSupBound p q r M)) f := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [Real.coe_toNNReal _ (glvSupBound_nonneg hM.le), dist_eq_norm]
    dsimp only [f]
    rw [add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_glvField_projIcc hT u.1 0 t₁.1)
        (intervalIntegrable_glvField_projIcc hT u.1 0 t₂.1),
      Subtype.dist_eq, Real.dist_eq]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ ?_
    exact norm_glvField_le_glvSupBound hp hq hr hM (u.2 (Set.projIcc 0 T hT.le τ))
  refine ⟨⟨f, hlip_f.continuous⟩, fun t ↦ ?_⟩
  rw [glvBox_def, mem_closedBall_zero_iff]
  change ‖x₀ + ∫ τ in (0 : ℝ)..(t : ℝ), glvField p q r (u.1 (Set.projIcc 0 T hT.le τ))‖ ≤ M
  have hint : ‖∫ τ in (0 : ℝ)..(t : ℝ), glvField p q r (u.1 (Set.projIcc 0 T hT.le τ))‖ ≤
      glvSupBound p q r M * |(t : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦
      norm_glvField_le_glvSupBound hp hq hr hM (u.2 (Set.projIcc 0 T hT.le τ))
  rw [sub_zero, abs_of_nonneg t.2.1] at hint
  have ht_le : glvSupBound p q r M * (t : ℝ) ≤ T * glvSupBound p q r M := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right t.2.2 (glvSupBound_nonneg hM.le)
  exact (norm_add_le _ _).trans (by linarith)

lemma picardOp_apply (p q r : ℝ) {M : ℝ} (x₀ : Fin 3 → ℝ) (T : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M) (hT : 0 < T)
    (hTB : ‖x₀‖ + T * glvSupBound p q r M ≤ M)
    (u : Subtype (fun u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ ∀ t, u t ∈ glvBox M))
    (t : Set.Icc (0 : ℝ) T) :
    (picardOp p q r x₀ T hp hq hr hM hT hTB u).1 t =
      x₀ + ∫ τ in (0 : ℝ)..(t : ℝ), glvField p q r (u.1 (Set.projIcc 0 T hT.le τ)) := by rfl

lemma picardOp_apply_zero (p q r : ℝ) {M : ℝ} (x₀ : Fin 3 → ℝ) (T : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M) (hT : 0 < T)
    (hTB : ‖x₀‖ + T * glvSupBound p q r M ≤ M)
    (u : Subtype (fun u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ ∀ t, u t ∈ glvBox M)) :
    (picardOp p q r x₀ T hp hq hr hM hT hTB u).1 ⟨0, ⟨le_rfl, hT.le⟩⟩ = x₀ := by
  simp only [picardOp_apply, intervalIntegral.integral_same, add_zero]

/-- When $K = T \cdot \mathrm{glvLipConst}(p, q, r, M) < 1$, the Picard integral operator
`picardOp` is a $K$-contraction on the complete metric space of box-valued continuous curves. -/
theorem contractingWith_picardOp {p q r M T : ℝ} {x₀ : Fin 3 → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M) (hT : 0 < T)
    (hTB : ‖x₀‖ + T * glvSupBound p q r M ≤ M)
    (hK : T * glvLipConst p q r M < 1) :
    ContractingWith (Real.toNNReal (T * glvLipConst p q r M))
      (picardOp p q r x₀ T hp hq hr hM hT hTB) := by
  have hK_nonneg : 0 ≤ T * glvLipConst p q r M := mul_nonneg hT.le (glvLipConst_pos hM.le).le
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hK_nonneg, NNReal.coe_one]; exact hK
  · rw [Subtype.dist_eq, Subtype.dist_eq, Real.coe_toNNReal _ hK_nonneg,
      ContinuousMap.dist_le (mul_nonneg hK_nonneg dist_nonneg)]
    intro t
    exact dist_picardIntegral_le hp hq hr hM hT x₀ u.2 v.2 t

/-- Any fixed point of `picardOp`, extended constantly off $[0, T]$ by `Set.projIcc`, solves the
3D GLV initial value problem on $[0, T]$ and stays in `glvBox M`. -/
theorem hasDerivWithinAt_of_fixedPoint_picardOp {p q r M T : ℝ} {x₀ : Fin 3 → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M) (hT : 0 < T)
    (hTB : ‖x₀‖ + T * glvSupBound p q r M ≤ M)
    {u : Subtype (fun u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ ∀ t, u t ∈ glvBox M)}
    (hu : picardOp p q r x₀ T hp hq hr hM hT hTB u = u) :
    let x : ℝ → Fin 3 → ℝ := fun t ↦ u.1 (Set.projIcc 0 T hT.le t)
    x 0 = x₀ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ glvBox M) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt x (glvField p q r (x t)) (Set.Icc 0 T) t) := by
  intro x
  have hx_eq : ∀ t ∈ Set.Icc (0 : ℝ) T,
      x t = x₀ + ∫ τ in (0 : ℝ)..t, glvField p q r (x τ) := by
    intro t ht
    have hpt := congrArg (fun w ↦ w.1 ⟨t, ht⟩) hu
    rw [picardOp_apply] at hpt
    simpa only [x, Set.projIcc_of_mem hT.le ht] using hpt.symm
  refine ⟨?_, fun t _ ↦ u.2 (Set.projIcc 0 T hT.le t), fun t ht ↦ ?_⟩
  · rw [hx_eq 0 ⟨le_rfl, hT.le⟩, intervalIntegral.integral_same, add_zero]
  · have hcont : Continuous (fun τ : ℝ ↦ glvField p q r (x τ)) :=
      (differentiable_glvField p q r).continuous.comp (u.1.continuous.comp continuous_projIcc)
    have : Fact (t ∈ Set.Icc (0 : ℝ) T) := ⟨ht⟩
    exact ((intervalIntegral.integral_hasDerivWithinAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousWithinAt).const_add x₀).congr
      hx_eq (hx_eq t ht)

/-- By the Banach fixed-point theorem, when $T \cdot \mathrm{glvLipConst}(p, q, r, M) < 1$ and
$\|x_0\|_\infty + T \cdot \mathrm{glvSupBound}(p, q, r, M) \le M$, `picardOp` admits a unique
fixed point in the space of box-valued continuous curves on $[0, T]$. -/
theorem existsUnique_fixedPoint_picardOp {p q r M T : ℝ} {x₀ : Fin 3 → ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M) (hT : 0 < T)
    (hTB : ‖x₀‖ + T * glvSupBound p q r M ≤ M)
    (hK : T * glvLipConst p q r M < 1) :
    ∃! u : Subtype (fun u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ ∀ t, u t ∈ glvBox M),
      picardOp p q r x₀ T hp hq hr hM hT hTB u = u := by
  have : CompleteSpace
      (Subtype (fun u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ ∀ t, u t ∈ glvBox M)) :=
    (isClosed_glvBoxCurves M T).completeSpace_coe
  have hcontr := contractingWith_picardOp hp hq hr hM hT hTB hK
  have hx₀_mem : x₀ ∈ glvBox M := by
    rw [glvBox_def, mem_closedBall_zero_iff]
    linarith [mul_nonneg hT.le (glvSupBound_nonneg (p := p) (q := q) (r := r) hM.le)]
  let u₀ : Subtype (fun u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ ∀ t, u t ∈ glvBox M) :=
    ⟨ContinuousMap.const _ x₀, fun _ ↦ hx₀_mem⟩
  have : Nonempty (Subtype (fun u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ ∀ t, u t ∈ glvBox M)) :=
    ⟨u₀⟩
  obtain ⟨u, hu_fix, _, _⟩ := hcontr.exists_fixedPoint u₀ (edist_ne_top _ _)
  exact ⟨u, hu_fix, fun v hv ↦
    (hcontr.fixedPoint_unique hv).trans (hcontr.fixedPoint_unique hu_fix).symm⟩

private lemma picard_integral_eq_of_isSolution {p q r M T : ℝ} (hT : 0 < T)
    {x : ℝ → Fin 3 → ℝ}
    (hx_mem : ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ glvBox M)
    (hx_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt x (glvField p q r (x t)) (Set.Icc 0 T) t)
    (u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ)) (hu_eq : ∀ t : Set.Icc (0 : ℝ) T, u t = x t.1)
    (t : Set.Icc (0 : ℝ) T) :
    u t = x 0 + ∫ τ in (0 : ℝ)..(t : ℝ), glvField p q r (u (Set.projIcc 0 T hT.le τ)) := by
  have hcont_field : ContinuousOn (Function.uncurry fun _ : ℝ ↦ glvField p q r)
      ((Set.Icc 0 T) ×ˢ glvBox M) :=
    ((differentiable_glvField p q r).continuous.comp continuous_snd).continuousOn
  have hsub : Set.uIcc (0 : ℝ) t.1 ⊆ Set.Icc 0 T := Set.uIcc_subset_Icc ⟨le_rfl, hT.le⟩ t.2
  have hpic := ODE.picard_eq_of_hasDerivAt
    (f := fun _ ↦ glvField p q r) (t₀ := 0) (t := t.1) (u := glvBox M)
    (hcont_field.mono (Set.prod_subset_prod_left hsub))
    (fun τ hτ ↦ (hx_deriv τ (hsub hτ)).mono hsub)
    (fun τ hτ ↦ hx_mem τ (hsub hτ))
  rw [ODE.picard_apply] at hpic
  have hcongr : ∫ τ in (0 : ℝ)..(t : ℝ), glvField p q r (x τ) =
      ∫ τ in (0 : ℝ)..(t : ℝ), glvField p q r (u (Set.projIcc 0 T hT.le τ)) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.projIcc_of_mem hT.le (hsub hτ), hu_eq ⟨τ, hsub hτ⟩]
  rw [hu_eq t, ← hcongr]
  exact hpic.symm

/-- Direct contraction uniqueness: when $T \cdot \mathrm{glvLipConst}(p, q, r, M) < 1$, any two
solutions of the 3D GLV ODE on $[0, T]$ staying inside `glvBox M` with the same initial value
coincide on $[0, T]$. -/
theorem eqOn_of_isSolution_glvBox_of_contraction {p q r M T : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M) (hT : 0 < T)
    (hK : T * glvLipConst p q r M < 1)
    {x y : ℝ → Fin 3 → ℝ}
    (hx_mem : ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ glvBox M)
    (hx_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt x (glvField p q r (x t)) (Set.Icc 0 T) t)
    (hy_mem : ∀ t ∈ Set.Icc (0 : ℝ) T, y t ∈ glvBox M)
    (hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt y (glvField p q r (y t)) (Set.Icc 0 T) t)
    (h0 : x 0 = y 0) :
    Set.EqOn x y (Set.Icc 0 T) := by
  let u : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) :=
    ⟨fun t ↦ x t.1, continuousOn_iff_continuous_domRestrict.mp
      (HasDerivWithinAt.continuousOn hx_deriv)⟩
  let v : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) :=
    ⟨fun t ↦ y t.1, continuousOn_iff_continuous_domRestrict.mp
      (HasDerivWithinAt.continuousOn hy_deriv)⟩
  have hK_nonneg : 0 ≤ T * glvLipConst p q r M := mul_nonneg hT.le (glvLipConst_pos hM.le).le
  have hdist : dist u v ≤ T * glvLipConst p q r M * dist u v := by
    rw [ContinuousMap.dist_le (mul_nonneg hK_nonneg dist_nonneg)]
    intro t
    rw [picard_integral_eq_of_isSolution hT hx_mem hx_deriv u (fun _ ↦ rfl) t,
      picard_integral_eq_of_isSolution hT hy_mem hy_deriv v (fun _ ↦ rfl) t, ← h0]
    exact dist_picardIntegral_le hp hq hr hM hT (x 0)
      (fun s ↦ hx_mem s.1 s.2) (fun s ↦ hy_mem s.1 s.2) t
  have huv : u = v := dist_le_zero.mp (by nlinarith [dist_nonneg (x := u) (y := v)])
  intro t ht
  exact congrArg (fun w : C(Set.Icc (0 : ℝ) T, Fin 3 → ℝ) ↦ w ⟨t, ht⟩) huv

/-- Unconditional uniqueness on $[0, T]$ for arbitrary $T > 0$ via Grönwall's inequality: any two
solutions of the 3D GLV ODE staying in `glvBox M` with the same initial condition coincide on
$[0, T]$. -/
theorem eqOn_of_isSolution_glvBox {p q r M T : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hM : 0 < M)
    {x y : ℝ → Fin 3 → ℝ}
    (hx_mem : ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ glvBox M)
    (hx_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt x (glvField p q r (x t)) (Set.Icc 0 T) t)
    (hy_mem : ∀ t ∈ Set.Icc (0 : ℝ) T, y t ∈ glvBox M)
    (hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt y (glvField p q r (y t)) (Set.Icc 0 T) t)
    (h0 : x 0 = y 0) :
    Set.EqOn x y (Set.Icc 0 T) := by
  have hmem_nhds : ∀ t ∈ Set.Ico (0 : ℝ) T, Set.Icc (0 : ℝ) T ∈ nhdsWithin t (Set.Ici t) :=
    fun t ht ↦ Filter.mem_of_superset (Ico_mem_nhdsGE ht.2) fun _ hs ↦ ⟨ht.1.trans hs.1, hs.2.le⟩
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ ↦ glvField p q r)
    (s := fun _ ↦ glvBox M)
    (K := Real.toNNReal (glvLipConst p q r M))
    (fun _ _ ↦ lipschitzOnWith_glvField_glvBox hp hq hr hM)
    (HasDerivWithinAt.continuousOn hx_deriv)
    (fun t ht ↦ (hx_deriv t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmem_nhds t ht))
    (fun t ht ↦ hx_mem t (Set.Ico_subset_Icc_self ht))
    (HasDerivWithinAt.continuousOn hy_deriv)
    (fun t ht ↦ (hy_deriv t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (hmem_nhds t ht))
    (fun t ht ↦ hy_mem t (Set.Ico_subset_Icc_self ht))
    h0

/-- Non-vacuity witness for the Picard contraction theorem at the benchmark chaotic parameters
$(p, q, r) = (2.9851, 3, 2)$ with $M = 2$, $x_0 = (1, 1, 1)$, and $T = 1 / 100$. -/
theorem contractingWith_picardOp_bench_witness :
    (1 / 100 : ℝ) * glvLipConst glvBenchP glvBenchQ glvBenchR 2 < 1 ∧
    ‖(![1, 1, 1] : Fin 3 → ℝ)‖ +
      (1 / 100 : ℝ) * glvSupBound glvBenchP glvBenchQ glvBenchR 2 ≤ 2 := by
  refine ⟨by rw [glvLipConst_def, glvBenchP_def, glvBenchQ_def, glvBenchR_def]; norm_num, ?_⟩
  have hx₀_norm : ‖(![1, 1, 1] : Fin 3 → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; fin_cases i <;> simp
  have hsup : glvSupBound glvBenchP glvBenchQ glvBenchR 2 ≤ 40 := by
    rw [glvSupBound_def, glvBenchP_def, glvBenchQ_def, glvBenchR_def]; norm_num
  linarith

end Papers.arxiv_2301_03557
