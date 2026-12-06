module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario V. Wüthrich, Johanna Ziegel,
   "Isotonic Recalibration under a Low Signal-to-Noise Ratio", arXiv:2301.02692 (v1),
   https://arxiv.org/abs/2301.02692v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02692.Defs
public import Papers.arxiv_2301_02692.IsotonicRecalibration
public import Papers.arxiv_2301_02692.PavaKKT
public import Papers.arxiv_2301_02692.SignalToNoise

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Formalizes genuine-carrier counterexamples and sharp repairs under standard Lean axioms for
compiled-source discrepancies in Wüthrich–Ziegel (`arXiv:2301.02692v1`, `Manuscript.tex`):

## Source correspondence

1. **`Manuscript.tex:257` (transposed matrix shape `A ∈ ℝ^{n × (n-1)}`)**: the printed matrix
   dimensions are transposed relative to `A *ᵥ μ ≥ 0` on `μ ∈ ℝ^n`. The sharp repair is
   `diffConstraintMatrix n : Matrix (Fin (n - 1)) (Fin n) ℝ` acting on `Fin n → ℝ`.
2. **`Manuscript.tex:274` (`Remark 2.2`, sign error in Bregman loss)**: the printed formula
   `L_φ(y, μ) = φ(y) - φ(μ) + φ'(μ)(y - μ)` has `+` in place of `-`, yielding
   `1 - y / μ - log (y / μ)` (`= -qlikeLoss y μ - 2 log (y / μ)`) for `φ(u) = -log u` and
   failing to be minimized by `isotoneLSE` for both QLIKE (`φ(u) = -log u`) and quadratic
   (`φ(u) = u ^ 2`) generators. The sharp repair is `bregmanSubgradLoss` (for general convex /
   strictly convex `φ` with arbitrary subgradient `φ'`, including unique-minimizer invariance)
   and `ProbabilityTheory.bregmanPointwiseLoss` in the differentiable case.
3. **`Manuscript.tex:463` (covariate-space step-function indexing and boundary gap)**: using
   right-endpoint slicing indices `i_k` in `[π(x_{i_k}), π(x_{i_{k+1}}))` misassigns
   in-sample predictions and leaves points outside `[π(x_{i_1}), π(x_{i_K}))` uncovered. The
   sharp repair is `isotonicStepExtension` and `covariatePartition`.
4. **`Manuscript.tex:1126` (`(A.1)`/`KKT1`, missing factor of `2`)**: the printed stationarity
   equation omits the factor of `2` in `∇_μ L(μ, η) = -2 W(y - μ) - Aᵀ η`. The sharp repair uses
   `hasFDerivAt_isotonicLagrangian` and dual-multiplier rescaling `η ↦ 2 • η`.
5. **`Manuscript.tex:373-377` (`Theorem 2.3` Part 2, implicit `2 ≤ n` guard)**: the literal
   theorem omits `n ≥ 2` even though its proof (`Manuscript.tex:1257`) uses `μ_2 - μ_1 > 0`
   and for `n ≤ 1` `StrictMono μ` holds vacuously while `K(Y_σ) ≡ n` is constant. The sharp
   repair requires `2 ≤ n` (`expected_complexityNumber_strictAnti`) or `∃ i j, μ i < μ j`
   (`expected_complexityNumber_strictAnti_of_exists_lt`).
-/

public section

namespace Papers.arxiv_2301_02692

open Function ProbabilityTheory
open scoped Matrix

/-! ### Erratum 1: Transposed constraint matrix dimensions -/

section MatrixDimensionErratum

/-- Literally printed `n × (n - 1)` matrix with entries `1_{i+1=j} - 1_{i=j}`. -/
@[nolint defsWithUnderscore]
def printedDiffConstraintMatrix (n : ℕ) : Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j ↦ (if i.1 + 1 = j.1 then 1 else 0) - (if i.1 = j.1 then 1 else 0)

theorem printedDiffConstraintMatrix_def (n : ℕ) :
    printedDiffConstraintMatrix n =
      Matrix.of fun i j ↦ (if i.1 + 1 = j.1 then 1 else 0) - (if i.1 = j.1 then 1 else 0) := by
  rfl

@[simp, grind =] theorem printedDiffConstraintMatrix_apply (n : ℕ) (i : Fin n)
    (j : Fin (n - 1)) :
    printedDiffConstraintMatrix n i j =
      (if i.1 + 1 = j.1 then 1 else 0) - (if i.1 = j.1 then 1 else 0) := by
  rfl

/-- At `n = 2`, `(2 : ℕ) ≠ 2 - 1` so `printedDiffConstraintMatrix 2 : Matrix (Fin 2) (Fin 1) ℝ`
maps `ℝ¹ → ℝ²` rather than `ℝ² → ℝ¹`, and its transpose drops the second coordinate of `Fin 2`.
-/
theorem printedDiffConstraintMatrix_fin_two_mismatch :
    (2 : ℕ) ≠ 2 - 1 ∧
      Fintype.card (Fin 2) ≠ Fintype.card (Fin (2 - 1)) ∧
      Matrix.mulVecLin (printedDiffConstraintMatrix 2) (![1] : Fin 1 → ℝ) = ![-1, 0] ∧
      ((printedDiffConstraintMatrix 2)ᵀ *ᵥ (![0, 1] : Fin 2 → ℝ)) 0 = 0 := by
  refine ⟨by omega, by simp, ?_, ?_⟩
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, printedDiffConstraintMatrix_apply]
  · simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, printedDiffConstraintMatrix_apply]

/-- Sharp repair for the constraint matrix: `diffConstraintMatrix n` has shape `(n - 1) × n`,
acts on `Fin n → ℝ`, characterizes `isotoneCone id`, and formulates isotonic least squares. -/
theorem diffConstraintMatrix_repair {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y μ : Fin n → ℝ) :
    (0 ≤ diffConstraintMatrix n *ᵥ μ ↔ μ ∈ isotoneCone (id : Fin n → Fin n)) ∧
      (μ = isotoneLSE (id : Fin n → Fin n) w y ↔ 0 ≤ diffConstraintMatrix n *ᵥ μ ∧
        IsMinOn (fun ν ↦ dotProduct (y - ν) (weightDiagMatrix w *ᵥ (y - ν)))
          {ν | 0 ≤ diffConstraintMatrix n *ᵥ ν} μ) :=
  ⟨diffConstraintMatrix_mulVec_nonneg_iff μ, eq_isotoneLSE_iff_quadForm_min hw y μ⟩

end MatrixDimensionErratum

/-! ### Erratum 2: Sign error in the Bregman loss formula -/

section BregmanSignErratum

/-- Literally printed Bregman formula with `+` instead of `-` before the derivative term. -/
@[nolint defsWithUnderscore]
noncomputable def printedBregmanLoss (φ : ℝ → ℝ) (y μ : ℝ) : ℝ :=
  φ y - φ μ + deriv φ μ * (y - μ)

theorem printedBregmanLoss_def (φ : ℝ → ℝ) (y μ : ℝ) :
    printedBregmanLoss φ y μ = φ y - φ μ + deriv φ μ * (y - μ) := by
  rfl

/-- Exact evaluation of `printedBregmanLoss` for the negative-logarithm generator on `(0, ∞)`:
it equals `1 - y / μ - Real.log (y / μ)`, which differs from `-qlikeLoss y μ` by
`-2 * Real.log (y / μ)`. -/
theorem printedBregmanLoss_neg_log_eq {y μ : ℝ} (hy : 0 < y) (hμ : 0 < μ) :
    printedBregmanLoss (fun u : ℝ ↦ -Real.log u) y μ = 1 - y / μ - Real.log (y / μ) ∧
      printedBregmanLoss (fun u : ℝ ↦ -Real.log u) y μ =
        -qlikeLoss y μ - 2 * Real.log (y / μ) := by
  have hderiv : deriv (fun u : ℝ ↦ -Real.log u) μ = -μ⁻¹ :=
    (Real.hasDerivAt_log hμ.ne').neg.deriv
  rw [printedBregmanLoss_def, qlikeLoss_def, hderiv, Real.log_div hy.ne' hμ.ne']
  constructor <;> field_simp [hμ.ne'] <;> ring

/-- Concrete two-point QLIKE counterexample on `Fin 2`: with `w = ![1, 1]`, `y = ![4, 1]`, and
positive isotonic competitor `g = ![2, 3]`, `isotoneLSE id w y = ![5 / 2, 5 / 2]` attains
strictly larger `printedBregmanLoss` than `g`. -/
theorem qlike_counterexample_printedBregmanLoss_benchmark :
    let w : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![4, 1]
    let g : Fin 2 → ℝ := ![2, 3]
    (∀ j, 0 < w j) ∧ (∀ j, 0 < y j) ∧ (∀ j, 0 < g j) ∧
      g ∈ isotoneCone (id : Fin 2 → Fin 2) ∧
      isotoneLSE (id : Fin 2 → Fin 2) w y = ![5 / 2, 5 / 2] ∧
      ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ -Real.log u) (y j) (g j) <
        ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ -Real.log u) (y j)
          (isotoneLSE (id : Fin 2 → Fin 2) w y j) := by
  intro w y g
  have hw : ∀ j, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hy : ∀ j, 0 < y j := fun j ↦ by fin_cases j <;> norm_num [y]
  have hg_pos : ∀ j, 0 < g j := fun j ↦ by fin_cases j <;> norm_num [g]
  have hg_cone : g ∈ isotoneCone (id : Fin 2 → Fin 2) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [g]
  have hlse : isotoneLSE (id : Fin 2 → Fin 2) w y = ![5 / 2, 5 / 2] := by
    have hpool := isotoneLSE_fin_two_of_ge (x := (id : Fin 2 → Fin 2)) (by decide : (0 : Fin 2) ≤ 1)
      hw (by norm_num [y] : y 1 ≤ y 0)
    rw [hpool]
    ext j
    fin_cases j <;> norm_num [w, y]
  have hlog : (0 : ℝ) < Real.log (25 / 24) := Real.log_pos (by norm_num)
  have h_lhs : ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ -Real.log u) (y j) (g j) =
      -1 / 3 - Real.log (2 / 3) := by
    rw [Fin.sum_univ_two]
    have h0 := (printedBregmanLoss_neg_log_eq (by norm_num [y] : (0 : ℝ) < y 0)
      (by norm_num [g] : (0 : ℝ) < g 0)).1
    have h1 := (printedBregmanLoss_neg_log_eq (by norm_num [y] : (0 : ℝ) < y 1)
      (by norm_num [g] : (0 : ℝ) < g 1)).1
    simp only [w, y, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul] at h0 h1 ⊢
    rw [h0, h1]
    have hmul : Real.log ((4 : ℝ) / 2) + Real.log ((1 : ℝ) / 3) = Real.log (2 / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have h_rhs : ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ -Real.log u) (y j)
        (isotoneLSE (id : Fin 2 → Fin 2) w y j) =
      -Real.log (16 / 25) := by
    rw [hlse, Fin.sum_univ_two]
    have h0 := (printedBregmanLoss_neg_log_eq (by norm_num [y] : (0 : ℝ) < y 0)
      (by norm_num : (0 : ℝ) < 5 / 2)).1
    have h1 := (printedBregmanLoss_neg_log_eq (by norm_num [y] : (0 : ℝ) < y 1)
      (by norm_num : (0 : ℝ) < 5 / 2)).1
    simp only [w, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul] at h0 h1 ⊢
    rw [h0, h1]
    have hmul : Real.log ((4 : ℝ) / (5 / 2)) + Real.log ((1 : ℝ) / (5 / 2)) =
        Real.log (16 / 25) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hlog_div : Real.log (2 / 3) - Real.log (16 / 25) = Real.log (25 / 24) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hw, hy, hg_pos, hg_cone, hlse, ?_⟩
  rw [h_lhs, h_rhs]
  linarith

/-- Existence of a strictly positive isotonic counterexample showing that `isotoneLSE` fails
to minimize `printedBregmanLoss` for `φ(u) = -Real.log u`. -/
theorem exists_qlike_counterexample_printedBregmanLoss :
    ∃ (w y g : Fin 2 → ℝ), (∀ j, 0 < w j) ∧ (∀ j, 0 < y j) ∧ (∀ j, 0 < g j) ∧
      g ∈ isotoneCone (id : Fin 2 → Fin 2) ∧
      ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ -Real.log u) (y j) (g j) <
        ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ -Real.log u) (y j)
          (isotoneLSE (id : Fin 2 → Fin 2) w y j) :=
  let ⟨hw, hy, hg_pos, hg_cone, _, hlt⟩ := qlike_counterexample_printedBregmanLoss_benchmark
  ⟨![1, 1], ![4, 1], ![2, 3], hw, hy, hg_pos, hg_cone, hlt⟩

private lemma printedBregmanLoss_sq_eq (y μ : ℝ) :
    printedBregmanLoss (fun u : ℝ ↦ u ^ 2) y μ = y ^ 2 - μ ^ 2 + 2 * μ * (y - μ) := by
  have hderiv : deriv (fun u : ℝ ↦ u ^ 2) μ = 2 * μ := by simp
  rw [printedBregmanLoss_def, hderiv]

/-- Concrete quadratic counterexample on `Fin 2`: with `w = ![1, 1]`, `y = ![0, 1]`, and
`g = ![0, 2]`, `isotoneLSE id w y = y` has zero `printedBregmanLoss`, whereas `g` achieves
strictly negative loss `-7`. -/
theorem sq_counterexample_printedBregmanLoss_benchmark :
    let w : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![0, 1]
    let g : Fin 2 → ℝ := ![0, 2]
    (∀ j, 0 < w j) ∧
      g ∈ isotoneCone (id : Fin 2 → Fin 2) ∧
      isotoneLSE (id : Fin 2 → Fin 2) w y = y ∧
      ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ u ^ 2) (y j) (g j) = -7 ∧
      ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ u ^ 2) (y j)
        (isotoneLSE (id : Fin 2 → Fin 2) w y j) = 0 ∧
      ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ u ^ 2) (y j) (g j) <
        ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ u ^ 2) (y j)
          (isotoneLSE (id : Fin 2 → Fin 2) w y j) := by
  intro w y g
  have hw : ∀ j, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hy_cone : y ∈ isotoneCone (id : Fin 2 → Fin 2) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [y]
  have hg_cone : g ∈ isotoneCone (id : Fin 2 → Fin 2) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [g]
  have hlse : isotoneLSE (id : Fin 2 → Fin 2) w y = y := by
    rw [isotoneLSE_eq_antitoneLSE_toDual]
    exact antitoneLSE_eq_self_of_mem hw fun i j hij ↦ hy_cone hij
  have hg_val : ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ u ^ 2) (y j) (g j) = -7 := by
    simp only [Fin.sum_univ_two, printedBregmanLoss_sq_eq, w, y, g]
    norm_num
  have hlse_val : ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ u ^ 2) (y j)
      (isotoneLSE (id : Fin 2 → Fin 2) w y j) = 0 := by
    rw [hlse]
    simp only [Fin.sum_univ_two, printedBregmanLoss_sq_eq, w, y]
    norm_num
  refine ⟨hw, hg_cone, hlse, hg_val, hlse_val, ?_⟩
  linarith

/-- Existence of an isotonic counterexample showing that `isotoneLSE` fails to minimize
`printedBregmanLoss` for the quadratic generator `φ(u) = u ^ 2`. -/
theorem exists_sq_counterexample_printedBregmanLoss :
    ∃ (w y g : Fin 2 → ℝ), (∀ j, 0 < w j) ∧
      g ∈ isotoneCone (id : Fin 2 → Fin 2) ∧
      ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ u ^ 2) (y j) (g j) <
        ∑ j, w j * printedBregmanLoss (fun u : ℝ ↦ u ^ 2) (y j)
          (isotoneLSE (id : Fin 2 → Fin 2) w y j) :=
  let ⟨hw, hg_cone, _, _, _, hlt⟩ := sq_counterexample_printedBregmanLoss_benchmark
  ⟨![1, 1], ![0, 1], ![0, 2], hw, hg_cone, hlt⟩

/-- Sharp repair for the Bregman loss formula: with the minus sign in
`bregmanPointwiseLoss φ y μ = φ y - φ μ - deriv φ μ * (y - μ)`, `isotoneLSE` minimizes the
weighted Bregman divergence over every convex differentiable generator. -/
theorem bregmanPointwiseLoss_repair {ι X : Type*} [Fintype ι] [LE X]
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ) (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    {x : ι → X} {w z g : ι → ℝ} (hw : ∀ j, 0 < w j) (hz : ∀ j, z j ∈ s)
    (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone x) :
    ∑ j, w j * bregmanPointwiseLoss φ (z j) (isotoneLSE x w z j) ≤
      ∑ j, w j * bregmanPointwiseLoss φ (z j) (g j) :=
  bregmanPointwiseLoss_isotoneLSE_le hφ hdiff hw hz hg_mem hg

/-- Sharp strict-convexity uniqueness repair for differentiable Bregman generators: any
isotonic competitor achieving loss at most `isotoneLSE x w z` coincides with it. -/
theorem bregmanPointwiseLoss_uniqueness_repair {ι X : Type*} [Fintype ι] [LE X]
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u) {x : ι → X} {w z g : ι → ℝ}
    (hw : ∀ j, 0 < w j) (hz : ∀ j, z j ∈ s) (hg_mem : ∀ j, g j ∈ s)
    (hg : g ∈ isotoneCone x)
    (hle : ∑ j, w j * bregmanPointwiseLoss φ (z j) (g j) ≤
      ∑ j, w j * bregmanPointwiseLoss φ (z j) (isotoneLSE x w z j)) :
    g = isotoneLSE x w z :=
  eq_isotoneLSE_of_bregmanPointwiseLoss_le hφ hdiff hw hz hg_mem hg hle

/-- Sharp general subgradient repair for `Remark 2.2` (`Manuscript.tex:273-275`): with the
minus sign in `bregmanSubgradLoss`, for any strictly convex `φ` on `s` with arbitrary subgradient
`φ'`, `isotoneLSE x w z` minimizes the weighted Bregman loss and is the unique optimal solution. -/
theorem bregmanSubgradLoss_repair {ι X : Type*} [Fintype ι] [LE X]
    {s : Set ℝ} {φ φ' : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {x : ι → X} {w z μ : ι → ℝ} (hw : ∀ j, 0 < w j) (hz : ∀ j, z j ∈ s) :
    (∀ g, (∀ j, g j ∈ s) → g ∈ isotoneCone x →
      ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (isotoneLSE x w z j) ≤
        ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (g j)) ∧
      ((μ ∈ isotoneCone x ∧ (∀ j, μ j ∈ s) ∧
          IsMinOn (fun g ↦ ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (g j))
            {g ∈ isotoneCone x | ∀ j, g j ∈ s} μ) ↔
        μ = isotoneLSE x w z) :=
  ⟨fun _ hg_mem hg ↦ bregmanSubgradLoss_isotoneLSE_le hφ.convexOn hsub hw hz hg_mem hg,
    isMinOn_bregmanSubgradLoss_iff hφ hsub hw hz⟩

/-- Sharp QLIKE specialization of the Bregman repair via
`ProbabilityTheory.qlikeLoss_isotoneLSE_le`. -/
theorem qlikeLoss_repair {ι X : Type*} [Fintype ι] [LE X] {x : ι → X} {w z g : ι → ℝ}
    (hw : ∀ j, 0 < w j) (hz : ∀ j, 0 < z j) (hg_pos : ∀ j, 0 < g j)
    (hg : g ∈ isotoneCone x) :
    ∑ j, w j * qlikeLoss (z j) (isotoneLSE x w z j) ≤
      ∑ j, w j * qlikeLoss (z j) (g j) :=
  qlikeLoss_isotoneLSE_le hw hz hg_pos hg

/-- Sharp QLIKE uniqueness repair via `ProbabilityTheory.eq_isotoneLSE_of_qlikeLoss_le`. -/
theorem qlikeLoss_uniqueness_repair {ι X : Type*} [Fintype ι] [LE X] {x : ι → X} {w z g : ι → ℝ}
    (hw : ∀ j, 0 < w j) (hz : ∀ j, 0 < z j) (hg_pos : ∀ j, 0 < g j)
    (hg : g ∈ isotoneCone x)
    (hle : ∑ j, w j * qlikeLoss (z j) (g j) ≤
      ∑ j, w j * qlikeLoss (z j) (isotoneLSE x w z j)) :
    g = isotoneLSE x w z :=
  eq_isotoneLSE_of_qlikeLoss_le hw hz hg_pos hg hle

end BregmanSignErratum

/-! ### Erratum 3: Covariate-space step-function indexing and boundary gap -/

section StepExtensionErratum

/-- Zero-based last sample index `blockRight w y k - 1` of the `k`-th PAVA block, corresponding
to the `1`-based slicing point `i_{k+1}`. -/
@[nolint defsWithUnderscore]
noncomputable def blockLastIndex {n : ℕ} (w y : Fin n → ℝ)
    (k : Fin (complexityNumber w y)) : Fin n :=
  ⟨blockRight w y k - 1,
    by have := blockLeft_lt_blockRight w y k; have := blockRight_le w y k; omega⟩

theorem blockLastIndex_def {n : ℕ} (w y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    blockLastIndex w y k = ⟨blockRight w y k - 1,
      by have := blockLeft_lt_blockRight w y k; have := blockRight_le w y k; omega⟩ := by
  rfl

@[simp, grind =] theorem blockLastIndex_val {n : ℕ} (w y : Fin n → ℝ)
    (k : Fin (complexityNumber w y)) :
    (blockLastIndex w y k).1 = blockRight w y k - 1 := by
  rfl

/-- Printed half-open covariate interval `π (x (iPts k)) ≤ π ξ < π (x (iPts (k + 1)))` for an
adjacent pair of block right-endpoint sample indices. -/
@[nolint defsWithUnderscore]
def printedStepInterval {n K : ℕ} {χ : Type*} (x : Fin n → χ) (π : χ → ℝ)
    (iPts : Fin K → Fin n) (k : Fin (K - 1)) (ξ : χ) : Prop :=
  π (x (iPts ⟨k.1, by omega⟩)) ≤ π ξ ∧ π ξ < π (x (iPts ⟨k.1 + 1, by omega⟩))

theorem printedStepInterval_def {n K : ℕ} {χ : Type*} (x : Fin n → χ) (π : χ → ℝ)
    (iPts : Fin K → Fin n) (k : Fin (K - 1)) (ξ : χ) :
    printedStepInterval x π iPts k ξ ↔
      π (x (iPts ⟨k.1, by omega⟩)) ≤ π ξ ∧ π ξ < π (x (iPts ⟨k.1 + 1, by omega⟩)) := by
  rfl

private theorem pava_fin_three_erratum_stack :
    isotoneStandardPavaStack (![1, 1, 1] : Fin 3 → ℝ) ![0, 3, 1] =
      [⟨0, 1, 1, 0⟩, ⟨1, 3, 2, 2⟩] := by
  let w : Fin 3 → ℝ := ![1, 1, 1]
  let y : Fin 3 → ℝ := ![0, 3, 1]
  have hs : singletonPavaBlocks w (-y) =
      [⟨0, 1, 1, 0⟩, ⟨1, 2, 1, -3⟩, ⟨2, 3, 1, -1⟩] := by
    rw [singletonPavaBlocks_def]
    simp [List.finRange_succ, w, y]
  have h1 : pavaPushBlock [⟨0, 1, 1, 0⟩] ⟨1, 2, 1, -3⟩ =
      [⟨0, 1, 1, 0⟩, ⟨1, 2, 1, -3⟩] := by
    rw [pavaPushBlock_def, List.reverse_singleton, pavaPoolRev_cons]
    split_ifs with h
    · exfalso; norm_num at h
    · simp
  have h2 : pavaPushBlock [⟨0, 1, 1, 0⟩, ⟨1, 2, 1, -3⟩] ⟨2, 3, 1, -1⟩ =
      [⟨0, 1, 1, 0⟩, ⟨1, 3, 2, -2⟩] := by
    rw [pavaPushBlock_def]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    rw [pavaPoolRev_cons]
    split_ifs with h2a
    · rw [pavaPoolRev_cons]
      split_ifs with h2b
      · exfalso; simp [PavaBlock.merge_mean] at h2b; norm_num at h2b
      · rw [List.reverse_cons, List.reverse_singleton, PavaBlock.merge_def]
        norm_num
    · exfalso; norm_num at h2a
  have hstd : standardPavaStack w (-y) = [⟨0, 1, 1, 0⟩, ⟨1, 3, 2, -2⟩] := by
    rw [standardPavaStack_def, hs, pavaRunBlocks_def, List.foldl_cons, List.foldl_cons,
      List.foldl_cons, List.foldl_nil, pavaPushBlock_nil, h1, h2]
  rw [isotoneStandardPavaStack_eq_map_negMean, hstd]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨by ext <;> simp, by ext <;> simp⟩

private lemma fin_three_erratum_blocks :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let y : Fin 3 → ℝ := ![0, 3, 1]
    complexityNumber w y = 2 ∧
      isotoneLSE (id : Fin 3 → Fin 3) w y = ![0, 2, 2] ∧
      (∀ hk0 : 0 < complexityNumber w y, blockLeft w y ⟨0, hk0⟩ = 0) ∧
      (∀ hk1 : 1 < complexityNumber w y, blockLeft w y ⟨1, hk1⟩ = 1) ∧
      (∀ hk0 : 0 < complexityNumber w y, blockRight w y ⟨0, hk0⟩ = 1) ∧
      (∀ hk1 : 1 < complexityNumber w y, blockRight w y ⟨1, hk1⟩ = 3) ∧
      (∀ hk0 : 0 < complexityNumber w y, blockMean w y ⟨0, hk0⟩ = 0) ∧
      (∀ hk1 : 1 < complexityNumber w y, blockMean w y ⟨1, hk1⟩ = 2) := by
  intro w y
  have hstk : isotoneStandardPavaStack w y = [⟨0, 1, 1, 0⟩, ⟨1, 3, 2, 2⟩] :=
    pava_fin_three_erratum_stack
  have hK : complexityNumber w y = 2 := by rw [complexityNumber_def, hstk]; rfl
  have hw : ∀ j, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hlse : isotoneLSE (id : Fin 3 → Fin 3) w y = ![0, 2, 2] := by
    rw [← isotoneStandardPava_eq_isotoneLSE hw, ← pavaEvalStack_isotoneStandardPavaStack, hstk]
    ext j
    fin_cases j <;> simp [pavaEvalStack_cons]
  refine ⟨hK, hlse, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    simp [blockLeft_def, blockRight_def, blockMean_def, hstk]

/-- Counterexample on `n = 3` (`x = ![1, 2, 3]`, `π = id`, `w = ![1, 1, 1]`, `y = ![0, 3, 1]`):
`isotoneLSE id w y = ![0, 2, 2]` with `complexityNumber w y = 2` and 0-based block right
endpoints `0` and `2`, yet (a) `x 1 = 2` lies in the printed interval `[x 0, x 2) = [1, 3)`
which assigns `0 ≠ 2 = isotoneLSE id w y 1`, and (b) `0 < x 0` and `x 2 = 3` fail every valid
printed interval. -/
theorem printedStepInterval_counterexample :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let y : Fin 3 → ℝ := ![0, 3, 1]
    let x : Fin 3 → ℝ := ![1, 2, 3]
    complexityNumber w y = 2 ∧
      isotoneLSE (id : Fin 3 → Fin 3) w y = ![0, 2, 2] ∧
      (∀ (hk0 : 0 < complexityNumber w y) (hk1 : 1 < complexityNumber w y),
        blockLastIndex w y ⟨0, hk0⟩ = 0 ∧ blockLastIndex w y ⟨1, hk1⟩ = 2) ∧
      (∃ (k : Fin (complexityNumber w y - 1)),
        printedStepInterval x id (blockLastIndex w y) k (x 1) ∧
        isotoneLSE (id : Fin 3 → Fin 3) w y (blockLastIndex w y ⟨k.1, by omega⟩) ≠
          isotoneLSE (id : Fin 3 → Fin 3) w y 1) ∧
      (¬ ∃ k : Fin (complexityNumber w y - 1),
        printedStepInterval x id (blockLastIndex w y) k (0 : ℝ)) ∧
      (¬ ∃ k : Fin (complexityNumber w y - 1),
        printedStepInterval x id (blockLastIndex w y) k (x 2)) := by
  intro w y x
  obtain ⟨hK, hlse, _, _, hr0, hr1, _, _⟩ := fin_three_erratum_blocks
  have hlast0 : ∀ hk0 : 0 < complexityNumber w y, blockLastIndex w y ⟨0, hk0⟩ = 0 := fun hk0 ↦ by
    ext; dsimp only [w, y]; rw [blockLastIndex_val, hr0 hk0]; norm_num
  have hlast1 : ∀ hk1 : 1 < complexityNumber w y, blockLastIndex w y ⟨1, hk1⟩ = 2 := fun hk1 ↦ by
    ext; dsimp only [w, y]; rw [blockLastIndex_val, hr1 hk1]; norm_num
  let k0 : Fin (complexityNumber w y - 1) := ⟨0, by rw [hK]; norm_num⟩
  refine ⟨hK, hlse, fun hk0 hk1 ↦ ⟨hlast0 hk0, hlast1 hk1⟩, ⟨k0, ?_, ?_⟩, ?_, ?_⟩
  · rw [printedStepInterval_def, hlast0, hlast1]
    norm_num [x]
  · rw [hlast0, hlse]
    norm_num
  · rintro ⟨k, hk⟩
    have hk_lt : k.1 < 2 - 1 := hK ▸ k.isLt
    have hk_eq : k.1 = 0 := by omega
    rw [printedStepInterval_def] at hk
    have h0' := hlast0 (by rw [hK]; norm_num)
    have h1' := hlast1 (by rw [hK]; norm_num)
    have hA : (⟨k.1, by omega⟩ : Fin (complexityNumber w y)) = ⟨0, by rw [hK]; norm_num⟩ :=
      Fin.ext hk_eq
    have hB : (⟨k.1 + 1, by omega⟩ : Fin (complexityNumber w y)) = ⟨1, by rw [hK]; norm_num⟩ :=
      Fin.ext (by simp [hk_eq])
    rw [hA, hB, h0', h1'] at hk
    norm_num [x] at hk
  · rintro ⟨k, hk⟩
    have hk_lt : k.1 < 2 - 1 := hK ▸ k.isLt
    have hk_eq : k.1 = 0 := by omega
    rw [printedStepInterval_def] at hk
    have h0' := hlast0 (by rw [hK]; norm_num)
    have h1' := hlast1 (by rw [hK]; norm_num)
    have hA : (⟨k.1, by omega⟩ : Fin (complexityNumber w y)) = ⟨0, by rw [hK]; norm_num⟩ :=
      Fin.ext hk_eq
    have hB : (⟨k.1 + 1, by omega⟩ : Fin (complexityNumber w y)) = ⟨1, by rw [hK]; norm_num⟩ :=
      Fin.ext (by simp [hk_eq])
    rw [hA, hB, h0', h1'] at hk
    norm_num [x] at hk

/-- Sharp repair for the covariate-space step extension: `isotonicStepExtension` matches
`isotoneLSE id w y` on every sample point and `covariatePartition` forms a nonempty disjoint
covering of the entire covariate space. -/
theorem isotonicStepExtension_covariatePartition_repair {n : ℕ} {χ : Type*} (hn : 0 < n)
    {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) {x : Fin n → χ} {π : χ → ℝ} (hs : StrictMono (π ∘ x))
    (y : Fin n → ℝ) :
    (∀ j : Fin n, isotonicStepExtension w x π y (x j) = isotoneLSE (id : Fin n → Fin n) w y j) ∧
      (⋃ k, covariatePartition w x π y k) = Set.univ ∧
      Pairwise (Disjoint on covariatePartition w x π y) ∧
      (∀ k, (covariatePartition w x π y k).Nonempty) :=
  ⟨isotonicStepExtension_sample_eq hw hs y, covariatePartition_iUnion hn hw x π y,
    covariatePartition_pairwiseDisjoint hw x π y, covariatePartition_nonempty hw hs y⟩

/-- Explicit evaluation of `isotonicStepExtension` on the `n = 3` counterexample, verifying exact
sample agreement and well-defined values at `0` and `x 2 = 3`. -/
theorem isotonicStepExtension_fin_three_repair_values :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let y : Fin 3 → ℝ := ![0, 3, 1]
    let x : Fin 3 → ℝ := ![1, 2, 3]
    (∀ j : Fin 3, isotonicStepExtension w x id y (x j) = isotoneLSE (id : Fin 3 → Fin 3) w y j) ∧
      isotonicStepExtension w x id y 0 = 0 ∧
      isotonicStepExtension w x id y (x 1) = 2 ∧
      isotonicStepExtension w x id y (x 2) = 2 := by
  intro w y x
  have hw : ∀ j, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hs : StrictMono (id ∘ x) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [x]
  obtain ⟨hK, hlse, _, hbl1, _, _, hm0, _⟩ := fin_three_erratum_blocks
  have hsamp := isotonicStepExtension_sample_eq hw hs y
  have h1 : (1 : ℕ) < complexityNumber w y := by rw [hK]; norm_num
  have h0_val : isotonicStepExtension w x id y 0 = 0 := by
    have hidx : (⟨blockLeft w y ⟨1, h1⟩, blockLeft_lt w y ⟨1, h1⟩⟩ : Fin 3) = 1 :=
      Fin.ext (hbl1 h1)
    have hlt : (id : ℝ → ℝ) 0 < id (x ⟨blockLeft w y ⟨1, h1⟩, blockLeft_lt w y ⟨1, h1⟩⟩) := by
      rw [hidx]; norm_num [x]
    exact (isotonicStepExtension_of_lt_second hw hs.monotone y h1 hlt).trans
      (hm0 (lt_trans Nat.zero_lt_one h1))
  refine ⟨hsamp, h0_val, ?_, ?_⟩
  · rw [hsamp 1, hlse]; norm_num
  · rw [hsamp 2, hlse]; norm_num

end StepExtensionErratum

/-! ### Erratum 4: Missing factor of `2` in the Lagrangian stationarity condition -/

section KKT1GradientErratum

/-- Literally printed Lagrangian stationarity residual omitting the factor of `2`. -/
@[nolint defsWithUnderscore]
def printedKKT1Residual {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) : Fin n → ℝ :=
  -(weightDiagMatrix w *ᵥ (y - μ)) - (diffConstraintMatrix n)ᵀ *ᵥ η

theorem printedKKT1Residual_def {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) :
    printedKKT1Residual w y μ η =
      -(weightDiagMatrix w *ᵥ (y - μ)) - (diffConstraintMatrix n)ᵀ *ᵥ η := by
  rfl

@[simp, grind =] theorem printedKKT1Residual_apply {n : ℕ} (w y μ : Fin n → ℝ)
    (η : Fin (n - 1) → ℝ) (j : Fin n) :
    printedKKT1Residual w y μ η j =
      -((weightDiagMatrix w *ᵥ (y - μ)) j) - ((diffConstraintMatrix n)ᵀ *ᵥ η) j := by
  rfl

/-- Counterexample on `n = 2` (`w = ![1, 1]`, `y = ![2, 0]`, `μ = ![1, 1] = isotoneLSE id w y`,
`η = ![1]`): `printedKKT1Residual w y μ η = 0`, yet the actual derivative of
`μ' ↦ isotonicLagrangian w y μ' η` at `μ` is `![-1, 1] ≠ 0`, taking value `-1 ≠ 0` on
`Pi.single 0 1`, whereas rescaling to `η' = ![2]` makes the Fréchet derivative vanish. -/
theorem kkt1_counterexample :
    let w : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := ![2, 0]
    let μ : Fin 2 → ℝ := ![1, 1]
    let η : Fin 1 → ℝ := ![1]
    let η' : Fin 1 → ℝ := ![2]
    μ = isotoneLSE (id : Fin 2 → Fin 2) w y ∧
      printedKKT1Residual w y μ η = 0 ∧
      (-2 : ℝ) • (weightDiagMatrix w *ᵥ (y - μ)) - (diffConstraintMatrix 2)ᵀ *ᵥ η = ![-1, 1] ∧
      fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' η) μ (Pi.single 0 1) = -1 ∧
      fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' η) μ (Pi.single 0 1) ≠ 0 ∧
      fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' η) μ ≠ 0 ∧
      fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' η') μ = 0 := by
  intro w y μ η η'
  have hw : ∀ j, 0 < w j := fun j ↦ by fin_cases j <;> norm_num [w]
  have hlse : μ = isotoneLSE (id : Fin 2 → Fin 2) w y := by
    have hpool := isotoneLSE_fin_two_of_ge (x := (id : Fin 2 → Fin 2)) (by decide : (0 : Fin 2) ≤ 1)
      hw (by norm_num [y] : y 1 ≤ y 0)
    rw [hpool]
    ext j
    fin_cases j <;> norm_num [w, y, μ]
  have hres : printedKKT1Residual w y μ η = 0 := by
    ext j
    rw [printedKKT1Residual_apply, weightDiagMatrix_mulVec_apply,
      diffConstraintMatrix_transpose_mulVec_apply]
    fin_cases j <;> simp [w, y, μ, η]; norm_num
  have hgrad : (-2 : ℝ) • (weightDiagMatrix w *ᵥ (y - μ)) - (diffConstraintMatrix 2)ᵀ *ᵥ η =
      ![-1, 1] := by
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [weightDiagMatrix_mulVec_apply, diffConstraintMatrix_transpose_mulVec_apply]
    fin_cases j
    · simp [w, y, μ, η]; norm_num
    · simp [w, y, μ, η]; norm_num
  have hfderiv : fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' η) μ (Pi.single 0 1) = -1 := by
    rw [fderiv_isotonicLagrangian, hgrad, dotProductCLM_apply, dotProduct_single, mul_one]
    norm_num
  have hne_apply : fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' η) μ (Pi.single 0 1) ≠ 0 := by
    rw [hfderiv]; norm_num
  have hne_fderiv : fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' η) μ ≠ 0 := by
    intro h0
    have := DFunLike.congr_fun h0 (Pi.single 0 1)
    simp only [zero_apply] at this
    exact hne_apply this
  have hfderiv' : fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' η') μ = 0 := by
    have hsmul : η' = (2 : ℝ) • η := by
      ext i; fin_cases i; norm_num [η, η']
    rw [hsmul, ← neg_weightDiagMatrix_sub_transpose_eq_zero_iff_fderiv]
    exact hres
  exact ⟨hlse, hres, hgrad, hfderiv, hne_apply, hne_fderiv, hfderiv'⟩

/-- Sharp repair for the Lagrangian stationarity condition: the true Fréchet derivative of
`μ' ↦ L(μ', η)` has gradient `-2 • (W *ᵥ (y - μ)) - Aᵀ *ᵥ η`, and rescaling `η ↦ 2 • η` makes
the printed stationarity residual vanish iff `fderiv ℝ (L(·, 2 • η)) μ = 0` while preserving
dual nonnegativity and complementary slackness. -/
theorem kkt1_sharp_repair {n : ℕ} (w y μ : Fin n → ℝ) (η : Fin (n - 1) → ℝ) :
    fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' η) μ =
        dotProductCLM ((-2 : ℝ) • (weightDiagMatrix w *ᵥ (y - μ)) -
          (diffConstraintMatrix n)ᵀ *ᵥ η) ∧
      ((weightDiagMatrix w *ᵥ (y - μ)) + (diffConstraintMatrix n)ᵀ *ᵥ η = 0 ↔
        fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' ((2 : ℝ) • η)) μ = 0) ∧
      (printedKKT1Residual w y μ η = 0 ↔
        fderiv ℝ (fun μ' ↦ isotonicLagrangian w y μ' ((2 : ℝ) • η)) μ = 0) ∧
      ((∀ i : Fin (n - 1), 0 ≤ η i) ↔ ∀ i : Fin (n - 1), 0 ≤ ((2 : ℝ) • η) i) ∧
      ((∀ i : Fin (n - 1), η i * (μ ⟨i.1, by omega⟩ - μ ⟨i.1 + 1, by omega⟩) = 0) ↔
        ∀ i : Fin (n - 1),
          ((2 : ℝ) • η) i * (μ ⟨i.1, by omega⟩ - μ ⟨i.1 + 1, by omega⟩) = 0) :=
  ⟨fderiv_isotonicLagrangian w y μ η,
    weightDiagMatrix_add_transpose_eq_zero_iff_fderiv w y μ η,
    neg_weightDiagMatrix_sub_transpose_eq_zero_iff_fderiv w y μ η,
    ⟨fun h i ↦ by simp [h i], fun h i ↦ by have hi := h i; simp at hi; linarith⟩,
    ⟨fun h i ↦ by simp [mul_assoc, h i], fun h i ↦ by
      have hi := h i; simp only [Pi.smul_apply, smul_eq_mul] at hi; linarith⟩⟩

end KKT1GradientErratum

/-! ### Discrepancy 5: Implicit `2 ≤ n` domain guard in Theorem 2.3 Part 2 -/

section Theorem23SizeGuardErratum

/-- Whenever `n ≤ 1`, `complexityNumber` equals `n` identically, so the expected complexity
`E[K(Y_σ)]` is constant in `σ` regardless of `w`, `μ`, or the noise distribution. -/
theorem expected_complexityNumber_eq_const_of_le_one {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ} (hn : n ≤ 1) (w μ : Fin n → ℝ) (ε : Ω → Fin n → ℝ)
    (σ : ℝ) :
    ∫ ω, (complexityNumber w (locationScaleY μ (ε ω) σ) : ℝ) ∂P =
      (n : ℝ) * (P Set.univ).toReal := by
  have hconst : ∀ ω : Ω, complexityNumber w (locationScaleY μ (ε ω) σ) = n := fun ω ↦ by
    have hle := complexityNumber_le w (locationScaleY μ (ε ω) σ)
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · omega
    · have hpos := complexityNumber_pos hn_pos w (locationScaleY μ (ε ω) σ)
      omega
  simp_rw [hconst, MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.measureReal_def]
  ring

/-- Counterexample at `n = 1`: with `P = stdGaussianProductMeasure 1`, `w = ![1]`, `μ = ![0]`,
and `ε = id`, all literal hypotheses of `Theorem 2.3` (`Manuscript.tex:373-377`) hold
(`StrictMono μ` vacuously, full-support Gaussian noise on `ℝ¹`), yet `σ ↦ E[K(Y_σ)]` is
identically `1` and therefore not strictly decreasing on `(0, ∞)`. -/
theorem theorem23_le_one_counterexample :
    let P := stdGaussianProductMeasure 1
    let w : Fin 1 → ℝ := ![1]
    let μ : Fin 1 → ℝ := ![0]
    MeasureTheory.IsProbabilityMeasure P ∧
      (∀ j : Fin 1, 0 < w j) ∧
      StrictMono μ ∧
      Measurable (id : (Fin 1 → ℝ) → Fin 1 → ℝ) ∧
      (P.map id).IsOpenPosMeasure ∧
      ¬ StrictAntiOn
          (fun σ ↦ ∫ ω : Fin 1 → ℝ, (complexityNumber w (locationScaleY μ ω σ) : ℝ) ∂P)
          (Set.Ioi 0) := by
  intro P w μ
  have hprob : MeasureTheory.IsProbabilityMeasure P :=
    isProbabilityMeasure_stdGaussianProductMeasure 1
  have hw : ∀ j : Fin 1, 0 < w j := fun j ↦ by fin_cases j; norm_num [w]
  have hμ : StrictMono μ := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd hij (by decide)
  have hsupp : (P.map id).IsOpenPosMeasure := by
    rw [MeasureTheory.Measure.map_id]
    exact isOpenPosMeasure_stdGaussianProductMeasure 1
  refine ⟨hprob, hw, hμ, measurable_id, hsupp, fun hanti ↦ ?_⟩
  have hlt := hanti (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (1 : ℝ) < 2)
  have h2 := expected_complexityNumber_eq_const_of_le_one P (le_refl 1) w μ id 2
  have h1 := expected_complexityNumber_eq_const_of_le_one P (le_refl 1) w μ id 1
  simp only [id_eq] at h2 h1
  dsimp only at hlt
  rw [h2, h1] at hlt
  exact lt_irrefl _ hlt

/-- Sharp repair for `Theorem 2.3` Part 2 (`Manuscript.tex:373-377`, `1257`): either require the
implicit sample-size guard `2 ≤ n` with `StrictMono μ`, or more generally `Monotone μ` with at
least two distinct location parameters `∃ i j, μ i < μ j` (`Manuscript.tex:385`). -/
theorem theorem23_size_guard_repair {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure P] {n : ℕ}
    {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) {μ : Fin n → ℝ} {ε : Ω → Fin n → ℝ}
    (hε : Measurable ε) (hsupp : (P.map ε).IsOpenPosMeasure) :
    (2 ≤ n → StrictMono μ →
      StrictAntiOn
        (fun σ ↦ ∫ ω, (complexityNumber w (locationScaleY μ (ε ω) σ) : ℝ) ∂P) (Set.Ioi 0)) ∧
      (Monotone μ → (∃ i j : Fin n, μ i < μ j) →
        StrictAntiOn
          (fun σ ↦ ∫ ω, (complexityNumber w (locationScaleY μ (ε ω) σ) : ℝ) ∂P) (Set.Ioi 0)) :=
  ⟨fun hn hμ ↦ expected_complexityNumber_strictAnti hn hw hμ hε hsupp,
    fun hμ hlt ↦ expected_complexityNumber_strictAnti_of_exists_lt hw hμ hlt hε hsupp⟩

end Theorem23SizeGuardErratum

end Papers.arxiv_2301_02692
