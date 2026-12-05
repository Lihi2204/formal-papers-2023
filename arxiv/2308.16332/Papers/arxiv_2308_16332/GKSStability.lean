

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marsha Berger, Andrew Giuliani, "A new
   provably stable weighted state redistribution algorithm", arXiv:2308.16332v2,
   https://arxiv.org/abs/2308.16332v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnitDiskStability

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# GKS Stability for Left-Merging State Redistribution

Gustafsson–Kreiss–Sundström (GKS) normal-mode stability analysis for the first-order upwind
finite-volume scheme on a 1D grid with one small cut cell `0` of volume fraction `α` merging left
into cell `-1` under weight `w = w_{-1,-1}` (Appendix B of Berger–Giuliani,
`main.tex`).

1. **Left-Merge Operator & Boundary Matrix** (`\label{eqn:simpleMergeLeft}`,
   `\label{eqn:gksmat}`, `\label{eqn:gksmat2}`): `leftMergeStepℂ`, `IsLeftMergeMode`,
   `gksMatrix`, and `isLeftMergeMode_boundary_iff`.
2. **Bulk Recurrence `(B.1)–(B.3)` & Regimes 1–2, `κ = 1`** (`\label{eqn:B1}`–`\label{eqn:B3}`):
   `gksKappa`, geometric propagation on `j ≥ 0` and `j ≤ -2`, boundedness elimination (`C_- = 0`),
   Regime 1 (`1 < ‖κ‖ → ‖z‖ < 1`), Erratum 4(a), Regime 2 (`‖κ‖ = 1, κ ≠ 1, 0 < lam < 1 → ‖z‖ < 1`),
   and constancy of `z = 1` modes.
3. **Schur–Cohn Matrix Spectral Bound (Regime 3)** (`main.tex:1091–1126`): exact `trace`/`det`
   of `gksMatrix`, Schur–Cohn open-disk spectral bounds via `UnitDiskStability`, specializations
   `w = α` and `w = 1/2`, and the limiting root `(2*α - 1)/(2*α + 1)` at `lam = 1`.
4. **Global GKS Stability & Erratum 4(b)** (`main.tex:226, 1030, 1061–1062, 1121–1125`):
   sharp GKS theorem for `0 < lam < 1`, absence of `1 < ‖z‖` growth and `‖κ‖ < 1` boundary modes
   for `0 < lam ≤ 1`, and the `lam = 1, z = -1` counterexample `gksCounterexampleMode`.

## Main declarations

* `Papers.arxiv_2308_16332.leftMergeStepℂ`, `leftMergeStepℂ_def`, `leftMergeStepℂ_apply`,
  `leftMergeStepℂ_neg_one`, `leftMergeStepℂ_zero`, `leftMergeStepℂ_of_ne`,
  `leftMergeStepℂ_of_one_le`, `leftMergeStepℂ_of_le_neg_two`, `leftMergeStepℂ_const`,
  `IsLeftMergeMode`, `isLeftMergeMode_def`, `isLeftMergeMode_iff`, `isLeftMergeMode_const`,
  `exists_isLeftMergeMode`, `exists_not_isLeftMergeMode`, `gksMatrix`, `gksMatrix_def`,
  `gksMatrix_apply`, `isLeftMergeMode_boundary_iff`.
* `Papers.arxiv_2308_16332.gksKappa`, `gksKappa_def`, `gksKappa_apply`,
  `isLeftMergeMode_nonneg_pow`, `isLeftMergeMode_le_neg_two_pow`,
  `eq_zero_of_le_neg_two_of_norm_kappa_lt_one`, `eq_one_sub_add_div_kappa`,
  `erratum_4a_sign_ne`, `norm_lt_one_of_one_lt_norm_kappa`, `norm_one_sub_add_mul_lt_one`,
  `norm_lt_one_of_norm_kappa_eq_one`, `eq_const_of_isLeftMergeMode_one`,
  `eq_const_of_isLeftMergeMode_one_of_pos`.
* `Papers.arxiv_2308_16332.gksMatrix_trace`, `gksMatrix_det`,
  `gksMatrix_isSchurStable`, `gksMatrix_eigenvalue_norm_lt_one`,
  `gksMatrix_det_sub_norm_lt_one`, `gksMatrix_eigenvalue_norm_lt_one_monotoneWeights`,
  `gksMatrix_eigenvalue_norm_lt_one_originalWeights`,
  `gksMatrix_det_sub_norm_lt_one_monotoneWeights`,
  `gksMatrix_det_sub_norm_lt_one_originalWeights`,
  `gksMatrix_det_sub_lam_one_originalWeights_root`.
* `Papers.arxiv_2308_16332.no_decaying_kappa_ge_one_leftMergeMode`,
  `no_unstable_leftMergeMode`, `gksStability_leftMerge`,
  `gksStability_leftMerge_monotoneWeights`, `gksStability_leftMerge_originalWeights`,
  `gksCounterexampleMode`, `gksCounterexampleMode_def`, `gksCounterexampleMode_apply`,
  `gksCounterexampleMode_neg_two`, `gksCounterexampleMode_neg_one`, `gksCounterexampleMode_zero`,
  `erratum_4b_counterexample`, `erratum_4b_originalWeights`, `erratum_4b_monotoneWeights`.

## Source correspondence

* `main.tex` (Appendix B, lines 1027–1143, and
  lines 203–226): Eq. (2.8), Eq. (B.1)–(B.3),
  Eq. (B.4)–(B.5), Theorem (`main.tex:1030, 1121–1125`).

## Formalization notes

* **Note 4(a)** (`main.tex:1068`): printed $z = (1 - \lambda) - \lambda / \kappa$ has the wrong
  sign; solving $\kappa = \lambda / (z - 1 + \lambda)$ yields $z = (1 - \lambda) + \lambda / \kappa$
  (`eq_one_sub_add_div_kappa`, `erratum_4a_sign_ne`).
* **Note 4(b)** (`main.tex:1061–1062, 1121–1125`): `|\kappa| = 1, \kappa \ne 1` fails to give
  `|z| < 1` at `\lambda = 1` (`0 < \alpha`, `0 \le w \le 1/2`), where `gksCounterexampleMode` gives
  a bounded, nonzero, non-constant mode at `z = -1` (`erratum_4b_counterexample`). The sharp GKS
  theorem holds for `0 < \lambda < 1` (`gksStability_leftMerge`); no `|z| > 1` growth occurs for
  `0 < \lambda \le 1` (`no_unstable_leftMergeMode`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16332

open scoped Matrix

/-! ### 1. Complex Left-Merge Update Operator, Modes, and Boundary Matrix -/

section OperatorAndMatrix

private lemma cdiv_mul (a b : ℝ) (hb : b ≠ 0) (u : ℂ) :
    (b : ℂ) * (((a / b : ℝ) : ℂ) * u) = (a : ℂ) * u := by
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ hb]

private lemma cnorm_one : ‖(1 : ℂ)‖ = 1 := norm_one

private lemma cnorm_inv (z : ℂ) : ‖z⁻¹‖ = ‖z‖⁻¹ := by
  rw [inv_eq_one_div, Complex.norm_div, cnorm_one, one_div]

/-- One time step of the left-merging weighted SRD upwind scheme on `ℤ → ℂ` with small-cell
volume fraction `α`, CFL number `lam`, and redistribution weight `w = w_{-1,-1}`. Matches `(2.10)`
at `j ∈ {-1, 0}` with weighted volume `1 + α - w` and regular upwind elsewhere. -/
noncomputable def leftMergeStepℂ (α lam w : ℝ) (U : ℤ → ℂ) (j : ℤ) : ℂ :=
  if j = -1 then
    (((1 - w + α * w - α * lam * w) / (1 + α - w) : ℝ) : ℂ) * U (-1) +
      (((1 - w) * (α - lam) / (1 + α - w) : ℝ) : ℂ) * U 0 +
      (((1 - w + α * w) * lam / (1 + α - w) : ℝ) : ℂ) * U (-2)
  else if j = 0 then
    (((lam + (1 - w) * (1 - lam)) / (1 + α - w) : ℝ) : ℂ) * U (-1) +
      (((α - lam) / (1 + α - w) : ℝ) : ℂ) * U 0 +
      (((1 - w) * lam / (1 + α - w) : ℝ) : ℂ) * U (-2)
  else ((1 - lam : ℝ) : ℂ) * U j + (lam : ℂ) * U (j - 1)

/-- Definitional unfolding of `leftMergeStepℂ`. -/
theorem leftMergeStepℂ_def (α lam w : ℝ) (U : ℤ → ℂ) :
    leftMergeStepℂ α lam w U = fun j ↦
      if j = -1 then
        (((1 - w + α * w - α * lam * w) / (1 + α - w) : ℝ) : ℂ) * U (-1) +
          (((1 - w) * (α - lam) / (1 + α - w) : ℝ) : ℂ) * U 0 +
          (((1 - w + α * w) * lam / (1 + α - w) : ℝ) : ℂ) * U (-2)
      else if j = 0 then
        (((lam + (1 - w) * (1 - lam)) / (1 + α - w) : ℝ) : ℂ) * U (-1) +
          (((α - lam) / (1 + α - w) : ℝ) : ℂ) * U 0 +
          (((1 - w) * lam / (1 + α - w) : ℝ) : ℂ) * U (-2)
      else ((1 - lam : ℝ) : ℂ) * U j + (lam : ℂ) * U (j - 1) := rfl

/-- Pointwise evaluation of `leftMergeStepℂ`. -/
@[simp, grind =]
theorem leftMergeStepℂ_apply (α lam w : ℝ) (U : ℤ → ℂ) (j : ℤ) :
    leftMergeStepℂ α lam w U j =
      if j = -1 then
        (((1 - w + α * w - α * lam * w) / (1 + α - w) : ℝ) : ℂ) * U (-1) +
          (((1 - w) * (α - lam) / (1 + α - w) : ℝ) : ℂ) * U 0 +
          (((1 - w + α * w) * lam / (1 + α - w) : ℝ) : ℂ) * U (-2)
      else if j = 0 then
        (((lam + (1 - w) * (1 - lam)) / (1 + α - w) : ℝ) : ℂ) * U (-1) +
          (((α - lam) / (1 + α - w) : ℝ) : ℂ) * U 0 +
          (((1 - w) * lam / (1 + α - w) : ℝ) : ℂ) * U (-2)
      else ((1 - lam : ℝ) : ℂ) * U j + (lam : ℂ) * U (j - 1) := rfl

/-- Evaluation of `leftMergeStepℂ` at `j = -1`. -/
theorem leftMergeStepℂ_neg_one (α lam w : ℝ) (U : ℤ → ℂ) :
    leftMergeStepℂ α lam w U (-1) =
      (((1 - w + α * w - α * lam * w) / (1 + α - w) : ℝ) : ℂ) * U (-1) +
        (((1 - w) * (α - lam) / (1 + α - w) : ℝ) : ℂ) * U 0 +
        (((1 - w + α * w) * lam / (1 + α - w) : ℝ) : ℂ) * U (-2) := by
  simp [leftMergeStepℂ_apply]

/-- Evaluation of `leftMergeStepℂ` at `j = 0`. -/
theorem leftMergeStepℂ_zero (α lam w : ℝ) (U : ℤ → ℂ) :
    leftMergeStepℂ α lam w U 0 =
      (((lam + (1 - w) * (1 - lam)) / (1 + α - w) : ℝ) : ℂ) * U (-1) +
        (((α - lam) / (1 + α - w) : ℝ) : ℂ) * U 0 +
        (((1 - w) * lam / (1 + α - w) : ℝ) : ℂ) * U (-2) := by
  simp [leftMergeStepℂ_apply]

/-- Evaluation of `leftMergeStepℂ` on any regular cell `j ≠ -1, 0`. -/
theorem leftMergeStepℂ_of_ne {α lam w : ℝ} {U : ℤ → ℂ} {j : ℤ} (h1 : j ≠ -1) (h0 : j ≠ 0) :
    leftMergeStepℂ α lam w U j = ((1 - lam : ℝ) : ℂ) * U j + (lam : ℂ) * U (j - 1) := by
  simp [leftMergeStepℂ_apply, h1, h0]

/-- Evaluation of `leftMergeStepℂ` on `j ≥ 1`. -/
theorem leftMergeStepℂ_of_one_le {α lam w : ℝ} {U : ℤ → ℂ} {j : ℤ} (hj : 1 ≤ j) :
    leftMergeStepℂ α lam w U j = ((1 - lam : ℝ) : ℂ) * U j + (lam : ℂ) * U (j - 1) :=
  leftMergeStepℂ_of_ne (by omega) (by omega)

/-- Evaluation of `leftMergeStepℂ` on `j ≤ -2`. -/
theorem leftMergeStepℂ_of_le_neg_two {α lam w : ℝ} {U : ℤ → ℂ} {j : ℤ} (hj : j ≤ -2) :
    leftMergeStepℂ α lam w U j = ((1 - lam : ℝ) : ℂ) * U j + (lam : ℂ) * U (j - 1) :=
  leftMergeStepℂ_of_ne (by omega) (by omega)

/-- Constant profiles are fixed points of `leftMergeStepℂ` whenever `1 + α - w ≠ 0`. -/
theorem leftMergeStepℂ_const {α lam w : ℝ} (hV : 1 + α - w ≠ 0) (c : ℂ) (j : ℤ) :
    leftMergeStepℂ α lam w (fun _ ↦ c) j = c := by
  by_cases h1 : j = -1
  · subst h1; rw [leftMergeStepℂ_neg_one]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hV)
    simp only [mul_add, cdiv_mul _ _ hV]; push_cast; ring
  · by_cases h0 : j = 0
    · subst h0; rw [leftMergeStepℂ_zero]
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hV)
      simp only [mul_add, cdiv_mul _ _ hV]; push_cast; ring
    · rw [leftMergeStepℂ_of_ne h1 h0]; push_cast; ring

/-- Predicate asserting that `U : ℤ → ℂ` is a GKS normal-mode eigenvector of the left-merging
SRD update with eigenvalue `z : ℂ`. -/
def IsLeftMergeMode (α lam w : ℝ) (z : ℂ) (U : ℤ → ℂ) : Prop :=
  ∀ j : ℤ, leftMergeStepℂ α lam w U j = z * U j

/-- Definitional unfolding of `IsLeftMergeMode`. -/
theorem isLeftMergeMode_def (α lam w : ℝ) (z : ℂ) (U : ℤ → ℂ) :
    IsLeftMergeMode α lam w z U = (∀ j : ℤ, leftMergeStepℂ α lam w U j = z * U j) := rfl

/-- Characterization of `IsLeftMergeMode`. -/
@[simp, grind =]
theorem isLeftMergeMode_iff (α lam w : ℝ) (z : ℂ) (U : ℤ → ℂ) :
    IsLeftMergeMode α lam w z U ↔ ∀ j : ℤ, leftMergeStepℂ α lam w U j = z * U j := Iff.rfl

/-- Every constant profile is a `z = 1` mode whenever `1 + α - w ≠ 0`. -/
theorem isLeftMergeMode_const {α lam w : ℝ} (hV : 1 + α - w ≠ 0) (c : ℂ) :
    IsLeftMergeMode α lam w 1 (fun _ ↦ c) := by
  rw [isLeftMergeMode_iff]
  exact fun j ↦ by rw [leftMergeStepℂ_const hV, one_mul]

/-- Non-vacuity positive witness: a nonzero mode satisfying `IsLeftMergeMode` at `z = 1`. -/
theorem exists_isLeftMergeMode :
    ∃ U : ℤ → ℂ, U ≠ 0 ∧ IsLeftMergeMode (1 / 4) (1 / 2) (1 / 4) 1 U :=
  ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0, isLeftMergeMode_const (by norm_num) 1⟩

/-- Non-tautology negative witness: a profile failing `IsLeftMergeMode` at `z = 1`. -/
theorem exists_not_isLeftMergeMode :
    ∃ U : ℤ → ℂ, ¬ IsLeftMergeMode (1 / 4) (1 / 2) (1 / 4) 1 U := by
  refine ⟨fun j ↦ if j = 0 then 1 else 0, fun h ↦ ?_⟩
  have h1 := (isLeftMergeMode_iff _ _ _ _ _).mp h 1
  rw [leftMergeStepℂ_of_one_le le_rfl] at h1
  norm_num at h1

/-- The `2 × 2` real boundary matrix governing `(U (-1), U 0)` when `U (-2) = 0`. -/
noncomputable def gksMatrix (α lam w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (1 - w + α * w - α * lam * w) / (1 + α - w)
      else (1 - w) * (α - lam) / (1 + α - w)
    else
      if j = 0 then (lam + (1 - w) * (1 - lam)) / (1 + α - w)
      else (α - lam) / (1 + α - w)

/-- Definitional unfolding of `gksMatrix`. -/
theorem gksMatrix_def (α lam w : ℝ) :
    gksMatrix α lam w = Matrix.of fun i j ↦
      if i = 0 then
        if j = 0 then (1 - w + α * w - α * lam * w) / (1 + α - w)
        else (1 - w) * (α - lam) / (1 + α - w)
      else
        if j = 0 then (lam + (1 - w) * (1 - lam)) / (1 + α - w)
        else (α - lam) / (1 + α - w) := rfl

/-- Entrywise evaluation of `gksMatrix`. -/
@[simp, grind =]
theorem gksMatrix_apply (α lam w : ℝ) (i j : Fin 2) :
    gksMatrix α lam w i j =
      if i = 0 then
        if j = 0 then (1 - w + α * w - α * lam * w) / (1 + α - w)
        else (1 - w) * (α - lam) / (1 + α - w)
      else
        if j = 0 then (lam + (1 - w) * (1 - lam)) / (1 + α - w)
        else (α - lam) / (1 + α - w) := rfl

/-- Exact equivalence between the `j = -1, 0` mode equations (when `U (-2) = 0`) and the
`2 × 2` matrix eigenvalue equation `(gksMatrix α lam w).map (algebraMap ℝ ℂ) *ᵥ v = z • v`. -/
theorem isLeftMergeMode_boundary_iff (α lam w : ℝ) (z : ℂ) {U : ℤ → ℂ} (hU2 : U (-2) = 0) :
    (leftMergeStepℂ α lam w U (-1) = z * U (-1) ∧ leftMergeStepℂ α lam w U 0 = z * U 0) ↔
      (gksMatrix α lam w).map (algebraMap ℝ ℂ) *ᵥ (fun i ↦ if i = 0 then U (-1) else U 0) =
        z • (fun i ↦ if i = 0 then U (-1) else U 0) := by
  rw [funext_iff, Fin.forall_fin_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [leftMergeStepℂ_neg_one, leftMergeStepℂ_zero, hU2, mul_zero, add_zero,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, gksMatrix_apply,
    Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul, ↓reduceIte, h10]

end OperatorAndMatrix

/-! ### 2. Bulk Recurrence `(B.1)–(B.3)`, Boundedness Elimination, and Regimes 1–2 & `κ = 1` -/

section BulkAndRegimes

/-- Spatial amplification factor `κ = λ / (z - 1 + λ)` from `(B.3)`. -/
noncomputable def gksKappa (lam : ℝ) (z : ℂ) : ℂ :=
  (lam : ℂ) / (z - 1 + (lam : ℂ))

/-- Definitional unfolding of `gksKappa`. -/
theorem gksKappa_def (lam : ℝ) (z : ℂ) :
    gksKappa lam z = (lam : ℂ) / (z - 1 + (lam : ℂ)) := rfl

/-- Evaluation of `gksKappa`. -/
@[simp, grind =]
theorem gksKappa_apply (lam : ℝ) (z : ℂ) :
    gksKappa lam z = (lam : ℂ) / (z - 1 + (lam : ℂ)) := rfl

private lemma isLeftMergeMode_bulk_mul {α lam w : ℝ} {z : ℂ} {U : ℤ → ℂ}
    (hmode : IsLeftMergeMode α lam w z U) {j : ℤ} (h1 : j ≠ -1) (h0 : j ≠ 0) :
    (z - 1 + (lam : ℂ)) * U j = (lam : ℂ) * U (j - 1) := by
  have hj := (isLeftMergeMode_iff α lam w z U).mp hmode j
  rw [leftMergeStepℂ_of_ne h1 h0] at hj
  push_cast at hj; linear_combination -hj

private lemma isLeftMergeMode_bulk_step {α lam w : ℝ} {z : ℂ} {U : ℤ → ℂ}
    (hmode : IsLeftMergeMode α lam w z U) (hz : z - 1 + (lam : ℂ) ≠ 0)
    {j : ℤ} (h1 : j ≠ -1) (h0 : j ≠ 0) :
    U j = gksKappa lam z * U (j - 1) := by
  have hmul := isLeftMergeMode_bulk_mul hmode h1 h0
  rw [gksKappa_apply, div_mul_eq_mul_div, eq_div_iff hz]
  linear_combination hmul

/-- Geometric propagation on `j ≥ 0`: `U n = (gksKappa lam z) ^ n * U 0` for all `n : ℕ`. -/
theorem isLeftMergeMode_nonneg_pow {α lam w : ℝ} {z : ℂ} {U : ℤ → ℂ}
    (hmode : IsLeftMergeMode α lam w z U) (hz : z - 1 + (lam : ℂ) ≠ 0) (n : ℕ) :
    U (n : ℤ) = gksKappa lam z ^ n * U 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := isLeftMergeMode_bulk_step hmode hz (j := ((k + 1 : ℕ) : ℤ))
      (by omega) (by omega)
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hstep, hsub, ih, pow_succ', mul_assoc]

/-- Geometric propagation on `j ≤ -2`: `U (-2 - k) = (gksKappa lam z)⁻¹ ^ k * U (-2)`
for all `k : ℕ`. -/
theorem isLeftMergeMode_le_neg_two_pow {α lam w : ℝ} {z : ℂ} {U : ℤ → ℂ}
    (hmode : IsLeftMergeMode α lam w z U) (hlam : lam ≠ 0) (k : ℕ) :
    U (-2 - (k : ℤ)) = (gksKappa lam z)⁻¹ ^ k * U (-2) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  induction k with
  | zero => simp
  | succ m ih =>
    have hmul := isLeftMergeMode_bulk_mul hmode (j := -2 - (m : ℤ)) (by omega) (by omega)
    have hstep : U (-2 - ((m + 1 : ℕ) : ℤ)) = (gksKappa lam z)⁻¹ * U (-2 - (m : ℤ)) := by
      have hidx : -2 - ((m + 1 : ℕ) : ℤ) = (-2 - (m : ℤ)) - 1 := by omega
      rw [hidx, gksKappa_apply, inv_div, div_mul_eq_mul_div, eq_div_iff hlamC]
      linear_combination -hmul
    rw [hstep, ih, pow_succ', mul_assoc]

/-- Boundedness elimination (`C_- = 0`): if `‖gksKappa lam z‖ < 1` and `U` is bounded on
`j ≤ -2`, then `U j = 0` for all `j ≤ -2`. -/
theorem eq_zero_of_le_neg_two_of_norm_kappa_lt_one {α lam w : ℝ} {z : ℂ} {U : ℤ → ℂ}
    (hmode : IsLeftMergeMode α lam w z U) (hlam : lam ≠ 0) (hz : z - 1 + (lam : ℂ) ≠ 0)
    (hκ : ‖gksKappa lam z‖ < 1) (hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖U (-2 - (k : ℤ))‖))
    {j : ℤ} (hj : j ≤ -2) :
    U j = 0 := by
  have hκ0 : gksKappa lam z ≠ 0 := by
    rw [gksKappa_apply]; exact div_ne_zero (Complex.ofReal_ne_zero.mpr hlam) hz
  have hU2 : U (-2) = 0 := by
    by_contra hne
    obtain ⟨M, hM⟩ := hbdd
    have hinv_gt : 1 < ‖(gksKappa lam z)⁻¹‖ := by
      rw [cnorm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hκ0)).mpr hκ
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max M 0 / ‖U (-2)‖) hinv_gt
    have hbound : ‖U (-2 - (k : ℤ))‖ ≤ M := hM ⟨k, rfl⟩
    rw [isLeftMergeMode_le_neg_two_pow hmode hlam k, Complex.norm_mul, Complex.norm_pow] at hbound
    have hlt : max M 0 < ‖(gksKappa lam z)⁻¹‖ ^ k * ‖U (-2)‖ :=
      (div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hk
    linarith [le_max_left M 0]
  have hk_eq : -2 - ((-2 - j).toNat : ℤ) = j := by omega
  rw [← hk_eq, isLeftMergeMode_le_neg_two_pow hmode hlam, hU2, mul_zero]

/-- Solving `κ = gksKappa lam z` (`κ ≠ 0`) for `z` recovers `z = (1 - lam) + lam / κ`. -/
theorem eq_one_sub_add_div_kappa {lam : ℝ} {z κ : ℂ} (hdef : κ = gksKappa lam z) (hκ : κ ≠ 0) :
    z - 1 + (lam : ℂ) ≠ 0 ∧ z = ((1 - lam : ℝ) : ℂ) + (lam : ℂ) / κ := by
  have hz : z - 1 + (lam : ℂ) ≠ 0 := fun h0 ↦
    hκ (by rw [hdef, gksKappa_apply, h0, div_zero])
  refine ⟨hz, ?_⟩
  have hmul : κ * (z - 1 + (lam : ℂ)) = (lam : ℂ) := by
    rw [hdef, gksKappa_apply, div_mul_cancel₀ _ hz]
  have hdiv : z - ((1 - lam : ℝ) : ℂ) = (lam : ℂ) / κ :=
    (eq_div_iff_mul_eq hκ).mpr (by push_cast; linear_combination hmul)
  linear_combination hdiv

/-- **Erratum 4(a)** (`main.tex:1068`): the printed `((1 - lam : ℝ) : ℂ) - lam / κ` differs
from the true relation `((1 - lam : ℝ) : ℂ) + lam / κ` whenever `lam ≠ 0` and `κ ≠ 0`. -/
theorem erratum_4a_sign_ne {lam : ℝ} {κ : ℂ} (hlam : lam ≠ 0) (hκ : κ ≠ 0) :
    ((1 - lam : ℝ) : ℂ) - (lam : ℂ) / κ ≠ ((1 - lam : ℝ) : ℂ) + (lam : ℂ) / κ := by
  intro heq
  have hsub : 2 * ((lam : ℂ) / κ) = 0 := by linear_combination -heq
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr hlam) hκ
    ((mul_eq_zero.mp hsub).resolve_left (by norm_num))

/-- **Regime 1** (`1 < ‖gksKappa lam z‖`, `0 < lam ≤ 1`): every corresponding `z` satisfies
`‖z‖ < 1`. -/
theorem norm_lt_one_of_one_lt_norm_kappa {lam : ℝ} {z : ℂ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hκ : 1 < ‖gksKappa lam z‖) :
    ‖z‖ < 1 := by
  have hz_eq := (eq_one_sub_add_div_kappa rfl (norm_pos_iff.mp (by linarith))).2
  have htri : ‖z‖ ≤ ‖((1 - lam : ℝ) : ℂ)‖ + ‖(lam : ℂ) / gksKappa lam z‖ := by
    calc ‖z‖ = ‖((1 - lam : ℝ) : ℂ) + (lam : ℂ) / gksKappa lam z‖ := congrArg norm hz_eq
      _ ≤ ‖((1 - lam : ℝ) : ℂ)‖ + ‖(lam : ℂ) / gksKappa lam z‖ := norm_add_le _ _
  have h1lam : ‖((1 - lam : ℝ) : ℂ)‖ = 1 - lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlam1)]
  have hdiv : ‖(lam : ℂ) / gksKappa lam z‖ < lam := by
    rw [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0]
    exact div_lt_self hlam0 hκ
  linarith

/-- Strict convex-combination norm bound on the unit circle: if `0 < lam < 1`, `‖w‖ = 1`, and
`w ≠ 1`, then `‖(1 - lam) * 1 + lam * w‖ < 1`. -/
theorem norm_one_sub_add_mul_lt_one {lam : ℝ} {w : ℂ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hw_norm : ‖w‖ = 1) (hw_ne : w ≠ 1) :
    ‖((1 - lam : ℝ) : ℂ) + (lam : ℂ) * w‖ < 1 := by
  have hw_sq : w.re * w.re + w.im * w.im = 1 := by
    have hsq := congrArg (· ^ 2) hw_norm
    rwa [Complex.sq_norm, Complex.normSq_apply, one_pow] at hsq
  have hw_re_lt : w.re < 1 := by
    by_contra! hge
    have hw_re_eq : w.re = 1 := le_antisymm (by nlinarith [sq_nonneg w.im]) hge
    exact hw_ne (Complex.ext (by simp [hw_re_eq]) (by simp; nlinarith [hw_re_eq, hw_sq]))
  have hnormSq_lt : Complex.normSq (((1 - lam : ℝ) : ℂ) + (lam : ℂ) * w) < 1 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, zero_add]
    have hpos : 0 < 2 * lam * (1 - lam) * (1 - w.re) :=
      mul_pos (mul_pos (mul_pos zero_lt_two hlam0) (sub_pos.mpr hlam1)) (sub_pos.mpr hw_re_lt)
    linarith [show 1 - ((1 - lam + lam * w.re) * (1 - lam + lam * w.re) +
        (lam * w.im) * (lam * w.im)) = 2 * lam * (1 - lam) * (1 - w.re) by
      linear_combination -(lam ^ 2) * hw_sq]
  rw [Complex.norm_def]
  exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hnormSq_lt)

/-- **Regime 2** (`‖gksKappa lam z‖ = 1`, `gksKappa lam z ≠ 1`, `0 < lam < 1`): `‖z‖ < 1`. -/
theorem norm_lt_one_of_norm_kappa_eq_one {lam : ℝ} {z : ℂ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hκ_norm : ‖gksKappa lam z‖ = 1) (hκ_ne : gksKappa lam z ≠ 1) :
    ‖z‖ < 1 := by
  have hz_eq := (eq_one_sub_add_div_kappa rfl (norm_pos_iff.mp (by linarith))).2
  rw [hz_eq, div_eq_mul_inv]
  refine norm_one_sub_add_mul_lt_one hlam0 hlam1 ?_ (fun hinv ↦ hκ_ne (inv_eq_one.mp hinv))
  rw [cnorm_inv, hκ_norm, inv_one]

private lemma norm_eq_one_of_lam_eq_one_of_norm_kappa_eq_one {z : ℂ}
    (hκ : ‖gksKappa 1 z‖ = 1) : ‖z‖ = 1 := by
  have hκ1 : gksKappa 1 z = z⁻¹ := by simp [gksKappa_apply]
  rw [hκ1, cnorm_inv] at hκ
  exact inv_eq_one.mp hκ

/-- **Case `κ = 1` (`z = 1`)**: every mode solving `IsLeftMergeMode α lam w 1 U` under
`lam ≠ 0`, `1 + α - w ≠ 0`, and `1 - w + w * lam ≠ 0` is spatially constant. -/
theorem eq_const_of_isLeftMergeMode_one {α lam w : ℝ} {U : ℤ → ℂ} (hlam : lam ≠ 0)
    (hV : 1 + α - w ≠ 0) (ha : 1 - w + w * lam ≠ 0) (hmode : IsLeftMergeMode α lam w 1 U) :
    ∀ j : ℤ, U j = U 0 := by
  have hreg : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → U j = U (j - 1) := by
    intro j h1 h0
    have hmul := isLeftMergeMode_bulk_mul hmode h1 h0
    have hsub : (1 : ℂ) - 1 + (lam : ℂ) = (lam : ℂ) := by ring
    rw [hsub] at hmul
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hlam) hmul
  have hpos : ∀ n : ℕ, U (n : ℤ) = U 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      have hidx : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hreg ((k + 1 : ℕ) : ℤ) (by omega) (by omega), hidx, ih]
  have hneg : ∀ k : ℕ, U (-2 - (k : ℤ)) = U (-2) := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      have hidx : -2 - ((m + 1 : ℕ) : ℤ) = (-2 - (m : ℤ)) - 1 := by omega
      rw [hidx, ← hreg (-2 - (m : ℤ)) (by omega) (by omega), ih]
  have h0_eq : ((1 - w + w * lam : ℝ) : ℂ) * (U (-1) - U 0) +
      (((1 - w) * lam : ℝ) : ℂ) * (U (-2) - U 0) = 0 := by
    have hm := congrArg (((1 + α - w : ℝ) : ℂ) * ·)
      ((isLeftMergeMode_iff α lam w 1 U).mp hmode 0)
    rw [leftMergeStepℂ_zero, one_mul, mul_add, mul_add,
      cdiv_mul _ _ hV, cdiv_mul _ _ hV, cdiv_mul _ _ hV] at hm
    push_cast at hm ⊢; linear_combination hm
  have hm1_eq : (α : ℂ) * ((1 - w + w * lam : ℝ) : ℂ) * (U (-1) - U 0) -
      (((1 - w + α * w) * lam : ℝ) : ℂ) * (U (-2) - U 0) = 0 := by
    have hm := congrArg (((1 + α - w : ℝ) : ℂ) * ·)
      ((isLeftMergeMode_iff α lam w 1 U).mp hmode (-1))
    rw [leftMergeStepℂ_neg_one, one_mul, mul_add, mul_add,
      cdiv_mul _ _ hV, cdiv_mul _ _ hV, cdiv_mul _ _ hV] at hm
    push_cast at hm ⊢; linear_combination -hm
  have hy_prod : (lam : ℂ) * ((1 + α - w : ℝ) : ℂ) * (U (-2) - U 0) = 0 := by
    push_cast at h0_eq hm1_eq ⊢; linear_combination (α : ℂ) * h0_eq - hm1_eq
  have hU2 : U (-2) = U 0 := sub_eq_zero.mp ((mul_eq_zero.mp hy_prod).resolve_left
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam) (Complex.ofReal_ne_zero.mpr hV)))
  have hUm1 : U (-1) = U 0 := by
    rw [hU2, sub_self, mul_zero, add_zero] at h0_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0_eq).resolve_left (Complex.ofReal_ne_zero.mpr ha))
  intro j
  rcases Int.lt_trichotomy j (-1) with hj_lt | rfl | hj_gt
  · have hk : -2 - ((-2 - j).toNat : ℤ) = j := by omega
    rw [← hk, hneg, hU2]
  · exact hUm1
  · have hn : (j.toNat : ℤ) = j := by omega
    rw [← hn, hpos]

/-- Specialization of `eq_const_of_isLeftMergeMode_one` to `0 < α`, `0 < lam`, `0 ≤ w ≤ 1/2`. -/
theorem eq_const_of_isLeftMergeMode_one_of_pos {α lam w : ℝ} {U : ℤ → ℂ} (hα : 0 < α)
    (hlam : 0 < lam) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) (hmode : IsLeftMergeMode α lam w 1 U) :
    ∀ j : ℤ, U j = U 0 :=
  eq_const_of_isLeftMergeMode_one hlam.ne' (by linarith)
    (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hw0 hlam.le)).ne' hmode

end BulkAndRegimes

/-! ### 3. `2 × 2` Matrix Schur–Cohn Spectral Bound (Regime 3) -/

section MatrixSchurCohn

/-- Trace of `gksMatrix α lam w`. -/
theorem gksMatrix_trace (α lam w : ℝ) :
    (gksMatrix α lam w).trace = (1 - w + α * (1 + w * (1 - lam)) - lam) / (1 + α - w) := by
  rw [Matrix.trace_fin_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [gksMatrix_apply, ↓reduceIte, h10]
  ring

/-- Determinant of `gksMatrix α lam w`. -/
theorem gksMatrix_det (α lam w : ℝ) :
    (gksMatrix α lam w).det = w * (1 - lam) * (α - lam) / (1 + α - w) := by
  rw [Matrix.det_fin_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [gksMatrix_apply, ↓reduceIte, h10]
  by_cases hV : 1 + α - w = 0
  · simp [hV]
  · field_simp; ring

private lemma gksMatrix_schurCohn_ineqs {α lam w : ℝ} (hα : 0 < α) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    (gksMatrix α lam w).det < 1 ∧
      0 < 1 - (gksMatrix α lam w).trace + (gksMatrix α lam w).det ∧
      0 < 1 + (gksMatrix α lam w).trace + (gksMatrix α lam w).det := by
  have hV : 0 < 1 + α - w := by linarith
  have htr := gksMatrix_trace α lam w
  have hdet := gksMatrix_det α lam w
  have h1_mul : (1 + α - w) * (1 - (gksMatrix α lam w).det) =
      (1 + α) * (1 - w) + w * lam * (1 + α - lam) := by
    rw [hdet]; field_simp [hV.ne']; ring
  have h2_mul : (1 + α - w) * (1 - (gksMatrix α lam w).trace + (gksMatrix α lam w).det) =
      lam * (1 - w + w * lam) := by
    rw [htr, hdet]; field_simp [hV.ne']; ring
  have h3_mul : (1 + α - w) * (1 + (gksMatrix α lam w).trace + (gksMatrix α lam w).det) =
      2 * α + (1 - 2 * w) + (1 - lam) * (1 - w * lam) + 2 * α * w * (1 - lam) := by
    rw [htr, hdet]; field_simp [hV.ne']; ring
  have h1_pos : 0 < 1 - (gksMatrix α lam w).det := by
    refine (mul_pos_iff_of_pos_left hV).mp ?_; rw [h1_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg hw0 hlam0.le) (by linarith))
  have h2_pos : 0 < 1 - (gksMatrix α lam w).trace + (gksMatrix α lam w).det := by
    refine (mul_pos_iff_of_pos_left hV).mp ?_; rw [h2_mul]
    exact mul_pos hlam0 (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hw0 hlam0.le))
  have h3_pos : 0 < 1 + (gksMatrix α lam w).trace + (gksMatrix α lam w).det := by
    refine (mul_pos_iff_of_pos_left hV).mp ?_; rw [h3_mul]
    have hwlam : 0 ≤ 1 - w * lam :=
      sub_nonneg.mpr ((mul_le_of_le_one_right hw0 hlam1).trans (by linarith))
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) hwlam)) (mul_nonneg (mul_nonneg (by linarith) hw0) (by linarith))
  exact ⟨sub_pos.mp h1_pos, h2_pos, h3_pos⟩

/-- For all `0 < α`, `0 < lam ≤ 1`, `0 ≤ w ≤ 1/2`, the boundary matrix `gksMatrix α lam w` is
Schur stable (`Matrix.IsSchurStable`). -/
theorem gksMatrix_isSchurStable {α lam w : ℝ} (hα : 0 < α) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    (gksMatrix α lam w).IsSchurStable := by
  have h := gksMatrix_schurCohn_ineqs hα hlam0 hlam1 hw0 hw1
  exact (Matrix.isSchurStable_fin_two_iff (gksMatrix α lam w)).mpr
    ⟨h.2.1, h.2.2, abs_lt.mpr ⟨by linarith, h.1⟩⟩

/-- **Regime 3 (eigenvalue form)**: every complex eigenvalue `z` of `gksMatrix α lam w` satisfies
`‖z‖ < 1` for all `0 < α`, `0 < lam ≤ 1`, `0 ≤ w ≤ 1/2`. -/
theorem gksMatrix_eigenvalue_norm_lt_one {α lam w : ℝ} (hα : 0 < α) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    ∀ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (gksMatrix α lam w).map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ < 1 :=
  (Matrix.forall_eigenvalue_norm_lt_one_iff_fin_two (gksMatrix α lam w)).mpr
    (gksMatrix_schurCohn_ineqs hα hlam0 hlam1 hw0 hw1)

/-- **Regime 3 (characteristic-determinant form)**: every root `z` of
`(Matrix.scalar (Fin 2) z - (gksMatrix α lam w).map (algebraMap ℝ ℂ)).det = 0` satisfies
`‖z‖ < 1` for all `0 < α`, `0 < lam ≤ 1`, `0 ≤ w ≤ 1/2`. -/
theorem gksMatrix_det_sub_norm_lt_one {α lam w : ℝ} (hα : 0 < α) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    ∀ z : ℂ, (Matrix.scalar (Fin 2) z - (gksMatrix α lam w).map (algebraMap ℝ ℂ)).det = 0 →
      ‖z‖ < 1 :=
  (Matrix.forall_det_sub_norm_lt_one_iff_fin_two (gksMatrix α lam w)).mpr
    (gksMatrix_schurCohn_ineqs hα hlam0 hlam1 hw0 hw1)

/-- Specialization of `gksMatrix_eigenvalue_norm_lt_one` to the new monotone weights `w = α`
(`0 < α ≤ 1/2`, `0 < lam ≤ 1`). -/
theorem gksMatrix_eigenvalue_norm_lt_one_monotoneWeights {α lam : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / 2) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (gksMatrix α lam α).map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ < 1 :=
  gksMatrix_eigenvalue_norm_lt_one hα0 hlam0 hlam1 hα0.le hα1

/-- Specialization of `gksMatrix_eigenvalue_norm_lt_one` to the original SRD weights `w = 1/2`
(`0 < α`, `0 < lam ≤ 1`). -/
theorem gksMatrix_eigenvalue_norm_lt_one_originalWeights {α lam : ℝ} (hα0 : 0 < α)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ (z : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (gksMatrix α lam (1 / 2)).map (algebraMap ℝ ℂ) *ᵥ v = z • v → ‖z‖ < 1 :=
  gksMatrix_eigenvalue_norm_lt_one hα0 hlam0 hlam1 (by norm_num) le_rfl

/-- Characteristic-determinant specialization to the new monotone weights `w = α`. -/
theorem gksMatrix_det_sub_norm_lt_one_monotoneWeights {α lam : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / 2) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ z : ℂ, (Matrix.scalar (Fin 2) z - (gksMatrix α lam α).map (algebraMap ℝ ℂ)).det = 0 →
      ‖z‖ < 1 :=
  gksMatrix_det_sub_norm_lt_one hα0 hlam0 hlam1 hα0.le hα1

/-- Characteristic-determinant specialization to the original SRD weights `w = 1/2`. -/
theorem gksMatrix_det_sub_norm_lt_one_originalWeights {α lam : ℝ} (hα0 : 0 < α)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∀ z : ℂ, (Matrix.scalar (Fin 2) z -
        (gksMatrix α lam (1 / 2)).map (algebraMap ℝ ℂ)).det = 0 → ‖z‖ < 1 :=
  gksMatrix_det_sub_norm_lt_one hα0 hlam0 hlam1 (by norm_num) le_rfl

/-- At `lam = 1` and `w = 1/2` (`0 < α`), `(2*α - 1)/(2*α + 1)` is a root of the characteristic
determinant of `gksMatrix α 1 (1/2)` and satisfies `‖((2*α - 1)/(2*α + 1) : ℝ)‖ < 1`. -/
theorem gksMatrix_det_sub_lam_one_originalWeights_root {α : ℝ} (hα : 0 < α) :
    let z₀ : ℂ := (((2 * α - 1) / (2 * α + 1) : ℝ) : ℂ)
    (Matrix.scalar (Fin 2) z₀ - (gksMatrix α 1 (1 / 2)).map (algebraMap ℝ ℂ)).det = 0 ∧
      ‖z₀‖ < 1 := by
  intro z₀
  have htr : (gksMatrix α 1 (1 / 2)).trace = (2 * α - 1) / (2 * α + 1) := by
    have hV : 1 + α - (1 / 2 : ℝ) = (2 * α + 1) / 2 := by ring
    have hnum : 1 - (1 / 2 : ℝ) + α * (1 + (1 / 2) * (1 - 1)) - 1 = (2 * α - 1) / 2 := by ring
    rw [gksMatrix_trace, hV, hnum, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hdet : (gksMatrix α 1 (1 / 2)).det = 0 := by rw [gksMatrix_det]; simp
  have hchar : (Matrix.scalar (Fin 2) z₀ -
      (gksMatrix α 1 (1 / 2)).map (algebraMap ℝ ℂ)).det = 0 := by
    have h1 : Matrix.scalar (Fin 2) z₀ - (gksMatrix α 1 (1 / 2)).map (algebraMap ℝ ℂ) =
        (-1 : ℂ) • (gksMatrix α 1 (1 / 2)).map (algebraMap ℝ ℂ) -
          (-z₀) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      by_cases hij : i = j
      · simp [Matrix.scalar, hij]; ring
      · simp [Matrix.scalar, hij]
    have hdetC : ((gksMatrix α 1 (1 / 2)).map (algebraMap ℝ ℂ)).det =
        ((gksMatrix α 1 (1 / 2)).det : ℂ) :=
      (RingHom.map_det (algebraMap ℝ ℂ) (gksMatrix α 1 (1 / 2))).symm
    have htrC : ((gksMatrix α 1 (1 / 2)).map (algebraMap ℝ ℂ)).trace =
        ((gksMatrix α 1 (1 / 2)).trace : ℂ) := by
      simp [Matrix.trace]
    rw [h1, TauCeti.Matrix.det_smul_sub_smul_one_fin_two, hdetC, htrC, htr, hdet]
    dsimp only [z₀]; push_cast; ring
  exact ⟨hchar, gksMatrix_det_sub_norm_lt_one hα zero_lt_one le_rfl (by norm_num) le_rfl z₀ hchar⟩

end MatrixSchurCohn

/-! ### 4. Combined Global GKS Stability and Erratum 4(b) Counterexample -/

section GlobalGKSAndCounterexample

private lemma gksKappa_eq_one_imp_eq_one {lam : ℝ} {z : ℂ} (hκ : gksKappa lam z = 1)
    (hz : z - 1 + (lam : ℂ) ≠ 0) : z = 1 := by
  rw [gksKappa_apply, div_eq_one_iff_eq hz] at hκ; linear_combination -hκ

private lemma norm_lt_one_of_sub_one_add_eq_zero {lam : ℝ} {z : ℂ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hz : z - 1 + (lam : ℂ) = 0) : ‖z‖ < 1 := by
  have hz_eq : z = ((1 - lam : ℝ) : ℂ) := by push_cast; linear_combination hz
  rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlam1)]
  linarith

/-- No spatially bounded nonzero mode with `‖gksKappa lam z‖ < 1` can have `1 ≤ ‖z‖` (in fact
`‖z‖ < 1` holds for all `0 < α`, `0 < lam ≤ 1`, `0 ≤ w ≤ 1/2`). -/
theorem no_decaying_kappa_ge_one_leftMergeMode {α lam w : ℝ} {z : ℂ} {U : ℤ → ℂ}
    (hα : 0 < α) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2)
    (hmode : IsLeftMergeMode α lam w z U) (hU : ∃ j, U j ≠ 0)
    (hbdd : BddAbove (Set.range fun j : ℤ ↦ ‖U j‖)) (hκ : ‖gksKappa lam z‖ < 1) :
    ‖z‖ < 1 := by
  by_cases hz : z - 1 + (lam : ℂ) = 0
  · exact norm_lt_one_of_sub_one_add_eq_zero hlam0 hlam1 hz
  · have hbdd_tail : BddAbove (Set.range fun k : ℕ ↦ ‖U (-2 - (k : ℤ))‖) := by
      obtain ⟨M, hM⟩ := hbdd
      exact ⟨M, fun y ⟨k, hk⟩ ↦ hk ▸ hM ⟨-2 - (k : ℤ), rfl⟩⟩
    have hU_neg2 : ∀ j ≤ -2, U j = 0 := fun j hj ↦
      eq_zero_of_le_neg_two_of_norm_kappa_lt_one hmode hlam0.ne' hz hκ hbdd_tail hj
    let v : Fin 2 → ℂ := fun i ↦ if i = 0 then U (-1) else U 0
    have hv : v ≠ 0 := by
      intro hv0
      have hUm1 : U (-1) = 0 := by simpa [v] using congrFun hv0 0
      have hU0 : U 0 = 0 := by simpa [v] using congrFun hv0 1
      obtain ⟨j₀, hj₀⟩ := hU
      rcases Int.lt_trichotomy j₀ (-1) with hj | rfl | hj
      · exact hj₀ (hU_neg2 j₀ (by omega))
      · exact hj₀ hUm1
      · by_cases hj0 : j₀ = 0
        · exact hj₀ (hj0 ▸ hU0)
        · have hn : (j₀.toNat : ℤ) = j₀ := by omega
          have hpow := isLeftMergeMode_nonneg_pow hmode hz j₀.toNat
          rw [hn, hU0, mul_zero] at hpow; exact hj₀ hpow
    have heig : (gksMatrix α lam w).map (algebraMap ℝ ℂ) *ᵥ v = z • v :=
      (isLeftMergeMode_boundary_iff α lam w z (hU_neg2 (-2) le_rfl)).mp
        ⟨(isLeftMergeMode_iff α lam w z U).mp hmode (-1),
          (isLeftMergeMode_iff α lam w z U).mp hmode 0⟩
    exact gksMatrix_eigenvalue_norm_lt_one hα hlam0 hlam1 hw0 hw1 z v hv heig

/-- Absence of unstable growth (`1 < ‖z‖`) for all `0 < α`, `0 < lam ≤ 1`, `0 ≤ w ≤ 1/2`:
every spatially bounded nonzero mode satisfies `‖z‖ ≤ 1`. -/
theorem no_unstable_leftMergeMode {α lam w : ℝ} {z : ℂ} {U : ℤ → ℂ} (hα : 0 < α)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2)
    (hmode : IsLeftMergeMode α lam w z U) (hU : ∃ j, U j ≠ 0)
    (hbdd : BddAbove (Set.range fun j : ℤ ↦ ‖U j‖)) :
    ‖z‖ ≤ 1 := by
  rcases lt_trichotomy ‖gksKappa lam z‖ 1 with hκ | hκ | hκ
  · exact (no_decaying_kappa_ge_one_leftMergeMode hα hlam0 hlam1 hw0 hw1 hmode hU hbdd hκ).le
  · by_cases hlam_lt : lam < 1
    · by_cases hκ1 : gksKappa lam z = 1
      · have hz : z - 1 + (lam : ℂ) ≠ 0 := fun h0 ↦ by
          rw [gksKappa_apply, h0, div_zero] at hκ1; norm_num at hκ1
        rw [gksKappa_eq_one_imp_eq_one hκ1 hz, cnorm_one]
      · exact (norm_lt_one_of_norm_kappa_eq_one hlam0 hlam_lt hκ hκ1).le
    · have hlam_eq : lam = 1 := le_antisymm hlam1 (not_lt.mp hlam_lt)
      subst hlam_eq; exact (norm_eq_one_of_lam_eq_one_of_norm_kappa_eq_one hκ).le
  · exact (norm_lt_one_of_one_lt_norm_kappa hlam0 hlam1 hκ).le

/-- **Global GKS stability theorem** (`0 < α`, `0 < lam < 1`, `0 ≤ w ≤ 1/2`): any spatially
bounded nonzero mode solving `IsLeftMergeMode α lam w z U` with `1 ≤ ‖z‖` must have `z = 1`
and `U` spatially constant (`∀ j, U j = U 0`). -/
theorem gksStability_leftMerge {α lam w : ℝ} {z : ℂ} {U : ℤ → ℂ} (hα : 0 < α)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2)
    (hmode : IsLeftMergeMode α lam w z U) (hU : ∃ j, U j ≠ 0)
    (hbdd : BddAbove (Set.range fun j : ℤ ↦ ‖U j‖)) (hz_ge : 1 ≤ ‖z‖) :
    z = 1 ∧ ∀ j : ℤ, U j = U 0 := by
  have hκ_not_lt : ¬ ‖gksKappa lam z‖ < 1 := fun hκ ↦ not_lt_of_ge hz_ge
    (no_decaying_kappa_ge_one_leftMergeMode hα hlam0 hlam1.le hw0 hw1 hmode hU hbdd hκ)
  have hκ_not_gt : ¬ 1 < ‖gksKappa lam z‖ := fun hκ ↦
    not_lt_of_ge hz_ge (norm_lt_one_of_one_lt_norm_kappa hlam0 hlam1.le hκ)
  have hκ_norm : ‖gksKappa lam z‖ = 1 :=
    le_antisymm (not_lt.mp hκ_not_gt) (not_lt.mp hκ_not_lt)
  have hκ_eq_one : gksKappa lam z = 1 := by
    by_contra hκ_ne
    exact not_lt_of_ge hz_ge (norm_lt_one_of_norm_kappa_eq_one hlam0 hlam1 hκ_norm hκ_ne)
  have hz_ne : z - 1 + (lam : ℂ) ≠ 0 := fun h0 ↦ by
    rw [gksKappa_apply, h0, div_zero] at hκ_eq_one; norm_num at hκ_eq_one
  have hz1 : z = 1 := gksKappa_eq_one_imp_eq_one hκ_eq_one hz_ne
  exact ⟨hz1, eq_const_of_isLeftMergeMode_one_of_pos hα hlam0 hw0 hw1 (hz1 ▸ hmode)⟩

/-- Global GKS stability specialization for the new monotone weights `w = α`
(`0 < α < 1/2`, `0 < lam < 1`). -/
theorem gksStability_leftMerge_monotoneWeights {α lam : ℝ} {z : ℂ} {U : ℤ → ℂ} (hα0 : 0 < α)
    (hα1 : α < 1 / 2) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hmode : IsLeftMergeMode α lam α z U) (hU : ∃ j, U j ≠ 0)
    (hbdd : BddAbove (Set.range fun j : ℤ ↦ ‖U j‖)) (hz_ge : 1 ≤ ‖z‖) :
    z = 1 ∧ ∀ j : ℤ, U j = U 0 :=
  gksStability_leftMerge hα0 hlam0 hlam1 hα0.le hα1.le hmode hU hbdd hz_ge

/-- Global GKS stability specialization for the original SRD weights `w = 1/2`
(`0 < α`, `0 < lam < 1`). -/
theorem gksStability_leftMerge_originalWeights {α lam : ℝ} {z : ℂ} {U : ℤ → ℂ} (hα0 : 0 < α)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmode : IsLeftMergeMode α lam (1 / 2) z U)
    (hU : ∃ j, U j ≠ 0) (hbdd : BddAbove (Set.range fun j : ℤ ↦ ‖U j‖)) (hz_ge : 1 ≤ ‖z‖) :
    z = 1 ∧ ∀ j : ℤ, U j = U 0 :=
  gksStability_leftMerge hα0 hlam0 hlam1 (by norm_num) le_rfl hmode hU hbdd hz_ge

/-- Explicit `lam = 1, z = -1` counterexample mode for Erratum 4(b). -/
noncomputable def gksCounterexampleMode (α w : ℝ) (j : ℤ) : ℂ :=
  let denom : ℝ := 1 + 2 * α - 2 * w
  let c : ℝ := -(1 - 2 * w + 2 * α * w) / denom
  let d : ℝ := -(1 - 2 * w) / denom
  if j ≤ -2 then (-1 : ℂ) ^ j
  else if j = -1 then (c : ℂ)
  else if j = 0 then (d : ℂ)
  else (-1 : ℂ) ^ j * (d : ℂ)

/-- Definitional unfolding of `gksCounterexampleMode`. -/
theorem gksCounterexampleMode_def (α w : ℝ) :
    gksCounterexampleMode α w = fun j ↦
      let denom : ℝ := 1 + 2 * α - 2 * w
      let c : ℝ := -(1 - 2 * w + 2 * α * w) / denom
      let d : ℝ := -(1 - 2 * w) / denom
      if j ≤ -2 then (-1 : ℂ) ^ j
      else if j = -1 then (c : ℂ)
      else if j = 0 then (d : ℂ)
      else (-1 : ℂ) ^ j * (d : ℂ) := rfl

/-- Pointwise evaluation of `gksCounterexampleMode`. -/
@[simp, grind =]
theorem gksCounterexampleMode_apply (α w : ℝ) (j : ℤ) :
    gksCounterexampleMode α w j =
      let denom : ℝ := 1 + 2 * α - 2 * w
      let c : ℝ := -(1 - 2 * w + 2 * α * w) / denom
      let d : ℝ := -(1 - 2 * w) / denom
      if j ≤ -2 then (-1 : ℂ) ^ j
      else if j = -1 then (c : ℂ)
      else if j = 0 then (d : ℂ)
      else (-1 : ℂ) ^ j * (d : ℂ) := rfl

/-- Evaluation of `gksCounterexampleMode` at `j = -2`. -/
theorem gksCounterexampleMode_neg_two (α w : ℝ) :
    gksCounterexampleMode α w (-2) = 1 := by
  simp [gksCounterexampleMode_apply]

/-- Evaluation of `gksCounterexampleMode` at `j = -1`. -/
theorem gksCounterexampleMode_neg_one (α w : ℝ) :
    gksCounterexampleMode α w (-1) =
      ((-(1 - 2 * w + 2 * α * w) / (1 + 2 * α - 2 * w) : ℝ) : ℂ) := by
  simp [gksCounterexampleMode_apply]

/-- Evaluation of `gksCounterexampleMode` at `j = 0`. -/
theorem gksCounterexampleMode_zero (α w : ℝ) :
    gksCounterexampleMode α w 0 =
      ((-(1 - 2 * w) / (1 + 2 * α - 2 * w) : ℝ) : ℂ) := by
  simp [gksCounterexampleMode_apply]

private lemma counterexample_clear_v_d {V D x y : ℝ} (hV : V ≠ 0) :
    V * D * (x / V * y) = D * (x * y) := by
  calc V * D * (x / V * y) = D * (V * (x / V) * y) := by ring
    _ = D * (x * y) := by rw [mul_div_cancel₀ _ hV]

private lemma counterexample_clear_d_lhs {D a b : ℝ} (hD : D ≠ 0) : D * (a * (b / D)) = a * b := by
  calc D * (a * (b / D)) = a * (D * (b / D)) := by ring
    _ = a * b := by rw [mul_div_cancel₀ _ hD]

private lemma counterexample_clear_d_neg {V D b : ℝ} (hD : D ≠ 0) :
    V * D * -(-b / D) = V * b := by
  rw [neg_div, neg_neg, mul_assoc, mul_div_cancel₀ _ hD]

/-- **Erratum 4(b) counterexample** (`main.tex:1061–1062, 1121–1125`): at the CFL endpoint
`lam = 1`, for every `0 < α` and `0 ≤ w ≤ 1/2`, `gksCounterexampleMode α w` is a spatially
bounded (`‖U j‖ ≤ 1`), nonzero (`U (-2) = 1`), non-constant (`U 0 ≠ U (-2)`) mode satisfying
`IsLeftMergeMode α 1 w (-1) U` with `‖(-1 : ℂ)‖ = 1` and `(-1 : ℂ) ≠ 1`. -/
theorem erratum_4b_counterexample {α w : ℝ} (hα : 0 < α) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    let U := gksCounterexampleMode α w
    IsLeftMergeMode α 1 w (-1) U ∧ (∀ j : ℤ, ‖U j‖ ≤ 1) ∧
      BddAbove (Set.range fun j : ℤ ↦ ‖U j‖) ∧ U (-2) = 1 ∧ U (-2) ≠ 0 ∧ U 0 ≠ U (-2) ∧
      ‖(-1 : ℂ)‖ = 1 ∧ (-1 : ℂ) ≠ 1 := by
  intro U
  have hden_pos : 0 < 1 + 2 * α - 2 * w := by linarith
  have hV_pos : 0 < 1 + α - w := by linarith
  let c : ℝ := -(1 - 2 * w + 2 * α * w) / (1 + 2 * α - 2 * w)
  let d : ℝ := -(1 - 2 * w) / (1 + 2 * α - 2 * w)
  have hmode : IsLeftMergeMode α 1 w (-1) U := by
    rw [isLeftMergeMode_iff]
    intro j
    have hzpow_pred : ∀ m : ℤ, (-1 : ℂ) ^ (m - 1) = -((-1 : ℂ) ^ m) := fun m ↦ by
      rw [zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
    rcases Int.lt_trichotomy j (-1) with hj_lt | rfl | hj_gt
    · have hj2 : j ≤ -2 := by omega
      rw [leftMergeStepℂ_of_le_neg_two hj2]
      simp only [U, gksCounterexampleMode_apply, hj2, ↓reduceIte, show j - 1 ≤ -2 by omega]
      push_cast; rw [hzpow_pred j]; ring
    · rw [leftMergeStepℂ_neg_one]; dsimp only [U]
      rw [gksCounterexampleMode_neg_one, gksCounterexampleMode_zero,
        gksCounterexampleMode_neg_two]
      have hreal : (1 - w + α * w - α * 1 * w) / (1 + α - w) * c +
          (1 - w) * (α - 1) / (1 + α - w) * d +
          (1 - w + α * w) * 1 / (1 + α - w) * 1 = -c := by
        apply mul_left_cancel₀ (mul_ne_zero hV_pos.ne' hden_pos.ne'); dsimp [c, d]
        simp only [mul_add, counterexample_clear_v_d hV_pos.ne',
          counterexample_clear_d_lhs hden_pos.ne', counterexample_clear_d_neg hden_pos.ne']; ring
      have hcplx := congrArg ((↑) : ℝ → ℂ) hreal
      push_cast at hcplx; simpa [c, d] using hcplx
    · by_cases hj0 : j = 0
      · subst hj0; rw [leftMergeStepℂ_zero]; dsimp only [U]
        rw [gksCounterexampleMode_neg_one, gksCounterexampleMode_zero,
          gksCounterexampleMode_neg_two]
        have hreal : (1 + (1 - w) * (1 - 1)) / (1 + α - w) * c +
            (α - 1) / (1 + α - w) * d + (1 - w) * 1 / (1 + α - w) * 1 = -d := by
          apply mul_left_cancel₀ (mul_ne_zero hV_pos.ne' hden_pos.ne'); dsimp [c, d]
          simp only [mul_add, counterexample_clear_v_d hV_pos.ne',
            counterexample_clear_d_lhs hden_pos.ne', counterexample_clear_d_neg hden_pos.ne']; ring
        have hcplx := congrArg ((↑) : ℝ → ℂ) hreal
        push_cast at hcplx; simpa [c, d] using hcplx
      · rw [leftMergeStepℂ_of_one_le (by omega)]
        have hUj : U j = (-1 : ℂ) ^ j * (d : ℂ) := by
          simp [U, gksCounterexampleMode_apply, show ¬ j ≤ -2 by omega, show j ≠ -1 by omega,
            hj0, d]
        have hUjm1 : U (j - 1) = -((-1 : ℂ) ^ j * (d : ℂ)) := by
          by_cases hj1_eq : j = 1
          · subst hj1_eq; dsimp only [U]
            rw [show (1 : ℤ) - 1 = 0 by rfl, gksCounterexampleMode_zero]; norm_num [d]
          · simp only [U, gksCounterexampleMode_apply, show ¬ j - 1 ≤ -2 by omega,
              show j - 1 ≠ -1 by omega, show j - 1 ≠ 0 by omega, ↓reduceIte, d]
            rw [hzpow_pred j]; ring
        rw [hUj, hUjm1]; push_cast; ring
  have hnorm_le : ∀ j : ℤ, ‖U j‖ ≤ 1 := by
    have hc_abs : |c| ≤ 1 := by
      have hc_num_le : 1 - 2 * w + 2 * α * w ≤ 1 + 2 * α - 2 * w := by nlinarith
      rw [abs_le]
      refine ⟨neg_le_of_neg_le ?_,
        (div_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonneg hα.le hw0])
          hden_pos.le).trans zero_le_one⟩
      dsimp [c]; rw [neg_div, neg_neg]; exact (div_le_one hden_pos).mpr hc_num_le
    have hd_abs : |d| ≤ 1 := by
      rw [abs_le]
      refine ⟨neg_le_of_neg_le ?_, (div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le).trans
        zero_le_one⟩
      dsimp [d]; rw [neg_div, neg_neg]; exact (div_le_one hden_pos).mpr (by linarith)
    intro j
    have hzpow_norm : ‖(-1 : ℂ) ^ j‖ = 1 := by
      rw [Complex.norm_zpow, norm_neg, norm_one, one_zpow]
    dsimp only [U]; rw [gksCounterexampleMode_apply]; split_ifs
    · exact hzpow_norm.le
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hc_abs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hd_abs
    · rw [Complex.norm_mul, hzpow_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hd_abs
  have hU0_ne : U 0 ≠ U (-2) := by
    dsimp only [U]; rw [gksCounterexampleMode_zero, gksCounterexampleMode_neg_two]
    intro heq
    have hd_real : d = 1 := Complex.ofReal_injective (by simpa [d] using heq)
    have hd_nonpos : d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
    linarith
  exact ⟨hmode, hnorm_le, ⟨1, fun y ⟨j, hj⟩ ↦ hj ▸ hnorm_le j⟩,
    gksCounterexampleMode_neg_two α w,
    by dsimp only [U]; rw [gksCounterexampleMode_neg_two]; exact one_ne_zero,
    hU0_ne, (norm_neg _).trans norm_one, by norm_num⟩

/-- Specialization of `erratum_4b_counterexample` to the original SRD weights `w = 1/2` (`0 < α`):
`c = -1/2`, `d = 0`, and `U j = 0` for all `j ≥ 0`. -/
theorem erratum_4b_originalWeights {α : ℝ} (hα : 0 < α) :
    let U := gksCounterexampleMode α (1 / 2)
    IsLeftMergeMode α 1 (1 / 2) (-1) U ∧ (∀ j : ℤ, ‖U j‖ ≤ 1) ∧
      U (-2) = 1 ∧ U (-1) = ((-1 / 2 : ℝ) : ℂ) ∧ (∀ j : ℤ, 0 ≤ j → U j = 0) := by
  have h := erratum_4b_counterexample hα (by norm_num) le_rfl
  refine ⟨h.1, h.2.1, h.2.2.2.1, ?_, ?_⟩
  · rw [gksCounterexampleMode_neg_one]
    have hreal : -(1 - 2 * (1 / 2 : ℝ) + 2 * α * (1 / 2)) / (1 + 2 * α - 2 * (1 / 2)) =
        -1 / 2 := by
      have hnum : -(1 - 2 * (1 / 2 : ℝ) + 2 * α * (1 / 2)) = -α := by ring
      have hden : 1 + 2 * α - 2 * (1 / 2 : ℝ) = 2 * α := by ring
      rw [hnum, hden, neg_div, div_mul_cancel_right₀ hα.ne', neg_div]; norm_num
    exact congrArg ((↑) : ℝ → ℂ) hreal
  · intro j hj
    by_cases hj0 : j = 0
    · subst hj0; rw [gksCounterexampleMode_zero]; norm_num
    · simp only [gksCounterexampleMode_apply, show ¬ j ≤ -2 by omega, show j ≠ -1 by omega,
        hj0, ↓reduceIte]
      norm_num

/-- Specialization of `erratum_4b_counterexample` to the new monotone weights `w = α`
(`0 < α ≤ 1/2`): `c = -(1 - 2*α + 2*α^2)` and `d = -(1 - 2*α)`. -/
theorem erratum_4b_monotoneWeights {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    let U := gksCounterexampleMode α α
    IsLeftMergeMode α 1 α (-1) U ∧ (∀ j : ℤ, ‖U j‖ ≤ 1) ∧ U (-2) = 1 ∧
      U (-1) = ((-(1 - 2 * α + 2 * α ^ 2) : ℝ) : ℂ) ∧ U 0 = ((-(1 - 2 * α) : ℝ) : ℂ) := by
  have h := erratum_4b_counterexample hα0 hα0.le hα1
  refine ⟨h.1, h.2.1, h.2.2.2.1, ?_, ?_⟩
  · rw [gksCounterexampleMode_neg_one]
    exact congrArg ((↑) : ℝ → ℂ) (by ring)
  · rw [gksCounterexampleMode_zero]
    exact congrArg ((↑) : ℝ → ℂ) (by ring)

end GlobalGKSAndCounterexample

end Papers.arxiv_2308_16332
