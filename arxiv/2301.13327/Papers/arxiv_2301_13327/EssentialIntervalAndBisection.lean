module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, Helmut Maurer,
   "Optimization Over the Pareto Front of Nonconvex Multi-objective Optimal Control Problems",
   arXiv:2301.13327, https://arxiv.org/abs/2301.13327. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13327.ProblemFormulation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Essential Interval of Weights, Local Optimality Conditions, and Bisection Algorithm

This module formalizes Section 3 of Kaya and
Maurer, *Optimization Over the Pareto Front of Nonconvex Multi-objective Optimal Control Problems*
(`arXiv:2301.13327`):

- **Essential interval of weights `[w₀, w_f] ⊂ [0, 1]` (Section 3.1, `\eqref{w0wf}`)**:
  definitions `essentialWeightStart` (`w₀`) and `essentialWeightEnd` (`w_f`), strict containment
  `0 < w₀ ≤ w_f < 1`, ray equalization identities `essentialWeightStart_ray_eq` and
  `essentialWeightEnd_ray_eq`, boundary Pareto optimality invariance on `[0, w₀]` and `[w_f, 1]`
  (`boundaryPointTwo_isChebyshevMin_of_le_w0`, `boundaryPointOne_isChebyshevMin_of_ge_wf`),
  restriction of scalar minimization from `[0, 1]` to `[w₀, w_f]`
  (`isMinOn_Icc_unit_of_isMinOn_essential`), and exact equivalence with bi-level `(OPF)`
  (`isOPFOptimal_Icc_unit_of_essential`).
- **First-order local optimality conditions (`Fact 1`) and Three Endpoint Cases
  (`Remark 2`)**: sufficient conditions for strict local minimization at
  interior points (`isStrictLocalMinOn_interior_of_deriv_sign_change`) and at endpoints using
  one-sided interval derivatives `HasDerivWithinAt` / `derivWithin` on `[w₀, w_f]`
  (`isStrictLocalMinOn_left_of_deriv_pos`, `isStrictLocalMinOn_right_of_deriv_neg`,
  `isStrictLocalMinOn_left_of_deriv_right_pos`, `isStrictLocalMinOn_right_of_deriv_left_neg`),
  interior stationarity under opposite endpoint derivative signs (`Case I`,
  `exists_deriv_eq_zero_of_mul_neg`), and strict endpoint local optimality under matching endpoint
  derivative signs (`Case II`, `endpoint_isStrictLocalMinOn_of_mul_pos`).
- **Finite-difference derivative `\eqref{difference}` and Bisection Method (`Algorithm 1`)**:
  forward/backward finite-difference operator `finiteDiffDeriv` with uniform
  first-order error bound against `derivWithin` (`abs_finiteDiffDeriv_sub_deriv_le`), bisection
  iteration `bisectionIter` and midpoint `bisectionMidpoint`, bracket preservation
  (`bisectionIter_bracket`), convergence rate `|c_k - w*| ≤ (w_f - w₀) / 2^{k+1}`
  (`bisectionIter_exists_root`), finite-difference approximate stationarity / root convergence
  (`bisectionIter_finiteDiff_approx_root`), iteration complexity bound
  (`bisectionIter_half_width_lt`), and unconditional non-degenerate non-vacuity witnesses.

## Main declarations

- `essentialWeightStart`, `essentialWeightEnd`, `essentialWeightStart_pos`,
  `essentialWeightEnd_lt_one`, `essentialWeightStart_le_essentialWeightEnd`,
  `essentialWeightStart_ray_eq`, `essentialWeightEnd_ray_eq`,
  `boundaryPointTwo_isChebyshevMin_of_le_w0`, `boundaryPointOne_isChebyshevMin_of_ge_wf`,
  `isMinOn_Icc_unit_of_isMinOn_essential`, `isOPFOptimal_Icc_unit_of_essential`.
- `IsStrictLocalMinOn`, `isStrictLocalMinOn_interior_of_deriv_sign_change`,
  `isStrictLocalMinOn_left_of_deriv_pos`, `isStrictLocalMinOn_right_of_deriv_neg`,
  `isStrictLocalMinOn_left_of_deriv_right_pos`, `isStrictLocalMinOn_right_of_deriv_left_neg`.
- `exists_deriv_eq_zero_of_mul_neg`, `endpoint_isStrictLocalMinOn_of_mul_pos`.
- `finiteDiffDeriv`, `abs_finiteDiffDeriv_sub_deriv_le`,
  `bisectionStep`, `bisectionIter`, `bisectionMidpoint`,
  `bisectionIter_ordered`, `bisectionIter_width`, `bisectionIter_bracket`,
  `bisectionIter_exists_root`, `bisectionIter_finiteDiff_approx_root`,
  `bisectionIter_half_width_lt`.
- `exists_essentialInterval_OPF_witness`, `exists_bisection_quadratic_witness`,
  `exists_endpoint_abs_witness`.

## Source correspondence

- `optim_over_PF.tex` (`arXiv:2301.13327`, Section 3):
  - Essential interval of weights `\eqref{w0wf}` and Figure 1:
    `essentialWeightStart`, `essentialWeightEnd`, `essentialWeightStart_pos`,
    `essentialWeightEnd_lt_one`, `essentialWeightStart_le_essentialWeightEnd`,
    `essentialWeightStart_ray_eq`, `essentialWeightEnd_ray_eq`,
    `boundaryPointTwo_isChebyshevMin_of_le_w0`, `boundaryPointOne_isChebyshevMin_of_ge_wf`,
    `isOPFOptimal_Icc_unit_of_essential`.
  - Fact 1 (`\label{loc_min}`, `\eqref{Fermat}`, `\eqref{deriv_test}`):
    `IsStrictLocalMinOn`, `isStrictLocalMinOn_interior_of_deriv_sign_change`,
    `isStrictLocalMinOn_left_of_deriv_pos`, `isStrictLocalMinOn_right_of_deriv_neg`,
    `isStrictLocalMinOn_left_of_deriv_right_pos`, `isStrictLocalMinOn_right_of_deriv_left_neg`.
  - Remark 2 (`\label{rem:3cases}`, Cases I–II):
    `exists_deriv_eq_zero_of_mul_neg`, `endpoint_isStrictLocalMinOn_of_mul_pos`.
  - Finite-difference formula `\eqref{difference}` and Algorithm 1:
    `finiteDiffDeriv`, `abs_finiteDiffDeriv_sub_deriv_le`, `bisectionStep`, `bisectionIter`,
    `bisectionMidpoint`, `bisectionIter_ordered`, `bisectionIter_width`,
    `bisectionIter_bracket`, `bisectionIter_exists_root`,
    `bisectionIter_finiteDiff_approx_root`, `bisectionIter_half_width_lt`.

## Formalization Notes

- Fact 1 (`\label{loc_min}`, lines 432–450): the sufficient directions formalized here hold for
  every differentiable objective `F`, whereas the converse ("only if") fails for oscillatory `C¹`
  strict local minimizers such as `F(w) = w⁴ (2 + sin(1 / w))` around `w* = 0`; see
  `Papers.arxiv-2301.13327.SourceErrataCounterexamples` and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter Set Topology Multiobjective

namespace Papers.arxiv_2301_13327

/-! ### Essential interval of weights `[w₀, w_f]` (Section 3.1, `\eqref{w0wf}`) -/

section EssentialInterval

/-- Left endpoint `w₀` of the essential subinterval of weights (equation `\eqref{w0wf}`):
`w₀ = (φ₂* - β₂*) / ((φ̄₁ - β₁*) + (φ₂* - β₂*))`. -/
noncomputable def essentialWeightStart (φ₂Star φ₁Bar β₁Star β₂Star : ℝ) : ℝ :=
  (φ₂Star - β₂Star) / ((φ₁Bar - β₁Star) + (φ₂Star - β₂Star))

/-- Definitional equality for `essentialWeightStart`. -/
theorem essentialWeightStart_def (φ₂Star φ₁Bar β₁Star β₂Star : ℝ) :
    essentialWeightStart φ₂Star φ₁Bar β₁Star β₂Star =
      (φ₂Star - β₂Star) / ((φ₁Bar - β₁Star) + (φ₂Star - β₂Star)) := rfl

/-- Right endpoint `w_f` of the essential subinterval of weights (equation `\eqref{w0wf}`):
`w_f = (φ̄₂ - β₂*) / ((φ₁* - β₁*) + (φ̄₂ - β₂*))`. -/
noncomputable def essentialWeightEnd (φ₁Star φ₂Bar β₁Star β₂Star : ℝ) : ℝ :=
  (φ₂Bar - β₂Star) / ((φ₁Star - β₁Star) + (φ₂Bar - β₂Star))

/-- Definitional equality for `essentialWeightEnd`. -/
theorem essentialWeightEnd_def (φ₁Star φ₂Bar β₁Star β₂Star : ℝ) :
    essentialWeightEnd φ₁Star φ₂Bar β₁Star β₂Star =
      (φ₂Bar - β₂Star) / ((φ₁Star - β₁Star) + (φ₂Bar - β₂Star)) := rfl

/-- Strict positivity `0 < w₀` whenever `β₁* < φ̄₁` and `β₂* < φ₂*`. -/
theorem essentialWeightStart_pos {φ₂Star φ₁Bar β₁Star β₂Star : ℝ}
    (h₁ : β₁Star < φ₁Bar) (h₂ : β₂Star < φ₂Star) :
    0 < essentialWeightStart φ₂Star φ₁Bar β₁Star β₂Star :=
  div_pos (sub_pos.mpr h₂) (add_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))

/-- Strict upper bound `w_f < 1` whenever `β₁* < φ₁*` and `β₂* < φ̄₂`. -/
theorem essentialWeightEnd_lt_one {φ₁Star φ₂Bar β₁Star β₂Star : ℝ}
    (h₁ : β₁Star < φ₁Star) (h₂ : β₂Star < φ₂Bar) :
    essentialWeightEnd φ₁Star φ₂Bar β₁Star β₂Star < 1 := by
  rw [essentialWeightEnd_def, div_lt_one (add_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))]
  linarith

/-- Ordering `w₀ ≤ w_f` of the essential subinterval endpoints whenever `β₁* < φ₁* ≤ φ̄₁` and
`β₂* < φ₂* ≤ φ̄₂`. -/
theorem essentialWeightStart_le_essentialWeightEnd
    {φ₁Star φ₂Star φ₁Bar φ₂Bar β₁Star β₂Star : ℝ}
    (hβ₁ : β₁Star < φ₁Star) (hβ₂ : β₂Star < φ₂Star)
    (h₁ : φ₁Star ≤ φ₁Bar) (h₂ : φ₂Star ≤ φ₂Bar) :
    essentialWeightStart φ₂Star φ₁Bar β₁Star β₂Star ≤
      essentialWeightEnd φ₁Star φ₂Bar β₁Star β₂Star := by
  rw [essentialWeightStart_def, essentialWeightEnd_def,
    div_le_div_iff₀ (add_pos (sub_pos.mpr (hβ₁.trans_le h₁)) (sub_pos.mpr hβ₂))
      (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr (hβ₂.trans_le h₂)))]
  nlinarith

/-- Ray equalization at `w₀` (Figure 1):
`w₀ * (φ̄₁ - β₁*) = (1 - w₀) * (φ₂* - β₂*)`. -/
theorem essentialWeightStart_ray_eq {φ₂Star φ₁Bar β₁Star β₂Star : ℝ}
    (hden : (φ₁Bar - β₁Star) + (φ₂Star - β₂Star) ≠ 0) :
    essentialWeightStart φ₂Star φ₁Bar β₁Star β₂Star * (φ₁Bar - β₁Star) =
      (1 - essentialWeightStart φ₂Star φ₁Bar β₁Star β₂Star) * (φ₂Star - β₂Star) := by
  rw [essentialWeightStart_def]
  field_simp [hden]
  ring

/-- Ray equalization at `w_f` (Figure 1):
`w_f * (φ₁* - β₁*) = (1 - w_f) * (φ̄₂ - β₂*)`. -/
theorem essentialWeightEnd_ray_eq {φ₁Star φ₂Bar β₁Star β₂Star : ℝ}
    (hden : (φ₁Star - β₁Star) + (φ₂Bar - β₂Star) ≠ 0) :
    essentialWeightEnd φ₁Star φ₂Bar β₁Star β₂Star * (φ₁Star - β₁Star) =
      (1 - essentialWeightEnd φ₁Star φ₂Bar β₁Star β₂Star) * (φ₂Bar - β₂Star) := by
  rw [essentialWeightEnd_def]
  field_simp [hden]
  ring

/-- **Boundary Pareto invariance on `[0, w₀]` (Section 3.1, line 411)**:
if `z₂ ∈ X` attains the second ideal cost `mayerObj φ z₂ = ![φ̄₁, φ₂*]` (`φ₂* ≤ mayerObj φ z 1`
for all `z ∈ X`), then for every weight `w ∈ [0, w₀]`, `z₂` globally minimizes the bi-objective
utopian Chebyshev scalarization `(P_w)` with weights `![w, 1 - w]` over `X`. -/
theorem boundaryPointTwo_isChebyshevMin_of_le_w0 {n m : ℕ}
    {X : Set (Trajectory n m)} {φ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {β₁Star β₂Star φ₁Bar φ₂Star w : ℝ} {z₂ : Trajectory n m}
    (hz₂ : z₂ ∈ X)
    (hval₁ : mayerObj φ z₂ 0 = φ₁Bar)
    (hval₂ : mayerObj φ z₂ 1 = φ₂Star)
    (hβ₁ : β₁Star < φ₁Bar)
    (hβ₂ : β₂Star < φ₂Star)
    (hideal₂ : ∀ z ∈ X, φ₂Star ≤ mayerObj φ z 1)
    (hβ_all : ∀ z ∈ X, ∀ i, ![β₁Star, β₂Star] i ≤ mayerObj φ z i)
    (hw : w ∈ Icc 0 (essentialWeightStart φ₂Star φ₁Bar β₁Star β₂Star)) :
    IsMinOn (utopiaChebyshevScalarObj φ ![β₁Star, β₂Star] ![w, 1 - w]) X z₂ := by
  have hw_le : w ≤ essentialWeightStart φ₂Star φ₁Bar β₁Star β₂Star := hw.2
  have hw_le_one : w ≤ 1 := hw_le.trans
    ((div_lt_one (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂))).mpr (by linarith)).le
  have hden : 0 < (φ₁Bar - β₁Star) + (φ₂Star - β₂Star) :=
    add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂)
  have hcross : w * (φ₁Bar - β₁Star) ≤ (1 - w) * (φ₂Star - β₂Star) := by
    rw [essentialWeightStart_def, le_div_iff₀ hden] at hw_le
    linarith
  have heval_z₂ :
      utopiaChebyshevScalarObj φ ![β₁Star, β₂Star] ![w, 1 - w] z₂ =
        (1 - w) * (φ₂Star - β₂Star) := by
    rw [utopiaChebyshevScalarObj_def, chebyshevObj_eq_sup'_sub (hβ_all z₂ hz₂)]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hval₁, hcross]
      · simp only [Fin.mk_one]; rw [hval₂]; rfl
    · have h1_eq : (1 - w) * (φ₂Star - β₂Star) =
          ![w, 1 - w] 1 * (mayerObj φ z₂ 1 - ![β₁Star, β₂Star] 1) := by
        rw [hval₂]; rfl
      exact h1_eq.trans_le
        (Finset.le_sup' (fun i : Fin 2 ↦ ![w, 1 - w] i * (mayerObj φ z₂ i - ![β₁Star, β₂Star] i))
          (Finset.mem_univ 1))
  refine isMinOn_iff.mpr fun z hz ↦ ?_
  rw [heval_z₂, utopiaChebyshevScalarObj_def, chebyshevObj_eq_sup'_sub (hβ_all z hz)]
  have h1_le : (1 - w) * (φ₂Star - β₂Star) ≤ (1 - w) * (mayerObj φ z 1 - β₂Star) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hideal₂ z hz) β₂Star) (sub_nonneg.mpr hw_le_one)
  have hle_sup :
      ![w, 1 - w] 1 * (mayerObj φ z 1 - ![β₁Star, β₂Star] 1) ≤
        Finset.univ.sup' Finset.univ_nonempty
          fun i ↦ ![w, 1 - w] i * (mayerObj φ z i - ![β₁Star, β₂Star] i) :=
    Finset.le_sup' (fun i ↦ ![w, 1 - w] i * (mayerObj φ z i - ![β₁Star, β₂Star] i))
      (Finset.mem_univ 1)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hle_sup
  exact h1_le.trans hle_sup

/-- **Boundary Pareto invariance on `[w_f, 1]` (Section 3.1, line 411)**:
if `z₁ ∈ X` attains the first ideal cost `mayerObj φ z₁ = ![φ₁*, φ̄₂]` (`φ₁* ≤ mayerObj φ z 0`
for all `z ∈ X`), then for every weight `w ∈ [w_f, 1]`, `z₁` globally minimizes the bi-objective
utopian Chebyshev scalarization `(P_w)` with weights `![w, 1 - w]` over `X`. -/
theorem boundaryPointOne_isChebyshevMin_of_ge_wf {n m : ℕ}
    {X : Set (Trajectory n m)} {φ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {β₁Star β₂Star φ₁Star φ₂Bar w : ℝ} {z₁ : Trajectory n m}
    (hz₁ : z₁ ∈ X)
    (hval₁ : mayerObj φ z₁ 0 = φ₁Star)
    (hval₂ : mayerObj φ z₁ 1 = φ₂Bar)
    (hβ₁ : β₁Star < φ₁Star)
    (hβ₂ : β₂Star < φ₂Bar)
    (hideal₁ : ∀ z ∈ X, φ₁Star ≤ mayerObj φ z 0)
    (hβ_all : ∀ z ∈ X, ∀ i, ![β₁Star, β₂Star] i ≤ mayerObj φ z i)
    (hw : w ∈ Icc (essentialWeightEnd φ₁Star φ₂Bar β₁Star β₂Star) 1) :
    IsMinOn (utopiaChebyshevScalarObj φ ![β₁Star, β₂Star] ![w, 1 - w]) X z₁ := by
  have hw_ge : essentialWeightEnd φ₁Star φ₂Bar β₁Star β₂Star ≤ w := hw.1
  have hw0 : 0 ≤ w :=
    (div_pos (sub_pos.mpr hβ₂) (add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂))).le.trans hw_ge
  have hden : 0 < (φ₁Star - β₁Star) + (φ₂Bar - β₂Star) :=
    add_pos (sub_pos.mpr hβ₁) (sub_pos.mpr hβ₂)
  have hcross : (1 - w) * (φ₂Bar - β₂Star) ≤ w * (φ₁Star - β₁Star) := by
    rw [essentialWeightEnd_def, div_le_iff₀ hden] at hw_ge
    linarith
  have heval_z₁ :
      utopiaChebyshevScalarObj φ ![β₁Star, β₂Star] ![w, 1 - w] z₁ =
        w * (φ₁Star - β₁Star) := by
    rw [utopiaChebyshevScalarObj_def, chebyshevObj_eq_sup'_sub (hβ_all z₁ hz₁)]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, hval₁, le_rfl]
      · simp only [Fin.mk_one]; rw [hval₂]; exact hcross
    · have h0_eq : w * (φ₁Star - β₁Star) =
          ![w, 1 - w] 0 * (mayerObj φ z₁ 0 - ![β₁Star, β₂Star] 0) := by
        rw [hval₁]; rfl
      exact h0_eq.trans_le
        (Finset.le_sup' (fun i : Fin 2 ↦ ![w, 1 - w] i * (mayerObj φ z₁ i - ![β₁Star, β₂Star] i))
          (Finset.mem_univ 0))
  refine isMinOn_iff.mpr fun z hz ↦ ?_
  rw [heval_z₁, utopiaChebyshevScalarObj_def, chebyshevObj_eq_sup'_sub (hβ_all z hz)]
  have h0_le : w * (φ₁Star - β₁Star) ≤ w * (mayerObj φ z 0 - β₁Star) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hideal₁ z hz) β₁Star) hw0
  have hle_sup :
      ![w, 1 - w] 0 * (mayerObj φ z 0 - ![β₁Star, β₂Star] 0) ≤
        Finset.univ.sup' Finset.univ_nonempty
          fun i ↦ ![w, 1 - w] i * (mayerObj φ z i - ![β₁Star, β₂Star] i) :=
    Finset.le_sup' (fun i ↦ ![w, 1 - w] i * (mayerObj φ z i - ![β₁Star, β₂Star] i))
      (Finset.mem_univ 0)
  simp only [Matrix.cons_val_zero] at hle_sup
  exact h0_le.trans hle_sup

/-- **Reduction of search interval from `[0, 1]` to the essential interval `[w₀, w_f]`**:
if `F : ℝ → ℝ` is constant on `[0, w₀]` and on `[w_f, 1]`, then any minimizer `wStar ∈ [w₀, w_f]`
of `F` over `[w₀, w_f]` is a global minimizer of `F` over `[0, 1]`. -/
theorem isMinOn_Icc_unit_of_isMinOn_essential {F : ℝ → ℝ} {w₀ w_f wStar : ℝ}
    (hconst_left : ∀ w ∈ Icc 0 w₀, F w = F w₀)
    (hconst_right : ∀ w ∈ Icc w_f 1, F w = F w_f)
    (hwStar : wStar ∈ Icc w₀ w_f)
    (hmin : IsMinOn F (Icc w₀ w_f) wStar) :
    IsMinOn F (Icc 0 1) wStar := by
  refine isMinOn_iff.mpr fun w hw ↦ ?_
  rcases le_or_gt w w₀ with hle₀ | hgt₀
  · rw [hconst_left w ⟨hw.1, hle₀⟩]
    exact hmin ⟨le_rfl, hwStar.1.trans hwStar.2⟩
  · rcases le_or_gt w w_f with hlef | hgtf
    · exact hmin ⟨hgt₀.le, hlef⟩
    · rw [hconst_right w ⟨hgtf.le, hw.2⟩]
      exact hmin ⟨hwStar.1.trans hwStar.2, le_rfl⟩

/-- **Equivalence between essential-interval minimization and `(OPF)` over `[0, 1]`
(Section 3.1, lines 385–415)**:
given boundary trajectories `z₁, z₂ ∈ X` attaining ideal/boundary costs `(φ₁*, φ̄₂)` and
`(φ̄₁, φ₂*)` with `β₁* < φ₁* ≤ φ̄₁` and `β₂* < φ₂* ≤ φ̄₂`, and a selector
`sol : ℝ → Trajectory n m` that uniquely minimizes `utopiaChebyshevScalarObj φ ![β₁*, β₂*]
![w, 1 - w]` over `X` for every `w ∈ [0, 1]`, a weight `wStar ∈ [w₀, w_f]` minimizes
`F(w) := φ₀(sol w)` over `[w₀, w_f]` if and only if `(![wStar, 1 - wStar], sol wStar)` solves
the bi-level problem `(OPF)` over the weight segment `(fun w ↦ ![w, 1 - w]) '' Icc 0 1`. -/
theorem isOPFOptimal_Icc_unit_of_essential {n m : ℕ}
    {X : Set (Trajectory n m)} {φ : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {β₁Star β₂Star φ₁Star φ₂Star φ₁Bar φ₂Bar : ℝ} {φ₀ : Trajectory n m → ℝ}
    {z₁ z₂ : Trajectory n m} {sol : ℝ → Trajectory n m} {wStar : ℝ}
    (hz₁ : z₁ ∈ X) (hz₂ : z₂ ∈ X)
    (hval₁₀ : mayerObj φ z₁ 0 = φ₁Star) (hval₁₁ : mayerObj φ z₁ 1 = φ₂Bar)
    (hval₂₀ : mayerObj φ z₂ 0 = φ₁Bar) (hval₂₁ : mayerObj φ z₂ 1 = φ₂Star)
    (hβ₁ : β₁Star < φ₁Star) (hβ₂ : β₂Star < φ₂Star)
    (hideal₁ : ∀ z ∈ X, φ₁Star ≤ mayerObj φ z 0)
    (hideal₂ : ∀ z ∈ X, φ₂Star ≤ mayerObj φ z 1)
    (hsol_mem : ∀ w ∈ Icc (0 : ℝ) 1, sol w ∈ X)
    (hsol_min : ∀ w ∈ Icc (0 : ℝ) 1,
      IsMinOn (utopiaChebyshevScalarObj φ ![β₁Star, β₂Star] ![w, 1 - w]) X (sol w))
    (hsol_uniq : ∀ w ∈ Icc (0 : ℝ) 1, ∀ z ∈ X,
      IsMinOn (utopiaChebyshevScalarObj φ ![β₁Star, β₂Star] ![w, 1 - w]) X z → z = sol w)
    (hwStar : wStar ∈ Icc (essentialWeightStart φ₂Star φ₁Bar β₁Star β₂Star)
      (essentialWeightEnd φ₁Star φ₂Bar β₁Star β₂Star)) :
    IsMinOn (fun w ↦ φ₀ (sol w))
      (Icc (essentialWeightStart φ₂Star φ₁Bar β₁Star β₂Star)
        (essentialWeightEnd φ₁Star φ₂Bar β₁Star β₂Star)) wStar ↔
      IsOPFOptimal X φ ![β₁Star, β₂Star] φ₀ ((fun w : ℝ ↦ ![w, 1 - w]) '' Icc 0 1)
        ![wStar, 1 - wStar] (sol wStar) := by
  let w₀ := essentialWeightStart φ₂Star φ₁Bar β₁Star β₂Star
  let w_f := essentialWeightEnd φ₁Star φ₂Bar β₁Star β₂Star
  have h₁ : φ₁Star ≤ φ₁Bar := hval₂₀ ▸ hideal₁ z₂ hz₂
  have h₂ : φ₂Star ≤ φ₂Bar := hval₁₁ ▸ hideal₂ z₁ hz₁
  have hβ₁_bar : β₁Star < φ₁Bar := hβ₁.trans_le h₁
  have hβ₂_bar : β₂Star < φ₂Bar := hβ₂.trans_le h₂
  have hw₀_pos : 0 < w₀ := essentialWeightStart_pos hβ₁_bar hβ₂
  have hwf_lt : w_f < 1 := essentialWeightEnd_lt_one hβ₁ hβ₂_bar
  have hw_le : w₀ ≤ w_f := essentialWeightStart_le_essentialWeightEnd hβ₁ hβ₂ h₁ h₂
  have hsub_ess : Icc w₀ w_f ⊆ Icc 0 1 := Icc_subset_Icc hw₀_pos.le hwf_lt.le
  have hβ_all : ∀ z ∈ X, ∀ i, ![β₁Star, β₂Star] i ≤ mayerObj φ z i := by
    intro z hz i
    fin_cases i
    · exact hβ₁.le.trans (hideal₁ z hz)
    · exact hβ₂.le.trans (hideal₂ z hz)
  have hsol_left : ∀ w ∈ Icc 0 w₀, sol w = z₂ := by
    intro w hw
    have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1, hw.2.trans (hw_le.trans hwf_lt.le)⟩
    have hz₂_min :
        IsMinOn (utopiaChebyshevScalarObj φ ![β₁Star, β₂Star] ![w, 1 - w]) X z₂ :=
      boundaryPointTwo_isChebyshevMin_of_le_w0 hz₂ hval₂₀ hval₂₁ hβ₁_bar hβ₂ hideal₂ hβ_all hw
    exact (hsol_uniq w hw01 z₂ hz₂ hz₂_min).symm
  have hsol_right : ∀ w ∈ Icc w_f 1, sol w = z₁ := by
    intro w hw
    have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨(hw₀_pos.le.trans hw_le).trans hw.1, hw.2⟩
    have hz₁_min :
        IsMinOn (utopiaChebyshevScalarObj φ ![β₁Star, β₂Star] ![w, 1 - w]) X z₁ :=
      boundaryPointOne_isChebyshevMin_of_ge_wf hz₁ hval₁₀ hval₁₁ hβ₁ hβ₂_bar hideal₁ hβ_all hw
    exact (hsol_uniq w hw01 z₁ hz₁ hz₁_min).symm
  have hconst_left : ∀ w ∈ Icc 0 w₀, φ₀ (sol w) = φ₀ (sol w₀) := by
    intro w hw
    rw [hsol_left w hw, hsol_left w₀ ⟨hw₀_pos.le, le_rfl⟩]
  have hconst_right : ∀ w ∈ Icc w_f 1, φ₀ (sol w) = φ₀ (sol w_f) := by
    intro w hw
    rw [hsol_right w hw, hsol_right w_f ⟨le_rfl, hwf_lt.le⟩]
  let W : Set (Fin 2 → ℝ) := (fun w : ℝ ↦ ![w, 1 - w]) '' Icc 0 1
  let solVec : (Fin 2 → ℝ) → Trajectory n m := fun v ↦ sol (v 0)
  have hW_mem : ∀ v ∈ W, v 0 ∈ Icc (0 : ℝ) 1 ∧ ![v 0, 1 - v 0] = v := by
    rintro v ⟨w, hw, rfl⟩
    exact ⟨hw, rfl⟩
  have hsolVec_mem : ∀ v ∈ W, solVec v ∈ X := fun v hv ↦ hsol_mem (v 0) (hW_mem v hv).1
  have hsolVec_min : ∀ v ∈ W,
      IsMinOn (utopiaChebyshevScalarObj φ ![β₁Star, β₂Star] v) X (solVec v) := by
    intro v hv
    rcases hW_mem v hv with ⟨hw01, hveq⟩
    have hmin := hsol_min (v 0) hw01
    rwa [hveq] at hmin
  have hsolVec_uniq : ∀ v ∈ W, ∀ z ∈ X,
      IsMinOn (utopiaChebyshevScalarObj φ ![β₁Star, β₂Star] v) X z → z = solVec v := by
    intro v hv z hz hzmin
    rcases hW_mem v hv with ⟨hw01, hveq⟩
    rw [← hveq] at hzmin
    exact hsol_uniq (v 0) hw01 z hz hzmin
  have hwStar01 : wStar ∈ Icc (0 : ℝ) 1 := hsub_ess hwStar
  have hvStar : ![wStar, 1 - wStar] ∈ W := ⟨wStar, hwStar01, rfl⟩
  have hopf_equiv :=
    isOPFOptimal_iff_isMinOn_reduced (φ₀ := φ₀) hsolVec_mem hsolVec_min hsolVec_uniq hvStar
  have hunit_equiv : IsMinOn (fun w ↦ φ₀ (sol w)) (Icc w₀ w_f) wStar ↔
      IsMinOn (fun w ↦ φ₀ (sol w)) (Icc 0 1) wStar :=
    ⟨fun hmin ↦ isMinOn_Icc_unit_of_isMinOn_essential hconst_left hconst_right hwStar hmin,
      fun hmin w hw ↦ hmin (hsub_ess hw)⟩
  refine hunit_equiv.trans (Iff.trans ?_ hopf_equiv.symm)
  constructor
  · intro hmin v hv
    exact hmin (hW_mem v hv).1
  · intro hmin w hw
    exact hmin ⟨w, hw, rfl⟩

end EssentialInterval

/-! ### Local optimality conditions (`Fact 1`) and Three Endpoint Cases (`Remark 2`) -/

section LocalOptimalityAndCases

/-- `wStar` is a strict local minimizer of `F : ℝ → ℝ` on `S : Set ℝ` if `wStar ∈ S` and there
exists `δ > 0` such that `F wStar < F w` for all `w ∈ S ∩ Metric.ball wStar δ` with `w ≠ wStar`. -/
def IsStrictLocalMinOn (F : ℝ → ℝ) (S : Set ℝ) (wStar : ℝ) : Prop :=
  wStar ∈ S ∧ ∃ δ > 0, ∀ w ∈ S ∩ Metric.ball wStar δ, w ≠ wStar → F wStar < F w

/-- Definitional equality for `IsStrictLocalMinOn`. -/
theorem isStrictLocalMinOn_def (F : ℝ → ℝ) (S : Set ℝ) (wStar : ℝ) :
    IsStrictLocalMinOn F S wStar =
      (wStar ∈ S ∧ ∃ δ > 0, ∀ w ∈ S ∩ Metric.ball wStar δ, w ≠ wStar → F wStar < F w) := rfl

/-- **Fact 1(a) sufficient condition (`\label{loc_min}`, equations
`\eqref{Fermat}`–`\eqref{deriv_test}`)**:
if `w* ∈ (w₀, w_f)` has a neighborhood `(w* - δ, w* + δ) ⊆ (w₀, w_f)` on which `F` is
differentiable, `deriv F (w* - ε) < 0` for all `ε ∈ (0, δ)`, and `deriv F (w* + ε) > 0` for
all `ε ∈ (0, δ)`, then `w*` is a strict local minimizer of `F` on `[w₀, w_f]`. -/
theorem isStrictLocalMinOn_interior_of_deriv_sign_change
    {F : ℝ → ℝ} {w₀ w_f wStar δ : ℝ}
    (hwStar : wStar ∈ Ioo w₀ w_f) (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ F (Ioo (wStar - δ) (wStar + δ)))
    (hleft : ∀ ε ∈ Ioo 0 δ, deriv F (wStar - ε) < 0)
    (hright : ∀ ε ∈ Ioo 0 δ, 0 < deriv F (wStar + ε)) :
    IsStrictLocalMinOn F (Icc w₀ w_f) wStar := by
  refine ⟨Ioo_subset_Icc_self hwStar, δ, hδ, fun w hw hne ↦ ?_⟩
  have hball : w ∈ Metric.ball wStar δ := hw.2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
  have hw_ball : wStar - δ < w ∧ w < wStar + δ := ⟨by linarith [hball.1], by linarith [hball.2]⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : ContinuousOn F (Icc w wStar) :=
      hdiff.continuousOn.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiff_oo : DifferentiableOn ℝ F (Ioo w wStar) :=
      hdiff.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt hcont
      (fun t ht ↦ ((hdiff_oo t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
    have hε : wStar - c ∈ Ioo 0 δ := ⟨by linarith [hc.2], by linarith [hc.1, hw_ball.1]⟩
    have hderiv_neg : deriv F c < 0 := by
      have hce : wStar - (wStar - c) = c := by ring
      simpa only [hce] using hleft (wStar - c) hε
    rw [hslope, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul, sub_lt_zero] at hderiv_neg
    exact hderiv_neg
  · have hcont : ContinuousOn F (Icc wStar w) :=
      hdiff.continuousOn.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiff_oo : DifferentiableOn ℝ F (Ioo wStar w) :=
      hdiff.mono fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hgt hcont
      (fun t ht ↦ ((hdiff_oo t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
    have hε : c - wStar ∈ Ioo 0 δ := ⟨by linarith [hc.1], by linarith [hc.2, hw_ball.2]⟩
    have hderiv_pos : 0 < deriv F c := by
      have hce : wStar + (c - wStar) = c := by ring
      simpa only [hce] using hright (c - wStar) hε
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul, sub_pos] at hderiv_pos
    exact hderiv_pos

/-- **Fact 1(b)(i) left endpoint condition**:
if `w₀ < w_f` and `F` has strictly positive right-sided derivative `d > 0` within `[w₀, w_f]` at
`w₀`, then `w₀` is a strict local minimizer of `F` on `[w₀, w_f]`. -/
theorem isStrictLocalMinOn_left_of_deriv_pos {F : ℝ → ℝ} {w₀ w_f d : ℝ}
    (hw : w₀ < w_f) (hderiv : HasDerivWithinAt F d (Icc w₀ w_f) w₀) (hd : 0 < d) :
    IsStrictLocalMinOn F (Icc w₀ w_f) w₀ := by
  have htend : Tendsto (slope F w₀) (𝓝[Icc w₀ w_f \ {w₀}] w₀) (𝓝 d) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hev : ∀ᶠ w in 𝓝[Icc w₀ w_f \ {w₀}] w₀, 0 < slope F w₀ w :=
    htend.eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hprop⟩ := hev
  refine ⟨left_mem_Icc.mpr hw.le, δ, hδ, fun w hw_mem hne ↦ ?_⟩
  have hpos := hprop hw_mem.2 ⟨hw_mem.1, hne⟩
  rw [slope_def_field] at hpos
  have hw_gt : 0 < w - w₀ := sub_pos.mpr (lt_of_le_of_ne hw_mem.1.1 hne.symm)
  have hmul : 0 < (w - w₀) * ((F w - F w₀) / (w - w₀)) := mul_pos hw_gt hpos
  rw [mul_div_cancel₀ _ hw_gt.ne', sub_pos] at hmul
  exact hmul

/-- **Fact 1(b)(i) right endpoint condition**:
if `w₀ < w_f` and `F` has strictly negative left-sided derivative `d < 0` within `[w₀, w_f]` at
`w_f`, then `w_f` is a strict local minimizer of `F` on `[w₀, w_f]`. -/
theorem isStrictLocalMinOn_right_of_deriv_neg {F : ℝ → ℝ} {w₀ w_f d : ℝ}
    (hw : w₀ < w_f) (hderiv : HasDerivWithinAt F d (Icc w₀ w_f) w_f) (hd : d < 0) :
    IsStrictLocalMinOn F (Icc w₀ w_f) w_f := by
  have htend : Tendsto (slope F w_f) (𝓝[Icc w₀ w_f \ {w_f}] w_f) (𝓝 d) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv
  have hev : ∀ᶠ w in 𝓝[Icc w₀ w_f \ {w_f}] w_f, slope F w_f w < 0 :=
    htend.eventually (gt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hprop⟩ := hev
  refine ⟨right_mem_Icc.mpr hw.le, δ, hδ, fun w hw_mem hne ↦ ?_⟩
  have hneg := hprop hw_mem.2 ⟨hw_mem.1, hne⟩
  rw [slope_def_field] at hneg
  have hw_neg : w - w_f < 0 := sub_neg.mpr (lt_of_le_of_ne hw_mem.1.2 hne)
  have hmul : 0 < (w - w_f) * ((F w - F w_f) / (w - w_f)) := mul_pos_of_neg_of_neg hw_neg hneg
  rw [mul_div_cancel₀ _ hw_neg.ne] at hmul
  linarith

/-- **Fact 1(b)(ii) left endpoint condition**:
if `w₀ < w_f`, `F` is continuous on `[w₀, w₀ + δ]` and differentiable on `(w₀, w₀ + δ)` with
`0 < deriv F (w₀ + ε)` for all `ε ∈ (0, δ)`, then `w₀` is a strict local minimizer of `F` on
`[w₀, w_f]`. -/
theorem isStrictLocalMinOn_left_of_deriv_right_pos {F : ℝ → ℝ} {w₀ w_f δ : ℝ}
    (hw : w₀ < w_f) (hδ : 0 < δ)
    (hcont : ContinuousOn F (Icc w₀ (w₀ + δ)))
    (hdiff : DifferentiableOn ℝ F (Ioo w₀ (w₀ + δ)))
    (hright : ∀ ε ∈ Ioo 0 δ, 0 < deriv F (w₀ + ε)) :
    IsStrictLocalMinOn F (Icc w₀ w_f) w₀ := by
  refine ⟨left_mem_Icc.mpr hw.le, δ, hδ, fun w hw_mem hne ↦ ?_⟩
  have hw_gt : w₀ < w := lt_of_le_of_ne hw_mem.1.1 hne.symm
  have hball : w ∈ Metric.ball w₀ δ := hw_mem.2
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hw_gt)] at hball
  have hw_lt : w < w₀ + δ := by linarith
  have hdiff_sub : DifferentiableOn ℝ F (Ioo w₀ w) :=
    hdiff.mono fun t ht ↦ ⟨ht.1, ht.2.trans hw_lt⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hw_gt
    (hcont.mono (Icc_subset_Icc_right hw_lt.le))
    (fun t ht ↦ ((hdiff_sub t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
  have hε : c - w₀ ∈ Ioo 0 δ := ⟨sub_pos.mpr hc.1, by linarith [hc.2]⟩
  have hpos : 0 < deriv F c := by
    have hce : w₀ + (c - w₀) = c := by ring
    simpa only [hce] using hright (c - w₀) hε
  rw [hslope, lt_div_iff₀ (sub_pos.mpr hw_gt), zero_mul, sub_pos] at hpos
  exact hpos

/-- **Fact 1(b)(ii) right endpoint condition**:
if `w₀ < w_f`, `F` is continuous on `[w_f - δ, w_f]` and differentiable on `(w_f - δ, w_f)` with
`deriv F (w_f - ε) < 0` for all `ε ∈ (0, δ)`, then `w_f` is a strict local minimizer of `F` on
`[w₀, w_f]`. -/
theorem isStrictLocalMinOn_right_of_deriv_left_neg {F : ℝ → ℝ} {w₀ w_f δ : ℝ}
    (hw : w₀ < w_f) (hδ : 0 < δ)
    (hcont : ContinuousOn F (Icc (w_f - δ) w_f))
    (hdiff : DifferentiableOn ℝ F (Ioo (w_f - δ) w_f))
    (hleft : ∀ ε ∈ Ioo 0 δ, deriv F (w_f - ε) < 0) :
    IsStrictLocalMinOn F (Icc w₀ w_f) w_f := by
  refine ⟨right_mem_Icc.mpr hw.le, δ, hδ, fun w hw_mem hne ↦ ?_⟩
  have hw_lt : w < w_f := lt_of_le_of_ne hw_mem.1.2 hne
  have hball : w ∈ Metric.ball w_f δ := hw_mem.2
  rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hw_lt), neg_sub] at hball
  have hw_gt : w_f - δ < w := by linarith
  have hdiff_sub : DifferentiableOn ℝ F (Ioo w w_f) :=
    hdiff.mono fun t ht ↦ ⟨hw_gt.trans ht.1, ht.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hw_lt
    (hcont.mono (Icc_subset_Icc_left hw_gt.le))
    (fun t ht ↦ ((hdiff_sub t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
  have hε : w_f - c ∈ Ioo 0 δ := ⟨sub_pos.mpr hc.2, by linarith [hc.1]⟩
  have hneg : deriv F c < 0 := by
    have hce : w_f - (w_f - c) = c := by ring
    simpa only [hce] using hleft (w_f - c) hε
  rw [hslope, div_lt_iff₀ (sub_pos.mpr hw_lt), zero_mul, sub_lt_zero] at hneg
  exact hneg

/-- **Remark 2, Case I**:
if `w₀ < w_f`, `derivWithin F (Icc w₀ w_f)` is continuous on `[w₀, w_f]`, and
`derivWithin F (Icc w₀ w_f) w₀ * derivWithin F (Icc w₀ w_f) w_f < 0`, then by the Intermediate
Value Theorem there exists an interior stationary point `w* ∈ (w₀, w_f)` satisfying
`deriv F w* = 0`. -/
theorem exists_deriv_eq_zero_of_mul_neg {F : ℝ → ℝ} {w₀ w_f : ℝ}
    (hw : w₀ < w_f)
    (hcont : ContinuousOn (derivWithin F (Icc w₀ w_f)) (Icc w₀ w_f))
    (hprod : derivWithin F (Icc w₀ w_f) w₀ * derivWithin F (Icc w₀ w_f) w_f < 0) :
    ∃ wStar ∈ Ioo w₀ w_f, deriv F wStar = 0 := by
  have hconv : ∀ wStar ∈ Ioo w₀ w_f, derivWithin F (Icc w₀ w_f) wStar = deriv F wStar :=
    fun wStar hwStar ↦ derivWithin_of_mem_nhds
      (mem_of_superset (isOpen_Ioo.mem_nhds hwStar) Ioo_subset_Icc_self)
  rcases mul_neg_iff.mp hprod with ⟨h0_pos, hf_neg⟩ | ⟨h0_neg, hf_pos⟩
  · have hmem :
        (0 : ℝ) ∈ Ioo (derivWithin F (Icc w₀ w_f) w_f) (derivWithin F (Icc w₀ w_f) w₀) :=
      ⟨hf_neg, h0_pos⟩
    obtain ⟨wStar, hwStar, hzero⟩ := intermediate_value_Ioo' hw.le hcont hmem
    exact ⟨wStar, hwStar, (hconv wStar hwStar).symm.trans hzero⟩
  · have hmem :
        (0 : ℝ) ∈ Ioo (derivWithin F (Icc w₀ w_f) w₀) (derivWithin F (Icc w₀ w_f) w_f) :=
      ⟨h0_neg, hf_pos⟩
    obtain ⟨wStar, hwStar, hzero⟩ := intermediate_value_Ioo hw.le hcont hmem
    exact ⟨wStar, hwStar, (hconv wStar hwStar).symm.trans hzero⟩

/-- **Remark 2, Case II**:
if `w₀ < w_f`, `F` is differentiable within `[w₀, w_f]` at `w₀` and `w_f`, and
`0 < derivWithin F (Icc w₀ w_f) w₀ * derivWithin F (Icc w₀ w_f) w_f`, then at least one of the
endpoints `w₀` or `w_f` is a strict local minimizer of `F` on `[w₀, w_f]`. -/
theorem endpoint_isStrictLocalMinOn_of_mul_pos {F : ℝ → ℝ} {w₀ w_f : ℝ}
    (hw : w₀ < w_f)
    (hdiff₀ : DifferentiableWithinAt ℝ F (Icc w₀ w_f) w₀)
    (hdiff_f : DifferentiableWithinAt ℝ F (Icc w₀ w_f) w_f)
    (hprod : 0 < derivWithin F (Icc w₀ w_f) w₀ * derivWithin F (Icc w₀ w_f) w_f) :
    IsStrictLocalMinOn F (Icc w₀ w_f) w₀ ∨ IsStrictLocalMinOn F (Icc w₀ w_f) w_f := by
  rcases mul_pos_iff.mp hprod with ⟨h0_pos, _⟩ | ⟨_, hf_neg⟩
  · exact Or.inl (isStrictLocalMinOn_left_of_deriv_pos hw hdiff₀.hasDerivWithinAt h0_pos)
  · exact Or.inr (isStrictLocalMinOn_right_of_deriv_neg hw hdiff_f.hasDerivWithinAt hf_neg)

end LocalOptimalityAndCases

/-! ### Finite-difference approximation `\eqref{difference}` and Bisection Method (`Algorithm 1`) -/

section FiniteDifferenceAndBisection

/-- Forward / backward finite-difference approximation of `F'(w)` on `[w₀, w_f]` with step `δ > 0`
(equation `\eqref{difference}`, lines 477–483). -/
noncomputable def finiteDiffDeriv (F : ℝ → ℝ) (w_f δ w : ℝ) : ℝ :=
  if w < w_f - δ then (F (w + δ) - F w) / δ else (F w - F (w - δ)) / δ

/-- Definitional equality for `finiteDiffDeriv`. -/
theorem finiteDiffDeriv_def (F : ℝ → ℝ) (w_f δ w : ℝ) :
    finiteDiffDeriv F w_f δ w =
      if w < w_f - δ then (F (w + δ) - F w) / δ else (F w - F (w - δ)) / δ := rfl

/-- **First-order consistency of `finiteDiffDeriv` on `[w₀, w_f]`**:
if `0 < δ ≤ (w_f - w₀) / 2`, `F` is continuous on `[w₀, w_f]` and differentiable on `(w₀, w_f)`,
and `|deriv F t - derivWithin F (Icc w₀ w_f) w| ≤ η` for all `t ∈ (w₀, w_f)` with `|t - w| < δ`,
then `|finiteDiffDeriv F w_f δ w - derivWithin F (Icc w₀ w_f) w| ≤ η` for every
`w ∈ [w₀, w_f]`. -/
theorem abs_finiteDiffDeriv_sub_deriv_le {F : ℝ → ℝ} {w₀ w_f δ η w : ℝ}
    (hδ_pos : 0 < δ) (hδ_half : δ ≤ (w_f - w₀) / 2)
    (hcont : ContinuousOn F (Icc w₀ w_f))
    (hdiff : DifferentiableOn ℝ F (Ioo w₀ w_f))
    (hw : w ∈ Icc w₀ w_f)
    (hosc : ∀ t ∈ Ioo w₀ w_f,
      |t - w| < δ → |deriv F t - derivWithin F (Icc w₀ w_f) w| ≤ η) :
    |finiteDiffDeriv F w_f δ w - derivWithin F (Icc w₀ w_f) w| ≤ η := by
  rw [finiteDiffDeriv_def]
  split_ifs with hlt
  · have hlt_wd : w < w + δ := by linarith
    have hsub_cc : Icc w (w + δ) ⊆ Icc w₀ w_f := fun t ht ↦ ⟨hw.1.trans ht.1, by linarith [ht.2]⟩
    have hdiff_sub : DifferentiableOn ℝ F (Ioo w (w + δ)) :=
      hdiff.mono fun t ht ↦ ⟨hw.1.trans_lt ht.1, by linarith [ht.2]⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt_wd
      (hcont.mono hsub_cc)
      (fun t ht ↦ ((hdiff_sub t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
    have hden : w + δ - w = δ := by ring
    rw [hden] at hslope
    rw [← hslope]
    refine hosc c ⟨hw.1.trans_lt hc.1, by linarith [hc.2]⟩ ?_
    rw [abs_of_pos (sub_pos.mpr hc.1)]
    linarith [hc.2]
  · push Not at hlt
    have hlt_wd : w - δ < w := by linarith
    have hsub_cc : Icc (w - δ) w ⊆ Icc w₀ w_f := fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans hw.2⟩
    have hdiff_sub : DifferentiableOn ℝ F (Ioo (w - δ) w) :=
      hdiff.mono fun t ht ↦ ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 hw.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (deriv F) hlt_wd
      (hcont.mono hsub_cc)
      (fun t ht ↦ ((hdiff_sub t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
    have hden : w - (w - δ) = δ := by ring
    rw [hden] at hslope
    rw [← hslope]
    refine hosc c ⟨by linarith [hc.1], lt_of_lt_of_le hc.2 hw.2⟩ ?_
    rw [abs_of_neg (sub_neg.mpr hc.2), neg_sub]
    linarith [hc.1]

/-- One bisection step updating `[a, b]` to `[c, b]` if `g(a) * g(c) > 0` and to `[a, c]`
otherwise, where `c = a + (b - a) / 2` (Algorithm 1, Steps `k.1` and `k.3`, lines 503–510). -/
noncomputable def bisectionStep (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let c := p.1 + (p.2 - p.1) / 2
  if 0 < g p.1 * g c then (c, p.2) else (p.1, c)

/-- Definitional equality for `bisectionStep`. -/
theorem bisectionStep_def (g : ℝ → ℝ) (p : ℝ × ℝ) :
    bisectionStep g p =
      let c := p.1 + (p.2 - p.1) / 2
      if 0 < g p.1 * g c then (c, p.2) else (p.1, c) := rfl

/-- `k`-th subinterval `[a_k, b_k]` generated by `Algorithm 1` starting from `[w₀, w_f]`. -/
noncomputable def bisectionIter (g : ℝ → ℝ) (w₀ w_f : ℝ) (k : ℕ) : ℝ × ℝ :=
  (bisectionStep g)^[k] (w₀, w_f)

/-- Midpoint `c_k = a_k + (b_k - a_k) / 2` evaluated at iteration `k` of `Algorithm 1`. -/
noncomputable def bisectionMidpoint (g : ℝ → ℝ) (w₀ w_f : ℝ) (k : ℕ) : ℝ :=
  let p := bisectionIter g w₀ w_f k
  p.1 + (p.2 - p.1) / 2

/-- Subinterval nesting and endpoint ordering `w₀ ≤ a_k ≤ b_k ≤ w_f` for `bisectionIter`. -/
theorem bisectionIter_ordered (g : ℝ → ℝ) {w₀ w_f : ℝ} (hw : w₀ ≤ w_f) (k : ℕ) :
    w₀ ≤ (bisectionIter g w₀ w_f k).1 ∧
      (bisectionIter g w₀ w_f k).1 ≤ (bisectionIter g w₀ w_f k).2 ∧
      (bisectionIter g w₀ w_f k).2 ≤ w_f := by
  induction k with
  | zero => exact ⟨le_rfl, hw, le_rfl⟩
  | succ k ih =>
    rw [bisectionIter, Function.iterate_succ_apply']
    change w₀ ≤ (bisectionStep g (bisectionIter g w₀ w_f k)).1 ∧
      (bisectionStep g (bisectionIter g w₀ w_f k)).1 ≤
        (bisectionStep g (bisectionIter g w₀ w_f k)).2 ∧
      (bisectionStep g (bisectionIter g w₀ w_f k)).2 ≤ w_f
    rw [bisectionStep_def]
    dsimp only
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith [ih.1, ih.2.1, ih.2.2]

/-- Exact geometric halving `b_k - a_k = (w_f - w₀) / 2 ^ k` of the bisection interval width. -/
theorem bisectionIter_width (g : ℝ → ℝ) (w₀ w_f : ℝ) (k : ℕ) :
    (bisectionIter g w₀ w_f k).2 - (bisectionIter g w₀ w_f k).1 = (w_f - w₀) / 2 ^ k := by
  induction k with
  | zero => simp [bisectionIter]
  | succ k ih =>
    rw [bisectionIter, Function.iterate_succ_apply']
    change (bisectionStep g (bisectionIter g w₀ w_f k)).2 -
      (bisectionStep g (bisectionIter g w₀ w_f k)).1 = (w_f - w₀) / 2 ^ (k + 1)
    rw [bisectionStep_def]
    dsimp only
    split_ifs <;>
    · calc _ = ((bisectionIter g w₀ w_f k).2 - (bisectionIter g w₀ w_f k).1) / 2 := by ring
        _ = ((w_f - w₀) / 2 ^ k) / 2 := by rw [ih]
        _ = (w_f - w₀) / 2 ^ (k + 1) := by rw [pow_succ, div_div]

/-- **Sign-bracket invariant of `Algorithm 1`**: if `g(w₀) * g(w_f) ≤ 0`, then
`g(a_k) * g(b_k) ≤ 0` holds at every iteration `k ∈ ℕ`. -/
theorem bisectionIter_bracket (g : ℝ → ℝ) (w₀ w_f : ℝ)
    (hbr : g w₀ * g w_f ≤ 0) (k : ℕ) :
    g (bisectionIter g w₀ w_f k).1 * g (bisectionIter g w₀ w_f k).2 ≤ 0 := by
  induction k with
  | zero => exact hbr
  | succ k ih =>
    rw [bisectionIter, Function.iterate_succ_apply']
    change g (bisectionStep g (bisectionIter g w₀ w_f k)).1 *
      g (bisectionStep g (bisectionIter g w₀ w_f k)).2 ≤ 0
    rw [bisectionStep_def]
    dsimp only
    set p := bisectionIter g w₀ w_f k
    set c := p.1 + (p.2 - p.1) / 2
    split_ifs with hpos
    · by_cases ha0 : g p.1 = 0
      · simp [ha0] at hpos
      · have hsq : 0 < g p.1 * g p.1 := mul_self_pos.mpr ha0
        have hmul : (g p.1 * g p.1) * (g c * g p.2) ≤ 0 := by
          have : (g p.1 * g p.1) * (g c * g p.2) = (g p.1 * g c) * (g p.1 * g p.2) := by ring
          rw [this]
          exact mul_nonpos_of_nonneg_of_nonpos hpos.le ih
        exact nonpos_of_mul_nonpos_right hmul hsq
    · exact not_lt.mp hpos

/-- **Convergence of `Algorithm 1`**:
if `w₀ ≤ w_f`, `g` is continuous on `[w₀, w_f]`, and `g(w₀) * g(w_f) ≤ 0`, then at every step `k`
there exists a root `w* ∈ [a_k, b_k]` with `g(w*) = 0` and midpoint error bound
`|c_k - w*| ≤ (w_f - w₀) / 2 ^ (k + 1)`. -/
theorem bisectionIter_exists_root {g : ℝ → ℝ} {w₀ w_f : ℝ}
    (hw : w₀ ≤ w_f)
    (hcont : ContinuousOn g (Icc w₀ w_f))
    (hbr : g w₀ * g w_f ≤ 0) (k : ℕ) :
    ∃ wStar ∈ Icc (bisectionIter g w₀ w_f k).1 (bisectionIter g w₀ w_f k).2,
      g wStar = 0 ∧ |bisectionMidpoint g w₀ w_f k - wStar| ≤ (w_f - w₀) / 2 ^ (k + 1) := by
  obtain ⟨ha_ge, hab, hb_le⟩ := bisectionIter_ordered g hw k
  have hk_br := bisectionIter_bracket g w₀ w_f hbr k
  have hcont_k : ContinuousOn g (Icc (bisectionIter g w₀ w_f k).1 (bisectionIter g w₀ w_f k).2) :=
    hcont.mono (Icc_subset_Icc ha_ge hb_le)
  have hex : ∃ wStar ∈ Icc (bisectionIter g w₀ w_f k).1 (bisectionIter g w₀ w_f k).2,
      g wStar = 0 := by
    rcases mul_nonpos_iff.mp hk_br with ⟨ha_nonneg, hb_nonpos⟩ | ⟨ha_nonpos, hb_nonneg⟩
    · exact intermediate_value_Icc' hab hcont_k ⟨hb_nonpos, ha_nonneg⟩
    · exact intermediate_value_Icc hab hcont_k ⟨ha_nonpos, hb_nonneg⟩
  obtain ⟨wStar, hwStar, hzero⟩ := hex
  refine ⟨wStar, hwStar, hzero, ?_⟩
  have hwidth := bisectionIter_width g w₀ w_f k
  have hdist : |bisectionMidpoint g w₀ w_f k - wStar| ≤
      ((bisectionIter g w₀ w_f k).2 - (bisectionIter g w₀ w_f k).1) / 2 := by
    rw [bisectionMidpoint, abs_le]
    constructor <;> linarith [hwStar.1, hwStar.2]
  calc |bisectionMidpoint g w₀ w_f k - wStar|
      ≤ ((bisectionIter g w₀ w_f k).2 - (bisectionIter g w₀ w_f k).1) / 2 := hdist
    _ = ((w_f - w₀) / 2 ^ k) / 2 := by rw [hwidth]
    _ = (w_f - w₀) / 2 ^ (k + 1) := by rw [pow_succ, div_div]

/-- **Finite-difference bisection convergence and approximate stationarity (`Algorithm 1`)**:
if `w₀ < w_f`, `0 < δ ≤ (w_f - w₀) / 2`, `F` is continuous on `[w₀, w_f]` and differentiable on
`(w₀, w_f)` with continuous interval derivative `derivWithin F (Icc w₀ w_f)` on `[w₀, w_f]`
satisfying `|deriv F t - derivWithin F (Icc w₀ w_f) w| ≤ η` for all `w ∈ [w₀, w_f]`,
`t ∈ (w₀, w_f)` with `|t - w| < δ`, and `g = finiteDiffDeriv F w_f δ` satisfies
`g w₀ * g w_f ≤ 0`, then at every step `k` either `[a_k, b_k]` contains an exact stationary point
`w*` of `derivWithin F (Icc w₀ w_f)` within `(w_f - w₀) / 2 ^ (k + 1)` of the midpoint, or at
least one endpoint of `[a_k, b_k]` satisfies `|derivWithin F (Icc w₀ w_f) a_k| ≤ η` or
`|derivWithin F (Icc w₀ w_f) b_k| ≤ η`. -/
theorem bisectionIter_finiteDiff_approx_root {F : ℝ → ℝ} {w₀ w_f δ η : ℝ}
    (hw : w₀ < w_f) (hδ_pos : 0 < δ) (hδ_half : δ ≤ (w_f - w₀) / 2)
    (hcont : ContinuousOn F (Icc w₀ w_f))
    (hdiff : DifferentiableOn ℝ F (Ioo w₀ w_f))
    (hcont_deriv : ContinuousOn (derivWithin F (Icc w₀ w_f)) (Icc w₀ w_f))
    (hosc : ∀ w ∈ Icc w₀ w_f, ∀ t ∈ Ioo w₀ w_f,
      |t - w| < δ → |deriv F t - derivWithin F (Icc w₀ w_f) w| ≤ η)
    (hbr : finiteDiffDeriv F w_f δ w₀ * finiteDiffDeriv F w_f δ w_f ≤ 0) (k : ℕ) :
    let g := finiteDiffDeriv F w_f δ
    let a_k := (bisectionIter g w₀ w_f k).1
    let b_k := (bisectionIter g w₀ w_f k).2
    (∃ wStar ∈ Icc a_k b_k,
      derivWithin F (Icc w₀ w_f) wStar = 0 ∧
      |bisectionMidpoint g w₀ w_f k - wStar| ≤ (w_f - w₀) / 2 ^ (k + 1)) ∨
    (|derivWithin F (Icc w₀ w_f) a_k| ≤ η ∨
      |derivWithin F (Icc w₀ w_f) b_k| ≤ η) := by
  dsimp only
  set g := finiteDiffDeriv F w_f δ
  set a_k := (bisectionIter g w₀ w_f k).1
  set b_k := (bisectionIter g w₀ w_f k).2
  obtain ⟨ha_ge, hab, hb_le⟩ := bisectionIter_ordered g hw.le k
  have ha_mem : a_k ∈ Icc w₀ w_f := ⟨ha_ge, hab.trans hb_le⟩
  have hb_mem : b_k ∈ Icc w₀ w_f := ⟨ha_ge.trans hab, hb_le⟩
  have hk_br : g a_k * g b_k ≤ 0 := bisectionIter_bracket g w₀ w_f hbr k
  by_cases hd_br : derivWithin F (Icc w₀ w_f) a_k * derivWithin F (Icc w₀ w_f) b_k ≤ 0
  · left
    have hcont_k : ContinuousOn (derivWithin F (Icc w₀ w_f)) (Icc a_k b_k) :=
      hcont_deriv.mono (Icc_subset_Icc ha_ge hb_le)
    have hex : ∃ wStar ∈ Icc a_k b_k, derivWithin F (Icc w₀ w_f) wStar = 0 := by
      rcases mul_nonpos_iff.mp hd_br with ⟨ha_nonneg, hb_nonpos⟩ | ⟨ha_nonpos, hb_nonneg⟩
      · exact intermediate_value_Icc' hab hcont_k ⟨hb_nonpos, ha_nonneg⟩
      · exact intermediate_value_Icc hab hcont_k ⟨ha_nonpos, hb_nonneg⟩
    obtain ⟨wStar, hwStar, hzero⟩ := hex
    refine ⟨wStar, hwStar, hzero, ?_⟩
    have hwidth := bisectionIter_width g w₀ w_f k
    have hdist : |bisectionMidpoint g w₀ w_f k - wStar| ≤ (b_k - a_k) / 2 := by
      rw [bisectionMidpoint, abs_le]
      constructor <;> linarith [hwStar.1, hwStar.2]
    calc |bisectionMidpoint g w₀ w_f k - wStar|
        ≤ (b_k - a_k) / 2 := hdist
      _ = ((w_f - w₀) / 2 ^ k) / 2 := by rw [hwidth]
      _ = (w_f - w₀) / 2 ^ (k + 1) := by rw [pow_succ, div_div]
  · right
    have hd_pos : 0 < derivWithin F (Icc w₀ w_f) a_k * derivWithin F (Icc w₀ w_f) b_k :=
      lt_of_not_ge hd_br
    have ha_err : |g a_k - derivWithin F (Icc w₀ w_f) a_k| ≤ η :=
      abs_finiteDiffDeriv_sub_deriv_le hδ_pos hδ_half hcont hdiff ha_mem (hosc a_k ha_mem)
    have hb_err : |g b_k - derivWithin F (Icc w₀ w_f) b_k| ≤ η :=
      abs_finiteDiffDeriv_sub_deriv_le hδ_pos hδ_half hcont hdiff hb_mem (hosc b_k hb_mem)
    rw [abs_le] at ha_err hb_err
    rcases mul_pos_iff.mp hd_pos with ⟨hda, hdb⟩ | ⟨hda, hdb⟩
    · rcases mul_nonpos_iff.mp hk_br with ⟨_, hgb⟩ | ⟨hga, _⟩
      · right; rw [abs_of_pos hdb]; linarith [hb_err.1]
      · left; rw [abs_of_pos hda]; linarith [ha_err.1]
    · rcases mul_nonpos_iff.mp hk_br with ⟨hga, _⟩ | ⟨_, hgb⟩
      · left; rw [abs_of_neg hda]; linarith [ha_err.2]
      · right; rw [abs_of_neg hdb]; linarith [hb_err.2]

/-- **Termination bound for `Algorithm 1` (Step `k.2`, line 506)**:
whenever `w_f - w₀ < 2 * ε * 2 ^ k`, the half-width stopping criterion `(b_k - a_k) / 2 < ε`
is satisfied. -/
theorem bisectionIter_half_width_lt (g : ℝ → ℝ) {w₀ w_f ε : ℝ} {k : ℕ}
    (hstep : w_f - w₀ < 2 * ε * 2 ^ k) :
    ((bisectionIter g w₀ w_f k).2 - (bisectionIter g w₀ w_f k).1) / 2 < ε := by
  rw [bisectionIter_width]
  have hpow : (0 : ℝ) < 2 ^ k := pow_pos zero_lt_two k
  rw [div_div, div_lt_iff₀ (mul_pos hpow zero_lt_two)]
  linarith

end FiniteDifferenceAndBisection

/-! ### Unconditional non-degenerate non-vacuity witnesses -/

section NonVacuityWitnesses

private noncomputable def witnessEssTraj (c : ℝ) : Trajectory 1 1 :=
  (fun t ↦ WithLp.toLp 2 ![c * t], fun _ ↦ WithLp.toLp 2 ![c], 1)

private noncomputable def witnessEssSol (w : ℝ) : Trajectory 1 1 :=
  witnessEssTraj (max 1 (min 2 (3 - 4 * w)))

private lemma witnessEssTraj_cheb (w : ℝ) {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    utopiaChebyshevScalarObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] ![0, 0] ![w, 1 - w]
        (witnessEssTraj c) =
      max (w * (1 + c)) ((1 - w) * (3 - c)) := by
  have hβ : ∀ i : Fin 2, (![(0 : ℝ), 0] i) ≤
      mayerObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] (witnessEssTraj c) i := by
    intro i
    fin_cases i <;> simp [witnessEssTraj] <;> linarith
  rw [utopiaChebyshevScalarObj_def, chebyshevObj_eq_sup'_sub hβ]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · fin_cases i
    · simp [witnessEssTraj]
    · simp [witnessEssTraj]
  · refine max_le ?_ ?_
    · have h0 : w * (1 + c) = ![w, 1 - w] 0 *
          (mayerObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] (witnessEssTraj c) 0 -
            ![(0 : ℝ), 0] 0) := by
        simp [witnessEssTraj]
      exact h0.trans_le (Finset.le_sup'
        (fun i : Fin 2 ↦ ![w, 1 - w] i *
          (mayerObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] (witnessEssTraj c) i -
            ![(0 : ℝ), 0] i))
        (Finset.mem_univ 0))
    · have h1 : (1 - w) * (3 - c) = ![w, 1 - w] 1 *
          (mayerObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] (witnessEssTraj c) 1 -
            ![(0 : ℝ), 0] 1) := by
        simp [witnessEssTraj]
      exact h1.trans_le (Finset.le_sup'
        (fun i : Fin 2 ↦ ![w, 1 - w] i *
          (mayerObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] (witnessEssTraj c) i -
            ![(0 : ℝ), 0] i))
        (Finset.mem_univ 1))

/-- **Unconditional non-degenerate essential-interval and `(OPF)` witness**:
on the 1-parameter trajectory family `X = {witnessEssTraj c | c ∈ [1, 2]}` with competing
objectives `φ₁ = 1 + x(1)` and `φ₂ = 3 - x(1)`, utopian vector `β* = (0, 0)`, and master
objective `φ₀(z) = (x(1) - 3 / 2)²`, the essential interval is `[1 / 4, 1 / 2] ⊂ (0, 1)`, the
boundary points `z₂ ≠ z₁` minimize `(P_w)` on `[0, 1 / 4]` and `[1 / 2, 1]` respectively, and
`w* = 3 / 8 ∈ (1 / 4, 1 / 2)` solves both the essential-interval reduced problem and `(OPF)`. -/
theorem exists_essentialInterval_OPF_witness :
    ∃ (X : Set (Trajectory 1 1))
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (βStar : Fin 2 → ℝ) (φ₀ : Trajectory 1 1 → ℝ)
      (z₁ z₂ : Trajectory 1 1) (sol : ℝ → Trajectory 1 1)
      (φ₁Star φ₂Star φ₁Bar φ₂Bar wStar : ℝ),
      let w₀ := essentialWeightStart φ₂Star φ₁Bar (βStar 0) (βStar 1)
      let w_f := essentialWeightEnd φ₁Star φ₂Bar (βStar 0) (βStar 1)
      z₁ ∈ X ∧ z₂ ∈ X ∧ z₁ ≠ z₂ ∧
      mayerObj φ z₁ 0 = φ₁Star ∧ mayerObj φ z₁ 1 = φ₂Bar ∧
      mayerObj φ z₂ 0 = φ₁Bar ∧ mayerObj φ z₂ 1 = φ₂Star ∧
      βStar 0 < φ₁Star ∧ βStar 1 < φ₂Star ∧
      (∀ z ∈ X, φ₁Star ≤ mayerObj φ z 0) ∧
      (∀ z ∈ X, φ₂Star ≤ mayerObj φ z 1) ∧
      0 < w₀ ∧ w₀ < w_f ∧ w_f < 1 ∧ wStar ∈ Ioo w₀ w_f ∧
      (∀ w ∈ Icc 0 w₀,
        IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X z₂) ∧
      (∀ w ∈ Icc w_f 1,
        IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X z₁) ∧
      (∀ w ∈ Icc (0 : ℝ) 1, sol w ∈ X) ∧
      (∀ w ∈ Icc (0 : ℝ) 1,
        IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X (sol w)) ∧
      (∀ w ∈ Icc (0 : ℝ) 1, ∀ z ∈ X,
        IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X z → z = sol w) ∧
      IsMinOn (fun w ↦ φ₀ (sol w)) (Icc w₀ w_f) wStar ∧
      IsOPFOptimal X φ βStar φ₀ ((fun w : ℝ ↦ ![w, 1 - w]) '' Icc 0 1)
        ![wStar, 1 - wStar] (sol wStar) := by
  let X : Set (Trajectory 1 1) := witnessEssTraj '' Icc 1 2
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0]
  let βStar : Fin 2 → ℝ := ![0, 0]
  let φ₀ : Trajectory 1 1 → ℝ := fun z ↦ (z.1 1 0 - 3 / 2) ^ 2
  let z₁ : Trajectory 1 1 := witnessEssTraj 1
  let z₂ : Trajectory 1 1 := witnessEssTraj 2
  let sol : ℝ → Trajectory 1 1 := witnessEssSol
  have hβ_vec : ![βStar 0, βStar 1] = βStar := by
    ext i
    fin_cases i <;> rfl
  have hw₀_val : essentialWeightStart 1 3 (βStar 0) (βStar 1) = 1 / 4 := by
    rw [essentialWeightStart_def]
    simp [βStar]
    norm_num
  have hwf_val : essentialWeightEnd 2 2 (βStar 0) (βStar 1) = 1 / 2 := by
    rw [essentialWeightEnd_def]
    simp [βStar]
    norm_num
  have hz₁ : z₁ ∈ X := ⟨1, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hz₂ : z₂ ∈ X := ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hne : z₁ ≠ z₂ := by
    intro hEq
    have h0 := congrArg (fun z : Trajectory 1 1 ↦ z.1 1 0) hEq
    simp [z₁, z₂, witnessEssTraj] at h0
  have hval₁₀ : mayerObj φ z₁ 0 = 2 := by simp [φ, z₁, witnessEssTraj]; norm_num
  have hval₁₁ : mayerObj φ z₁ 1 = 2 := by simp [φ, z₁, witnessEssTraj]; norm_num
  have hval₂₀ : mayerObj φ z₂ 0 = 3 := by simp [φ, z₂, witnessEssTraj]; norm_num
  have hval₂₁ : mayerObj φ z₂ 1 = 1 := by simp [φ, z₂, witnessEssTraj]; norm_num
  have hideal₁ : ∀ z ∈ X, (2 : ℝ) ≤ mayerObj φ z 0 := by
    rintro z ⟨c, hc, rfl⟩
    simp [φ, witnessEssTraj]
    linarith [hc.1]
  have hideal₂ : ∀ z ∈ X, (1 : ℝ) ≤ mayerObj φ z 1 := by
    rintro z ⟨c, hc, rfl⟩
    simp [φ, witnessEssTraj]
    linarith [hc.2]
  have hβ_all : ∀ z ∈ X, ∀ i, ![βStar 0, βStar 1] i ≤ mayerObj φ z i := by
    intro z hz i
    fin_cases i
    · change (0 : ℝ) ≤ mayerObj φ z 0; linarith [hideal₁ z hz]
    · change (0 : ℝ) ≤ mayerObj φ z 1; linarith [hideal₂ z hz]
  have hleft_min : ∀ w ∈ Icc 0 (essentialWeightStart 1 3 (βStar 0) (βStar 1)),
      IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X z₂ := by
    intro w hw
    rw [← hβ_vec]
    exact boundaryPointTwo_isChebyshevMin_of_le_w0 hz₂ hval₂₀ hval₂₁
      (by simp [βStar]) (by simp [βStar]) hideal₂ hβ_all hw
  have hright_min : ∀ w ∈ Icc (essentialWeightEnd 2 2 (βStar 0) (βStar 1)) 1,
      IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X z₁ := by
    intro w hw
    rw [← hβ_vec]
    exact boundaryPointOne_isChebyshevMin_of_ge_wf hz₁ hval₁₀ hval₁₁
      (by simp [βStar]) (by simp [βStar]) hideal₁ hβ_all hw
  have hsol_mem : ∀ w ∈ Icc (0 : ℝ) 1, sol w ∈ X := fun w _ ↦
    ⟨max 1 (min 2 (3 - 4 * w)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, rfl⟩
  have hsol_char : ∀ w ∈ Icc (0 : ℝ) 1,
      IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X (sol w) ∧
      (∀ z ∈ X, IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X z → z = sol w) := by
    intro w hw
    rcases le_or_gt w (1 / 4 : ℝ) with hw_le | hw_gt
    · have hcw : max 1 (min 2 (3 - 4 * w)) = 2 := by
        have h3 : 2 ≤ 3 - 4 * w := by linarith
        rw [min_eq_left h3, max_eq_right (by norm_num)]
      have hsol_eq : sol w = z₂ := by simp [sol, witnessEssSol, hcw, z₂]
      refine ⟨hsol_eq ▸ hleft_min w ⟨hw.1, hw₀_val ▸ hw_le⟩, ?_⟩
      rintro z ⟨c, hc, rfl⟩ hzmin
      have hle := isMinOn_iff.mp hzmin z₂ hz₂
      change utopiaChebyshevScalarObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] ![0, 0]
          ![w, 1 - w] (witnessEssTraj c) ≤
        utopiaChebyshevScalarObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] ![0, 0]
          ![w, 1 - w] (witnessEssTraj 2) at hle
      rw [witnessEssTraj_cheb w hc.1 hc.2,
        witnessEssTraj_cheb w (by norm_num) le_rfl] at hle
      have hz₂_val : max (w * (1 + 2)) ((1 - w) * (3 - 2)) = 1 - w := by
        rw [max_eq_right (by nlinarith)]; ring
      rw [hz₂_val] at hle
      have h1_le : (1 - w) * (3 - c) ≤ 1 - w := (le_max_right _ _).trans hle
      have h1w_pos : 0 < 1 - w := by linarith
      have hc_ge : 2 ≤ c := by nlinarith
      have hceq : c = 2 := le_antisymm hc.2 hc_ge
      rw [hceq, hsol_eq]
    · rcases le_or_gt (1 / 2 : ℝ) w with hw_ge | hw_lt
      · have hcw : max 1 (min 2 (3 - 4 * w)) = 1 := by
          have h3 : 3 - 4 * w ≤ 1 := by linarith
          rw [min_eq_right (by linarith), max_eq_left h3]
        have hsol_eq : sol w = z₁ := by simp [sol, witnessEssSol, hcw, z₁]
        refine ⟨hsol_eq ▸ hright_min w ⟨hwf_val ▸ hw_ge, hw.2⟩, ?_⟩
        rintro z ⟨c, hc, rfl⟩ hzmin
        have hle := isMinOn_iff.mp hzmin z₁ hz₁
        change utopiaChebyshevScalarObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] ![0, 0]
            ![w, 1 - w] (witnessEssTraj c) ≤
          utopiaChebyshevScalarObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] ![0, 0]
            ![w, 1 - w] (witnessEssTraj 1) at hle
        rw [witnessEssTraj_cheb w hc.1 hc.2,
          witnessEssTraj_cheb w le_rfl (by norm_num)] at hle
        have hz₁_val : max (w * (1 + 1)) ((1 - w) * (3 - 1)) = 2 * w := by
          rw [max_eq_left (by nlinarith)]; ring
        rw [hz₁_val] at hle
        have h0_le : w * (1 + c) ≤ 2 * w := (le_max_left _ _).trans hle
        have hw_pos : 0 < w := by linarith
        have hc_le : c ≤ 1 := by nlinarith
        have hceq : c = 1 := le_antisymm hc_le hc.1
        rw [hceq, hsol_eq]
      · have hcw : max 1 (min 2 (3 - 4 * w)) = 3 - 4 * w := by
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        have hsol_eq : sol w = witnessEssTraj (3 - 4 * w) := by
          simp [sol, witnessEssSol, hcw]
        have hsol_val : utopiaChebyshevScalarObj φ βStar ![w, 1 - w] (sol w) =
            4 * w * (1 - w) := by
          rw [hsol_eq]
          change utopiaChebyshevScalarObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] ![0, 0]
              ![w, 1 - w] (witnessEssTraj (3 - 4 * w)) = 4 * w * (1 - w)
          rw [witnessEssTraj_cheb w (by linarith) (by linarith)]
          have heq1 : w * (1 + (3 - 4 * w)) = 4 * w * (1 - w) := by ring
          have heq2 : (1 - w) * (3 - (3 - 4 * w)) = 4 * w * (1 - w) := by ring
          rw [heq1, heq2, max_self]
        have hmin_sol : IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X (sol w) := by
          refine isMinOn_iff.mpr ?_
          rintro z ⟨c, hc, rfl⟩
          rw [hsol_val]
          change 4 * w * (1 - w) ≤
            utopiaChebyshevScalarObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] ![0, 0]
              ![w, 1 - w] (witnessEssTraj c)
          rw [witnessEssTraj_cheb w hc.1 hc.2]
          rcases le_total c (3 - 4 * w) with hc_le | hc_ge
          · exact le_trans (by nlinarith) (le_max_right _ _)
          · exact le_trans (by nlinarith) (le_max_left _ _)
        refine ⟨hmin_sol, ?_⟩
        rintro z ⟨c, hc, rfl⟩ hzmin
        have hle := isMinOn_iff.mp hzmin (sol w) (hsol_mem w hw)
        rw [hsol_val] at hle
        change utopiaChebyshevScalarObj ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0] ![0, 0]
            ![w, 1 - w] (witnessEssTraj c) ≤ 4 * w * (1 - w) at hle
        rw [witnessEssTraj_cheb w hc.1 hc.2] at hle
        have hw_pos : 0 < w := by linarith
        have h1w_pos : 0 < 1 - w := by linarith
        have hc_le : c ≤ 3 - 4 * w := by
          have h0 : w * (1 + c) ≤ 4 * w * (1 - w) := (le_max_left _ _).trans hle
          nlinarith
        have hc_ge : 3 - 4 * w ≤ c := by
          have h1 : (1 - w) * (3 - c) ≤ 4 * w * (1 - w) := (le_max_right _ _).trans hle
          nlinarith
        rw [le_antisymm hc_le hc_ge, hsol_eq]
  have hsol_min : ∀ w ∈ Icc (0 : ℝ) 1,
      IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X (sol w) :=
    fun w hw ↦ (hsol_char w hw).1
  have hsol_uniq : ∀ w ∈ Icc (0 : ℝ) 1, ∀ z ∈ X,
      IsMinOn (utopiaChebyshevScalarObj φ βStar ![w, 1 - w]) X z → z = sol w :=
    fun w hw z hz hzmin ↦ (hsol_char w hw).2 z hz hzmin
  have hmin_ess : IsMinOn (fun w ↦ φ₀ (sol w))
      (Icc (essentialWeightStart 1 3 (βStar 0) (βStar 1))
        (essentialWeightEnd 2 2 (βStar 0) (βStar 1))) (3 / 8) := by
    refine isMinOn_iff.mpr fun w _ ↦ ?_
    have h38 : φ₀ (sol (3 / 8)) = 0 := by
      have hcw : max 1 (min 2 (3 - 4 * (3 / 8 : ℝ))) = 3 / 2 := by norm_num
      simp [φ₀, sol, witnessEssSol, hcw, witnessEssTraj]
    rw [h38]
    exact sq_nonneg _
  have hopf : IsOPFOptimal X φ βStar φ₀ ((fun w : ℝ ↦ ![w, 1 - w]) '' Icc 0 1)
      ![(3 / 8 : ℝ), 1 - 3 / 8] (sol (3 / 8)) := by
    rw [← hβ_vec]
    refine (isOPFOptimal_Icc_unit_of_essential hz₁ hz₂ hval₁₀ hval₁₁ hval₂₀ hval₂₁
      (by simp [βStar]) (by simp [βStar]) hideal₁ hideal₂ hsol_mem ?_ ?_ ?_).mp hmin_ess
    · simpa only [hβ_vec] using hsol_min
    · simpa only [hβ_vec] using hsol_uniq
    · rw [hw₀_val, hwf_val]; constructor <;> norm_num
  exact ⟨X, φ, βStar, φ₀, z₁, z₂, sol, 2, 1, 3, 2, 3 / 8,
    hz₁, hz₂, hne, hval₁₀, hval₁₁, hval₂₀, hval₂₁, by simp [βStar], by simp [βStar],
    hideal₁, hideal₂, by rw [hw₀_val]; norm_num, by rw [hw₀_val, hwf_val]; norm_num,
    by rw [hwf_val]; norm_num, ⟨by rw [hw₀_val]; norm_num, by rw [hwf_val]; norm_num⟩,
    hleft_min, hright_min, hsol_mem, hsol_min, hsol_uniq, hmin_ess, hopf⟩

/-- **Unconditional non-degenerate quadratic witness for local optimality, finite-difference
consistency, and bisection convergence**:
the smooth quadratic `F(w) = (w - 1 / 2) ^ 2` on `[0, 1]` has `w* = 1 / 2` as an interior strict
local minimizer (`isStrictLocalMinOn_interior_of_deriv_sign_change`), satisfies `F'(0) * F'(1) < 0`
(`exists_deriv_eq_zero_of_mul_neg`), satisfies the uniform finite-difference error bound with step
`δ = 1 / 4` and tolerance `η = 1 / 2` (`abs_finiteDiffDeriv_sub_deriv_le`), and exhibits exact
exponential root convergence under both exact-derivative and finite-difference bisection
(`bisectionIter_exists_root`, `bisectionIter_finiteDiff_approx_root`). -/
theorem exists_bisection_quadratic_witness :
    ∃ (F : ℝ → ℝ) (w₀ w_f wStar δ η : ℝ),
      w₀ < w_f ∧ wStar ∈ Ioo w₀ w_f ∧ 0 < δ ∧ δ ≤ (w_f - w₀) / 2 ∧
      IsStrictLocalMinOn F (Icc w₀ w_f) wStar ∧
      derivWithin F (Icc w₀ w_f) w₀ * derivWithin F (Icc w₀ w_f) w_f < 0 ∧
      (∀ w ∈ Icc w₀ w_f,
        |finiteDiffDeriv F w_f δ w - derivWithin F (Icc w₀ w_f) w| ≤ η) ∧
      (∀ k : ℕ, ∃ r ∈ Icc (bisectionIter (derivWithin F (Icc w₀ w_f)) w₀ w_f k).1
          (bisectionIter (derivWithin F (Icc w₀ w_f)) w₀ w_f k).2,
        derivWithin F (Icc w₀ w_f) r = 0 ∧
        |bisectionMidpoint (derivWithin F (Icc w₀ w_f)) w₀ w_f k - r| ≤
          (w_f - w₀) / 2 ^ (k + 1)) ∧
      (∀ k : ℕ,
        let g := finiteDiffDeriv F w_f δ
        (∃ r ∈ Icc (bisectionIter g w₀ w_f k).1 (bisectionIter g w₀ w_f k).2,
          derivWithin F (Icc w₀ w_f) r = 0 ∧
          |bisectionMidpoint g w₀ w_f k - r| ≤ (w_f - w₀) / 2 ^ (k + 1)) ∨
        (|derivWithin F (Icc w₀ w_f) (bisectionIter g w₀ w_f k).1| ≤ η ∨
          |derivWithin F (Icc w₀ w_f) (bisectionIter g w₀ w_f k).2| ≤ η)) := by
  let F : ℝ → ℝ := fun w ↦ (w - 1 / 2) ^ 2
  have hhasDeriv : ∀ w : ℝ, HasDerivAt F (2 * (w - 1 / 2)) w := fun w ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 w := (hasDerivAt_id w).sub_const (1 / 2)
    have hsq : F = fun x : ℝ ↦ (x - 1 / 2) * (x - 1 / 2) := funext fun x ↦ sq (x - 1 / 2)
    rw [hsq]
    exact (h1.mul h1).congr_deriv (by ring)
  have hderiv_all : ∀ w : ℝ, deriv F w = 2 * (w - 1 / 2) :=
    fun w ↦ (hhasDeriv w).deriv
  have hderiv_within : ∀ w ∈ Icc (0 : ℝ) 1, derivWithin F (Icc 0 1) w = 2 * (w - 1 / 2) :=
    fun w hw ↦ (hhasDeriv w).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one w hw)
  have hcont_F : ContinuousOn F (Icc 0 1) :=
    ((continuous_id.sub continuous_const).pow 2).continuousOn
  have hdiff_F : DifferentiableOn ℝ F (Ioo 0 1) :=
    fun w _ ↦ (hhasDeriv w).differentiableAt.differentiableWithinAt
  have hcont_dw : ContinuousOn (derivWithin F (Icc 0 1)) (Icc 0 1) := by
    refine ContinuousOn.congr ?_ hderiv_within
    exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hstrict : IsStrictLocalMinOn F (Icc 0 1) (1 / 2) := by
    refine isStrictLocalMinOn_interior_of_deriv_sign_change (δ := 1 / 4)
      ⟨by norm_num, by norm_num⟩ (by norm_num) ?_ ?_ ?_
    · exact fun w _ ↦ (hhasDeriv w).differentiableAt.differentiableWithinAt
    · intro ε hε
      rw [hderiv_all]
      linarith [hε.1]
    · intro ε hε
      rw [hderiv_all]
      linarith [hε.1]
  have hmul_neg : derivWithin F (Icc 0 1) 0 * derivWithin F (Icc 0 1) 1 < 0 := by
    rw [hderiv_within 0 ⟨le_rfl, zero_le_one⟩, hderiv_within 1 ⟨zero_le_one, le_rfl⟩]
    norm_num
  have hosc : ∀ w ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      |t - w| < (1 / 4 : ℝ) → |deriv F t - derivWithin F (Icc 0 1) w| ≤ (1 / 2 : ℝ) := by
    intro w hw t _ hdist
    rw [hderiv_all t, hderiv_within w hw]
    have hdiff_eq : 2 * (t - 1 / 2) - 2 * (w - 1 / 2) = 2 * (t - w) := by ring
    rw [hdiff_eq, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    linarith [hdist]
  have hfd_err : ∀ w ∈ Icc (0 : ℝ) 1,
      |finiteDiffDeriv F 1 (1 / 4) w - derivWithin F (Icc 0 1) w| ≤ (1 / 2 : ℝ) :=
    fun w hw ↦ abs_finiteDiffDeriv_sub_deriv_le (by norm_num) (by norm_num) hcont_F hdiff_F hw
      (hosc w hw)
  have hbis_exact : ∀ k : ℕ,
      ∃ r ∈ Icc (bisectionIter (derivWithin F (Icc 0 1)) 0 1 k).1
          (bisectionIter (derivWithin F (Icc 0 1)) 0 1 k).2,
        derivWithin F (Icc 0 1) r = 0 ∧
        |bisectionMidpoint (derivWithin F (Icc 0 1)) 0 1 k - r| ≤ (1 - 0) / 2 ^ (k + 1) :=
    fun k ↦ bisectionIter_exists_root zero_le_one hcont_dw hmul_neg.le k
  have hbr_fd : finiteDiffDeriv F 1 (1 / 4) 0 * finiteDiffDeriv F 1 (1 / 4) 1 ≤ 0 := by
    rw [finiteDiffDeriv_def, finiteDiffDeriv_def]
    simp only [show (0 : ℝ) < 1 - 1 / 4 by norm_num, ↓reduceIte,
      show ¬ (1 : ℝ) < 1 - 1 / 4 by norm_num]
    norm_num [F]
  have hbis_fd : ∀ k : ℕ,
      let g := finiteDiffDeriv F 1 (1 / 4)
      (∃ r ∈ Icc (bisectionIter g 0 1 k).1 (bisectionIter g 0 1 k).2,
        derivWithin F (Icc 0 1) r = 0 ∧
        |bisectionMidpoint g 0 1 k - r| ≤ (1 - 0) / 2 ^ (k + 1)) ∨
      (|derivWithin F (Icc 0 1) (bisectionIter g 0 1 k).1| ≤ 1 / 2 ∨
        |derivWithin F (Icc 0 1) (bisectionIter g 0 1 k).2| ≤ 1 / 2) :=
    fun k ↦ bisectionIter_finiteDiff_approx_root zero_lt_one (by norm_num) (by norm_num)
      hcont_F hdiff_F hcont_dw hosc hbr_fd k
  exact ⟨F, 0, 1, 1 / 2, 1 / 4, 1 / 2, zero_lt_one, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, hstrict, hmul_neg, hfd_err, hbis_exact, hbis_fd⟩

/-- **Unconditional non-degenerate one-sided endpoint derivative witness**:
the function `F(w) = |w|` on `[0, 1]` is not differentiable at `0` in `ℝ`, yet has positive
one-sided derivatives `derivWithin F (Icc 0 1) 0 = 1` and `derivWithin F (Icc 0 1) 1 = 1`,
witnessing `isStrictLocalMinOn_left_of_deriv_pos` and `endpoint_isStrictLocalMinOn_of_mul_pos`. -/
theorem exists_endpoint_abs_witness :
    ∃ (F : ℝ → ℝ) (w₀ w_f : ℝ),
      w₀ < w_f ∧
      ¬ DifferentiableAt ℝ F w₀ ∧
      DifferentiableWithinAt ℝ F (Icc w₀ w_f) w₀ ∧
      DifferentiableWithinAt ℝ F (Icc w₀ w_f) w_f ∧
      0 < derivWithin F (Icc w₀ w_f) w₀ * derivWithin F (Icc w₀ w_f) w_f ∧
      IsStrictLocalMinOn F (Icc w₀ w_f) w₀ := by
  let F : ℝ → ℝ := fun w ↦ |w|
  have hderiv₀ : HasDerivWithinAt F 1 (Icc 0 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
      (fun w hw ↦ abs_of_nonneg hw.1) (abs_of_nonneg le_rfl)
  have hderiv₁ : HasDerivWithinAt F 1 (Icc 0 1) 1 :=
    (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr
      (fun w hw ↦ abs_of_nonneg hw.1) (abs_of_nonneg zero_le_one)
  have hd₀ : derivWithin F (Icc 0 1) 0 = 1 :=
    hderiv₀.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
  have hd₁ : derivWithin F (Icc 0 1) 1 = 1 :=
    hderiv₁.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)
  have hderiv_neg : HasDerivWithinAt F (-1) (Icc (-1) 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr
      (fun w hw ↦ abs_of_nonpos hw.2) (by simp [F])
  have hnot_diff : ¬ DifferentiableAt ℝ F 0 := by
    intro hdiff
    have h1 : deriv F 0 = 1 :=
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)).symm.trans hd₀
    have h2 : deriv F 0 = -1 :=
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (by norm_num) 0 ⟨by norm_num, le_rfl⟩)).symm.trans
        (hderiv_neg.derivWithin (uniqueDiffOn_Icc (by norm_num) 0 ⟨by norm_num, le_rfl⟩))
    linarith
  have hmul : 0 < derivWithin F (Icc 0 1) 0 * derivWithin F (Icc 0 1) 1 := by
    rw [hd₀, hd₁]; norm_num
  exact ⟨F, 0, 1, zero_lt_one, hnot_diff,
    hderiv₀.differentiableWithinAt, hderiv₁.differentiableWithinAt, hmul,
    isStrictLocalMinOn_left_of_deriv_pos zero_lt_one hderiv₀ one_pos⟩

end NonVacuityWitnesses

end Papers.arxiv_2301_13327
