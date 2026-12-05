module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, "Enhanced Fractional Fourier
   Transform (FRFT) scheme based on closed Newton-Cotes rules", arXiv:2311.16379,
   https://arxiv.org/abs/2311.16379. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.CompositeNewtonCotes

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 2: Composite Closed Newton–Cotes Quadrature Formulas

Formalization of Section 2 ("Composite Newton-Cotes Quadrature Formulas") of A. H. Nzokem,
"Enhanced Fractional Fourier Transform (FRFT) scheme based on closed Newton-Cotes rules",
`arXiv:2311.16379`, using `PaperLib.NumericalAnalysis.Quadrature`.

## Main declarations

* `paperNode`, `integral_eq_sum_panels`: nodes `a + i * ((b - a) / M)` and panel splitting.
* `paperPanelBasis`, `paperPanelBasis_kronecker`, `paperPanelInterpolant`,
  `paperPanelInterpolant_integral_eq`, `integral_paperPanelBasis_eq`,
  `paperPanelInterpolant_integral_eq_sum`: panel Lagrange basis, interpolant, and weights.
* `prop1_1_standing_nonvacuous`, `prop1_1_literal_plus_false`, `prop1_1_repaired`,
  `prop1_1_error_bound`, `prop1_1_error_bound_general`, `prop1_1_simpson`: Prop 1.1 `+`-sign
  refutation, repaired `-`-sign remainder, error bounds, and Simpson `Q = 2` specialization.
* `prop1_2_weight_coeff`, `eqp111_poly_expansion`, `eqp111_vandermonde_system`,
  `eqp111_vandermonde_uniqueness`: weight coefficient formula and Vandermonde uniqueness.
* `table1Row`, `table1Weight`, `table1_exact_one` .. `table1_exact_six`, `table1_symm`,
  `table1_sum_ne_order`, `table1_exists_weight_ne`, `newtonCotesWeight_seven_zero` ..
  `newtonCotesWeight_twelve_zero`, `table1_weight_zero_ne`: Table 1 (`Q = 1..6`) and errata.

## Source correspondence

* `Enhanced_FRFT.tex` (Section 2, lines 150–285):
  - `\label{eqp1}` (L152–159): `paperNode*`, `integral_eq_sum_panels`.
  - `\label{eqp2}`–`\label{eqp5}` (L161–185): `paperPanelBasis*`, `paperPanelInterpolant*`,
    `integral_paperPanelBasis_eq*`, `compositeNewtonCotes_eq_sum_panelInterpolant_integral`.
  - Prop 1.1 (`\label{lem1}`, L187–197): `prop1_1_standing_nonvacuous`,
    `prop1_1_literal_plus_false`, `prop1_1_repaired`, `prop1_1_error_bound*`, `prop1_1_simpson`.
  - Prop 1.2 & Vandermonde (`\label{lem2}`, L201–214):
    `prop1_2_weight_coeff` (generalized to all `Q`), `eqp111_*`.
  - Table 1 (`\label{tab1}`, L216, L266–281): `table1Weight`, `table1_exact_one` ..
    `table1_exact_six`, `table1_sum_ne_order`, `table1_exists_weight_ne`,
    `newtonCotesWeight_seven_zero` .. `newtonCotesWeight_twelve_zero`, `table1_weight_zero_ne`.

## Formalization Notes

* **Proposition 1.1 (`\label{lem1}`, `\eqref{eqp10}`, L191)**: writes `+` before the remainder term,
  refuted at `Q = 2, N = 1, a = 0, b = 2, f(x) = x^4` (`prop1_1_literal_plus_false`); repaired sign
  is `-` (`prop1_1_repaired`).
* **Table 1 (`\label{tab1}`, L275–280; cf. L216)**: stops at `Q = 12` (L216 writes `Q ≤ 13`), is
  exact for `Q = 1..6`, and gives rounded rationals for `Q = 7..12` whose sums differ from `Q`
  (`table1_sum_ne_order`) and whose `W_0` entries differ from exact weights
  (`table1_weight_zero_ne`).
-/

public section

namespace Papers.arxiv_2311_16379

open Quadrature
open scoped Polynomial

private lemma poly_eval_cont (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) := by
  simp_rw [Polynomial.eval_eq_sum_range]; fun_prop

/-! ### 1. Equally Spaced Nodes and Panel Splitting -/

/-- The `i`-th equally spaced quadrature node `a + i * ((b - a) / M)` on `[a, b]` with `M`
subintervals. -/
noncomputable def paperNode (a b : ℝ) (M i : ℕ) : ℝ :=
  a + (i : ℝ) * ((b - a) / (M : ℝ))

/-- Definitional unfolding of `paperNode`. -/
theorem paperNode_def :
    paperNode = fun (a b : ℝ) (M i : ℕ) ↦ a + (i : ℝ) * ((b - a) / (M : ℝ)) := by rfl

/-- Pointwise evaluation formula for `paperNode`. -/
@[simp, grind =]
theorem paperNode_apply (a b : ℝ) (M i : ℕ) :
    paperNode a b M i = a + (i : ℝ) * ((b - a) / (M : ℝ)) := by rfl

/-- The initial node `paperNode a b M 0` equals `a`. -/
theorem paperNode_zero (a b : ℝ) (M : ℕ) : paperNode a b M 0 = a := by simp [paperNode_apply]

/-- For `M ≠ 0`, the terminal node `paperNode a b M M` equals `b`. -/
theorem paperNode_self (a b : ℝ) {M : ℕ} (hM : M ≠ 0) : paperNode a b M M = b := by
  rw [paperNode_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM), add_sub_cancel]

/-- Panel-endpoint index identity `x_{Qp + Q} = x_{Q(p + 1)}`. -/
theorem paperNode_panel_end (a b : ℝ) (Q N p : ℕ) :
    paperNode a b (Q * N) (Q * p + Q) = paperNode a b (Q * N) (Q * (p + 1)) := by
  rw [Nat.mul_add, mul_one]

/-- Offset form `x_{Qp + j} = x_{Qp} + j * ((b - a) / (QN))`. -/
theorem paperNode_eq_add_mul (a b : ℝ) (Q N p j : ℕ) :
    paperNode a b (Q * N) (Q * p + j) =
      paperNode a b (Q * N) (Q * p) + (j : ℝ) * ((b - a) / ((Q * N : ℕ) : ℝ)) := by
  simp only [paperNode_apply, Nat.cast_add]; ring

/-- For `a ≤ b` and `M ≠ 0`, every node `paperNode a b M i` (`i ≤ M`) lies in `[a, b]`. -/
theorem paperNode_mem_Icc {a b : ℝ} (hab : a ≤ b) {M i : ℕ} (hM : M ≠ 0) (hi : i ≤ M) :
    paperNode a b M i ∈ Set.Icc a b := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  have h0 : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) hMr.le
  refine ⟨by rw [paperNode_apply]; nlinarith [Nat.cast_nonneg (α := ℝ) i], ?_⟩
  calc a + (i : ℝ) * ((b - a) / (M : ℝ))
      ≤ a + (M : ℝ) * ((b - a) / (M : ℝ)) := by gcongr
    _ = b := by rw [mul_div_cancel₀ _ hMr.ne', add_sub_cancel]

/-- Monotonicity of `paperNode` in the node index when `a ≤ b`. -/
theorem paperNode_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    paperNode a b M i ≤ paperNode a b M j := by
  have h0 : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  rw [paperNode_apply, paperNode_apply]; gcongr

/-- For `a ≠ b`, `1 ≤ Q`, and `1 ≤ N`, panel nodes `i ↦ paperNode a b (Q * N) (Q * p + i)` are
injective. -/
theorem injective_paperPanelNodes {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) {a b : ℝ} (hab : a ≠ b)
    (p : ℕ) : Function.Injective (fun i : Fin (Q + 1) ↦ paperNode a b (Q * N) (Q * p + i)) := by
  have hQN0 : Q * N ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hh_ne : (b - a) / ((Q * N : ℕ) : ℝ) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hab.symm) (Nat.cast_ne_zero.mpr hQN0)
  intro i j hij
  simp only [paperNode_eq_add_mul, add_right_inj, mul_eq_mul_right_iff, hh_ne, or_false] at hij
  exact Fin.ext (Nat.cast_injective hij)

/-- **Panel-splitting identity**: for `1 ≤ Q`, `1 ≤ N`, `a ≤ b`, and `ContinuousOn f (Set.Icc a b)`,
`∫ x in a..b, f x` splits as the sum over `p < N` of `∫ x in x_{Qp}..x_{Qp + Q}, f x`. -/
theorem integral_eq_sum_panels {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    ∫ x in a..b, f x =
      ∑ p ∈ Finset.range N,
        ∫ x in paperNode a b (Q * N) (Q * p)..paperNode a b (Q * N) (Q * p + Q), f x := by
  have hQN0 : Q * N ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  let x : ℕ → ℝ := fun p ↦ paperNode a b (Q * N) (Q * p)
  have hint : ∀ p < N, IntervalIntegrable f MeasureTheory.volume (x p) (x (p + 1)) := fun p hp ↦
    (hf.mono (Set.Icc_subset_Icc
      (paperNode_mem_Icc hab hQN0 (Nat.mul_le_mul_left Q hp.le)).1
      (paperNode_mem_Icc hab hQN0 (Nat.mul_le_mul_left Q hp)).2)).intervalIntegrable_of_Icc
      (paperNode_mono hab (Q * N) (Nat.mul_le_mul_left Q (Nat.le_succ p)))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  dsimp only [x] at hsum
  rw [mul_zero, paperNode_zero, paperNode_self a b hQN0] at hsum
  exact hsum.symm.trans (Finset.sum_congr rfl fun p _ ↦ by rw [paperNode_panel_end])

/-! ### 2. Panel Lagrange Basis, Interpolant, and Integration -/

/-- The `j`-th Lagrange basis polynomial `l_{Qp+j}` over `{x_{Qp}, ..., x_{Qp+Q}}`. -/
noncomputable def paperPanelBasis (a b : ℝ) (Q N p : ℕ) (j : Fin (Q + 1)) : ℝ[X] :=
  Lagrange.basis Finset.univ (fun i : Fin (Q + 1) ↦ paperNode a b (Q * N) (Q * p + i)) j

/-- Definitional unfolding of `paperPanelBasis`. -/
theorem paperPanelBasis_def :
    paperPanelBasis = fun (a b : ℝ) (Q N p : ℕ) (j : Fin (Q + 1)) ↦
      Lagrange.basis Finset.univ (fun i : Fin (Q + 1) ↦ paperNode a b (Q * N) (Q * p + i)) j := by
  rfl

/-- Pointwise evaluation formula for `paperPanelBasis`. -/
@[simp, grind =]
theorem paperPanelBasis_apply (a b : ℝ) (Q N p : ℕ) (j : Fin (Q + 1)) :
    paperPanelBasis a b Q N p j =
      Lagrange.basis Finset.univ (fun i : Fin (Q + 1) ↦ paperNode a b (Q * N) (Q * p + i)) j := by
  rfl

/-- Explicit product form of `(paperPanelBasis a b Q N p j).eval x`. -/
theorem paperPanelBasis_eval_eq_prod (a b : ℝ) (Q N p : ℕ) (j : Fin (Q + 1)) (x : ℝ) :
    (paperPanelBasis a b Q N p j).eval x =
      ∏ i ∈ Finset.univ.erase j, (x - paperNode a b (Q * N) (Q * p + i)) /
        (paperNode a b (Q * N) (Q * p + j) - paperNode a b (Q * N) (Q * p + i)) := by
  simp [paperPanelBasis_apply, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    div_eq_inv_mul]

/-- **Kronecker delta property**: for `1 ≤ Q`, `1 ≤ N`, `a ≠ b`, `l_{Qp+j}(x_{Qp+i}) = δ_{ij}`. -/
theorem paperPanelBasis_kronecker {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) {a b : ℝ} (hab : a ≠ b)
    (p : ℕ) (i j : Fin (Q + 1)) :
    (paperPanelBasis a b Q N p j).eval (paperNode a b (Q * N) (Q * p + i)) =
      if i = j then 1 else 0 := by
  rw [paperPanelBasis_apply]
  split_ifs with hij
  · subst hij; exact Lagrange.eval_basis_self
      (injective_paperPanelNodes hQ hN hab p).injOn (Finset.mem_univ i)
  · exact Lagrange.eval_basis_of_ne
      (v := fun k : Fin (Q + 1) ↦ paperNode a b (Q * N) (Q * p + k))
      (Ne.symm hij) (Finset.mem_univ i)

/-- The degree-`Q` Lagrange interpolant of `f` over `[x_{Qp}, x_{Qp+Q}]`. -/
noncomputable def paperPanelInterpolant (a b : ℝ) (Q N p : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Lagrange.nodalReconstruct
    (fun i : Fin (Q + 1) ↦ paperNode a b (Q * N) (Q * p + i))
    (fun j : Fin (Q + 1) ↦ f (paperNode a b (Q * N) (Q * p + j))) x

/-- Definitional unfolding of `paperPanelInterpolant`. -/
theorem paperPanelInterpolant_def :
    paperPanelInterpolant = fun (a b : ℝ) (Q N p : ℕ) (f : ℝ → ℝ) ↦
      Lagrange.nodalReconstruct
        (fun i : Fin (Q + 1) ↦ paperNode a b (Q * N) (Q * p + i))
        (fun j : Fin (Q + 1) ↦ f (paperNode a b (Q * N) (Q * p + j))) := by
  rfl

/-- Pointwise evaluation formula for `paperPanelInterpolant`. -/
@[simp, grind =]
theorem paperPanelInterpolant_apply (a b : ℝ) (Q N p : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    paperPanelInterpolant a b Q N p f x =
      ∑ j : Fin (Q + 1),
        f (paperNode a b (Q * N) (Q * p + j)) * (paperPanelBasis a b Q N p j).eval x := by
  simp [paperPanelInterpolant, Lagrange.nodalReconstruct_apply, paperPanelBasis_apply,
    smul_eq_mul, mul_comm]

/-- Nodal reproduction on the `p`-th panel for `1 ≤ Q`, `1 ≤ N`, `a ≠ b`. -/
theorem paperPanelInterpolant_node {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) {a b : ℝ} (hab : a ≠ b)
    (p : ℕ) (f : ℝ → ℝ) (i : Fin (Q + 1)) :
    paperPanelInterpolant a b Q N p f (paperNode a b (Q * N) (Q * p + i)) =
      f (paperNode a b (Q * N) (Q * p + i)) :=
  Lagrange.nodalReconstruct_node (injective_paperPanelNodes hQ hN hab p) _ i

/-- Panel integral of `paperPanelInterpolant` splits linearly over the basis integrals. -/
theorem paperPanelInterpolant_integral_eq (a b : ℝ) (Q N p : ℕ) (f : ℝ → ℝ) :
    ∫ x in paperNode a b (Q * N) (Q * p)..paperNode a b (Q * N) (Q * p + Q),
        paperPanelInterpolant a b Q N p f x =
      ∑ j : Fin (Q + 1), f (paperNode a b (Q * N) (Q * p + j)) *
        ∫ x in paperNode a b (Q * N) (Q * p)..paperNode a b (Q * N) (Q * p + Q),
          (paperPanelBasis a b Q N p j).eval x := by
  simp_rw [paperPanelInterpolant_apply]
  refine (intervalIntegral.integral_finsetSum fun j _ ↦
    ((continuous_const.mul (poly_eval_cont _)).intervalIntegrable _ _)).trans ?_
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _

/-- **Basis-polynomial panel integral**: for `1 ≤ Q` and `1 ≤ N`,
`∫_{x_{Qp}}^{x_{Qp+Q}} l_{Qp+j}(x) dx = ((b - a) / (QN)) * newtonCotesWeight Q j`. -/
theorem integral_paperPanelBasis_eq {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (a b : ℝ) (p : ℕ)
    (j : Fin (Q + 1)) :
    ∫ x in paperNode a b (Q * N) (Q * p)..paperNode a b (Q * N) (Q * p + Q),
        (paperPanelBasis a b Q N p j).eval x =
      ((b - a) / ((Q * N : ℕ) : ℝ)) * newtonCotesWeight Q j := by
  by_cases hab : a = b
  · subst hab; simp [paperNode_apply]
  · have hQ0 : Q ≠ 0 := by omega
    have hQN0 : Q * N ≠ 0 := Nat.mul_ne_zero hQ0 (by omega)
    set h : ℝ := (b - a) / ((Q * N : ℕ) : ℝ)
    set t₀ : ℝ := paperNode a b (Q * N) (Q * p)
    set dt : ℝ := (Q : ℝ) * h
    have hdt_ne : dt ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hQ0)
      (div_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) (Nat.cast_ne_zero.mpr hQN0))
    have hnodes : (fun i : Fin (Q + 1) ↦ paperNode a b (Q * N) (Q * p + i)) =
        fun i : Fin (Q + 1) ↦ t₀ + dt * equidistantUnitNodes Q i := by
      ext i; rw [paperNode_eq_add_mul, equidistantUnitNodes_apply,
        ite_eq_right_of_eq_false _ _ (eq_false hQ0)]
      have hQr : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ0
      dsimp only [t₀, dt, h]; field_simp [hQr]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun x ↦ (paperPanelBasis a b Q N p j).eval x) (a := (0 : ℝ)) (b := 1) hdt_ne t₀
    simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hcomp
    have hcongr : ∫ τ in (0 : ℝ)..1, (paperPanelBasis a b Q N p j).eval (dt * τ + t₀) =
        (closedNewtonCotesRule Q).weights j := by
      rw [closedNewtonCotesRule_weights]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [add_comm (dt * τ) t₀, paperPanelBasis_apply, hnodes]
      exact Lagrange.eval_basis_affine hdt_ne j τ
    rw [hcongr, add_comm dt t₀, show t₀ + dt = paperNode a b (Q * N) (Q * p + Q) from
      (paperNode_eq_add_mul a b Q N p Q).symm] at hcomp
    have hres := congrArg (dt * ·) hcomp.symm
    rw [← mul_assoc, mul_inv_cancel₀ hdt_ne, one_mul] at hres
    rw [hres]; dsimp only [dt]
    rw [mul_comm (Q : ℝ) h, mul_assoc, mul_closedNewtonCotesRule_weights_eq]

/-- Product-integral form of `integral_paperPanelBasis_eq` for `1 ≤ Q` and `1 ≤ N`. -/
theorem integral_paperPanelBasis_eq_prod {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (a b : ℝ) (p : ℕ)
    (j : Fin (Q + 1)) :
    ∫ x in paperNode a b (Q * N) (Q * p)..paperNode a b (Q * N) (Q * p + Q),
        (paperPanelBasis a b Q N p j).eval x =
      ((b - a) / ((Q * N : ℕ) : ℝ)) *
        (((-1 : ℝ) ^ (Q - (j : ℕ)) /
          (((j : ℕ).factorial : ℝ) * ((Q - (j : ℕ)).factorial : ℝ))) *
          ∫ y in (0 : ℝ)..Q, ∏ i ∈ (Finset.range (Q + 1)).erase (j : ℕ), (y - (i : ℝ))) := by
  rw [integral_paperPanelBasis_eq hQ hN a b p j,
    newtonCotesWeight_eq_prod_integral (Nat.lt_succ_iff.mp j.isLt)]

/-- **Panel interpolant quadrature identity**: for `1 ≤ Q` and `1 ≤ N`, the integral of
`paperPanelInterpolant` on `[x_{Qp}, x_{Qp+Q}]` equals
`((b - a) / (QN)) * ∑_{j=0}^Q W_j f(x_{Qp+j})`. -/
theorem paperPanelInterpolant_integral_eq_sum {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) (a b : ℝ)
    (p : ℕ) (f : ℝ → ℝ) :
    ∫ x in paperNode a b (Q * N) (Q * p)..paperNode a b (Q * N) (Q * p + Q),
        paperPanelInterpolant a b Q N p f x =
      ((b - a) / ((Q * N : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (Q + 1),
          newtonCotesWeight Q j * f (paperNode a b (Q * N) (Q * p + j)) := by
  rw [paperPanelInterpolant_integral_eq]
  simp_rw [integral_paperPanelBasis_eq hQ hN a b p]
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦
    newtonCotesWeight Q j * f (paperNode a b (Q * N) (Q * p + j))) (Q + 1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Bridge between the sum of panel-interpolant integrals and `Quadrature.compositeNewtonCotes`. -/
theorem compositeNewtonCotes_eq_sum_panelInterpolant_integral {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N)
    (f : ℝ → ℝ) (a b : ℝ) :
    compositeNewtonCotes Q N f a b =
      ∑ p ∈ Finset.range N,
        ∫ x in paperNode a b (Q * N) (Q * p)..paperNode a b (Q * N) (Q * p + Q),
          paperPanelInterpolant a b Q N p f x := by
  simp_rw [paperPanelInterpolant_integral_eq_sum hQ hN a b]
  rw [← Finset.mul_sum, compositeNewtonCotes_apply]
  simp only [smul_eq_mul, paperNode_apply]

/-! ### 3. Composite Remainder Formula: Disproof of Literal `+` Sign, Repair, and Bounds -/

/-- Equivalence between `newtonCotesErrorKernel Q y` and `∫_0^y ∏_{i=0}^Q (t - i) dt`. -/
theorem newtonCotesErrorKernel_eq_integral_prod (Q : ℕ) (y : ℝ) :
    newtonCotesErrorKernel Q y =
      ∫ t in (0 : ℝ)..y, ∏ i ∈ Finset.range (Q + 1), (t - (i : ℝ)) := by
  simp_rw [newtonCotesErrorKernel_apply, newtonCotesNodePoly_eval]

private lemma iteratedDeriv_four_pow_four (x : ℝ) :
    iteratedDeriv 4 (fun t : ℝ ↦ t ^ 4) x = 24 := by
  have h1 : deriv (fun t : ℝ ↦ t ^ 4) = fun t : ℝ ↦ 4 * t ^ 3 :=
    funext fun t ↦ (hasDerivAt_pow 4 t).deriv.trans (by ring)
  have h2 : deriv (fun t : ℝ ↦ 4 * t ^ 3) = fun t : ℝ ↦ 12 * t ^ 2 :=
    funext fun t ↦ ((hasDerivAt_pow 3 t).const_mul 4).deriv.trans (by ring)
  have h3 : deriv (fun t : ℝ ↦ 12 * t ^ 2) = fun t : ℝ ↦ 24 * t :=
    funext fun t ↦ ((hasDerivAt_pow 2 t).const_mul 12).deriv.trans (by ring)
  have h4 : deriv (fun t : ℝ ↦ 24 * t) = fun _ : ℝ ↦ (24 : ℝ) :=
    funext fun t ↦ ((hasDerivAt_id' t).const_mul 24).deriv.trans (by ring)
  rw [iteratedDeriv_succ', h1, iteratedDeriv_succ', h2, iteratedDeriv_succ', h3,
    iteratedDeriv_succ', h4, iteratedDeriv_zero]

/-- **Standing-hypothesis non-vacuity**: the even-order composite error hypotheses are jointly
satisfied at `Q = 2, N = 1, a = 0, b = 2, f x = x ^ 4`. -/
theorem prop1_1_standing_nonvacuous :
    ∃ (Q N : ℕ) (a b : ℝ) (f : ℝ → ℝ),
      Even Q ∧ 2 ≤ Q ∧ 1 ≤ N ∧ a < b ∧
        ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc a b) :=
  ⟨2, 1, 0, 2, fun x ↦ x ^ 4, even_two, le_rfl, le_rfl, by norm_num,
    (contDiff_id.pow 4).contDiffOn⟩

/-- **Refutation of the literal `+`-sign composite Newton–Cotes error formula**: under all standing
hypotheses (`Even Q`, `2 ≤ Q`, `1 ≤ N`, `a < b`, `f ∈ C^{Q+2}([a, b])`), the literal `+`-sign
formula fails at `Q = 2, N = 1, a = 0, b = 2, f(x) = x^4` (`32 / 5` vs `20 / 3 + 4 / 15`). -/
theorem prop1_1_literal_plus_false :
    ¬ ∀ (Q N : ℕ), Even Q → 2 ≤ Q → 1 ≤ N → ∀ (a b : ℝ), a < b →
      ∀ (f : ℝ → ℝ), ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc a b) →
        ∃ η ∈ Set.Ioo a b,
          (∫ x in a..b, f x) =
            compositeNewtonCotes Q N f a b +
              (((b - a) / ((Q * N : ℕ) : ℝ)) ^ (Q + 3) * (N : ℝ) *
                iteratedDeriv (Q + 2) f η / ((Q + 2).factorial : ℝ)) *
                ∫ y in (0 : ℝ)..Q, ∫ t in (0 : ℝ)..y,
                  ∏ i ∈ Finset.range (Q + 1), (t - (i : ℝ)) := by
  intro h
  obtain ⟨η, -, heq⟩ := h 2 1 even_two le_rfl le_rfl 0 2 (by norm_num) (fun x ↦ x ^ 4)
    ((contDiff_id.pow 4).contDiffOn)
  have hlhs : ∫ x in (0 : ℝ)..2, x ^ 4 = 32 / 5 := by rw [integral_pow]; norm_num
  have hcnc : compositeNewtonCotes 2 1 (fun x : ℝ ↦ x ^ 4) 0 2 = 20 / 3 := by
    simp only [compositeNewtonCotes_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      newtonCotesWeight_two_zero, newtonCotesWeight_two_one, newtonCotesWeight_two_two, smul_eq_mul]
    norm_num
  have hker : ∫ y in (0 : ℝ)..((2 : ℕ) : ℝ), ∫ t in (0 : ℝ)..y,
      ∏ i ∈ Finset.range (2 + 1), (t - (i : ℝ)) = 4 / 15 := by
    simp_rw [← newtonCotesErrorKernel_eq_integral_prod]; exact integral_newtonCotesErrorKernel_two
  rw [hlhs, hcnc, hker, iteratedDeriv_four_pow_four η] at heq
  norm_num [Nat.factorial] at heq

/-- **Repaired even-order composite Newton–Cotes error formula**: for `Even Q`, `2 ≤ Q`, `1 ≤ N`,
`a < b`, and `f ∈ C^{Q+2}([a, b])`, there exists `η ∈ (a, b)` with the `-` sign before the
Steffensen kernel remainder. -/
theorem prop1_1_repaired {Q N : ℕ} (hQeven : Even Q) (hQ2 : 2 ≤ Q) (hN : 1 ≤ N)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc a b)) :
    ∃ η ∈ Set.Ioo a b,
      (∫ x in a..b, f x) =
        compositeNewtonCotes Q N f a b -
          (((b - a) / ((Q * N : ℕ) : ℝ)) ^ (Q + 3) * (N : ℝ) *
            iteratedDeriv (Q + 2) f η / ((Q + 2).factorial : ℝ)) *
            ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y := by
  obtain ⟨η, hη, heq⟩ := exists_integral_sub_compositeNewtonCotes_eq hQeven hQ2 hN hab hf
  exact ⟨η, hη, by linarith⟩

/-- **Even-order `O(h^{Q+3})` error bound**: if `|f^{(Q+2)}(x)| ≤ M` on `(a, b)`, then
`|∫_a^b f - compositeNewtonCotes Q N f a b| ≤ (h^{Q+3} N M / (Q+2)!) ∫_0^Q G_Q(y) dy`. -/
theorem prop1_1_error_bound {Q N : ℕ} (hQeven : Even Q) (hQ2 : 2 ≤ Q) (hN : 1 ≤ N)
    {a b M : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((Q + 2 : ℕ) : WithTop ℕ∞) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Ioo a b, |iteratedDeriv (Q + 2) f x| ≤ M) :
    |(∫ x in a..b, f x) - compositeNewtonCotes Q N f a b| ≤
      (((b - a) / ((Q * N : ℕ) : ℝ)) ^ (Q + 3) * (N : ℝ) * M /
        ((Q + 2).factorial : ℝ)) * ∫ y in (0 : ℝ)..Q, newtonCotesErrorKernel Q y :=
  abs_integral_sub_compositeNewtonCotes_le hQeven hQ2 hN hab hf hM

/-- **General-order `O(h^{Q+2})` error bound** (covering odd orders `Q ≥ 1`): for `1 ≤ Q`, `1 ≤ N`,
`a < b`, and `f ∈ C^{Q+1}([a, b])` with `|iteratedDerivWithin (Q+1) f (Set.Icc a b) x| ≤ M`,
the composite error is bounded by `N * (1 + weightNorm) * M / (Q+1)! * (Q * h)^{Q+2}`. -/
theorem prop1_1_error_bound_general {Q N : ℕ} (hQ : 1 ≤ Q) (hN : 1 ≤ N) {a b M : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ((Q + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin (Q + 1) f (Set.Icc a b) x| ≤ M) :
    |(∫ x in a..b, f x) - compositeNewtonCotes Q N f a b| ≤
      (N : ℝ) * ((1 + (closedNewtonCotesRule Q).weightNorm) * M / ((Q + 1).factorial : ℝ) *
        ((Q : ℝ) * ((b - a) / ((Q * N : ℕ) : ℝ))) ^ (Q + 2)) := by
  have hQN0 : Q * N ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  set h : ℝ := (b - a) / ((Q * N : ℕ) : ℝ)
  set dt : ℝ := (Q : ℝ) * h
  have hdt_pos : 0 < dt := mul_pos (Nat.cast_pos.mpr (by omega))
    (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQN0)))
  have hnode : ∀ p : ℕ, a + ((Q : ℝ) * (p : ℝ)) * ((b - a) / ((Q * N : ℕ) : ℝ)) =
      paperNode a b (Q * N) (Q * p) := fun p ↦ by simp only [paperNode_apply, Nat.cast_mul]
  rw [integral_eq_sum_panels hQ hN hab.le hf.continuousOn,
    compositeNewtonCotes_eq_sum_closedNewtonCotesRule hQ]
  simp_rw [hnode, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hpanel : ∀ p ∈ Finset.range N,
      |(∫ x in paperNode a b (Q * N) (Q * p)..paperNode a b (Q * N) (Q * p + Q), f x) -
          (closedNewtonCotesRule Q).evalInterval (paperNode a b (Q * N) (Q * p)) dt f| ≤
        (1 + (closedNewtonCotesRule Q).weightNorm) * M / ((Q + 1).factorial : ℝ) *
          dt ^ (Q + 2) := fun p hp ↦ by
    have hp_lt : p < N := Finset.mem_range.mp hp
    set t₀ : ℝ := paperNode a b (Q * N) (Q * p)
    have ht₀_dt : t₀ + dt = paperNode a b (Q * N) (Q * p + Q) :=
      (paperNode_eq_add_mul a b Q N p Q).symm
    have hsub : Set.Icc t₀ (t₀ + dt) ⊆ Set.Icc a b := Set.Icc_subset_Icc
      (paperNode_mem_Icc hab.le hQN0 (Nat.mul_le_mul_left Q hp_lt.le)).1
      (by rw [ht₀_dt, paperNode_panel_end]
          exact (paperNode_mem_Icc hab.le hQN0 (Nat.mul_le_mul_left Q hp_lt)).2)
    have hbd : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
        ‖iteratedDerivWithin (Q + 1) f (Set.Icc t₀ (t₀ + dt)) s‖ ≤ M := fun s hs ↦ by
      have hid := congrArg (fun m ↦ m (fun _ ↦ (1 : ℝ))) (iteratedFDerivWithin_subset hsub
        (uniqueDiffOn_Icc (by linarith)) (uniqueDiffOn_Icc hab) hf hs)
      change iteratedDerivWithin (Q + 1) f (Set.Icc t₀ (t₀ + dt)) s =
        iteratedDerivWithin (Q + 1) f (Set.Icc a b) s at hid
      rw [hid, Real.norm_eq_abs]; exact hM s (hsub hs)
    simpa [Real.norm_eq_abs, ht₀_dt] using
      (closedNewtonCotesRule Q).norm_integral_sub_evalInterval_le_of_contDiff
        (isInUnitInterval_closedNewtonCotesRule Q) (isExactOfDegree_closedNewtonCotesRule Q)
        hdt_pos (hf.mono hsub) hbd
  exact (Finset.sum_le_sum hpanel).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])

/-- **Simpson `Q = 2` specialization** of the repaired error formula:
`∫_a^b f(x) dx = compositeNewtonCotes 2 N f a b - h^5 N f^{(4)}(η) / 90`. -/
theorem prop1_1_simpson {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (4 : ℕ) f (Set.Icc a b)) :
    ∃ η ∈ Set.Ioo a b,
      (∫ x in a..b, f x) =
        compositeNewtonCotes 2 N f a b -
          ((b - a) / ((2 * N : ℕ) : ℝ)) ^ 5 * (N : ℝ) * iteratedDeriv 4 f η / 90 := by
  obtain ⟨η, hη, heq⟩ := compositeNewtonCotes_two_error hN hab hf
  exact ⟨η, hη, by linarith⟩

/-! ### 4. Weight Coefficient Expansion and Vandermonde Uniqueness -/

/-- **Monomial-coefficient formula for closed Newton–Cotes weights** (generalized to all `Q : ℕ`
with `j ≤ Q`): `W_j = ∑_{i=0}^Q C_i^j (Q^{i+1} / (i + 1)) ((-1)^{Q-j} / (j!(Q-j)!))`. -/
theorem prop1_2_weight_coeff {Q j : ℕ} (hj : j ≤ Q) :
    newtonCotesWeight Q j =
      ∑ i ∈ Finset.range (Q + 1),
        (newtonCotesPoly Q j).coeff i * ((Q : ℝ) ^ (i + 1) / (i + 1 : ℝ)) *
          ((-1 : ℝ) ^ (Q - j) / ((j.factorial : ℝ) * ((Q - j).factorial : ℝ))) := by
  rw [newtonCotesWeight_eq_sum_coeff hj, mul_comm, Finset.sum_mul]

/-- Monomial expansion `∏_{i ≠ j, 0 ≤ i ≤ Q} (y - i) = ∑_{i=0}^Q C_i^j y^i` (`j ≤ Q`). -/
theorem eqp111_poly_expansion {Q j : ℕ} (hj : j ≤ Q) (y : ℝ) :
    ∏ i ∈ (Finset.range (Q + 1)).erase j, (y - (i : ℝ)) =
      ∑ i ∈ Finset.range (Q + 1), (newtonCotesPoly Q j).coeff i * y ^ i := by
  rw [← newtonCotesPoly_eval, newtonCotesPoly_eval_eq_sum hj]

/-- The coefficient vector of `newtonCotesPoly Q j` solves the Vandermonde linear system
`Matrix.vandermonde x *ᵥ C^j = k ↦ ∏_{i ≠ j} (x_k - i)`. -/
theorem eqp111_vandermonde_system {Q j : ℕ} (hj : j ≤ Q) (x : Fin (Q + 1) → ℝ)
    (k : Fin (Q + 1)) :
    Matrix.mulVec (Matrix.vandermonde x)
        (fun i : Fin (Q + 1) ↦ (newtonCotesPoly Q j).coeff i) k =
      ∏ i ∈ (Finset.range (Q + 1)).erase j, (x k - (i : ℝ)) := by
  rw [vandermonde_mulVec_coeff_eq_eval x (natDegree_newtonCotesPoly hj).le k, newtonCotesPoly_eval]

/-- **Vandermonde uniqueness**: for pairwise distinct nodes `x : Fin (Q + 1) → ℝ`, any sequence
`c : ℕ → ℝ` solving the Vandermonde system `Matrix.vandermonde x *ᵥ c = k ↦ ∏_{i ≠ j} (x_k - i)`
agrees with `(newtonCotesPoly Q j).coeff i` for all `i ≤ Q`. -/
theorem eqp111_vandermonde_uniqueness {Q j : ℕ} (hj : j ≤ Q) {c : ℕ → ℝ}
    {x : Fin (Q + 1) → ℝ} (hx : Function.Injective x)
    (hsys : ∀ k : Fin (Q + 1),
      Matrix.mulVec (Matrix.vandermonde x) (fun i : Fin (Q + 1) ↦ c i) k =
        ∏ i ∈ (Finset.range (Q + 1)).erase j, (x k - (i : ℝ))) :
    ∀ i ≤ Q, c i = (newtonCotesPoly Q j).coeff i := by
  refine newtonCotesPoly_coeff_unique hj hx fun k ↦ ?_
  have hk := (hsys k).symm
  rw [Matrix.mulVec, dotProduct] at hk
  have hsum : (∑ i : Fin (Q + 1), Matrix.vandermonde x k i * c i) =
      ∑ i ∈ Finset.range (Q + 1), c i * (x k) ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ c i * (x k) ^ i) (Q + 1)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.vandermonde_apply, mul_comm]
  rwa [hsum] at hk

/-! ### 5. Published Weight Table (`Q = 1..12`): Exact Verification and Errata -/

/-- Published rational quadrature weight row for order `Q ∈ {1, ..., 12}` in the source
paper's weight table (and `[]` outside range). -/
def table1Row (Q : ℕ) : List ℚ :=
  match Q with
  | 1 => [1 / 2, 1 / 2]
  | 2 => [1 / 3, 4 / 3, 1 / 3]
  | 3 => [3 / 8, 9 / 8, 9 / 8, 3 / 8]
  | 4 => [14 / 45, 64 / 45, 8 / 15, 64 / 45, 14 / 45]
  | 5 => [95 / 288, 125 / 96, 125 / 144, 125 / 144, 125 / 96, 95 / 288]
  | 6 => [41 / 140, 54 / 35, 27 / 140, 68 / 35, 27 / 140, 54 / 35, 41 / 140]
  | 7 => [108 / 355, 810 / 559, 343 / 640, 649 / 536, 649 / 536, 343 / 640, 810 / 559,
      108 / 355]
  | 8 => [499 / 1788, 1183 / 712, -182 / 695, 388 / 131, -319 / 249, 388 / 131, -182 / 695,
      1183 / 712, 499 / 1788]
  | 9 => [130 / 453, 419 / 265, 23 / 212, 307 / 158, 213 / 367, 213 / 367, 307 / 158, 23 / 212,
      419 / 265, 130 / 453]
  | 10 => [139 / 518, 245 / 138, -171 / 211, 414 / 91, -557 / 128, 1763 / 247, -557 / 128,
      414 / 91, -171 / 211, 245 / 138, 139 / 518]
  | 11 => [65 / 237, 850 / 499, -83 / 203, 787 / 247, -223 / 184, 227 / 116, 227 / 116,
      -223 / 184, 787 / 247, -83 / 203, 850 / 499, 65 / 237]
  | 12 => [20 / 77, 375 / 199, -270 / 187, 673 / 99, -1019 / 104, 816 / 49, -1537 / 92,
      816 / 49, -1019 / 104, 673 / 99, -270 / 187, 375 / 199, 20 / 77]
  | _ => []

/-- The published rational quadrature weight entry `W_j` for order `Q ∈ {1, ..., 12}` in the
source paper's weight table (and `0` outside range). -/
noncomputable def table1Weight (Q j : ℕ) : ℝ :=
  ((table1Row Q).getD j 0 : ℝ)

/-- Definitional unfolding of `table1Weight`. -/
theorem table1Weight_def (Q j : ℕ) :
    table1Weight Q j = ((table1Row Q).getD j 0 : ℝ) := by
  rfl

private lemma table1Weight_of_gt {Q j : ℕ} (hQ1 : 1 ≤ Q) (hQ12 : Q ≤ 12) (hj : Q < j) :
    table1Weight Q j = 0 := by
  have hlen : (table1Row Q).length = Q + 1 := by interval_cases Q <;> rfl
  rw [table1Weight_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by omega : (table1Row Q).length ≤ j)]
  simp

private lemma table1_exact_aux {Q : ℕ} (hQ1 : 1 ≤ Q) (hQ12 : Q ≤ 12)
    (h : ∀ j ≤ Q, table1Weight Q j = newtonCotesWeight Q j) (j : ℕ) :
    table1Weight Q j = newtonCotesWeight Q j := by
  by_cases hj : j ≤ Q
  · exact h j hj
  · rw [table1Weight_of_gt hQ1 hQ12 (by omega), newtonCotesWeight_of_gt (by omega)]

/-- Exact match between the published weight table and `newtonCotesWeight` at `Q = 1`. -/
theorem table1_exact_one (j : ℕ) : table1Weight 1 j = newtonCotesWeight 1 j :=
  table1_exact_aux le_rfl (by decide) (fun k hk ↦ by
    interval_cases k <;>
      simp [table1Weight, table1Row, newtonCotesWeight_one_zero, newtonCotesWeight_one_one]) j

/-- Exact match between the published weight table and `newtonCotesWeight` at `Q = 2`. -/
theorem table1_exact_two (j : ℕ) : table1Weight 2 j = newtonCotesWeight 2 j :=
  table1_exact_aux (by decide) (by decide) (fun k hk ↦ by
    interval_cases k <;> simp [table1Weight, table1Row, newtonCotesWeight_two_zero,
      newtonCotesWeight_two_one, newtonCotesWeight_two_two]) j

/-- Exact match between the published weight table and `newtonCotesWeight` at `Q = 3`. -/
theorem table1_exact_three (j : ℕ) : table1Weight 3 j = newtonCotesWeight 3 j :=
  table1_exact_aux (by decide) (by decide) (fun k hk ↦ by
    interval_cases k <;> simp [table1Weight, table1Row, newtonCotesWeight_three_zero,
      newtonCotesWeight_three_one, newtonCotesWeight_three_two, newtonCotesWeight_three_three]) j

/-- Exact match between the published weight table and `newtonCotesWeight` at `Q = 4`. -/
theorem table1_exact_four (j : ℕ) : table1Weight 4 j = newtonCotesWeight 4 j :=
  table1_exact_aux (by decide) (by decide) (fun k hk ↦ by
    interval_cases k <;> simp [table1Weight, table1Row, newtonCotesWeight_four_zero,
      newtonCotesWeight_four_one, newtonCotesWeight_four_two, newtonCotesWeight_four_three,
      newtonCotesWeight_four_four]) j

/-- Exact match between the published weight table and `newtonCotesWeight` at `Q = 5`. -/
theorem table1_exact_five (j : ℕ) : table1Weight 5 j = newtonCotesWeight 5 j :=
  table1_exact_aux (by decide) (by decide) (fun k hk ↦ by
    interval_cases k <;> simp [table1Weight, table1Row, newtonCotesWeight_five_zero,
      newtonCotesWeight_five_one, newtonCotesWeight_five_two, newtonCotesWeight_five_three,
      newtonCotesWeight_five_four, newtonCotesWeight_five_five]) j

/-- Exact match between the published weight table and `newtonCotesWeight` at `Q = 6`. -/
theorem table1_exact_six (j : ℕ) : table1Weight 6 j = newtonCotesWeight 6 j :=
  table1_exact_aux (by decide) (by decide) (fun k hk ↦ by
    interval_cases k <;> simp [table1Weight, table1Row, newtonCotesWeight_six_zero,
      newtonCotesWeight_six_one, newtonCotesWeight_six_two, newtonCotesWeight_six_three,
      newtonCotesWeight_six_four, newtonCotesWeight_six_five, newtonCotesWeight_six_six]) j

/-- **Symmetry of exact weight-table entries** for `1 ≤ Q ≤ 6` and `j ≤ Q`. -/
theorem table1_symm {Q j : ℕ} (hQ1 : 1 ≤ Q) (hQ6 : Q ≤ 6) (hj : j ≤ Q) :
    table1Weight Q (Q - j) = table1Weight Q j := by
  have hex : ∀ k : ℕ, table1Weight Q k = newtonCotesWeight Q k := by
    interval_cases Q
    exacts [table1_exact_one, table1_exact_two, table1_exact_three,
      table1_exact_four, table1_exact_five, table1_exact_six]
  rw [hex, hex, newtonCotesWeight_symm hj]

/-- **Row-sum discrepancy**: for every order `Q ∈ {7, 8, 9, 10, 11, 12}`, the sum of the published
rational entries in the source table does not equal `Q`. -/
theorem table1_sum_ne_order {Q : ℕ} (hQ : Q ∈ ({7, 8, 9, 10, 11, 12} : Finset ℕ)) :
    ∑ j ∈ Finset.range (Q + 1), table1Weight Q j ≠ (Q : ℝ) := by
  fin_cases hQ <;>
    · simp only [table1Weight, table1Row, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
      norm_num

/-- **Published-table entry discrepancy**: for each `Q ∈ {7, 8, 9, 10, 11, 12}`, at least one
entry `j ≤ Q` in `table1Weight Q j` differs from the true `newtonCotesWeight Q j`. -/
theorem table1_exists_weight_ne {Q : ℕ} (hQ : Q ∈ ({7, 8, 9, 10, 11, 12} : Finset ℕ)) :
    ∃ j ≤ Q, table1Weight Q j ≠ newtonCotesWeight Q j := by
  by_contra h
  push Not at h
  have hsum : ∑ j ∈ Finset.range (Q + 1), table1Weight Q j =
      ∑ j ∈ Finset.range (Q + 1), newtonCotesWeight Q j :=
    Finset.sum_congr rfl fun j hj ↦ h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [sum_newtonCotesWeight Q] at hsum
  exact table1_sum_ne_order hQ hsum

private lemma newtonCotesPoly_succ_zero (Q : ℕ) (y : ℝ) :
    (newtonCotesPoly (Q + 1) 0).eval y =
      (y - ((Q + 1 : ℕ) : ℝ)) * (newtonCotesPoly Q 0).eval y := by
  simp only [newtonCotesPoly_eval]
  have h1 : (Finset.range (Q + 2)).erase 0 = Finset.Ico 1 (Q + 2) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  have h0 : (Finset.range (Q + 1)).erase 0 = Finset.Ico 1 (Q + 1) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1, h0, Finset.prod_Ico_succ_top (by omega : 1 ≤ Q + 1), mul_comm]

private lemma poly12_mul_sub (c c' : Fin 13 → ℝ) (k : ℝ) (hc12 : c ⟨12, by decide⟩ = 0)
    (h0 : c' 0 = -k * c 0)
    (hsucc : ∀ i : Fin 12, c' i.succ = c i.castSucc - k * c i.succ) (y : ℝ) :
    (y - k) * ∑ i : Fin 13, c i * y ^ (i : ℕ) = ∑ i : Fin 13, c' i * y ^ (i : ℕ) := by
  have h1 : y * ∑ i : Fin 13, c i * y ^ (i : ℕ) =
      ∑ i : Fin 12, c i.castSucc * y ^ ((i : ℕ) + 1) := by
    rw [Finset.mul_sum, Fin.sum_univ_castSucc,
      show Fin.last 12 = (⟨12, by decide⟩ : Fin 13) from rfl,
      show y * (c ⟨12, by decide⟩ * y ^ 12) = 0 from by rw [hc12]; ring, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.val_castSucc, pow_succ]; ring
  have h2 : k * ∑ i : Fin 13, c i * y ^ (i : ℕ) =
      k * c 0 + ∑ i : Fin 12, (k * c i.succ) * y ^ ((i : ℕ) + 1) := by
    rw [Finset.mul_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    exact congrArg (k * c 0 + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  calc (y - k) * ∑ i : Fin 13, c i * y ^ (i : ℕ)
      = y * ∑ i : Fin 13, c i * y ^ (i : ℕ) - k * ∑ i : Fin 13, c i * y ^ (i : ℕ) := by ring
    _ = (-k * c 0) + ∑ i : Fin 12, (c i.castSucc - k * c i.succ) * y ^ ((i : ℕ) + 1) := by
          rw [h1, h2]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    _ = ∑ i : Fin 13, c' i * y ^ (i : ℕ) := by
          symm; rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, h0, hsucc]

private def polyZeroRow (Q : ℕ) : List ℤ :=
  match Q with
  | 6 => [720, -1764, 1624, -735, 175, -21, 1]
  | 7 => [-5040, 13068, -13132, 6769, -1960, 322, -28, 1]
  | 8 => [40320, -109584, 118124, -67284, 22449, -4536, 546, -36, 1]
  | 9 => [-362880, 1026576, -1172700, 723680, -269325, 63273, -9450, 870, -45, 1]
  | 10 => [3628800, -10628640, 12753576, -8409500, 3416930, -902055, 157773, -18150, 1320,
      -55, 1]
  | 11 => [-39916800, 120543840, -150917976, 105258076, -45995730, 13339535, -2637558,
      357423, -32670, 1925, -66, 1]
  | 12 => [479001600, -1486442880, 1931559552, -1414014888, 657206836, -206070150,
      44990231, -6926634, 749463, -55770, 2717, -78, 1]
  | _ => []

private lemma newtonCotesPoly_six_zero_eval (y : ℝ) :
    (newtonCotesPoly 6 0).eval y =
      ∑ i : Fin 13, (((polyZeroRow 6).getD (i : ℕ) 0 : ℤ) : ℝ) * y ^ (i : ℕ) := by
  have hs : (Finset.range 7).erase 0 = {1, 2, 3, 4, 5, 6} := by decide
  rw [newtonCotesPoly_eval, hs]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    or_self, not_false_eq_true, Fin.sum_univ_succ, Fin.sum_univ_zero, polyZeroRow,
    List.getD_eq_getElem?_getD]
  norm_num; ring

private lemma polyZeroRow_step {Q : ℕ} (hQ : Q ∈ ({6, 7, 8, 9, 10, 11} : Finset ℕ))
    (hprev : ∀ y : ℝ, (newtonCotesPoly Q 0).eval y =
      ∑ i : Fin 13, (((polyZeroRow Q).getD (i : ℕ) 0 : ℤ) : ℝ) * y ^ (i : ℕ)) (y : ℝ) :
    (newtonCotesPoly (Q + 1) 0).eval y =
      ∑ i : Fin 13, (((polyZeroRow (Q + 1)).getD (i : ℕ) 0 : ℤ) : ℝ) * y ^ (i : ℕ) := by
  have hc12 : (polyZeroRow Q).getD 12 0 = 0 := by fin_cases hQ <;> decide
  have h0 : (polyZeroRow (Q + 1)).getD 0 0 = -((Q + 1 : ℕ) : ℤ) * (polyZeroRow Q).getD 0 0 := by
    fin_cases hQ <;> decide
  have hsucc : ∀ i : Fin 12,
      (polyZeroRow (Q + 1)).getD ((i : ℕ) + 1) 0 =
        (polyZeroRow Q).getD i 0 - ((Q + 1 : ℕ) : ℤ) * (polyZeroRow Q).getD ((i : ℕ) + 1) 0 := by
    fin_cases hQ <;> decide
  rw [newtonCotesPoly_succ_zero, hprev y]
  refine poly12_mul_sub (fun i : Fin 13 ↦ (((polyZeroRow Q).getD i 0 : ℤ) : ℝ))
    (fun i : Fin 13 ↦ (((polyZeroRow (Q + 1)).getD i 0 : ℤ) : ℝ)) ((Q + 1 : ℕ) : ℝ)
    (by exact_mod_cast hc12) (by exact_mod_cast h0) (fun i ↦ by
      simpa [Fin.val_castSucc, Fin.val_succ] using congrArg (Int.cast (R := ℝ)) (hsucc i)) y

private lemma newtonCotesPoly_zero_eval :
    ∀ {Q : ℕ}, 6 ≤ Q → Q ≤ 12 → ∀ y : ℝ, (newtonCotesPoly Q 0).eval y =
      ∑ i : Fin 13, (((polyZeroRow Q).getD (i : ℕ) 0 : ℤ) : ℝ) * y ^ (i : ℕ)
  | 6, _, _, y => newtonCotesPoly_six_zero_eval y
  | k + 7, _, h2, y => polyZeroRow_step
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
      (newtonCotesPoly_zero_eval (Q := k + 6) (by omega) (by omega)) y
  | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ | 3, _, _, _ | 4, _, _, _ | 5, _, _, _ => by omega

private lemma newtonCotesWeight_zero_eq_row_sum {Q : ℕ} (hQ7 : 7 ≤ Q) (hQ12 : Q ≤ 12) :
    newtonCotesWeight Q 0 = ((-1 : ℝ) ^ Q / (Q.factorial : ℝ)) *
      ∑ i ∈ Finset.range 13,
        (((polyZeroRow Q).getD i 0 : ℤ) : ℝ) * (Q : ℝ) ^ (i + 1) / (i + 1 : ℝ) := by
  rw [newtonCotesWeight_of_le (Nat.zero_le Q)]
  simp_rw [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
    newtonCotesPoly_zero_eval (by omega) hQ12]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ) fun (i : Fin 13) _ ↦
    (by fun_prop : Continuous fun y : ℝ ↦
      (((polyZeroRow Q).getD (i : ℕ) 0 : ℤ) : ℝ) * y ^ (i : ℕ)).intervalIntegrable 0 Q,
    ← Fin.sum_univ_eq_sum_range (fun i ↦
      (((polyZeroRow Q).getD i 0 : ℤ) : ℝ) * (Q : ℝ) ^ (i + 1) / (i + 1 : ℝ)) 13]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  ring

/-- Exact closed Newton–Cotes weight `newtonCotesWeight 7 0 = 5257 / 17280`. -/
theorem newtonCotesWeight_seven_zero : newtonCotesWeight 7 0 = 5257 / 17280 := by
  rw [newtonCotesWeight_zero_eq_row_sum (by decide) (by decide)]
  simp only [polyZeroRow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none]; norm_num [Nat.factorial]

/-- Exact closed Newton–Cotes weight `newtonCotesWeight 8 0 = 3956 / 14175`. -/
theorem newtonCotesWeight_eight_zero : newtonCotesWeight 8 0 = 3956 / 14175 := by
  rw [newtonCotesWeight_zero_eq_row_sum (by decide) (by decide)]
  simp only [polyZeroRow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none]; norm_num [Nat.factorial]

/-- Exact closed Newton–Cotes weight `newtonCotesWeight 9 0 = 25713 / 89600`. -/
theorem newtonCotesWeight_nine_zero : newtonCotesWeight 9 0 = 25713 / 89600 := by
  rw [newtonCotesWeight_zero_eq_row_sum (by decide) (by decide)]
  simp only [polyZeroRow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none]; norm_num [Nat.factorial]

/-- Exact closed Newton–Cotes weight `newtonCotesWeight 10 0 = 80335 / 299376`. -/
theorem newtonCotesWeight_ten_zero : newtonCotesWeight 10 0 = 80335 / 299376 := by
  rw [newtonCotesWeight_zero_eq_row_sum (by decide) (by decide)]
  simp only [polyZeroRow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none]; norm_num [Nat.factorial]

/-- Exact closed Newton–Cotes weight `newtonCotesWeight 11 0 = 4777223 / 17418240`. -/
theorem newtonCotesWeight_eleven_zero : newtonCotesWeight 11 0 = 4777223 / 17418240 := by
  rw [newtonCotesWeight_zero_eq_row_sum (by decide) (by decide)]
  simp only [polyZeroRow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none]; norm_num [Nat.factorial]

/-- Exact closed Newton–Cotes weight `newtonCotesWeight 12 0 = 1364651 / 5255250`. -/
theorem newtonCotesWeight_twelve_zero : newtonCotesWeight 12 0 = 1364651 / 5255250 := by
  rw [newtonCotesWeight_zero_eq_row_sum (by decide) (by decide)]
  simp only [polyZeroRow, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]; norm_num [Nat.factorial]

/-- **Exact `W_0` discrepancy**: for every `Q ∈ {7, 8, 9, 10, 11, 12}`, the true closed
Newton–Cotes weight `newtonCotesWeight Q 0` differs from the published entry `table1Weight Q 0`. -/
theorem table1_weight_zero_ne {Q : ℕ} (hQ : Q ∈ ({7, 8, 9, 10, 11, 12} : Finset ℕ)) :
    newtonCotesWeight Q 0 ≠ table1Weight Q 0 := by
  fin_cases hQ
  · rw [newtonCotesWeight_seven_zero]; simp [table1Weight, table1Row]; norm_num
  · rw [newtonCotesWeight_eight_zero]; simp [table1Weight, table1Row]; norm_num
  · rw [newtonCotesWeight_nine_zero]; simp [table1Weight, table1Row]; norm_num
  · rw [newtonCotesWeight_ten_zero]; simp [table1Weight, table1Row]; norm_num
  · rw [newtonCotesWeight_eleven_zero]; simp [table1Weight, table1Row]; norm_num
  · rw [newtonCotesWeight_twelve_zero]; simp [table1Weight, table1Row]; norm_num

end Papers.arxiv_2311_16379

end
