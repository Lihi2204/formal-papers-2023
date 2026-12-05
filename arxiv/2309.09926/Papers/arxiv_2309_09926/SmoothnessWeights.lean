module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.WENO
public import Papers.arxiv_2309_09926.VandermondeDivDiff

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smoothness Indicators, WENO-E Nonlinear Weights, and Theorem 2

Formalization of the $L^1$-norm local smoothness indicators $\beta_m$, global smoothness
indicator $\zeta$, WENO-E nonlinear weights $\omega_m$, Errata 4 and 5 counterexamples and
repaired indicator asymptotics, and unconditional $\mathcal{O}(\Delta x^3)$ nonlinear weight
convergence from Section 3 and Remarks 4.1 and 4.3 (`arXiv:2309.09926`).

## Main declarations

* Indicators & WENO-E weights: `Papers.arxiv_2309_09926.betaIndicator`,
  `Papers.arxiv_2309_09926.zetaIndicator`, `Papers.arxiv_2309_09926.wenoEWeight`,
  `Papers.arxiv_2309_09926.betaIndicator_nonneg`,
  `Papers.arxiv_2309_09926.zetaIndicator_nonneg`,
  `Papers.arxiv_2309_09926.wenoEWeight_nonneg`,
  `Papers.arxiv_2309_09926.wenoEWeight_le_one`,
  `Papers.arxiv_2309_09926.sum_wenoEWeight_eq_one`,
  `Papers.arxiv_2309_09926.abs_wenoEWeight_sub_linear_le`.
* Erratum 4 disproofs & repaired asymptotics: `Papers.arxiv_2309_09926.betaExpr`,
  `Papers.arxiv_2309_09926.betaIndicator_zero_pow5_counterexample`,
  `Papers.arxiv_2309_09926.betaIndicator_zero_mixedSigns_counterexample`,
  `Papers.arxiv_2309_09926.betaIndicator_sub_betaExpr_isBigO_pow_eight`,
  `Papers.arxiv_2309_09926.zetaIndicator_sub_asymp_isBigO_pow_nine`,
  `Papers.arxiv_2309_09926.zetaIndicator_isBigO_pow_five`.
* Theorem 2, critical-point witness, & Remark 4.1:
  `Papers.arxiv_2309_09926.wenoEWeight_sub_linear_isBigO`,
  `Papers.arxiv_2309_09926.wenoEWeight_sub_constLinear_isBigO`,
  `Papers.arxiv_2309_09926.criticalPoint_pow6_iteratedDeriv`,
  `Papers.arxiv_2309_09926.wenoEWeight_pow6_sub_linear_isBigO`,
  `Papers.arxiv_2309_09926.wenoZIdealWeights`,
  `Papers.arxiv_2309_09926.wenoZIdealWeights_pos`,
  `Papers.arxiv_2309_09926.wenoZIdealWeights_nonneg`,
  `Papers.arxiv_2309_09926.sum_wenoZIdealWeights_eq_one`,
  `Papers.arxiv_2309_09926.wenoEWeight_ideal_sub_linear_isBigO`.

## Source correspondence

`Dispersive_LR.tex` (Section 3, lines 550–601; Remarks 4.1 & 4.3,
lines 640–673): `\label{beta}` / `\label{zeta}` / `\label{eqn:nonlinearw}` (lines 550–564),
smoothness indicator expansions (lines 577–585), Theorem 2 (lines 586–601), Remark 4.1 (line 664),
and Remark 4.3 (line 672).

## Formalization Notes

1. **Erratum 4 (`lines 580–585`)**:
   The paper writes $\beta_0 = |g^{(3)}|\Delta x^3 + |g^{(4)}|\Delta x^4 - \frac{3}{8}|g^{(5)}|
   \Delta x^5 + \cdots$ and $\zeta = |g^{(5)}|\Delta x^5 + \frac{5}{24}|g^{(7)}|\Delta x^7 +
   \mathcal{O}(\Delta x^9)$ without sign hypotheses. Both fail in general: on $F(x) = x^5 / 120$
   at $x_0 = 0, \Delta x = 1$, line 580 yields $-3/8 < 0$ whereas $\beta_0 = 5/8 > 0$
   (`betaIndicator_zero_pow5_counterexample`), and on $F(x) = x^3 / 6 - x^4 / 24 + x^5 / 120$ at
   $x_0 = 0, \Delta x = 1/10$, mixed signs falsify line 580
   (`betaIndicator_zero_mixedSigns_counterexample`). Repaired faithfully on `𝓝[>] 0`: lines
   580–582 hold to $\mathcal{O}(\Delta x^8)$ for $F \in C^8$ when $F^{(3)},\dots,F^{(7)}$ share
   a strict sign (`betaIndicator_sub_betaExpr_isBigO_pow_eight`), and line 583 holds to
   $\mathcal{O}(\Delta x^9)$ for $F \in C^9$ (`zetaIndicator_sub_asymp_isBigO_pow_nine`).
   Unconditionally, $\zeta = \mathcal{O}(\Delta x^5)$ holds for all $F \in C^5$
   (`zetaIndicator_isBigO_pow_five`).
2. **Erratum 5 (`lines 588–595`)**:
   Lines 588–591 split into $g^{(3)} \neq 0$ vs. $g^{(3)} = 0, g^{(4)} \neq 0$ and line 595 swaps
   $d_m$ and $\omega_m$. In fact $\omega_m - d_m = \mathcal{O}(\Delta x^3)$ holds unconditionally
   for all $F \in C^5$ via $\zeta = \mathcal{O}(\Delta x^5)$ and
   `NumericalAnalysis.FiniteVolume.abs_wenoZWeight_sub_linear_le` (`wenoEWeight_sub_linear_isBigO`).
-/

public section

namespace Papers.arxiv_2309_09926

open Filter Set
open scoped Asymptotics Topology

/-! ### 1. Smoothness Indicators `β_m`, `ζ`, and WENO-E Nonlinear Weights -/

section IndicatorsAndWeights

/-- Local $L^1$ smoothness indicator $\beta_m = |\mathcal{D}_m^3 F| + |\mathcal{D}_m^4 F|$. -/
noncomputable def betaIndicator (m : Fin 3) (F : ℝ → ℝ) (x₀ Δx : ℝ) : ℝ :=
  |divDiff3 m F x₀ Δx| + |divDiff4 m F x₀ Δx|

/-- Global smoothness indicator $\zeta = |\beta_0 - \beta_2|$. -/
noncomputable def zetaIndicator (F : ℝ → ℝ) (x₀ Δx : ℝ) : ℝ :=
  |betaIndicator 0 F x₀ Δx - betaIndicator 2 F x₀ Δx|

/-- Normalized WENO-E nonlinear weight $\omega_m$ with regularization $\varepsilon = \Delta x^2$
built on `NumericalAnalysis.FiniteVolume.wenoZWeight`. -/
noncomputable def wenoEWeight (d : Fin 3 → ℝ) (F : ℝ → ℝ) (x₀ Δx : ℝ) (m : Fin 3) : ℝ :=
  NumericalAnalysis.FiniteVolume.wenoZWeight (Δx ^ 2) (zetaIndicator F x₀ Δx) d
    (fun k ↦ betaIndicator k F x₀ Δx) m

theorem betaIndicator_def (m : Fin 3) (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    betaIndicator m F x₀ Δx = |divDiff3 m F x₀ Δx| + |divDiff4 m F x₀ Δx| := by rfl

theorem zetaIndicator_def (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    zetaIndicator F x₀ Δx = |betaIndicator 0 F x₀ Δx - betaIndicator 2 F x₀ Δx| := by rfl

theorem wenoEWeight_def (d : Fin 3 → ℝ) (F : ℝ → ℝ) (x₀ Δx : ℝ) (m : Fin 3) :
    wenoEWeight d F x₀ Δx m =
      NumericalAnalysis.FiniteVolume.wenoZWeight (Δx ^ 2) (zetaIndicator F x₀ Δx) d
        (fun k ↦ betaIndicator k F x₀ Δx) m := by rfl

@[simp] theorem betaIndicator_const (m : Fin 3) (c x₀ Δx : ℝ) :
    betaIndicator m (fun _ ↦ c) x₀ Δx = 0 := by simp [betaIndicator_def]

@[simp, grind =] theorem betaIndicator_zero_step (m : Fin 3) (F : ℝ → ℝ) (x₀ : ℝ) :
    betaIndicator m F x₀ 0 = 0 := by simp [betaIndicator_def]

@[simp] theorem zetaIndicator_const (c x₀ Δx : ℝ) :
    zetaIndicator (fun _ ↦ c) x₀ Δx = 0 := by simp [zetaIndicator_def]

@[simp, grind =] theorem zetaIndicator_zero_step (F : ℝ → ℝ) (x₀ : ℝ) :
    zetaIndicator F x₀ 0 = 0 := by simp [zetaIndicator_def]

/-- Every local smoothness indicator `betaIndicator` is nonnegative. -/
theorem betaIndicator_nonneg (m : Fin 3) (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    0 ≤ betaIndicator m F x₀ Δx := by rw [betaIndicator_def]; positivity

/-- The global smoothness indicator `zetaIndicator` is nonnegative. -/
theorem zetaIndicator_nonneg (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    0 ≤ zetaIndicator F x₀ Δx := by rw [zetaIndicator_def]; positivity

/-- Nonnegativity of `wenoEWeight` for `Δx ≠ 0` and nonnegative ideal weights with positive sum. -/
theorem wenoEWeight_nonneg {d : Fin 3 → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_pos : 0 < ∑ k : Fin 3, d k) (F : ℝ → ℝ) (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (m : Fin 3) :
    0 ≤ wenoEWeight d F x₀ Δx m := by
  rw [wenoEWeight_def]
  exact NumericalAnalysis.FiniteVolume.wenoZWeight_nonneg hd_nonneg hd_pos
    (zetaIndicator_nonneg F x₀ Δx) (sq_pos_of_ne_zero hΔx)
    (fun k ↦ betaIndicator_nonneg k F x₀ Δx) m

/-- Upper bound `wenoEWeight ≤ 1` for nonzero step `Δx ≠ 0`. -/
theorem wenoEWeight_le_one {d : Fin 3 → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_pos : 0 < ∑ k : Fin 3, d k) (F : ℝ → ℝ) (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (m : Fin 3) :
    wenoEWeight d F x₀ Δx m ≤ 1 := by
  rw [wenoEWeight_def]
  exact NumericalAnalysis.FiniteVolume.wenoZWeight_le_one hd_nonneg hd_pos
    (zetaIndicator_nonneg F x₀ Δx) (sq_pos_of_ne_zero hΔx)
    (fun k ↦ betaIndicator_nonneg k F x₀ Δx) m

/-- Partition of unity `∑ m, wenoEWeight d F x₀ Δx m = 1` for `Δx ≠ 0` and simplex weights. -/
theorem sum_wenoEWeight_eq_one {d : Fin 3 → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_sum : ∑ k : Fin 3, d k = 1) (F : ℝ → ℝ) (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) :
    ∑ m : Fin 3, wenoEWeight d F x₀ Δx m = 1 := by
  simp_rw [wenoEWeight_def]
  exact NumericalAnalysis.FiniteVolume.sum_wenoZWeight_eq_one hd_nonneg (by linarith)
    (zetaIndicator_nonneg F x₀ Δx) (sq_pos_of_ne_zero hΔx)
    (fun k ↦ betaIndicator_nonneg k F x₀ Δx)

@[simp] theorem wenoEWeight_const {d : Fin 3 → ℝ} (hd_sum : ∑ k : Fin 3, d k = 1)
    (c x₀ Δx : ℝ) (m : Fin 3) : wenoEWeight d (fun _ ↦ c) x₀ Δx m = d m := by
  rw [wenoEWeight_def, zetaIndicator_const]
  exact NumericalAnalysis.FiniteVolume.wenoZWeight_of_tau_zero hd_sum m

@[simp, grind =] theorem wenoEWeight_zero_step {d : Fin 3 → ℝ} (hd_sum : ∑ k : Fin 3, d k = 1)
    (F : ℝ → ℝ) (x₀ : ℝ) (m : Fin 3) : wenoEWeight d F x₀ 0 m = d m := by
  rw [wenoEWeight_def, zetaIndicator_zero_step]
  exact NumericalAnalysis.FiniteVolume.wenoZWeight_of_tau_zero hd_sum m

/-- Sharp deviation bound `|wenoEWeight - d m| ≤ d m * (zetaIndicator / Δx^2)` for `Δx ≠ 0`. -/
theorem abs_wenoEWeight_sub_linear_le {d : Fin 3 → ℝ} (hd_nonneg : ∀ k, 0 ≤ d k)
    (hd_sum : ∑ k : Fin 3, d k = 1) (F : ℝ → ℝ) (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (m : Fin 3) :
    |wenoEWeight d F x₀ Δx m - d m| ≤ d m * (zetaIndicator F x₀ Δx / Δx ^ 2) := by
  rw [wenoEWeight_def]
  exact NumericalAnalysis.FiniteVolume.abs_wenoZWeight_sub_linear_le hd_nonneg hd_sum
    (zetaIndicator_nonneg F x₀ Δx) (sq_pos_of_ne_zero hΔx)
    (fun k ↦ betaIndicator_nonneg k F x₀ Δx) m

end IndicatorsAndWeights

/-! ### 2. Erratum 4 Disproofs & Repaired Smoothness Indicator Theory -/

section Erratum4AndSmoothness

/-- Literal fifth-to-seventh-order truncated smoothness-indicator expression claimed in the
source paper for `β_0, β_1, β_2`. -/
noncomputable def betaExpr (k : Fin 3) (g3 g4 g5 g6 g7 Δx : ℝ) : ℝ :=
  if k = 0 then
    |g3| * Δx ^ 3 + |g4| * Δx ^ 4 - (3 / 8 : ℝ) * |g5| * Δx ^ 5 +
      (7 / 24 : ℝ) * |g6| * Δx ^ 6 - (187 / 1920 : ℝ) * |g7| * Δx ^ 7
  else
    |g3| * Δx ^ 3 + |g4| * Δx ^ 4 + (5 / 8 : ℝ) * |g5| * Δx ^ 5 +
      (7 / 24 : ℝ) * |g6| * Δx ^ 6 + (71 / 640 : ℝ) * |g7| * Δx ^ 7

theorem betaExpr_def (k : Fin 3) (g3 g4 g5 g6 g7 Δx : ℝ) :
    betaExpr k g3 g4 g5 g6 g7 Δx = if k = 0 then
      |g3| * Δx ^ 3 + |g4| * Δx ^ 4 - (3 / 8 : ℝ) * |g5| * Δx ^ 5 +
        (7 / 24 : ℝ) * |g6| * Δx ^ 6 - (187 / 1920 : ℝ) * |g7| * Δx ^ 7
    else
      |g3| * Δx ^ 3 + |g4| * Δx ^ 4 + (5 / 8 : ℝ) * |g5| * Δx ^ 5 +
        (7 / 24 : ℝ) * |g6| * Δx ^ 6 + (71 / 640 : ℝ) * |g7| * Δx ^ 7 := by rfl

@[simp, grind =] theorem betaExpr_zero (g3 g4 g5 g6 g7 Δx : ℝ) :
    betaExpr 0 g3 g4 g5 g6 g7 Δx = |g3| * Δx ^ 3 + |g4| * Δx ^ 4 -
      (3 / 8 : ℝ) * |g5| * Δx ^ 5 + (7 / 24 : ℝ) * |g6| * Δx ^ 6 -
      (187 / 1920 : ℝ) * |g7| * Δx ^ 7 := by simp [betaExpr_def]

@[simp, grind =] theorem betaExpr_one (g3 g4 g5 g6 g7 Δx : ℝ) :
    betaExpr 1 g3 g4 g5 g6 g7 Δx = |g3| * Δx ^ 3 + |g4| * Δx ^ 4 +
      (5 / 8 : ℝ) * |g5| * Δx ^ 5 + (7 / 24 : ℝ) * |g6| * Δx ^ 6 +
      (71 / 640 : ℝ) * |g7| * Δx ^ 7 := by simp [betaExpr_def]

@[simp, grind =] theorem betaExpr_two (g3 g4 g5 g6 g7 Δx : ℝ) :
    betaExpr 2 g3 g4 g5 g6 g7 Δx = |g3| * Δx ^ 3 + |g4| * Δx ^ 4 +
      (5 / 8 : ℝ) * |g5| * Δx ^ 5 + (7 / 24 : ℝ) * |g6| * Δx ^ 6 +
      (71 / 640 : ℝ) * |g7| * Δx ^ 7 := by simp [betaExpr_def]

/-- Erratum 4 counterexample 1 (vanishing lower derivatives): on $F(x) = x^5 / 120$ at $x_0 = 0$,
$\Delta x = 1$, literal `betaExpr 0` gives $-3/8 < 0$, whereas `betaIndicator 0 F 0 1 = 5/8 > 0`
(and `zetaIndicator F 0 1 = 7/4 ≠ 1`). -/
theorem betaIndicator_zero_pow5_counterexample :
    let F : ℝ → ℝ := fun x ↦ x ^ 5 / 120
    let expr := betaExpr 0 (iteratedDeriv 3 F 0) (iteratedDeriv 4 F 0)
      (iteratedDeriv 5 F 0) (iteratedDeriv 6 F 0) (iteratedDeriv 7 F 0) 1
    expr = -3 / 8 ∧ expr < 0 ∧ betaIndicator 0 F 0 1 = 5 / 8 ∧
      betaIndicator 0 F 0 1 ≠ expr ∧ zetaIndicator F 0 1 = 7 / 4 := by
  dsimp only
  have hderiv : ∀ k : ℕ, iteratedDeriv k (fun x : ℝ ↦ x ^ 5 / 120) 0 =
      if k = 5 then 1 else 0 := fun k ↦ by
    rw [iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]; split_ifs <;> norm_num [Nat.factorial]
  have hb0 : betaIndicator 0 (fun x : ℝ ↦ x ^ 5 / 120) 0 1 = 5 / 8 := by
    rw [betaIndicator_def, divDiff3_zero, divDiff4_zero]; norm_num
  have hb2 : betaIndicator 2 (fun x : ℝ ↦ x ^ 5 / 120) 0 1 = 19 / 8 := by
    rw [betaIndicator_def, divDiff3_two, divDiff4_two]; norm_num
  have hzeta : zetaIndicator (fun x : ℝ ↦ x ^ 5 / 120) 0 1 = 7 / 4 := by
    rw [zetaIndicator_def, hb0, hb2]; norm_num
  refine ⟨by simp [hderiv]; norm_num, by simp [hderiv], hb0, ?_, hzeta⟩
  rw [hb0]; simp [hderiv]; norm_num

/-- Erratum 4 counterexample 2 (mixed derivative signs): on
$F(x) = x^3 / 6 - x^4 / 24 + x^5 / 120$ at $x_0 = 0$, $\Delta x = 1/10$, opposite signs of
$F^{(3)}(0) = 1$ and $F^{(4)}(0) = -1$ cause `betaIndicator 0` to differ from `betaExpr 0`. -/
theorem betaIndicator_zero_mixedSigns_counterexample :
    let F : ℝ → ℝ := fun x ↦ x ^ 3 / 6 - x ^ 4 / 24 + x ^ 5 / 120
    betaIndicator 0 F 0 (1 / 10) ≠
      betaExpr 0 (iteratedDeriv 3 F 0) (iteratedDeriv 4 F 0) (iteratedDeriv 5 F 0)
        (iteratedDeriv 6 F 0) (iteratedDeriv 7 F 0) (1 / 10) := by
  dsimp only
  set F : ℝ → ℝ := fun x ↦ x ^ 3 / 6 - x ^ 4 / 24 + x ^ 5 / 120
  have hderiv : ∀ k : ℕ, iteratedDeriv k F 0 =
      (if k = 3 then 1 else 0) - (if k = 4 then 1 else 0) + (if k = 5 then 1 else 0) := by
    intro k
    have hc : ∀ (m : ℕ) (d : ℝ), ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ m / d) := fun m d ↦
      ((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow m).div_const d
    have h1 : iteratedDeriv k F 0 = iteratedDeriv k (fun x : ℝ ↦ x ^ 3 / 6 - x ^ 4 / 24) 0 +
        iteratedDeriv k (fun x : ℝ ↦ x ^ 5 / 120) 0 :=
      iteratedDeriv_add (n := k) (((hc 3 6).sub (hc 4 24)).of_le le_top).contDiffAt
        ((hc 5 120).of_le le_top).contDiffAt
    have h2 : iteratedDeriv k (fun x : ℝ ↦ x ^ 3 / 6 - x ^ 4 / 24) 0 =
        iteratedDeriv k (fun x : ℝ ↦ x ^ 3 / 6) 0 - iteratedDeriv k (fun x : ℝ ↦ x ^ 4 / 24) 0 :=
      iteratedDeriv_sub (n := k) ((hc 3 6).of_le le_top).contDiffAt
        ((hc 4 24).of_le le_top).contDiffAt
    rw [h1, h2]; simp only [iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
    split_ifs <;> norm_num [Nat.factorial]
  have hb0 : betaIndicator 0 F 0 (1 / 10) = 1 / 1000 + 1 / 10000 + (5 / 8 : ℝ) / 100000 := by
    rw [betaIndicator_def, divDiff3_zero, divDiff4_zero]; simp only [F]; norm_num
  have hexpr : betaExpr 0 (iteratedDeriv 3 F 0) (iteratedDeriv 4 F 0) (iteratedDeriv 5 F 0)
      (iteratedDeriv 6 F 0) (iteratedDeriv 7 F 0) (1 / 10) =
      1 / 1000 + 1 / 10000 - (3 / 8 : ℝ) / 100000 := by
    rw [hderiv 3, hderiv 4, hderiv 5, hderiv 6, hderiv 7]; norm_num
  rw [hb0, hexpr]; norm_num

private theorem eventually_pos_of_sub_mul_pow_isBigO {f : ℝ → ℝ} {c : ℝ} {k : ℕ}
    (hc : 0 < c) (hf : (fun Δx : ℝ ↦ f Δx - c * Δx ^ k) =O[𝓝[>] 0] fun Δx ↦ Δx ^ (k + 1)) :
    ∀ᶠ Δx in 𝓝[>] 0, 0 < f Δx := by
  obtain ⟨C, hC⟩ := hf.bound
  set C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  filter_upwards [hC, Ioo_mem_nhdsGT (show 0 < c / (2 * C') by positivity)] with Δx hΔx hIoo
  have hpow_pos : 0 < Δx ^ k := pow_pos hIoo.1 k
  have hnorm : |f Δx - c * Δx ^ k| ≤ C' * Δx ^ (k + 1) := by
    have h1 : ‖f Δx - c * Δx ^ k‖ ≤ C * ‖Δx ^ (k + 1)‖ := hΔx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hIoo.1 (k + 1))] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_pos hIoo.1 (k + 1)).le)
  have hbound : C' * Δx ^ (k + 1) ≤ (c / 2) * Δx ^ k := by
    have := (lt_div_iff₀' (by positivity : 0 < 2 * C')).mp hIoo.2
    rw [pow_succ]
    calc C' * (Δx ^ k * Δx) = (C' * Δx) * Δx ^ k := by ring
      _ ≤ (c / 2) * Δx ^ k := mul_le_mul_of_nonneg_right (by linarith) hpow_pos.le
  linarith [(abs_le.mp (hnorm.trans hbound)).1, mul_pos (half_pos hc) hpow_pos]

private theorem eventually_neg_of_sub_mul_pow_isBigO {f : ℝ → ℝ} {c : ℝ} {k : ℕ}
    (hc : c < 0) (hf : (fun Δx : ℝ ↦ f Δx - c * Δx ^ k) =O[𝓝[>] 0] fun Δx ↦ Δx ^ (k + 1)) :
    ∀ᶠ Δx in 𝓝[>] 0, f Δx < 0 := by
  have hneg : (fun Δx : ℝ ↦ (-f Δx) - (-c) * Δx ^ k) =O[𝓝[>] 0] fun Δx ↦ Δx ^ (k + 1) := by
    simpa only [neg_mul, sub_neg_eq_add, show ∀ a b : ℝ, -a + b = -(a - b) by intros; ring] using
      hf.neg_left
  filter_upwards [eventually_pos_of_sub_mul_pow_isBigO (neg_pos.mpr hc) hneg] with Δx hΔx
  linarith

private theorem divDiff_signed_sum_taylor8 (m : Fin 3) {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 8 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ (divDiff3 m F x₀ Δx + divDiff4 m F x₀ Δx) -
      (iteratedDeriv 3 F x₀ * Δx ^ 3 + iteratedDeriv 4 F x₀ * Δx ^ 4 +
        (if m = 0 then (-3 / 8 : ℝ) else 5 / 8) * iteratedDeriv 5 F x₀ * Δx ^ 5 +
        (7 / 24 : ℝ) * iteratedDeriv 6 F x₀ * Δx ^ 6 +
        (if m = 0 then (-187 / 1920 : ℝ) else 71 / 640) * iteratedDeriv 7 F x₀ * Δx ^ 7))
      =O[𝓝 0] fun Δx ↦ Δx ^ 8 := by
  have hsum := (divDiff3_taylor_isBigO m (N := 8) (by decide) hx₀ hF).add
    (divDiff4_taylor_isBigO m (N := 8) (by decide) hx₀ hF)
  refine hsum.congr_left fun Δx ↦ ?_
  fin_cases m <;> · dsimp; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    dm3TaylorCoeff_def, dm4TaylorCoeff_def]; norm_num; ring

private theorem eventually_betaIndicator_eq_signed (m : Fin 3) {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β))
    (hsgn : (0 < iteratedDeriv 3 F x₀ ∧ 0 < iteratedDeriv 4 F x₀) ∨
      (iteratedDeriv 3 F x₀ < 0 ∧ iteratedDeriv 4 F x₀ < 0)) :
    ∀ᶠ Δx in 𝓝[>] 0, betaIndicator m F x₀ Δx =
      if 0 < iteratedDeriv 3 F x₀ then divDiff3 m F x₀ Δx + divDiff4 m F x₀ Δx
      else -(divDiff3 m F x₀ Δx + divDiff4 m F x₀ Δx) := by
  have hd3 : (fun Δx : ℝ ↦ divDiff3 m F x₀ Δx - iteratedDeriv 3 F x₀ * Δx ^ 3) =O[𝓝[>] 0]
      fun Δx ↦ Δx ^ 4 :=
    ((divDiff3_tendsto_taylor m hx₀ hF).congr_left fun _ ↦ by ring).mono nhdsWithin_le_nhds |>.trans
      ((isBigO_pow_le_of_nhds_zero (by omega : 4 ≤ 5)).mono nhdsWithin_le_nhds)
  have hd4 : (fun Δx : ℝ ↦ divDiff4 m F x₀ Δx - iteratedDeriv 4 F x₀ * Δx ^ 4) =O[𝓝[>] 0]
      fun Δx ↦ Δx ^ 5 :=
    ((divDiff4_tendsto_taylor m hx₀ hF).congr_left fun _ ↦ by ring).mono nhdsWithin_le_nhds
  rcases hsgn with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · filter_upwards [eventually_pos_of_sub_mul_pow_isBigO h3 hd3,
      eventually_pos_of_sub_mul_pow_isBigO h4 hd4] with Δx hp3 hp4
    simp only [betaIndicator_def, h3, ↓reduceIte, abs_of_pos hp3, abs_of_pos hp4]
  · filter_upwards [eventually_neg_of_sub_mul_pow_isBigO h3 hd3,
      eventually_neg_of_sub_mul_pow_isBigO h4 hd4] with Δx hn3 hn4
    simp only [betaIndicator_def, h3.not_gt, ↓reduceIte, abs_of_neg hn3, abs_of_neg hn4]; ring

/-- Repaired smoothness indicator expansion: when $F \in C^8(\alpha, \beta)$ and
$F^{(3)}(x_0), \dots, F^{(7)}(x_0)$ share the same strict sign, `betaExpr` matches
`betaIndicator` up to $\mathcal{O}(\Delta x^8)$ as $\Delta x \to 0^+$. -/
theorem betaIndicator_sub_betaExpr_isBigO_pow_eight (m : Fin 3) {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 8 F (Set.Ioo α β))
    (hsgn : (0 < iteratedDeriv 3 F x₀ ∧ 0 < iteratedDeriv 4 F x₀ ∧
        0 < iteratedDeriv 5 F x₀ ∧ 0 < iteratedDeriv 6 F x₀ ∧ 0 < iteratedDeriv 7 F x₀) ∨
      (iteratedDeriv 3 F x₀ < 0 ∧ iteratedDeriv 4 F x₀ < 0 ∧
        iteratedDeriv 5 F x₀ < 0 ∧ iteratedDeriv 6 F x₀ < 0 ∧ iteratedDeriv 7 F x₀ < 0)) :
    (fun Δx : ℝ ↦ betaIndicator m F x₀ Δx -
      betaExpr m (iteratedDeriv 3 F x₀) (iteratedDeriv 4 F x₀) (iteratedDeriv 5 F x₀)
        (iteratedDeriv 6 F x₀) (iteratedDeriv 7 F x₀) Δx) =O[𝓝[>] 0] fun Δx ↦ Δx ^ 8 := by
  have hbase := (divDiff_signed_sum_taylor8 m hx₀ hF).mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hsgn34 : (0 < iteratedDeriv 3 F x₀ ∧ 0 < iteratedDeriv 4 F x₀) ∨
      (iteratedDeriv 3 F x₀ < 0 ∧ iteratedDeriv 4 F x₀ < 0) :=
    hsgn.elim (fun h ↦ .inl ⟨h.1, h.2.1⟩) (fun h ↦ .inr ⟨h.1, h.2.1⟩)
  have hev := eventually_betaIndicator_eq_signed m hx₀ (hF.of_le (by norm_num)) hsgn34
  rcases hsgn with ⟨h3, h4, h5, h6, h7⟩ | ⟨h3, h4, h5, h6, h7⟩
  · refine hbase.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hev] with Δx hΔx
    rw [hΔx]; fin_cases m <;> dsimp [betaExpr] <;> simp only [h3, ↓reduceIte] <;>
      rw [abs_of_pos h3, abs_of_pos h4, abs_of_pos h5, abs_of_pos h6, abs_of_pos h7]
    ring
  · refine hbase.neg_left.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hev] with Δx hΔx
    rw [hΔx]; fin_cases m <;> dsimp [betaExpr] <;> simp only [h3.not_gt, ↓reduceIte] <;>
      rw [abs_of_neg h3, abs_of_neg h4, abs_of_neg h5, abs_of_neg h6, abs_of_neg h7]
    all_goals ring

/-- Repaired global smoothness indicator expansion: when $F \in C^9(\alpha, \beta)$ and
$F^{(3)}, F^{(4)}, F^{(5)}, F^{(7)}$ share the same strict sign,
$\zeta = |F^{(5)}| \Delta x^5 + \frac{5}{24}|F^{(7)}| \Delta x^7 + \mathcal{O}(\Delta x^9)$
as $\Delta x \to 0^+$. -/
theorem zetaIndicator_sub_asymp_isBigO_pow_nine {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 9 F (Set.Ioo α β))
    (hsgn : (0 < iteratedDeriv 3 F x₀ ∧ 0 < iteratedDeriv 4 F x₀ ∧
        0 < iteratedDeriv 5 F x₀ ∧ 0 < iteratedDeriv 7 F x₀) ∨
      (iteratedDeriv 3 F x₀ < 0 ∧ iteratedDeriv 4 F x₀ < 0 ∧
        iteratedDeriv 5 F x₀ < 0 ∧ iteratedDeriv 7 F x₀ < 0)) :
    (fun Δx : ℝ ↦ zetaIndicator F x₀ Δx -
      (|iteratedDeriv 5 F x₀| * Δx ^ 5 + (5 / 24 : ℝ) * |iteratedDeriv 7 F x₀| * Δx ^ 7))
      =O[𝓝[>] 0] fun Δx ↦ Δx ^ 9 := by
  have hdiff9 : (fun Δx : ℝ ↦
        ((divDiff3 2 F x₀ Δx + divDiff4 2 F x₀ Δx) - (divDiff3 0 F x₀ Δx + divDiff4 0 F x₀ Δx)) -
          (iteratedDeriv 5 F x₀ * Δx ^ 5 + (5 / 24 : ℝ) * iteratedDeriv 7 F x₀ * Δx ^ 7))
        =O[𝓝[>] 0] fun Δx ↦ Δx ^ 9 := by
    have h0 := (divDiff3_taylor_isBigO 0 (N := 9) le_rfl hx₀ hF).add
      (divDiff4_taylor_isBigO 0 (N := 9) le_rfl hx₀ hF)
    have h2 := (divDiff3_taylor_isBigO 2 (N := 9) le_rfl hx₀ hF).add
      (divDiff4_taylor_isBigO 2 (N := 9) le_rfl hx₀ hF)
    refine ((h2.sub h0).mono nhdsWithin_le_nhds).congr_left fun Δx ↦ ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      dm3TaylorCoeff_def, dm4TaylorCoeff_def]; ring
  have hF5 : ContDiffOn ℝ 5 F (Set.Ioo α β) := hF.of_le (by norm_num)
  have hsgn34 : (0 < iteratedDeriv 3 F x₀ ∧ 0 < iteratedDeriv 4 F x₀) ∨
      (iteratedDeriv 3 F x₀ < 0 ∧ iteratedDeriv 4 F x₀ < 0) :=
    hsgn.elim (fun h ↦ .inl ⟨h.1, h.2.1⟩) (fun h ↦ .inr ⟨h.1, h.2.1⟩)
  have hev0 := eventually_betaIndicator_eq_signed 0 hx₀ hF5 hsgn34
  have hev2 := eventually_betaIndicator_eq_signed 2 hx₀ hF5 hsgn34
  have hdiff6 : (fun Δx : ℝ ↦
        ((divDiff3 2 F x₀ Δx + divDiff4 2 F x₀ Δx) - (divDiff3 0 F x₀ Δx + divDiff4 0 F x₀ Δx)) -
          iteratedDeriv 5 F x₀ * Δx ^ 5) =O[𝓝[>] 0] fun Δx ↦ Δx ^ 6 :=
    ((hdiff9.trans ((isBigO_pow_le_of_nhds_zero (by omega : 6 ≤ 9)).mono nhdsWithin_le_nhds)).add
      (((isBigO_pow_le_of_nhds_zero (by omega : 6 ≤ 7)).mono nhdsWithin_le_nhds).const_mul_left
        ((5 / 24 : ℝ) * iteratedDeriv 7 F x₀))).congr_left fun _ ↦ by ring
  rcases hsgn with ⟨h3, _, h5, h7⟩ | ⟨h3, _, h5, h7⟩
  · refine hdiff9.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hev0, hev2, eventually_pos_of_sub_mul_pow_isBigO h5 hdiff6] with Δx h0 h2 hp
    rw [zetaIndicator_def, h0, h2]; simp only [h3, ↓reduceIte]
    rw [abs_sub_comm, abs_of_pos hp, abs_of_pos h5, abs_of_pos h7]
  · refine hdiff9.neg_left.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [hev0, hev2, eventually_neg_of_sub_mul_pow_isBigO h5 hdiff6] with Δx h0 h2 hn
    rw [zetaIndicator_def, h0, h2]; simp only [h3.not_gt, ↓reduceIte]
    rw [show -(divDiff3 0 F x₀ Δx + divDiff4 0 F x₀ Δx) -
          -(divDiff3 2 F x₀ Δx + divDiff4 2 F x₀ Δx) =
        (divDiff3 2 F x₀ Δx + divDiff4 2 F x₀ Δx) -
          (divDiff3 0 F x₀ Δx + divDiff4 0 F x₀ Δx) by ring,
      abs_of_neg hn, abs_of_neg h5, abs_of_neg h7]; ring

private theorem abs_sum_abs_sub_le (a b c d : ℝ) :
    abs (|a| + |b| - (|c| + |d|)) ≤ |a - c| + |b - d| := by
  have hadd := abs_add_le (|a| - |c|) (|b| - |d|)
  rw [show (|a| - |c|) + (|b| - |d|) = (|a| + |b|) - (|c| + |d|) by ring] at hadd
  exact hadd.trans (add_le_add (abs_abs_sub_abs_le a c) (abs_abs_sub_abs_le b d))

/-- Unconditional global smoothness indicator bound: $\zeta = \mathcal{O}(\Delta x^5)$ for every
$F \in C^5(\alpha, \beta)$ and $x_0 \in (\alpha, \beta)$ (including critical points). -/
theorem zetaIndicator_isBigO_pow_five {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ zetaIndicator F x₀ Δx) =O[𝓝 0] fun Δx ↦ Δx ^ 5 := by
  have hdiff_m : ∀ m : Fin 3, (fun Δx : ℝ ↦ betaIndicator m F x₀ Δx -
        (|Δx ^ 3 * iteratedDeriv 3 F x₀| + |Δx ^ 4 * iteratedDeriv 4 F x₀|)) =O[𝓝 0]
        fun Δx ↦ Δx ^ 5 := by
    intro m
    obtain ⟨C3, hC3⟩ := (divDiff3_tendsto_taylor m hx₀ hF).bound
    obtain ⟨C4, hC4⟩ := (divDiff4_tendsto_taylor m hx₀ hF).bound
    refine Asymptotics.IsBigO.of_bound (C3 + C4) ?_
    filter_upwards [hC3, hC4] with Δx h3 h4
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h3 h4 ⊢; rw [betaIndicator_def]
    linarith [abs_sum_abs_sub_le (divDiff3 m F x₀ Δx) (divDiff4 m F x₀ Δx)
      (Δx ^ 3 * iteratedDeriv 3 F x₀) (Δx ^ 4 * iteratedDeriv 4 F x₀), h3, h4]
  obtain ⟨C, hC⟩ := ((hdiff_m 0).sub (hdiff_m 2)).bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with Δx hΔx
  rw [zetaIndicator_def, Real.norm_eq_abs, abs_abs]; simpa [Real.norm_eq_abs] using hΔx

end Erratum4AndSmoothness

/-! ### 3. Theorem 2 (`O(Δx^3)` Weight Convergence), Critical-Point Witness, and Remark 4.1 -/

section WeightConvergenceAndIdealWeights

/-- **Theorem 2 (Unconditional WENO-E weight convergence)**: for any $F \in C^5(\alpha, \beta)$,
$x_0 \in (\alpha, \beta)$, and simplex weights $d(\Delta x)$,
$\omega_m - d_m = \mathcal{O}(\Delta x^3)$ as $\Delta x \to 0$ ($\Delta x \neq 0$). -/
theorem wenoEWeight_sub_linear_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β))
    {d : ℝ → Fin 3 → ℝ}
    (hd : ∀ᶠ Δx in 𝓝[≠] 0, (∀ m, 0 ≤ d Δx m) ∧ ∑ m : Fin 3, d Δx m = 1) (m : Fin 3) :
    (fun Δx : ℝ ↦ wenoEWeight (d Δx) F x₀ Δx m - d Δx m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 := by
  have hzeta : (fun Δx : ℝ ↦ zetaIndicator F x₀ Δx / Δx ^ 2) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 := by
    obtain ⟨C, hC⟩ :=
      ((zetaIndicator_isBigO_pow_five hx₀ hF).mono (nhdsWithin_le_nhds (s := {0}ᶜ))).bound
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with Δx hΔx hne
    have hsq : 0 < Δx ^ 2 := sq_pos_of_ne_zero hne
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hΔx ⊢
    rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq, mul_assoc]
    simpa only [show |Δx ^ 3| * Δx ^ 2 = |Δx ^ 5| by
      rw [← abs_of_pos hsq, ← abs_mul, ← pow_add]] using hΔx
  obtain ⟨C, hC⟩ := hzeta.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, hd, self_mem_nhdsWithin] with Δx hΔx ⟨hd0, hdsum⟩ hne
  have hdm_le : d Δx m ≤ 1 :=
    (Finset.single_le_sum (fun k _ ↦ hd0 k) (Finset.mem_univ m)).trans_eq hdsum
  have hq : 0 ≤ zetaIndicator F x₀ Δx / Δx ^ 2 :=
    div_nonneg (zetaIndicator_nonneg F x₀ Δx) (sq_nonneg Δx)
  have h1 : |wenoEWeight (d Δx) F x₀ Δx m - d Δx m| ≤ |zetaIndicator F x₀ Δx / Δx ^ 2| := by
    rw [abs_of_nonneg hq]
    exact (abs_wenoEWeight_sub_linear_le hd0 hdsum F x₀ hne m).trans
      ((mul_le_mul_of_nonneg_right hdm_le hq).trans_eq (one_mul _))
  simpa only [Real.norm_eq_abs] using h1.trans (by simpa only [Real.norm_eq_abs] using hΔx)

/-- Specialization of `wenoEWeight_sub_linear_isBigO` to constant simplex weights `d`. -/
theorem wenoEWeight_sub_constLinear_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β))
    {d : Fin 3 → ℝ} (hd0 : ∀ m, 0 ≤ d m) (hdsum : ∑ m : Fin 3, d m = 1) (m : Fin 3) :
    (fun Δx : ℝ ↦ wenoEWeight d F x₀ Δx m - d m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 :=
  wenoEWeight_sub_linear_isBigO hx₀ hF (Eventually.of_forall fun _ ↦ ⟨hd0, hdsum⟩) m

/-- Critical-point witness: $x \mapsto x^6$ has derivatives of order $1 \le k \le 5$ zero at $0$. -/
theorem criticalPoint_pow6_iteratedDeriv :
    ∀ k ∈ Finset.Icc 1 5, iteratedDeriv k (fun x : ℝ ↦ x ^ 6) 0 = 0 := by
  intro k hk; rw [Finset.mem_Icc] at hk; rw [iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · omega
  · exact Nat.cast_zero

/-- Non-vacuity of Theorem 2 at a fifth-order critical point ($F(x) = x^6$, $x_0 = 0$). -/
theorem wenoEWeight_pow6_sub_linear_isBigO {d : Fin 3 → ℝ}
    (hd0 : ∀ m, 0 ≤ d m) (hdsum : ∑ m : Fin 3, d m = 1) (m : Fin 3) :
    (fun Δx : ℝ ↦ wenoEWeight d (fun x : ℝ ↦ x ^ 6) 0 Δx m - d m) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 3 :=
  wenoEWeight_sub_constLinear_isBigO (α := -1) (β := 1) (by norm_num)
    ((contDiff_id.pow 6).contDiffOn) hd0 hdsum m

/-- Classical WENO-Z ideal weights $d_0 = 4/15$, $d_1 = 1/2$, $d_2 = 7/30$ (Remark 4.1). -/
noncomputable def wenoZIdealWeights : Fin 3 → ℝ := ![4 / 15, 1 / 2, 7 / 30]

theorem wenoZIdealWeights_def : wenoZIdealWeights = ![4 / 15, 1 / 2, 7 / 30] := by rfl
@[simp, grind =] theorem wenoZIdealWeights_zero : wenoZIdealWeights 0 = 4 / 15 := by rfl
@[simp, grind =] theorem wenoZIdealWeights_one : wenoZIdealWeights 1 = 1 / 2 := by rfl
@[simp, grind =] theorem wenoZIdealWeights_two : wenoZIdealWeights 2 = 7 / 30 := by rfl

/-- Each ideal weight `wenoZIdealWeights m` is strictly positive. -/
theorem wenoZIdealWeights_pos (m : Fin 3) : 0 < wenoZIdealWeights m := by
  fin_cases m <;> simp

/-- Each ideal weight `wenoZIdealWeights m` is nonnegative. -/
theorem wenoZIdealWeights_nonneg (m : Fin 3) :
    0 ≤ wenoZIdealWeights m := (wenoZIdealWeights_pos m).le

/-- The ideal weights `wenoZIdealWeights` sum to `1`. -/
theorem sum_wenoZIdealWeights_eq_one :
    ∑ m : Fin 3, wenoZIdealWeights m = 1 := by rw [Fin.sum_univ_three]; simp; norm_num

/-- Specialization of Theorem 2 to the Remark 4.1 ideal weights `wenoZIdealWeights`. -/
theorem wenoEWeight_ideal_sub_linear_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) (m : Fin 3) :
    (fun Δx : ℝ ↦ wenoEWeight wenoZIdealWeights F x₀ Δx m - wenoZIdealWeights m) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 3 :=
  wenoEWeight_sub_constLinear_isBigO hx₀ hF wenoZIdealWeights_nonneg
    sum_wenoZIdealWeights_eq_one m

end WeightConvergenceAndIdealWeights

end Papers.arxiv_2309_09926
