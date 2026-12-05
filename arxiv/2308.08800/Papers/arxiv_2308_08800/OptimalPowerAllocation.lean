module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sapna Thapar, Deepak Mishra, and Ravikant Saini, "Secure Transmission in NOMA-enabled Industrial
IoT with Resource-Constrained Untrusted Devices", arXiv:2308.08800 (v1),
https://arxiv.org/abs/2308.08800v1. Original paper copyright (c) 2023 Sapna Thapar, Deepak Mishra,
and Ravikant Saini, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2308_08800.SystemModel
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Optimal Power Allocation for Secrecy Fairness Maximization (`arXiv:2308.08800v1`)

Formalization of Section IV-C (*Optimal Power Allocation*, Lemma 2) and Section V (*Numerical
Results*) of Thapar, Mishra, and Saini (`arXiv:2308.08800v1`,
`R1.tex`).

## Main declarations

* **Smooth rate calculus for $\mathbf{D}_2$**: `one_add_sinr_d2_00`, `one_add_sinr_d2_01`,
  `one_add_sinr_d2_11`, `one_add_sinr_d2_10`, `hasDerivAt_secrecyRate_d2_0`,
  `differentiableAt_secrecyRate_d2_0`, `hasDerivAt_secrecyRate_d2_1`,
  `differentiableAt_secrecyRate_d2_1`.
* **Case 2 & Case 3 roots**: `case2QuadA`–`case2QuadC`, `alphaStar1`, `alphaStar2`,
  `alphaStar2Zero`, `alphaStar1_neg`, `deriv_d2_u2_eq_zero_iff`, `alphaStar2_eq_of_deriv_eq_zero`,
  `alphaStar2Zero_eq_of_deriv_eq_zero`, `case3QuadA`–`case3QuadC`, `alphaStar3`, `alphaStar4`,
  `alphaStar3Zero`, `deriv_d2_u1_eq_zero_iff`, `mem_alphaStar34_of_deriv_eq_zero`,
  `alphaStar3Zero_eq_of_deriv_eq_zero`.
* **Case 4 cubic**: `case4A1`–`case4I1`, `case4M1`–`case4M4`, `case4CubicPoly`,
  `case4CubicPoly_degree_le`, `case4M4_pos`, `case4CubicPoly_ne_zero`, `case4Candidates`,
  `case4Candidates_card_le_three`, `d2_u1_eq_d2_u2_iff_eval_case4CubicPoly`.
* **KKT & global optimality**: `p1cProgram`, `exists_isKKTPoint_of_isMaxOn_d2`,
  `kktPoint_mem_allPowerCandidates`, `allPowerCandidates`, `feasiblePowerCandidates`,
  `allPowerCandidates_card_le_six`, `feasiblePowerCandidates_nonempty`, `optimalPowerAlloc`,
  `optimalPowerAlloc_mem_feasiblePowerCandidates`, `optimalPowerAlloc_isMaxOn`,
  `optimalPowerAlloc_joint_global_optimal`, `optimalPowerAlloc_joint_global_optimal_complex`.
* **Section V witnesses & erratum**: `erratum_lemma2_perfect_sic_counterexample`,
  `section5_fig1_witness`, `section5_fig2_witness`, `section5_conventional_d1_zero_minSecrecyRate`.

## Source correspondence

* Section `\label{section_optimal_secure_decoding_order}`,
  Lemma `\label{optimal_secure_decoding_order}` (lines 268–277): optimality of $\mathbf{D}_2$.
* Section `\label{section_optimal_power_allocation}` (lines 279–374), problem
  `\label{problem_re_formulation}` ($\mathcal{P}_{1c}$), Lemma `\label{Lemma_1}`, and Equation
  `\label{optimal_a_asy_sop}`: Lagrangian `\label{lagragian_function1}`, KKT conditions
  `\label{subgradient_1}`–`\label{complementary_slackness_2}`, Case 2 roots `\label{case2_roots}`
  (Equation `(17)`), Case 3 roots `\label{case3_roots}` (Equation `(19)`), Case 4 cubic
  `\label{Rs1_equal_Rs2}` (line 371), and global optimum `optimalPowerAlloc`.
* Section `\label{section5}` (lines 376–429), Figures `\label{optimal_decoding_order}`,
  `\label{performance_comparison_2}`:
  `section5_fig1_witness`, `section5_fig2_witness`, `section5_conventional_d1_zero_minSecrecyRate`.

## Formalization Notes

* **Perfect-SIC degenerate boundary in Equations `(17)` and `(19)`**: When $\beta_{12} = 0$ (or
  $\beta_{21} = 0$), `case2QuadA` (or `case3QuadA`) and denominators
  $\beta_{12}(\beta_{12}-1)|h_1|^2|h_2|^2\rho_t$ (or
  $\beta_{21}(\beta_{21}-1)|h_1|^2|h_2|^2\rho_t$) vanish, reducing stationarity to a linear
  equation with root `alphaStar2Zero` / `alphaStar3Zero`
  $= \frac{1}{2} + \frac{|h_1|^2 - |h_2|^2}{2|h_1|^2|h_2|^2\rho_t}$. At $|h_1|^2 = 2$,
  $|h_2|^2 = 1$, $\rho_t = 10$, $\beta = 0$, $\widehat{\alpha} = 21/40$ is the unique global
  maximizer and is not a root of `case4CubicPoly` (`erratum_lemma2_perfect_sic_counterexample`).
-/

@[expose] public section

namespace InformationTheory.NOMA

open Filter
open scoped Topology

/-! ### Case 2, Case 3, and Case 4 Algebraic Coefficients and Candidate Roots -/

/-- Case 2 quadratic leading coefficient $A = \beta_{12}(\beta_{12} - 1)|h_1|^2|h_2|^4\rho_t^2$. -/
def case2QuadA (g : Fin 2 → ℝ) (ρt β12 : ℝ) : ℝ := β12 * (β12 - 1) * g 0 * g 1 ^ 2 * ρt ^ 2

/-- Case 2 quadratic linear coefficient $B = (2\beta_{12} - 2)|h_1|^2 |h_2|^2 \rho_t$. -/
def case2QuadB (g : Fin 2 → ℝ) (ρt β12 : ℝ) : ℝ := (2 * β12 - 2) * g 0 * g 1 * ρt

/-- Case 2 quadratic constant coefficient
$C = (|h_1|^2 |h_2|^2 - \beta_{12} |h_2|^4)\rho_t - |h_2|^2 + |h_1|^2$. -/
def case2QuadC (g : Fin 2 → ℝ) (ρt β12 : ℝ) : ℝ := (g 0 * g 1 - β12 * g 1 ^ 2) * ρt - g 1 + g 0

/-- First closed-form root $\alpha^*_1$ in Equation `(17)` for Case 2. -/
noncomputable def alphaStar1 (g : Fin 2 → ℝ) (ρt β12 : ℝ) : ℝ :=
  ((1 - β12) * g 0 + Real.sqrt ((1 - β12) * g 0 * (g 0 - β12 * g 1) * (β12 * g 1 * ρt + 1))) /
    (β12 * (β12 - 1) * g 0 * g 1 * ρt)

/-- Second closed-form root $\alpha^*_2$ in Equation `(17)` for Case 2. -/
noncomputable def alphaStar2 (g : Fin 2 → ℝ) (ρt β12 : ℝ) : ℝ :=
  ((1 - β12) * g 0 - Real.sqrt ((1 - β12) * g 0 * (g 0 - β12 * g 1) * (β12 * g 1 * ρt + 1))) /
    (β12 * (β12 - 1) * g 0 * g 1 * ρt)

/-- Degenerate Case 2 stationary root
$\frac{1}{2} + \frac{|h_1|^2 - |h_2|^2}{2|h_1|^2|h_2|^2\rho_t}$ when $\beta_{12} = 0$. -/
noncomputable def alphaStar2Zero (g : Fin 2 → ℝ) (ρt : ℝ) : ℝ :=
  1 / 2 + (g 0 - g 1) / (2 * g 0 * g 1 * ρt)

/-- Case 3 quadratic leading coefficient $A = \beta_{21}(\beta_{21} - 1)|h_1|^4|h_2|^2\rho_t^2$. -/
def case3QuadA (g : Fin 2 → ℝ) (ρt β21 : ℝ) : ℝ := β21 * (β21 - 1) * g 0 ^ 2 * g 1 * ρt ^ 2

/-- Case 3 quadratic linear coefficient
$B = 2(1 - \beta_{21})|h_1|^2 |h_2|^2 \rho_t (\beta_{21}|h_1|^2\rho_t + 1)$. -/
def case3QuadB (g : Fin 2 → ℝ) (ρt β21 : ℝ) : ℝ :=
  2 * (1 - β21) * g 0 * g 1 * ρt * (β21 * g 0 * ρt + 1)

/-- Case 3 quadratic constant coefficient
$C = -(\beta_{21}|h_1|^2\rho_t + 1)((1 - \beta_{21})|h_1|^2|h_2|^2\rho_t + |h_1|^2 - |h_2|^2)$. -/
def case3QuadC (g : Fin 2 → ℝ) (ρt β21 : ℝ) : ℝ :=
  -((β21 * g 0 * ρt + 1) * ((1 - β21) * g 0 * g 1 * ρt + g 0 - g 1))

/-- First closed-form root $\alpha^*_3$ in Equation `(19)` for Case 3. -/
noncomputable def alphaStar3 (g : Fin 2 → ℝ) (ρt β21 : ℝ) : ℝ :=
  ((β21 - 1) * g 1 * (β21 * g 0 * ρt + 1) +
      Real.sqrt ((1 - β21) * g 1 * (β21 * g 0 * ρt + 1) * (g 1 - β21 * g 0))) /
    (β21 * (β21 - 1) * g 0 * g 1 * ρt)

/-- Second closed-form root $\alpha^*_4$ in Equation `(19)` for Case 3. -/
noncomputable def alphaStar4 (g : Fin 2 → ℝ) (ρt β21 : ℝ) : ℝ :=
  ((β21 - 1) * g 1 * (β21 * g 0 * ρt + 1) -
      Real.sqrt ((1 - β21) * g 1 * (β21 * g 0 * ρt + 1) * (g 1 - β21 * g 0))) /
    (β21 * (β21 - 1) * g 0 * g 1 * ρt)

/-- Degenerate Case 3 stationary root
$\frac{1}{2} + \frac{|h_1|^2 - |h_2|^2}{2|h_1|^2|h_2|^2\rho_t}$ when $\beta_{21} = 0$. -/
noncomputable def alphaStar3Zero (g : Fin 2 → ℝ) (ρt : ℝ) : ℝ :=
  1 / 2 + (g 0 - g 1) / (2 * g 0 * g 1 * ρt)

/-- Case 4 auxiliary parameter $A_1 = \beta_{21}|h_1|^2\rho_t + 1$. -/
def case4A1 (g : Fin 2 → ℝ) (ρt β21 : ℝ) : ℝ := β21 * g 0 * ρt + 1
/-- Case 4 auxiliary parameter $B_1 = (|h_1|^2 - \beta_{21}|h_1|^2)\rho_t$. -/
def case4B1 (g : Fin 2 → ℝ) (ρt β21 : ℝ) : ℝ := (g 0 - β21 * g 0) * ρt
/-- Case 4 auxiliary parameter $C_1 = -\beta_{21}|h_1|^2\rho_t$. -/
def case4C1 (g : Fin 2 → ℝ) (ρt β21 : ℝ) : ℝ := -(β21 * g 0 * ρt)
/-- Case 4 auxiliary parameter $D_1 = |h_2|^2\rho_t + 1$. -/
def case4D1 (g : Fin 2 → ℝ) (ρt : ℝ) : ℝ := g 1 * ρt + 1
/-- Case 4 auxiliary parameter $E_1 = -|h_2|^2\rho_t$. -/
def case4E1 (g : Fin 2 → ℝ) (ρt : ℝ) : ℝ := -(g 1 * ρt)
/-- Case 4 auxiliary parameter $F_1 = (\beta_{12} - 1)|h_2|^2\rho_t$. -/
def case4F1 (g : Fin 2 → ℝ) (ρt β12 : ℝ) : ℝ := (β12 - 1) * g 1 * ρt
/-- Case 4 auxiliary parameter $G_1 = \beta_{12}|h_2|^2\rho_t$. -/
def case4G1 (g : Fin 2 → ℝ) (ρt β12 : ℝ) : ℝ := β12 * g 1 * ρt
/-- Case 4 auxiliary parameter $H_1 = |h_1|^2\rho_t$. -/
def case4H1 (g : Fin 2 → ℝ) (ρt : ℝ) : ℝ := g 0 * ρt
/-- Case 4 auxiliary parameter $I_1 = |h_1|^2\rho_t + 1$. -/
def case4I1 (g : Fin 2 → ℝ) (ρt : ℝ) : ℝ := g 0 * ρt + 1

/-- Case 4 cubic $\alpha^3$ coefficient $M_1 = B_1 E_1 G_1 I_1 - F_1 H_1 C_1 D_1$. -/
def case4M1 (g : Fin 2 → ℝ) (ρt β21 β12 : ℝ) : ℝ :=
  case4B1 g ρt β21 * case4E1 g ρt * case4G1 g ρt β12 * case4I1 g ρt -
    case4F1 g ρt β12 * case4H1 g ρt * case4C1 g ρt β21 * case4D1 g ρt
/-- Case 4 cubic $\alpha^2$ coefficient $M_2$. -/
def case4M2 (g : Fin 2 → ℝ) (ρt β21 β12 : ℝ) : ℝ :=
  case4B1 g ρt β21 * case4E1 g ρt * case4I1 g ρt +
    (case4A1 g ρt β21 * case4E1 g ρt + case4B1 g ρt β21 * case4D1 g ρt) *
      case4G1 g ρt β12 * case4I1 g ρt -
    case4F1 g ρt β12 * case4H1 g ρt * case4A1 g ρt β21 * case4D1 g ρt -
    (case4D1 g ρt * case4H1 g ρt + case4F1 g ρt β12) * case4C1 g ρt β21 * case4D1 g ρt
/-- Case 4 cubic $\alpha^1$ coefficient $M_3$. -/
def case4M3 (g : Fin 2 → ℝ) (ρt β21 β12 : ℝ) : ℝ :=
  (case4A1 g ρt β21 * case4E1 g ρt + case4B1 g ρt β21 * case4D1 g ρt) * case4I1 g ρt +
    case4A1 g ρt β21 * case4D1 g ρt * case4G1 g ρt β12 * case4I1 g ρt -
    (case4D1 g ρt * case4H1 g ρt + case4F1 g ρt β12) * case4A1 g ρt β21 * case4D1 g ρt -
    case4C1 g ρt β21 * case4D1 g ρt ^ 2
/-- Case 4 cubic constant coefficient $M_4 = A_1 D_1 I_1 - A_1 D_1^2$. -/
def case4M4 (g : Fin 2 → ℝ) (ρt β21 : ℝ) : ℝ :=
  case4A1 g ρt β21 * case4D1 g ρt * case4I1 g ρt - case4A1 g ρt β21 * case4D1 g ρt ^ 2
/-- Case 4 cubic polynomial $M_1 \alpha^3 + M_2 \alpha^2 + M_3 \alpha + M_4$. -/
noncomputable def case4CubicPoly (g : Fin 2 → ℝ) (ρt β21 β12 : ℝ) : Polynomial ℝ :=
  Polynomial.C (case4M1 g ρt β21 β12) * Polynomial.X ^ 3 +
    Polynomial.C (case4M2 g ρt β21 β12) * Polynomial.X ^ 2 +
    Polynomial.C (case4M3 g ρt β21 β12) * Polynomial.X + Polynomial.C (case4M4 g ρt β21)
/-- Finite set of real roots $\{\alpha^*_5, \alpha^*_6, \alpha^*_7\}$ of `case4CubicPoly`. -/
noncomputable def case4Candidates (g : Fin 2 → ℝ) (ρt β21 β12 : ℝ) : Finset ℝ :=
  (case4CubicPoly g ρt β21 β12).roots.toFinset

@[simp] theorem case4CubicPoly_eval (g : Fin 2 → ℝ) (ρt β21 β12 α : ℝ) :
    (case4CubicPoly g ρt β21 β12).eval α =
      case4M1 g ρt β21 β12 * α ^ 3 + case4M2 g ρt β21 β12 * α ^ 2 +
        case4M3 g ρt β21 β12 * α + case4M4 g ρt β21 := by simp [case4CubicPoly]

/-- `case4CubicPoly` has degree at most `3`. -/
theorem case4CubicPoly_degree_le (g : Fin 2 → ℝ) (ρt β21 β12 : ℝ) :
    (case4CubicPoly g ρt β21 β12).degree ≤ 3 := by unfold case4CubicPoly; compute_degree!

/-- Under `0 < g 1 < g 0`, `0 < ρt`, and `0 ≤ β21`, `case4M4` is strictly positive. -/
theorem case4M4_pos {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt β21 : ℝ} (hρ : 0 < ρt) (hβ21 : 0 ≤ β21) : 0 < case4M4 g ρt β21 := by
  have hg0 := lt_trans hg1 hg01
  rw [show case4M4 g ρt β21 = (β21 * g 0 * ρt + 1) * (g 1 * ρt + 1) * (g 0 - g 1) * ρt by
    simp only [case4M4, case4A1, case4D1, case4I1]; ring]
  exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) (sub_pos.mpr hg01)) hρ

/-- Under `0 < g 1 < g 0`, `0 < ρt`, and `0 ≤ β21`, `case4CubicPoly` is nonzero. -/
theorem case4CubicPoly_ne_zero {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt β21 : ℝ} (hρ : 0 < ρt) (hβ21 : 0 ≤ β21) (β12 : ℝ) :
    case4CubicPoly g ρt β21 β12 ≠ 0 := fun hzero ↦ by
  have hev : (case4CubicPoly g ρt β21 β12).eval 0 = 0 := by rw [hzero, Polynomial.eval_zero]
  simp only [case4CubicPoly_eval, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_add] at hev
  exact (case4M4_pos hg1 hg01 hρ hβ21).ne' hev

/-- `case4Candidates` contains at most `3` real roots. -/
theorem case4Candidates_card_le_three {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt β21 : ℝ} (hρ : 0 < ρt) (hβ21 : 0 ≤ β21) (β12 : ℝ) :
    (case4Candidates g ρt β21 β12).card ≤ 3 :=
  have _ := case4CubicPoly_ne_zero hg1 hg01 hρ hβ21 β12
  le_trans (Multiset.toFinset_card_le _)
    (le_trans (Polynomial.card_roots' (case4CubicPoly g ρt β21 β12))
      (Polynomial.natDegree_le_of_degree_le (case4CubicPoly_degree_le g ρt β21 β12)))

/-! ### Smooth Rate Calculus for $\mathbf{D}_2$ -/

private lemma d2_linear_pos {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ} (hβ0 : ∀ i j, 0 ≤ β i j)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 < (β 1 0 * g 0 * ρt + 1) + (g 0 - β 1 0 * g 0) * ρt * α ∧
    0 < (1 - α) * β 1 0 * g 0 * ρt + 1 ∧ 0 < (1 - α) * g 1 * ρt + 1 ∧
    0 < (g 1 * ρt + 1) + (β 0 1 - 1) * g 1 * ρt * α ∧
    0 < α * β 0 1 * g 1 * ρt + 1 ∧ 0 < α * g 0 * ρt + 1 := by
  have hg0 := lt_trans hg1 hg01; have h1α := sub_nonneg.mpr hα1
  have h10 := hβ0 1 0; have h01 := hβ0 0 1
  exact ⟨by rw [show (β 1 0 * g 0 * ρt + 1) + (g 0 - β 1 0 * g 0) * ρt * α =
      α * g 0 * ρt + (1 - α) * β 1 0 * g 0 * ρt + 1 by ring]; positivity,
    by positivity, by positivity,
    by rw [show (g 1 * ρt + 1) + (β 0 1 - 1) * g 1 * ρt * α =
      (1 - α) * g 1 * ρt + α * β 0 1 * g 1 * ρt + 1 by ring]; positivity,
    by positivity, by positivity⟩

private lemma one_add_div_eq {a c : ℝ} (hc : c ≠ 0) : 1 + a / c = (c + a) / c := by
  rw [one_add_div hc, add_comm]

/-- Rational expression for $1 + \Gamma^{[2]}_{11}(\alpha)$ on $\alpha \in (0, 1)$. -/
theorem one_add_sinr_d2_00 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα : α ∈ Set.Ioo 0 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ0 : ∀ i j, 0 ≤ β i j) (_hβ1 : ∀ i j, β i j ≤ 1) :
    1 + sinr g ρt α β decodingOrderTwo 0 0 =
      ((β 1 0 * g 0 * ρt + 1) + (g 0 - β 1 0 * g 0) * ρt * α) /
        ((1 - α) * β 1 0 * g 0 * ρt + 1) := by
  have hden := (d2_linear_pos hg1 hg01 hρ hβ0 hα.1.le hα.2.le).2.1
  rw [sinr_eq g hρ.ne']; simp only [sigPowerCoeff_zero, interfPowerCoeff_d2_00]
  rw [one_add_div_eq hden.ne']; congr 1; ring

/-- Rational expression for $1 + \Gamma^{[2]}_{12}(\alpha)$ on $\alpha \in (0, 1)$. -/
theorem one_add_sinr_d2_01 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα : α ∈ Set.Ioo 0 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ0 : ∀ i j, 0 ≤ β i j) (_hβ1 : ∀ i j, β i j ≤ 1) :
    1 + sinr g ρt α β decodingOrderTwo 0 1 =
      (g 1 * ρt + 1) / ((1 - α) * g 1 * ρt + 1) := by
  have hden := (d2_linear_pos hg1 hg01 hρ hβ0 hα.1.le hα.2.le).2.2.1
  rw [sinr_eq g hρ.ne']; simp only [sigPowerCoeff_zero, interfPowerCoeff_d2_01]
  rw [one_add_div_eq hden.ne']; congr 1; ring

/-- Rational expression for $1 + \Gamma^{[2]}_{22}(\alpha)$ on $\alpha \in (0, 1)$. -/
theorem one_add_sinr_d2_11 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα : α ∈ Set.Ioo 0 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ0 : ∀ i j, 0 ≤ β i j) (_hβ1 : ∀ i j, β i j ≤ 1) :
    1 + sinr g ρt α β decodingOrderTwo 1 1 =
      ((g 1 * ρt + 1) + (β 0 1 - 1) * g 1 * ρt * α) /
        (α * β 0 1 * g 1 * ρt + 1) := by
  have hden := (d2_linear_pos hg1 hg01 hρ hβ0 hα.1.le hα.2.le).2.2.2.2.1
  rw [sinr_eq g hρ.ne']; simp only [sigPowerCoeff_one, interfPowerCoeff_d2_11]
  rw [one_add_div_eq hden.ne']; congr 1; ring

/-- Rational expression for $1 + \Gamma^{[2]}_{21}(\alpha)$ on $\alpha \in (0, 1)$. -/
theorem one_add_sinr_d2_10 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα : α ∈ Set.Ioo 0 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ0 : ∀ i j, 0 ≤ β i j) (_hβ1 : ∀ i j, β i j ≤ 1) :
    1 + sinr g ρt α β decodingOrderTwo 1 0 =
      (g 0 * ρt + 1) / (α * g 0 * ρt + 1) := by
  have hden := (d2_linear_pos hg1 hg01 hρ hβ0 hα.1.le hα.2.le).2.2.2.2.2
  rw [sinr_eq g hρ.ne']; simp only [sigPowerCoeff_one, interfPowerCoeff_d2_10]
  rw [one_add_div_eq hden.ne']; congr 1; ring

private lemma alphaMin_pos {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt β01 : ℝ} (hρ : 0 < ρt) (hβ01 : β01 < 1) :
    0 < (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β01)) := by
  have hg0 := lt_trans hg1 hg01; have h1β := sub_pos.mpr hβ01
  exact div_pos (sub_pos.mpr hg01) (by positivity)

private lemma sinr_d2_01_lt_00 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    sinr g ρt α β decodingOrderTwo 0 1 < sinr g ρt α β decodingOrderTwo 0 0 := by
  have hg0 := lt_trans hg1 hg01; have hden := d2_linear_pos hg1 hg01 hρ hβ0 hα0.le hα1
  rw [sinr_eq g hρ.ne', sinr_eq g hρ.ne']
  simp only [sigPowerCoeff_zero, interfPowerCoeff_d2_01, interfPowerCoeff_d2_00]
  rw [div_lt_div_iff₀ hden.2.2.1 hden.2.1]
  have h1α := sub_nonneg.mpr hα1; have h1β := sub_nonneg.mpr (hβ1 1 0)
  linarith [mul_pos (mul_pos hα0 hρ) (sub_pos.mpr hg01),
    (by positivity : 0 ≤ α * ρt * ((1 - α) * (1 - β 1 0) * g 0 * g 1 * ρt)),
    show α * g 0 * ρt * ((1 - α) * g 1 * ρt + 1) -
      α * g 1 * ρt * ((1 - α) * β 1 0 * g 0 * ρt + 1) =
      α * ρt * (g 0 - g 1) + α * ρt * ((1 - α) * (1 - β 1 0) * g 0 * g 1 * ρt) by ring]

private lemma sinr_d2_10_lt_11 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ01 : β 0 1 < 1)
    {α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1) :
    sinr g ρt α β decodingOrderTwo 1 0 < sinr g ρt α β decodingOrderTwo 1 1 := by
  have hg0 := lt_trans hg1 hg01; have hα0 := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hα.1
  have hden := d2_linear_pos hg1 hg01 hρ hβ0 hα0.le hα.2.le
  rw [sinr_eq g hρ.ne', sinr_eq g hρ.ne']
  simp only [sigPowerCoeff_one, interfPowerCoeff_d2_10, interfPowerCoeff_d2_11]
  rw [div_lt_div_iff₀ hden.2.2.2.2.2 hden.2.2.2.2.1]
  have h1β := sub_pos.mpr hβ01
  have hmul := (div_lt_iff₀ (by positivity : 0 < g 0 * g 1 * ρt * (1 - β 0 1))).1 hα.1
  linarith [mul_pos (mul_pos (sub_pos.mpr hα.2) hρ) (sub_pos.mpr hmul),
    show (1 - α) * g 1 * ρt * (α * g 0 * ρt + 1) -
      (1 - α) * g 0 * ρt * (α * β 0 1 * g 1 * ρt + 1) =
      (1 - α) * ρt * (α * (g 0 * g 1 * ρt * (1 - β 0 1)) - (g 0 - g 1)) by ring]

private lemma hasDerivAt_log_linear_div (a b c d x : ℝ)
    (hab : a + b * x ≠ 0) (hcd : c + d * x ≠ 0) :
    HasDerivAt (fun t ↦ Real.log ((a + b * t) / (c + d * t)))
      ((b * c - a * d) / ((a + b * x) * (c + d * x))) x := by
  have hnum : HasDerivAt (fun t ↦ a + b * t) (0 + b * 1) x :=
    (hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)
  have hden : HasDerivAt (fun t ↦ c + d * t) (0 + d * 1) x :=
    (hasDerivAt_const x c).add ((hasDerivAt_id x).const_mul d)
  rw [zero_add, mul_one] at hnum hden
  have hlog := (hnum.div hden hcd).log (div_ne_zero hab hcd)
  dsimp only [Pi.div_apply] at hlog
  rwa [show ((b * (c + d * x) - (a + b * x) * d) / (c + d * x) ^ 2) /
      ((a + b * x) / (c + d * x)) =
      (b * c - a * d) / ((a + b * x) * (c + d * x)) by field_simp; ring] at hlog

private lemma hasDerivAt_log_linear_div_sub (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ x : ℝ)
    (h1 : a₁ + b₁ * x ≠ 0) (h2 : c₁ + d₁ * x ≠ 0)
    (h3 : a₂ + b₂ * x ≠ 0) (h4 : c₂ + d₂ * x ≠ 0) :
    HasDerivAt
      (fun t ↦ (Real.log ((a₁ + b₁ * t) / (c₁ + d₁ * t)) -
        Real.log ((a₂ + b₂ * t) / (c₂ + d₂ * t))) / Real.log 2)
      (((b₁ * c₁ - a₁ * d₁) / ((a₁ + b₁ * x) * (c₁ + d₁ * x)) -
        (b₂ * c₂ - a₂ * d₂) / ((a₂ + b₂ * x) * (c₂ + d₂ * x))) / Real.log 2) x :=
  ((hasDerivAt_log_linear_div a₁ b₁ c₁ d₁ x h1 h2).sub
    (hasDerivAt_log_linear_div a₂ b₂ c₂ d₂ x h3 h4)).div_const (Real.log 2)

/-- Exact derivative of $R^{[2]}_{s1}(\alpha)$ on $\alpha \in (0, 1)$. -/
theorem hasDerivAt_secrecyRate_d2_0 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    HasDerivAt (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0)
      (-(ρt * (case3QuadA g ρt (β 1 0) * α ^ 2 + case3QuadB g ρt (β 1 0) * α +
          case3QuadC g ρt (β 1 0))) /
        (Real.log 2 * ((β 1 0 * g 0 * ρt + 1) + (g 0 - β 1 0 * g 0) * ρt * α) *
          ((1 - α) * β 1 0 * g 0 * ρt + 1) * ((1 - α) * g 1 * ρt + 1))) α := by
  have hg0 := lt_trans hg1 hg01; have hden := d2_linear_pos hg1 hg01 hρ hβ0 hα.1.le hα.2.le
  have h2 : (β 1 0 * g 0 * ρt + 1) + (-(β 1 0 * g 0 * ρt)) * α ≠ 0 := by
    rw [show (β 1 0 * g 0 * ρt + 1) + (-(β 1 0 * g 0 * ρt)) * α =
      (1 - α) * β 1 0 * g 0 * ρt + 1 by ring]; exact hden.2.1.ne'
  have h4 : (g 1 * ρt + 1) + (-(g 1 * ρt)) * α ≠ 0 := by
    rw [show (g 1 * ρt + 1) + (-(g 1 * ρt)) * α = (1 - α) * g 1 * ρt + 1 by ring]
    exact hden.2.2.1.ne'
  have hsm := hasDerivAt_log_linear_div_sub
    (β 1 0 * g 0 * ρt + 1) ((g 0 - β 1 0 * g 0) * ρt)
    (β 1 0 * g 0 * ρt + 1) (-(β 1 0 * g 0 * ρt))
    (g 1 * ρt + 1) 0 (g 1 * ρt + 1) (-(g 1 * ρt)) α hden.1.ne' h2
      (by simp only [Fin.isValue, zero_mul, add_zero, ne_eq]; positivity) h4
  have hevt : (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0) =ᶠ[𝓝 α]
      (fun t ↦ (Real.log (((β 1 0 * g 0 * ρt + 1) + (g 0 - β 1 0 * g 0) * ρt * t) /
          ((β 1 0 * g 0 * ρt + 1) + (-(β 1 0 * g 0 * ρt)) * t)) -
        Real.log (((g 1 * ρt + 1) + (0 : ℝ) * t) /
          ((g 1 * ρt + 1) + (-(g 1 * ρt)) * t))) / Real.log 2) := by
    filter_upwards [Ioo_mem_nhds hα.1 hα.2] with x hx
    have hlt := (dataRate_lt_dataRate_iff (fun m ↦ match m with | 0 => hg0.le | 1 => hg1.le)
      hρ hx.1.le hx.2.le hβ0 decodingOrderTwo decodingOrderTwo 0 1 0 0).2
      (sinr_d2_01_lt_00 hg1 hg01 hρ hβ0 hβ1 hx.1 hx.2.le)
    rw [secrecyRate_eq_sub_of_lt hlt, otherDevice_zero, dataRate_def, dataRate_def,
      one_add_sinr_d2_00 hg1 hg01 hρ hx hβ0 hβ1, one_add_sinr_d2_01 hg1 hg01 hρ hx hβ0 hβ1]
    change (Real.log _ / Real.log 2) - (Real.log _ / Real.log 2) = _; ring_nf
  have hderiv := hsm.congr_of_eventuallyEq hevt
  rw [show (β 1 0 * g 0 * ρt + 1) + -(β 1 0 * g 0 * ρt) * α =
        (1 - α) * β 1 0 * g 0 * ρt + 1 by ring,
      show (g 1 * ρt + 1) + (0 : ℝ) * α = g 1 * ρt + 1 by ring,
      show (g 1 * ρt + 1) + -(g 1 * ρt) * α = (1 - α) * g 1 * ρt + 1 by ring] at hderiv
  have hcancel : ((0 : ℝ) * (g 1 * ρt + 1) - (g 1 * ρt + 1) * -(g 1 * ρt)) /
      ((g 1 * ρt + 1) * ((1 - α) * g 1 * ρt + 1)) = (g 1 * ρt) / ((1 - α) * g 1 * ρt + 1) := by
    rw [show (0 : ℝ) * (g 1 * ρt + 1) - (g 1 * ρt + 1) * -(g 1 * ρt) =
      (g 1 * ρt + 1) * (g 1 * ρt) by ring]
    exact mul_div_mul_left (g 1 * ρt) ((1 - α) * g 1 * ρt + 1) (by positivity)
  rw [hcancel, div_sub_div _ _ (mul_pos hden.1 hden.2.1).ne' hden.2.2.1.ne', div_div] at hderiv
  rwa [show ((g 0 - β 1 0 * g 0) * ρt * (β 1 0 * g 0 * ρt + 1) -
        (β 1 0 * g 0 * ρt + 1) * -(β 1 0 * g 0 * ρt)) * ((1 - α) * g 1 * ρt + 1) -
        ((β 1 0 * g 0 * ρt + 1 + (g 0 - β 1 0 * g 0) * ρt * α) *
          ((1 - α) * β 1 0 * g 0 * ρt + 1)) * (g 1 * ρt) =
        -(ρt * (case3QuadA g ρt (β 1 0) * α ^ 2 + case3QuadB g ρt (β 1 0) * α +
          case3QuadC g ρt (β 1 0))) by simp only [case3QuadA, case3QuadB, case3QuadC]; ring,
      show (β 1 0 * g 0 * ρt + 1 + (g 0 - β 1 0 * g 0) * ρt * α) *
        ((1 - α) * β 1 0 * g 0 * ρt + 1) * ((1 - α) * g 1 * ρt + 1) * Real.log 2 =
        Real.log 2 * ((β 1 0 * g 0 * ρt + 1) + (g 0 - β 1 0 * g 0) * ρt * α) *
          ((1 - α) * β 1 0 * g 0 * ρt + 1) * ((1 - α) * g 1 * ρt + 1) by ring] at hderiv

/-- Differentiability of $R^{[2]}_{s1}(\alpha)$ on $\alpha \in (0, 1)$. -/
theorem differentiableAt_secrecyRate_d2_0 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    DifferentiableAt ℝ (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0) α :=
  (hasDerivAt_secrecyRate_d2_0 hg1 hg01 hρ hβ0 hβ1 hα).differentiableAt

/-- Exact derivative of $R^{[2]}_{s2}(\alpha)$ on $\alpha \in (\alpha_{\min}, 1)$ when
$\beta_{12} < 1$. -/
theorem hasDerivAt_secrecyRate_d2_1 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    {α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1) :
    HasDerivAt (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1)
      ((ρt * (case2QuadA g ρt (β 0 1) * α ^ 2 + case2QuadB g ρt (β 0 1) * α +
          case2QuadC g ρt (β 0 1))) /
        (Real.log 2 * (α * g 0 * ρt + 1) *
          ((g 1 * ρt + 1) + (β 0 1 - 1) * g 1 * ρt * α) *
          (α * β 0 1 * g 1 * ρt + 1))) α := by
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hα0 : 0 < α := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hα.1
  have hden := d2_linear_pos hg1 hg01 hρ hβ0 hα0.le hα.2.le
  have h2 : (1 : ℝ) + (β 0 1 * g 1 * ρt) * α ≠ 0 := by
    rw [show (1 : ℝ) + (β 0 1 * g 1 * ρt) * α = α * β 0 1 * g 1 * ρt + 1 by ring]
    exact hden.2.2.2.2.1.ne'
  have h4 : (1 : ℝ) + (g 0 * ρt) * α ≠ 0 := by
    rw [show (1 : ℝ) + (g 0 * ρt) * α = α * g 0 * ρt + 1 by ring]; exact hden.2.2.2.2.2.ne'
  have hsm := hasDerivAt_log_linear_div_sub
    (g 1 * ρt + 1) ((β 0 1 - 1) * g 1 * ρt) 1 (β 0 1 * g 1 * ρt)
    (g 0 * ρt + 1) 0 1 (g 0 * ρt) α hden.2.2.2.1.ne' h2
      (by simp only [Fin.isValue, zero_mul, add_zero, ne_eq]; positivity) h4
  have hevt : (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1) =ᶠ[𝓝 α]
      (fun t ↦ (Real.log (((g 1 * ρt + 1) + (β 0 1 - 1) * g 1 * ρt * t) /
          ((1 : ℝ) + (β 0 1 * g 1 * ρt) * t)) -
        Real.log (((g 0 * ρt + 1) + (0 : ℝ) * t) /
          ((1 : ℝ) + (g 0 * ρt) * t))) / Real.log 2) := by
    filter_upwards [Ioo_mem_nhds hα.1 hα.2] with x hx
    have hx0 : 0 < x := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hx.1
    have hlt := (dataRate_lt_dataRate_iff (fun m ↦ match m with | 0 => hg0.le | 1 => hg1.le)
      hρ hx0.le hx.2.le hβ0 decodingOrderTwo decodingOrderTwo 1 0 1 1).2
      (sinr_d2_10_lt_11 hg1 hg01 hρ hβ0 hβ01 hx)
    rw [secrecyRate_eq_sub_of_lt hlt, otherDevice_one, dataRate_def, dataRate_def,
      one_add_sinr_d2_11 hg1 hg01 hρ ⟨hx0, hx.2⟩ hβ0 hβ1,
      one_add_sinr_d2_10 hg1 hg01 hρ ⟨hx0, hx.2⟩ hβ0 hβ1]
    change (Real.log _ / Real.log 2) - (Real.log _ / Real.log 2) = _; ring_nf
  have hderiv := hsm.congr_of_eventuallyEq hevt
  rw [show (1 : ℝ) + β 0 1 * g 1 * ρt * α = α * β 0 1 * g 1 * ρt + 1 by ring,
      show (g 0 * ρt + 1) + (0 : ℝ) * α = g 0 * ρt + 1 by ring,
      show (1 : ℝ) + g 0 * ρt * α = α * g 0 * ρt + 1 by ring] at hderiv
  have hcancel : ((0 : ℝ) * 1 - (g 0 * ρt + 1) * (g 0 * ρt)) /
      ((g 0 * ρt + 1) * (α * g 0 * ρt + 1)) = -(g 0 * ρt) / (α * g 0 * ρt + 1) := by
    rw [show (0 : ℝ) * 1 - (g 0 * ρt + 1) * (g 0 * ρt) = (g 0 * ρt + 1) * -(g 0 * ρt) by ring]
    exact mul_div_mul_left (-(g 0 * ρt)) (α * g 0 * ρt + 1) (by positivity)
  rw [hcancel, div_sub_div _ _ (mul_pos hden.2.2.2.1 hden.2.2.2.2.1).ne'
    hden.2.2.2.2.2.ne', div_div] at hderiv
  rwa [show ((β 0 1 - 1) * g 1 * ρt * 1 - (g 1 * ρt + 1) * (β 0 1 * g 1 * ρt)) *
        (α * g 0 * ρt + 1) -
        ((g 1 * ρt + 1 + (β 0 1 - 1) * g 1 * ρt * α) * (α * β 0 1 * g 1 * ρt + 1)) *
          -(g 0 * ρt) =
        ρt * (case2QuadA g ρt (β 0 1) * α ^ 2 + case2QuadB g ρt (β 0 1) * α +
          case2QuadC g ρt (β 0 1)) by simp only [case2QuadA, case2QuadB, case2QuadC]; ring,
      show (g 1 * ρt + 1 + (β 0 1 - 1) * g 1 * ρt * α) *
        (α * β 0 1 * g 1 * ρt + 1) * (α * g 0 * ρt + 1) * Real.log 2 =
        Real.log 2 * (α * g 0 * ρt + 1) *
          ((g 1 * ρt + 1) + (β 0 1 - 1) * g 1 * ρt * α) *
          (α * β 0 1 * g 1 * ρt + 1) by ring] at hderiv

/-- Differentiability of $R^{[2]}_{s2}(\alpha)$ on $\alpha \in (\alpha_{\min}, 1)$. -/
theorem differentiableAt_secrecyRate_d2_1 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    {α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1) :
    DifferentiableAt ℝ (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1) α := by
  rcases eq_or_lt_of_le (hβ1 0 1) with hβ01 | hβ01
  · have hα' : α ∈ Set.Ioo 0 1 := by simpa [hβ01] using hα
    have hevt : (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1) =ᶠ[𝓝 α]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hα'.1 hα'.2] with x hx
      have hg0 : 0 < g 0 := lt_trans hg1 hg01
      have hden := d2_linear_pos hg1 hg01 hρ hβ0 hx.1.le hx.2.le
      have hle : sinr g ρt x β decodingOrderTwo 1 1 ≤
          sinr g ρt x β decodingOrderTwo 1 0 := by
        rw [sinr_eq g hρ.ne', sinr_eq g hρ.ne']
        simp only [sigPowerCoeff_one, interfPowerCoeff_d2_11, interfPowerCoeff_d2_10, hβ01,
          mul_one]
        rw [div_le_div_iff₀ (by simpa [hβ01] using hden.2.2.2.2.1) hden.2.2.2.2.2]
        linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) hρ.le) (sub_nonneg.mpr hg01.le),
          show (1 - x) * g 0 * ρt * (x * g 1 * ρt + 1) -
            (1 - x) * g 1 * ρt * (x * g 0 * ρt + 1) = (1 - x) * ρt * (g 0 - g 1) by ring]
      exact secrecyRate_eq_zero_of_sinr_le (fun m ↦ match m with | 0 => hg0.le | 1 => hg1.le)
        hρ hx.1.le hx.2.le hβ0 hle
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hevt
  · exact (hasDerivAt_secrecyRate_d2_1 hg1 hg01 hρ hβ0 hβ1 hβ01 hα).differentiableAt

/-! ### Case 2 and Case 3 Root Characterizations -/

/-- Under `0 < g 1 < g 0`, `0 < ρt`, and `0 < β 0 1 < 1`, `alphaStar1` is negative. -/
theorem alphaStar1_neg {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ01_pos : 0 < β 0 1) (hβ01_lt : β 0 1 < 1) :
    alphaStar1 g ρt (β 0 1) < 0 := by
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hnum : 0 < (1 - β 0 1) * g 0 +
      Real.sqrt ((1 - β 0 1) * g 0 * (g 0 - β 0 1 * g 1) * (β 0 1 * g 1 * ρt + 1)) :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hβ01_lt) hg0) (Real.sqrt_nonneg _)
  have hden : β 0 1 * (β 0 1 - 1) * g 0 * g 1 * ρt < 0 := by
    have hneg : β 0 1 - 1 < 0 := sub_neg.mpr hβ01_lt
    nlinarith [mul_pos hβ01_pos (mul_pos hg0 (mul_pos hg1 hρ))]
  exact div_neg_of_pos_of_neg hnum hden

/-- On $(\alpha_{\min}, 1)$ with $\beta_{12} < 1$,
$\frac{\mathrm{d}R^{[2]}_{s2}}{\mathrm{d}\alpha} = 0$ iff $\alpha$ solves the Case 2 quadratic. -/
theorem deriv_d2_u2_eq_zero_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    {α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1) :
    deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1) α = 0 ↔
      case2QuadA g ρt (β 0 1) * α ^ 2 + case2QuadB g ρt (β 0 1) * α +
        case2QuadC g ρt (β 0 1) = 0 := by
  rw [(hasDerivAt_secrecyRate_d2_1 hg1 hg01 hρ hβ0 hβ1 hβ01 hα).deriv]
  have hα0 : 0 < α := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hα.1
  have hden := d2_linear_pos hg1 hg01 hρ hβ0 hα0.le hα.2.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < Real.log 2 * (α * g 0 * ρt + 1) *
      ((g 1 * ρt + 1) + (β 0 1 - 1) * g 1 * ρt * α) * (α * β 0 1 * g 1 * ρt + 1) :=
    mul_pos (mul_pos (mul_pos hlog2 hden.2.2.2.2.2) hden.2.2.2.1) hden.2.2.2.2.1
  rw [div_eq_zero_iff, or_iff_left hden_pos.ne', mul_eq_zero, or_iff_right hρ.ne']

/-- For `0 < β 0 1 < 1`, any stationary point $\alpha \in (\alpha_{\min}, 1)$ of
$R^{[2]}_{s2}$ equals `alphaStar2 g ρt (β 0 1)`. -/
theorem alphaStar2_eq_of_deriv_eq_zero {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    (hβ01_pos : 0 < β 0 1) (hβ01_lt : β 0 1 < 1)
    {α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1)
    (hd : deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1) α = 0) :
    α = alphaStar2 g ρt (β 0 1) := by
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hquad := (deriv_d2_u2_eq_zero_iff hg1 hg01 hρ hβ0 hβ1 hβ01_lt hα).1 hd
  set S := Real.sqrt ((1 - β 0 1) * g 0 * (g 0 - β 0 1 * g 1) * (β 0 1 * g 1 * ρt + 1))
  have hS2 : S ^ 2 = (1 - β 0 1) * g 0 * (g 0 - β 0 1 * g 1) * (β 0 1 * g 1 * ρt + 1) := by
    refine Real.sq_sqrt ?_
    have hsub : 0 ≤ g 0 - β 0 1 * g 1 := by nlinarith
    have h1β := sub_nonneg.mpr hβ01_lt.le; have h01 := hβ01_pos.le; positivity
  have hsq : (2 * case2QuadA g ρt (β 0 1) * α + case2QuadB g ρt (β 0 1)) ^ 2 =
      (2 * g 1 * ρt * S) ^ 2 := by
    rw [show (2 * case2QuadA g ρt (β 0 1) * α + case2QuadB g ρt (β 0 1)) ^ 2 =
        4 * case2QuadA g ρt (β 0 1) * (case2QuadA g ρt (β 0 1) * α ^ 2 +
          case2QuadB g ρt (β 0 1) * α + case2QuadC g ρt (β 0 1)) +
        4 * g 1 ^ 2 * ρt ^ 2 * ((1 - β 0 1) * g 0 * (g 0 - β 0 1 * g 1) * (β 0 1 * g 1 * ρt + 1))
      by simp only [case2QuadA, case2QuadB, case2QuadC]; ring, hquad, mul_zero, zero_add, ← hS2]
    ring
  have hden_ne : β 0 1 * (β 0 1 - 1) * g 0 * g 1 * ρt ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hβ01_pos.ne' (sub_ne_zero.mpr hβ01_lt.ne))
      hg0.ne') hg1.ne') hρ.ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
  · exfalso
    have hα1 : α = alphaStar1 g ρt (β 0 1) := by
      rw [alphaStar1, eq_div_iff hden_ne]; apply mul_left_cancel₀ (by positivity : 2 * g 1 * ρt ≠ 0)
      simp only [case2QuadA, case2QuadB] at hpos; linear_combination hpos
    linarith [alphaMin_pos hg1 hg01 hρ hβ01_lt, hα.1, alphaStar1_neg hg1 hg01 hρ hβ01_pos hβ01_lt]
  · rw [alphaStar2, eq_div_iff hden_ne]; apply mul_left_cancel₀ (by positivity : 2 * g 1 * ρt ≠ 0)
    simp only [case2QuadA, case2QuadB] at hneg; linear_combination hneg

/-- For `β 0 1 = 0`, any stationary point $\alpha \in (\alpha_{\min}, 1)$ of $R^{[2]}_{s2}$
equals `alphaStar2Zero g ρt`. -/
theorem alphaStar2Zero_eq_of_deriv_eq_zero {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 = 0)
    {α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1)
    (hd : deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1) α = 0) :
    α = alphaStar2Zero g ρt := by
  have hg0 := lt_trans hg1 hg01
  have hquad := (deriv_d2_u2_eq_zero_iff hg1 hg01 hρ hβ0 hβ1 (by linarith) hα).1 hd
  simp only [case2QuadA, case2QuadB, case2QuadC, hβ01, zero_mul, sub_zero, mul_zero,
    zero_add] at hquad
  rw [alphaStar2Zero]; field_simp; linarith

/-- On $(0, 1)$, $\frac{\mathrm{d}R^{[2]}_{s1}}{\mathrm{d}\alpha} = 0$ iff $\alpha$ solves the
Case 3 quadratic. -/
theorem deriv_d2_u1_eq_zero_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0) α = 0 ↔
      case3QuadA g ρt (β 1 0) * α ^ 2 + case3QuadB g ρt (β 1 0) * α +
        case3QuadC g ρt (β 1 0) = 0 := by
  rw [(hasDerivAt_secrecyRate_d2_0 hg1 hg01 hρ hβ0 hβ1 hα).deriv]
  have hden := d2_linear_pos hg1 hg01 hρ hβ0 hα.1.le hα.2.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < Real.log 2 * ((β 1 0 * g 0 * ρt + 1) + (g 0 - β 1 0 * g 0) * ρt * α) *
      ((1 - α) * β 1 0 * g 0 * ρt + 1) * ((1 - α) * g 1 * ρt + 1) :=
    mul_pos (mul_pos (mul_pos hlog2 hden.1) hden.2.1) hden.2.2.1
  rw [div_eq_zero_iff, or_iff_left hden_pos.ne', neg_eq_zero, mul_eq_zero, or_iff_right hρ.ne']

/-- For `0 < β 1 0 < 1`, any stationary point $\alpha \in (0, 1)$ of $R^{[2]}_{s1}$ forces
$\beta_{21}|h_1|^2 \le |h_2|^2$ and $\alpha \in \{\alpha^*_3, \alpha^*_4\}$. -/
theorem mem_alphaStar34_of_deriv_eq_zero {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    (hβ10_pos : 0 < β 1 0) (hβ10_lt : β 1 0 < 1)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hd : deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0) α = 0) :
    β 1 0 * g 0 ≤ g 1 ∧ (α = alphaStar3 g ρt (β 1 0) ∨ α = alphaStar4 g ρt (β 1 0)) := by
  have hg0 := lt_trans hg1 hg01
  have hquad := (deriv_d2_u1_eq_zero_iff hg1 hg01 hρ hβ0 hβ1 hα).1 hd
  have hdisc_eq : (2 * case3QuadA g ρt (β 1 0) * α + case3QuadB g ρt (β 1 0)) ^ 2 =
      4 * g 0 ^ 2 * ρt ^ 2 * (1 - β 1 0) * g 1 * (β 1 0 * g 0 * ρt + 1) * (g 1 - β 1 0 * g 0) := by
    rw [show (2 * case3QuadA g ρt (β 1 0) * α + case3QuadB g ρt (β 1 0)) ^ 2 =
        4 * case3QuadA g ρt (β 1 0) * (case3QuadA g ρt (β 1 0) * α ^ 2 +
          case3QuadB g ρt (β 1 0) * α + case3QuadC g ρt (β 1 0)) +
        4 * g 0 ^ 2 * ρt ^ 2 * (1 - β 1 0) * g 1 * (β 1 0 * g 0 * ρt + 1) * (g 1 - β 1 0 * g 0)
      by simp only [case3QuadA, case3QuadB, case3QuadC]; ring, hquad, mul_zero, zero_add]
  have hpref_pos : 0 < 4 * g 0 ^ 2 * ρt ^ 2 * (1 - β 1 0) * g 1 * (β 1 0 * g 0 * ρt + 1) := by
    have h1β := sub_pos.mpr hβ10_lt; have h01 : 0 < β 1 0 * g 0 * ρt + 1 := by positivity
    positivity
  have hsub_nonneg : 0 ≤ g 1 - β 1 0 * g 0 := by
    by_contra hneg
    linarith [mul_neg_of_pos_of_neg hpref_pos (not_le.1 hneg),
      sq_nonneg (2 * case3QuadA g ρt (β 1 0) * α + case3QuadB g ρt (β 1 0))]
  refine ⟨sub_nonneg.1 hsub_nonneg, ?_⟩
  set S := Real.sqrt ((1 - β 1 0) * g 1 * (β 1 0 * g 0 * ρt + 1) * (g 1 - β 1 0 * g 0))
  have hS2 : S ^ 2 = (1 - β 1 0) * g 1 * (β 1 0 * g 0 * ρt + 1) * (g 1 - β 1 0 * g 0) := by
    refine Real.sq_sqrt ?_; have h1β := sub_nonneg.mpr hβ10_lt.le; positivity
  have hsq : (2 * case3QuadA g ρt (β 1 0) * α + case3QuadB g ρt (β 1 0)) ^ 2 =
      (2 * g 0 * ρt * S) ^ 2 := by
    rw [hdisc_eq, show 4 * g 0 ^ 2 * ρt ^ 2 * (1 - β 1 0) * g 1 * (β 1 0 * g 0 * ρt + 1) *
        (g 1 - β 1 0 * g 0) = (2 * g 0 * ρt) ^ 2 *
        ((1 - β 1 0) * g 1 * (β 1 0 * g 0 * ρt + 1) * (g 1 - β 1 0 * g 0)) by ring, ← hS2]; ring
  have hden_ne : β 1 0 * (β 1 0 - 1) * g 0 * g 1 * ρt ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hβ10_pos.ne' (sub_ne_zero.mpr hβ10_lt.ne))
      hg0.ne') hg1.ne') hρ.ne'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hpos | hneg
  · left; rw [alphaStar3, eq_div_iff hden_ne]
    apply mul_left_cancel₀ (by positivity : 2 * g 0 * ρt ≠ 0)
    simp only [case3QuadA, case3QuadB] at hpos; linear_combination hpos
  · right; rw [alphaStar4, eq_div_iff hden_ne]
    apply mul_left_cancel₀ (by positivity : 2 * g 0 * ρt ≠ 0)
    simp only [case3QuadA, case3QuadB] at hneg; linear_combination hneg

/-- For `β 1 0 = 0`, any stationary point $\alpha \in (0, 1)$ of $R^{[2]}_{s1}$ equals
`alphaStar3Zero g ρt`. -/
theorem alphaStar3Zero_eq_of_deriv_eq_zero {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ10 : β 1 0 = 0)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hd : deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0) α = 0) :
    α = alphaStar3Zero g ρt := by
  have hg0 := lt_trans hg1 hg01
  have hquad := (deriv_d2_u1_eq_zero_iff hg1 hg01 hρ hβ0 hβ1 hα).1 hd
  simp only [case3QuadA, case3QuadB, case3QuadC, hβ10, zero_mul, sub_zero,
    zero_add, mul_one] at hquad
  rw [alphaStar3Zero]; field_simp; linarith

/-! ### Case 4 Equal-Secrecy-Rate Cubic Characterization -/

private lemma logb_two_div_sub_div {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.logb 2 (a / b) - Real.logb 2 (c / d) = Real.logb 2 ((a * d) / (b * c)) := by
  change Real.log (a / b) / Real.log 2 - Real.log (c / d) / Real.log 2 =
    Real.log ((a * d) / (b * c)) / Real.log 2
  rw [Real.log_div ha.ne' hb.ne', Real.log_div hc.ne' hd.ne',
    Real.log_div (mul_pos ha hd).ne' (mul_pos hb hc).ne',
    Real.log_mul ha.ne' hd.ne', Real.log_mul hb.ne' hc.ne']; ring

/-- On $(\alpha_{\min}, 1)$ with $\beta_{12} < 1$, equal secrecy rates $R^{[2]}_{s1}(\alpha) =
R^{[2]}_{s2}(\alpha)$ hold iff $\alpha$ is a root of `case4CubicPoly`. -/
theorem d2_u1_eq_d2_u2_iff_eval_case4CubicPoly {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    {α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1) :
    secrecyRate g ρt α β decodingOrderTwo 0 = secrecyRate g ρt α β decodingOrderTwo 1 ↔
      (case4CubicPoly g ρt (β 1 0) (β 0 1)).eval α = 0 := by
  have hg0 := lt_trans hg1 hg01; have hα0 := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hα.1
  have hαoo : α ∈ Set.Ioo 0 1 := ⟨hα0, hα.2⟩
  have hden := d2_linear_pos hg1 hg01 hρ hβ0 hα0.le hα.2.le
  have hlt0 := (dataRate_lt_dataRate_iff (fun m ↦ match m with | 0 => hg0.le | 1 => hg1.le)
    hρ hα0.le hα.2.le hβ0 decodingOrderTwo decodingOrderTwo 0 1 0 0).2
    (sinr_d2_01_lt_00 hg1 hg01 hρ hβ0 hβ1 hα0 hα.2.le)
  have hlt1 := (dataRate_lt_dataRate_iff (fun m ↦ match m with | 0 => hg0.le | 1 => hg1.le)
    hρ hα0.le hα.2.le hβ0 decodingOrderTwo decodingOrderTwo 1 0 1 1).2
    (sinr_d2_10_lt_11 hg1 hg01 hρ hβ0 hβ01 hα)
  rw [secrecyRate_eq_sub_of_lt hlt0, secrecyRate_eq_sub_of_lt hlt1,
    otherDevice_zero, otherDevice_one, dataRate_def, dataRate_def, dataRate_def, dataRate_def,
    one_add_sinr_d2_00 hg1 hg01 hρ hαoo hβ0 hβ1, one_add_sinr_d2_01 hg1 hg01 hρ hαoo hβ0 hβ1,
    one_add_sinr_d2_11 hg1 hg01 hρ hαoo hβ0 hβ1, one_add_sinr_d2_10 hg1 hg01 hρ hαoo hβ0 hβ1,
    logb_two_div_sub_div hden.1 hden.2.1 (by positivity) hden.2.2.1,
    logb_two_div_sub_div hden.2.2.2.1 hden.2.2.2.2.1 (by positivity) hden.2.2.2.2.2,
    (Real.logb_injOn_pos (by norm_num)).eq_iff
      (div_pos (mul_pos hden.1 hden.2.2.1) (mul_pos hden.2.1 (by positivity)))
      (div_pos (mul_pos hden.2.2.2.1 hden.2.2.2.2.2) (mul_pos hden.2.2.2.2.1 (by positivity))),
    div_eq_div_iff (mul_pos hden.2.1 (by positivity)).ne'
      (mul_pos hden.2.2.2.2.1 (by positivity)).ne', ← sub_eq_zero]
  rw [show ((β 1 0 * g 0 * ρt + 1) + (g 0 - β 1 0 * g 0) * ρt * α) *
        ((1 - α) * g 1 * ρt + 1) * ((α * β 0 1 * g 1 * ρt + 1) * (g 0 * ρt + 1)) -
        ((g 1 * ρt + 1) + (β 0 1 - 1) * g 1 * ρt * α) * (α * g 0 * ρt + 1) *
          (((1 - α) * β 1 0 * g 0 * ρt + 1) * (g 1 * ρt + 1)) =
        (case4CubicPoly g ρt (β 1 0) (β 0 1)).eval α by
      simp only [case4CubicPoly_eval, case4M1, case4M2, case4M3, case4M4,
        case4A1, case4B1, case4C1, case4D1, case4E1, case4F1, case4G1, case4H1, case4I1]; ring]

/-! ### KKT Formulation and Global Optimal Power Allocation (Lemma 2) -/

/-- Epigraph nonlinear program $\mathcal{P}_{1c}$ minimizing
$-x_c$ subject to $0 \le R^{[2]}_{s1}(\alpha) - x_c$ and $0 \le R^{[2]}_{s2}(\alpha) - x_c$. -/
noncomputable def p1cProgram (g : Fin 2 → ℝ) (ρt : ℝ)
    (β : Fin 2 → Fin 2 → ℝ) :
    Optimization.NonlinearProgram (ℝ × ℝ) Empty (Fin 2) where
  obj y := -y.1
  eqCon := Empty.elim
  ineqCon j y :=
    if j = 0 then secrecyRate g ρt y.2 β decodingOrderTwo 0 - y.1
    else secrecyRate g ρt y.2 β decodingOrderTwo 1 - y.1

@[simp] theorem p1cProgram_obj (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ) (y : ℝ × ℝ) :
    (p1cProgram g ρt β).obj y = -y.1 := rfl
@[simp] theorem p1cProgram_ineqCon_zero (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (y : ℝ × ℝ) :
    (p1cProgram g ρt β).ineqCon 0 y = secrecyRate g ρt y.2 β decodingOrderTwo 0 - y.1 := rfl
@[simp] theorem p1cProgram_ineqCon_one (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (y : ℝ × ℝ) :
    (p1cProgram g ρt β).ineqCon 1 y = secrecyRate g ρt y.2 β decodingOrderTwo 1 - y.1 := rfl

private lemma fderiv_p1cProgram_obj (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (y : ℝ × ℝ) : fderiv ℝ (p1cProgram g ρt β).obj y = -ContinuousLinearMap.fst ℝ ℝ ℝ :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).neg.fderiv

private lemma fderiv_p1cProgram_ineqCon {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    {xc α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1)
    (hβ01 : β 0 1 < 1) (j : Fin 2) :
    fderiv ℝ ((p1cProgram g ρt β).ineqCon j) (xc, α) =
      (deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo j) α) •
          ContinuousLinearMap.snd ℝ ℝ ℝ -
        ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have hα0 := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hα.1
  have hdiff : DifferentiableAt ℝ (fun x ↦ secrecyRate g ρt x β decodingOrderTwo j) α := by
    fin_cases j
    · exact differentiableAt_secrecyRate_d2_0 hg1 hg01 hρ hβ0 hβ1 ⟨hα0, hα.2⟩
    · exact differentiableAt_secrecyRate_d2_1 hg1 hg01 hρ hβ0 hβ1 hα
  have hcomp : HasFDerivAt (fun y : ℝ × ℝ ↦ secrecyRate g ρt y.2 β decodingOrderTwo j)
      ((deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo j) α) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (xc, α) := by
    have h0 := hdiff.hasDerivAt.hasFDerivAt.comp (xc, α)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    rwa [(ContinuousLinearMap.ext fun y ↦ by simp [mul_comm] :
      ContinuousLinearMap.toSpanSingleton ℝ
          (deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo j) α) ∘SL
          ContinuousLinearMap.snd ℝ ℝ ℝ =
        (deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo j) α) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)] at h0
  fin_cases j <;> exact (hcomp.sub (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).fderiv

private lemma deriv_eq_zero_of_lt_on_Ioo {f g : ℝ → ℝ} {a b α : ℝ}
    (hα : α ∈ Set.Ioo a b) (hlt : f α < g α)
    (hmax : IsMaxOn (fun x ↦ min (f x) (g x)) (Set.Ioo a b) α)
    (hdf : DifferentiableAt ℝ f α) (hdg : DifferentiableAt ℝ g α) : deriv f α = 0 := by
  have hev := (hdf.continuousAt.sub hdg.continuousAt).eventually (Iio_mem_nhds (sub_neg.mpr hlt))
  have hloc : IsLocalMax f α := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [hev, Ioo_mem_nhds hα.1 hα.2] with x hx hxoo
    have hxle : min (f x) (g x) ≤ min (f α) (g α) := hmax hxoo
    rwa [min_eq_left (sub_nonpos.mp hx.le), min_eq_left hlt.le] at hxle
  exact hloc.hasDerivAt_eq_zero hdf.hasDerivAt

private lemma not_both_deriv_of_isMaxOn {f₀ f₁ : ℝ → ℝ} {a b α : ℝ}
    (hα : α ∈ Set.Ioo a b) (hmax : IsMaxOn (fun x ↦ min (f₀ x) (f₁ x)) (Set.Ioo a b) α)
    (hd₀ : DifferentiableAt ℝ f₀ α) (hd₁ : DifferentiableAt ℝ f₁ α) :
    ¬ (0 < deriv f₀ α ∧ 0 < deriv f₁ α) ∧ ¬ (deriv f₀ α < 0 ∧ deriv f₁ α < 0) := by
  have hioo : ∀ᶠ x in 𝓝 α, x ∈ Set.Ioo a b := Ioo_mem_nhds hα.1 hα.2
  constructor
  · rintro ⟨h0, h1⟩
    have hlt : ∀ {g : ℝ → ℝ}, DifferentiableAt ℝ g α → 0 < deriv g α →
        ∀ᶠ x in 𝓝[>] α, g α < g x := fun hd hg ↦ by
      have hs := (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).mono_left
        (nhdsWithin_mono α (fun _ hx ↦ ne_of_gt hx : Set.Ioi α ⊆ {α}ᶜ))
      filter_upwards [hs.eventually (Ioi_mem_nhds hg), self_mem_nhdsWithin] with x hx hxa
      rw [slope_def_field] at hx; linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hxa)).1 hx]
    obtain ⟨x, hx0, hx1, hxoo⟩ :=
      ((hlt hd₀ h0).and ((hlt hd₁ h1).and (nhdsWithin_le_nhds hioo))).exists
    have hle : min (f₀ x) (f₁ x) ≤ min (f₀ α) (f₁ α) := hmax hxoo
    linarith [lt_min (lt_of_le_of_lt (min_le_left _ _) hx0) (lt_of_le_of_lt (min_le_right _ _) hx1)]
  · rintro ⟨h0, h1⟩
    have hlt : ∀ {g : ℝ → ℝ}, DifferentiableAt ℝ g α → deriv g α < 0 →
        ∀ᶠ x in 𝓝[<] α, g α < g x := fun hd hg ↦ by
      have hs := (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).mono_left
        (nhdsWithin_mono α (fun _ hx ↦ ne_of_lt hx : Set.Iio α ⊆ {α}ᶜ))
      filter_upwards [hs.eventually (Iio_mem_nhds hg), self_mem_nhdsWithin] with x hx hxa
      rw [slope_def_field] at hx
      rcases div_neg_iff.1 hx with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · exfalso; linarith [sub_neg.mpr hxa]
    obtain ⟨x, hx0, hx1, hxoo⟩ :=
      ((hlt hd₀ h0).and ((hlt hd₁ h1).and (nhdsWithin_le_nhds hioo))).exists
    have hle : min (f₀ x) (f₁ x) ≤ min (f₀ α) (f₁ α) := hmax hxoo
    linarith [lt_min (lt_of_le_of_lt (min_le_left _ _) hx0) (lt_of_le_of_lt (min_le_right _ _) hx1)]

private lemma p1cProgram_isKKTPoint_of_weights {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    {α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1)
    (lam : Fin 2 → ℝ) (hl0 : 0 ≤ lam 0) (hl1 : 0 ≤ lam 1) (hsum : lam 0 + lam 1 = 1)
    (hc0 : lam 0 * (secrecyRate g ρt α β decodingOrderTwo 0 -
      minSecrecyRate g ρt α β decodingOrderTwo) = 0)
    (hc1 : lam 1 * (secrecyRate g ρt α β decodingOrderTwo 1 -
      minSecrecyRate g ρt α β decodingOrderTwo) = 0)
    (hcomb : lam 0 * deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0) α +
      lam 1 * deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1) α = 0) :
    (p1cProgram g ρt β).IsKKTPoint
      (minSecrecyRate g ρt α β decodingOrderTwo, α) Empty.elim lam := by
  rw [Optimization.NonlinearProgram.isKKTPoint_iff, Optimization.NonlinearProgram.isFeasible_iff]
  refine ⟨⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp [minSecrecyRate_def]
  · fin_cases j <;> assumption
  · fin_cases j <;> assumption
  · rw [Fin.sum_univ_two, fderiv_p1cProgram_obj,
      fderiv_p1cProgram_ineqCon hg1 hg01 hρ hβ0 hβ1 hα hβ01 0,
      fderiv_p1cProgram_ineqCon hg1 hg01 hρ hβ0 hβ1 hα hβ01 1]
    refine ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ ?_
    simp only [Fintype.sum_empty, sub_zero, sub_apply, neg_apply, zero_apply]
    change -v₁ - (lam 0 * (deriv _ α * v₂ - v₁) + lam 1 * (deriv _ α * v₂ - v₁)) = 0
    linear_combination v₁ * hsum - v₂ * hcomb

/-- **KKT Necessity for $\mathcal{P}_{1c}$**: any maximizer $\alpha \in (\alpha_{\min}, 1)$ of
$\min\{R^{[2]}_{s1}, R^{[2]}_{s2}\}$ admits KKT multipliers `lam : Fin 2 → ℝ` for `p1cProgram`. -/
theorem exists_isKKTPoint_of_isMaxOn_d2 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    {α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1)
    (hmax : IsMaxOn (fun a ↦ minSecrecyRate g ρt a β decodingOrderTwo)
      (Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1) α) :
    ∃ lam : Fin 2 → ℝ,
      (p1cProgram g ρt β).IsKKTPoint
        (minSecrecyRate g ρt α β decodingOrderTwo, α) Empty.elim lam := by
  let f₀ : ℝ → ℝ := fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0
  let f₁ : ℝ → ℝ := fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1
  have hα0 : 0 < α := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hα.1
  have hd₀ := differentiableAt_secrecyRate_d2_0 hg1 hg01 hρ hβ0 hβ1 ⟨hα0, hα.2⟩
  have hd₁ := differentiableAt_secrecyRate_d2_1 hg1 hg01 hρ hβ0 hβ1 hα
  have hmax' : IsMaxOn (fun x ↦ min (f₀ x) (f₁ x))
      (Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1) α := by
    simpa only [minSecrecyRate_def] using hmax
  have hkkt_of := p1cProgram_isKKTPoint_of_weights hg1 hg01 hρ hβ0 hβ1 hβ01 hα
  rcases lt_trichotomy (f₀ α) (f₁ α) with hlt | heq | hgt
  · have hd0 := deriv_eq_zero_of_lt_on_Ioo hα hlt hmax' hd₀ hd₁
    have hlt' : secrecyRate g ρt α β decodingOrderTwo 0 ≤
        secrecyRate g ρt α β decodingOrderTwo 1 := hlt.le
    refine ⟨![1, 0], hkkt_of ![1, 0] zero_le_one le_rfl (by norm_num) ?_ (by simp) ?_⟩
    · simp only [minSecrecyRate_def, min_eq_left hlt', sub_self, mul_zero]
    · simp [f₀, hd0]
  · have hmin0 : secrecyRate g ρt α β decodingOrderTwo 0 -
        minSecrecyRate g ρt α β decodingOrderTwo = 0 := by
      have heq' : secrecyRate g ρt α β decodingOrderTwo 0 =
          secrecyRate g ρt α β decodingOrderTwo 1 := heq
      simp only [minSecrecyRate_def, heq', min_self, sub_self]
    have hmin1 : secrecyRate g ρt α β decodingOrderTwo 1 -
        minSecrecyRate g ρt α β decodingOrderTwo = 0 := by
      have heq' : secrecyRate g ρt α β decodingOrderTwo 0 =
          secrecyRate g ρt α β decodingOrderTwo 1 := heq
      simp only [minSecrecyRate_def, heq', min_self, sub_self]
    obtain ⟨hnpos, hnneg⟩ := not_both_deriv_of_isMaxOn hα hmax' hd₀ hd₁
    rcases eq_or_ne (deriv f₀ α) 0 with hd0_zero | hd0_ne
    · exact ⟨![1, 0], hkkt_of ![1, 0] zero_le_one le_rfl (by norm_num)
        (by simp [hmin0]) (by simp) (by simp [f₀, hd0_zero])⟩
    · rcases eq_or_ne (deriv f₁ α) 0 with hd1_zero | hd1_ne
      · exact ⟨![0, 1], hkkt_of ![0, 1] le_rfl zero_le_one (by norm_num)
          (by simp) (by simp [hmin1]) (by simp [f₁, hd1_zero])⟩
      · have hopp : (deriv f₀ α < 0 ∧ 0 < deriv f₁ α) ∨ (0 < deriv f₀ α ∧ deriv f₁ α < 0) := by
          rcases lt_or_gt_of_ne hd0_ne with hlt0 | hgt0
          · exact Or.inl ⟨hlt0, lt_of_not_ge fun hge ↦ hnneg ⟨hlt0, lt_of_le_of_ne hge hd1_ne⟩⟩
          · exact Or.inr ⟨hgt0, lt_of_not_ge fun hle ↦ hnpos ⟨hgt0, lt_of_le_of_ne hle hd1_ne.symm⟩⟩
        have hne_diff : deriv f₁ α - deriv f₀ α ≠ 0 := by
          rcases hopp with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> linarith
        have hw : 0 ≤ deriv f₁ α / (deriv f₁ α - deriv f₀ α) ∧
            0 ≤ (-deriv f₀ α) / (deriv f₁ α - deriv f₀ α) := by
          rcases hopp with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact ⟨div_nonneg h1.le (sub_pos.mpr (lt_trans h0 h1)).le,
              div_nonneg (neg_nonneg.mpr h0.le) (sub_pos.mpr (lt_trans h0 h1)).le⟩
          · exact ⟨div_nonneg_of_nonpos h1.le (sub_neg.mpr (lt_trans h1 h0)).le,
              div_nonneg_of_nonpos (neg_nonpos.mpr h0.le) (sub_neg.mpr (lt_trans h1 h0)).le⟩
        refine ⟨![deriv f₁ α / (deriv f₁ α - deriv f₀ α),
            (-deriv f₀ α) / (deriv f₁ α - deriv f₀ α)],
          hkkt_of _ hw.1 hw.2 ?_ (by simp [hmin0]) (by simp [hmin1]) ?_⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  · have hmax_swap : IsMaxOn (fun x ↦ min (f₁ x) (f₀ x))
        (Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1) α := by
      simpa only [min_comm] using hmax'
    have hd1 := deriv_eq_zero_of_lt_on_Ioo hα hgt hmax_swap hd₁ hd₀
    have hgt' : secrecyRate g ρt α β decodingOrderTwo 1 ≤
        secrecyRate g ρt α β decodingOrderTwo 0 := hgt.le
    refine ⟨![0, 1], hkkt_of ![0, 1] le_rfl zero_le_one (by norm_num) (by simp) ?_ ?_⟩
    · simp only [minSecrecyRate_def, min_eq_right hgt', sub_self, mul_zero]
    · simp [f₁, hd1]

/-- Complete finite candidate set $\{\alpha^*_2, \alpha^*_3, \alpha^*_4, \alpha^*_5, \alpha^*_6,
\alpha^*_7\}$ (with degenerate linear roots `alphaStar2Zero` / `alphaStar3Zero` when
$\beta_{12} = 0$ or $\beta_{21} = 0$). -/
noncomputable def allPowerCandidates (g : Fin 2 → ℝ) (ρt β21 β12 : ℝ) : Finset ℝ :=
  (@ite (Finset ℝ) (β12 = 0) (Classical.propDecidable _)
      {alphaStar2Zero g ρt} {alphaStar2 g ρt β12}) ∪
    (@ite (Finset ℝ) (β21 = 0) (Classical.propDecidable _)
      {alphaStar3Zero g ρt} {alphaStar3 g ρt β21, alphaStar4 g ρt β21}) ∪
    case4Candidates g ρt β21 β12

/-- Feasible candidate set obtained by filtering `allPowerCandidates` to $(\alpha_{\min}, 1)$. -/
noncomputable def feasiblePowerCandidates (g : Fin 2 → ℝ) (ρt : ℝ)
    (β : Fin 2 → Fin 2 → ℝ) : Finset ℝ :=
  @Finset.filter ℝ (fun α ↦ (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1)) < α ∧ α < 1)
    (Classical.decPred _) (allPowerCandidates g ρt (β 1 0) (β 0 1))

@[simp] theorem mem_feasiblePowerCandidates {g : Fin 2 → ℝ} {ρt : ℝ}
    {β : Fin 2 → Fin 2 → ℝ} {α : ℝ} :
    α ∈ feasiblePowerCandidates g ρt β ↔
      α ∈ allPowerCandidates g ρt (β 1 0) (β 0 1) ∧
        (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1)) < α ∧ α < 1 :=
  @Finset.mem_filter ℝ _ (Classical.decPred _) _ α

/-- `allPowerCandidates` has cardinality at most `6`. -/
theorem allPowerCandidates_card_le_six {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt β21 : ℝ} (hρ : 0 < ρt) (hβ21 : 0 ≤ β21) (β12 : ℝ) :
    (allPowerCandidates g ρt β21 β12).card ≤ 6 := by
  classical
  have h1 : (@ite (Finset ℝ) (β12 = 0) (Classical.propDecidable _)
      {alphaStar2Zero g ρt} {alphaStar2 g ρt β12}).card ≤ 1 := by split_ifs <;> simp
  have h2 : (@ite (Finset ℝ) (β21 = 0) (Classical.propDecidable _)
      {alphaStar3Zero g ρt} {alphaStar3 g ρt β21, alphaStar4 g ρt β21}).card ≤ 2 := by
    split_ifs <;> [simp; exact le_trans (Finset.card_insert_le _ _) (by simp)]
  have h3 := case4Candidates_card_le_three hg1 hg01 hρ hβ21 β12
  rw [allPowerCandidates]
  have h12 : ((@ite (Finset ℝ) (β12 = 0) (Classical.propDecidable _)
        {alphaStar2Zero g ρt} {alphaStar2 g ρt β12}) ∪
      (@ite (Finset ℝ) (β21 = 0) (Classical.propDecidable _)
        {alphaStar3Zero g ρt} {alphaStar3 g ρt β21, alphaStar4 g ρt β21})).card ≤ 3 :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add h1 h2)
  exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add h12 h3)

/-- Every KKT point `(xc, α)` of `p1cProgram` with $\alpha \in (\alpha_{\min}, 1)$ satisfies
$\alpha \in \mathrm{allPowerCandidates}$. -/
theorem kktPoint_mem_allPowerCandidates {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    {xc α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1)
    {lam : Fin 2 → ℝ}
    (hkkt : (p1cProgram g ρt β).IsKKTPoint (xc, α) Empty.elim lam) :
    α ∈ allPowerCandidates g ρt (β 1 0) (β 0 1) := by
  classical
  have hg0 := lt_trans hg1 hg01; have hα0 := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hα.1
  have hαoo : α ∈ Set.Ioo 0 1 := ⟨hα0, hα.2⟩
  have hlam_nonneg := hkkt.2.1; have hcompl := hkkt.compl_slackness; have hstat := hkkt.stationarity
  rw [Fin.sum_univ_two, fderiv_p1cProgram_obj,
    fderiv_p1cProgram_ineqCon hg1 hg01 hρ hβ0 hβ1 hα hβ01 0,
    fderiv_p1cProgram_ineqCon hg1 hg01 hρ hβ0 hβ1 hα hβ01 1] at hstat
  have hv1 := DFunLike.congr_fun hstat (1, 0)
  simp only [Fintype.sum_empty, sub_zero, sub_apply, neg_apply, zero_apply] at hv1
  change -(1 : ℝ) - (lam 0 * (deriv _ α * 0 - 1) + lam 1 * (deriv _ α * 0 - 1)) = 0 at hv1
  have hsum : 1 - lam 0 - lam 1 = 0 := by linarith
  have hv2 := DFunLike.congr_fun hstat (0, 1)
  simp only [Fintype.sum_empty, sub_zero, sub_apply, neg_apply, zero_apply] at hv2
  change -(0 : ℝ) - (lam 0 * (deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0) α * 1 - 0) +
    lam 1 * (deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1) α * 1 - 0)) = 0 at hv2
  have hcomb : lam 0 * deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0) α +
      lam 1 * deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1) α = 0 := by linarith
  rcases eq_or_lt_of_le (hlam_nonneg 0) with hlam0 | hlam0 <;>
    rcases eq_or_lt_of_le (hlam_nonneg 1) with hlam1 | hlam1
  · exfalso; linarith
  · have hd1 : deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 1) α = 0 := by
      rw [← hlam0, zero_mul, zero_add, mul_eq_zero] at hcomb; exact hcomb.resolve_left hlam1.ne'
    rw [allPowerCandidates]; refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    rcases eq_or_lt_of_le (hβ0 0 1) with h0 | hpos
    · simp [← h0, alphaStar2Zero_eq_of_deriv_eq_zero hg1 hg01 hρ hβ0 hβ1 h0.symm hα hd1]
    · simp [hpos.ne', alphaStar2_eq_of_deriv_eq_zero hg1 hg01 hρ hβ0 hβ1 hpos hβ01 hα hd1]
  · have hd0 : deriv (fun x ↦ secrecyRate g ρt x β decodingOrderTwo 0) α = 0 := by
      rw [← hlam1, zero_mul, add_zero, mul_eq_zero] at hcomb; exact hcomb.resolve_left hlam0.ne'
    rw [allPowerCandidates]; refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    rcases eq_or_lt_of_le (hβ0 1 0) with h0 | hpos
    · simp [← h0, alphaStar3Zero_eq_of_deriv_eq_zero hg1 hg01 hρ hβ0 hβ1 h0.symm hαoo hd0]
    · rcases eq_or_lt_of_le (hβ1 1 0) with h1 | hlt
      · exfalso
        have hquad := (deriv_d2_u1_eq_zero_iff hg1 hg01 hρ hβ0 hβ1 hαoo).1 hd0
        simp only [case3QuadA, case3QuadB, case3QuadC, h1, sub_self, mul_zero, zero_mul,
          zero_add, neg_eq_zero] at hquad
        linarith [mul_pos (by positivity : 0 < 1 * g 0 * ρt + 1) (sub_pos.mpr hg01)]
      · obtain ⟨_, heq | heq⟩ :=
          mem_alphaStar34_of_deriv_eq_zero hg1 hg01 hρ hβ0 hβ1 hpos hlt hαoo hd0 <;>
          simp [hpos.ne', heq]
  · have hc0 : secrecyRate g ρt α β decodingOrderTwo 0 = xc := by
      have h0 := hcompl 0; rw [p1cProgram_ineqCon_zero, mul_eq_zero] at h0
      exact sub_eq_zero.1 (h0.resolve_left hlam0.ne')
    have hc1 : secrecyRate g ρt α β decodingOrderTwo 1 = xc := by
      have h1 := hcompl 1; rw [p1cProgram_ineqCon_one, mul_eq_zero] at h1
      exact sub_eq_zero.1 (h1.resolve_left hlam1.ne')
    rw [allPowerCandidates]
    refine Finset.mem_union_right _ (by
      rw [case4Candidates, Multiset.mem_toFinset,
        Polynomial.mem_roots (case4CubicPoly_ne_zero hg1 hg01 hρ (hβ0 1 0) (β 0 1)),
        Polynomial.IsRoot.def, ← d2_u1_eq_d2_u2_iff_eval_case4CubicPoly hg1 hg01 hρ hβ0 hβ1 hβ01 hα]
      exact hc0.trans hc1.symm)

private lemma continuousOn_minSecrecyRate {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ} (hβ0 : ∀ i j, 0 ≤ β i j)
    (D : DecodingOrder) :
    ContinuousOn (fun α ↦ minSecrecyRate g ρt α β D) (Set.Icc 0 1) := by
  have hg : ∀ m, 0 ≤ g m := fun m ↦ match m with | 0 => (lt_trans hg1 hg01).le | 1 => hg1.le
  have hsig : ∀ n : Fin 2, Continuous (fun α : ℝ ↦ sigPowerCoeff α n) := fun n ↦ by
    fin_cases n
    · simp only [Fin.zero_eta, Fin.isValue, sigPowerCoeff_zero]; exact continuous_id
    · simp only [Fin.mk_one, Fin.isValue, sigPowerCoeff_one]
      exact continuous_const.sub continuous_id
  have hinterf : ∀ n m : Fin 2, Continuous (fun α : ℝ ↦ interfPowerCoeff α β D n m) :=
    fun n m ↦ by
      simp only [interfPowerCoeff_def]; split_ifs
      · exact hsig (otherDevice n)
      · exact (hsig (otherDevice n)).mul continuous_const
  have hrate : ∀ n m : Fin 2, ContinuousOn (fun α ↦ dataRate g ρt α β D n m) (Set.Icc 0 1) := by
    intro n m
    have hsinr : ContinuousOn (fun α ↦ sinr g ρt α β D n m) (Set.Icc 0 1) := by
      simp only [sinr_def]
      refine ContinuousOn.div ((hsig n).continuousOn.mul continuousOn_const)
        (((hinterf n m).continuousOn.mul continuousOn_const).add continuousOn_const)
        fun α hα ↦ (sinr_denom_pos hg hρ hα.1 hα.2 hβ0 D n m).ne'
    simp only [dataRate_def]
    change ContinuousOn (fun α ↦ Real.log (1 + sinr g ρt α β D n m) / Real.log 2) (Set.Icc 0 1)
    refine ContinuousOn.div_const ((continuousOn_const.add hsinr).log fun α hα ↦ ?_) (Real.log 2)
    have hnn := sinr_nonneg hg hρ hα.1 hα.2 hβ0 D n m; simp only [Pi.add_apply]; linarith
  have hsec : ∀ n : Fin 2, ContinuousOn (fun α ↦ secrecyRate g ρt α β D n) (Set.Icc 0 1) :=
    fun n ↦ by
      simp only [secrecyRate_def]
      exact ContinuousOn.sup continuousOn_const ((hrate n n).sub (hrate n (otherDevice n)))
  simp only [minSecrecyRate_def]; exact ContinuousOn.inf (hsec 0) (hsec 1)

private lemma minSecrecyRate_d2_eq_zero_of_sinr_le {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hle : sinr g ρt α β decodingOrderTwo 1 1 ≤ sinr g ρt α β decodingOrderTwo 1 0) :
    minSecrecyRate g ρt α β decodingOrderTwo = 0 := by
  have hg : ∀ m, 0 ≤ g m := fun m ↦ match m with | 0 => (lt_trans hg1 hg01).le | 1 => hg1.le
  rw [minSecrecyRate_def, secrecyRate_eq_zero_of_sinr_le hg hρ hα0 hα1 hβ0 hle]
  exact min_eq_right (secrecyRate_nonneg _ _ _ _ _ 0)

private lemma minSecrecyRate_d2_pos_of_mem_Ioo {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    {α : ℝ} (hα : α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1) :
    0 < minSecrecyRate g ρt α β decodingOrderTwo := by
  have hg : ∀ m, 0 ≤ g m := fun m ↦ match m with | 0 => (lt_trans hg1 hg01).le | 1 => hg1.le
  have hα0 : 0 < α := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hα.1
  rw [minSecrecyRate_pos_iff,
    secrecyRate_pos_iff_sinr hg hρ hα0.le hα.2.le hβ0 decodingOrderTwo 0,
    secrecyRate_pos_iff_sinr hg hρ hα0.le hα.2.le hβ0 decodingOrderTwo 1]
  exact ⟨sinr_d2_01_lt_00 hg1 hg01 hρ hβ0 hβ1 hα0 hα.2.le,
    sinr_d2_10_lt_11 hg1 hg01 hρ hβ0 hβ01 hα⟩

private lemma exists_global_max_d2_Ioo {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    (hαmin_lt : (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1)) < 1) :
    ∃ αStar ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1,
      IsMaxOn (fun α ↦ minSecrecyRate g ρt α β decodingOrderTwo)
        (Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1) αStar := by
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  set αmin := (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))
  have hαmin0 : 0 ≤ αmin := (alphaMin_pos hg1 hg01 hρ hβ01).le
  obtain ⟨αStar, hmem_icc, hmax_icc⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hαmin_lt.le)
    ((continuousOn_minSecrecyRate hg1 hg01 hρ hβ0 decodingOrderTwo).mono
      (Set.Icc_subset_Icc_left hαmin0))
  let mid : ℝ := (αmin + 1) / 2
  have hmid_ioo : mid ∈ Set.Ioo αmin 1 :=
    ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
  have hle_star : minSecrecyRate g ρt mid β decodingOrderTwo ≤
      minSecrecyRate g ρt αStar β decodingOrderTwo :=
    hmax_icc ⟨hmid_ioo.1.le, hmid_ioo.2.le⟩
  have hmid_pos := minSecrecyRate_d2_pos_of_mem_Ioo hg1 hg01 hρ hβ0 hβ1 hβ01 hmid_ioo
  have hne_left : αStar ≠ αmin := by
    rintro rfl
    have hle : sinr g ρt αmin β decodingOrderTwo 1 1 ≤
        sinr g ρt αmin β decodingOrderTwo 1 0 := by
      rw [sinr_eq g hρ.ne', sinr_eq g hρ.ne']
      simp only [sigPowerCoeff_one, interfPowerCoeff_d2_11, interfPowerCoeff_d2_10]
      have h1β : 0 < 1 - β 0 1 := sub_pos.mpr hβ01
      have hmul := div_mul_cancel₀ (g 0 - g 1) (by positivity : g 0 * g 1 * ρt * (1 - β 0 1) ≠ 0)
      have h01 : 0 ≤ β 0 1 := hβ0 0 1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (1 - αmin) * g 1 * ρt * (αmin * g 0 * ρt + 1) -
          (1 - αmin) * g 0 * ρt * (αmin * β 0 1 * g 1 * ρt + 1) =
          (1 - αmin) * ρt * (αmin * (g 0 * g 1 * ρt * (1 - β 0 1)) - (g 0 - g 1)) := by ring
      rw [hmul, sub_self, mul_zero] at hdiff; linarith
    linarith [minSecrecyRate_d2_eq_zero_of_sinr_le hg1 hg01 hρ hβ0 hαmin0 hαmin_lt.le hle]
  have hne_right : αStar ≠ 1 := by
    rintro rfl
    linarith [minSecrecyRate_d2_eq_zero_of_sinr_le hg1 hg01 hρ hβ0 zero_le_one le_rfl
      (by rw [sinr_def, sinr_def]; simp)]
  exact ⟨αStar, ⟨lt_of_le_of_ne hmem_icc.1 hne_left.symm, lt_of_le_of_ne hmem_icc.2 hne_right⟩,
    fun x hx ↦ hmax_icc ⟨hx.1.le, hx.2.le⟩⟩

/-- When $\alpha_{\min} < 1$ and $\beta_{12} < 1$, `feasiblePowerCandidates g ρt β` is nonempty. -/
theorem feasiblePowerCandidates_nonempty {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    (hαmin : (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1)) < 1) :
    (feasiblePowerCandidates g ρt β).Nonempty := by
  obtain ⟨αStar, hioo, hmax⟩ := exists_global_max_d2_Ioo hg1 hg01 hρ hβ0 hβ1 hβ01 hαmin
  obtain ⟨lam, hkkt⟩ := exists_isKKTPoint_of_isMaxOn_d2 hg1 hg01 hρ hβ0 hβ1 hβ01 hioo hmax
  exact ⟨αStar, mem_feasiblePowerCandidates.2
    ⟨kktPoint_mem_allPowerCandidates hg1 hg01 hρ hβ0 hβ1 hβ01 hioo hkkt, hioo.1, hioo.2⟩⟩

/-- Global optimal power allocation $\widehat{\alpha}$ (`\label{optimal_a_asy_sop}`,
Equation `(14)`), selecting a feasible KKT candidate maximizing
$\min\{R^{[2]}_{s1}, R^{[2]}_{s2}\}$. -/
noncomputable def optimalPowerAlloc (g : Fin 2 → ℝ) (ρt : ℝ)
    (β : Fin 2 → Fin 2 → ℝ) : ℝ :=
  @dite ℝ (feasiblePowerCandidates g ρt β).Nonempty (Classical.propDecidable _)
    (fun h ↦ Classical.choose
      (Finset.exists_max_image (feasiblePowerCandidates g ρt β)
        (fun α ↦ minSecrecyRate g ρt α β decodingOrderTwo) h))
    (fun _ ↦ 0)

/-- The optimal power allocation `optimalPowerAlloc g ρt β` belongs to `feasiblePowerCandidates`. -/
theorem optimalPowerAlloc_mem_feasiblePowerCandidates {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    (hαmin : (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1)) < 1) :
    optimalPowerAlloc g ρt β ∈ feasiblePowerCandidates g ρt β := by
  have hne := feasiblePowerCandidates_nonempty hg1 hg01 hρ hβ0 hβ1 hβ01 hαmin
  simp only [optimalPowerAlloc, hne, ↓reduceDIte]
  exact (Classical.choose_spec (Finset.exists_max_image _ _ hne)).1

/-- **Lemma 2 (`\label{Lemma_1}`, Equation `(14)`)**: `optimalPowerAlloc g ρt β` globally
maximizes $\min\{R^{[2]}_{s1}, R^{[2]}_{s2}\}$ over $(\alpha_{\min}, 1)$. -/
theorem optimalPowerAlloc_isMaxOn {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1) (hβ01 : β 0 1 < 1)
    (hαmin : (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1)) < 1) :
    IsMaxOn (fun α ↦ minSecrecyRate g ρt α β decodingOrderTwo)
      (Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1)
      (optimalPowerAlloc g ρt β) := by
  obtain ⟨αStar, hioo, hmax⟩ := exists_global_max_d2_Ioo hg1 hg01 hρ hβ0 hβ1 hβ01 hαmin
  obtain ⟨lam, hkkt⟩ := exists_isKKTPoint_of_isMaxOn_d2 hg1 hg01 hρ hβ0 hβ1 hβ01 hioo hmax
  have hmem_cand : αStar ∈ feasiblePowerCandidates g ρt β := mem_feasiblePowerCandidates.2
    ⟨kktPoint_mem_allPowerCandidates hg1 hg01 hρ hβ0 hβ1 hβ01 hioo hkkt, hioo.1, hioo.2⟩
  have hne : (feasiblePowerCandidates g ρt β).Nonempty := ⟨αStar, hmem_cand⟩
  have hle_opt : minSecrecyRate g ρt αStar β decodingOrderTwo ≤
      minSecrecyRate g ρt (optimalPowerAlloc g ρt β) β decodingOrderTwo := by
    simp only [optimalPowerAlloc, hne, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.exists_max_image (feasiblePowerCandidates g ρt β)
      (fun α ↦ minSecrecyRate g ρt α β decodingOrderTwo) hne)).2 αStar hmem_cand
  intro α hα; exact le_trans (hmax hα) hle_opt

/-! ### Joint Global Optimality Over Decoding Orders and Power Allocation -/

private lemma sinr_le_of_interf_le {g : Fin 2 → ℝ} (hg : ∀ m, 0 ≤ g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j)
    {D₁ D₂ : DecodingOrder} {n m : Fin 2}
    (hinterf : interfPowerCoeff α β D₂ n m ≤ interfPowerCoeff α β D₁ n m) :
    sinr g ρt α β D₁ n m ≤ sinr g ρt α β D₂ n m := by
  rw [sinr_def, sinr_def]
  refine div_le_div_of_nonneg_left (mul_nonneg (sigPowerCoeff_nonneg hα0 hα1 n) (hg m))
    (sinr_denom_pos hg hρ hα0 hα1 hβ D₂ n m) ?_
  gcongr; exact hg m

private lemma minSecrecyRate_le_d2 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    (D : DecodingOrder) :
    (∀ n : Fin 2, secrecyRate g ρt α β D n ≤ secrecyRate g ρt α β decodingOrderTwo n) ∧
      minSecrecyRate g ρt α β D ≤ minSecrecyRate g ρt α β decodingOrderTwo := by
  have hg : ∀ m, 0 ≤ g m := fun m ↦ match m with | 0 => (lt_trans hg1 hg01).le | 1 => hg1.le
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hsec : ∀ n : Fin 2,
      secrecyRate g ρt α β D n ≤ secrecyRate g ρt α β decodingOrderTwo n := fun n ↦ by
    refine secrecyRate_le_secrecyRate_of_sinr hg hρ hα.1 hα.2 hβ0
      (sinr_le_of_interf_le hg hρ hα.1 hα.2 hβ0 ?_)
      (sinr_le_of_interf_le hg hρ hα.1 hα.2 hβ0 ?_)
    · rcases decodingOrder_cases D with rfl | rfl | rfl | rfl <;> fin_cases n <;>
        simp [mul_le_of_le_one_right hα.1 (hβ1 0 1), mul_le_of_le_one_right h1α (hβ1 1 0)]
    · rcases decodingOrder_cases D with rfl | rfl | rfl | rfl <;> fin_cases n <;>
        simp [mul_le_of_le_one_right h1α (hβ1 1 1), mul_le_of_le_one_right hα.1 (hβ1 0 0)]
  exact ⟨hsec, minSecrecyRate_le_minSecrecyRate_of_le (hsec 0) (hsec 1)⟩

private lemma d2_jointlySecure_imp_bounds {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    (hsec : IsJointlySecure g ρt α β decodingOrderTwo) :
    β 0 1 < 1 ∧ α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1 := by
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hg : ∀ m, 0 ≤ g m := fun m ↦ match m with | 0 => hg0.le | 1 => hg1.le
  rw [isJointlySecure_iff] at hsec
  rcases hsec with ⟨⟨hα0, hα1⟩, _, hsec1⟩
  have hsinr := (secrecyRate_pos_iff_sinr hg hρ hα0 hα1 hβ0 decodingOrderTwo 1).1 hsec1
  rw [sinr_eq g hρ.ne', sinr_eq g hρ.ne'] at hsinr
  simp only [otherDevice_one, sigPowerCoeff_one, interfPowerCoeff_d2_10,
    interfPowerCoeff_d2_11] at hsinr
  have h01 : 0 ≤ β 0 1 := hβ0 0 1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hsinr
  have hprod_pos : 0 < (1 - α) * ρt * (α * (1 - β 0 1) * g 0 * g 1 * ρt - (g 0 - g 1)) := by
    linarith [show (1 - α) * g 1 * ρt * (α * g 0 * ρt + 1) -
      (1 - α) * g 0 * ρt * (α * β 0 1 * g 1 * ρt + 1) =
      (1 - α) * ρt * (α * (1 - β 0 1) * g 0 * g 1 * ρt - (g 0 - g 1)) by ring]
  have h1α_pos : 0 < 1 - α := by
    by_contra hle
    rw [le_antisymm (not_lt.1 hle) (sub_nonneg.mpr hα1), zero_mul, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have hinner_pos : 0 < α * (1 - β 0 1) * g 0 * g 1 * ρt - (g 0 - g 1) := by
    by_contra hle; linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos h1α_pos hρ).le (not_lt.1 hle)]
  have h1β_pos : 0 < 1 - β 0 1 := by
    by_contra hle
    rw [le_antisymm (not_lt.1 hle) (sub_nonneg.mpr (hβ1 0 1)),
      mul_zero, zero_mul, zero_mul, zero_mul, zero_sub] at hinner_pos
    linarith [sub_pos.mpr hg01]
  have hβ01 : β 0 1 < 1 := sub_pos.1 h1β_pos
  exact ⟨hβ01, (div_lt_iff₀ (by positivity)).2 (by linarith), sub_pos.1 h1α_pos⟩

/-- **Joint Global Optimality (`\label{Lemma_1}`, Equation `(14)`)**: for every decoding order
`D : DecodingOrder` and every jointly secure power allocation `α`, `optimalPowerAlloc g ρt β`
under `decodingOrderTwo` is jointly secure and achieves at least as high a minimum secrecy rate. -/
theorem optimalPowerAlloc_joint_global_optimal {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    {D : DecodingOrder} {α : ℝ} (hsec : IsJointlySecure g ρt α β D) :
    IsJointlySecure g ρt (optimalPowerAlloc g ρt β) β decodingOrderTwo ∧
      minSecrecyRate g ρt α β D ≤
        minSecrecyRate g ρt (optimalPowerAlloc g ρt β) β decodingOrderTwo := by
  have hsec_copy := hsec; rw [isJointlySecure_iff_minSecrecyRate_pos] at hsec_copy
  rcases hsec_copy with ⟨hα01, hmin_pos⟩
  have hd2_le := (minSecrecyRate_le_d2 hg1 hg01 hρ hα01 hβ0 hβ1 D).2
  have hd2_sec : IsJointlySecure g ρt α β decodingOrderTwo :=
    (isJointlySecure_iff_minSecrecyRate_pos g ρt α β decodingOrderTwo).2
      ⟨hα01, lt_of_lt_of_le hmin_pos hd2_le⟩
  obtain ⟨hβ01, hα_ioo⟩ := d2_jointlySecure_imp_bounds hg1 hg01 hρ hβ0 hβ1 hd2_sec
  have hαmin_lt := lt_trans hα_ioo.1 hα_ioo.2
  have hopt_mem := optimalPowerAlloc_mem_feasiblePowerCandidates hg1 hg01 hρ hβ0 hβ1 hβ01 hαmin_lt
  rw [mem_feasiblePowerCandidates] at hopt_mem
  have hopt_ioo : optimalPowerAlloc g ρt β ∈
      Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1 := ⟨hopt_mem.2.1, hopt_mem.2.2⟩
  have hopt_pos := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hopt_ioo.1
  have hopt_sec : IsJointlySecure g ρt (optimalPowerAlloc g ρt β) β decodingOrderTwo :=
    (isJointlySecure_iff_minSecrecyRate_pos g ρt (optimalPowerAlloc g ρt β) β decodingOrderTwo).2
      ⟨⟨hopt_pos.le, hopt_ioo.2.le⟩,
        minSecrecyRate_d2_pos_of_mem_Ioo hg1 hg01 hρ hβ0 hβ1 hβ01 hopt_ioo⟩
  exact ⟨hopt_sec, le_trans hd2_le
    (optimalPowerAlloc_isMaxOn hg1 hg01 hρ hβ0 hβ1 hβ01 hαmin_lt hα_ioo)⟩

/-- Complex-channel wrapper for joint global optimality of `decodingOrderTwo` and
`optimalPowerAlloc`. -/
theorem optimalPowerAlloc_joint_global_optimal_complex
    {h : Fin 2 → ℂ} (hh1 : 0 < channelPowerGain (h 1))
    (hh01 : channelPowerGain (h 1) < channelPowerGain (h 0))
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ0 : ∀ i j, 0 ≤ β i j) (hβ1 : ∀ i j, β i j ≤ 1)
    {D : DecodingOrder} {α : ℝ} (hsec : IsJointlySecureComplex h ρt α β D) :
    IsJointlySecureComplex h ρt
        (optimalPowerAlloc (fun k ↦ channelPowerGain (h k)) ρt β) β decodingOrderTwo ∧
      minSecrecyRateComplex h ρt α β D ≤ minSecrecyRateComplex h ρt
        (optimalPowerAlloc (fun k ↦ channelPowerGain (h k)) ρt β) β decodingOrderTwo := by
  simpa only [isJointlySecureComplex_iff, minSecrecyRateComplex_eq] using
    optimalPowerAlloc_joint_global_optimal hh1 hh01 hρ hβ0 hβ1
      (by simpa only [isJointlySecureComplex_iff] using hsec)

/-! ### Erratum Counterexample and Section V Witnesses -/

private lemma erratum_minSecrecyRate_eq {x : ℝ} (hx : x ∈ Set.Ioo (1 / 20 : ℝ) 1) :
    minSecrecyRate ![2, 1] 10 x 0 decodingOrderTwo =
      Real.logb 2 (((11 - 10 * x) * (20 * x + 1)) / 21) := by
  let g : Fin 2 → ℝ := ![2, 1]
  have hg1 : 0 < g 1 := by norm_num [g]
  have hg01 : g 1 < g 0 := by norm_num [g]
  have hg_nn : ∀ m : Fin 2, 0 ≤ g m := fun m ↦
    match m with | 0 => by norm_num [g] | 1 => by norm_num [g]
  have hβ0 : ∀ i j : Fin 2, (0 : ℝ) ≤ (0 : Fin 2 → Fin 2 → ℝ) i j := fun _ _ ↦ le_rfl
  have hβ1 : ∀ i j : Fin 2, (0 : Fin 2 → Fin 2 → ℝ) i j ≤ 1 := fun _ _ ↦ zero_le_one
  have hxoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hlt0 := (dataRate_lt_dataRate_iff hg_nn (ρt := 10) (by norm_num) hxoo.1.le hxoo.2.le hβ0
    decodingOrderTwo decodingOrderTwo 0 1 0 0).2
    (sinr_d2_01_lt_00 hg1 hg01 (ρt := 10) (by norm_num) hβ0 hβ1 hxoo.1 hxoo.2.le)
  have hx' : x ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * (10 : ℝ) *
      (1 - (0 : Fin 2 → Fin 2 → ℝ) 0 1))) 1 :=
    ⟨by dsimp only [g]; norm_num; linarith [hx.1], hx.2⟩
  have hlt1 := (dataRate_lt_dataRate_iff hg_nn (ρt := 10) (by norm_num) hxoo.1.le hxoo.2.le hβ0
    decodingOrderTwo decodingOrderTwo 1 0 1 1).2
    (sinr_d2_10_lt_11 hg1 hg01 (ρt := 10) (by norm_num) hβ0 zero_lt_one hx')
  have ha : (0 : ℝ) < 1 + 20 * x := by linarith [hxoo.1]
  have hb : (0 : ℝ) < 11 - 10 * x := by linarith [hxoo.2]
  have hs0 : secrecyRate g 10 x 0 decodingOrderTwo 0 =
      Real.logb 2 (((11 - 10 * x) * (20 * x + 1)) / 11) := by
    rw [secrecyRate_eq_sub_of_lt hlt0, otherDevice_zero, dataRate_def, dataRate_def,
      one_add_sinr_d2_00 hg1 hg01 (ρt := 10) (by norm_num) hxoo hβ0 hβ1,
      one_add_sinr_d2_01 hg1 hg01 (ρt := 10) (by norm_num) hxoo hβ0 hβ1]
    dsimp only [g]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    rw [show (0 * 2 * 10 + 1) + (2 - 0 * 2) * 10 * x = 1 + 20 * x by ring,
      show (1 - x) * 0 * 2 * 10 + 1 = 1 by ring, show (1 * 10 + 1 : ℝ) = 11 by norm_num,
      show (1 - x) * 1 * 10 + 1 = 11 - 10 * x by ring,
      logb_two_div_sub_div ha zero_lt_one (by norm_num) hb]; ring_nf
  have hs1 : secrecyRate g 10 x 0 decodingOrderTwo 1 =
      Real.logb 2 (((11 - 10 * x) * (20 * x + 1)) / 21) := by
    rw [secrecyRate_eq_sub_of_lt hlt1, otherDevice_one, dataRate_def, dataRate_def,
      one_add_sinr_d2_11 hg1 hg01 (ρt := 10) (by norm_num) hxoo hβ0 hβ1,
      one_add_sinr_d2_10 hg1 hg01 (ρt := 10) (by norm_num) hxoo hβ0 hβ1]
    dsimp only [g]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
    rw [show (1 * 10 + 1) + (0 - 1 : ℝ) * 1 * 10 * x = 11 - 10 * x by ring,
      show x * 0 * 1 * 10 + 1 = 1 by ring, show (2 * 10 + 1 : ℝ) = 21 by norm_num,
      show x * 2 * 10 + 1 = 20 * x + 1 by ring,
      logb_two_div_sub_div hb zero_lt_one (by norm_num) (by linarith)]; ring_nf
  have h20 : 0 < 20 * x + 1 := by linarith
  have hpos21 : 0 < ((11 - 10 * x) * (20 * x + 1)) / 21 := by positivity
  have hdiv_le : ((11 - 10 * x) * (20 * x + 1)) / 21 ≤
      ((11 - 10 * x) * (20 * x + 1)) / 11 :=
    div_le_div_of_nonneg_left (mul_pos hb h20).le (by norm_num) (by norm_num)
  rw [minSecrecyRate_def, min_eq_right, hs1]; rw [hs0, hs1]
  exact (Real.logb_le_logb (b := 2) (by norm_num) hpos21 (by positivity)).2 hdiv_le

/-- **Erratum witness (perfect-SIC boundary)**: at `g = ![2, 1]`, `ρt = 10`, and `β = 0`,
`21 / 40` lies in $(\alpha_{\min}, 1) = (1/20, 1)$, equals `optimalPowerAlloc g ρt β`, is the
strict unique global maximizer of $\min\{R^{[2]}_{s1}, R^{[2]}_{s2}\}$ on $(1/20, 1)$, is not a
root of `case4CubicPoly`, while the quadratic denominators in Equations `(17)` and `(19)` vanish
at `β = 0`. -/
theorem erratum_lemma2_perfect_sic_counterexample :
    let g : Fin 2 → ℝ := ![2, 1]
    let ρt : ℝ := 10
    let β : Fin 2 → Fin 2 → ℝ := 0
    (21 / 40 : ℝ) ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1 ∧
      optimalPowerAlloc g ρt β = 21 / 40 ∧
      (∀ α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1, α ≠ 21 / 40 →
        minSecrecyRate g ρt α β decodingOrderTwo <
          minSecrecyRate g ρt (21 / 40) β decodingOrderTwo) ∧
      (case4CubicPoly g ρt (β 1 0) (β 0 1)).eval (21 / 40) ≠ 0 ∧
      (β 0 1 * (β 0 1 - 1) * g 0 * g 1 * ρt = 0 ∧
        β 1 0 * (β 1 0 - 1) * g 0 * g 1 * ρt = 0) := by
  intro g ρt β
  have hg1 : 0 < g 1 := by norm_num [g]
  have hg01 : g 1 < g 0 := by norm_num [g]
  have hρ : 0 < ρt := by norm_num [ρt]
  have hβ0 : ∀ i j, 0 ≤ β i j := fun _ _ ↦ by norm_num [β]
  have hβ1 : ∀ i j, β i j ≤ 1 := fun _ _ ↦ by norm_num [β]
  have hβ01 : β 0 1 < 1 := by norm_num [β]
  have hαmin_eq : (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1)) = 1 / 20 := by
    norm_num [g, ρt, β]
  have hmem_ioo : (21 / 40 : ℝ) ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1 := by
    rw [hαmin_eq]; norm_num
  have hmax := optimalPowerAlloc_isMaxOn hg1 hg01 hρ hβ0 hβ1 hβ01 (by rw [hαmin_eq]; norm_num)
  have hopt_mem := optimalPowerAlloc_mem_feasiblePowerCandidates hg1 hg01 hρ hβ0 hβ1 hβ01
    (by rw [hαmin_eq]; norm_num)
  have hopt_ioo : optimalPowerAlloc g ρt β ∈
      Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1 :=
    ⟨(mem_feasiblePowerCandidates.1 hopt_mem).2.1, (mem_feasiblePowerCandidates.1 hopt_mem).2.2⟩
  have hstrict : ∀ α ∈ Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1, α ≠ 21 / 40 →
      minSecrecyRate g ρt α β decodingOrderTwo <
        minSecrecyRate g ρt (21 / 40) β decodingOrderTwo := by
    intro α hα hne
    have hα' : α ∈ Set.Ioo (1 / 20 : ℝ) 1 := hαmin_eq ▸ hα
    rw [erratum_minSecrecyRate_eq hα', erratum_minSecrecyRate_eq (by norm_num)]
    have hpos_α : 0 < ((11 - 10 * α) * (20 * α + 1)) / 21 := by
      have h1 : 0 < 11 - 10 * α := by linarith [hα'.2]
      have h2 : 0 < 20 * α + 1 := by linarith [hα'.1]
      positivity
    rw [Real.logb_lt_logb_iff (b := 2) (by norm_num) hpos_α (by norm_num)]
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
      show ((11 - 10 * (21 / 40 : ℝ)) * (20 * (21 / 40 : ℝ) + 1)) / 21 -
        ((11 - 10 * α) * (20 * α + 1)) / 21 = (200 / 21) * (α - 21 / 40) ^ 2 by ring]
  have hopt_eq : optimalPowerAlloc g ρt β = 21 / 40 := by
    by_contra hne
    have hlt := hstrict (optimalPowerAlloc g ρt β) hopt_ioo hne
    have hle : minSecrecyRate g ρt (21 / 40) β decodingOrderTwo ≤
        minSecrecyRate g ρt (optimalPowerAlloc g ρt β) β decodingOrderTwo := hmax hmem_ioo
    linarith
  refine ⟨hmem_ioo, hopt_eq, hstrict, ?_, ?_⟩
  · simp only [case4CubicPoly_eval, case4M1, case4M2, case4M3, case4M4, case4A1, case4B1, case4C1,
      case4D1, case4E1, case4F1, case4G1, case4H1, case4I1, g, ρt, β, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply]; norm_num
  · simp [β]

private lemma default_pathLoss_bounds :
    0 < pathLossMean 1 100 3 ∧ pathLossMean 1 100 3 < pathLossMean 1 50 3 := by
  simp only [pathLossMean_def]; constructor <;> norm_num

/-- Section V Figure 1 benchmark witness: for
$d_1 = 50$, $d_2 = 100$, $L_p = 1$, $e = 3$, $\rho_t = 60\text{ dB}$, $\beta_{11} = 0.5$, and
$\beta_{21} = \beta_{22} = \beta_{12} = 0.2$, $\mathbf{D}_2$ dominates every decoding order in
both per-device secrecy rate and minimum secrecy rate across all $\alpha \in [0, 1]$. -/
theorem section5_fig1_witness :
    let g : Fin 2 → ℝ := ![pathLossMean 1 50 3, pathLossMean 1 100 3]
    let ρt : ℝ := 10 ^ 6
    let β : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 1 / 2 else 1 / 5
    ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ D : DecodingOrder,
      (∀ n : Fin 2, secrecyRate g ρt α β D n ≤ secrecyRate g ρt α β decodingOrderTwo n) ∧
        minSecrecyRate g ρt α β D ≤ minSecrecyRate g ρt α β decodingOrderTwo := fun α hα D ↦
  minSecrecyRate_le_d2 default_pathLoss_bounds.1 default_pathLoss_bounds.2 (by norm_num)
    hα (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num) D

/-- Section V Figure 2 benchmark witness: for
$d_1 = 50$, $d_2 = 100$, $L_p = 1$, $e = 3$, and $\rho_t = 70\text{ dB}$, both imperfect SIC
($\beta_{ij} = 0.2$) and perfect SIC ($\beta = 0$) admit jointly secure global optima via
`optimalPowerAlloc`, with $\widehat{\alpha} = 87/160 > 1/2$ at $\beta = 0$. -/
theorem section5_fig2_witness :
    let g : Fin 2 → ℝ := ![pathLossMean 1 50 3, pathLossMean 1 100 3]
    let ρt : ℝ := 10 ^ 7
    let β : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 5
    IsJointlySecure g ρt (optimalPowerAlloc g ρt β) β decodingOrderTwo ∧
      0 < minSecrecyRate g ρt (optimalPowerAlloc g ρt β) β decodingOrderTwo ∧
      IsMaxOn (fun α ↦ minSecrecyRate g ρt α β decodingOrderTwo)
        (Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1)
        (optimalPowerAlloc g ρt β) ∧
      (optimalPowerAlloc g ρt 0 = 87 / 160 ∧ 1 / 2 < optimalPowerAlloc g ρt 0) := by
  intro g ρt β
  obtain ⟨hg1, hg01⟩ := default_pathLoss_bounds
  have hρ : 0 < ρt := by norm_num [ρt]
  have hβ0 : ∀ i j, 0 ≤ β i j := fun _ _ ↦ by norm_num [β]
  have hβ1 : ∀ i j, β i j ≤ 1 := fun _ _ ↦ by norm_num [β]
  have hβ01 : β 0 1 < 1 := by norm_num [β]
  have hαmin : (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1)) < 1 := by
    simp only [g, ρt, β, Matrix.cons_val_zero, Matrix.cons_val_one, pathLossMean_def]; norm_num
  have hmem := optimalPowerAlloc_mem_feasiblePowerCandidates hg1 hg01 hρ hβ0 hβ1 hβ01 hαmin
  have hioo : optimalPowerAlloc g ρt β ∈
      Set.Ioo ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1))) 1 :=
    ⟨(mem_feasiblePowerCandidates.1 hmem).2.1, (mem_feasiblePowerCandidates.1 hmem).2.2⟩
  have hpos_α := lt_trans (alphaMin_pos hg1 hg01 hρ hβ01) hioo.1
  have hmin_pos := minSecrecyRate_d2_pos_of_mem_Ioo hg1 hg01 hρ hβ0 hβ1 hβ01 hioo
  have hsec := (isJointlySecure_iff_minSecrecyRate_pos g ρt (optimalPowerAlloc g ρt β) β
    decodingOrderTwo).2 ⟨⟨hpos_α.le, hioo.2.le⟩, hmin_pos⟩
  have hmax := optimalPowerAlloc_isMaxOn hg1 hg01 hρ hβ0 hβ1 hβ01 hαmin
  let β₀ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  have hαmin0 : (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β₀ 0 1)) < 1 := by
    simp only [g, ρt, β₀, Matrix.cons_val_zero, Matrix.cons_val_one, pathLossMean_def]; norm_num
  have hmem0 := optimalPowerAlloc_mem_feasiblePowerCandidates hg1 hg01 hρ
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) zero_lt_one hαmin0
  set a0 := optimalPowerAlloc g ρt β₀
  obtain ⟨hioo0_l, hioo0_r⟩ : (7 / 80 : ℝ) < a0 ∧ a0 < 1 := by
    have h := (mem_feasiblePowerCandidates.1 hmem0).2
    rwa [show (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β₀ 0 1)) = 7 / 80 by
      simp only [g, ρt, β₀, Matrix.cons_val_zero, Matrix.cons_val_one, pathLossMean_def]
      norm_num] at h
  have hopt0_eq : a0 = 87 / 160 := by
    classical
    have hall0 := (mem_feasiblePowerCandidates.1 hmem0).1
    simp only [allPowerCandidates, ↓reduceIte, Finset.mem_union, Finset.mem_singleton] at hall0
    rcases hall0 with (h2 | h3) | h4
    · rw [h2]; simp only [alphaStar2Zero, g, ρt, Matrix.cons_val_zero, Matrix.cons_val_one,
        pathLossMean_def]; norm_num
    · rw [h3]; simp only [alphaStar3Zero, g, ρt, Matrix.cons_val_zero, Matrix.cons_val_one,
        pathLossMean_def]; norm_num
    · exfalso
      rw [case4Candidates, Multiset.mem_toFinset,
        Polynomial.mem_roots (case4CubicPoly_ne_zero hg1 hg01 hρ le_rfl 0),
        Polynomial.IsRoot.def] at h4
      rw [show (case4CubicPoly g ρt 0 0).eval a0 =
          -(56000 : ℝ) * (a0 + 1 / 80) * (a0 - 11 / 10) by
        simp only [case4CubicPoly_eval, case4M1, case4M2, case4M3, case4M4, case4A1, case4B1,
          case4C1, case4D1, case4E1, case4F1, case4G1, case4H1, case4I1, g, ρt,
          Matrix.cons_val_zero, Matrix.cons_val_one, pathLossMean_def]; norm_num; ring,
        mul_eq_zero, mul_eq_zero] at h4
      rcases h4 with (hzero | h1) | h2 <;> [norm_num at hzero; linarith; linarith]
  have hbeta_eq : β₀ = (0 : Fin 2 → Fin 2 → ℝ) := funext fun _ ↦ funext fun _ ↦ rfl
  have hopt0_eq' : optimalPowerAlloc g ρt 0 = 87 / 160 := by
    change a0 = 87 / 160 at hopt0_eq; rwa [← hbeta_eq]
  exact ⟨hsec, hmin_pos, hmax, hopt0_eq', by linarith⟩

/-- Section V Figure 5 benchmark property: under the
conventional decoding order $\mathbf{D}_1 = [2, 2; 1, 1]$, the weak device $U_2$ achieves zero
secrecy rate for every $\alpha \in [0, 1]$, so $\min\{R^{[1]}_{s1}, R^{[1]}_{s2}\} = 0$. -/
theorem section5_conventional_d1_zero_minSecrecyRate {g : Fin 2 → ℝ}
    (hg1 : 0 < g 1) (hg01 : g 1 < g 0) {ρt : ℝ} (hρ : 0 < ρt)
    {β : Fin 2 → Fin 2 → ℝ} (hβ0 : ∀ i j, 0 ≤ β i j) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, minSecrecyRate g ρt α β decodingOrderOne = 0 := by
  intro α hα; have hα0 := hα.1; have hg0 := lt_trans hg1 hg01
  have hg : ∀ m, 0 ≤ g m := fun m ↦ match m with | 0 => hg0.le | 1 => hg1.le
  have hsinr_le : sinr g ρt α β decodingOrderOne 1 1 ≤ sinr g ρt α β decodingOrderOne 1 0 := by
    rw [sinr_eq g hρ.ne', sinr_eq g hρ.ne']
    simp only [sigPowerCoeff_one, interfPowerCoeff_d1_11, interfPowerCoeff_d1_10]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) hρ.le) (sub_nonneg.mpr hg01.le),
      show (1 - α) * g 0 * ρt * (α * g 1 * ρt + 1) -
        (1 - α) * g 1 * ρt * (α * g 0 * ρt + 1) = (1 - α) * ρt * (g 0 - g 1) by ring]
  rw [minSecrecyRate_def, secrecyRate_eq_zero_of_sinr_le hg hρ hα0 hα.2 hβ0 hsinr_le]
  exact min_eq_right (secrecyRate_nonneg _ _ _ _ _ 0)

end InformationTheory.NOMA
