module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton Proskurnikov, and
   Zhanybai T. Zhusubaliyev, "Impulsive feedback control for dosing applications", arXiv:2311.06087
   (v1), https://arxiv.org/abs/2311.06087. Original paper copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Optimization.Control.TransferFunction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Three-Compartment Cascaded PK/PD Wiener Plant

This module formalizes the neuromuscular blockade pharmacokinetic/pharmacodynamic (PK/PD) Wiener
plant and its three-compartment cascaded state-space realization from Sections II–III (together with
the analytical Hill-function derivative and inverse formulas used in Sections IV–V) of Medvedev,
Proskurnikov, and Zhusubaliyev, *Impulsive feedback control for dosing applications*
(`arXiv:2311.06087v1`):

1. **Neuromuscular blockade PK transfer function and Hill PD nonlinearity**:
   `Papers.«arxiv-2311.06087».pkTransferFun`, `Papers.«arxiv-2311.06087».hillPD`,
   `Papers.«arxiv-2311.06087».hillPDDeriv`, and `Papers.«arxiv-2311.06087».hillPDInv`,
   establishing positivity, `[0, 100]` range bounds, continuity, strict antitonicity, exact Fréchet
   derivative on `(0, ∞)`, two-sided inverse identities between `[0, ∞)` and `(0, 100]`, and
   concentration-corridor equivalence.
2. **Three-compartment cascaded state-space realization**:
   `Papers.«arxiv-2311.06087».cascadeMatrix`, `Papers.«arxiv-2311.06087».cascadeInput`, and
   `Papers.«arxiv-2311.06087».cascadeOutput`, establishing vanishing direct feedthrough `C B = 0`,
   relative degree `3`, equivalence of the state-space transfer function `Matrix.sisoTransferFun`
   with `Papers.«arxiv-2311.06087».pkTransferFun`, the Metzler property and matrix-exponential
   orthant positivity, factored cubic characteristic polynomial and Hurwitz stability, closed-form
   matrix-exponential entries (diagonal and superdiagonal for arbitrary rates, subdiagonal for
   distinct rates), and the vector ODE derivative of `s ↦ e^{(s - t₀) A} v`.

## Main declarations

- `Papers.«arxiv-2311.06087».pkTransferFun`, `Papers.«arxiv-2311.06087».hillPD`,
  `Papers.«arxiv-2311.06087».hillPDDeriv`, `Papers.«arxiv-2311.06087».hillPDInv`,
  `Papers.«arxiv-2311.06087».strictAntiOn_hillPD`, `Papers.«arxiv-2311.06087».continuousOn_hillPD`,
  `Papers.«arxiv-2311.06087».hasDerivAt_hillPD`, `Papers.«arxiv-2311.06087».hillPDDeriv_neg`,
  `Papers.«arxiv-2311.06087».strictAntiOn_hillPDInv`,
  `Papers.«arxiv-2311.06087».hillPDInv_lt_hillPDInv`,
  `Papers.«arxiv-2311.06087».hillPD_hillPDInv`, `Papers.«arxiv-2311.06087».hillPDInv_hillPD`,
  `Papers.«arxiv-2311.06087».mem_Icc_hillPD_iff`.
- `Papers.«arxiv-2311.06087».cascadeMatrix`, `Papers.«arxiv-2311.06087».cascadeInput`,
  `Papers.«arxiv-2311.06087».cascadeOutput`,
  `Papers.«arxiv-2311.06087».dotProduct_cascadeOutput_cascadeInput`,
  `Papers.«arxiv-2311.06087».hasRelativeDegree_cascadeMatrix`,
  `Papers.«arxiv-2311.06087».sisoTransferFun_cascadeMatrix`,
  `Papers.«arxiv-2311.06087».sisoTransferFun_cascadeMatrix_eq_pkTransferFun`,
  `Papers.«arxiv-2311.06087».isMetzler_cascadeMatrix`,
  `Papers.«arxiv-2311.06087».isEntrywiseNonneg_exp_cascadeMatrix`,
  `Papers.«arxiv-2311.06087».charpoly_cascadeMatrix`,
  `Papers.«arxiv-2311.06087».isHurwitzStable_cascadeMatrix`,
  `Papers.«arxiv-2311.06087».exp_cascadeMatrix_zero_zero`,
  `Papers.«arxiv-2311.06087».exp_cascadeMatrix_one_one`,
  `Papers.«arxiv-2311.06087».exp_cascadeMatrix_two_two`,
  `Papers.«arxiv-2311.06087».exp_cascadeMatrix_one_zero`,
  `Papers.«arxiv-2311.06087».exp_cascadeMatrix_two_one`,
  `Papers.«arxiv-2311.06087».exp_cascadeMatrix_two_zero`,
  `Papers.«arxiv-2311.06087».hasDerivAt_exp_sub_mulVec`.

## Source correspondence

- Section II (`\label{sec:NMB}`, lines 94–113), Section IV Footnote 1 & line 251, and Section V
  line 395 of `ecc24.tex` (`arXiv:2311.06087v1`):
  - `\eqref{eq:lin_NMB}`, `\eqref{eq:nonlin_NMB}`, line 395, line 251 & Footnote 1:
    `Papers.«arxiv-2311.06087».pkTransferFun`, `Papers.«arxiv-2311.06087».hillPD`,
    `Papers.«arxiv-2311.06087».hillPDDeriv`, `Papers.«arxiv-2311.06087».hillPDInv`,
    `Papers.«arxiv-2311.06087».strictAntiOn_hillPD`,
    `Papers.«arxiv-2311.06087».continuousOn_hillPD`, `Papers.«arxiv-2311.06087».hasDerivAt_hillPD`,
    `Papers.«arxiv-2311.06087».hillPDDeriv_neg`, `Papers.«arxiv-2311.06087».strictAntiOn_hillPDInv`,
    `Papers.«arxiv-2311.06087».hillPDInv_lt_hillPDInv`,
    `Papers.«arxiv-2311.06087».hillPD_hillPDInv`, `Papers.«arxiv-2311.06087».hillPDInv_hillPD`,
    `Papers.«arxiv-2311.06087».mem_Icc_hillPD_iff`.
- Section III (lines 117–154) of `ecc24.tex` (`arXiv:2311.06087v1`):
  - `\eqref{eq:1}`, `\eqref{CBLB}`: `Papers.«arxiv-2311.06087».cascadeMatrix`,
    `Papers.«arxiv-2311.06087».cascadeInput`, `Papers.«arxiv-2311.06087».cascadeOutput`,
    `Papers.«arxiv-2311.06087».dotProduct_cascadeOutput_cascadeInput`,
    `Papers.«arxiv-2311.06087».hasRelativeDegree_cascadeMatrix`,
    `Papers.«arxiv-2311.06087».sisoTransferFun_cascadeMatrix`,
    `Papers.«arxiv-2311.06087».sisoTransferFun_cascadeMatrix_eq_pkTransferFun`,
    `Papers.«arxiv-2311.06087».isMetzler_cascadeMatrix`,
    `Papers.«arxiv-2311.06087».isEntrywiseNonneg_exp_cascadeMatrix`,
    `Papers.«arxiv-2311.06087».charpoly_cascadeMatrix`,
    `Papers.«arxiv-2311.06087».isHurwitzStable_cascadeMatrix`,
    `Papers.«arxiv-2311.06087».exp_cascadeMatrix_zero_zero`,
    `Papers.«arxiv-2311.06087».exp_cascadeMatrix_one_one`,
    `Papers.«arxiv-2311.06087».exp_cascadeMatrix_two_two`,
    `Papers.«arxiv-2311.06087».exp_cascadeMatrix_one_zero`,
    `Papers.«arxiv-2311.06087».exp_cascadeMatrix_two_one`,
    `Papers.«arxiv-2311.06087».exp_cascadeMatrix_two_zero`,
    `Papers.«arxiv-2311.06087».hasDerivAt_exp_sub_mulVec`.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Topology

namespace Papers.arxiv_2311_06087

/-! ### 1. Neuromuscular blockade PK transfer function and Hill PD nonlinearity -/

section PKPD

/-- Third-order pharmacokinetic transfer function
$W(s) = \frac{v_1 v_2 v_3 \alpha^3}{(s + v_1 \alpha)(s + v_2 \alpha)(s + v_3 \alpha)}$ of a
three-compartment cascaded linear model. -/
noncomputable def pkTransferFun (v₁ v₂ v₃ α s : ℝ) : ℝ :=
  (v₁ * v₂ * v₃ * α ^ 3) / ((s + v₁ * α) * (s + v₂ * α) * (s + v₃ * α))

/-- Definitional expansion of `Papers.«arxiv-2311.06087».pkTransferFun`. -/
theorem pkTransferFun_def (v₁ v₂ v₃ α s : ℝ) :
    pkTransferFun v₁ v₂ v₃ α s =
      (v₁ * v₂ * v₃ * α ^ 3) / ((s + v₁ * α) * (s + v₂ * α) * (s + v₃ * α)) := rfl

/-- Unit DC gain $W(0) = 1$ of `Papers.«arxiv-2311.06087».pkTransferFun` for nonzero compartment
parameters. -/
theorem pkTransferFun_zero {v₁ v₂ v₃ α : ℝ} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0)
    (hα : α ≠ 0) : pkTransferFun v₁ v₂ v₃ α 0 = 1 := by
  rw [pkTransferFun_def, zero_add, zero_add, zero_add]
  have hden : (v₁ * α) * (v₂ * α) * (v₃ * α) = v₁ * v₂ * v₃ * α ^ 3 := by ring
  rw [hden]
  exact div_self (mul_ne_zero (mul_ne_zero (mul_ne_zero hv₁ hv₂) hv₃) (pow_ne_zero 3 hα))

/-- Pharmacodynamic Hill function
$\varphi(\bar{y}) = \frac{100 C_{50}^\gamma}{C_{50}^\gamma + \bar{y}^\gamma}$ mapping effect-site
concentration $\bar{y}$ to percentage neuromuscular response. -/
noncomputable def hillPD (C₅₀ γ yBar : ℝ) : ℝ :=
  100 * C₅₀ ^ γ / (C₅₀ ^ γ + yBar ^ γ)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».hillPD`. -/
theorem hillPD_def (C₅₀ γ yBar : ℝ) :
    hillPD C₅₀ γ yBar = 100 * C₅₀ ^ γ / (C₅₀ ^ γ + yBar ^ γ) := rfl

/-- Derivative $\varphi'(\xi) = -\frac{\gamma \cdot 100 C_{50}^\gamma \xi^{\gamma - 1}}
{(C_{50}^\gamma + \xi^\gamma)^2}$ of the pharmacodynamic Hill function on $(0, \infty)$. -/
noncomputable def hillPDDeriv (C₅₀ γ ξ : ℝ) : ℝ :=
  -(γ * 100 * C₅₀ ^ γ * ξ ^ (γ - 1)) / (C₅₀ ^ γ + ξ ^ γ) ^ 2

/-- Definitional expansion of `Papers.«arxiv-2311.06087».hillPDDeriv`. -/
theorem hillPDDeriv_def (C₅₀ γ ξ : ℝ) :
    hillPDDeriv C₅₀ γ ξ = -(γ * 100 * C₅₀ ^ γ * ξ ^ (γ - 1)) / (C₅₀ ^ γ + ξ ^ γ) ^ 2 := rfl

/-- Inverse $\varphi^{-1}(y) = C_{50} \left(\frac{100 - y}{y}\right)^{1/\gamma}$ of the
pharmacodynamic Hill function on $(0, 100]$. -/
noncomputable def hillPDInv (C₅₀ γ y : ℝ) : ℝ :=
  C₅₀ * ((100 - y) / y) ^ (1 / γ)

/-- Definitional expansion of `Papers.«arxiv-2311.06087».hillPDInv`. -/
theorem hillPDInv_def (C₅₀ γ y : ℝ) :
    hillPDInv C₅₀ γ y = C₅₀ * ((100 - y) / y) ^ (1 / γ) := rfl

/-- At zero drug concentration $\bar{y} = 0$, the Hill output equals $100$. -/
theorem hillPD_zero {C₅₀ γ : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) :
    hillPD C₅₀ γ 0 = 100 := by
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  rw [hillPD_def, Real.zero_rpow hγ.ne', add_zero, mul_div_cancel_right₀ _ hCγ.ne']

/-- At half-effect concentration $\bar{y} = C_{50} > 0$, the Hill output equals $50$. -/
theorem hillPD_self {C₅₀ γ : ℝ} (hC : 0 < C₅₀) :
    hillPD C₅₀ γ C₅₀ = 50 := by
  have hCγ : (C₅₀ ^ γ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hC γ).ne'
  rw [hillPD_def, ← two_mul (C₅₀ ^ γ),
    show 100 * C₅₀ ^ γ / (2 * C₅₀ ^ γ) = (100 / 2) * (C₅₀ ^ γ / C₅₀ ^ γ) by ring, div_self hCγ]
  norm_num

/-- For $C_{50} > 0$ and $\bar{y} \ge 0$, `Papers.«arxiv-2311.06087».hillPD` is strictly positive.
-/
theorem hillPD_pos {C₅₀ γ yBar : ℝ} (hC : 0 < C₅₀) (hy : 0 ≤ yBar) :
    0 < hillPD C₅₀ γ yBar := by
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hyγ : 0 ≤ yBar ^ γ := Real.rpow_nonneg hy γ
  rw [hillPD_def]
  positivity

/-- For $C_{50} > 0$ and $\bar{y} \ge 0$, `Papers.«arxiv-2311.06087».hillPD` never exceeds $100$. -/
theorem hillPD_le_hundred {C₅₀ γ yBar : ℝ} (hC : 0 < C₅₀) (hy : 0 ≤ yBar) :
    hillPD C₅₀ γ yBar ≤ 100 := by
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hyγ : 0 ≤ yBar ^ γ := Real.rpow_nonneg hy γ
  rw [hillPD_def, div_le_iff₀ (by linarith)]
  linarith

/-- For $C_{50} > 0$ and $\bar{y} > 0$, `Papers.«arxiv-2311.06087».hillPD` is strictly below $100$.
-/
theorem hillPD_lt_hundred {C₅₀ γ yBar : ℝ} (hC : 0 < C₅₀) (hy : 0 < yBar) :
    hillPD C₅₀ γ yBar < 100 := by
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hyγ : 0 < yBar ^ γ := Real.rpow_pos_of_pos hy γ
  rw [hillPD_def, div_lt_iff₀ (by linarith)]
  linarith

/-- For $C_{50} > 0$ and $\gamma > 0$, `Papers.«arxiv-2311.06087».hillPD` is strictly decreasing on
$[0, \infty)$. -/
theorem strictAntiOn_hillPD {C₅₀ γ : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) :
    StrictAntiOn (hillPD C₅₀ γ) (Set.Ici 0) := by
  intro a ha b hb hab
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have haγ : 0 ≤ a ^ γ := Real.rpow_nonneg ha γ
  have hlt : a ^ γ < b ^ γ := Real.rpow_lt_rpow ha hab hγ
  rw [hillPD_def, hillPD_def]
  exact div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)

/-- For $C_{50} > 0$ and $\gamma > 0$, `Papers.«arxiv-2311.06087».hillPD` is continuous on $[0,
\infty)$. -/
theorem continuousOn_hillPD {C₅₀ γ : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) :
    ContinuousOn (hillPD C₅₀ γ) (Set.Ici 0) := by
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hden : ContinuousOn (fun yBar : ℝ ↦ C₅₀ ^ γ + yBar ^ γ) (Set.Ici 0) :=
    continuousOn_const.add (Real.continuous_rpow_const hγ.le).continuousOn
  exact continuousOn_const.div hden fun yBar hy ↦ by linarith [Real.rpow_nonneg hy γ]

/-- For $C_{50} > 0$ and $\xi > 0$, `Papers.«arxiv-2311.06087».hillPD` has derivative
`Papers.«arxiv-2311.06087».hillPDDeriv` at
$\xi$. -/
theorem hasDerivAt_hillPD {C₅₀ γ ξ : ℝ} (hC : 0 < C₅₀) (hξ : 0 < ξ) :
    HasDerivAt (hillPD C₅₀ γ) (hillPDDeriv C₅₀ γ ξ) ξ := by
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hξγ : 0 < ξ ^ γ := Real.rpow_pos_of_pos hξ γ
  have hden : HasDerivAt (fun x : ℝ ↦ C₅₀ ^ γ + x ^ γ) (γ * ξ ^ (γ - 1)) ξ :=
    (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hξ.ne')).const_add (C₅₀ ^ γ)
  have hquot : HasDerivAt (hillPD C₅₀ γ)
      ((0 * (C₅₀ ^ γ + ξ ^ γ) - 100 * C₅₀ ^ γ * (γ * ξ ^ (γ - 1))) /
        (C₅₀ ^ γ + ξ ^ γ) ^ 2) ξ :=
    (hasDerivAt_const ξ (100 * C₅₀ ^ γ)).div hden (by linarith)
  exact hquot.congr_deriv (by rw [hillPDDeriv_def]; ring)

/-- For $C_{50} > 0$, $\gamma > 0$, and $\xi > 0$, the Hill derivative
`Papers.«arxiv-2311.06087».hillPDDeriv` is
strictly negative. -/
theorem hillPDDeriv_neg {C₅₀ γ ξ : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) (hξ : 0 < ξ) :
    hillPDDeriv C₅₀ γ ξ < 0 := by
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hξ1 : 0 < ξ ^ (γ - 1) := Real.rpow_pos_of_pos hξ (γ - 1)
  have hξγ : 0 < ξ ^ γ := Real.rpow_pos_of_pos hξ γ
  rw [hillPDDeriv_def, neg_div]
  exact neg_lt_zero.mpr (div_pos (by positivity) (by positivity))

/-- At $y = 100$ with $\gamma > 0$, the inverse Hill function vanishes. -/
theorem hillPDInv_hundred {C₅₀ γ : ℝ} (hγ : 0 < γ) :
    hillPDInv C₅₀ γ 100 = 0 := by
  rw [hillPDInv_def, sub_self, zero_div, Real.zero_rpow (one_div_ne_zero hγ.ne'), mul_zero]

/-- For $C_{50} > 0$ and $y \in (0, 100]$, `Papers.«arxiv-2311.06087».hillPDInv` is nonnegative. -/
theorem hillPDInv_nonneg {C₅₀ γ y : ℝ} (hC : 0 < C₅₀) (hy0 : 0 < y) (hy100 : y ≤ 100) :
    0 ≤ hillPDInv C₅₀ γ y := by
  rw [hillPDInv_def]
  exact mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg (by linarith) hy0.le) (1 / γ))

/-- For $C_{50} > 0$ and $y \in (0, 100)$, `Papers.«arxiv-2311.06087».hillPDInv` is strictly
positive. -/
theorem hillPDInv_pos {C₅₀ γ y : ℝ} (hC : 0 < C₅₀) (hy0 : 0 < y) (hy100 : y < 100) :
    0 < hillPDInv C₅₀ γ y := by
  rw [hillPDInv_def]
  exact mul_pos hC (Real.rpow_pos_of_pos (div_pos (by linarith) hy0) (1 / γ))

/-- For $C_{50} > 0$ and $\gamma > 0$, `Papers.«arxiv-2311.06087».hillPDInv` is strictly decreasing
on $(0, 100]$. -/
theorem strictAntiOn_hillPDInv {C₅₀ γ : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) :
    StrictAntiOn (hillPDInv C₅₀ γ) (Set.Ioc 0 100) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hratio_nonneg : 0 ≤ (100 - y₂) / y₂ := div_nonneg (by linarith [hy₂.2]) hy₂.1.le
  have hratio_lt : (100 - y₂) / y₂ < (100 - y₁) / y₁ := by
    rw [sub_div, div_self hy₂.1.ne', sub_div, div_self hy₁.1.ne']
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 100) hy₁.1 hlt]
  rw [hillPDInv_def, hillPDInv_def]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow hratio_nonneg hratio_lt (one_div_pos.mpr hγ)) hC

/-- Order-reversing property of `Papers.«arxiv-2311.06087».hillPDInv` on output corridors
$0 < y_{\min} < y_{\max} \le 100$: $\varphi^{-1}(y_{\max}) < \varphi^{-1}(y_{\min})$. -/
theorem hillPDInv_lt_hillPDInv {C₅₀ γ y_min y_max : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ)
    (hmin : 0 < y_min) (hlt : y_min < y_max) (hmax : y_max ≤ 100) :
    hillPDInv C₅₀ γ y_max < hillPDInv C₅₀ γ y_min :=
  strictAntiOn_hillPDInv hC hγ ⟨hmin, hlt.le.trans hmax⟩ ⟨hmin.trans hlt, hmax⟩ hlt

/-- Right-inverse identity $\varphi(\varphi^{-1}(y)) = y$ for $y \in (0, 100]$. -/
theorem hillPD_hillPDInv {C₅₀ γ y : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) (hy : y ∈ Set.Ioc 0 100) :
    hillPD C₅₀ γ (hillPDInv C₅₀ γ y) = y := by
  have hCγ : (C₅₀ ^ γ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hC γ).ne'
  have hratio : 0 ≤ (100 - y) / y := div_nonneg (by linarith [hy.2]) hy.1.le
  have hpow : (hillPDInv C₅₀ γ y) ^ γ = C₅₀ ^ γ * ((100 - y) / y) := by
    rw [hillPDInv_def, Real.mul_rpow hC.le (Real.rpow_nonneg hratio _),
      ← Real.rpow_mul hratio, one_div_mul_cancel hγ.ne', Real.rpow_one]
  have hy0 : y ≠ 0 := hy.1.ne'
  rw [hillPD_def, hpow]
  field_simp
  ring

/-- Left-inverse identity $\varphi^{-1}(\varphi(\bar{y})) = \bar{y}$ for $\bar{y} \ge 0$. -/
theorem hillPDInv_hillPD {C₅₀ γ yBar : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) (hy : 0 ≤ yBar) :
    hillPDInv C₅₀ γ (hillPD C₅₀ γ yBar) = yBar := by
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hyγ : 0 ≤ yBar ^ γ := Real.rpow_nonneg hy γ
  have hsum : (C₅₀ ^ γ + yBar ^ γ : ℝ) ≠ 0 := by linarith
  have hCγ0 : (C₅₀ ^ γ : ℝ) ≠ 0 := hCγ.ne'
  have hratio : (100 - hillPD C₅₀ γ yBar) / hillPD C₅₀ γ yBar = (yBar / C₅₀) ^ γ := by
    rw [hillPD_def, Real.div_rpow hy hC.le γ]
    field_simp
    ring
  rw [hillPDInv_def, hratio, ← Real.rpow_mul (div_nonneg hy hC.le),
    mul_one_div_cancel hγ.ne', Real.rpow_one, mul_div_cancel₀ _ hC.ne']

/-- Upper-bound equivalence $\varphi(\bar{y}) \le y \iff \varphi^{-1}(y) \le \bar{y}$ for
$\bar{y} \ge 0$ and $y \in (0, 100]$. -/
theorem hillPD_le_iff {C₅₀ γ yBar y : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) (hyBar : 0 ≤ yBar)
    (hy : y ∈ Set.Ioc 0 100) :
    hillPD C₅₀ γ yBar ≤ y ↔ hillPDInv C₅₀ γ y ≤ yBar := by
  conv_lhs => rw [← hillPD_hillPDInv hC hγ hy]
  exact (strictAntiOn_hillPD hC hγ).le_iff_ge hyBar (hillPDInv_nonneg hC hy.1 hy.2)

/-- Lower-bound equivalence $y \le \varphi(\bar{y}) \iff \bar{y} \le \varphi^{-1}(y)$ for
$\bar{y} \ge 0$ and $y \in (0, 100]$. -/
theorem le_hillPD_iff {C₅₀ γ yBar y : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) (hyBar : 0 ≤ yBar)
    (hy : y ∈ Set.Ioc 0 100) :
    y ≤ hillPD C₅₀ γ yBar ↔ yBar ≤ hillPDInv C₅₀ γ y := by
  conv_lhs => rw [← hillPD_hillPDInv hC hγ hy]
  exact (strictAntiOn_hillPD hC hγ).le_iff_ge (hillPDInv_nonneg hC hy.1 hy.2) hyBar

/-- Output-corridor equivalence for `Papers.«arxiv-2311.06087».hillPD`: for $\bar{y} \ge 0$ and
$0 < y_{\min} \le y_{\max} \le 100$, $\varphi(\bar{y}) \in [y_{\min}, y_{\max}]$ if and only if
$\bar{y} \in [\varphi^{-1}(y_{\max}), \varphi^{-1}(y_{\min})]$. -/
theorem mem_Icc_hillPD_iff {C₅₀ γ yBar y_min y_max : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ)
    (hyBar : 0 ≤ yBar) (hmin : 0 < y_min) (hle : y_min ≤ y_max) (hmax : y_max ≤ 100) :
    hillPD C₅₀ γ yBar ∈ Set.Icc y_min y_max ↔
      yBar ∈ Set.Icc (hillPDInv C₅₀ γ y_max) (hillPDInv C₅₀ γ y_min) := by
  rw [Set.mem_Icc, Set.mem_Icc, le_hillPD_iff hC hγ hyBar ⟨hmin, hle.trans hmax⟩,
    hillPD_le_iff hC hγ hyBar ⟨lt_of_lt_of_le hmin hle, hmax⟩, and_comm]

end PKPD

/-! ### 2. Three-compartment cascaded state-space realization -/

section CascadeRealization

/-- Three-compartment cascaded pharmacokinetic state matrix with diagonal clearance rates
$(-a_1, -a_2, -a_3)$ and inter-compartment transfer gains $(g_1, g_2)$. -/
def cascadeMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -a₁ | 1, 0 => g₁ | 1, 1 => -a₂ | 2, 1 => g₂ | 2, 2 => -a₃ | _, _ => 0

/-- Definitional expansion of `Papers.«arxiv-2311.06087».cascadeMatrix`. -/
theorem cascadeMatrix_def (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    cascadeMatrix a₁ a₂ a₃ g₁ g₂ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -a₁ | 1, 0 => g₁ | 1, 1 => -a₂ | 2, 1 => g₂ | 2, 2 => -a₃ | _, _ => 0 := rfl

@[simp, grind =] lemma cascadeMatrix_zero_zero (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    cascadeMatrix a₁ a₂ a₃ g₁ g₂ 0 0 = -a₁ := rfl
@[simp, grind =] lemma cascadeMatrix_zero_one (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    cascadeMatrix a₁ a₂ a₃ g₁ g₂ 0 1 = 0 := rfl
@[simp, grind =] lemma cascadeMatrix_zero_two (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    cascadeMatrix a₁ a₂ a₃ g₁ g₂ 0 2 = 0 := rfl
@[simp, grind =] lemma cascadeMatrix_one_zero (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    cascadeMatrix a₁ a₂ a₃ g₁ g₂ 1 0 = g₁ := rfl
@[simp, grind =] lemma cascadeMatrix_one_one (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    cascadeMatrix a₁ a₂ a₃ g₁ g₂ 1 1 = -a₂ := rfl
@[simp, grind =] lemma cascadeMatrix_one_two (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    cascadeMatrix a₁ a₂ a₃ g₁ g₂ 1 2 = 0 := rfl
@[simp, grind =] lemma cascadeMatrix_two_zero (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    cascadeMatrix a₁ a₂ a₃ g₁ g₂ 2 0 = 0 := rfl
@[simp, grind =] lemma cascadeMatrix_two_one (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    cascadeMatrix a₁ a₂ a₃ g₁ g₂ 2 1 = g₂ := rfl
@[simp, grind =] lemma cascadeMatrix_two_two (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    cascadeMatrix a₁ a₂ a₃ g₁ g₂ 2 2 = -a₃ := rfl

/-- Input vector $B = [1, 0, 0]^\top$ injecting bolus doses into the first compartment. -/
def cascadeInput : Fin 3 → ℝ := ![1, 0, 0]

/-- Definitional expansion of `Papers.«arxiv-2311.06087».cascadeInput`. -/
theorem cascadeInput_def : cascadeInput = ![1, 0, 0] := rfl

@[simp, grind =] lemma cascadeInput_zero : cascadeInput 0 = 1 := rfl
@[simp, grind =] lemma cascadeInput_one : cascadeInput 1 = 0 := rfl
@[simp, grind =] lemma cascadeInput_two : cascadeInput 2 = 0 := rfl

/-- Output vector $C = [0, 0, 1]$ extracting the third-compartment concentration. -/
def cascadeOutput : Fin 3 → ℝ := ![0, 0, 1]

/-- Definitional expansion of `Papers.«arxiv-2311.06087».cascadeOutput`. -/
theorem cascadeOutput_def : cascadeOutput = ![0, 0, 1] := rfl

@[simp, grind =] lemma cascadeOutput_zero : cascadeOutput 0 = 0 := rfl
@[simp, grind =] lemma cascadeOutput_one : cascadeOutput 1 = 0 := rfl
@[simp, grind =] lemma cascadeOutput_two : cascadeOutput 2 = 1 := rfl

@[simp, grind =]
lemma dotProduct_cascadeOutput (v : Fin 3 → ℝ) : dotProduct cascadeOutput v = v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Direct-feedthrough orthogonality $C B = 0$ ensuring that instantaneous bolus doses into the
first compartment do not jump the third-compartment output. -/
theorem dotProduct_cascadeOutput_cascadeInput :
    dotProduct cascadeOutput cascadeInput = 0 := by simp

private lemma markovParam_cascadeMatrix_zero (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    Matrix.markovParam (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput 0 = 0 := by
  rw [Matrix.markovParam_zero]; exact dotProduct_cascadeOutput_cascadeInput

private lemma markovParam_cascadeMatrix_one (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    Matrix.markovParam (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput 1 = 0 := by
  rw [Matrix.markovParam_one]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma markovParam_cascadeMatrix_two (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    Matrix.markovParam (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput 2 = g₁ * g₂ := by
  rw [Matrix.markovParam_def, sq, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Whenever $g_1 g_2 \ne 0$, the three-compartment cascaded triple
`(cascadeMatrix a₁ a₂ a₃ g₁ g₂, cascadeInput, cascadeOutput)` has relative degree $3$. -/
theorem hasRelativeDegree_cascadeMatrix {a₁ a₂ a₃ g₁ g₂ : ℝ} (hg : g₁ * g₂ ≠ 0) :
    Matrix.HasRelativeDegree (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput 3 := by
  rw [Matrix.hasRelativeDegree_iff]
  refine ⟨by omega, fun k hk ↦ ?_, ?_⟩
  · interval_cases k
    · exact markovParam_cascadeMatrix_zero a₁ a₂ a₃ g₁ g₂
    · exact markovParam_cascadeMatrix_one a₁ a₂ a₃ g₁ g₂
  · simpa [markovParam_cascadeMatrix_two] using hg

/-- Factored cubic characteristic polynomial
$\det(X I - A) = (X + a_1)(X + a_2)(X + a_3)$ of `Papers.«arxiv-2311.06087».cascadeMatrix`. -/
theorem charpoly_cascadeMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    (cascadeMatrix a₁ a₂ a₃ g₁ g₂).charpoly =
      (X + C a₁) * (X + C a₂) * (X + C a₃) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [cascadeMatrix_zero_zero, cascadeMatrix_zero_one, cascadeMatrix_zero_two,
    cascadeMatrix_one_zero, cascadeMatrix_one_one, cascadeMatrix_one_two,
    cascadeMatrix_two_zero, cascadeMatrix_two_one, cascadeMatrix_two_two,
    map_add, map_sub, map_neg, map_mul, map_zero]
  ring

private lemma sisoNumerPoly_cascadeMatrix (a₁ a₂ a₃ g₁ g₂ : ℝ) :
    Matrix.sisoNumerPoly (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput =
      C (g₁ * g₂) := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  ext m
  rcases le_or_gt 3 m with hm | hm
  · rw [Matrix.coeff_sisoNumerPoly_eq_zero_of_card_le A cascadeInput cascadeOutput (by simpa),
      Polynomial.coeff_C_of_ne_zero (by omega)]
  · interval_cases m
    · have h0 := Matrix.coeff_sisoNumerPoly_card_sub_one_sub A cascadeInput cascadeOutput
        (k := 2) (by simp)
      rw [Fintype.card_fin, show 3 - 1 - 2 = 0 by rfl, Finset.sum_range_succ,
        Finset.sum_range_one] at h0
      rw [h0, Polynomial.coeff_C_zero, markovParam_cascadeMatrix_zero,
        markovParam_cascadeMatrix_one, markovParam_cascadeMatrix_two]
      ring
    · have h1 := Matrix.coeff_sisoNumerPoly_card_sub_one_sub A cascadeInput cascadeOutput
        (k := 1) (by simp)
      rw [Fintype.card_fin, show 3 - 1 - 1 = 1 by rfl, Finset.sum_range_one] at h1
      rw [h1, Polynomial.coeff_C_of_ne_zero one_ne_zero, markovParam_cascadeMatrix_zero,
        markovParam_cascadeMatrix_one]
      ring
    · have h2 := Matrix.coeff_sisoNumerPoly_card_sub_one_sub A cascadeInput cascadeOutput
        (k := 0) (by simp)
      rw [Fintype.card_fin, show 3 - 1 - 0 = 2 by rfl, Finset.sum_range_zero] at h2
      rw [h2, Polynomial.coeff_C_of_ne_zero (by decide), markovParam_cascadeMatrix_zero, add_zero]

/-- Rational formula $C (s I - A)^{-1} B = \frac{g_1 g_2}{(s + a_1)(s + a_2)(s + a_3)}$ for the
SISO transfer function of `Papers.«arxiv-2311.06087».cascadeMatrix` away from its poles $-a_1, -a_2,
-a_3$. -/
theorem sisoTransferFun_cascadeMatrix {a₁ a₂ a₃ g₁ g₂ s : ℝ}
    (hs₁ : s + a₁ ≠ 0) (hs₂ : s + a₂ ≠ 0) (hs₃ : s + a₃ ≠ 0) :
    Matrix.sisoTransferFun (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput s =
      (g₁ * g₂) / ((s + a₁) * (s + a₂) * (s + a₃)) := by
  have hden_eval : (Matrix.sisoDenomPoly (cascadeMatrix a₁ a₂ a₃ g₁ g₂)).eval s =
      (s + a₁) * (s + a₂) * (s + a₃) := by
    rw [Matrix.sisoDenomPoly_def, charpoly_cascadeMatrix]; simp
  have hden_ne : (Matrix.sisoDenomPoly (cascadeMatrix a₁ a₂ a₃ g₁ g₂)).eval s ≠ 0 := by
    rw [hden_eval]; exact mul_ne_zero (mul_ne_zero hs₁ hs₂) hs₃
  rw [Matrix.sisoTransferFun_eq_div _ _ _ hden_ne, hden_eval, sisoNumerPoly_cascadeMatrix,
    Polynomial.eval_C]

/-- Exact realization identity matching the SISO transfer function of
`Papers.«arxiv-2311.06087».cascadeMatrix` to
`Papers.«arxiv-2311.06087».pkTransferFun` when $a_i = v_i \alpha$ and $g_1 g_2 = v_1 v_2 v_3
\alpha^3$. -/
theorem sisoTransferFun_cascadeMatrix_eq_pkTransferFun {a₁ a₂ a₃ g₁ g₂ v₁ v₂ v₃ α s : ℝ}
    (ha₁ : a₁ = v₁ * α) (ha₂ : a₂ = v₂ * α) (ha₃ : a₃ = v₃ * α)
    (hg : g₁ * g₂ = v₁ * v₂ * v₃ * α ^ 3)
    (hs₁ : s + v₁ * α ≠ 0) (hs₂ : s + v₂ * α ≠ 0) (hs₃ : s + v₃ * α ≠ 0) :
    Matrix.sisoTransferFun (cascadeMatrix a₁ a₂ a₃ g₁ g₂) cascadeInput cascadeOutput s =
      pkTransferFun v₁ v₂ v₃ α s := by
  subst ha₁ ha₂ ha₃
  rw [sisoTransferFun_cascadeMatrix hs₁ hs₂ hs₃, pkTransferFun_def, hg]

/-- For nonnegative inter-compartment gains $g_1, g_2 \ge 0$,
`Papers.«arxiv-2311.06087».cascadeMatrix` is Metzler.
-/
theorem isMetzler_cascadeMatrix {a₁ a₂ a₃ g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) :
    (cascadeMatrix a₁ a₂ a₃ g₁ g₂).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- For $g_1, g_2 \ge 0$ and $t \ge 0$, the matrix exponential $e^{t A}$ of
`Papers.«arxiv-2311.06087».cascadeMatrix` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_exp_cascadeMatrix {a₁ a₂ a₃ g₁ g₂ t : ℝ}
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (ht : 0 ≤ t) :
    (NormedSpace.exp (t • cascadeMatrix a₁ a₂ a₃ g₁ g₂)).IsEntrywiseNonneg :=
  (Matrix.isMetzler_iff_forall_exp_nonneg _).mp (isMetzler_cascadeMatrix hg₁ hg₂) t ht

/-- For strictly positive clearance rates $a_1, a_2, a_3 > 0$,
`Papers.«arxiv-2311.06087».cascadeMatrix` is Hurwitz
stable. -/
theorem isHurwitzStable_cascadeMatrix {a₁ a₂ a₃ g₁ g₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) :
    (cascadeMatrix a₁ a₂ a₃ g₁ g₂).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_cascadeMatrix] at hz
  simp only [map_mul, map_add, aeval_X, aeval_C] at hz
  rcases mul_eq_zero.mp hz with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · simpa [eq_neg_of_add_eq_zero_left h1] using ha₁
    · simpa [eq_neg_of_add_eq_zero_left h2] using ha₂
  · simpa [eq_neg_of_add_eq_zero_left h3] using ha₃

private lemma eq_of_hasDerivAt_linear (u v f : ℝ → ℝ) (a : ℝ)
    (hu : ∀ t, HasDerivAt u (-a * u t + f t) t)
    (hv : ∀ t, HasDerivAt v (-a * v t + f t) t)
    (h0 : u 0 = v 0) (t : ℝ) : u t = v t := by
  let w : ℝ → ℝ := fun s ↦ Real.exp (a * s) * (u s - v s)
  have hw : ∀ s, HasDerivAt w 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (a * r)) (Real.exp (a * s) * a) s := by
      simpa using ((hasDerivAt_id s).const_mul a).exp
    exact (hexp.mul ((hu s).sub (hv s))).congr_deriv (by dsimp only [Pi.sub_apply]; ring)
  have hconst : w t = w 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw s).differentiableAt) (fun s ↦ (hw s).deriv) t 0
  have hw0 : w 0 = 0 := by simp [w, h0]
  rw [hw0] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left (Real.exp_ne_zero (a * t)))

private lemma hasDerivAt_neg_mul_exp (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t) + 0) t := by
  have hlin : HasDerivAt (fun s ↦ -a * s) (-a) t := by
    simpa using (hasDerivAt_id t).const_mul (-a)
  exact hlin.exp.congr_deriv (by ring)

/-- The `(0, 2)` superdiagonal entry of $e^{t A}$ vanishes for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem exp_cascadeMatrix_zero_two (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    NormedSpace.exp (t • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 0 2 = 0 := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  refine eq_of_hasDerivAt_linear (fun s ↦ NormedSpace.exp (s • A) 0 2) (fun _ ↦ 0) (fun _ ↦ 0) a₃
    (fun s ↦ ?_) (fun s ↦ (hasDerivAt_const s (0 : ℝ)).congr_deriv (by ring)) (by simp) t
  exact (Matrix.hasDerivAt_exp_smul_const_apply A s 0 2).congr_deriv
    (by simp [A, Matrix.mul_apply, Fin.sum_univ_three]; ring)

/-- The `(1, 2)` superdiagonal entry of $e^{t A}$ vanishes for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem exp_cascadeMatrix_one_two (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    NormedSpace.exp (t • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 1 2 = 0 := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  refine eq_of_hasDerivAt_linear (fun s ↦ NormedSpace.exp (s • A) 1 2) (fun _ ↦ 0) (fun _ ↦ 0) a₃
    (fun s ↦ ?_) (fun s ↦ (hasDerivAt_const s (0 : ℝ)).congr_deriv (by ring)) (by simp) t
  exact (Matrix.hasDerivAt_exp_smul_const_apply A s 1 2).congr_deriv
    (by simp [A, Matrix.mul_apply, Fin.sum_univ_three]; ring)

/-- The `(2, 2)` diagonal entry of $e^{t A}$ equals $e^{-a_3 t}$ for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem exp_cascadeMatrix_two_two (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    NormedSpace.exp (t • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 2 2 = Real.exp (-a₃ * t) := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  refine eq_of_hasDerivAt_linear (fun s ↦ NormedSpace.exp (s • A) 2 2)
    (fun s ↦ Real.exp (-a₃ * s)) (fun _ ↦ 0) a₃ (fun s ↦ ?_) (hasDerivAt_neg_mul_exp a₃)
    (by simp) t
  exact (Matrix.hasDerivAt_exp_smul_const_apply A s 2 2).congr_deriv
    (by simp [A, Matrix.mul_apply, Fin.sum_univ_three]; ring)

/-- The `(0, 1)` superdiagonal entry of $e^{t A}$ vanishes for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem exp_cascadeMatrix_zero_one (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    NormedSpace.exp (t • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 0 1 = 0 := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  refine eq_of_hasDerivAt_linear (fun s ↦ NormedSpace.exp (s • A) 0 1) (fun _ ↦ 0) (fun _ ↦ 0) a₂
    (fun s ↦ ?_) (fun s ↦ (hasDerivAt_const s (0 : ℝ)).congr_deriv (by ring)) (by simp) t
  refine (Matrix.hasDerivAt_exp_smul_const_apply A s 0 1).congr_deriv ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three, exp_cascadeMatrix_zero_two]
  simp [A]; ring

/-- The `(1, 1)` diagonal entry of $e^{t A}$ equals $e^{-a_2 t}$ for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem exp_cascadeMatrix_one_one (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    NormedSpace.exp (t • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 1 1 = Real.exp (-a₂ * t) := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  refine eq_of_hasDerivAt_linear (fun s ↦ NormedSpace.exp (s • A) 1 1)
    (fun s ↦ Real.exp (-a₂ * s)) (fun _ ↦ 0) a₂ (fun s ↦ ?_) (hasDerivAt_neg_mul_exp a₂)
    (by simp) t
  refine (Matrix.hasDerivAt_exp_smul_const_apply A s 1 1).congr_deriv ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three, exp_cascadeMatrix_one_two]
  simp [A]; ring

/-- The `(0, 0)` diagonal entry of $e^{t A}$ equals $e^{-a_1 t}$ for all $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem exp_cascadeMatrix_zero_zero (a₁ a₂ a₃ g₁ g₂ t : ℝ) :
    NormedSpace.exp (t • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 0 0 = Real.exp (-a₁ * t) := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  refine eq_of_hasDerivAt_linear (fun s ↦ NormedSpace.exp (s • A) 0 0)
    (fun s ↦ Real.exp (-a₁ * s)) (fun _ ↦ 0) a₁ (fun s ↦ ?_) (hasDerivAt_neg_mul_exp a₁)
    (by simp) t
  refine (Matrix.hasDerivAt_exp_smul_const_apply A s 0 0).congr_deriv ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three, exp_cascadeMatrix_zero_one, exp_cascadeMatrix_zero_two]
  simp [A]; ring

private lemma hasDerivAt_subdiag_formula {a b g : ℝ} (hab : a ≠ b) (s : ℝ) :
    HasDerivAt (fun r ↦ g * (Real.exp (-a * r) - Real.exp (-b * r)) / (b - a))
      (-a * (g * (Real.exp (-a * s) - Real.exp (-b * s)) / (b - a)) + g * Real.exp (-b * s)) s := by
  have ha : HasDerivAt (fun r ↦ Real.exp (-a * r)) (-a * Real.exp (-a * s)) s := by
    simpa using hasDerivAt_neg_mul_exp a s
  have hb : HasDerivAt (fun r ↦ Real.exp (-b * r)) (-b * Real.exp (-b * s)) s := by
    simpa using hasDerivAt_neg_mul_exp b s
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  exact (((ha.sub hb).const_mul g).div_const (b - a)).congr_deriv (by field_simp; ring)

/-- Exact `(2, 1)` subdiagonal entry $g_2 \frac{e^{-a_2 t} - e^{-a_3 t}}{a_3 - a_2}$ of $e^{t A}$
when $a_2 \ne a_3$. -/
theorem exp_cascadeMatrix_two_one {a₁ a₂ a₃ g₁ g₂ : ℝ} (h₂₃ : a₂ ≠ a₃) (t : ℝ) :
    NormedSpace.exp (t • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 2 1 =
      g₂ * (Real.exp (-a₂ * t) - Real.exp (-a₃ * t)) / (a₃ - a₂) := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  refine eq_of_hasDerivAt_linear (fun s ↦ NormedSpace.exp (s • A) 2 1)
    (fun s ↦ g₂ * (Real.exp (-a₂ * s) - Real.exp (-a₃ * s)) / (a₃ - a₂))
    (fun s ↦ g₂ * Real.exp (-a₃ * s)) a₂ (fun s ↦ ?_) (hasDerivAt_subdiag_formula h₂₃)
    (by simp) t
  refine (Matrix.hasDerivAt_exp_smul_const_apply A s 2 1).congr_deriv ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three, exp_cascadeMatrix_two_two]
  simp [A]; ring

/-- Exact `(1, 0)` subdiagonal entry $g_1 \frac{e^{-a_1 t} - e^{-a_2 t}}{a_2 - a_1}$ of $e^{t A}$
when $a_1 \ne a_2$. -/
theorem exp_cascadeMatrix_one_zero {a₁ a₂ a₃ g₁ g₂ : ℝ} (h₁₂ : a₁ ≠ a₂) (t : ℝ) :
    NormedSpace.exp (t • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 1 0 =
      g₁ * (Real.exp (-a₁ * t) - Real.exp (-a₂ * t)) / (a₂ - a₁) := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  refine eq_of_hasDerivAt_linear (fun s ↦ NormedSpace.exp (s • A) 1 0)
    (fun s ↦ g₁ * (Real.exp (-a₁ * s) - Real.exp (-a₂ * s)) / (a₂ - a₁))
    (fun s ↦ g₁ * Real.exp (-a₂ * s)) a₁ (fun s ↦ ?_) (hasDerivAt_subdiag_formula h₁₂)
    (by simp) t
  refine (Matrix.hasDerivAt_exp_smul_const_apply A s 1 0).congr_deriv ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three, exp_cascadeMatrix_one_one, exp_cascadeMatrix_one_two]
  simp [A]; ring

/-- Exact `(2, 0)` corner entry of $e^{t A}$ as a three-exponential partial-fraction sum when
$a_1, a_2, a_3$ are pairwise distinct. -/
theorem exp_cascadeMatrix_two_zero {a₁ a₂ a₃ g₁ g₂ : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃) (h₁₃ : a₁ ≠ a₃) (t : ℝ) :
    NormedSpace.exp (t • cascadeMatrix a₁ a₂ a₃ g₁ g₂) 2 0 =
      g₁ * g₂ * (Real.exp (-a₁ * t) / ((a₂ - a₁) * (a₃ - a₁)) +
        Real.exp (-a₂ * t) / ((a₁ - a₂) * (a₃ - a₂)) +
        Real.exp (-a₃ * t) / ((a₁ - a₃) * (a₂ - a₃))) := by
  set A := cascadeMatrix a₁ a₂ a₃ g₁ g₂
  have h21 : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  have h12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr h₁₂
  have h31 : a₃ - a₁ ≠ 0 := sub_ne_zero.mpr h₁₃.symm
  have h13 : a₁ - a₃ ≠ 0 := sub_ne_zero.mpr h₁₃
  have h32 : a₃ - a₂ ≠ 0 := sub_ne_zero.mpr h₂₃.symm
  have h23 : a₂ - a₃ ≠ 0 := sub_ne_zero.mpr h₂₃
  refine eq_of_hasDerivAt_linear (fun s ↦ NormedSpace.exp (s • A) 2 0)
    (fun s ↦ g₁ * g₂ * (Real.exp (-a₁ * s) / ((a₂ - a₁) * (a₃ - a₁)) +
      Real.exp (-a₂ * s) / ((a₁ - a₂) * (a₃ - a₂)) +
      Real.exp (-a₃ * s) / ((a₁ - a₃) * (a₂ - a₃))))
    (fun s ↦ g₁ * (g₂ * (Real.exp (-a₂ * s) - Real.exp (-a₃ * s)) / (a₃ - a₂)))
    a₁ (fun s ↦ ?_) (fun s ↦ ?_) ?_ t
  · refine (Matrix.hasDerivAt_exp_smul_const_apply A s 2 0).congr_deriv ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three, exp_cascadeMatrix_two_one h₂₃,
      exp_cascadeMatrix_two_two]
    simp [A]; ring
  · have hd1 : HasDerivAt (fun r ↦ Real.exp (-a₁ * r) / ((a₂ - a₁) * (a₃ - a₁)))
        ((-a₁ * Real.exp (-a₁ * s)) / ((a₂ - a₁) * (a₃ - a₁))) s := by
      simpa using (hasDerivAt_neg_mul_exp a₁ s).div_const ((a₂ - a₁) * (a₃ - a₁))
    have hd2 : HasDerivAt (fun r ↦ Real.exp (-a₂ * r) / ((a₁ - a₂) * (a₃ - a₂)))
        ((-a₂ * Real.exp (-a₂ * s)) / ((a₁ - a₂) * (a₃ - a₂))) s := by
      simpa using (hasDerivAt_neg_mul_exp a₂ s).div_const ((a₁ - a₂) * (a₃ - a₂))
    have hd3 : HasDerivAt (fun r ↦ Real.exp (-a₃ * r) / ((a₁ - a₃) * (a₂ - a₃)))
        ((-a₃ * Real.exp (-a₃ * s)) / ((a₁ - a₃) * (a₂ - a₃))) s := by
      simpa using (hasDerivAt_neg_mul_exp a₃ s).div_const ((a₁ - a₃) * (a₂ - a₃))
    exact (((hd1.add hd2).add hd3).const_mul (g₁ * g₂)).congr_deriv (by field_simp; ring)
  · simp only [NormedSpace.exp_zero, zero_smul, Matrix.one_apply_ne (by decide : (2 : Fin 3) ≠ 0),
      mul_zero, Real.exp_zero]
    symm; field_simp; ring

/-- Coordinatewise derivative of $s \mapsto e^{(s - t_0) A} v$ for any $3 \times 3$ real matrix
$A$. -/
theorem hasDerivAt_exp_sub_mulVec_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ) (v : Fin 3 → ℝ)
    (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s ↦ (NormedSpace.exp ((s - t₀) • A) *ᵥ v) i)
      ((A *ᵥ (NormedSpace.exp ((t - t₀) • A) *ᵥ v)) i) t := by
  have hcomm : NormedSpace.exp ((t - t₀) • A) * A = A * NormedSpace.exp ((t - t₀) • A) :=
    ((Commute.refl A).smul_left (t - t₀)).exp_left.eq
  have hterm : ∀ j : Fin 3, HasDerivAt (fun s ↦ NormedSpace.exp ((s - t₀) • A) i j * v j)
      ((A * NormedSpace.exp ((t - t₀) • A)) i j * v j) t := fun j ↦ by
    have hsub := (hasDerivAt_id t).sub_const t₀
    have hexp := HasDerivAt.comp t (Matrix.hasDerivAt_exp_smul_const_apply A (t - t₀) i j) hsub
    rw [mul_one, hcomm] at hexp
    exact hexp.mul_const (v j)
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin 3, NormedSpace.exp ((s - t₀) • A) i j * v j)
      (∑ j : Fin 3, (A * NormedSpace.exp ((t - t₀) • A)) i j * v j) t :=
    HasDerivAt.fun_sum fun j _ ↦ hterm j
  have hval : ∑ j : Fin 3, (A * NormedSpace.exp ((t - t₀) • A)) i j * v j =
      (A *ᵥ (NormedSpace.exp ((t - t₀) • A) *ᵥ v)) i := by
    rw [Matrix.mulVec_mulVec]; rfl
  exact hsum.congr_deriv hval

/-- Vector-valued ODE derivative $\frac{d}{dt} (e^{(t - t_0) A} v) = A (e^{(t - t_0) A} v)$ for any
$3 \times 3$ real matrix $A$. -/
theorem hasDerivAt_exp_sub_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ) (v : Fin 3 → ℝ)
    (t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp ((s - t₀) • A) *ᵥ v)
      (A *ᵥ (NormedSpace.exp ((t - t₀) • A) *ᵥ v)) t :=
  hasDerivAt_pi.mpr (hasDerivAt_exp_sub_mulVec_apply A t₀ v t)

/-- Continuity of $s \mapsto e^{(s - t_0) A} v$ for any $3 \times 3$ real matrix $A$. -/
theorem continuous_exp_sub_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ) (v : Fin 3 → ℝ) :
    Continuous (fun s ↦ NormedSpace.exp ((s - t₀) • A) *ᵥ v) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_sub_mulVec A t₀ v t).continuousAt

end CascadeRealization

end Papers.arxiv_2311_06087

end
