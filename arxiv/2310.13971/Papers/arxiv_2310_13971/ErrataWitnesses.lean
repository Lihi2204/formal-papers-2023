module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aekta Aggarwal, Veerappa Gowda G. D., Sudarshan Kumar K, "A well-balanced second-order finite
volume approximation for a coupled system of granular flow", arXiv:2310.13971 (v1),
https://arxiv.org/abs/2310.13971. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_13971.Stability1D
public import Papers.arxiv_2310_13971.WellBalanced1D
public import Papers.arxiv_2310_13971.Schemes2D

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples and Intended-Domain Non-Vacuity Witnesses

Provides compiling Lean counterexamples for the compiled-source discrepancies recorded in
`README.md#formalization-notes`, together with concrete non-degenerate intended-domain
joint-satisfiability witnesses for Theorem 1 (`secondOrder_stability`, `adaptive_stability`) and
Theorems 2 and 3 (`arXiv:2310.13971v1`):

1. **Branch overlap in discontinuous flux $H$**:
   - `erratum_hflux_branch_overlap`: exhibits $a = 0, b = 0, c = 0, d = 1, e_1 = 0, e_2 = 1$
     satisfying both Branch 1 (`-a ≥ 0 ∧ -c ≥ 0`) and Branch 5 (`b < d ∧ -a ≥ 0 ∧ -c ≤ 0`) of
     `\eqref{hflux}`, yet yielding distinct values `0 ≠ -1`.
2. **RK step-2 $u$-update formula and exchange-source sign**:
   - `erratum_rk2_u_formula_mismatch`: on $\Omega = (0, 1)$ ($M = 10, \Delta x = 1/10,
     \Delta t = 1/40, \theta = 0$) with nonnegative open-table data $u_0 \equiv 0$,
     $v_0(i) = \mathbf{1}_{1 \le i \le 5}$, $B \equiv 0$ satisfying all standing and CFL
     hypotheses, computes $u^*$ and $v^*$ via `rkStep1U`/`rkStep1V` and shows at interior vertex
     $i = 5$ that `uStar 5 - lam * (GpStar - GmStar) = -117/640 < 0 = uStar 5` violates standing
     monotonicity $u^{n,**} \ge u^{n,*}$, whereas `rkStep2U dx dt θ B u₀ v₀ 5 ≥ uStar 5`.
   - `erratum_rk_exchange_sign_mismatch`: verifies `-((|a| - 1) * v) ≠ exchangeSource a v` at
     `a = 0, v = 1`.
3. **Stage-2 CFL condition in Theorem 1**:
   - `erratum_cfl1_stage2_violation`: on $\Omega = (0, 1)$ ($M = 10, \Delta x = 1/10,
     \Delta t = 1/40, \theta = 0$), exhibits open-table nonnegative initial data $u_i^0 \equiv 0$,
     $v_i^0 \equiv 0$ ($|\alpha_i^0| \le 1$, step-$n$ CFL1 $0 \le 1/2$, CFL2 $1/4 \le 19/40$) and
     nondecreasing source $B$ with interior jump at $i = 5$, for which `rkStep1V` violates CFL1
     ($\lambda v_4^{0,*} = 25/8 > 1/2$) and `secondOrderStepAlpha` violates $|\alpha_4^1| \le 1$.
4. **Theorem 2 proof intermediate flux table**:
   - `erratum_theorem2_fluxH0_left_branch`: shows that at $i = K - 2$ ($K = 10, \Delta x = 1/20,
     \theta = 1/2$), the exact stage-0 flux is $H_{17/2}^0 = -\tfrac{1}{2}$ whereas the proof's
     table prints $-\tfrac{1}{2} + 2\theta\Delta x = -\tfrac{9}{20} \ne -\tfrac{1}{2}$.
   - `erratum_theorem2_vstar_km1_sign`: shows that at $i = K - 1$, $v_{K-1}^{0,*} =
     \overline{v}_{K-1} - \theta\Delta t$ rather than $\overline{v}_{K-1} + \theta\Delta t$.
5. **2D formula slips and bottom boundary overlap**:
   - `erratum_exchange2d_negative_radicand`: shows $(\alpha^2 + \beta^2) - 1 < 0$ for sub-unit
     slopes ($\alpha = \beta = 0$).
   - `erratum_musclSlopeY2D_index_typo`: on $\Omega = (0, 1)^2$ ($M = 10, h = 1/10, \theta = 1/2$)
     with open-table $u \ge 0$ vanishing on $\partial\Omega$ and $|\nabla u| \le 1$, defines
     $\beta = \mathrm{discreteSlopeY2D}\,h\,u$ and compares `musclSlopeY2D` at interior cell
     $(5, 5)$ against the printed middle argument $(\beta_{5,6} - \beta_{5,5})/2$ (`1/5 ≠ 1/10`).
   - `erratum_fluxHx2D_arg_order`: on $\Omega = (0, 1)^2$ ($M = 10, h = 1/10, \Delta t = 1/40,
     \theta = 0$) with open-table $u \ge 0$ vanishing on $\partial\Omega$, $|\nabla u| \le 1$,
     CFL-admissible $v \ge 0$ supported in $(0, 1)^2$, and $B^x \equiv 0$, compares `fluxHx2D` at
     interior face $(4 + 1/2, 5)$ against the swapped call `fluxH αL αR vL vR BxL BxR`
     (`-1 ≠ -2`).
   - `erratum_cellIndicator2D_stray_n_and_range`: on $\Omega = (0, 1)^2$ ($M = 10, h = 1/10,
     \Delta t = 1/40$) at interior cell $(5, 5)$ with $u \equiv 0$, $B^x = B^y \equiv 0$, and
     CFL-admissible $v \equiv 1$ supported in $\Omega$, shows that `n * Θx + Θy = 1200/401`
     (at `n = 2`) and even `cellIndicatorX2D + cellIndicatorY2D = 800/401 > 1`.
   - `erratum_partiallyOpenBottomFluxY2D_overlap`: shows that the two `x > 1/2` branches overlap
     under monotone $B^y$ ($B^y_{-1} = B^y_1 = 0$, $v_1 = 1$, $\beta_1 = -1$, giving `0 ≠ 1`).
6. **Non-vacuity witnesses on intended-domain granular flow profiles**:
   - `intendedDomain_witness_theorem1`: compactly supported non-degenerate tent/rolling/source
     profile on $\Omega = (0, 1)$ ($\Delta x = 1/10, \Delta t = 1/40, \theta = 1/2$) jointly
     instantiating all 11 hypotheses of `secondOrder_stability` and `adaptive_stability`.
   - `intendedDomain_witness_theorem2_3`: concrete non-degenerate 1D open-table steady state
     ($K = 10, M = 20, \Delta x = 1/20, \Delta t = 1/100, \lambda = 1/5, \theta = 1/2, f \equiv 1$)
     jointly satisfying all hypotheses of `secondOrder_wellBalanced_u`,
     `secondOrder_not_wellBalanced_v`, and `adaptive_wellBalanced`.

## Main declarations

- `Papers.arxiv_2310_13971`: `erratum_hflux_branch_overlap`,
  `erratum_rk2_u_formula_mismatch`, `erratum_rk_exchange_sign_mismatch`,
  `erratum_cfl1_stage2_violation`, `erratum_theorem2_fluxH0_left_branch`,
  `erratum_theorem2_vstar_km1_sign`, `erratum_exchange2d_negative_radicand`,
  `erratum_musclSlopeY2D_index_typo`, `erratum_fluxHx2D_arg_order`,
  `erratum_cellIndicator2D_stray_n_and_range`, `erratum_partiallyOpenBottomFluxY2D_overlap`,
  `intendedDomain_witness_theorem1`, `intendedDomain_witness_theorem2_3`.

## Source correspondence

- `arxive.tex` (`arXiv:2310.13971v1`), Sections 2–6:
  `\eqref{hflux}`, RK step-1/step-2 (lines 481–498), Theorem 1, Theorem 2
  (`\label{NW}`, `\eqref{eqd}`, `\eqref{v*}`), and Section 6 (`D\beta` line 1562,
  `\eqref{eq:hflux2d}`, `\eqref{eq:vso_a}`, `\Theta_{i,k}^n` line 1701, Case 2 bottom flux lines
  1894–1896); `README.md#formalization-notes`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_13971

/-! ### 1. Compiling Counterexamples for Recorded Errata -/

section ErrataCounterexamples

/-- Disjointness failure in the printed discontinuous flux branch specification: at
$a = 0, b = 0, c = 0, d = 1, e_1 = 0, e_2 = 1$, both `-a ≥ 0 ∧ -c ≥ 0` and
`b < d ∧ -a ≥ 0 ∧ -c ≤ 0` hold simultaneously while $-a b - e_1 = 0 \ne -1 = -c d - e_2$. -/
theorem erratum_hflux_branch_overlap :
    let a : ℝ := 0
    let b : ℝ := 0
    let c : ℝ := 0
    let d : ℝ := 1
    let e₁ : ℝ := 0
    let e₂ : ℝ := 1
    (-a ≥ 0 ∧ -c ≥ 0) ∧ (b < d ∧ -a ≥ 0 ∧ -c ≤ 0) ∧ (-a * b - e₁ ≠ -c * d - e₂) := by
  norm_num

/-- Discrepancy in the printed RK step-2 $u$-update formula on genuine open-table data on
$\Omega = (0, 1)$ ($M = 10$, $\Delta x = 1/10$, $\Delta t = 1/40$, $\lambda = 1/4$, $\theta = 0$,
$u_0 \equiv 0$, $v_0(i) = \mathbf{1}_{1 \le i \le 5}$, $B \equiv 0$): all standing and CFL
hypotheses hold, and at interior vertex $i = 5$ ($x_{5+1/2} = 1/2$), `uStar = rkStep1U` and
`vStar = rkStep1V` yield $G_{4+1/2}^* = -117/160$ and $G_{5+1/2}^* = 0$, so the printed difference
expression `uStar 5 - lam * (GpStar - GmStar) = -117/640` violates $u_{5+1/2}^{n,**} \ge
u_{5+1/2}^{n,*}$ (and nonnegativity), whereas `rkStep2U` is nondecreasing. -/
theorem erratum_rk2_u_formula_mismatch :
    let dx : ℝ := 1 / 10
    let dt : ℝ := 1 / 40
    let θ : ℝ := 0
    let lam : ℝ := dt / dx
    let B : ℤ → ℝ := fun _ ↦ 0
    let u₀ : ℤ → ℝ := fun _ ↦ 0
    let v₀ : ℤ → ℝ := fun i ↦ if 1 ≤ i ∧ i ≤ 5 then 1 else 0
    let uStar := rkStep1U dx dt θ u₀ v₀
    let vStar := rkStep1V dx dt θ B u₀ v₀
    let GmStar := fluxG (discreteSlope dx uStar 4) (vStar 4) (discreteSlope dx uStar 5) (vStar 5)
    let GpStar := fluxG (discreteSlope dx uStar 5) (vStar 5) (discreteSlope dx uStar 6) (vStar 6)
    (Monotone B) ∧ (u₀ 0 = 0 ∧ u₀ 10 = 0) ∧
    (∀ j, |discreteSlope dx u₀ j| ≤ 1) ∧ (∀ j, 0 ≤ u₀ j) ∧ (∀ j, 0 ≤ v₀ j) ∧
    (∀ j, lam * v₀ j ≤ 1 / 2) ∧ (lam ≤ 1 / 2 - dt) ∧
    uStar 5 - lam * (GpStar - GmStar) = -(117 / 640 : ℝ) ∧
    uStar 5 - lam * (GpStar - GmStar) < uStar 5 ∧
    uStar 5 ≤ rkStep2U dx dt θ B u₀ v₀ 5 := by
  dsimp only
  set B : ℤ → ℝ := fun _ ↦ 0
  set u₀ : ℤ → ℝ := fun _ ↦ 0
  set v₀ : ℤ → ℝ := fun i ↦ if 1 ≤ i ∧ i ≤ 5 then 1 else 0
  have hα0 : ∀ j : ℤ, discreteSlope (1 / 10) u₀ j = 0 := fun j ↦ by
    simp [discreteSlope_def, u₀]
  have huStar : ∀ j : ℤ, rkStep1U (1 / 10) (1 / 40) 0 u₀ v₀ j =
      if 1 ≤ j ∧ j ≤ 4 then 1 / 40 else 0 := by
    intro j
    rw [rkStep1U_def]
    simp only [hα0, musclLeft_zero, musclRight_zero, fluxG_eq_max_parts, max_self, zero_sub,
      neg_zero]
    by_cases hj : 1 ≤ j ∧ j ≤ 4
    · have hj1 : 1 ≤ j ∧ j ≤ 5 := ⟨hj.1, by omega⟩
      have hj2 : 1 ≤ j + 1 ∧ j + 1 ≤ 5 := ⟨by omega, by omega⟩
      simp only [hj, hj1, hj2, v₀]
      norm_num
    · have hfalse : ¬((1 ≤ j ∧ j ≤ 5) ∧ (1 ≤ j + 1 ∧ j + 1 ≤ 5)) := fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ ↦
        hj ⟨h1, by omega⟩
      simp only [hj, ↓reduceIte, v₀]
      by_cases hj1 : 1 ≤ j ∧ j ≤ 5
      · have hj2 : ¬(1 ≤ j + 1 ∧ j + 1 ≤ 5) := fun h ↦ hfalse ⟨hj1, h⟩
        simp only [hj1, hj2, ↓reduceIte]; norm_num
      · by_cases hj2 : 1 ≤ j + 1 ∧ j + 1 ≤ 5
        · simp only [hj1, hj2, ↓reduceIte]; norm_num
        · simp only [hj1, hj2, ↓reduceIte]; norm_num
  have hvStar_4 : rkStep1V (1 / 10) (1 / 40) 0 B u₀ v₀ 4 = 1 - 1 / 40 := by
    rw [rkStep1V_def]
    simp only [hα0, musclLeft_zero, musclRight_zero, B, v₀,
      show (1 : ℤ) ≤ 4 ∧ (4 : ℤ) ≤ 5 by omega,
      show (1 : ℤ) ≤ 4 + 1 ∧ (4 : ℤ) + 1 ≤ 5 by omega,
      show (1 : ℤ) ≤ 4 - 1 ∧ (4 : ℤ) - 1 ≤ 5 by omega, fluxH_def, exchangeSource_def]
    norm_num
  have hvStar_5 : rkStep1V (1 / 10) (1 / 40) 0 B u₀ v₀ 5 = 1 - 1 / 40 := by
    rw [rkStep1V_def]
    simp only [hα0, musclLeft_zero, musclRight_zero, B, v₀,
      show (1 : ℤ) ≤ 5 ∧ (5 : ℤ) ≤ 5 by omega,
      show ¬((1 : ℤ) ≤ 5 + 1 ∧ (5 : ℤ) + 1 ≤ 5) by omega,
      show (1 : ℤ) ≤ 5 - 1 ∧ (5 : ℤ) - 1 ≤ 5 by omega, ↓reduceIte,
      fluxH_def, exchangeSource_def]
    norm_num
  have hvStar_6 : rkStep1V (1 / 10) (1 / 40) 0 B u₀ v₀ 6 = 0 := by
    rw [rkStep1V_def]
    simp only [hα0, musclLeft_zero, musclRight_zero, B, v₀,
      show ¬((1 : ℤ) ≤ 6 ∧ (6 : ℤ) ≤ 5) by omega,
      show ¬((1 : ℤ) ≤ 6 + 1 ∧ (6 : ℤ) + 1 ≤ 5) by omega,
      show (1 : ℤ) ≤ 6 - 1 ∧ (6 : ℤ) - 1 ≤ 5 by omega, ↓reduceIte,
      fluxH_def, exchangeSource_def]
    norm_num
  have hαs_4 : discreteSlope (1 / 10) (rkStep1U (1 / 10) (1 / 40) 0 u₀ v₀) 4 = 0 := by
    rw [discreteSlope_def, show (4 : ℤ) - 1 = 3 by norm_num, huStar 4, huStar 3]
    norm_num
  have hαs_5 : discreteSlope (1 / 10) (rkStep1U (1 / 10) (1 / 40) 0 u₀ v₀) 5 = -(1 / 4) := by
    rw [discreteSlope_def, show (5 : ℤ) - 1 = 4 by norm_num, huStar 5, huStar 4]
    norm_num
  have hαs_6 : discreteSlope (1 / 10) (rkStep1U (1 / 10) (1 / 40) 0 u₀ v₀) 6 = 0 := by
    rw [discreteSlope_def, show (6 : ℤ) - 1 = 5 by norm_num, huStar 6, huStar 5]
    norm_num
  have hGm : fluxG (discreteSlope (1 / 10) (rkStep1U (1 / 10) (1 / 40) 0 u₀ v₀) 4)
      (rkStep1V (1 / 10) (1 / 40) 0 B u₀ v₀ 4)
      (discreteSlope (1 / 10) (rkStep1U (1 / 10) (1 / 40) 0 u₀ v₀) 5)
      (rkStep1V (1 / 10) (1 / 40) 0 B u₀ v₀ 5) = -(117 / 160 : ℝ) := by
    rw [hαs_4, hαs_5, hvStar_4, hvStar_5, fluxG_eq_max_parts]
    norm_num
  have hGp : fluxG (discreteSlope (1 / 10) (rkStep1U (1 / 10) (1 / 40) 0 u₀ v₀) 5)
      (rkStep1V (1 / 10) (1 / 40) 0 B u₀ v₀ 5)
      (discreteSlope (1 / 10) (rkStep1U (1 / 10) (1 / 40) 0 u₀ v₀) 6)
      (rkStep1V (1 / 10) (1 / 40) 0 B u₀ v₀ 6) = 0 := by
    rw [hαs_5, hαs_6, hvStar_5, hvStar_6, fluxG_eq_max_parts]
    norm_num
  have hu5 : rkStep1U (1 / 10) (1 / 40) 0 u₀ v₀ 5 = 0 := by
    rw [huStar 5]; norm_num
  have hrk2 : rkStep2U (1 / 10) (1 / 40) 0 B u₀ v₀ 5 = 0 := by
    rw [rkStep2U_def, rkStep1U_def]
    simp only [musclLeft_zero, musclRight_zero, hαs_5, hvStar_5, hu5]
    rw [show (5 : ℤ) + 1 = 6 by norm_num, hαs_6, hvStar_6, fluxG_eq_max_parts]
    norm_num
  refine ⟨fun _ _ _ ↦ le_rfl, ⟨rfl, rfl⟩, fun j ↦ by rw [hα0]; norm_num, fun _ ↦ le_rfl,
    fun j ↦ by split_ifs <;> norm_num,
    fun j ↦ by split_ifs <;> norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hu5, hGm, hGp]; norm_num
  · rw [hu5, hGm, hGp]; norm_num
  · rw [hu5, hrk2]

/-- Exchange-source sign discrepancy: at $\alpha = 0, v = 1$, $-(|\alpha| - 1) v = 1$, opposite in
sign to `exchangeSource 0 1 = -1`. -/
theorem erratum_rk_exchange_sign_mismatch :
    -((|0| - 1) * (1 : ℝ)) = 1 ∧ exchangeSource 0 1 = -1 ∧
    -((|0| - 1) * (1 : ℝ)) ≠ exchangeSource 0 1 := by
  rw [exchangeSource_def]
  norm_num

/-- Stage-2 CFL omission counterexample on $\Omega = (0, 1)$ ($M = 10, \Delta x = 1/10,
\Delta t = 1/40, \lambda = 1/4 \le 1/2 - 1/40, \theta = 0$): starting from $u^0 \equiv 0$,
$v^0 \equiv 0$ (which satisfies $|\alpha_i^0| \le 1$, $u_{i+1/2}^0 \ge 0$, $v_i^0 \ge 0$,
open-table BCs $u_{1/2}^0 = u_{10+1/2}^0 = 0$, and step-0 CFL $\lambda v_i^0 = 0 \le 1/2$) with
nondecreasing interior-supported source $B_i = 0$ ($i \le 4$), $B_i = 100$ ($i \ge 5$), the
stage-1 update at interior cell $i = 4$ ($C_4 \subset (0, 1)$) gives
$\lambda v_4^{0,*} = 25/8 > 1/2$ and $|\alpha_4^1| = 25/16 > 1$. -/
theorem erratum_cfl1_stage2_violation :
    let dx : ℝ := 1 / 10
    let dt : ℝ := 1 / 40
    let θ : ℝ := 0
    let B : ℤ → ℝ := fun i ↦ if i ≤ 4 then 0 else 100
    let u₀ : ℤ → ℝ := fun _ ↦ 0
    let v₀ : ℤ → ℝ := fun _ ↦ 0
    (Monotone B) ∧ (u₀ 0 = 0 ∧ u₀ 10 = 0) ∧
    (∀ i, |discreteSlope dx u₀ i| ≤ 1) ∧
    (∀ i, 0 ≤ u₀ i) ∧
    (∀ i, 0 ≤ v₀ i) ∧
    (∀ i, (dt / dx) * v₀ i ≤ 1 / 2) ∧
    (dt / dx ≤ 1 / 2 - dt) ∧
    (1 / 2 < (dt / dx) * rkStep1V dx dt θ B u₀ v₀ 4) ∧
    (1 < |secondOrderStepAlpha dx dt θ B u₀ v₀ 4|) := by
  dsimp only
  set B : ℤ → ℝ := fun i ↦ if i ≤ 4 then 0 else 100
  have hB : Monotone B := by
    intro i j hij
    dsimp only [B]
    split_ifs <;> first | omega | norm_num
  have hα0 : ∀ i : ℤ, discreteSlope (1 / 10) (fun _ ↦ 0) i = 0 := fun i ↦ by
    simp [discreteSlope_def]
  have hB2 : B 2 = 0 := by simp [B]
  have hB3 : B 3 = 0 := by simp [B]
  have hB4 : B 4 = 0 := by simp [B]
  have hB5 : B 5 = 100 := by simp [B]
  have hv_3 : rkStep1V (1 / 10) (1 / 40) 0 B (fun _ ↦ 0) (fun _ ↦ 0) 3 = 0 := by
    rw [rkStep1V_def]
    simp only [hα0, musclLeft_zero, musclRight_zero, exchangeSource_zero_right, mul_zero, add_zero]
    rw [show (3 : ℤ) + 1 = 4 by norm_num, show (3 : ℤ) - 1 = 2 by norm_num,
      hB2, hB3, hB4, fluxH_def]
    norm_num
  have hv_4 : rkStep1V (1 / 10) (1 / 40) 0 B (fun _ ↦ 0) (fun _ ↦ 0) 4 = 25 / 2 := by
    rw [rkStep1V_def]
    simp only [hα0, musclLeft_zero, musclRight_zero, exchangeSource_zero_right, mul_zero, add_zero]
    rw [show (4 : ℤ) + 1 = 5 by norm_num, show (4 : ℤ) - 1 = 3 by norm_num,
      hB3, hB4, hB5, fluxH_def, fluxH_def]
    norm_num
  have hv_5 : rkStep1V (1 / 10) (1 / 40) 0 B (fun _ ↦ 0) (fun _ ↦ 0) 5 = 25 / 2 := by
    rw [rkStep1V_def]
    simp only [hα0, musclLeft_zero, musclRight_zero, exchangeSource_zero_right, mul_zero, add_zero]
    rw [show (5 : ℤ) + 1 = 6 by norm_num, show (5 : ℤ) - 1 = 4 by norm_num,
      hB4, hB5, show B 6 = 100 by simp [B], fluxH_def, fluxH_def]
    norm_num
  have huStar : rkStep1U (1 / 10) (1 / 40) 0 (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
    funext j
    rw [rkStep1U_def]
    simp only [hα0, musclLeft_zero, musclRight_zero]
    rw [fluxG_eq_max_parts]; norm_num
  have hu2 : ∀ j, 3 ≤ j → j ≤ 4 →
      rkStep2U (1 / 10) (1 / 40) 0 B (fun _ ↦ 0) (fun _ ↦ 0) j = if j = 4 then 5 / 16 else 0 := by
    intro j hj3 hj4
    rw [rkStep2U_def, rkStep1U_def, huStar]
    have hαs : ∀ k, discreteSlope (1 / 10) (fun _ : ℤ ↦ (0 : ℝ)) k = 0 := fun k ↦ by
      simp [discreteSlope_def]
    simp only [hαs, musclLeft_zero, musclRight_zero]
    rcases (by omega : j = 3 ∨ j = 4) with rfl | rfl
    · rw [show (3 : ℤ) + 1 = 4 by norm_num, hv_3, hv_4, fluxG_eq_max_parts]; norm_num
    · rw [show (4 : ℤ) + 1 = 5 by norm_num, hv_4, hv_5, fluxG_eq_max_parts]; norm_num
  have hα_sstar4 : discreteSlope (1 / 10)
      (rkStep2U (1 / 10) (1 / 40) 0 B (fun _ ↦ 0) (fun _ ↦ 0)) 4 = 25 / 8 := by
    rw [discreteSlope_def, show (4 : ℤ) - 1 = 3 by norm_num,
      hu2 4 (by omega) (by omega), hu2 3 (by omega) (by omega)]
    norm_num
  have hα1 : secondOrderStepAlpha (1 / 10) (1 / 40) 0 B (fun _ ↦ 0) (fun _ ↦ 0) 4 = 25 / 16 := by
    rw [secondOrderStepAlpha_eq, hα0, hα_sstar4]
    norm_num
  refine ⟨hB, ⟨rfl, rfl⟩, fun i ↦ by rw [hα0]; norm_num, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ ↦ by norm_num, by norm_num, by rw [hv_4]; norm_num, ?_⟩
  rw [hα1]
  norm_num

/-- Stage-0 left-branch flux counterexample on the unit-source steady state
($K = 10, \Delta x = 1/20, \theta = 1/2$): at $i = K - 2 = 8$, the exact stage-0 flux is
$H_{17/2}^0 = -\tfrac{1}{2}$, whereas $-\tfrac{1}{2} + 2\theta\Delta x = -\tfrac{9}{20} \ne
-\tfrac{1}{2}$. -/
theorem erratum_theorem2_fluxH0_left_branch :
    let dx : ℝ := 1 / 20
    let θ : ℝ := 1 / 2
    let K : ℤ := 10
    let i : ℤ := 8
    fluxH (musclLeft θ (steadyStateAlpha K) i) (musclLeft θ (unitSourceSteadyV dx K) i)
      (musclRight θ (steadyStateAlpha K) (i + 1)) (musclRight θ (unitSourceSteadyV dx K) (i + 1))
      (musclLeft θ (unitSourceB dx) i) (musclRight θ (unitSourceB dx) (i + 1)) = -(1 / 2 : ℝ) ∧
    -(1 / 2 : ℝ) ≠ -(1 / 2 : ℝ) + 2 * θ * dx := by
  dsimp only
  have hflux :
      fluxH (musclLeft (1 / 2) (steadyStateAlpha 10) 8)
        (musclLeft (1 / 2) (unitSourceSteadyV (1 / 20) 10) 8)
        (musclRight (1 / 2) (steadyStateAlpha 10) 9)
        (musclRight (1 / 2) (unitSourceSteadyV (1 / 20) 10) 9)
        (musclLeft (1 / 2) (unitSourceB (1 / 20)) 8)
        (musclRight (1 / 2) (unitSourceB (1 / 20)) 9) = -(1 / 2 : ℝ) := by
    have hα : musclLeft (1 / 2) (steadyStateAlpha 10) 8 = 1 ∧
        musclRight (1 / 2) (steadyStateAlpha 10) 9 = 1 := by
      simp [steadyStateAlpha_def]
    rw [hα.1, hα.2, fluxH_of_pos_of_nonneg (by norm_num) (by norm_num)]
    simp only [musclRight_def, musclSlope_def, unitSourceSteadyV_def, unitSourceB_def,
      cellCenter1D_def]
    norm_num [minmod3_def]
  exact ⟨hflux, by norm_num⟩

/-- Stage-1 sign counterexample at $i = K - 1$ on the unit-source steady state
($K = 10, \Delta x = 1/20, \Delta t = 1/100, \theta = 1/2$):
$v_9^{0,*} = \overline{v}_9 - \theta\Delta t \ne \overline{v}_9 + \theta\Delta t$. -/
theorem erratum_theorem2_vstar_km1_sign :
    let dx : ℝ := 1 / 20
    let dt : ℝ := 1 / 100
    let θ : ℝ := 1 / 2
    let K : ℤ := 10
    rkStep1V dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) (K - 1) =
      unitSourceSteadyV dx K (K - 1) - θ * dt ∧
    unitSourceSteadyV dx K (K - 1) - θ * dt ≠ unitSourceSteadyV dx K (K - 1) + θ * dt := by
  dsimp only
  have hK : ((10 : ℤ) : ℝ) * (1 / 20 : ℝ) = 1 / 2 := by norm_num
  have h1 := rkStep1V_unitSourceSteady (dt := (1 / 100 : ℝ)) (θ := (1 / 2 : ℝ))
    (by norm_num : (1 / 20 : ℝ) ≠ 0) hK (10 - 1)
  simp only [true_or, ↓reduceIte] at h1
  exact ⟨by linarith, fun heq ↦ by linarith⟩

/-- 2D exchange-source radical grouping counterexample: for sub-unit slopes
$\alpha = 0, \beta = 0$, the expression $\alpha^2 + \beta^2 - 1 = -1 < 0$ is strictly negative,
so $-1$ must sit outside the square root in `exchangeSource2D`. -/
theorem erratum_exchange2d_negative_radicand :
    let α : ℝ := 0
    let β : ℝ := 0
    α ^ 2 + β ^ 2 - 1 < 0 ∧ exchangeSource2D α β 1 = -1 := by
  dsimp only
  rw [exchangeSource2D_def]
  norm_num

/-- 2D $y$-MUSCL middle-argument index counterexample on $\Omega = (0, 1)^2$
($M = 10, h = 1/10, \theta = 1/2$): `u` vanishes on $\partial\Omega$ ($i, k \in \{0, 10\}$),
satisfies $0 \le u$ and $|\nabla u| \le 1$, and `β := discreteSlopeY2D (1/10) u` satisfies
$\beta_{5,4} = 0, \beta_{5,5} = 1/2, \beta_{5,6} = 7/10$, so at interior cell $(5, 5)$,
`musclSlopeY2D (1/2) β 5 5 = 1/5`, whereas the printed middle-difference expression without
`-1` evaluates to `1/10`. -/
theorem erratum_musclSlopeY2D_index_typo :
    let h : ℝ := 1 / 10
    let u : ℤ → ℤ → ℝ := fun i l ↦
      if i ≤ 0 ∨ 10 ≤ i then 0
      else (if l ≤ 4 then 0 else if l = 5 then 1 / 20 else if l ≤ 8 then 3 / 25 else
        if l = 9 then 1 / 20 else 0) * (if i ≤ 3 ∨ 7 ≤ i then 1 / 2 else 1)
    let β := discreteSlopeY2D h u
    let θ : ℝ := 1 / 2
    (∀ j, u 0 j = 0 ∧ u 10 j = 0) ∧
    (∀ i, u i 0 = 0 ∧ u i 10 = 0) ∧
    (∀ j l, 0 ≤ u j l) ∧
    (∀ j l, (discreteSlopeX2D h u j l) ^ 2 + (discreteSlopeY2D h u j l) ^ 2 ≤ 1) ∧
    musclSlopeY2D θ β 5 5 = 1 / 5 ∧
    2 * θ * minmod3 (β 5 6 - β 5 5) ((β 5 6 - β 5 5) / 2) (β 5 5 - β 5 4) = 1 / 10 := by
  dsimp only
  set fy : ℤ → ℝ := fun l ↦
    if l ≤ 4 then 0 else if l = 5 then 1 / 20 else if l ≤ 8 then 3 / 25 else
      if l = 9 then 1 / 20 else 0
  set fx : ℤ → ℝ := fun i ↦ if i ≤ 0 ∨ 10 ≤ i then 0 else if i ≤ 3 ∨ 7 ≤ i then 1 / 2 else 1
  set u : ℤ → ℤ → ℝ := fun i l ↦
    if i ≤ 0 ∨ 10 ≤ i then 0 else fy l * (if i ≤ 3 ∨ 7 ≤ i then 1 / 2 else 1)
  have hu_eq : ∀ i l, u i l = fy l * fx i := fun i l ↦ by
    dsimp only [u, fx]
    split_ifs <;> ring
  have hfy_nn : ∀ l, 0 ≤ fy l := fun l ↦ by dsimp only [fy]; split_ifs <;> norm_num
  have hfy_bd : ∀ l, fy l ≤ 3 / 25 := fun l ↦ by dsimp only [fy]; split_ifs <;> norm_num
  have hfy_diff : ∀ l, |fy l - fy (l - 1)| ≤ 7 / 100 := fun l ↦ by
    dsimp only [fy]; split_ifs <;> first | omega | norm_num
  have hfx_nn : ∀ i, 0 ≤ fx i := fun i ↦ by dsimp only [fx]; split_ifs <;> norm_num
  have hfx_bd : ∀ i, fx i ≤ 1 := fun i ↦ by dsimp only [fx]; split_ifs <;> norm_num
  have hfx_diff : ∀ i, |fx i - fx (i - 1)| ≤ 1 / 2 := fun i ↦ by
    dsimp only [fx]; split_ifs <;> first | omega | norm_num
  have hdx : ∀ j l, |discreteSlopeX2D (1 / 10) u j l| ≤ 3 / 5 := fun j l ↦ by
    rw [discreteSlopeX2D_def, hu_eq, hu_eq, show fy l * fx j - fy l * fx (j - 1) =
      fy l * (fx j - fx (j - 1)) by ring, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), abs_of_nonneg (hfy_nn l)]
    have hmul : |fy l| * |fx j - fx (j - 1)| ≤ (3 / 25) * (1 / 2) := by
      rw [abs_of_nonneg (hfy_nn l)]
      exact mul_le_mul (hfy_bd l) (hfx_diff j) (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg (hfy_nn l)] at hmul
    linarith
  have hdy : ∀ j l, |discreteSlopeY2D (1 / 10) u j l| ≤ 7 / 10 := fun j l ↦ by
    rw [discreteSlopeY2D_def, hu_eq, hu_eq, show fy l * fx j - fy (l - 1) * fx j =
      (fy l - fy (l - 1)) * fx j by ring, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), abs_of_nonneg (hfx_nn j)]
    have hmul : |fy l - fy (l - 1)| * fx j ≤ (7 / 100) * 1 :=
      mul_le_mul (hfy_diff l) (hfx_bd j) (hfx_nn j) (by norm_num)
    linarith
  have hb4 : discreteSlopeY2D (1 / 10) u 5 4 = 0 := by simp [discreteSlopeY2D_def, u, fy]
  have hb5 : discreteSlopeY2D (1 / 10) u 5 5 = 1 / 2 := by
    simp [discreteSlopeY2D_def, u, fy]; norm_num
  have hb6 : discreteSlopeY2D (1 / 10) u 5 6 = 7 / 10 := by
    simp [discreteSlopeY2D_def, u, fy]; norm_num
  refine ⟨fun j ↦ ⟨by simp, by simp⟩, fun i ↦ ⟨by simp, by simp⟩,
    fun j l ↦ by split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · intro j l
    have hx := abs_le.mp (hdx j l)
    have hy := abs_le.mp (hdy j l)
    nlinarith
  · rw [musclSlopeY2D_def, musclSlope_def, show (5 : ℤ) + 1 = 6 by norm_num,
      show (5 : ℤ) - 1 = 4 by norm_num, hb4, hb5, hb6]
    norm_num [minmod3_def]
  · rw [hb4, hb5, hb6]
    norm_num [minmod3_def]

/-- 2D horizontal numerical flux argument-order counterexample on $\Omega = (0, 1)^2$
($M = 10, h = 1/10, \Delta t = 1/40, \lambda = 1/4, \theta = 0$): `u` vanishes on
$\partial\Omega$ ($i, k \in \{0, 10\}$), satisfies $u \ge 0$ and $|\nabla u| \le 1$,
$v \ge 0$ is supported in $\Omega$ and satisfies $\lambda v \le 1/2$ (`v = 1` on $i \le 4$ and
`v = 2` on $i \ge 5$ inside $(0, 1)^2$), and $B^x \equiv 0$; at interior face
$(4 + 1/2, 5)$, `fluxHx2D 0 (1/10) Bx u v 4 5 = -1` whereas the swapped-argument call
`fluxH αL αR vL vR BxL BxR` evaluates to `-2`. -/
theorem erratum_fluxHx2D_arg_order :
    let h : ℝ := 1 / 10
    let dt : ℝ := 1 / 40
    let u : ℤ → ℤ → ℝ := fun i _ ↦
      if i ≤ 0 then 0 else if i ≤ 6 then (i : ℝ) / 20 else if i ≤ 9 then (10 - (i : ℝ)) / 10 else 0
    let v : ℤ → ℤ → ℝ := fun i k ↦
      if 1 ≤ i ∧ i ≤ 9 ∧ 1 ≤ k ∧ k ≤ 9 then (if i ≤ 4 then 1 else 2) else 0
    let Bx : ℤ → ℤ → ℝ := fun _ _ ↦ 0
    (∀ j, u 0 j = 0 ∧ u 10 j = 0) ∧
    (∀ j l, 0 ≤ u j l) ∧
    (∀ j l, 0 ≤ v j l) ∧
    (∀ j l, (dt / h) * v j l ≤ 1 / 2) ∧
    (∀ j l, (discreteSlopeX2D h u j l) ^ 2 + (discreteSlopeY2D h u j l) ^ 2 ≤ 1) ∧
    fluxHx2D 0 h Bx u v 4 5 = -1 ∧
    fluxH (cellAvgAlpha2D h u 4 5) (cellAvgAlpha2D h u 5 5) (v 4 5) (v 5 5) (Bx 4 5) (Bx 5 5) =
      -2 := by
  dsimp only
  set u : ℤ → ℤ → ℝ := fun i _ ↦
    if i ≤ 0 then 0 else if i ≤ 6 then (i : ℝ) / 20 else if i ≤ 9 then (10 - (i : ℝ)) / 10 else 0
  set v : ℤ → ℤ → ℝ := fun i k ↦
    if 1 ≤ i ∧ i ≤ 9 ∧ 1 ≤ k ∧ k ≤ 9 then (if i ≤ 4 then 1 else 2) else 0
  set Bx : ℤ → ℤ → ℝ := fun _ _ ↦ 0
  have hu_step : ∀ j : ℤ, |u j 0 - u (j - 1) 0| ≤ 1 / 10 := fun j ↦ by
    dsimp only [u]
    have hcas : j ≤ 0 ∨ j = 1 ∨ (2 ≤ j ∧ j ≤ 6) ∨ j = 7 ∨ (8 ≤ j ∧ j ≤ 9) ∨ j = 10 ∨ 11 ≤ j :=
      by omega
    rcases hcas with hj | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | hj
    · have hj1 : j - 1 ≤ 0 := by omega
      simp [hj, hj1]
    · norm_num
    · have h1' : ¬(j ≤ 0) := by omega
      have h2' : ¬(j - 1 ≤ 0) := by omega
      have h3' : j - 1 ≤ 6 := by omega
      simp only [h1', h2, h2', h3', ↓reduceIte, Int.cast_sub, Int.cast_one]
      norm_num [show ((j : ℝ) / 20 - ((j : ℝ) - 1) / 20) = 1 / 20 by ring]
    · norm_num
    · have h1' : ¬(j ≤ 0) := by omega
      have h2' : ¬(j ≤ 6) := by omega
      have h3' : ¬(j - 1 ≤ 0) := by omega
      have h4' : ¬(j - 1 ≤ 6) := by omega
      have h5' : j - 1 ≤ 9 := by omega
      simp only [h1', h2', h2, h3', h4', h5', ↓reduceIte, Int.cast_sub, Int.cast_one]
      norm_num [show (10 - (j : ℝ)) / 10 - (10 - ((j : ℝ) - 1)) / 10 = -(1 / 10) by ring]
    · norm_num
    · have h1' : ¬(j ≤ 0) := by omega
      have h2' : ¬(j ≤ 6) := by omega
      have h3' : ¬(j ≤ 9) := by omega
      have h4' : ¬(j - 1 ≤ 0) := by omega
      have h5' : ¬(j - 1 ≤ 6) := by omega
      have h6' : ¬(j - 1 ≤ 9) := by omega
      simp [h1', h2', h3', h4', h5', h6']
  have hdx : ∀ j l, |discreteSlopeX2D (1 / 10) u j l| ≤ 1 := fun j l ↦ by
    rw [discreteSlopeX2D_def, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
      div_le_one (by norm_num : (0 : ℝ) < 1 / 10)]
    exact hu_step j
  have hdy : ∀ j l, discreteSlopeY2D (1 / 10) u j l = 0 := fun j l ↦ by
    simp [discreteSlopeY2D_def, u]
  have hα45 : cellAvgAlpha2D (1 / 10) u 4 5 = 1 / 2 := by
    rw [cellAvgAlpha2D_def, discreteSlopeX2D_def, discreteSlopeX2D_def]
    simp only [u]; norm_num
  have hα55 : cellAvgAlpha2D (1 / 10) u 5 5 = 1 / 2 := by
    rw [cellAvgAlpha2D_def, discreteSlopeX2D_def, discreteSlopeX2D_def]
    simp only [u]; norm_num
  have hu0 : ∀ j, u 0 j = 0 := fun _ ↦ by simp [u]
  have hu10 : ∀ j, u 10 j = 0 := fun _ ↦ by simp [u]
  have hu_nn : ∀ j l, 0 ≤ u j l := fun j l ↦ by
    dsimp only [u]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · have hj : (0 : ℝ) ≤ (j : ℝ) := Int.cast_nonneg_iff.mpr (by omega)
      positivity
    · have : (j : ℝ) ≤ 9 := Int.cast_le.mpr h3
      linarith
    · exact le_rfl
  refine ⟨fun j ↦ ⟨hu0 j, hu10 j⟩, hu_nn, fun j l ↦ by split_ifs <;> norm_num,
    fun j l ↦ by split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · intro j l
    rw [hdy j l, zero_pow two_ne_zero, add_zero]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hdx j l) 2
    rw [sq_abs] at hsq
    linarith [hsq]
  · rw [fluxHx2D_def, musclLeftX2D_def, musclRightX2D_def, musclLeftX2D_def, musclRightX2D_def,
      musclLeftX2D_def, musclRightX2D_def]
    simp only [musclLeft_zero, musclRight_zero, hα45, v, Bx,
      show (1 : ℤ) ≤ 4 ∧ (4 : ℤ) ≤ 9 ∧ (1 : ℤ) ≤ 5 ∧ (5 : ℤ) ≤ 9 by omega,
      show ¬((4 : ℤ) + 1 ≤ 4) by omega,
      show (1 : ℤ) ≤ 4 + 1 ∧ (4 : ℤ) + 1 ≤ 9 ∧ (1 : ℤ) ≤ 5 ∧ (5 : ℤ) ≤ 9 by omega, ↓reduceIte]
    rw [show (4 : ℤ) + 1 = 5 by norm_num, hα55, fluxH_of_pos_of_nonneg (by norm_num) (by norm_num)]
    norm_num
  · rw [hα45, hα55, fluxH_of_pos_of_nonneg (by norm_num) (by norm_num)]
    norm_num [v, Bx]

/-- 2D smooth-indicator stray-`n` and range counterexample on $\Omega = (0, 1)^2$
($M = 10, h = 1/10, \Delta t = 1/40, \lambda = 1/4$): with open-table $u \equiv 0$,
$B^x = B^y \equiv 0$, and CFL-admissible $v(i, k) = 1$ on $\{1, \dots, 9\}^2$ ($\lambda v \le 1/4
\le 1/2$), at interior cell $(5, 5)$, `cellIndicatorX2D = 400/401`, so even at `n = 2` the
printed stray-`n` expression `n * Θx + Θy = 1200/401`, and even without `n`,
`cellIndicator2D = Θx + Θy = 800/401 > 1`. -/
theorem erratum_cellIndicator2D_stray_n_and_range :
    let h : ℝ := 1 / 10
    let dt : ℝ := 1 / 40
    let Bx : ℤ → ℤ → ℝ := fun _ _ ↦ 0
    let By : ℤ → ℤ → ℝ := fun _ _ ↦ 0
    let u : ℤ → ℤ → ℝ := fun _ _ ↦ 0
    let v : ℤ → ℤ → ℝ := fun i k ↦ if 1 ≤ i ∧ i ≤ 9 ∧ 1 ≤ k ∧ k ≤ 9 then 1 else 0
    let n : ℕ := 2
    (∀ j l, (dt / h) * v j l ≤ 1 / 2) ∧
    cellIndicatorX2D h Bx By u v 5 5 = 400 / 401 ∧
    cellIndicator2D h Bx By u v 5 5 = 800 / 401 ∧
    1 < cellIndicator2D h Bx By u v 5 5 ∧
    (n : ℝ) * cellIndicatorX2D h Bx By u v 5 5 + cellIndicatorY2D h Bx By u v 5 5 = 1200 / 401 ∧
    (n : ℝ) * cellIndicatorX2D h Bx By u v 5 5 + cellIndicatorY2D h Bx By u v 5 5 ≠
      cellIndicator2D h Bx By u v 5 5 := by
  dsimp only
  set v : ℤ → ℤ → ℝ := fun i k ↦ if 1 ≤ i ∧ i ≤ 9 ∧ 1 ≤ k ∧ k ≤ 9 then 1 else 0
  have hv_box : ∀ j l, 4 ≤ j → j ≤ 6 → 4 ≤ l → l ≤ 6 → v j l = 1 := fun j l h1 h2 h3 h4 ↦ by
    dsimp only [v]
    rw [ite_eq_left_iff]
    intro h
    exfalso
    exact h ⟨by omega, by omega, by omega, by omega⟩
  have hα0 : ∀ j l : ℤ, cellAvgAlpha2D (1 / 10) (fun _ _ ↦ 0) j l = 0 := fun j l ↦ by
    simp [cellAvgAlpha2D_def, discreteSlopeX2D_def]
  have hβ0 : ∀ j l : ℤ, cellAvgBeta2D (1 / 10) (fun _ _ ↦ 0) j l = 0 := fun j l ↦ by
    simp [cellAvgBeta2D_def, discreteSlopeY2D_def]
  have hx0 : ∀ j l : ℤ,
      fluxHx2D 0 (1 / 10) (fun _ _ ↦ 0) (fun _ _ ↦ 0) v j l = 0 := fun j l ↦ by
    rw [fluxHx2D_def, musclLeftX2D_def, musclRightX2D_def, musclLeftX2D_def, musclRightX2D_def,
      musclLeftX2D_def, musclRightX2D_def]
    simp only [hα0, musclLeft_zero, musclRight_zero, fluxH_def]
    norm_num
  have hy0 : ∀ j l : ℤ,
      fluxHy2D 0 (1 / 10) (fun _ _ ↦ 0) (fun _ _ ↦ 0) v j l = 0 := fun j l ↦ by
    rw [fluxHy2D_def, musclLeftY2D_def, musclRightY2D_def, musclLeftY2D_def, musclRightY2D_def,
      musclLeftY2D_def, musclRightY2D_def]
    simp only [hβ0, musclLeft_zero, musclRight_zero, fluxH_def]
    norm_num
  have hv_box_res : ∀ i k : ℤ, 4 ≤ i → i ≤ 5 → 4 ≤ k → k ≤ 5 →
      vertexResidual2D (1 / 10) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) v i k = 1 :=
    fun i k hi1 hi2 hk1 hk2 ↦ by
      rw [vertexResidual2D_def]
      simp only [hx0, hy0, sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, discreteSlopeX2D_def, discreteSlopeY2D_def, zero_add, fluxG2D_def,
        tildeFluxSq2D_def]
      rw [hv_box i k (by omega) (by omega) (by omega) (by omega),
        hv_box i (k + 1) (by omega) (by omega) (by omega) (by omega),
        hv_box (i + 1) k (by omega) (by omega) (by omega) (by omega),
        hv_box (i + 1) (k + 1) (by omega) (by omega) (by omega) (by omega)]
      norm_num
  have hx : cellIndicatorX2D (1 / 10) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) v 5 5 =
      400 / 401 := by
    rw [cellIndicatorX2D_def, show (5 : ℤ) - 1 = 4 by norm_num,
      hv_box_res 4 5 (by omega) (by omega) (by omega) (by omega),
      hv_box_res 5 5 (by omega) (by omega) (by omega) (by omega), smoothIndicator_def]
    norm_num
  have hy : cellIndicatorY2D (1 / 10) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) v 5 5 =
      400 / 401 := by
    rw [cellIndicatorY2D_def, show (5 : ℤ) - 1 = 4 by norm_num,
      hv_box_res 5 4 (by omega) (by omega) (by omega) (by omega),
      hv_box_res 5 5 (by omega) (by omega) (by omega) (by omega), smoothIndicator_def]
    norm_num
  have hcell : cellIndicator2D (1 / 10) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) v 5 5 =
      800 / 401 := by
    rw [cellIndicator2D_def, hx, hy]; norm_num
  refine ⟨fun j l ↦ by split_ifs <;> norm_num, hx, hcell, ?_, ?_, ?_⟩
  · rw [hcell]; norm_num
  · rw [hx, hy]; norm_num
  · rw [hx, hy, hcell]; norm_num

/-- 2D partially-open bottom flux overlap counterexample on valid monotone source $B^y \equiv 0$,
$v_{i,1} = 1 \ge 0$, $\beta_{i,1} = -1$ ($|\beta_{i,1}| \le 1$) at $x = 3/4 > 1/2$:
both `1/2 ≤ x ∧ β₁ < 0` and `1/2 < x` hold simultaneously with conflicting branch values
`-Bym1 = 0 ≠ 1 = -β₁ * v₁ - By₁`. -/
theorem erratum_partiallyOpenBottomFluxY2D_overlap :
    let x : ℝ := 3 / 4
    let β₁ : ℝ := -1
    let v₁ : ℝ := 1
    let By₁ : ℝ := 0
    let Bym1 : ℝ := 0
    (Bym1 ≤ By₁) ∧ (0 ≤ v₁) ∧ (|β₁| ≤ 1) ∧
    (1 / 2 ≤ x ∧ β₁ < 0) ∧ (1 / 2 < x) ∧ (-Bym1 ≠ -β₁ * v₁ - By₁) := by
  norm_num

end ErrataCounterexamples

/-! ### 2. Concrete Intended-Domain Non-Vacuity Witnesses (Theorems 1, 2, and 3) -/

section NonVacuity

private lemma witness1_cfl_stage
    (dx dt θ : ℝ) (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hlam : dt / dx = 1 / 4)
    (B u₀ v₀ : ℤ → ℝ) (hB : Monotone B) (hB_bound : ∀ i j : ℤ, B j - B i ≤ 1)
    (hα : ∀ j, |discreteSlope dx u₀ j| ≤ 1) (hv0 : ∀ j, v₀ j = 1 / 10)
    (Θ : ℤ → ℝ) (hΘ : ∀ j, 0 ≤ Θ j ∧ Θ j ≤ 1) (j : ℤ) :
    (dt / dx) * adaptiveStageV dx dt θ Θ B u₀ v₀ j ≤ 1 / 2 := by
  rw [adaptiveStageV_def, hlam]
  have hmul1 : ∀ k, θ * Θ k ≤ 1 := fun k ↦ by
    have hk := hΘ k
    calc θ * Θ k ≤ 1 * Θ k := mul_le_mul_of_nonneg_right hθ1 hk.1
      _ = Θ k := one_mul _
      _ ≤ 1 := hk.2
  have hv_const : ∀ idx : ℤ, adaptiveLeft θ Θ v₀ idx = 1 / 10 ∧
      adaptiveRight θ Θ v₀ idx = 1 / 10 := fun idx ↦ by
    have hv_eq : v₀ = fun _ ↦ 1 / 10 := funext hv0
    have hms : musclSlope θ v₀ idx = 0 := by
      simp [musclSlope_def, hv_eq]
    rw [adaptiveLeft_def, adaptiveRight_def, hms, hv_eq]
    simp
  have ha_bd : ∀ k : ℤ, |adaptiveLeft θ Θ (discreteSlope dx u₀) k| ≤ 1 ∧
      |adaptiveRight θ Θ (discreteSlope dx u₀) k| ≤ 1 := fun k ↦ by
    have hL : |adaptiveLeft θ Θ (discreteSlope dx u₀) k| ≤ 1 := by
      rw [adaptiveLeft_def, musclSlope_def, abs_le]
      have h_mem := (muscl_mem_Icc_min_max (mul_nonneg hθ0 (hΘ k).1)
        (hmul1 k) (discreteSlope dx u₀) k).1
      rw [musclLeft_def, musclSlope_def] at h_mem
      have hlo := (abs_le.mp (hα k)).1
      have hlp := (abs_le.mp (hα (k + 1))).1
      have hho := (abs_le.mp (hα k)).2
      have hhp := (abs_le.mp (hα (k + 1))).2
      exact ⟨by linarith [le_min hlo hlp], by linarith [max_le hho hhp]⟩
    have hR : |adaptiveRight θ Θ (discreteSlope dx u₀) k| ≤ 1 := by
      rw [adaptiveRight_def, musclSlope_def, abs_le]
      have h_mem := (muscl_mem_Icc_min_max (mul_nonneg hθ0 (hΘ k).1)
        (hmul1 k) (discreteSlope dx u₀) (k - 1)).2
      rw [musclRight_def, musclSlope_def, show k - 1 + 1 = k by ring] at h_mem
      have hlm := (abs_le.mp (hα (k - 1))).1
      have hlo := (abs_le.mp (hα k)).1
      have hhm := (abs_le.mp (hα (k - 1))).2
      have hho := (abs_le.mp (hα k)).2
      exact ⟨by linarith [le_min hlm hlo], by linarith [max_le hhm hho]⟩
    exact ⟨hL, hR⟩
  have hB_low_pivot : B (j - 1) ≤ adaptiveLeft θ Θ B (j - 1) ∧
      B (j - 1) ≤ adaptiveRight θ Θ B j := by
    have h1 := (muscl_mem_Icc_min_max (mul_nonneg hθ0 (hΘ (j - 1)).1)
      (hmul1 (j - 1)) B (j - 1)).1.1
    have h2 := (muscl_mem_Icc_min_max (mul_nonneg hθ0 (hΘ j).1)
      (hmul1 j) B (j - 1)).2.1
    rw [musclLeft_def, musclSlope_def, show j - 1 + 1 = j by ring] at h1
    rw [musclRight_def, musclSlope_def, show j - 1 + 1 = j by ring] at h2
    rw [adaptiveLeft_def, adaptiveRight_def, musclSlope_def, musclSlope_def,
      show j - 1 + 1 = j by ring]
    have hmin := le_min le_rfl (hB (by omega : j - 1 ≤ j))
    exact ⟨by linarith, by linarith⟩
  have hB_up_pivot : adaptiveLeft θ Θ B j ≤ B (j + 1) ∧
      adaptiveRight θ Θ B (j + 1) ≤ B (j + 1) := by
    have h1 := (muscl_mem_Icc_min_max (mul_nonneg hθ0 (hΘ j).1)
      (hmul1 j) B j).1.2
    have h2 := (muscl_mem_Icc_min_max (mul_nonneg hθ0 (hΘ (j + 1)).1)
      (hmul1 (j + 1)) B j).2.2
    rw [musclLeft_def, musclSlope_def] at h1
    rw [musclRight_def, musclSlope_def, show j + 1 - 1 = j by ring,
      show j + 1 + 1 = j + 2 by ring] at h2
    rw [adaptiveLeft_def, adaptiveRight_def, musclSlope_def, musclSlope_def,
      show j + 1 - 1 = j by ring, show j + 1 + 1 = j + 2 by ring]
    have hmax := max_le (hB (by omega : j ≤ j + 1)) le_rfl
    exact ⟨by linarith, by linarith⟩
  have hhi_low :
      fluxH (adaptiveLeft θ Θ (discreteSlope dx u₀) (j - 1)) (adaptiveLeft θ Θ v₀ (j - 1))
          (adaptiveRight θ Θ (discreteSlope dx u₀) j) (adaptiveRight θ Θ v₀ j)
          (adaptiveLeft θ Θ B (j - 1)) (adaptiveRight θ Θ B j) ≤
        1 / 10 - B (j - 1) := by
    rw [(hv_const (j - 1)).1, (hv_const j).2]
    have hle := fluxH_le_upper
      (a := adaptiveLeft θ Θ (discreteSlope dx u₀) (j - 1))
      (c := adaptiveRight θ Θ (discreteSlope dx u₀) j)
      (e₁ := adaptiveLeft θ Θ B (j - 1)) (e₂ := adaptiveRight θ Θ B j)
      (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hpiv : B (j - 1) ≤ min (adaptiveLeft θ Θ B (j - 1)) (adaptiveRight θ Θ B j) :=
      le_min hB_low_pivot.1 hB_low_pivot.2
    have hmax : max (-adaptiveLeft θ Θ (discreteSlope dx u₀) (j - 1)) 0 ≤ 1 :=
      max_le (by linarith [(abs_le.mp (ha_bd (j - 1)).1).1]) (by norm_num)
    linarith
  have hlo_up :
      -(1 / 10 : ℝ) - B (j + 1) ≤
        fluxH (adaptiveLeft θ Θ (discreteSlope dx u₀) j) (adaptiveLeft θ Θ v₀ j)
          (adaptiveRight θ Θ (discreteSlope dx u₀) (j + 1)) (adaptiveRight θ Θ v₀ (j + 1))
          (adaptiveLeft θ Θ B j) (adaptiveRight θ Θ B (j + 1)) := by
    rw [(hv_const j).1, (hv_const (j + 1)).2]
    have hge := fluxH_ge_lower
      (a := adaptiveLeft θ Θ (discreteSlope dx u₀) j)
      (c := adaptiveRight θ Θ (discreteSlope dx u₀) (j + 1))
      (e₁ := adaptiveLeft θ Θ B j) (e₂ := adaptiveRight θ Θ B (j + 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hpiv : max (adaptiveLeft θ Θ B j) (adaptiveRight θ Θ B (j + 1)) ≤ B (j + 1) :=
      max_le hB_up_pivot.1 hB_up_pivot.2
    have hmax : max (adaptiveRight θ Θ (discreteSlope dx u₀) (j + 1)) 0 ≤ 1 :=
      max_le (by linarith [(abs_le.mp (ha_bd (j + 1)).2).2]) (by norm_num)
    linarith
  have hS : exchangeSource (adaptiveLeft θ Θ (discreteSlope dx u₀) j) (adaptiveLeft θ Θ v₀ j) ≤
      0 := by
    rw [exchangeSource_def, (hv_const j).1]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (ha_bd j).1)
  have hdtS : dt *
      exchangeSource (adaptiveLeft θ Θ (discreteSlope dx u₀) j) (adaptiveLeft θ Θ v₀ j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdt hS
  have hB_gap := hB_bound (j - 1) (j + 1)
  have hv0j := hv0 j
  linarith

/-- Concrete non-degenerate intended-domain stability witness on $\Omega = (0, 1)$
($\Delta x = 1/10$, $\Delta t = 1/40$, $\theta = 1/2$, clamped tent profile $u_0 \ge 0$ with
$|\alpha_0| \le 1$, constant positive rolling layer $v_0 \equiv 1/10$, and bounded nondecreasing
source $B_i \in [0, 1]$ supported on $(0, 1)$) jointly instantiating all 11 hypotheses of
`secondOrder_stability` and `adaptive_stability` and verifying non-equilibrium conclusions. -/
theorem intendedDomain_witness_theorem1 :
    let dx : ℝ := 1 / 10
    let dt : ℝ := 1 / 40
    let θ : ℝ := 1 / 2
    let B : ℤ → ℝ := fun i ↦ min 1 (max 0 (((i : ℝ) - 1 / 2) * dx))
    let u₀ : ℤ → ℝ := fun i ↦ max (steadyStateU dx 5 i) 0
    let v₀ : ℤ → ℝ := fun _ ↦ 1 / 10
    (0 < dx ∧ 0 ≤ dt ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ Monotone B) ∧
    (∀ j, |discreteSlope dx u₀ j| ≤ 1) ∧
    (∀ j, 0 ≤ u₀ j) ∧
    (∀ j, 0 ≤ v₀ j) ∧
    (∀ j, (dt / dx) * v₀ j ≤ 1 / 2) ∧
    (∀ j, (dt / dx) * rkStep1V dx dt θ B u₀ v₀ j ≤ 1 / 2) ∧
    (∀ j, (dt / dx) * adaptiveStageV dx dt θ (cellIndicator dx B u₀ v₀) B u₀ v₀ j ≤ 1 / 2) ∧
    (dt / dx ≤ 1 / 2 - dt) ∧
    (u₀ 5 = 1 / 2 ∧ B 0 = 0 ∧ B 11 = 1) ∧
    ((∀ i, |secondOrderStepAlpha dx dt θ B u₀ v₀ i| ≤ 1) ∧
      (∀ i, u₀ i ≤ secondOrderStepU dx dt θ B u₀ v₀ i ∧ 0 ≤ secondOrderStepU dx dt θ B u₀ v₀ i) ∧
      (∀ i, 0 ≤ secondOrderStepV dx dt θ B u₀ v₀ i)) ∧
    ((∀ i, |discreteSlope dx (adaptiveStepU dx dt θ B u₀ v₀) i| ≤ 1) ∧
      (∀ i, u₀ i ≤ adaptiveStepU dx dt θ B u₀ v₀ i ∧ 0 ≤ adaptiveStepU dx dt θ B u₀ v₀ i) ∧
      (∀ i, 0 ≤ adaptiveStepV dx dt θ B u₀ v₀ i)) := by
  dsimp only
  set dx : ℝ := 1 / 10
  set dt : ℝ := 1 / 40
  set θ : ℝ := 1 / 2
  set B : ℤ → ℝ := fun i ↦ min 1 (max 0 (((i : ℝ) - 1 / 2) * dx))
  set u₀ : ℤ → ℝ := fun i ↦ max (steadyStateU dx 5 i) 0
  set v₀ : ℤ → ℝ := fun _ ↦ 1 / 10
  have hdx : (0 : ℝ) < dx := by norm_num [dx]
  have hdt : (0 : ℝ) ≤ dt := by norm_num [dt]
  have hθ0 : (0 : ℝ) ≤ θ := by norm_num [θ]
  have hθ1 : θ ≤ 1 := by norm_num [θ]
  have hB : Monotone B := by
    intro i j hij
    have hijR : (i : ℝ) ≤ (j : ℝ) := Int.cast_le.mpr hij
    have hmul : ((i : ℝ) - 1 / 2) * dx ≤ ((j : ℝ) - 1 / 2) * dx := by nlinarith
    exact min_le_min le_rfl (max_le_max le_rfl hmul)
  have hB_bound : ∀ i j : ℤ, B j - B i ≤ 1 := fun i j ↦ by
    have h1 : B j ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ B i := le_min (by norm_num) (le_max_left _ _)
    linarith
  have hα : ∀ j, |discreteSlope dx u₀ j| ≤ 1 := by
    intro j
    rw [discreteSlope_def]
    have hstep : |u₀ j - u₀ (j - 1)| ≤ dx := by
      have hss : ∀ k, steadyStateU dx 5 k - steadyStateU dx 5 (k - 1) ≤ dx ∧
          -(dx) ≤ steadyStateU dx 5 k - steadyStateU dx 5 (k - 1) := fun k ↦ by
        rw [steadyStateU_def, steadyStateU_def]
        by_cases hk1 : k ≤ 5 <;> by_cases hk2 : k - 1 ≤ 5
        · simp only [hk1, hk2, ↓reduceIte, Int.cast_sub, Int.cast_one]
          constructor <;> linarith
        · omega
        · have hk : k = 6 := by omega
          rw [hk]; norm_num [dx]
        · simp only [hk1, hk2, ↓reduceIte, Int.cast_sub, Int.cast_one]
          constructor <;> linarith
      obtain ⟨hup, hlo⟩ := hss j
      dsimp only [u₀]
      rcases le_total (steadyStateU dx 5 j) 0 with ha | ha <;>
        rcases le_total (steadyStateU dx 5 (j - 1)) 0 with hb | hb
      · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact hdx.le
      · rw [max_eq_right ha, max_eq_left hb, abs_le]; constructor <;> linarith
      · rw [max_eq_left ha, max_eq_right hb, abs_le]; constructor <;> linarith
      · rw [max_eq_left ha, max_eq_left hb, abs_le]; exact ⟨hlo, hup⟩
    rw [abs_div, abs_of_pos hdx, div_le_one hdx]
    exact hstep
  have hu : ∀ j, 0 ≤ u₀ j := fun j ↦ le_max_right _ _
  have hv : ∀ j, 0 ≤ v₀ j := fun _ ↦ by norm_num [v₀]
  have hcfl1 : ∀ j, (dt / dx) * v₀ j ≤ 1 / 2 := fun _ ↦ by norm_num [dt, dx, v₀]
  have hcfl2 : dt / dx ≤ 1 / 2 - dt := by norm_num [dt, dx]
  have hcfl1_star : ∀ j, (dt / dx) * rkStep1V dx dt θ B u₀ v₀ j ≤ 1 / 2 := fun j ↦ by
    have heq : rkStep1V dx dt θ B u₀ v₀ j = adaptiveStageV dx dt θ (fun _ ↦ 1) B u₀ v₀ j := by
      rw [rkStep1V_def, adaptiveStageV_def]
      simp only [adaptiveLeft_def, adaptiveRight_def, musclLeft_def, musclRight_def, mul_one]
    rw [heq]
    exact witness1_cfl_stage dx dt θ hdt hθ0 hθ1 (by norm_num [dt, dx])
      B u₀ v₀ hB hB_bound hα (fun _ ↦ rfl) (fun _ ↦ 1)
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩) j
  have hcfl1_adapt : ∀ j,
      (dt / dx) * adaptiveStageV dx dt θ (cellIndicator dx B u₀ v₀) B u₀ v₀ j ≤ 1 / 2 :=
    fun j ↦ witness1_cfl_stage dx dt θ hdt hθ0 hθ1 (by norm_num [dt, dx])
      B u₀ v₀ hB hB_bound hα (fun _ ↦ rfl) (cellIndicator dx B u₀ v₀)
      (fun k ↦ cellIndicator_mem_Icc dx B u₀ v₀ k) j
  refine ⟨⟨hdx, hdt, hθ0, hθ1, hB⟩, hα, hu, hv, hcfl1, hcfl1_star, hcfl1_adapt, hcfl2, ?_,
    secondOrder_stability hdx hdt hθ0 hθ1 hB hα hu hv hcfl1 hcfl1_star hcfl2,
    adaptive_stability hdx hdt hθ0 hθ1 hB hα hu hv hcfl1 hcfl1_adapt hcfl2⟩
  dsimp only [u₀, B, dx]
  norm_num [steadyStateU_def]

/-- Concrete non-degenerate intended-domain witness on the 1D open-table steady state
($K = 10$, $M = 20$, $\Delta x = 1/20$, $\Delta t = 1/100$, $\lambda = 1/5$, $\theta = 1/2$,
$f \equiv 1$) jointly satisfying every hypothesis of `secondOrder_wellBalanced_u_not_v`,
`secondOrder_wellBalanced_u`, `secondOrder_not_wellBalanced_v`, and `adaptive_wellBalanced`:
$\overline{u}_{10 + 1/2} = 1/2$, $\overline{v}_1 = 19/40$, the second-order scheme preserves
$\overline{u}$ while perturbing $\overline{v}_{10}$ by $+9/2000 \ne 0$, and the adaptive scheme
preserves $(\overline{u}, \overline{v})$ identically. -/
theorem intendedDomain_witness_theorem2_3 :
    let dx : ℝ := 1 / 20
    let dt : ℝ := 1 / 100
    let θ : ℝ := 1 / 2
    let K : ℤ := 10
    let B := unitSourceB dx
    let u := steadyStateU dx K
    let v := unitSourceSteadyV dx K
    (0 < dx ∧ 0 < dt ∧ 0 < θ ∧ θ ≤ 1 ∧ dt / dx ≤ 1 / 2 ∧ (K : ℝ) * dx = 1 / 2) ∧
    (u K = 1 / 2 ∧ v 1 = 19 / 40) ∧
    (∀ i, secondOrderStepU dx dt θ B u v i = u i) ∧
    (secondOrderStepV dx dt θ B u v K = v K + 9 / 2000 ∧
      secondOrderStepV dx dt θ B u v K ≠ v K) ∧
    (∀ i, adaptiveStepU dx dt θ B u v i = u i ∧ adaptiveStepV dx dt θ B u v i = v i) := by
  dsimp only
  have hdx : (0 : ℝ) < 1 / 20 := by norm_num
  have hdt : (0 : ℝ) < 1 / 100 := by norm_num
  have hθ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hcfl : (1 / 100 : ℝ) / (1 / 20) ≤ 1 / 2 := by norm_num
  have hcfl_2θ : 2 * (1 / 2 : ℝ) * ((1 / 100 : ℝ) / (1 / 20)) ≤ 1 := by norm_num
  have hK : ((10 : ℤ) : ℝ) * (1 / 20 : ℝ) = 1 / 2 := by norm_num
  obtain ⟨hu_wb, hvK_ne, _⟩ := secondOrder_wellBalanced_u_not_v hdx hdt hθ0 hθ1 hcfl hK
  refine ⟨⟨hdx, hdt, hθ0, hθ1, hcfl, hK⟩, ?_, hu_wb, ?_, ?_⟩
  · constructor
    · simp [steadyStateU_def]; norm_num
    · simp [unitSourceSteadyV_def, cellCenter1D_def]; norm_num
  · have h := secondOrder_not_wellBalanced_v_exact hdx hdt hθ0 hθ1 hcfl_2θ hK 10
    simp only [true_or, ↓reduceIte] at h
    have hnum : (1 / 2 : ℝ) * (1 / 100) * (1 - (1 / 100) / (1 / 20) / 2) = 9 / 2000 := by
      norm_num
    rw [hnum] at h
    exact ⟨h, hvK_ne⟩
  · intro i
    exact adaptive_wellBalanced_unitSource hdx (1 / 100) (1 / 2) hK i

end NonVacuity

end Papers.arxiv_2310_13971
