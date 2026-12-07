module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aekta Aggarwal, Veerappa Gowda G. D., Sudarshan Kumar K, "A well-balanced second-order finite
volume approximation for a coupled system of granular flow", arXiv:2310.13971 (v2),
https://arxiv.org/abs/2310.13971. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_13971.Schemes1D

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Well-Balanced Property of Second-Order and Adaptive 1D Schemes

Formalizes Sections 4 and 5 (Theorems 2 and 3) of Aggarwal, Gowda, and Kumar (`arXiv:2310.13971v2`):

1. **Exact discrete steady states (Section 4, lines 786–799)**:
   - `steadyStateU`, `steadyStateAlpha`, `steadyStateV`: the open-table discrete steady-state
     profile $(\overline{u}_{i+1/2}, \overline{\alpha}_i, \overline{v}_i)$ for an arbitrary
     nondecreasing integrated source $B : \mathbb{Z} \to \mathbb{R}$ centered at crest index
     $K \in \mathbb{Z}$ with crest flux value $B_* = \tfrac{1}{2}(B_K + B_{K+1})$.
   - `unitSourceB`, `unitSourceSteadyV`: specialization to $f \equiv 1$ on $[0, 1]$ with
     $x_{i+1/2} = i \Delta x$, $x_i = (i - \tfrac{1}{2})\Delta x$, $x_{K+1/2} = \tfrac{1}{2}$,
     recovering the discrete unit-source steady state verbatim
     ($\overline{v}_i = \tfrac{1}{2} - x_i$ for $i \le K$ and $x_i - \tfrac{1}{2}$ for $i > K$).
2. **Theorem 2 — Second-order scheme is well-balanced in $u$ but not in $v$**:
   - `secondOrder_wellBalanced_u`: for every crest $K$, nondecreasing $B$, $\Delta x > 0$,
     $\Delta t \ge 0$ satisfying `dt / dx ≤ 1 / 2`, and $\theta \in [0, 1]$, the second-order
     scheme (Section 2.2) preserves $\overline{u}$ identically:
     $u_{i+1/2}^1 = \overline{u}_{i+1/2}$ for all $i \in \mathbb{Z}$.
   - `secondOrder_not_wellBalanced_v_exact`, `secondOrder_not_wellBalanced_v`, and
     `secondOrder_wellBalanced_u_not_v`: for $f \equiv 1$ ($B_i = x_i$), $\theta \in (0, 1]$,
     $\Delta x > 0$, $\Delta t > 0$ with $2\theta\lambda \le 1$ (which includes every
     CFL-admissible pair $\lambda \le \tfrac{1}{2}$), gives the exact one-step perturbation
     $v_i^1 - \overline{v}_i$ at every cell $i \in \mathbb{Z}$ and proves
     $u_{i+1/2}^1 = \overline{u}_{i+1/2}$ for all $i \in \mathbb{Z}$ while
     $v_K^1 \ne \overline{v}_K$ and $v_{K+1}^1 \ne \overline{v}_{K+1}$.
3. **Theorem 3 (Section 5) — Adaptive $\mathrm{SO}\text{-}\Theta$ scheme is well-balanced and
   second-order accurate away from steady state**:
   - `firstOrder_wellBalanced`: proves from first principles that the first-order fluxes satisfy
     $G_{i+1/2}^0 = 0$ and $H_{i+1/2}^0 = -B_*$ (constant across all interfaces) for every
     nondecreasing $B$, hence the first-order scheme (Section 2.1) is exactly well-balanced.
   - `cellIndicator_steadyState_eq_zero`: deduces $\mathcal{E}_{i+1/2}^0 = 0$,
     $\mathcal{E}_i^0 = 0$, and $\Theta_i^0 = 0$ identically at any discrete steady state.
   - `adaptive_wellBalanced`: proves $(u_{i+1/2}^1, v_i^1) = (\overline{u}_{i+1/2},
     \overline{v}_i)$ for all $i \in \mathbb{Z}$ under the adaptive scheme (Section 5) for every
     nondecreasing $B$ (including the $f \equiv 1$ steady-state case).
   - `smoothIndicator_tendsto_one` and `adaptiveLeft_sub_musclLeft_abs_le` /
     `adaptiveRight_sub_musclRight_abs_le`: proves rigorously that whenever the residual
     $\mathcal{E}_i^n \ne 0$, $\Theta_i^n = (\mathcal{E}_i^n)^2 / ((\mathcal{E}_i^n)^2 + \Delta x^2)
     = 1 - O(\Delta x^2) \to 1$ as $\Delta x \to 0$, so the adaptive scheme approaches the
     second-order MUSCL scheme (Section 2.2) at order $O(\Delta x^2)$ away from steady state.

## Main declarations

- `Papers.arxiv_2310_13971`: `steadyStateU`, `steadyStateAlpha`,
  `steadyStateV`, `discreteSlope_steadyStateU`, `unitSourceB`, `unitSourceSteadyV`,
  `steadyStateV_unitSourceB`, `fluxG_steadyStateAlpha`, `firstOrder_fluxH_steadyState`,
  `firstOrder_wellBalanced`, `rkStep1V_steadyState_nonneg`, `secondOrder_wellBalanced_u`,
  `rkStep1V_unitSourceSteady`, `secondOrder_not_wellBalanced_v_exact`,
  `secondOrder_not_wellBalanced_v`, `secondOrder_wellBalanced_u_not_v`,
  `cellIndicator_steadyState_eq_zero`, `adaptive_wellBalanced`, `adaptive_wellBalanced_unitSource`,
  `smoothIndicator_sub_one_abs_le`, `smoothIndicator_tendsto_one`,
  `adaptiveLeft_sub_musclLeft_abs_le`, `adaptiveRight_sub_musclRight_abs_le`.

## Source correspondence

- `arxive.tex` (`arXiv:2310.13971v2`):
  - Section 4, Theorem 2 (lines 780–1416): steady-state profiles and stage-1/stage-2 perturbation.
  - Section 5, Theorem 3 (unlabelled theorem at line 1487; indicator and adaptive scheme at
    lines 1426–1464).

## Formalization Notes

- In the proof of Theorem 2, two intermediate case tables contain algebraic sign
  and index slips (specifically `H_{i+1/2}^0` for $i \le K - 2$ and the $i = K - 1$ sign in
  $v_i^{0,*}$, plus the $i \ge K + 3$ branch in $H_{i+1/2}^{0,*} - H_{i-1/2}^{0,*}$). The theorem
  conclusion itself (`u^1 = \bar u` and `v^1 ≠ \bar v` for $\theta \ne 0$) is true; we prove both
  the theorem and the corrected exact one-step formulas (`secondOrder_not_wellBalanced_v_exact`)
  and document the intermediate-step slips in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_13971

/-! ### 1. Exact Discrete Steady States for 1D Open-Table Granular Flow -/

section SteadyStates

/-- Discrete steady-state standing-layer profile $\overline{u}_{i+1/2}$ centered at crest index
$K \in \mathbb{Z}$ with grid spacing $\Delta x$: $\overline{u}_{i+1/2} = i \Delta x$ for $i \le K$
and $(2K - i)\Delta x$ for $i > K$. When $K \Delta x = \tfrac{1}{2}$, this equals
$\min(x_{i+1/2}, 1 - x_{i+1/2})$. -/
noncomputable def steadyStateU (dx : ℝ) (K i : ℤ) : ℝ :=
  if i ≤ K then (i : ℝ) * dx else (2 * (K : ℝ) - (i : ℝ)) * dx

/-- Definitional unfolding of `steadyStateU`. -/
theorem steadyStateU_def (dx : ℝ) (K i : ℤ) :
    steadyStateU dx K i = if i ≤ K then (i : ℝ) * dx else (2 * (K : ℝ) - (i : ℝ)) * dx := by rfl

/-- Discrete steady-state slope $\overline{\alpha}_i = 1$ for $i \le K$ and $-1$ for $i > K$. -/
def steadyStateAlpha (K i : ℤ) : ℝ :=
  if i ≤ K then 1 else -1

/-- Definitional unfolding of `steadyStateAlpha`. -/
theorem steadyStateAlpha_def (K i : ℤ) :
    steadyStateAlpha K i = if i ≤ K then 1 else -1 := by rfl

/-- The discrete finite-difference slope of `steadyStateU dx K` equals `steadyStateAlpha K` for
every $\Delta x \ne 0$. -/
theorem discreteSlope_steadyStateU {dx : ℝ} (hdx : dx ≠ 0) (K i : ℤ) :
    discreteSlope dx (steadyStateU dx K) i = steadyStateAlpha K i := by
  rw [discreteSlope_def, steadyStateU_def, steadyStateU_def, steadyStateAlpha_def]
  by_cases hi : i ≤ K
  · have him : i - 1 ≤ K := by omega
    simp only [hi, him, ↓reduceIte, Int.cast_sub, Int.cast_one]
    field_simp [hdx]
    ring
  · by_cases him : i - 1 ≤ K
    · have hik : i = K + 1 := by omega
      subst hik
      simp only [show ¬(K + 1 ≤ K) by omega, show K + 1 - 1 ≤ K by omega, ↓reduceIte,
        Int.cast_add, Int.cast_sub, Int.cast_one]
      field_simp [hdx]
      ring
    · simp only [hi, him, ↓reduceIte, Int.cast_sub, Int.cast_one]
      field_simp [hdx]
      ring

/-- General discrete steady-state rolling layer $\overline{v}_i$ for any integrated source
$B : \mathbb{Z} \to \mathbb{R}$ and crest index $K$:
$\overline{v}_i = B_* - B_i$ for $i \le K$ and $B_i - B_*$ for $i > K$, where
$B_* = \tfrac{1}{2}(B_K + B_{K+1})$. -/
noncomputable def steadyStateV (B : ℤ → ℝ) (K i : ℤ) : ℝ :=
  let Bstar := (B K + B (K + 1)) / 2
  if i ≤ K then Bstar - B i else B i - Bstar

/-- Definitional unfolding of `steadyStateV`. -/
theorem steadyStateV_def (B : ℤ → ℝ) (K i : ℤ) :
    steadyStateV B K i =
      if i ≤ K then (B K + B (K + 1)) / 2 - B i else B i - (B K + B (K + 1)) / 2 := by rfl

/-- Nonnegativity of `steadyStateV B K` for any nondecreasing integrated source $B$. -/
theorem steadyStateV_nonneg {B : ℤ → ℝ} (hB : Monotone B) (K i : ℤ) :
    0 ≤ steadyStateV B K i := by
  rw [steadyStateV_def]
  split_ifs with hi
  · have h1 : B i ≤ B K := hB hi
    have h2 : B K ≤ B (K + 1) := hB (by omega)
    linarith
  · have h1 : B K ≤ B (K + 1) := hB (by omega)
    have h2 : B (K + 1) ≤ B i := hB (by omega)
    linarith

/-- Integrated unit source $B_i = x_i = (i - \tfrac{1}{2})\Delta x$ corresponding to
$f \equiv 1$. -/
noncomputable def unitSourceB (dx : ℝ) (i : ℤ) : ℝ :=
  cellCenter1D dx i

/-- Definitional unfolding of `unitSourceB`. -/
theorem unitSourceB_def (dx : ℝ) (i : ℤ) :
    unitSourceB dx i = ((i : ℝ) - 1 / 2) * dx := by rw [unitSourceB, cellCenter1D_def]

/-- `unitSourceB dx` is monotone nondecreasing when $\Delta x \ge 0$. -/
theorem monotone_unitSourceB {dx : ℝ} (hdx : 0 ≤ dx) : Monotone (unitSourceB dx) := by
  intro i j hij
  rw [unitSourceB_def, unitSourceB_def]
  have hijR : (i : ℝ) ≤ (j : ℝ) := Int.cast_le.mpr hij
  nlinarith

/-- Unit-source discrete steady state:
$\overline{v}_i = \tfrac{1}{2} - x_i$ for $i \le K$ and $x_i - \tfrac{1}{2}$ for $i > K$. -/
noncomputable def unitSourceSteadyV (dx : ℝ) (K i : ℤ) : ℝ :=
  if i ≤ K then 1 / 2 - cellCenter1D dx i else cellCenter1D dx i - 1 / 2

/-- Definitional unfolding of `unitSourceSteadyV`. -/
theorem unitSourceSteadyV_def (dx : ℝ) (K i : ℤ) :
    unitSourceSteadyV dx K i =
      if i ≤ K then 1 / 2 - cellCenter1D dx i else cellCenter1D dx i - 1 / 2 := by rfl

/-- When $x_{K+1/2} = K \Delta x = \tfrac{1}{2}$, the general steady state
`steadyStateV (unitSourceB dx) K` coincides identically with `unitSourceSteadyV dx K`. -/
theorem steadyStateV_unitSourceB {dx : ℝ} {K : ℤ} (hK : (K : ℝ) * dx = 1 / 2) (i : ℤ) :
    steadyStateV (unitSourceB dx) K i = unitSourceSteadyV dx K i := by
  rw [steadyStateV_def, unitSourceSteadyV_def]
  have hmid : (unitSourceB dx K + unitSourceB dx (K + 1)) / 2 = 1 / 2 := by
    rw [unitSourceB_def, unitSourceB_def, Int.cast_add, Int.cast_one]
    linarith
  rw [hmid, unitSourceB_def, cellCenter1D_def]

/-- The MUSCL slope of `steadyStateAlpha K` vanishes at every cell $i \in \mathbb{Z}$, because
$\overline{\alpha}$ is piecewise constant with a single jump at $K + 1/2$. -/
theorem musclSlope_steadyStateAlpha (θ : ℝ) (K i : ℤ) :
    musclSlope θ (steadyStateAlpha K) i = 0 := by
  rw [musclSlope_def, steadyStateAlpha_def, steadyStateAlpha_def, steadyStateAlpha_def]
  by_cases hi : i ≤ K
  · have him : i - 1 ≤ K := by omega
    simp [hi, him]
  · have hip : ¬(i + 1 ≤ K) := by omega
    simp [hi, hip]

@[simp, grind =]
theorem musclLeft_steadyStateAlpha (θ : ℝ) (K i : ℤ) :
    musclLeft θ (steadyStateAlpha K) i = steadyStateAlpha K i := by
  rw [musclLeft_def, musclSlope_steadyStateAlpha, mul_zero, add_zero]

@[simp, grind =]
theorem musclRight_steadyStateAlpha (θ : ℝ) (K i : ℤ) :
    musclRight θ (steadyStateAlpha K) i = steadyStateAlpha K i := by
  rw [musclRight_def, musclSlope_steadyStateAlpha, mul_zero, sub_zero]

@[simp, grind =]
theorem abs_steadyStateAlpha (K i : ℤ) : |steadyStateAlpha K i| = 1 := by
  rw [steadyStateAlpha_def]
  split_ifs <;> norm_num

end SteadyStates

/-! ### 2. First-Order Well-Balancedness and Steady-State Indicator Vanishing -/

section FirstOrderWellBalanced

/-- At any discrete steady state $(\overline{\alpha}, \overline{v})$ with $\overline{v} \ge 0$,
the standing-layer numerical flux $G(\overline{\alpha}_i, b, \overline{\alpha}_{i+1}, d)$ vanishes
for any nonnegative $b, d$. -/
theorem fluxG_steadyStateAlpha {K i : ℤ} {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    fluxG (steadyStateAlpha K i) b (steadyStateAlpha K (i + 1)) d = 0 := by
  rw [steadyStateAlpha_def, steadyStateAlpha_def]
  by_cases hi : i ≤ K
  · by_cases hip : i + 1 ≤ K
    · simp only [hi, hip, ↓reduceIte]
      exact fluxG_one_one hd
    · simp only [hi, hip, ↓reduceIte]
      exact fluxG_one_neg_one b d
  · have hip : ¬(i + 1 ≤ K) := by omega
    simp only [hi, hip, ↓reduceIte]
    exact fluxG_neg_one_neg_one hb

/-- At any discrete steady state $(\overline{\alpha}, \overline{v})$ with integrated source $B$,
the first-order rolling-layer flux $H_{i+1/2}^0$ is spatially constant and equals
$-B_* = -\tfrac{1}{2}(B_K + B_{K+1})$. -/
theorem firstOrder_fluxH_steadyState (B : ℤ → ℝ) (K i : ℤ) :
    fluxH (steadyStateAlpha K i) (steadyStateV B K i)
      (steadyStateAlpha K (i + 1)) (steadyStateV B K (i + 1)) (B i) (B (i + 1)) =
      -((B K + B (K + 1)) / 2) := by
  rw [steadyStateAlpha_def, steadyStateAlpha_def, steadyStateV_def, steadyStateV_def]
  by_cases hi : i ≤ K
  · by_cases hip : i + 1 ≤ K
    · simp only [hi, hip, ↓reduceIte]
      rw [fluxH_of_pos_of_nonneg (by norm_num) (by norm_num)]
      ring
    · have hik : i = K := by omega
      rw [hik]
      simp only [le_rfl, show ¬(K + 1 ≤ K) by omega, ↓reduceIte]
      rw [fluxH_of_pos_of_neg (by norm_num) (by norm_num)]
      ring
  · have hip : ¬(i + 1 ≤ K) := by omega
    simp only [hi, hip, ↓reduceIte]
    rw [fluxH_of_nonpos_of_neg (by norm_num) (by norm_num)]
    ring

/-- The first-order scheme is exactly well-balanced on the discrete steady state
$(\overline{u}, \overline{v})$ for every nondecreasing integrated source $B$ and $\Delta x \ne 0$.
-/
theorem firstOrder_wellBalanced {dx : ℝ} (hdx : dx ≠ 0) (dt : ℝ) {B : ℤ → ℝ} (hB : Monotone B)
    (K i : ℤ) :
    firstOrderStepU dx dt (steadyStateU dx K) (steadyStateV B K) i = steadyStateU dx K i ∧
    firstOrderStepV dx dt B (steadyStateU dx K) (steadyStateV B K) i = steadyStateV B K i := by
  constructor
  · rw [firstOrderStepU_def, discreteSlope_steadyStateU hdx, discreteSlope_steadyStateU hdx,
      fluxG_steadyStateAlpha (steadyStateV_nonneg hB K i) (steadyStateV_nonneg hB K (i + 1)),
      mul_zero, sub_zero]
  · rw [firstOrderStepV_def]
    simp only [discreteSlope_steadyStateU hdx]
    have hHm : fluxH (steadyStateAlpha K (i - 1)) (steadyStateV B K (i - 1))
        (steadyStateAlpha K i) (steadyStateV B K i) (B (i - 1)) (B i) =
        -((B K + B (K + 1)) / 2) := by
      simpa [show i - 1 + 1 = i by ring] using firstOrder_fluxH_steadyState B K (i - 1)
    rw [firstOrder_fluxH_steadyState B K i, hHm]
    have hS : exchangeSource (steadyStateAlpha K i) (steadyStateV B K i) = 0 :=
      exchangeSource_of_abs_eq_one (abs_steadyStateAlpha K i) _
    rw [hS]
    ring

/-- At any discrete steady state with nondecreasing $B$ and $\Delta x \ne 0$, the interface
residual, cell residual, and smooth indicator $\Theta_i^0$ all vanish identically. -/
theorem cellIndicator_steadyState_eq_zero {dx : ℝ} (hdx : dx ≠ 0) {B : ℤ → ℝ} (hB : Monotone B)
    (K i : ℤ) :
    interfaceResidual dx B (steadyStateU dx K) (steadyStateV B K) i = 0 ∧
    cellResidual dx B (steadyStateU dx K) (steadyStateV B K) i = 0 ∧
    cellIndicator dx B (steadyStateU dx K) (steadyStateV B K) i = 0 := by
  have hint : ∀ j : ℤ, interfaceResidual dx B (steadyStateU dx K) (steadyStateV B K) j = 0 := by
    intro j
    rw [interfaceResidual_def]
    simp only [discreteSlope_steadyStateU hdx]
    rw [fluxG_steadyStateAlpha (steadyStateV_nonneg hB K j) (steadyStateV_nonneg hB K (j + 1)),
      firstOrder_fluxH_steadyState B K j]
    have hHm : fluxH (steadyStateAlpha K (j - 1)) (steadyStateV B K (j - 1))
        (steadyStateAlpha K j) (steadyStateV B K j) (B (j - 1)) (B j) =
        -((B K + B (K + 1)) / 2) := by
      simpa [show j - 1 + 1 = j by ring] using firstOrder_fluxH_steadyState B K (j - 1)
    rw [hHm]
    simp
  have hcell : cellResidual dx B (steadyStateU dx K) (steadyStateV B K) i = 0 := by
    rw [cellResidual_def, hint (i - 1), hint i, add_zero]
  refine ⟨hint i, hcell, ?_⟩
  rw [cellIndicator_def, hcell, smoothIndicator_zero]

end FirstOrderWellBalanced

/-! ### 3. Theorem 2: Second-Order Scheme Is Well-Balanced in $u$ but Not in $v$ -/

section Theorem2

/-- At any discrete steady state $(\overline{u}, \overline{v})$, $|\overline{\alpha}_j| = 1$
makes the exchange source vanish identically, so the stage-1 rolling layer $v_i^{0,*}$ remains
nonnegative under the un-shifted CFL bound $\Delta t / \Delta x \le \tfrac{1}{2}$. -/
theorem rkStep1V_steadyState_nonneg {dx dt θ : ℝ} {B : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hB : Monotone B) (hcfl : dt / dx ≤ 1 / 2) (K i : ℤ) :
    0 ≤ rkStep1V dx dt θ B (steadyStateU dx K) (steadyStateV B K) i := by
  have hlam : 0 ≤ dt / dx := div_nonneg hdt hdx.le
  have hv0 : ∀ j, 0 ≤ steadyStateV B K j := fun j ↦ steadyStateV_nonneg hB K j
  have hαeq : discreteSlope dx (steadyStateU dx K) = steadyStateAlpha K := by
    funext k; exact discreteSlope_steadyStateU hdx.ne' K k
  rw [rkStep1V_def, hαeq, musclLeft_steadyStateAlpha, musclRight_steadyStateAlpha,
    musclLeft_steadyStateAlpha, musclRight_steadyStateAlpha,
    exchangeSource_of_abs_eq_one (abs_steadyStateAlpha K i), mul_zero, add_zero]
  set vLm := musclLeft θ (steadyStateV B K) (i - 1)
  set vR := musclRight θ (steadyStateV B K) i
  set vL := musclLeft θ (steadyStateV B K) i
  set vRp := musclRight θ (steadyStateV B K) (i + 1)
  have hvLm : 0 ≤ vLm := musclLeft_nonneg_of_nonneg hθ0 hθ1 hv0 (i - 1)
  have hvR : 0 ≤ vR := musclRight_nonneg_of_nonneg hθ0 hθ1 hv0 i
  have hvL : 0 ≤ vL := musclLeft_nonneg_of_nonneg hθ0 hθ1 hv0 i
  have hvRp : 0 ≤ vRp := musclRight_nonneg_of_nonneg hθ0 hθ1 hv0 (i + 1)
  have havg : steadyStateV B K i = (vL + vR) / 2 :=
    (musclLeft_add_musclRight_div_two θ (steadyStateV B K) i).symm
  rw [havg]
  obtain ⟨hbLm, hbR, hbL, hbRp⟩ := muscl_monotone_bound hθ0 hθ1 hB i
  have hHp : fluxH (steadyStateAlpha K i) vL (steadyStateAlpha K (i + 1)) vRp
      (musclLeft θ B i) (musclRight θ B (i + 1)) ≤
      max (-steadyStateAlpha K i) 0 * vL - B i :=
    (fluxH_le_upper hvL hvRp).trans (sub_le_sub_left (le_min hbL hbRp) _)
  have hHm : -(max (steadyStateAlpha K i) 0 * vR) - B i ≤
      fluxH (steadyStateAlpha K (i - 1)) vLm (steadyStateAlpha K i) vR
        (musclLeft θ B (i - 1)) (musclRight θ B i) :=
    (sub_le_sub_left (max_le hbLm hbR) _).trans (fluxH_ge_lower hvLm hvR)
  have hmaxL : max (-steadyStateAlpha K i) 0 ≤ 1 := by
    have h1 := (abs_le.mp (le_of_eq (abs_steadyStateAlpha K i))).1
    exact max_le (by linarith) (by norm_num)
  have hmaxR : max (steadyStateAlpha K i) 0 ≤ 1 := by
    have h2 := (abs_le.mp (le_of_eq (abs_steadyStateAlpha K i))).2
    exact max_le h2 (by norm_num)
  have hdiff : fluxH (steadyStateAlpha K i) vL (steadyStateAlpha K (i + 1)) vRp
        (musclLeft θ B i) (musclRight θ B (i + 1)) -
      fluxH (steadyStateAlpha K (i - 1)) vLm (steadyStateAlpha K i) vR
        (musclLeft θ B (i - 1)) (musclRight θ B i) ≤ vL + vR := by
    nlinarith [mul_le_mul_of_nonneg_right hmaxL hvL, mul_le_mul_of_nonneg_right hmaxR hvR]
  have hmul : (dt / dx) *
      (fluxH (steadyStateAlpha K i) vL (steadyStateAlpha K (i + 1)) vRp
          (musclLeft θ B i) (musclRight θ B (i + 1)) -
        fluxH (steadyStateAlpha K (i - 1)) vLm (steadyStateAlpha K i) vR
          (musclLeft θ B (i - 1)) (musclRight θ B i)) ≤ (1 / 2 : ℝ) * (vL + vR) := by
    calc (dt / dx) * _ ≤ (dt / dx) * (vL + vR) := mul_le_mul_of_nonneg_left hdiff hlam
      _ ≤ (1 / 2 : ℝ) * (vL + vR) := mul_le_mul_of_nonneg_right hcfl (by linarith)
  linarith

/-- The second-order SSP-RK2 MUSCL scheme is well-balanced in the standing-layer state variable
$u$: starting from any discrete steady state $(\overline{u}, \overline{v})$ with nondecreasing
$B$, $\theta \in [0, 1]$, $\Delta x > 0$, $\Delta t \ge 0$, and CFL condition
$\Delta t / \Delta x \le \tfrac{1}{2}$, one step leaves $\overline{u}$ invariant:
$u_{i+1/2}^1 = \overline{u}_{i+1/2}$ for all $i \in \mathbb{Z}$. -/
theorem secondOrder_wellBalanced_u {dx dt θ : ℝ} {B : ℤ → ℝ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hB : Monotone B) (hcfl : dt / dx ≤ 1 / 2) (K i : ℤ) :
    secondOrderStepU dx dt θ B (steadyStateU dx K) (steadyStateV B K) i =
      steadyStateU dx K i := by
  have hv0 : ∀ j, 0 ≤ steadyStateV B K j := fun j ↦ steadyStateV_nonneg hB K j
  have huStar : rkStep1U dx dt θ (steadyStateU dx K) (steadyStateV B K) = steadyStateU dx K := by
    funext j
    rw [rkStep1U_def]
    have hαeq : discreteSlope dx (steadyStateU dx K) = steadyStateAlpha K := by
      funext k; exact discreteSlope_steadyStateU hdx.ne' K k
    rw [hαeq, musclLeft_steadyStateAlpha, musclRight_steadyStateAlpha,
      fluxG_steadyStateAlpha
        (musclLeft_nonneg_of_nonneg hθ0 hθ1 hv0 j)
        (musclRight_nonneg_of_nonneg hθ0 hθ1 hv0 (j + 1)),
      mul_zero, sub_zero]
  have hvStar : ∀ j, 0 ≤ rkStep1V dx dt θ B (steadyStateU dx K) (steadyStateV B K) j :=
    fun j ↦ rkStep1V_steadyState_nonneg hdx hdt hθ0 hθ1 hB hcfl K j
  have huSStar : rkStep2U dx dt θ B (steadyStateU dx K) (steadyStateV B K) i =
      steadyStateU dx K i := by
    rw [rkStep2U_def, huStar, rkStep1U_def]
    have hαeq : discreteSlope dx (steadyStateU dx K) = steadyStateAlpha K := by
      funext k; exact discreteSlope_steadyStateU hdx.ne' K k
    rw [hαeq, musclLeft_steadyStateAlpha, musclRight_steadyStateAlpha,
      fluxG_steadyStateAlpha
        (musclLeft_nonneg_of_nonneg hθ0 hθ1 hvStar i)
        (musclRight_nonneg_of_nonneg hθ0 hθ1 hvStar (i + 1)),
      mul_zero, sub_zero]
  rw [secondOrderStepU_def, huSStar]
  ring

private lemma musclSlope_unitSourceB (θ dx : ℝ) (i : ℤ) :
    musclSlope θ (unitSourceB dx) i = 2 * θ * dx := by
  rw [musclSlope_def, unitSourceB_def, unitSourceB_def, unitSourceB_def]
  have h1 : ((i : ℝ) - 1 / 2) * dx - (((i - 1 : ℤ) : ℝ) - 1 / 2) * dx = dx := by
    push_cast; ring
  have h2 : ((((i + 1 : ℤ) : ℝ) - 1 / 2) * dx - (((i - 1 : ℤ) : ℝ) - 1 / 2) * dx) / 2 = dx := by
    push_cast; ring
  have h3 : (((i + 1 : ℤ) : ℝ) - 1 / 2) * dx - ((i : ℝ) - 1 / 2) * dx = dx := by
    push_cast; ring
  rw [h1, h2, h3, minmod3_self]

private lemma musclLeft_unitSourceB (θ dx : ℝ) (i : ℤ) :
    musclLeft θ (unitSourceB dx) i = unitSourceB dx i + θ * dx := by
  rw [musclLeft_def, musclSlope_unitSourceB]; ring

private lemma musclRight_unitSourceB (θ dx : ℝ) (i : ℤ) :
    musclRight θ (unitSourceB dx) i = unitSourceB dx i - θ * dx := by
  rw [musclRight_def, musclSlope_unitSourceB]; ring

private lemma unitSourceSteadyV_sub {dx : ℝ} {K : ℤ} (hK : (K : ℝ) * dx = 1 / 2) (i : ℤ) :
    unitSourceSteadyV dx K i - unitSourceSteadyV dx K (i - 1) =
      if i ≤ K then -dx else if i = K + 1 then 0 else dx := by
  rw [unitSourceSteadyV_def, unitSourceSteadyV_def, cellCenter1D_def, cellCenter1D_def]
  by_cases hi : i ≤ K
  · have him : i - 1 ≤ K := by omega
    simp only [hi, him, ↓reduceIte, Int.cast_sub, Int.cast_one]
    ring
  · by_cases hik : i = K + 1
    · subst hik
      simp only [show ¬(K + 1 ≤ K) by omega, show K + 1 - 1 ≤ K by omega, ↓reduceIte,
        Int.cast_add, Int.cast_sub, Int.cast_one]
      linarith
    · have him : ¬(i - 1 ≤ K) := by omega
      simp only [hi, him, hik, ↓reduceIte, Int.cast_sub, Int.cast_one]
      ring

private lemma musclSlope_unitSourceSteadyV {dx : ℝ} {K : ℤ} (hK : (K : ℝ) * dx = 1 / 2)
    (θ : ℝ) (i : ℤ) :
    musclSlope θ (unitSourceSteadyV dx K) i =
      if i ≤ K - 1 then -2 * θ * dx
      else if K + 2 ≤ i then 2 * θ * dx
      else 0 := by
  rw [musclSlope_def]
  have hL := unitSourceSteadyV_sub hK i
  have hR : unitSourceSteadyV dx K (i + 1) - unitSourceSteadyV dx K i =
      if i + 1 ≤ K then -dx else if i + 1 = K + 1 then 0 else dx := by
    simpa [show i + 1 - 1 = i by ring] using unitSourceSteadyV_sub hK (i + 1)
  have hM : (unitSourceSteadyV dx K (i + 1) - unitSourceSteadyV dx K (i - 1)) / 2 =
      ((unitSourceSteadyV dx K i - unitSourceSteadyV dx K (i - 1)) +
        (unitSourceSteadyV dx K (i + 1) - unitSourceSteadyV dx K i)) / 2 := by ring
  rw [hM, hL, hR]
  by_cases h1 : i ≤ K - 1
  · have h1a : i ≤ K := by omega
    have h1b : i + 1 ≤ K := by omega
    simp only [h1, h1a, h1b, ↓reduceIte]
    rw [show (-dx + -dx) / 2 = -dx by ring, minmod3_self]
    ring
  · by_cases h2 : K + 2 ≤ i
    · have h2a : ¬(i ≤ K) := by omega
      have h2b : i ≠ K + 1 := by omega
      have h2c : ¬(i + 1 ≤ K) := by omega
      have h2d : i + 1 ≠ K + 1 := by omega
      simp only [h1, h2, h2a, h2b, h2c, h2d, ↓reduceIte]
      rw [show (dx + dx) / 2 = dx by ring, minmod3_self]
    · have hcase : i = K ∨ i = K + 1 := by omega
      rcases hcase with h | h
      · rw [h]
        simp only [show ¬(K ≤ K - 1) by omega, show ¬(K + 2 ≤ K) by omega,
          le_rfl, show ¬(K + 1 ≤ K) by omega, ↓reduceIte, minmod3_zero_right, mul_zero]
      · rw [h]
        simp only [show ¬(K + 1 ≤ K - 1) by omega, show ¬(K + 2 ≤ K + 1) by omega,
          show ¬(K + 1 ≤ K) by omega, ↓reduceIte, minmod3_zero_left, mul_zero]

/-- Stage-0 numerical flux $H_{i+1/2}^0$ for the unit-source steady state under the
second-order MUSCL reconstruction. -/
private lemma secondOrder_fluxH0_unitSource {dx : ℝ} {K : ℤ} (hK : (K : ℝ) * dx = 1 / 2)
    (θ : ℝ) (i : ℤ) :
    fluxH (musclLeft θ (steadyStateAlpha K) i) (musclLeft θ (unitSourceSteadyV dx K) i)
      (musclRight θ (steadyStateAlpha K) (i + 1)) (musclRight θ (unitSourceSteadyV dx K) (i + 1))
      (musclLeft θ (unitSourceB dx) i) (musclRight θ (unitSourceB dx) (i + 1)) =
      -(1 / 2 : ℝ) +
        if i = K - 1 then θ * dx
        else if i = K + 1 then -θ * dx
        else 0 := by
  rw [musclLeft_steadyStateAlpha, musclRight_steadyStateAlpha,
    musclLeft_unitSourceB, musclRight_unitSourceB,
    musclLeft_def, musclRight_def,
    musclSlope_unitSourceSteadyV hK θ i, musclSlope_unitSourceSteadyV hK θ (i + 1)]
  rw [steadyStateAlpha_def, steadyStateAlpha_def, unitSourceSteadyV_def, unitSourceSteadyV_def,
    unitSourceB_def, unitSourceB_def, cellCenter1D_def, cellCenter1D_def]
  by_cases hi : i ≤ K - 2
  · simp only [show i ≤ K by omega, show i + 1 ≤ K by omega, show i + 1 ≤ K - 1 by omega,
      show i ≠ K - 1 by omega, show i ≠ K + 1 by omega, ↓reduceIte]
    rw [fluxH_of_pos_of_nonneg (by norm_num) (by norm_num)]
    ring
  · by_cases hi1 : i = K - 1
    · rw [hi1]
      simp only [show K - 1 ≤ K by omega, show K - 1 + 1 ≤ K by omega,
        show ¬(K - 1 + 1 ≤ K - 1) by omega, show ¬(K + 2 ≤ K - 1 + 1) by omega, ↓reduceIte]
      rw [fluxH_of_pos_of_nonneg (by norm_num) (by norm_num)]
      ring
    · by_cases hi2 : i = K
      · rw [hi2]
        simp only [le_rfl, show ¬(K + 1 ≤ K) by omega, show K ≠ K - 1 by omega,
          show K ≠ K + 1 by omega, ↓reduceIte]
        rw [fluxH_of_pos_of_neg (by norm_num) (by norm_num)]
        push_cast
        have hlin : (- -1 * (((K : ℝ) - 1 / 2) * dx + θ * dx) +
            1 * (((K : ℝ) + 1 - 1 / 2) * dx - θ * dx)) / (-1 - 1) = -((K : ℝ) * dx) := by ring
        rw [hlin, hK]; ring
      · by_cases hi3 : i = K + 1
        · rw [hi3]
          simp only [show ¬(K + 1 ≤ K) by omega, show ¬(K + 1 + 1 ≤ K) by omega,
            show ¬(K + 1 ≤ K - 1) by omega, show ¬(K + 2 ≤ K + 1) by omega,
            show K + 1 ≠ K - 1 by omega, ↓reduceIte]
          rw [fluxH_of_nonpos_of_neg (by norm_num) (by norm_num)]
          ring
        · have hge : K + 2 ≤ i := by omega
          simp only [hge, show ¬(i ≤ K) by omega, show ¬(i + 1 ≤ K) by omega,
            show ¬(i ≤ K - 1) by omega, show i ≠ K - 1 by omega, show i ≠ K + 1 by omega,
            ↓reduceIte]
          rw [fluxH_of_nonpos_of_neg (by norm_num) (by norm_num)]
          ring

/-- Stage-1 rolling-layer profile $v_i^{0,*}$ for the unit-source steady state:
equals $\overline{v}_i - \theta\Delta t$ at $i \in \{K - 1, K + 2\}$,
$\overline{v}_i + \theta\Delta t$ at $i \in \{K, K + 1\}$, and $\overline{v}_i$ elsewhere. -/
theorem rkStep1V_unitSourceSteady {dx dt θ : ℝ} {K : ℤ}
    (hdx : dx ≠ 0) (hK : (K : ℝ) * dx = 1 / 2) (i : ℤ) :
    rkStep1V dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) i =
      unitSourceSteadyV dx K i +
        if i = K - 1 ∨ i = K + 2 then -(θ * dt)
        else if i = K ∨ i = K + 1 then θ * dt
        else 0 := by
  have hαeq : discreteSlope dx (steadyStateU dx K) = steadyStateAlpha K := by
    funext k; exact discreteSlope_steadyStateU hdx K k
  rw [rkStep1V_def, hαeq]
  have hHp := secondOrder_fluxH0_unitSource hK θ i
  have hHm := secondOrder_fluxH0_unitSource hK θ (i - 1)
  rw [show i - 1 + 1 = i by ring] at hHm
  rw [hHp, hHm, musclLeft_steadyStateAlpha,
    exchangeSource_of_abs_eq_one (abs_steadyStateAlpha K i), mul_zero, add_zero]
  split_ifs <;> first | omega | (field_simp [hdx]; ring)

private def vStarPerturb (θ dt : ℝ) (K j : ℤ) : ℝ :=
  if j = K - 1 ∨ j = K + 2 then -(θ * dt)
  else if j = K ∨ j = K + 1 then θ * dt
  else 0

private lemma vStarPerturb_eval (θ dt : ℝ) (K j : ℤ) :
    (j ≤ K - 2 → vStarPerturb θ dt K j = 0) ∧
    (j = K - 1 → vStarPerturb θ dt K j = -(θ * dt)) ∧
    (j = K → vStarPerturb θ dt K j = θ * dt) ∧
    (j = K + 1 → vStarPerturb θ dt K j = θ * dt) ∧
    (j = K + 2 → vStarPerturb θ dt K j = -(θ * dt)) ∧
    (K + 3 ≤ j → vStarPerturb θ dt K j = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [vStarPerturb] <;> split_ifs <;>
    first | rfl | omega

private def vStarSlopeVal (dx dt θ : ℝ) (K i : ℤ) : ℝ :=
  if i ≤ K - 2 then -2 * θ * dx
  else if i = K - 1 then -2 * θ * (dx - 2 * θ * dt)
  else if i = K ∨ i = K + 1 then 0
  else if i = K + 2 then 2 * θ * (dx - 2 * θ * dt)
  else 2 * θ * dx

private lemma vStarSlopeVal_eval (dx dt θ : ℝ) (K i : ℤ) :
    (i ≤ K - 2 → vStarSlopeVal dx dt θ K i = -2 * θ * dx) ∧
    (i = K - 1 → vStarSlopeVal dx dt θ K i = -2 * θ * (dx - 2 * θ * dt)) ∧
    (i = K → vStarSlopeVal dx dt θ K i = 0) ∧
    (i = K + 1 → vStarSlopeVal dx dt θ K i = 0) ∧
    (i = K + 2 → vStarSlopeVal dx dt θ K i = 2 * θ * (dx - 2 * θ * dt)) ∧
    (K + 3 ≤ i → vStarSlopeVal dx dt θ K i = 2 * θ * dx) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [vStarSlopeVal] <;> split_ifs <;>
    first | rfl | omega

private lemma musclSlope_vStar_unitSource {dx dt θ : ℝ} {K : ℤ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hθ : 0 < θ) (hcfl : 2 * θ * (dt / dx) ≤ 1)
    (hK : (K : ℝ) * dx = 1 / 2) (i : ℤ) :
    musclSlope θ
        (rkStep1V dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K)) i =
      vStarSlopeVal dx dt θ K i := by
  have h2θdt : 2 * θ * dt ≤ dx := by
    have := mul_le_mul_of_nonneg_right hcfl hdx.le
    rwa [show 2 * θ * (dt / dx) * dx = 2 * θ * dt by field_simp [hdx.ne'], one_mul] at this
  have hθdt_pos : 0 < θ * dt := mul_pos hθ hdt
  have hvs : ∀ j, rkStep1V dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) j =
      unitSourceSteadyV dx K j + vStarPerturb θ dt K j := fun j ↦
    rkStep1V_unitSourceSteady hdx.ne' hK j
  rw [musclSlope_def, hvs (i - 1), hvs i, hvs (i + 1)]
  have heq : ∀ a b c pL pC pR : ℝ,
      minmod3 ((b + pC) - (a + pL)) (((c + pR) - (a + pL)) / 2) ((c + pR) - (b + pC)) =
        minmod3 ((b - a) + (pC - pL)) (((b - a) + (c - b) + (pR - pL)) / 2)
          ((c - b) + (pR - pC)) := fun _ _ _ _ _ _ ↦ by
    congr 1 <;> ring
  rw [heq, unitSourceSteadyV_sub hK i]
  have hdiffR : unitSourceSteadyV dx K (i + 1) - unitSourceSteadyV dx K i =
      if i + 1 ≤ K then -dx else if i + 1 = K + 1 then 0 else dx := by
    simpa [show i + 1 - 1 = i by ring] using unitSourceSteadyV_sub hK (i + 1)
  rw [hdiffR]
  have hcases :
      i ≤ K - 3 ∨ i = K - 2 ∨ i = K - 1 ∨ i = K ∨ i = K + 1 ∨ i = K + 2 ∨ i = K + 3 ∨
        K + 4 ≤ i := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · rw [(vStarPerturb_eval θ dt K (i - 1)).1 (by omega),
      (vStarPerturb_eval θ dt K i).1 (by omega),
      (vStarPerturb_eval θ dt K (i + 1)).1 (by omega),
      (vStarSlopeVal_eval dx dt θ K i).1 (by omega)]
    simp only [show i ≤ K by omega, show i + 1 ≤ K by omega, ↓reduceIte, sub_zero, add_zero]
    rw [show (-dx + -dx) / 2 = -dx by ring, minmod3_self]; ring
  · rw [(vStarPerturb_eval θ dt K (i - 1)).1 (by omega),
      (vStarPerturb_eval θ dt K i).1 (by omega),
      (vStarPerturb_eval θ dt K (i + 1)).2.1 (by omega),
      (vStarSlopeVal_eval dx dt θ K i).1 (by omega)]
    simp only [show i ≤ K by omega, show i + 1 ≤ K by omega, ↓reduceIte]
    rw [minmod3_of_neg (by linarith) (by linarith) (by linarith),
      max_eq_left (by linarith : -dx + (-(θ * dt) - 0) ≤ (-dx + -dx + (-(θ * dt) - 0)) / 2),
      max_eq_left (by linarith : (-dx + -dx + (-(θ * dt) - 0)) / 2 ≤ -dx + (0 - 0))]
    ring
  · rw [(vStarPerturb_eval θ dt K (i - 1)).1 (by omega),
      (vStarPerturb_eval θ dt K i).2.1 h,
      (vStarPerturb_eval θ dt K (i + 1)).2.2.1 (by omega),
      (vStarSlopeVal_eval dx dt θ K i).2.1 h]
    simp only [show i ≤ K by omega, show i + 1 ≤ K by omega, ↓reduceIte]
    rcases eq_or_lt_of_le h2θdt with heq0 | hlt0
    · rw [show -dx + (θ * dt - -(θ * dt)) = 0 by linarith, minmod3_zero_right, mul_zero,
        show dx - 2 * θ * dt = 0 by linarith, mul_zero]
    · rw [minmod3_of_neg (by linarith) (by linarith) (by linarith),
        max_eq_right (by linarith : (-dx + -dx + (θ * dt - 0)) / 2 ≤ -dx + (θ * dt - -(θ * dt))),
        max_eq_right (by linarith : -dx + (-(θ * dt) - 0) ≤ -dx + (θ * dt - -(θ * dt)))]
      ring
  · rw [(vStarPerturb_eval θ dt K (i - 1)).2.1 (by omega),
      (vStarPerturb_eval θ dt K i).2.2.1 h,
      (vStarPerturb_eval θ dt K (i + 1)).2.2.2.1 (by omega),
      (vStarSlopeVal_eval dx dt θ K i).2.2.1 h, h]
    simp only [le_rfl, show ¬(K + 1 ≤ K) by omega, ↓reduceIte, sub_self, add_zero,
      minmod3_zero_right, mul_zero]
  · rw [(vStarPerturb_eval θ dt K (i - 1)).2.2.1 (by omega),
      (vStarPerturb_eval θ dt K i).2.2.2.1 h,
      (vStarPerturb_eval θ dt K (i + 1)).2.2.2.2.1 (by omega),
      (vStarSlopeVal_eval dx dt θ K i).2.2.2.1 h, h]
    simp only [show ¬(K + 1 ≤ K) by omega, ↓reduceIte, sub_self, add_zero,
      minmod3_zero_left, mul_zero]
  · rw [(vStarPerturb_eval θ dt K (i - 1)).2.2.2.1 (by omega),
      (vStarPerturb_eval θ dt K i).2.2.2.2.1 h,
      (vStarPerturb_eval θ dt K (i + 1)).2.2.2.2.2 (by omega),
      (vStarSlopeVal_eval dx dt θ K i).2.2.2.2.1 h]
    simp only [show ¬(i ≤ K) by omega, show i ≠ K + 1 by omega,
      show ¬(i + 1 ≤ K) by omega, show i + 1 ≠ K + 1 by omega, ↓reduceIte]
    rcases eq_or_lt_of_le h2θdt with heq0 | hlt0
    · rw [show dx + (-(θ * dt) - θ * dt) = 0 by linarith, minmod3_zero_left, mul_zero,
        show dx - 2 * θ * dt = 0 by linarith, mul_zero]
    · rw [minmod3_of_pos (by linarith) (by linarith) (by linarith),
        min_eq_left (by linarith : (dx + dx + (0 - θ * dt)) / 2 ≤ dx + (0 - -(θ * dt))),
        min_eq_left (by linarith : dx + (-(θ * dt) - θ * dt) ≤ (dx + dx + (0 - θ * dt)) / 2)]
      ring
  · rw [(vStarPerturb_eval θ dt K (i - 1)).2.2.2.2.1 (by omega),
      (vStarPerturb_eval θ dt K i).2.2.2.2.2 (by omega),
      (vStarPerturb_eval θ dt K (i + 1)).2.2.2.2.2 (by omega),
      (vStarSlopeVal_eval dx dt θ K i).2.2.2.2.2 (by omega)]
    simp only [show ¬(i ≤ K) by omega, show i ≠ K + 1 by omega,
      show ¬(i + 1 ≤ K) by omega, show i + 1 ≠ K + 1 by omega, ↓reduceIte]
    rw [minmod3_of_pos (by linarith) (by linarith) (by linarith),
      min_eq_right (by linarith : dx + (0 - 0) ≤ (dx + dx + (0 - -(θ * dt))) / 2),
      min_eq_right (by linarith : dx + (0 - 0) ≤ dx + (0 - -(θ * dt)))]
    ring
  · rw [(vStarPerturb_eval θ dt K (i - 1)).2.2.2.2.2 (by omega),
      (vStarPerturb_eval θ dt K i).2.2.2.2.2 (by omega),
      (vStarPerturb_eval θ dt K (i + 1)).2.2.2.2.2 (by omega),
      (vStarSlopeVal_eval dx dt θ K i).2.2.2.2.2 (by omega)]
    simp only [show ¬(i ≤ K) by omega, show i ≠ K + 1 by omega,
      show ¬(i + 1 ≤ K) by omega, show i + 1 ≠ K + 1 by omega, ↓reduceIte, sub_zero, add_zero]
    rw [show (dx + dx) / 2 = dx by ring, minmod3_self]

private def fluxHStarOffset (dx dt θ : ℝ) (K i : ℤ) : ℝ :=
  if i = K - 2 then θ * dt + 2 * θ ^ 2 * dt
  else if i = K - 1 then θ * dx - θ * dt
  else if i = K + 1 then -θ * dx + θ * dt
  else if i = K + 2 then -(θ * dt + 2 * θ ^ 2 * dt)
  else 0

private lemma fluxHStarOffset_eval (dx dt θ : ℝ) (K i : ℤ) :
    (i ≤ K - 3 → fluxHStarOffset dx dt θ K i = 0) ∧
    (i = K - 2 → fluxHStarOffset dx dt θ K i = θ * dt + 2 * θ ^ 2 * dt) ∧
    (i = K - 1 → fluxHStarOffset dx dt θ K i = θ * dx - θ * dt) ∧
    (i = K → fluxHStarOffset dx dt θ K i = 0) ∧
    (i = K + 1 → fluxHStarOffset dx dt θ K i = -θ * dx + θ * dt) ∧
    (i = K + 2 → fluxHStarOffset dx dt θ K i = -(θ * dt + 2 * θ ^ 2 * dt)) ∧
    (K + 3 ≤ i → fluxHStarOffset dx dt θ K i = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> rw [fluxHStarOffset] <;> split_ifs <;>
    first | rfl | omega

private lemma secondOrder_fluxHStar_unitSource {dx dt θ : ℝ} {K : ℤ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hθ : 0 < θ) (hcfl : 2 * θ * (dt / dx) ≤ 1)
    (hK : (K : ℝ) * dx = 1 / 2) (i : ℤ) :
    let vStar := rkStep1V dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K)
    fluxH (musclLeft θ (steadyStateAlpha K) i) (musclLeft θ vStar i)
      (musclRight θ (steadyStateAlpha K) (i + 1)) (musclRight θ vStar (i + 1))
      (musclLeft θ (unitSourceB dx) i) (musclRight θ (unitSourceB dx) (i + 1)) =
      -(1 / 2 : ℝ) + fluxHStarOffset dx dt θ K i := by
  dsimp only
  rw [musclLeft_steadyStateAlpha, musclRight_steadyStateAlpha,
    musclLeft_unitSourceB, musclRight_unitSourceB,
    musclLeft_def, musclRight_def,
    musclSlope_vStar_unitSource hdx hdt hθ hcfl hK i,
    musclSlope_vStar_unitSource hdx hdt hθ hcfl hK (i + 1)]
  have hvsi : rkStep1V dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) i =
      unitSourceSteadyV dx K i + vStarPerturb θ dt K i := rkStep1V_unitSourceSteady hdx.ne' hK i
  have hvsip :
      rkStep1V dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) (i + 1) =
      unitSourceSteadyV dx K (i + 1) + vStarPerturb θ dt K (i + 1) :=
    rkStep1V_unitSourceSteady hdx.ne' hK (i + 1)
  rw [hvsi, hvsip, steadyStateAlpha_def, steadyStateAlpha_def,
    unitSourceSteadyV_def, unitSourceSteadyV_def,
    unitSourceB_def, unitSourceB_def, cellCenter1D_def, cellCenter1D_def]
  have hcases :
      i ≤ K - 3 ∨ i = K - 2 ∨ i = K - 1 ∨ i = K ∨ i = K + 1 ∨ i = K + 2 ∨ K + 3 ≤ i := by omega
  rcases hcases with h | h | h | h | h | h | h
  · rw [(vStarPerturb_eval θ dt K (i + 1)).1 (by omega),
      (vStarSlopeVal_eval dx dt θ K (i + 1)).1 (by omega),
      (fluxHStarOffset_eval dx dt θ K i).1 h]
    simp only [show i ≤ K by omega, show i + 1 ≤ K by omega, ↓reduceIte]
    rw [fluxH_of_pos_of_nonneg (by norm_num) (by norm_num)]; ring
  · rw [(vStarPerturb_eval θ dt K (i + 1)).2.1 (by omega),
      (vStarSlopeVal_eval dx dt θ K (i + 1)).2.1 (by omega),
      (fluxHStarOffset_eval dx dt θ K i).2.1 h]
    simp only [show i ≤ K by omega, show i + 1 ≤ K by omega, ↓reduceIte]
    rw [fluxH_of_pos_of_nonneg (by norm_num) (by norm_num)]; ring
  · rw [(vStarPerturb_eval θ dt K (i + 1)).2.2.1 (by omega),
      (vStarSlopeVal_eval dx dt θ K (i + 1)).2.2.1 (by omega),
      (fluxHStarOffset_eval dx dt θ K i).2.2.1 h]
    simp only [show i ≤ K by omega, show i + 1 ≤ K by omega, ↓reduceIte]
    rw [fluxH_of_pos_of_nonneg (by norm_num) (by norm_num)]; ring
  · rw [(fluxHStarOffset_eval dx dt θ K i).2.2.2.1 h, h]
    simp only [le_rfl, show ¬(K + 1 ≤ K) by omega, ↓reduceIte]
    rw [fluxH_of_pos_of_neg (by norm_num) (by norm_num)]
    push_cast
    have hlin : (- -1 * (((K : ℝ) - 1 / 2) * dx + θ * dx) +
        1 * (((K : ℝ) + 1 - 1 / 2) * dx - θ * dx)) / (-1 - 1) = -((K : ℝ) * dx) := by ring
    rw [hlin, hK]; ring
  · rw [(vStarPerturb_eval θ dt K i).2.2.2.1 h,
      (vStarSlopeVal_eval dx dt θ K i).2.2.2.1 h,
      (fluxHStarOffset_eval dx dt θ K i).2.2.2.2.1 h]
    simp only [show ¬(i ≤ K) by omega, show ¬(i + 1 ≤ K) by omega, ↓reduceIte]
    rw [fluxH_of_nonpos_of_neg (by norm_num) (by norm_num)]; ring
  · rw [(vStarPerturb_eval θ dt K i).2.2.2.2.1 h,
      (vStarSlopeVal_eval dx dt θ K i).2.2.2.2.1 h,
      (fluxHStarOffset_eval dx dt θ K i).2.2.2.2.2.1 h]
    simp only [show ¬(i ≤ K) by omega, show ¬(i + 1 ≤ K) by omega, ↓reduceIte]
    rw [fluxH_of_nonpos_of_neg (by norm_num) (by norm_num)]; ring
  · rw [(vStarPerturb_eval θ dt K i).2.2.2.2.2 (by omega),
      (vStarSlopeVal_eval dx dt θ K i).2.2.2.2.2 (by omega),
      (fluxHStarOffset_eval dx dt θ K i).2.2.2.2.2.2 h]
    simp only [show ¬(i ≤ K) by omega, show ¬(i + 1 ≤ K) by omega, ↓reduceIte]
    rw [fluxH_of_nonpos_of_neg (by norm_num) (by norm_num)]; ring

/-- Exact one-step formula for the second-order MUSCL SSP-RK2 rolling-layer update $v_i^1$ on the
unit-source steady state ($f \equiv 1$, $x_{K+1/2} = \tfrac{1}{2}$), for any
$\theta \in (0, 1]$, $\Delta x > 0$, $\Delta t > 0$ with $2\theta\lambda \le 1$:
- at $i \in \{K, K + 1\}$: $v_i^1 = \overline{v}_i + \theta \Delta t (1 - \tfrac{\lambda}{2})$;
- at $i \in \{K - 1, K + 2\}$:
  $v_i^1 = \overline{v}_i + \theta \Delta t (-1 + (1 + \theta)\lambda)$;
- at $i \in \{K - 2, K + 3\}$:
  $v_i^1 = \overline{v}_i - \theta \Delta t (\tfrac{1}{2} + \theta)\lambda$;
- for $i \le K - 3$ or $i \ge K + 4$: $v_i^1 = \overline{v}_i$. -/
theorem secondOrder_not_wellBalanced_v_exact {dx dt θ : ℝ} {K : ℤ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hcfl : 2 * θ * (dt / dx) ≤ 1) (hK : (K : ℝ) * dx = 1 / 2) (i : ℤ) :
    secondOrderStepV dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) i =
      unitSourceSteadyV dx K i +
        if i = K ∨ i = K + 1 then θ * dt * (1 - (dt / dx) / 2)
        else if i = K - 1 ∨ i = K + 2 then θ * dt * (-1 + (1 + θ) * (dt / dx))
        else if i = K - 2 ∨ i = K + 3 then -(θ * dt * ((1 / 2 + θ) * (dt / dx)))
        else 0 := by
  have hB : Monotone (unitSourceB dx) := monotone_unitSourceB hdx.le
  have hv0 : ∀ j, 0 ≤ unitSourceSteadyV dx K j := fun j ↦ by
    rw [← steadyStateV_unitSourceB hK j]
    exact steadyStateV_nonneg hB K j
  have huStar : rkStep1U dx dt θ (steadyStateU dx K) (unitSourceSteadyV dx K) =
      steadyStateU dx K := by
    funext j
    rw [rkStep1U_def]
    have hαeq : discreteSlope dx (steadyStateU dx K) = steadyStateAlpha K := by
      funext k; exact discreteSlope_steadyStateU hdx.ne' K k
    rw [hαeq, musclLeft_steadyStateAlpha, musclRight_steadyStateAlpha,
      fluxG_steadyStateAlpha
        (musclLeft_nonneg_of_nonneg hθ.le hθ1 hv0 j)
        (musclRight_nonneg_of_nonneg hθ.le hθ1 hv0 (j + 1)),
      mul_zero, sub_zero]
  rw [secondOrderStepV_def, rkStep2V_def, huStar, rkStep1V_def]
  have hαeq : discreteSlope dx (steadyStateU dx K) = steadyStateAlpha K := by
    funext k; exact discreteSlope_steadyStateU hdx.ne' K k
  rw [hαeq]
  have hHp := secondOrder_fluxHStar_unitSource hdx hdt hθ hcfl hK i
  have hHm := secondOrder_fluxHStar_unitSource hdx hdt hθ hcfl hK (i - 1)
  dsimp only at hHp hHm
  rw [show i - 1 + 1 = i by ring] at hHm
  have hvsi : rkStep1V dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) i =
      unitSourceSteadyV dx K i + vStarPerturb θ dt K i := rkStep1V_unitSourceSteady hdx.ne' hK i
  rw [hHp, hHm, musclLeft_steadyStateAlpha,
    exchangeSource_of_abs_eq_one (abs_steadyStateAlpha K i), mul_zero, add_zero, hvsi]
  have hcases :
      i ≤ K - 3 ∨ i = K - 2 ∨ i = K - 1 ∨ i = K ∨ i = K + 1 ∨ i = K + 2 ∨ i = K + 3 ∨
        K + 4 ≤ i := by omega
  rcases hcases with h | h | h | h | h | h | h | h
  · rw [(vStarPerturb_eval θ dt K i).1 (by omega),
      (fluxHStarOffset_eval dx dt θ K i).1 h,
      (fluxHStarOffset_eval dx dt θ K (i - 1)).1 (by omega)]
    split_ifs <;> first | omega | ring
  · rw [(vStarPerturb_eval θ dt K i).1 (by omega),
      (fluxHStarOffset_eval dx dt θ K i).2.1 h,
      (fluxHStarOffset_eval dx dt θ K (i - 1)).1 (by omega)]
    split_ifs <;> first | omega | (field_simp [hdx.ne']; ring)
  · rw [(vStarPerturb_eval θ dt K i).2.1 h,
      (fluxHStarOffset_eval dx dt θ K i).2.2.1 h,
      (fluxHStarOffset_eval dx dt θ K (i - 1)).2.1 (by omega)]
    split_ifs <;> first | omega | (field_simp [hdx.ne']; ring)
  · rw [(vStarPerturb_eval θ dt K i).2.2.1 h,
      (fluxHStarOffset_eval dx dt θ K i).2.2.2.1 h,
      (fluxHStarOffset_eval dx dt θ K (i - 1)).2.2.1 (by omega)]
    split_ifs <;> first | omega | (field_simp [hdx.ne']; ring)
  · rw [(vStarPerturb_eval θ dt K i).2.2.2.1 h,
      (fluxHStarOffset_eval dx dt θ K i).2.2.2.2.1 h,
      (fluxHStarOffset_eval dx dt θ K (i - 1)).2.2.2.1 (by omega)]
    split_ifs <;> first | omega | (field_simp [hdx.ne']; ring)
  · rw [(vStarPerturb_eval θ dt K i).2.2.2.2.1 h,
      (fluxHStarOffset_eval dx dt θ K i).2.2.2.2.2.1 h,
      (fluxHStarOffset_eval dx dt θ K (i - 1)).2.2.2.2.1 (by omega)]
    split_ifs <;> first | omega | (field_simp [hdx.ne']; ring)
  · rw [(vStarPerturb_eval θ dt K i).2.2.2.2.2 (by omega),
      (fluxHStarOffset_eval dx dt θ K i).2.2.2.2.2.2 (by omega),
      (fluxHStarOffset_eval dx dt θ K (i - 1)).2.2.2.2.2.1 (by omega)]
    split_ifs <;> first | omega | (field_simp [hdx.ne']; ring)
  · rw [(vStarPerturb_eval θ dt K i).2.2.2.2.2 (by omega),
      (fluxHStarOffset_eval dx dt θ K i).2.2.2.2.2.2 (by omega),
      (fluxHStarOffset_eval dx dt θ K (i - 1)).2.2.2.2.2.2 (by omega)]
    split_ifs <;> first | omega | ring

/-- For any $\theta \in (0, 1]$, $\Delta x > 0$, $\Delta t > 0$ satisfying the CFL bound
$\lambda = \Delta t / \Delta x \le \tfrac{1}{2}$, the second-order scheme fails to preserve the
unit-source steady state $\overline{v}$ at the crest cells $K$ and $K + 1$:
$v_K^1 \ne \overline{v}_K$ and $v_{K+1}^1 \ne \overline{v}_{K+1}$. -/
theorem secondOrder_not_wellBalanced_v {dx dt θ : ℝ} {K : ℤ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hcfl : dt / dx ≤ 1 / 2) (hK : (K : ℝ) * dx = 1 / 2) :
    secondOrderStepV dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) K ≠
      unitSourceSteadyV dx K K ∧
    secondOrderStepV dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) (K + 1) ≠
      unitSourceSteadyV dx K (K + 1) := by
  have h2θ : 2 * θ * (dt / dx) ≤ 1 := by
    have hlam_pos : 0 ≤ dt / dx := div_nonneg hdt.le hdx.le
    nlinarith
  have hpos : 0 < θ * dt * (1 - (dt / dx) / 2) :=
    mul_pos (mul_pos hθ hdt) (by linarith)
  constructor
  · rw [secondOrder_not_wellBalanced_v_exact hdx hdt hθ hθ1 h2θ hK K]
    simp only [true_or, ↓reduceIte]
    linarith
  · rw [secondOrder_not_wellBalanced_v_exact hdx hdt hθ hθ1 h2θ hK (K + 1)]
    simp only [or_true, ↓reduceIte]
    linarith

/-- Combined statement that the 1D second-order SSP-RK2 MUSCL scheme is well-balanced in $u$
($u_{i+1/2}^1 = \overline{u}_{i+1/2}$ for all $i \in \mathbb{Z}$) but not well-balanced in $v$
($v_K^1 \ne \overline{v}_K$ and $v_{K+1}^1 \ne \overline{v}_{K+1}$) on the unit-source steady state
for every $\theta \in (0, 1]$ and CFL-admissible $\Delta t / \Delta x \le \tfrac{1}{2}$. -/
theorem secondOrder_wellBalanced_u_not_v {dx dt θ : ℝ} {K : ℤ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hcfl : dt / dx ≤ 1 / 2) (hK : (K : ℝ) * dx = 1 / 2) :
    (∀ i, secondOrderStepU dx dt θ (unitSourceB dx) (steadyStateU dx K)
        (unitSourceSteadyV dx K) i = steadyStateU dx K i) ∧
    secondOrderStepV dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) K ≠
      unitSourceSteadyV dx K K ∧
    secondOrderStepV dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) (K + 1) ≠
      unitSourceSteadyV dx K (K + 1) := by
  refine ⟨fun i ↦ ?_, secondOrder_not_wellBalanced_v hdx hdt hθ hθ1 hcfl hK⟩
  have hv_eq : unitSourceSteadyV dx K = steadyStateV (unitSourceB dx) K := by
    funext j; exact (steadyStateV_unitSourceB hK j).symm
  rw [hv_eq]
  exact secondOrder_wellBalanced_u hdx hdt.le hθ.le hθ1 (monotone_unitSourceB hdx.le) hcfl K i

end Theorem2

/-! ### 4. Theorem 3: Adaptive $\mathrm{SO}\text{-}\Theta$ Scheme Well-Balancedness and Accuracy -/

section Theorem3

/-- The adaptive second-order scheme is exactly well-balanced in both $u$ and $v$ on the discrete
steady state $(\overline{u}, \overline{v})$ for every nondecreasing integrated source $B$, every
$\Delta x \ne 0$, $\Delta t$, and limiter parameter $\theta$:
$(u_{i+1/2}^1, v_i^1) = (\overline{u}_{i+1/2}, \overline{v}_i)$ for all $i \in \mathbb{Z}$. -/
theorem adaptive_wellBalanced {dx : ℝ} (hdx : dx ≠ 0) (dt θ : ℝ) {B : ℤ → ℝ} (hB : Monotone B)
    (K i : ℤ) :
    adaptiveStepU dx dt θ B (steadyStateU dx K) (steadyStateV B K) i = steadyStateU dx K i ∧
    adaptiveStepV dx dt θ B (steadyStateU dx K) (steadyStateV B K) i = steadyStateV B K i := by
  set Θ := cellIndicator dx B (steadyStateU dx K) (steadyStateV B K)
  have hΘ : ∀ j, Θ j = 0 := fun j ↦ (cellIndicator_steadyState_eq_zero hdx hB K j).2.2
  have hstageU : adaptiveStageU dx dt θ Θ (steadyStateU dx K) (steadyStateV B K) =
      steadyStateU dx K := by
    funext j
    rw [adaptiveStageU_def, adaptiveLeft_of_indicator_zero _ _ (hΘ j),
      adaptiveLeft_of_indicator_zero _ _ (hΘ j),
      adaptiveRight_of_indicator_zero _ _ (hΘ (j + 1)),
      adaptiveRight_of_indicator_zero _ _ (hΘ (j + 1))]
    rw [← firstOrderStepU_def]
    exact (firstOrder_wellBalanced hdx dt hB K j).1
  have hstageV : adaptiveStageV dx dt θ Θ B (steadyStateU dx K) (steadyStateV B K) =
      steadyStateV B K := by
    funext j
    rw [adaptiveStageV_def, adaptiveLeft_of_indicator_zero _ _ (hΘ j),
      adaptiveLeft_of_indicator_zero _ _ (hΘ j),
      adaptiveLeft_of_indicator_zero _ _ (hΘ j),
      adaptiveRight_of_indicator_zero _ _ (hΘ (j + 1)),
      adaptiveRight_of_indicator_zero _ _ (hΘ (j + 1)),
      adaptiveRight_of_indicator_zero _ _ (hΘ (j + 1)),
      adaptiveLeft_of_indicator_zero _ _ (hΘ (j - 1)),
      adaptiveLeft_of_indicator_zero _ _ (hΘ (j - 1)),
      adaptiveLeft_of_indicator_zero _ _ (hΘ (j - 1)),
      adaptiveRight_of_indicator_zero _ _ (hΘ j),
      adaptiveRight_of_indicator_zero _ _ (hΘ j),
      adaptiveRight_of_indicator_zero _ _ (hΘ j)]
    rw [← firstOrderStepV_def]
    exact (firstOrder_wellBalanced hdx dt hB K j).2
  constructor
  · rw [adaptiveStepU_def]
    change (1 / 2 : ℝ) * (steadyStateU dx K i +
      adaptiveStageU dx dt θ Θ
        (adaptiveStageU dx dt θ Θ (steadyStateU dx K) (steadyStateV B K))
        (adaptiveStageV dx dt θ Θ B (steadyStateU dx K) (steadyStateV B K)) i) =
      steadyStateU dx K i
    rw [hstageU, hstageV, hstageU]; ring
  · rw [adaptiveStepV_def]
    change (1 / 2 : ℝ) * (steadyStateV B K i +
      adaptiveStageV dx dt θ Θ B
        (adaptiveStageU dx dt θ Θ (steadyStateU dx K) (steadyStateV B K))
        (adaptiveStageV dx dt θ Θ B (steadyStateU dx K) (steadyStateV B K)) i) =
      steadyStateV B K i
    rw [hstageU, hstageV, hstageV]; ring

/-- Specialization of `adaptive_wellBalanced` to the unit-source steady state
($f \equiv 1$, $x_{K+1/2} = \tfrac{1}{2}$). -/
theorem adaptive_wellBalanced_unitSource {dx : ℝ} (hdx : 0 < dx) (dt θ : ℝ) {K : ℤ}
    (hK : (K : ℝ) * dx = 1 / 2) (i : ℤ) :
    adaptiveStepU dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) i =
      steadyStateU dx K i ∧
    adaptiveStepV dx dt θ (unitSourceB dx) (steadyStateU dx K) (unitSourceSteadyV dx K) i =
      unitSourceSteadyV dx K i := by
  have heq : unitSourceSteadyV dx K = steadyStateV (unitSourceB dx) K := by
    funext j; exact (steadyStateV_unitSourceB hK j).symm
  rw [heq]
  exact adaptive_wellBalanced hdx.ne' dt θ (monotone_unitSourceB hdx.le) K i

/-- Quantitative $O(\Delta x^2)$ approach to $1$ of `smoothIndicator`: for any $x \ne 0$,
$|1 - \Theta(x)| = \frac{\Delta x^2}{x^2 + \Delta x^2} \le \frac{\Delta x^2}{x^2}$. -/
theorem smoothIndicator_sub_one_abs_le {x : ℝ} (hx : x ≠ 0) (dx : ℝ) :
    |1 - smoothIndicator dx x| ≤ dx ^ 2 / x ^ 2 := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hden : 0 < x ^ 2 + dx ^ 2 := by linarith [sq_nonneg dx]
  have hdiff : 1 - smoothIndicator dx x = dx ^ 2 / (x ^ 2 + dx ^ 2) := by
    rw [smoothIndicator_def]
    field_simp [hden.ne']
    ring
  rw [hdiff, abs_of_nonneg (div_nonneg (sq_nonneg dx) hden.le)]
  exact div_le_div_of_nonneg_left (sq_nonneg dx) hx2 (le_add_of_nonneg_right (sq_nonneg dx))

/-- For any fixed nonzero steady-state residual $x \ne 0$, the smooth indicator satisfies
$\Theta_{\Delta x}(x) \to 1$ as $\Delta x \to 0$. -/
theorem smoothIndicator_tendsto_one {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto (fun dx : ℝ ↦ smoothIndicator dx x) (nhds 0) (nhds 1) := by
  have hnum : Filter.Tendsto (fun _ : ℝ ↦ x ^ 2) (nhds 0) (nhds (x ^ 2)) := tendsto_const_nhds
  have hden : Filter.Tendsto (fun dx : ℝ ↦ x ^ 2 + dx ^ 2) (nhds 0) (nhds (x ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (continuous_pow 2).continuousAt
  have hne : x ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by simp [hx]
  have hdiv : Filter.Tendsto (fun dx : ℝ ↦ x ^ 2 / (x ^ 2 + dx ^ 2)) (nhds 0)
      (nhds (x ^ 2 / (x ^ 2 + (0 : ℝ) ^ 2))) := hnum.div hden hne
  simpa [smoothIndicator_def, div_self (pow_ne_zero 2 hx)] using hdiv

/-- Away from steady state ($\mathcal{E}_i^n \ne 0$), the adaptive left interface reconstruction
agrees with the second-order MUSCL reconstruction up to an $O(\Delta x^2)$ perturbation:
$|z_{i+1/2,L}^{\mathrm{SO}\text{-}\Theta} - z_{i+1/2,L}^{\mathrm{SO}}| \le
\tfrac{\Delta x^2}{2 (\mathcal{E}_i^n)^2} |D z_i|$. -/
theorem adaptiveLeft_sub_musclLeft_abs_le {dx θ : ℝ} {B u v z : ℤ → ℝ} {i : ℤ}
    (hE : cellResidual dx B u v i ≠ 0) :
    |adaptiveLeft θ (cellIndicator dx B u v) z i - musclLeft θ z i| ≤
      (1 / 2 : ℝ) * (dx ^ 2 / (cellResidual dx B u v i) ^ 2) * |musclSlope θ z i| := by
  have hsub : adaptiveLeft θ (cellIndicator dx B u v) z i - musclLeft θ z i =
      -((1 / 2 : ℝ) * (1 - cellIndicator dx B u v i) * musclSlope θ z i) := by
    rw [adaptiveLeft_def, musclLeft_def]; ring
  rw [hsub, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 := smoothIndicator_sub_one_abs_le hE dx
  rw [← cellIndicator_def] at h1
  nlinarith [abs_nonneg (musclSlope θ z i)]

/-- Away from steady state ($\mathcal{E}_i^n \ne 0$), the adaptive right interface reconstruction
agrees with the second-order MUSCL reconstruction up to an $O(\Delta x^2)$ perturbation:
$|z_{i-1/2,R}^{\mathrm{SO}\text{-}\Theta} - z_{i-1/2,R}^{\mathrm{SO}}| \le
\tfrac{\Delta x^2}{2 (\mathcal{E}_i^n)^2} |D z_i|$. -/
theorem adaptiveRight_sub_musclRight_abs_le {dx θ : ℝ} {B u v z : ℤ → ℝ} {i : ℤ}
    (hE : cellResidual dx B u v i ≠ 0) :
    |adaptiveRight θ (cellIndicator dx B u v) z i - musclRight θ z i| ≤
      (1 / 2 : ℝ) * (dx ^ 2 / (cellResidual dx B u v i) ^ 2) * |musclSlope θ z i| := by
  have hsub : adaptiveRight θ (cellIndicator dx B u v) z i - musclRight θ z i =
      (1 / 2 : ℝ) * (1 - cellIndicator dx B u v i) * musclSlope θ z i := by
    rw [adaptiveRight_def, musclRight_def]; ring
  rw [hsub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 := smoothIndicator_sub_one_abs_le hE dx
  rw [← cellIndicator_def] at h1
  nlinarith [abs_nonneg (musclSlope θ z i)]

end Theorem3

end Papers.arxiv_2310_13971
